import Canon.Lemmas.QuantumGroup.Positivity.Operators.Basis
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Prod.Lex

/-!
# Shuffles for a refinement of a colouring

A bit `β` on the variables refines a colouring `c` into two parts, low and high.  A colour
preserving permutation is, in exactly one way, a shuffle after a permutation preserving the parts,
and the lengths add.  For layouts in which the low part comes first the roots of the leading sets
multiply along this factorisation.

* `QuantumGroup.PositivityRoute.Young.IsShuffle`: the shuffles.
* `QuantumGroup.PositivityRoute.Young.factorEquiv`: the factorisation.
* `QuantumGroup.PositivityRoute.Young.rootProduct_leadingSet_mul`: the multiplicativity.
-/

open Equiv MvPolynomial MvPolynomial.Schubert

noncomputable section

namespace QuantumGroup.PositivityRoute.Young

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {J : Type*} [LinearOrder J]
  (c : Fin (n + 1) → J) (β : Fin (n + 1) → Bool) (a : J → J → ℕ)

/-- The colouring refined by a bit. -/
def refine' (x : Fin (n + 1)) : J ×ₗ Bool := toLex (c x, β x)

/-- The multiplicities of the refined colouring. -/
def refineMult (x y : J ×ₗ Bool) : ℕ := a (ofLex x).1 (ofLex y).1

/-- A colour preserving permutation that increases on each refined colour. -/
def IsShuffle (σ : Perm (Fin (n + 1))) : Prop :=
  IsPreserving c σ ∧ IsLayout (refine' c β) σ

/-- The shuffles of the refined colouring. -/
abbrev Shuffle : Type := {σ : Perm (Fin (n + 1)) // IsShuffle c β σ}

instance instFintypeShuffle : Fintype (Shuffle c β) := Fintype.ofFinite _

variable {c β}

omit [LinearOrder J] in
theorem refine'_eq_iff {x y : Fin (n + 1)} :
    refine' c β x = refine' c β y ↔ c x = c y ∧ β x = β y := by
  simp [refine']

theorem monotone_of_monotone_refine' (h : Monotone (refine' c β)) : Monotone c := fun x y hxy => by
  rcases Prod.Lex.toLex_le_toLex.1 (h hxy) with h' | h'
  · exact h'.le
  · exact h'.1.le

omit [LinearOrder J] in
theorem IsPreserving.of_refine' {π : Perm (Fin (n + 1))} (h : IsPreserving (refine' c β) π) :
    IsPreserving c π := fun x => (refine'_eq_iff.1 (h x)).1

omit [LinearOrder J] in
theorem IsPreserving.part_eq {π : Perm (Fin (n + 1))} (h : IsPreserving (refine' c β) π)
    (x : Fin (n + 1)) : β (π x) = β x := (refine'_eq_iff.1 (h x)).2

omit [LinearOrder J] in
theorem IsPreserving.inv {J : Type*} {c : Fin (n + 1) → J} {π : Perm (Fin (n + 1))}
    (h : IsPreserving c π) : IsPreserving c π⁻¹ := fun x => by
  conv_rhs => rw [← apply_inv_apply n π x, h]

omit [LinearOrder J] in
/-- A layout for the colouring is one for the refined colouring. -/
theorem IsLayout.refine {p : Perm (Fin (n + 1))} (h : IsLayout c p) :
    IsLayout (refine' c β) p := fun x y e l => h x y (refine'_eq_iff.1 e).1 l

section Factor

variable (c β)

/-- The key by which a colour preserving permutation is sorted. -/
def shuffleKey (u : Perm (Fin (n + 1))) (x : Fin (n + 1)) : (J ×ₗ Bool) ×ₗ Fin (n + 1) :=
  toLex (refine' c β x, u x)

/-- The part preserving factor of a permutation. -/
def innerFactor (u : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  (Tuple.sort (shuffleKey c β u))⁻¹

variable {c β}

theorem refine'_comp_sort (hc : Monotone (refine' c β)) (u : Perm (Fin (n + 1))) :
    refine' c β ∘ Tuple.sort (shuffleKey c β u) = refine' c β := by
  have h1 : Monotone (refine' c β ∘ Tuple.sort (shuffleKey c β u)) := fun x y hxy => by
    rcases Prod.Lex.toLex_le_toLex.1 (Tuple.monotone_sort (shuffleKey c β u) hxy) with h | h
    · exact h.le
    · exact h.1.le
  exact (Tuple.unique_monotone (σ := Tuple.sort (shuffleKey c β u)) (τ := 1) h1 hc).trans rfl

theorem isPreserving_innerFactor (hc : Monotone (refine' c β)) (u : Perm (Fin (n + 1))) :
    IsPreserving (refine' c β) (innerFactor c β u) :=
  IsPreserving.inv fun x => congrFun (refine'_comp_sort hc u) x

theorem isShuffle_outerFactor (hc : Monotone (refine' c β)) {u : Perm (Fin (n + 1))}
    (hu : IsPreserving c u) : IsShuffle c β (u * (innerFactor c β u)⁻¹) := by
  refine ⟨hu.mul (isPreserving_innerFactor hc u).inv.of_refine', fun x y he hxy => ?_⟩
  simp only [innerFactor, inv_inv, Perm.mul_apply]
  have hmono := Tuple.monotone_sort (shuffleKey c β u) hxy.le
  simp only [Function.comp_apply, shuffleKey, Prod.Lex.toLex_le_toLex] at hmono
  have e := fun z => congrFun (refine'_comp_sort hc u) z
  simp only [Function.comp_apply] at e
  rcases hmono with h | ⟨-, h⟩
  · exact absurd h (by rw [e, e, he]; exact lt_irrefl _)
  · exact lt_of_le_of_ne h fun h' => hxy.ne ((Tuple.sort _).injective (u.injective h'))

theorem innerFactor_mul (hc : Monotone (refine' c β)) {σ π : Perm (Fin (n + 1))}
    (hσ : IsShuffle c β σ) (hπ : IsPreserving (refine' c β) π) :
    innerFactor c β (σ * π) = π := by
  rw [innerFactor, inv_eq_iff_eq_inv, eq_comm, Tuple.eq_sort_iff]
  have hkey : ∀ x, shuffleKey c β (σ * π) (π⁻¹ x) = toLex (refine' c β x, σ x) := fun x => by
    rw [shuffleKey, Perm.mul_apply, apply_inv_apply, hπ.inv x]
  have hstrict : StrictMono (shuffleKey c β (σ * π) ∘ ⇑π⁻¹) := fun x y hxy => by
    simp only [Function.comp_apply, hkey, Prod.Lex.toLex_lt_toLex]
    rcases (hc hxy.le).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hσ.2 x y h hxy⟩
  exact ⟨hstrict.monotone, fun x y hxy h => absurd h (hstrict hxy).ne⟩

/-- A colour preserving permutation is in exactly one way a shuffle after a permutation that
preserves the parts. -/
def factorEquiv (hc : Monotone (refine' c β)) :
    Shuffle c β × Preserving (refine' c β) ≃ Preserving c where
  toFun s := ⟨s.1.1 * s.2.1, s.1.2.1.mul s.2.2.of_refine'⟩
  invFun u := (⟨u.1 * (innerFactor c β u.1)⁻¹, isShuffle_outerFactor hc u.2⟩,
    ⟨innerFactor c β u.1, isPreserving_innerFactor hc u.1⟩)
  left_inv s := by
    obtain ⟨⟨σ, hσ⟩, ⟨π, hπ⟩⟩ := s
    simp [innerFactor_mul hc hσ hπ]
  right_inv u := Subtype.ext (inv_mul_cancel_right _ _)

/-- The lengths of a shuffle and of a part preserving permutation add. -/
theorem coxeterLength_shuffle_mul (hc : Monotone (refine' c β)) {σ π : Perm (Fin (n + 1))}
    (hσ : IsShuffle c β σ) (hπ : IsPreserving (refine' c β) π) :
    Perm.coxeterLength n (σ * π) = Perm.coxeterLength n σ + Perm.coxeterLength n π := by
  classical
  rw [hLenInv n, hLenInv n, hLenInv n, inversionCount, inversionCount, inversionCount]
  have hlt : ∀ {x y}, refine' c β x ≠ refine' c β y → x < y → π x < π y := by
    intro x y hne hxy
    by_contra h
    exact absurd ((hc (not_lt.1 h)).trans_eq (hπ x))
      (by rw [hπ y, not_le]; exact lt_of_le_of_ne (hc hxy.le) hne)
  have hπlt : ∀ {x y}, x < y → π y < π x → refine' c β x = refine' c β y := fun hxy h => by
    by_contra hne
    exact lt_asymm h (hlt hne hxy)
  rw [← Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun q : Fin (n + 1) × Fin (n + 1) =>
      q.1 < q.2 ∧ (σ * π) q.2 < (σ * π) q.1) (fun q => π q.2 < π q.1), add_comm,
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · refine Finset.card_bij' (fun q _ => (π q.1, π q.2)) (fun q _ => (π⁻¹ q.1, π⁻¹ q.2))
      ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.mul_apply, not_lt] at hq ⊢
      exact ⟨lt_of_le_of_ne hq.2 fun e => hq.1.1.ne (π.injective e), hq.1.2⟩
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.mul_apply, apply_inv_apply,
        not_lt] at hq ⊢
      have hne : refine' c β q.1 ≠ refine' c β q.2 := fun e => lt_asymm hq.2 (hσ.2 _ _ e hq.1)
      refine ⟨⟨?_, hq.2⟩, hq.1.le⟩
      by_contra h
      have h' := hc (not_lt.1 h)
      rw [hπ.inv, hπ.inv] at h'
      exact hne (le_antisymm (hc hq.1.le) h')
    · intro q _; simp
    · intro q _; simp
  · refine congrArg Finset.card (Finset.filter_congr fun q _ => ?_)
    simp only [Perm.mul_apply]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    exact hσ.2 _ _ (by rw [hπ, hπ, hπlt h.1 h.2]) h.2

end Factor

section Layouts

variable (c β)

/-- The low part comes first. -/
def IsConcat (p : Perm (Fin (n + 1))) : Prop := ∀ x y, β x < β y → p x < p y

/-- The layout with the low part first and the order of `p` within each part. -/
def concatLayout (p : Perm (Fin (n + 1))) : Perm (Fin (n + 1)) :=
  (Tuple.sort fun x => toLex (β x, p x))⁻¹

variable {c β}

theorem concatLayout_lt_iff (p : Perm (Fin (n + 1))) (x y : Fin (n + 1)) :
    concatLayout β p x < concatLayout β p y ↔ β x < β y ∨ (β x = β y ∧ p x < p y) := by
  have hs : StrictMono ((fun x => toLex (β x, p x)) ∘
      Tuple.sort fun x => toLex (β x, p x)) :=
    (Tuple.monotone_sort _).strictMono_of_injective (fun u v h => by
      have h' := congrArg (fun z => (ofLex z).2) h
      simp only [Function.comp_apply, ofLex_toLex] at h'
      exact (Tuple.sort _).injective (p.injective h'))
  rw [concatLayout, ← hs.lt_iff_lt]
  simp [Prod.Lex.toLex_lt_toLex]

theorem isConcat_concatLayout (p : Perm (Fin (n + 1))) : IsConcat β (concatLayout β p) :=
  fun x y h => (concatLayout_lt_iff p x y).2 (Or.inl h)

theorem concatLayout_lt_iff_of_part_eq (p : Perm (Fin (n + 1))) {x y : Fin (n + 1)}
    (h : β x = β y) : concatLayout β p x < concatLayout β p y ↔ p x < p y := by
  rw [concatLayout_lt_iff]
  simp [h]

/-- The middle layout of a shuffle is a layout. -/
theorem isLayout_concatLayout (hc : Monotone (refine' c β)) {p σ : Perm (Fin (n + 1))}
    (hp : IsLayout c p) (hσ : IsShuffle c β σ) : IsLayout c (concatLayout β (p * σ)) := by
  intro x y e hxy
  rw [concatLayout_lt_iff]
  have h := hc hxy.le
  simp only [refine', Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd e h.ne
  · rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hp _ _ (by rw [hσ.1, hσ.1, e]) (hσ.2 x y (refine'_eq_iff.2 ⟨e, h⟩) hxy)⟩

omit [IsDomain R] in
/-- The roots of the leading set are the same for the refined colouring. -/
theorem rootProduct_refine (ha : ∀ i, a i i = 0) (Z : Finset (Fin (n + 1) × Fin (n + 1))) :
    rootProduct (R := R) (refine' c β) (refineMult a) Z =
      rootProduct c a (Z.filter fun z => c z.1 ≠ c z.2) := by
  rw [rootProduct, rootProduct, Finset.prod_filter]
  refine Finset.prod_congr rfl fun z _ => ?_
  simp only [refineMult, refine', ofLex_toLex]
  split_ifs with h
  · rfl
  · rw [not_not] at h
    rw [h, ha, pow_zero]

theorem filter_entries_refine (p : Fin (n + 1) → Fin (n + 1)) :
    (entries (refine' c β) p).filter (fun z => c z.1 ≠ c z.2) = entries c p := by
  ext z
  simp only [Finset.mem_filter, mem_entries, refine', Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro ⟨⟨h | h, h'⟩, hne⟩
    · exact ⟨h, h'⟩
    · exact absurd h.1 hne
  · exact fun h => ⟨⟨Or.inl h.1, h.2⟩, h.1.ne⟩

omit [IsDomain R] in
/-- The entries of the refined colouring have the same roots. -/
theorem rootProduct_entries_refine (ha : ∀ i, a i i = 0) (p : Fin (n + 1) → Fin (n + 1)) :
    rootProduct (R := R) (refine' c β) (refineMult a) (entries (refine' c β) p) =
      rootProduct c a (entries c p) := by
  rw [rootProduct_refine a ha, filter_entries_refine]

omit [IsDomain R] in
/-- The leading sets of the refined colouring have the same roots. -/
theorem rootProduct_leadingSet_refine (ha : ∀ i, a i i = 0) (p p' u : Perm (Fin (n + 1))) :
    rootProduct (R := R) (refine' c β) (refineMult a) (leadingSet (refine' c β) p p' u) =
      rootProduct c a (leadingSet c p p' u) := by
  rw [rootProduct_refine a ha]
  congr 1
  ext z
  simp only [leadingSet, Finset.mem_filter, Finset.mem_sdiff, mem_entries, refine',
    Prod.Lex.toLex_lt_toLex]
  by_cases h : c z.1 = c z.2 <;> simp [h]

/-- The leading set of a product of a shuffle and a part preserving permutation, for layouts with
the low part first. -/
theorem leadingSet_shuffle_mul (q q' p' σ π : Perm (Fin (n + 1))) (hσ : IsPreserving c σ)
    (hπ : IsPreserving (refine' c β) π) (hq : IsConcat β q) (hq' : IsConcat β q')
    (hsame : ∀ x y, β x = β y → (q' x < q' y ↔ p' (σ x) < p' (σ y))) :
    leadingSet c q p' (σ * π) =
        leadingSet c q' p' σ ∪ (leadingSet c q q' π).map (σ.prodCongr σ).toEmbedding ∧
      Disjoint (leadingSet c q' p' σ)
        ((leadingSet c q q' π).map (σ.prodCongr σ).toEmbedding) := by
  have hcol : ∀ x, c (σ⁻¹ x) = c x := hσ.inv
  have hpart : ∀ x, β (π⁻¹ x) = β x := fun x => (IsPreserving.inv hπ).part_eq x
  constructor
  · ext ⟨x, y⟩
    simp only [leadingSet, Finset.mem_union, Finset.mem_sdiff, mem_entries, Finset.mem_map_equiv,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, mul_inv_rev, Perm.mul_apply]
    simp only [← Perm.inv_def, hcol]
    by_cases hxy : c x < c y
    · simp only [hxy, true_and]
      rcases lt_trichotomy (β (σ⁻¹ y)) (β (σ⁻¹ x)) with h | h | h
      · have h1 := hq' _ _ h
        have h2 := hq (π⁻¹ (σ⁻¹ y)) (π⁻¹ (σ⁻¹ x)) (by rwa [hpart, hpart])
        tauto
      · have h1 := hsame (σ⁻¹ y) (σ⁻¹ x) h
        simp only [apply_inv_apply] at h1
        tauto
      · have h1 := lt_asymm (hq' _ _ h)
        have h2 := lt_asymm (hq (π⁻¹ (σ⁻¹ x)) (π⁻¹ (σ⁻¹ y)) (by rwa [hpart, hpart]))
        tauto
    · simp [hxy]
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h h'
    simp only [leadingSet, Finset.mem_sdiff, mem_entries, Finset.mem_map_equiv,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Perm.mul_apply] at h h'
    simp only [← Perm.inv_def, hcol] at h h'
    exact h.2 h'.1

omit [IsDomain R] in
/-- The roots of the leading sets multiply along the factorisation. -/
theorem rootProduct_leadingSet_mul (q q' p' σ π : Perm (Fin (n + 1))) (hσ : IsPreserving c σ)
    (hπ : IsPreserving (refine' c β) π) (hq : IsConcat β q) (hq' : IsConcat β q')
    (hsame : ∀ x y, β x = β y → (q' x < q' y ↔ p' (σ x) < p' (σ y))) :
    rootProduct (R := R) c a (leadingSet c q p' (σ * π)) =
      rootProduct c a (leadingSet c q' p' σ) *
        rename σ (rootProduct (R := R) c a (leadingSet c q q' π)) := by
  obtain ⟨h, hd⟩ := leadingSet_shuffle_mul q q' p' σ π hσ hπ hq hq' hsame
  rw [h, rename_rootProduct c a σ hσ]
  exact Finset.prod_union hd

end Layouts

end QuantumGroup.PositivityRoute.Young

end
