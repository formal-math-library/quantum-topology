import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.StandardModule
import Canon.Other.Proofs.Lemmas.Category.HomModule
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzl

/-!
# Standard modules through Jones–Wenzl idempotents

Where the Jones–Wenzl idempotents on at most `n` strands exist, they form a split family for the
`n`-strand object of the Temperley–Lieb category, and the standard module with `m` defects is
isomorphic to the morphisms from `m` to `n` points fixed by the idempotent on `m` strands.
-/

noncomputable section

namespace Canon.TL

open CategoryTheory Polynomial Sum

section Ring

variable {R : Type*} [CommRing R] {δ : R} {n m k : ℕ}

/-- A matching from `n` to `m` points forces `n + m` to be even. -/
theorem even_add_of_planarMatching (D : PlanarMatching n m) : Even (n + m) := by
  have := Gluing.sum_eq_zero_of_invariant D.partner_involutive D.partner_ne
    (f := fun _ => (1 : ZMod 2)) (fun _ => rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff_even] at this
  exact this

/-- A cap stacked under anything is capped. -/
theorem capAt_comp_mem_cappedSubmodule (i : Fin (m + 1))
    (v : TLCat.of δ m ⟶ TLCat.of δ n) :
    diagram δ (PlanarMatching.capAt i) ≫ v ∈ cappedSubmodule δ n (m + 2) := by
  induction (basis δ m n).mem_span v using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨D, rfl⟩ := h
    rw [basis_apply, diagram_comp_of_eq (PlanarMatching.capAt_comp i D).1
      (PlanarMatching.capAt_comp i D).2]
    exact Submodule.subset_span
      ⟨_, ⟨_, _, PlanarMatching.insertCap_partner_inl i D 0⟩, rfl⟩
  | zero => rw [Limits.comp_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Preadditive.comp_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [Linear.comp_smul, ← Category.comp_id (diagram δ (PlanarMatching.capAt i) ≫ x),
      ← Linear.comp_smul]
    exact Submodule.smul_mem _ (End.of (r • 𝟙 (TLCat.of δ n))) hx

/-- Stacking below a capped element keeps it capped. -/
theorem comp_mem_cappedSubmodule (a : TLCat.of δ m ⟶ TLCat.of δ m)
    {v : TLCat.of δ m ⟶ TLCat.of δ n} (hv : v ∈ cappedSubmodule δ n m) :
    a ≫ v ∈ cappedSubmodule δ n m := by
  induction (basis δ m m).mem_span a using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨D, rfl⟩ := h
    rw [basis_apply]
    by_cases hD : D = PlanarMatching.id m
    · rwa [hD, diagram_id, Category.id_comp]
    · obtain ⟨a, b, hab, hDab⟩ := PlanarMatching.exists_adjacent_of_ne_id D hD
      obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
      obtain ⟨i, D', hD'⟩ := exists_diagram_eq_capAt_comp (δ := δ) D hDab
      rw [hD', Category.assoc]
      exact capAt_comp_mem_cappedSubmodule i _
  | zero => rw [Limits.zero_comp]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Preadditive.add_comp]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [Linear.smul_comp, ← Category.comp_id (x ≫ v), ← Linear.comp_smul]
    exact Submodule.smul_mem _ (End.of (r • 𝟙 (TLCat.of δ n))) hx

/-- An element of the ideal of the generators stacked under anything is capped. -/
theorem comp_mem_cappedSubmodule_of_mem_span {x : TemperleyLieb δ m}
    (hx : x ∈ TwoSidedIdeal.span (Set.range (e δ (n := m)))) (v : TLCat.of δ m ⟶ TLCat.of δ n) :
    x.asHom ≫ v ∈ cappedSubmodule δ n m := by
  let K : TwoSidedIdeal (TemperleyLieb δ m) :=
    TwoSidedIdeal.mk' {x | ∀ w : TLCat.of δ m ⟶ TLCat.of δ n,
        x.asHom ≫ w ∈ cappedSubmodule δ n m}
      (fun w => by
        show (0 : TLCat.of δ m ⟶ TLCat.of δ m) ≫ w ∈ _
        rw [Limits.zero_comp]; exact Submodule.zero_mem _)
      (fun {a b} ha hb w => by
        show (a.asHom + b.asHom) ≫ w ∈ _
        rw [Preadditive.add_comp]; exact Submodule.add_mem _ (ha w) (hb w))
      (fun {a} ha w => by
        show (-a.asHom) ≫ w ∈ _
        rw [Preadditive.neg_comp]; exact Submodule.neg_mem _ (ha w))
      (fun {a b} hb w => by
        show (b.asHom ≫ a.asHom) ≫ w ∈ _
        rw [Category.assoc]; exact hb _)
      (fun {a b} ha w => by
        show (b.asHom ≫ a.asHom) ≫ w ∈ _
        rw [Category.assoc]; exact comp_mem_cappedSubmodule _ (ha w))
  have hxK : x ∈ K := TwoSidedIdeal.span_le.2 ?_ hx
  · exact (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x).1 hxK v
  · rintro _ ⟨i, rfl⟩
    refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 fun w => ?_
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by have := i.isLt; omega⟩
    show (e δ i : TLCat.of δ (l + 2) ⟶ TLCat.of δ (l + 2)) ≫ w ∈ _
    rw [← capAt_cupAt, Category.assoc]
    exact capAt_comp_mem_cappedSubmodule i _

/-- An element killed by the generators kills the capped submodule. -/
theorem comp_eq_zero_of_mem_cappedSubmodule {f : TemperleyLieb δ m} (hf : IsJonesWenzl f)
    {v : TLCat.of δ m ⟶ TLCat.of δ n} (hv : v ∈ cappedSubmodule δ n m) : f.asHom ≫ v = 0 := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨D, ⟨a, b, hab⟩, rfl⟩ := h
    exact comp_diagram_eq_zero (fun i => hf.e_mul i) D hab
  | zero => exact Limits.comp_zero
  | add x y _ _ hx hy => rw [Preadditive.comp_add, hx, hy, add_zero]
  | smul r x _ hx =>
    show f.asHom ≫ x ≫ r.asHom = 0
    rw [← Category.assoc, hx, Limits.zero_comp]

/-- The map that composes with a Jones–Wenzl idempotent. -/
def toFixedHom (δ : R) (n : ℕ) {f : TemperleyLieb δ m} (hf : IsJonesWenzl f) :
    (TLCat.of δ m ⟶ TLCat.of δ n) →ₗ[TemperleyLieb δ n]
      fixedHom f.asHom (TLCat.of δ n) where
  toFun v := ⟨f.asHom ≫ v, by
    have h : f.asHom ≫ f.asHom = f.asHom := hf.isIdempotentElem.eq
    rw [mem_fixedHom, ← Category.assoc, h]⟩
  map_add' v w := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)
  map_smul' a v := Subtype.ext (Category.assoc _ _ _).symm

/-- The kernel of the map to morphisms fixed by a Jones–Wenzl idempotent is the capped submodule. -/
theorem ker_toFixedHom {f : TemperleyLieb δ m} (hf : IsJonesWenzl f) :
    LinearMap.ker (toFixedHom δ n hf) = cappedSubmodule δ n m := by
  ext v
  refine ⟨fun hv => ?_, fun hv => Subtype.ext (comp_eq_zero_of_mem_cappedSubmodule hf hv)⟩
  have h0 : f.asHom ≫ v = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hv)
  have h := comp_mem_cappedSubmodule_of_mem_span hf.one_sub_mem v
  change (𝟙 (TLCat.of δ m) - f.asHom) ≫ v ∈ _ at h
  rwa [Preadditive.sub_comp, Category.id_comp, h0, sub_zero] at h

/-- The map to morphisms fixed by a Jones–Wenzl idempotent is surjective. -/
theorem toFixedHom_surjective {f : TemperleyLieb δ m} (hf : IsJonesWenzl f) :
    Function.Surjective (toFixedHom δ n hf) :=
  fun w => ⟨w, Subtype.ext w.2⟩

/-- The standard module as morphisms fixed by the Jones–Wenzl idempotent. -/
def standardModuleEquiv (δ : R) (n : ℕ) {f : TemperleyLieb δ m} (hf : IsJonesWenzl f) :
    StandardModule δ n m ≃ₗ[TemperleyLieb δ n] fixedHom f.asHom (TLCat.of δ n) :=
  (Submodule.quotEquivOfEq _ _ (ker_toFixedHom hf).symm).trans
    ((toFixedHom δ n hf).quotKerEquivOfSurjective (toFixedHom_surjective hf))

/-- Completeness: let `P` be subspaces of endomorphisms closed under conjugation by arbitrary
morphisms. If for every `l ≤ n` some element congruent to `1` modulo the ideal of the generators
lies in `P l`, then all these identities lie in `P`. -/
theorem id_mem_of_exists_one_sub_mem (P : ∀ l, Submodule R (TLCat.of δ l ⟶ TLCat.of δ l))
    (hP : ∀ (l p : ℕ) (a : TLCat.of δ l ⟶ TLCat.of δ p) (b : TLCat.of δ p ⟶ TLCat.of δ l)
      (x : TLCat.of δ p ⟶ TLCat.of δ p), x ∈ P p → a ≫ x ≫ b ∈ P l)
    (hw : ∀ l ≤ n, ∃ w : TemperleyLieb δ l,
      1 - w ∈ TwoSidedIdeal.span (Set.range (e δ (n := l))) ∧ w.asHom ∈ P l) :
    ∀ l ≤ n, 𝟙 (TLCat.of δ l) ∈ P l := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl
    let J : TwoSidedIdeal (TemperleyLieb δ l) :=
      TwoSidedIdeal.mk' {x | x.asHom ∈ P l} (P l).zero_mem
        (fun {a b} ha hb => (P l).add_mem ha hb) (fun {a} ha => (P l).neg_mem ha)
        (fun {a b} (hb : b.asHom ∈ P l) => show b.asHom ≫ a.asHom ∈ P l by
          simpa using hP l l (𝟙 _) a.asHom b.asHom hb)
        (fun {a b} (ha : a.asHom ∈ P l) => show b.asHom ≫ a.asHom ∈ P l by
          simpa using hP l l b.asHom (𝟙 _) a.asHom ha)
    obtain ⟨w, hw1, hw2⟩ := hw l hl
    have hJ : 1 - w ∈ J := by
      refine TwoSidedIdeal.span_le.2 ?_ hw1
      rintro _ ⟨i, rfl⟩
      refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 ?_
      obtain ⟨p, rfl⟩ : ∃ p, l = p + 2 := ⟨l - 2, by have := i.isLt; omega⟩
      show (e δ i : TLCat.of δ (p + 2) ⟶ TLCat.of δ (p + 2)) ∈ P (p + 2)
      rw [← capAt_cupAt, ← Category.id_comp (diagram δ (PlanarMatching.cupAt i))]
      exact hP _ _ _ _ _ (ih p (by omega) (by omega))
    have h1 : 𝟙 (TLCat.of δ l) - w.asHom ∈ P l :=
      (TwoSidedIdeal.mem_mk' {x : TemperleyLieb δ l | x.asHom ∈ P l} _ _ _ _ _ _).1 hJ
    simpa using (P l).add_mem h1 hw2

end Ring

section Field

variable {k : Type*} [Field k] {δ : k}

/-- There are diagrams from `m` to `m + 2 * p` points with a left inverse up to a non-zero
scalar. -/
theorem exists_comp_eq_smul_id (hδ : δ ≠ 0) (m : ℕ) : ∀ p,
    ∃ (v : TLCat.of δ m ⟶ TLCat.of δ (m + 2 * p)) (u : TLCat.of δ (m + 2 * p) ⟶ TLCat.of δ m)
      (c : k), c ≠ 0 ∧ v ≫ u = c • 𝟙 (TLCat.of δ m)
  | 0 => ⟨𝟙 _, 𝟙 _, 1, one_ne_zero, by rw [Category.id_comp, one_smul]; rfl⟩
  | p + 1 => by
    obtain ⟨v, u, c, hc, huv⟩ := exists_comp_eq_smul_id hδ m p
    refine ⟨v ≫ diagram δ (PlanarMatching.cupAt 0), diagram δ (PlanarMatching.capAt 0) ≫ u,
      δ * c, mul_ne_zero hδ hc, ?_⟩
    rw [Category.assoc, ← Category.assoc (diagram δ (PlanarMatching.cupAt 0)),
      cupAt_capAt_self, Linear.smul_comp, Category.id_comp, Linear.comp_smul, huv, smul_smul]

variable {n : ℕ}

/-- The Jones–Wenzl idempotents on at most `n` strands. -/
def jonesWenzlFamily (δ : k) (n : ℕ) (l : Fin (n + 1)) :
    TLCat.of δ (l : ℕ) ⟶ TLCat.of δ (l : ℕ) :=
  (jonesWenzl δ (l : ℕ)).asHom

variable (hu : ∀ j : ℕ, 1 ≤ j → j < n → IsUnit ((Chebyshev.S k j).eval δ))
include hu

/-- The recursive family consists of Jones–Wenzl idempotents. -/
theorem isJonesWenzl_jonesWenzlFamily (l : Fin (n + 1)) :
    IsJonesWenzl (jonesWenzl δ (l : ℕ)) :=
  isJonesWenzl_jonesWenzl fun j h1 h2 => hu j h1 (by omega)

/-- The identity of `l ≤ n` strands is a combination of maps through the idempotents. -/
theorem id_mem_span (l : ℕ) (hl : l ≤ n) :
    𝟙 (TLCat.of δ l) ∈ Submodule.span k {x : TLCat.of δ l ⟶ TLCat.of δ l |
      ∃ (i : Fin (n + 1)) (v : TLCat.of δ l ⟶ TLCat.of δ (i : ℕ))
        (u : TLCat.of δ (i : ℕ) ⟶ TLCat.of δ l), x = v ≫ jonesWenzlFamily δ n i ≫ u} := by
  refine id_mem_of_exists_one_sub_mem (n := n)
    (fun l => Submodule.span k {x : TLCat.of δ l ⟶ TLCat.of δ l |
      ∃ (i : Fin (n + 1)) (v : TLCat.of δ l ⟶ TLCat.of δ (i : ℕ))
        (u : TLCat.of δ (i : ℕ) ⟶ TLCat.of δ l), x = v ≫ jonesWenzlFamily δ n i ≫ u}) ?_
    (fun l hl => ⟨jonesWenzl δ l, (isJonesWenzl_jonesWenzlFamily hu ⟨l, by omega⟩).one_sub_mem,
      Submodule.subset_span ⟨⟨l, by omega⟩, 𝟙 _, 𝟙 _, by simp [jonesWenzlFamily]⟩⟩) l hl
  intro l p a b x hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, v, u, rfl⟩ := h
    exact Submodule.subset_span ⟨i, a ≫ v, u ≫ b, by simp⟩
  | zero => rw [Limits.zero_comp, Limits.comp_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [Preadditive.add_comp, Preadditive.comp_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [Linear.smul_comp, Linear.comp_smul]; exact Submodule.smul_mem _ r hx

/-- The Jones–Wenzl idempotents form a split family for `n` points. -/
theorem isSplitFamily_jonesWenzlFamily :
    IsSplitFamily k (fun l : Fin (n + 1) => TLCat.of δ (l : ℕ)) (jonesWenzlFamily δ n)
      (TLCat.of δ n) where
  idem l := (isJonesWenzl_jonesWenzlFamily hu l).isIdempotentElem.eq
  orth i j hij g := by
    induction (basis δ (i : ℕ) (j : ℕ)).mem_span g using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨D, rfl⟩ := h
      rw [basis_apply]
      rcases Nat.lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
      · obtain ⟨a, b, _, hab⟩ := PlanarMatching.exists_adjacent_of_lt D.reflect hlt
        have := diagram_comp_eq_zero (δ := δ) (f := jonesWenzlFamily δ n j)
          (fun l => (isJonesWenzl_jonesWenzlFamily hu j).mul_e l) D (a := a) (b := b)
          (by simpa using congrArg Sum.swap hab)
        rw [this, Limits.comp_zero]
      · obtain ⟨a, b, _, hab⟩ := PlanarMatching.exists_adjacent_of_lt D hlt
        have := comp_diagram_eq_zero (δ := δ) (f := jonesWenzlFamily δ n i)
          (fun l => (isJonesWenzl_jonesWenzlFamily hu i).e_mul l) D hab
        rw [← Category.assoc, this, Limits.zero_comp]
    | zero => rw [Limits.zero_comp, Limits.comp_zero]
    | add x y _ _ hx hy => rw [Preadditive.add_comp, Preadditive.comp_add, hx, hy, add_zero]
    | smul r x _ hx => rw [Linear.smul_comp, Linear.comp_smul, hx, smul_zero]
  scalar i g := by
    have hc := (isJonesWenzl_jonesWenzlFamily hu i).isInternalClasp
    refine ⟨idCoeff (End.of g), ?_⟩
    have h1 := hc.mul_eq' (End.of g)
    have h2 := hc.mul_self
    rw [End.mul_def] at h1 h2
    show (jonesWenzl δ i).asHom ≫ g ≫ (jonesWenzl δ i).asHom = _
    calc (jonesWenzl δ i).asHom ≫ g ≫ (jonesWenzl δ i).asHom
        = ((jonesWenzl δ i).asHom ≫ g) ≫ (jonesWenzl δ i).asHom := (Category.assoc _ _ _).symm
      _ = (idCoeff (End.of g) • jonesWenzlFamily δ n i) ≫ (jonesWenzl δ i).asHom :=
          congrArg (· ≫ (jonesWenzl δ i).asHom) h1
      _ = idCoeff (End.of g) • jonesWenzlFamily δ n i := by
          rw [Linear.smul_comp]
          exact congrArg _ h2
  complete := id_mem_span hu n le_rfl

/-- The fixed morphisms are non-zero when `n - l` is even and `δ` is non-zero. -/
theorem fixedHom_ne_bot (hδ : δ ≠ 0) (l : Fin (n + 1)) (hpar : Even ((l : ℕ) + n)) :
    fixedHom (jonesWenzlFamily δ n l) (TLCat.of δ n) ≠ ⊥ := by
  have hl := l.isLt
  obtain ⟨p, hp⟩ : ∃ p, n = (l : ℕ) + 2 * p := by
    obtain ⟨q, hq⟩ := hpar
    exact ⟨q - l, by omega⟩
  obtain ⟨v, u, c, hc, huv⟩ := exists_comp_eq_smul_id hδ (l : ℕ) p
  have hf := isJonesWenzl_jonesWenzlFamily hu l
  intro hbot
  have hX : TLCat.of δ ((l : ℕ) + 2 * p) = TLCat.of δ n := by rw [← hp]
  have hmem : jonesWenzlFamily δ n l ≫ v ≫ eqToHom hX ∈
      fixedHom (jonesWenzlFamily δ n l) (TLCat.of δ n) := by
    have h : jonesWenzlFamily δ n l ≫ jonesWenzlFamily δ n l = jonesWenzlFamily δ n l :=
      hf.isIdempotentElem.eq
    rw [mem_fixedHom, ← Category.assoc, h]
  rw [hbot, Submodule.mem_bot] at hmem
  have h := congrArg (· ≫ eqToHom hX.symm ≫ u) hmem
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Limits.zero_comp, huv, Linear.comp_smul, Category.comp_id] at h
  have h' : idCoeff (c • jonesWenzl δ (l : ℕ)) = 0 := (congrArg idCoeff h).trans (map_zero _)
  rw [map_smul, hf.idCoeff_eq_one, smul_eq_mul, mul_one] at h'
  exact hc h'

omit hu in
/-- Fixed morphisms exist only if `n - l` is even. -/
theorem even_of_fixedHom_ne_bot (l : Fin (n + 1))
    (h : fixedHom (jonesWenzlFamily δ n l) (TLCat.of δ n) ≠ ⊥) : Even ((l : ℕ) + n) := by
  obtain ⟨w, _, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  by_contra hodd
  have : IsEmpty (PlanarMatching (l : ℕ) n) := ⟨fun D => hodd (even_add_of_planarMatching D)⟩
  exact hw (by rw [← (basis δ (l : ℕ) n).sum_repr w]; simp)

end Field

end Canon.TL
