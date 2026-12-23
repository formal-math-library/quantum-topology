/-
Cabling systems in the theory of colourings.
-/
import Canon.Models.FurtherNotions.SymmetrizedColouring

/-!
# Cabling systems in the theory of colourings

In the theory of colourings the symmetrised homology of a cable consists of functions on multisets
of colours.  Further strands of one fixed colour fill these multisets up.  This gives a cabling
directed system at every class, one for each colour.

## Main results

* `FurtherNotions.StrandValues.fillSyms`: the multisets filled up with one colour.
* `FurtherNotions.StrandValues.exists_cablingSystem`: the systems.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna FloerLinks.ColouringTheory

noncomputable section

namespace FurtherNotions.StrandValues

variable {C : Type} {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  (T : Knot.Tube L)

/-- A multiset of colours, filled up with copies of the colour `y`. -/
def fillSym (y : C) {n n' : ℕ} (h : n ≤ n') (s : Sym C n) : Sym C n' :=
  ⟨s.1 + Multiset.replicate (n' - n) y, by simp [h]⟩

/-- The multiset of the values of a function that is `y` at all further arguments. -/
theorem valueSym_eq_fillSym {y : C} {n n' : ℕ} (h : n ≤ n') (f : Fin n' → C)
    (hf : ∀ x : Fin n', n ≤ x → f x = y) :
    valueSym f = fillSym y h (valueSym fun x => f (x.castLE h)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine Subtype.ext ?_
  have e (n : ℕ) (g : Fin n → C) : (valueSym g).1 = List.ofFn g := by
    simp [valueSym, List.ofFn_eq_map]
  change (valueSym f).1 = (valueSym _).1 + _
  rw [e, e, List.ofFn_add, ← Multiset.coe_add]
  refine congrArg₂ _ rfl ?_
  rw [Nat.add_sub_cancel_left, ← Multiset.coe_replicate, ← List.ofFn_const]
  exact congrArg _ (congrArg _ (funext fun x => hf _ (by simp)))

variable {k k' : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The multisets of the colours of a cable, the further strands having the colour `y`. -/
def fillSyms (y : C) (h : k ≤ k') (s : ∀ i, Sym C (k.1 i) × Sym C (k.2 i)) (i : Fin m) :
    Sym C (k'.1 i) × Sym C (k'.2 i) :=
  (fillSym y (h.1 i) (s i).1, fillSym y (h.2 i) (s i).2)

/-- A colouring that gives a new pair the colour `y`. -/
theorem colourSyms_eq_fillSyms {y : C} {i : Fin m} (h : k ≤ addPair k i)
    {ψ : Strand (addPair k i) → C} (hψ : ∀ b, ψ (Strand.born k i b) = y) :
    colourSyms ψ = fillSyms y h (colourSyms (ψ ∘ Strand.old i)) := by
  refine funext fun j => Prod.ext (valueSym_eq_fillSym (h.1 j) _ fun x hx => ?_)
    (valueSym_eq_fillSym (h.2 j) _ fun x hx => ?_)
  · rcases Strand.old_or_born (⟨j, .inl x⟩ : Strand (addPair k i)) with ⟨⟨j', x' | x'⟩, e⟩ | ⟨b, e⟩
    · cases e
      exact absurd x'.2 hx.not_gt
    · cases e
    · exact (congrArg ψ e).trans (hψ b)
  · rcases Strand.old_or_born (⟨j, .inr x⟩ : Strand (addPair k i)) with ⟨⟨j', x' | x'⟩, e⟩ | ⟨b, e⟩
    · cases e
    · cases e
      exact absurd x'.2 hx.not_gt
    · exact (congrArg ψ e).trans (hψ b)

/-- Nothing is added to a cable of the same size. -/
theorem fillSyms_self (y : C) (s : ∀ i, Sym C (k.1 i) × Sym C (k.2 i)) :
    fillSyms y le_rfl s = s :=
  funext fun i => Prod.ext (Subtype.ext (by simp [fillSyms, fillSym]))
    (Subtype.ext (by simp [fillSyms, fillSym]))

/-- Strands added twice. -/
theorem fillSyms_fillSyms {k'' : (Fin m → ℕ) × (Fin m → ℕ)} (y : C) (h : k ≤ k') (h' : k' ≤ k'')
    (s : ∀ i, Sym C (k.1 i) × Sym C (k.2 i)) :
    fillSyms y h' (fillSyms y h s) = fillSyms y (h.trans h') s := by
  have e {n n' n'' : ℕ} (h : n ≤ n') (h' : n' ≤ n'') (s : Sym C n) :
      fillSym y h' (fillSym y h s) = fillSym y (h.trans h') s := by
    refine Subtype.ext ((add_assoc _ _ _).trans (congrArg (s.1 + ·) ?_))
    rw [← Multiset.replicate_add]
    congr 1
    omega
  exact funext fun i => Prod.ext (e (h.1 i) (h'.1 i) _) (e (h.2 i) (h'.2 i) _)

open Classical in
/-- The colouring of a cable with a further pair that has the colour `y`. -/
def extendColours (χ : Strand k → C) (y : C) (i : Fin m) (a : Strand (addPair k i)) : C :=
  if h : ∃ b, Strand.old i b = a then χ h.choose else y

/-- The colours of the old strands. -/
theorem extendColours_old (χ : Strand k → C) (y : C) {i : Fin m} :
    extendColours χ y i ∘ Strand.old i = χ := funext fun b => by
  have h : ∃ b', Strand.old i b' = Strand.old i b := ⟨b, rfl⟩
  exact (dif_pos h).trans (congrArg χ (Strand.old_injective h.choose_spec))

/-- The colours of the new pair. -/
theorem extendColours_born (χ : Strand k → C) (y : C) {i : Fin m} (b : Bool) :
    extendColours χ y i (Strand.born k i b) = y :=
  dif_neg fun h => Strand.old_ne_born _ _ h.choose_spec

/-- One colouring, with one colour on the new pair. -/
theorem pairValues_single [Fintype C] [DecidableEq C] {R : Type} [CommRing R] (i : Fin m) (y : C)
    (χ : Strand k → C) :
    pairValues k i (Pi.single y (1 : R)) (Pi.single χ 1) =
      Pi.single (extendColours χ y i) 1 := by
  funext ψ
  by_cases h : ψ = extendColours χ y i
  · subst h
    simp [pairValues, extendColours_born, extendColours_old]
  · rw [Pi.single_eq_of_ne h]
    refine ite_eq_right_iff.2 fun e => ?_
    by_contra h'
    have h1 : ψ (Strand.born k i true) = y := by
      by_contra h1
      exact h' (by rw [Pi.single_eq_of_ne h1, zero_mul])
    have h2 : ψ ∘ Strand.old i = χ := by
      by_contra h2
      exact h' (by rw [Pi.single_eq_of_ne h2, mul_zero])
    refine h (funext fun a => ?_)
    rcases Strand.old_or_born a with ⟨b, rfl⟩ | ⟨_ | _, rfl⟩
    · exact (congrFun h2 b).trans (congrFun (extendColours_old χ y) b).symm
    · exact (e.symm.trans h1).trans (extendColours_born χ y _).symm
    · exact h1.trans (extendColours_born χ y _).symm

section Sums

variable [Fintype C] [DecidableEq C] {R : Type} [CommRing R]

/-- Linear maps that agree on point masses are equal. -/
theorem eq_of_apply_single {X M : Type*} [Finite X] [DecidableEq X] [AddCommGroup M] [Module R M]
    {f g : (X → R) →ₗ[R] M} (h : ∀ x, f (Pi.single x 1) = g (Pi.single x 1)) : f = g :=
  LinearMap.pi_ext' fun x => LinearMap.ext_ring (h x)

/-- A new pair of colour `y` fills up the multisets of colours. -/
theorem fibreSum_pairValues (y : C) {i : Fin m} (h : k ≤ addPair k i) (u : (Strand k → C) → R) :
    fibreSum R colourSyms (pairValues k i (Pi.single y 1) u) =
      fibreSum R (fillSyms y h) (fibreSum R colourSyms u) := by
  refine LinearMap.congr_fun (f := fibreSum R colourSyms ∘ₗ pairValues k i (Pi.single y 1))
    (g := fibreSum R (fillSyms y h) ∘ₗ fibreSum R colourSyms) (eq_of_apply_single fun χ => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pairValues_single, fibreSum_single,
    fibreSum_single, fibreSum_single, colourSyms_eq_fillSyms h (extendColours_born χ y),
    extendColours_old]

end Sums

/-- **Cabling systems exist** in the theory of colourings: one for each colour `y`, whose arrows
give the further strands the colour `y`. -/
theorem exists_cablingSystem [Fintype C] [DecidableEq C] {R : Type} [CommRing R] (y : C)
    (α : Fin m → ℤ) :
    ∃ S : CablingSystem (colouringTheory C R) T α, ∀ (c : Multiplicity α) (i : Fin m) u,
      S.map c (c.addPair i) (c.le_addPair i)
          (SymmetrizedCable.mk _ T c.1 ((strandValuesEquiv C R T c.1).symm u)) =
        SymmetrizedCable.mk _ T (addPair c.1 i) ((strandValuesEquiv C R T (addPair c.1 i)).symm
          (pairValues c.1 i (Pi.single y 1) u)) := by
  choose e he using fun k => exists_symmetrizedCable_equiv (C := C) (R := R) T k
  have he' : ∀ k u, e k (SymmetrizedCable.mk _ T k ((strandValuesEquiv C R T k).symm u)) =
      fibreSum R colourSyms u := fun k u => funext fun s => by
    refine (he k _ s).trans ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    refine Finset.sum_congr (by ext χ; simp) fun χ _ => ?_
    exact congrFun ((strandValuesEquiv C R T k).apply_symm_apply u) χ
  let φ (c c' : Multiplicity α) (h : c ≤ c') :
      SymmetrizedCable (colouringTheory C R) T c.1 →ₗ[R]
        SymmetrizedCable (colouringTheory C R) T c'.1 :=
    (e c'.1).symm.toLinearMap ∘ₗ fibreSum R (fillSyms y h) ∘ₗ (e c.1).toLinearMap
  have hφ : ∀ (c : Multiplicity α) (i : Fin m) u,
      φ c (c.addPair i) (c.le_addPair i)
          (SymmetrizedCable.mk _ T c.1 ((strandValuesEquiv C R T c.1).symm u)) =
        SymmetrizedCable.mk _ T (addPair c.1 i) ((strandValuesEquiv C R T (addPair c.1 i)).symm
          (pairValues c.1 i (Pi.single y 1) u)) := fun c i u =>
    (LinearEquiv.symm_apply_eq _).2 ((congrArg (fibreSum R (fillSyms y (c.le_addPair i)))
      (he' c.1 u)).trans ((fibreSum_pairValues y (c.le_addPair i) u).symm.trans (he' _ _).symm))
  have hdir : DirectedSystem _ fun c c' h => φ c c' h := by
    refine ⟨fun c v => (LinearEquiv.symm_apply_eq _).2 ?_, fun c'' c' c h h' v =>
      congrArg (e c''.1).symm ?_⟩
    · refine LinearMap.congr_fun (f := fibreSum R (fillSyms y (le_refl c.1))) (g := LinearMap.id)
        (eq_of_apply_single fun s => ?_) (e c.1 v)
      rw [fibreSum_single, fillSyms_self]
      rfl
    · refine (congrArg (fibreSum R (fillSyms y h')) ((e c'.1).apply_symm_apply _)).trans ?_
      refine LinearMap.congr_fun (f := fibreSum R (fillSyms y h') ∘ₗ fibreSum R (fillSyms y h))
        (g := fibreSum R (fillSyms y (h.trans h'))) (eq_of_apply_single fun s => ?_) (e c.1 v)
      rw [LinearMap.comp_apply, fibreSum_single, fibreSum_single, fibreSum_single,
        fillSyms_fillSyms]
  refine ⟨⟨φ, hdir, fun c i h => ?_⟩, hφ⟩
  obtain ⟨f, hf, h'⟩ := exists_isAnnulusMap T (k := c.1) i (x := Pi.single y (1 : R)) (by simp)
  have hf' : f = φ c (c.addPair i) h := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    have := (h' (strandValuesEquiv C R T c.1 v)).trans (hφ c i _).symm
    rwa [LinearEquiv.symm_apply_apply] at this
  exact Lasagna.isAnnulusMap_iff.1 (hf' ▸ hf)

end FurtherNotions.StrandValues

end
