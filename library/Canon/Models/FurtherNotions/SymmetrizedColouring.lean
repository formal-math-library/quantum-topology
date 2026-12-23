/-
The cabling system in the theory of colourings.
-/
import Canon.Lemmas.Lasagna.CablingSystem.Composite
import Canon.Lemmas.FurtherNotions.Lasagna.StrandValues
import Canon.Lemmas.StatementNotions.PairInsertion.Colours
import Canon.Models.StatementNotions.Shapes.DottedAnnuli
import Canon.Models.StraightBraid

/-!
# The cabling system in the theory of colourings

In the theory of colourings the braids of a cable permute the colours of its strands.  So the
symmetrised homology consists of the functions on the multisets of colours, one for each component
and direction.  A dotted annulus gives the two new strands one colour, with a weight.

## Main results

* `FurtherNotions.StrandValues.exists_symmetrizedCable_equiv`: the isomorphism.
* `FurtherNotions.StrandValues.finrank_symmetrizedCable`: the dimension.
* `FurtherNotions.StrandValues.isAnnulusMap_iff`, `FurtherNotions.StrandValues.exists_isAnnulusMap`: the
  maps of dotted annuli.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna FloerLinks.ColouringTheory

noncomputable section

namespace FurtherNotions.StrandValues

variable {C : Type} {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))

section Symmetrized

variable [Finite C]

/-- **The symmetrised cable in the theory of colourings**: the functions on the multisets of colours
of the strands of each component and direction. -/
theorem exists_symmetrizedCable_equiv {R : Type} [CommRing R] :
    ∃ e : SymmetrizedCable (colouringTheory C R) T k ≃ₗ[R]
        ((∀ i, Sym C (k.1 i) × Sym C (k.2 i)) → R),
      ∀ x s, e (SymmetrizedCable.mk _ T k x) s =
        ∑ᶠ χ ∈ {χ : Strand k → C | colourSyms χ = s}, strandValues C R T k x χ := by
  classical
  have := Fintype.ofFinite C
  let A := colouringTheory C R
  let Q := ∀ i, Sym C (k.1 i) × Sym C (k.2 i)
  let q : (Strand k → C) → Q := colourSyms
  let Φ : (⨁ d, A.space (cable T k) d) →ₗ[R] (Q → R) := fibreSum R q ∘ₗ strandValues C R T k
  have hsurj : Function.Surjective Φ :=
    (fibreSum_surjective colourSyms_surjective).comp (strandValuesEquiv C R T k).surjective
  have hker : Submodule.span R (cableBraidRelators A T k) = LinearMap.ker Φ := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
    · rintro _ ⟨b, E, d, v, hE, rfl⟩
      refine LinearMap.mem_ker.2 ((map_sub Φ _ _).trans (sub_eq_zero.2 (funext fun s => ?_)))
      refine (Finset.sum_bij' (fun χ _ => χ ∘ b.perm.onStrands)
        (fun χ _ => χ ∘ b.perm.onStrands.symm) (fun χ hχ => ?_) (fun χ hχ => ?_) (fun χ _ => ?_)
        (fun χ _ => ?_) fun χ _ => ?_).symm
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (colourSyms_comp χ b.perm).trans
          (Finset.mem_filter.1 hχ).2⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Eq.trans ?_ (Finset.mem_filter.1 hχ).2⟩
        refine (colourSyms_comp _ b.perm).symm.trans (congrArg _ (funext fun a => ?_))
        simp
      · exact funext fun a => congrArg χ (by simp)
      · exact funext fun a => congrArg χ (by simp)
      · exact strandValues_braid hE d v χ
    · have h := ker_fibreSum_le (R := R) (q := q)
        (S := (Submodule.span R (cableBraidRelators A T k)).map (strandValues C R T k))
        (fun χ ψ hχ => ?_) (LinearMap.mem_ker.1 hx)
      · obtain ⟨y, hy, e⟩ := h
        exact strandValues_injective T k e ▸ hy
      · obtain ⟨σ, rfl⟩ := exists_perm_of_colourSyms_eq hχ
        obtain ⟨b, hb⟩ := exists_cableBraid_perm σ
        obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
        obtain ⟨v, hv⟩ := exists_strandValues_eq T k (R := R) (Pi.single (χ ∘ σ.onStrands) 1)
        refine ⟨_, neg_mem (Submodule.subset_span ⟨b, E, 0, v, hE, rfl⟩), ?_⟩
        rw [neg_sub, map_sub, hv]
        refine congrArg (· - _) (funext fun φ => (strandValues_braid hE 0 v φ).trans ?_)
        rw [hv, hb, Pi.single_apply, Pi.single_apply]
        refine if_congr ⟨fun h => funext fun a => ?_, fun h => by rw [h]⟩ rfl rfl
        simpa using congrFun h (σ.onStrands.symm a)
  refine ⟨(Submodule.quotEquivOfEq _ _ hker).trans (Φ.quotKerEquivOfSurjective hsurj),
    fun x s => ?_⟩
  refine Eq.trans (b := Φ x s) rfl ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  exact Finset.sum_congr (by ext χ; simp [q]) fun _ _ => rfl

/-- **The dimension of the symmetrised cable** in the theory of colourings: for each component and
direction, the number of multisets of as many colours as there are copies. -/
theorem finrank_symmetrizedCable (F : Type) [Field F] :
    Module.finrank F (SymmetrizedCable (colouringTheory C F) T k) =
      ∏ i, (Nat.card C).multichoose (k.1 i) * (Nat.card C).multichoose (k.2 i) := by
  classical
  have := Fintype.ofFinite C
  obtain ⟨e, -⟩ := exists_symmetrizedCable_equiv (C := C) (R := F) T k
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_pi]
  simp [Sym.card_sym_eq_multichoose]

end Symmetrized

section Annuli

/-- A permutation of the old strands, the new pair being kept. -/
def extendPerm {k : (Fin m → ℕ) × (Fin m → ℕ)} (i : Fin m) (σ : CablePerm k) :
    CablePerm (addPair k i) := fun j =>
  ((σ j).1.viaEmbedding (Fin.castLEEmb (Strand.le_addPair k i j).1),
    (σ j).2.viaEmbedding (Fin.castLEEmb (Strand.le_addPair k i j).2))

variable {k}

/-- The extended permutation moves the old strands as the given one does. -/
theorem extendPerm_old {i : Fin m} (σ : CablePerm k) (a : Strand k) :
    (extendPerm i σ).onStrands (Strand.old i a) = Strand.old i (σ.onStrands a) := by
  obtain ⟨j, x | x⟩ := a
  · exact congrArg (Sigma.mk j) (congrArg Sum.inl (Equiv.Perm.viaEmbedding_apply (σ j).1 _ x))
  · exact congrArg (Sigma.mk j) (congrArg Sum.inr (Equiv.Perm.viaEmbedding_apply (σ j).2 _ x))

/-- The extended permutation fixes the two new strands. -/
theorem extendPerm_born {i : Fin m} (σ : CablePerm k) (b : Bool) :
    (extendPerm i σ).onStrands (Strand.born k i b) = Strand.born k i b := by
  cases b
  · refine congrArg (Sigma.mk i) (congrArg Sum.inr
      (Equiv.Perm.viaEmbedding_apply_of_notMem (σ i).2 _ _ ?_))
    rintro ⟨x, hx⟩
    exact x.2.ne (congrArg Fin.val hx)
  · refine congrArg (Sigma.mk i) (congrArg Sum.inl
      (Equiv.Perm.viaEmbedding_apply_of_notMem (σ i).1 _ _ ?_))
    rintro ⟨x, hx⟩
    exact x.2.ne (congrArg Fin.val hx)

variable [Fintype C] [DecidableEq C] {R : Type} [CommRing R]

/-- A function of the colours of the old strands and of one colour on the new pair. -/
def pairValues (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) (x : C → R) :
    ((Strand k → C) → R) →ₗ[R] ((Strand (addPair k i) → C) → R) where
  toFun u ψ := if ψ (Strand.born k i true) = ψ (Strand.born k i false) then
    x (ψ (Strand.born k i true)) * u (ψ ∘ Strand.old i) else 0
  map_add' u v := funext fun ψ => by simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c u := funext fun ψ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- The class of an annulus with a label of the round unknot: the two new strands get one colour,
weighted by the values of the label. -/
theorem mk_pairValues {i : Fin m}
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))} (hE : E.IsDottedAnnulus T i)
    (y : (colouringTheory C R).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1)) (d : ℤ × ℤ)
    (v : (colouringTheory C R).space (cable T k) d) :
    letI := optionOrder Unit
    SymmetrizedCable.mk _ T (addPair k i) ((strandValuesEquiv C R T (addPair k i)).symm
        (pairValues k i (fun z => values C R roundUnknot _ y (LocallyConstant.const _ z))
          (strandValues C R T k (DirectSum.of (fun p => (colouringTheory C R).space (cable T k) p)
            d v)))) =
      SymmetrizedCable.mk _ T (addPair k i)
        (DirectSum.of (fun p => (colouringTheory C R).space (cable T (addPair k i)) p)
          (E.surface.degree 1 fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d)
          ((colouringTheory C R).evaluate E
            (fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d)
            fun b => match b with
            | none => y
            | some () => v)) := by
  refine congrArg (SymmetrizedCable.mk _ T (addPair k i))
    ((LinearEquiv.symm_apply_eq _).2 (funext fun ψ => ?_))
  refine Eq.trans ?_ (strandValues_of T (addPair k i) _ _ ψ).symm
  refine Eq.trans ?_ (StatementNotions.values_dottedAnnulus hE rfl _).symm
  rw [Equiv.apply_symm_apply]
  exact if_congr Iff.rfl (congrArg _ (strandValues_of T k d v _)) rfl

/-- **The maps of dotted annuli** in the theory of colourings: the two new strands get one colour,
with weights whose sum is `1`. -/
theorem isAnnulusMap_iff {i : Fin m}
    {f : SymmetrizedCable (colouringTheory C R) T k →ₗ[R]
      SymmetrizedCable (colouringTheory C R) T (addPair k i)} :
    IsAnnulusMap i f ↔ ∃ x : C → R, ∑ y, x y = 1 ∧
      ∀ u, f (SymmetrizedCable.mk _ T k ((strandValuesEquiv C R T k).symm u)) =
        SymmetrizedCable.mk _ T (addPair k i)
          ((strandValuesEquiv C R T (addPair k i)).symm (pairValues k i x u)) := by
  constructor
  · rintro ⟨E, y, hy, hE, h⟩
    refine ⟨_, FloerLinks.ColouringTheory.isDot_iff.1 hy, fun u => ?_⟩
    obtain ⟨v, rfl⟩ := (strandValuesEquiv C R T k).surjective u
    rw [LinearEquiv.symm_apply_apply]
    induction v using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add v w hv hw => simp only [map_add, hv, hw]
    | of d v => exact (h d v).trans (mk_pairValues T hE y d v).symm
  · rintro ⟨x, hx, h⟩
    obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k i
    obtain ⟨p₀, hp₀⟩ := StatementNotions.isPreconnected_roundUnknot.2
    let y : (colouringTheory C R).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1) := fun c =>
      ConstantTheory.scalar R _ (x (c ⟨p₀, hp₀⟩))
    have hy : (fun z => values C R roundUnknot _ y (LocallyConstant.const _ z)) = x :=
      funext fun z => ConstantTheory.coefficient_scalar R (x z)
    refine ⟨E, y, FloerLinks.ColouringTheory.isDot_iff.2
      ((congrArg (fun x : C → R => ∑ z, x z) hy).trans hx), hE, fun d v => ?_⟩
    refine Eq.trans ?_ (mk_pairValues T hE y d v)
    rw [hy, ← h]
    exact congrArg (fun v => f (SymmetrizedCable.mk _ T k v))
      ((strandValuesEquiv C R T k).symm_apply_apply _).symm

/-- **The maps of dotted annuli exist** in the theory of colourings, for all weights whose sum is
`1`. -/
theorem exists_isAnnulusMap (i : Fin m) {x : C → R} (hx : ∑ y, x y = 1) :
    ∃ f : SymmetrizedCable (colouringTheory C R) T k →ₗ[R]
        SymmetrizedCable (colouringTheory C R) T (addPair k i), IsAnnulusMap i f ∧
      ∀ u, f (SymmetrizedCable.mk _ T k ((strandValuesEquiv C R T k).symm u)) =
        SymmetrizedCable.mk _ T (addPair k i)
          ((strandValuesEquiv C R T (addPair k i)).symm (pairValues k i x u)) := by
  let A := colouringTheory C R
  let F : (⨁ d, A.space (cable T k) d) →ₗ[R] SymmetrizedCable A T (addPair k i) :=
    SymmetrizedCable.mk A T (addPair k i) ∘ₗ
      (strandValuesEquiv C R T (addPair k i)).symm.toLinearMap ∘ₗ pairValues k i x ∘ₗ
        strandValues C R T k
  have hF : Submodule.span R (cableBraidRelators A T k) ≤ LinearMap.ker F := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, E, d, v, hE, rfl⟩
    obtain ⟨b', hb'⟩ := exists_cableBraid_perm (extendPerm i b.perm)
    obtain ⟨E', hE'⟩ := exists_diagram_isBraid T b'
    obtain ⟨w, hw⟩ := exists_strandValues_eq T (addPair k i) (pairValues k i x
      (strandValues C R T k (DirectSum.of (fun p => A.space (cable T k) p) d v)))
    have h1 : (strandValuesEquiv C R T (addPair k i)).symm (pairValues k i x
        (strandValues C R T k (DirectSum.of (fun p => A.space (cable T k) p) d v))) =
        DirectSum.of (fun p => A.space (cable T (addPair k i)) p) 0 w :=
      (LinearEquiv.symm_apply_eq _).2 hw.symm
    have h2 : (strandValuesEquiv C R T (addPair k i)).symm (pairValues k i x
        (strandValues C R T k (DirectSum.of (fun p => A.space (cable T k) p)
          (E.surface.degree 1 fun _ => d) (A.evaluate E (fun _ => d) fun _ => v)))) =
        DirectSum.of (fun p => A.space (cable T (addPair k i)) p)
          (E'.surface.degree 1 fun _ => 0) (A.evaluate E' (fun _ => 0) fun _ => w) := by
      refine (LinearEquiv.symm_apply_eq _).2 (funext fun ψ => ?_)
      refine Eq.trans ?_ (strandValues_braid hE' 0 w ψ).symm
      rw [hw, hb']
      simp only [pairValues, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, extendPerm_born]
      refine if_congr Iff.rfl (congrArg _ ((strandValues_braid hE d v _).trans ?_)) rfl
      exact congrArg _ (funext fun a => congrArg ψ (extendPerm_old b.perm a).symm)
    refine (map_sub F _ _).trans (sub_eq_zero.2 ?_)
    refine (congrArg (SymmetrizedCable.mk A T (addPair k i)) h1).trans (Eq.trans ?_
      (congrArg (SymmetrizedCable.mk A T (addPair k i)) h2).symm)
    exact (Submodule.Quotient.eq (Submodule.span R (cableBraidRelators A T (addPair k i)))).2
      (Submodule.subset_span ⟨b', E', 0, w, hE', rfl⟩)
  have h : ∀ u, Submodule.liftQ _ F hF
      (SymmetrizedCable.mk _ T k ((strandValuesEquiv C R T k).symm u)) =
        SymmetrizedCable.mk _ T (addPair k i)
          ((strandValuesEquiv C R T (addPair k i)).symm (pairValues k i x u)) := fun u =>
    congrArg (fun u => SymmetrizedCable.mk A T (addPair k i)
      ((strandValuesEquiv C R T (addPair k i)).symm (pairValues k i x u)))
      ((strandValuesEquiv C R T k).apply_symm_apply u)
  exact ⟨_, (isAnnulusMap_iff T).2 ⟨x, hx, h⟩, h⟩

end Annuli

end FurtherNotions.StrandValues

end
