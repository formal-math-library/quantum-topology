/-
The complement of a linear subspace is final among the framings with a map to its link.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.SpacesFinal
import Canon.Lemmas.FurtherTheory.OpenParts
import Canon.Lemmas.Supplements.OverLink.StructuredManifold.Retract
import Canon.Lemmas.Supplements.OverLink.TangentLift.Fibration

/-!
# The final framing with a map to the link

Among the locally compact spaces with a framing and a map to the link of `ℝ^d` the complement of
`ℝ^d` in `ℝ^n` is final, with the framing of `ℝ^n` and the direction from `ℝ^d`: it retracts by
deformation to the link.

## Main definitions and results

* `Supplements.TangentLift.complement d n`: the complement of `ℝ^d` in `ℝ^n` as a framed manifold.
* `Supplements.TangentLift.isStronglyFinal_offLinear`
-/

open CategoryTheory Topology Simplicial InfinityCat InfinityCat.OperadicNerve CoherentNerve
open FactorizationHomology FurtherTheory FurtherTheory.OverLink ChainFactorization SliceExtension
open scoped NNReal unitInterval

noncomputable section

namespace Supplements.TangentLift

variable {n : ℕ}

/-- The paths of matrices from the identity form a contractible space. -/
instance contractibleSpace_twist (X : LCSpace) : ContractibleSpace (Twist n X) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨1, fun _ => rfl⟩, ⟨⟨⟨fun q =>
    ⟨q.2.1.comp ⟨fun r => (r.1, σ q.1 * r.2), by fun_prop⟩, fun p => ?_⟩, ?_⟩, fun γ => ?_,
      fun γ => ?_⟩⟩⟩
  · exact (congrArg (fun t => q.2.1 (p, t)) (mul_zero _)).trans (q.2.2 p)
  · refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    exact continuous_eval.comp (((continuous_subtype_val.comp continuous_snd).comp
      continuous_fst).prodMk (continuous_snd.fst.prodMk
        ((unitInterval.continuous_symm.comp continuous_fst.fst).mul continuous_snd.snd)))
  · refine Subtype.ext (ContinuousMap.ext fun r => congrArg (fun t => γ.1 (r.1, t)) ?_)
    exact (congrArg (· * r.2) unitInterval.symm_zero).trans (one_mul _)
  · refine Subtype.ext (ContinuousMap.ext fun r => ?_)
    exact (congrArg (fun t => γ.1 (r.1, t)) ((congrArg (· * r.2) unitInterval.symm_one).trans
      (zero_mul _))).trans (γ.2 r.1)

/-- An object that retracts by deformation to one with contractible spaces of morphisms has
contractible spaces of morphisms. -/
theorem contractibleSpace_hom_of_joined {C : Type 1} [Category.{0} C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) {M x y : C}
    [ContractibleSpace (M ⟶ x)] (p : y ⟶ x) (s : x ⟶ y) (h : Joined (𝟙 y) (p ≫ s)) :
    ContractibleSpace (M ⟶ y) := by
  let P : C(M ⟶ y, M ⟶ x) :=
    ⟨fun f => f ≫ p, (hC M y x).comp (continuous_id.prodMk continuous_const)⟩
  let S : C(M ⟶ x, M ⟶ y) :=
    ⟨fun f => f ≫ s, (hC M x y).comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨z, hz⟩ := (contractible_iff_id_nullhomotopic _).1 ‹ContractibleSpace (M ⟶ x)›
  obtain ⟨γ⟩ := h
  have h₁ : (ContinuousMap.id (M ⟶ y)).Homotopic (S.comp P) :=
    ⟨⟨⟨fun q => q.2 ≫ γ q.1, (hC M y y).comp
      (continuous_snd.prodMk (γ.continuous.comp continuous_fst))⟩, fun f =>
        (congrArg (f ≫ ·) γ.source).trans (Category.comp_id f), fun f =>
        (congrArg (f ≫ ·) γ.target).trans (Category.assoc f p s).symm⟩⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨S z, h₁.trans
    (((ContinuousMap.Homotopic.refl S).comp (hz.comp (.refl P))))⟩

namespace Fr

variable {L : Type} [TopologicalSpace L] [LocallyCompactSpace L]

variable (n L) in
/-- The space `L` with the identity and the standard framing. -/
def final : Fr n L := ⟨LCOver.final L, 1⟩

/-- The morphisms to `L` form a contractible space. -/
instance contractibleSpace_hom_final (M : Fr n L) : ContractibleSpace (M ⟶ final n L) :=
  have := LCOver.contractibleSpace_hom_final M.base
  inferInstanceAs (ContractibleSpace ((M.base ⟶ LCOver.final L) × Twist n M.base.space))

end Fr

variable {d : ℕ}

theorem isOpen_complement (d n : ℕ) : IsOpen ({x | rest d n x ≠ 0} : Set (Fin n → ℝ)) :=
  isOpen_ne.preimage (rest d n).continuous

/-- The complement of `ℝ^d` in `ℝ^n` as a framed manifold. -/
def complement (d n : ℕ) : FramedManifold n := OpenParts.part _ (isOpen_complement d n)

theorem mem_complement_iff {y : Inf n} :
    y ∈ (complement d n).support ↔ y.1 = 0 ∧ rest d n y.2 ≠ 0 :=
  (FramedManifold.mem_support_restrict_iff (.lin 1)
    ((isOpen_complement d n).preimage continuous_snd) y).trans
      (and_congr_left' FrGraph.mem_support_lin_iff)

/-- The points of this manifold are the points of `ℝ^n` off `ℝ^d`. -/
def complementHomeomorph (d n : ℕ) :
    (complement d n).support ≃ₜ {x : Fin n → ℝ // rest d n x ≠ 0} where
  toFun p := ⟨p.1.2, (mem_complement_iff.1 p.2).2⟩
  invFun x := ⟨(0, x.1), mem_complement_iff.2 ⟨rfl, x.2⟩⟩
  left_inv p := Subtype.ext (Prod.ext (mem_complement_iff.1 p.2).1.symm rfl)
  right_inv _ := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk _

/-- The complement of `ℝ^d` in `ℝ^n` with the framing of `ℝ^n` and the direction from `ℝ^d`. -/
def offLinear (d n : ℕ) : Fr n (Link d n) :=
  ⟨⟨⟨(complement d n).support⟩, (LinkManifold.direction d n).comp (complementHomeomorph d n)⟩, 1⟩

/-- The deformation of the complement of `ℝ^d` to the link preserves the directions. -/
theorem direction_linkRetraction (q : I × {x : Fin n → ℝ // rest d n x ≠ 0}) :
    LinkManifold.direction d n (LinkManifold.linkRetraction d n q) =
      LinkManifold.direction d n q.2 := by
  have h : 0 < (1 - q.1 : ℝ) + q.1 * Real.exp (-Collar.logRadius d q.2.1) := by
    rcases q.1.2.1.eq_or_lt with h | h
    · simp [← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 q.1.2.2) (mul_pos h (Real.exp_pos _))
  refine Subtype.ext (Collar.direction_eq_of_rest q.2.2 h ?_)
  change rest d n ((1 - q.1 : ℝ) • q.2.1 + (q.1 : ℝ) • Collar.direction d q.2.1) = _
  rw [map_add, map_smul, map_smul, Collar.rest_direction, Collar.direction, add_smul, mul_smul]

/-- The deformation, on the points of the manifold. -/
def slideMap (d n : ℕ) : C(I × (complement d n).support, (complement d n).support) :=
  ⟨fun q => (complementHomeomorph d n).symm
    (LinkManifold.linkRetraction d n (q.1, complementHomeomorph d n q.2)),
    (complementHomeomorph d n).symm.continuous.comp
      ((LinkManifold.linkRetraction d n).continuous.comp
        (continuous_fst.prodMk ((complementHomeomorph d n).continuous.comp continuous_snd)))⟩

/-- The deformation on the points of the manifold preserves the directions. -/
theorem direction_slideMap (q : I × (complement d n).support) :
    (offLinear d n).base.toBase (slideMap d n q) = (offLinear d n).base.toBase q.2 :=
  (congrArg (LinkManifold.direction d n) ((complementHomeomorph d n).apply_symm_apply _)).trans
    (direction_linkRetraction _)

/-- The direction as a morphism to the link. -/
def toFinal (d n : ℕ) : offLinear d n ⟶ Fr.final n (Link d n) :=
  Fr.strict (offLinear d n).base.toBase fun _ => rfl

/-- The link as a part of the complement of `ℝ^d`, as a morphism. -/
def ofFinal (d n : ℕ) : Fr.final n (Link d n) ⟶ offLinear d n :=
  Fr.strict (M := Fr.final n (Link d n)) (N := offLinear d n)
    ⟨fun v => (complementHomeomorph d n).symm (LinkManifold.linkIncl d n v),
      (complementHomeomorph d n).symm.continuous.comp (LinkManifold.linkIncl d n).continuous⟩
    fun v => (congrArg (LinkManifold.direction d n)
      ((complementHomeomorph d n).apply_symm_apply _)).trans (LinkManifold.direction_linkIncl v)

/-- The complement of `ℝ^d` retracts by deformation to the link. -/
theorem joined_comp_ofFinal : Joined (𝟙 (offLinear d n)) (toFinal d n ≫ ofFinal d n) := by
  refine ⟨⟨⟨fun t => Fr.strict (M := offLinear d n) (N := offLinear d n)
    ((slideMap d n).comp ⟨fun x => (t, x), by fun_prop⟩) fun x => direction_slideMap (t, x), ?_⟩,
      Fr.strict_eq_id (ContinuousMap.ext fun x => ?_), ?_⟩⟩
  · refine Continuous.prodMk (Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _)
      continuous_const
    exact ContinuousMap.continuous_of_continuous_uncurry _ (slideMap d n).continuous
  · exact ((complementHomeomorph d n).symm_apply_eq).2 (LinkManifold.linkRetraction_zero _)
  · exact (Fr.strict_congr (M := offLinear d n) (N := offLinear d n)
      (ContinuousMap.ext fun x => congrArg (complementHomeomorph d n).symm
        (LinkManifold.linkRetraction_one _))).trans
      (Fr.strict_comp_strict (M := offLinear d n) (N := Fr.final n (Link d n))
        (P := offLinear d n) _ _ _ _).symm

/-- **The complement of `ℝ^d` is strongly final** among the framings with a map to the link. -/
theorem isStronglyFinal_offLinear (d n : ℕ) :
    IsStronglyFinal (vertexOf (C := Fr.Obj n (Link d n)) (offLinear d n)) := by
  refine isStronglyFinal_vertexOf _ fun M => ?_
  have := contractibleSpace_hom_of_joined Fr.continuous_comp (M := Fr.Obj.fr M) (toFinal d n)
    (ofFinal d n) joined_comp_ofFinal
  exact (CoverNerve.contractsToPoint_toSSet_of_contractibleSpace
    (TopCat.of (Fr.Obj.fr M ⟶ offLinear d n))).isWeakEquivalence_toUnit

end Supplements.TangentLift

end
