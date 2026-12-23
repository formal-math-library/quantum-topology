import Canon.Lemmas.LanglandsSpectral.LS.ConstantVertex
import Canon.Lemmas.LanglandsSpectral.LS.ShiftEvaluation
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ClosedPoint

/-!
# The derived point of a deformation

Let `K` be the ground field and `σ` a point of a prestack `Y` over `K`.  A deformation of `σ` over
`K ⊕ K[1]` is a point `x` over this dg algebra with a map to `σ`.  The slice of `Y` under `x` is a
derived point, and the map is its point over the ground field; the slice under that point is the
slice of `Y` under `σ`.

## Main results

* `SatakeTheory.MainEquivalence.exists_derivedPoint_shiftDeformation`
* `SatakeTheory.MainEquivalence.exists_sliceMap_edgeVertex`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A cycle that maps to zero along a map bijective on homology bounds. -/
theorem mem_homogeneousBoundaries_of_map_eq_zero {k : Type u} [CommRing k]
    {A B : CommDGAlgCat.{u} k} {f : A ⟶ B} (hf : IsHomologyBijective f) {m : ℤ}
    {z : A.obj.carrier} (hz : z ∈ homogeneousCycles A m) (h : f.hom.toAlgHom z = 0) :
    z ∈ homogeneousBoundaries A m := by
  obtain ⟨c, hc⟩ := hf.2 z hz.2 ⟨0, (map_zero _).trans h.symm⟩
  refine ⟨DirectSum.decompose A.obj.deg c (m + 1), SetLike.coe_mem _, ?_⟩
  rw [d_decompose, hc, add_sub_cancel_right, DirectSum.decompose_of_mem_same _ hz.1]

/-- **The slice under an edge, in the slice under its start, is the slice under its end**, and the
identities correspond. -/
theorem exists_sliceMap_edgeVertex {k : Type u} [CommRing k] {Y : Prestack k}
    {x σ : Y.points _⦋0⦌} (e : SSet.Edge x σ) :
    ∃ w : pointSlice Y σ ⟶ pointSlice (pointSlice Y x) (altSlice.edgeVertex x e),
      w ≫ pointSlice.toBase _ _ ≫ pointSlice.toBase Y x = pointSlice.toBase Y σ ∧
        (Hom.points w).app _ (pointSlice.identityPoint Y σ) = pointSlice.identityPoint _ _ ∧
          InfinityCat.IsEquivalence (Hom.points w) := by
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base (pointSlice Y x)
  let z : (pointSlice Y x).points _⦋0⦌ := altSlice.edgeVertex x e
  let t := pointSlice.toBase (pointSlice Y x) z ≫ pointSlice.toBase Y x
  have ht : SSet.leftFibrations (Hom.points t) :=
    SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ (pointSlice.leftFibrations_points _ _)
      (pointSlice.leftFibrations_points _ _)
  have hσ := HomInitial.isStronglyInitial_identity σ
  obtain ⟨f, hf, hfσ⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial ht
    (Hom.points (pointSlice.toBase Y σ)) hσ (pointSlice.identityPoint _ z)
    ((congrArg ((Hom.points (pointSlice.toBase Y x)).app _)
      (pointSlice.toBase_identityPoint _ z)).trans
        ((SSet.yonedaEquiv_const σ).trans (SSet.yonedaEquiv_const σ).symm))
  refine ⟨ObjectProperty.homMk (Over.homMk f ?_), ObjectProperty.hom_ext _
    (Over.OverMorphism.ext hf), hfσ, ?_⟩
  · exact (congrArg (f ≫ ·) (Hom.points_proj t)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Y.proj) hf).trans (Hom.points_proj (pointSlice.toBase Y σ))))
  · exact SSet.leftFibrations.isEquivalence_of_isStronglyInitial
      (pointSlice.leftFibrations_points Y σ) ht _ hf hσ
      (hfσ ▸ HomInitial.isStronglyInitial_identity z)

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {K : CommAlgCat.{u} k}
  (hK : Function.Bijective (algebraMap k K))

include hK

omit [CharZero k] in
/-- The constant algebra of an algebra isomorphic to the ground field is strongly initial. -/
theorem isStronglyInitial_constantVertex : IsStronglyInitial (constantVertex K) := by
  have := animatedAlgebras.quasicategory k
  let i : CommAlgCat.of k k ≅ K :=
    CommAlgCat.isoMk (AlgEquiv.ofBijective (Algebra.ofId k K) hK)
  obtain ⟨I⟩ := nerve.nonempty_invStruct_edgeMk i.hom
  obtain ⟨j, hj⟩ := exists_iso_discreteVertex (constantVertex K) rfl
  obtain ⟨J⟩ := hj.nonempty_invStruct
  exact ((isStronglyInitial_ofAlgebraFunctor_ground (k := k)).of_invStruct
    (I.map (animatedAlgebras.ofAlgebraFunctor k))).of_invStruct (e := J.inv)
    { inv := j, homInvId := J.invHomId, invHomId := J.homInvId }

omit [CharZero k] in
/-- **The homology of a model of `K ⊕ K[1]`**: a field in degree zero, and one generator in degree
one. -/
theorem homology_shift {P : CommDGAlgCat.{u} k} {q : P ⟶ squareZeroShift k K (Fin 1 → K) 1}
    (hq : IsHomologyBijective q) :
    (∀ a ∈ homogeneousCycles P 0, a ∉ homogeneousBoundaries P 0 →
      ∃ a' ∈ homogeneousCycles P 0, a * a' - 1 ∈ homogeneousBoundaries P 0) ∧
    (∀ n : ℤ, n ≠ 0 → n ≠ 1 → homogeneousCycles P n ≤ homogeneousBoundaries P n) ∧
    ∃ g ∈ homogeneousCycles P 1, g ∉ homogeneousBoundaries P 1 ∧
      ∀ b ∈ homogeneousCycles P 1, ∃ a ∈ homogeneousCycles P 0,
        b - g * a ∈ homogeneousBoundaries P 1 := by
  have hs : ∀ r : k, algebraMap k P.obj.carrier r ∈ homogeneousCycles P 0 := fun r =>
    (algebraMap k (zeroCycles P) r).2
  have hqs : ∀ r : k, q.hom.toAlgHom (algebraMap k P.obj.carrier r) =
      (TrivSqZeroExt.inl (algebraMap k K r) : TrivSqZeroExt K (Fin 1 → K)) := fun r =>
    q.hom.toAlgHom.commutes r
  have := hK.1.nontrivial
  have h₀ : ∀ r : k, r ≠ 0 → (TrivSqZeroExt.inl (algebraMap k K r) *
      TrivSqZeroExt.inl (algebraMap k K r⁻¹) - 1 : TrivSqZeroExt K (Fin 1 → K)) = 0 :=
    fun r hr => by
      rw [← TrivSqZeroExt.inl_mul, ← map_mul, mul_inv_cancel₀ hr, map_one, TrivSqZeroExt.inl_one,
        sub_self]
  have h₁ : ∀ c : K, (TrivSqZeroExt.inr (fun _ => c) -
      TrivSqZeroExt.inr (fun _ => 1) * TrivSqZeroExt.inl c : TrivSqZeroExt K (Fin 1 → K)) = 0 :=
    fun c => by
      rw [TrivSqZeroExt.inr_mul_inl, sub_eq_zero]
      exact congrArg TrivSqZeroExt.inr (funext fun _ => (one_mul c).symm)
  have hone : (TrivSqZeroExt.inr (fun _ => 1) : TrivSqZeroExt K (Fin 1 → K)) ≠ 0 := fun h =>
    one_ne_zero (α := K) (congrFun (congrArg TrivSqZeroExt.snd h) 0)
  refine ⟨fun a ha hb => ?_, fun n hn hn' z hz => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hK.2 (TrivSqZeroExt.fst (R := K) (M := Fin 1 → K) (q.hom.toAlgHom a))
    have hqa : q.hom.toAlgHom a = (TrivSqZeroExt.inl (algebraMap k K r) :
        TrivSqZeroExt K (Fin 1 → K)) :=
      TrivSqZeroExt.ext hr.symm ((q.hom.map_mem ha.1).2 zero_ne_one)
    have hr₀ : r ≠ 0 := by
      rintro rfl
      exact hb (mem_homogeneousBoundaries_of_map_eq_zero hq ha
        (hqa.trans ((congrArg TrivSqZeroExt.inl (map_zero _)).trans (TrivSqZeroExt.inl_zero _))))
    refine ⟨_, hs r⁻¹, mem_homogeneousBoundaries_of_map_eq_zero hq
      (P.zeroCycles.sub_mem (P.zeroCycles.mul_mem ha (hs r⁻¹)) P.zeroCycles.one_mem) ?_⟩
    rw [map_sub, map_mul, map_one, hqa, hqs]
    exact h₀ r hr₀
  · exact mem_homogeneousBoundaries_of_map_eq_zero hq hz
      (TrivSqZeroExt.ext ((q.hom.map_mem hz.1).1 hn) ((q.hom.map_mem hz.1).2 hn'))
  · obtain ⟨a, b, ha, hab⟩ := hq.1
      (TrivSqZeroExt.inr (fun _ => 1) : TrivSqZeroExt K (Fin 1 → K)) rfl
    let g : P.obj.carrier := DirectSum.decompose P.obj.deg a 1
    have hg : g ∈ homogeneousCycles P 1 := ⟨SetLike.coe_mem _, by
      show P.obj.d _ = 0
      rw [d_decompose, ha, DirectSum.decompose_zero]
      rfl⟩
    have hqg : q.hom.toAlgHom g =
        (TrivSqZeroExt.inr (fun _ => 1) : TrivSqZeroExt K (Fin 1 → K)) := by
      have hqa : q.hom.toAlgHom a =
          (TrivSqZeroExt.inr (fun _ => 1) : TrivSqZeroExt K (Fin 1 → K)) :=
        (add_zero _).symm.trans hab
      refine (map_decompose q a 1).trans ?_
      rw [hqa]
      exact DirectSum.decompose_of_mem_same _
        ⟨fun _ => TrivSqZeroExt.fst_inr K _, fun h => absurd rfl h⟩
    refine ⟨g, hg, ?_, fun b hb => ?_⟩
    · rintro ⟨w, -, hw⟩
      exact hone (hqg.symm.trans ((congrArg _ hw.symm).trans (q.hom.map_d w)))
    · obtain ⟨r, hr⟩ := hK.2 (TrivSqZeroExt.snd (R := K) (M := Fin 1 → K) (q.hom.toAlgHom b) 0)
      have hqb : q.hom.toAlgHom b = (TrivSqZeroExt.inr (fun _ => algebraMap k K r) :
          TrivSqZeroExt K (Fin 1 → K)) :=
        TrivSqZeroExt.ext ((q.hom.map_mem hb.1).1 one_ne_zero) (funext fun i => by
          rw [Subsingleton.elim i 0]
          exact hr.symm)
      refine ⟨_, hs r, mem_homogeneousBoundaries_of_map_eq_zero hq
        (sub_mem hb (mul_zeroCycle_mem_cycles hg ⟨_, hs r⟩)) ?_⟩
      rw [map_sub, map_mul, hqb, hqg, hqs]
      exact h₁ _

/-- **The slice under a deformation over `K ⊕ K[1]` is a derived point**, with the map of the
deformation as its point over the ground field. -/
theorem exists_derivedPoint_shiftDeformation [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {Y : Prestack k} {σ : Y.points _⦋0⦌}
    (d : ShiftDeformation K (Fin 1 → K) σ) :
    ∃ (e : SSet.Edge (resolvedDGPoint d.point).1.1 σ)
      (D : DerivedPoint hm (pointSlice Y (resolvedDGPoint d.point).1.1)),
      edgeClass e = d.map ∧ D.point = altSlice.edgeVertex _ e := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  have hT := isEquivalence_toAnimated (k := k)
  let x := resolvedDGPoint d.point
  let O := pointSlice Y x.1.1
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq d.map
  obtain ⟨hσ, -⟩ := d.isEvaluation
  let z : O.points _⦋0⦌ := altSlice.edgeVertex x.1.1 e
  have hzK : O.proj.app _ z = constantVertex K :=
    (congrArg (Y.proj.app _) (SSet.yonedaEquiv_const σ)).trans hσ
  have hz : IsStronglyInitial (O.proj.app _ z) := hzK ▸ isStronglyInitial_constantVertex hK
  obtain ⟨s, hs, -⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial (q := O.proj) O.property
    (𝟙 _) hz z (by simp)
  have hq : IsHomologyBijective (resolutionProj (squareZeroShift k K (Fin 1 → K) 1)) :=
    isHomologyBijective_of_surjective _ (surjective_resolutionProj _ eq_zero_of_neg_shift)
      (resolutionProj_exists_primitive _)
  obtain ⟨h₀, h₁, g, hg, hg₀, hgen⟩ := homology_shift hK hq
  have hi : ∃ y : O.points _⦋0⦌, IsStronglyInitial y :=
    ⟨_, HomInitial.isStronglyInitial_identity x.1.1⟩
  have hc := pointSlice.isStronglyInitial_identityDGPoint Y x hT
  refine ⟨e, {
    point := z
    initial_proj := hz
    affine := isAffineMorphism_of_isStronglyInitial (animatedAlgebras.hasPushouts k) _ (q := 𝟙 _)
      (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _)
      (by rw [Category.comp_id]; exact O.property) hi (animatedAlgebras.exists_isStronglyInitial k)
    splits := unitPushforwardSplits_of_point hm
      (ObjectProperty.homMk (Over.homMk s hs) : Prestack.point k ⟶ O) hc rfl h₀ h₁ hg hg₀ hgen
    exists_initial := hi
    dgPoint := pointSlice.identityDGPoint Y x
    isStronglyInitial_dgPoint := hc
    algebra := resolvedAlgebra (squareZeroShift k K (Fin 1 → K) 1)
    algebra_eq := rfl }, he, rfl⟩

end SatakeTheory.MainEquivalence
