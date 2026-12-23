/-
The boundary maps of orientation-preserving maps, for any models with corners.
-/
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Boundary maps of orientation-preserving maps

`Manifold.Orientation.IsBoundary.preserves_of_comp_eq` treats a lift of the boundary along a map
of manifolds. Here is the other direction: a map of manifolds that carries boundary to boundary,
and preserves orientation, induces an orientation-preserving map of the boundaries.

## Main results

* `Manifold.exists_outward_basis`: a basis of the tangent space of the boundary extends to a basis
  with an outward vector in front.
* `Manifold.Orientation.IsBoundary.map_toFun_of_mfderiv_eq`: boundary orientations correspond.
* `Manifold.Orientation.IsBoundary.preserves_of_comp`: the induced map of boundaries preserves
  orientation.
-/

open scoped Manifold ContDiff Topology
open Module Set Function

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {W : Type*} [TopologicalSpace W] [ChartedSpace K W]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {K' : Type*} [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'}
  {W' : Type*} [TopologicalSpace W'] [ChartedSpace K' W']

/-- A basis of the tangent space of the boundary extends to a basis of the tangent space with an
outward vector in front. -/
theorem exists_outward_basis [FiniteDimensional ℝ F] {j : M → W} {x : M}
    (hj : MDifferentiableAt I J j x) (hx : I.IsInteriorPoint x) (hb : J.IsBoundaryPoint (j x))
    (hinj : Injective (mfderiv I J j x)) (h : finrank ℝ E + 1 = finrank ℝ F)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    ∃ c : Basis (Fin (finrank ℝ F)) ℝ (TangentSpace J (j x)),
      IsOutwardPointing J (j x) (c (Fin.cast h 0)) ∧
        ∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderiv I J j x (b i) := by
  obtain ⟨ν₀, hν⟩ := exists_isOutwardPointing hb
  let ν : F := ν₀
  let L : E →ₗ[ℝ] F := (mfderiv I J j x : E →L[ℝ] F).toLinearMap
  let b' : Basis (Fin (finrank ℝ E)) ℝ E := b
  have hli : LinearIndependent ℝ (Fin.cons ν (L ∘ b') : Fin (finrank ℝ E + 1) → F) := by
    refine linearIndependent_finCons.2
      ⟨b'.linearIndependent.map' L (LinearMap.ker_eq_bot.2 fun v w hvw => hinj hvw), fun hmem => ?_⟩
    rw [range_comp, Submodule.span_image, b'.span_eq, Submodule.map_top] at hmem
    obtain ⟨u, hu⟩ := hmem
    exact hν.notMem_range_mfderiv hx hj ⟨u, hu⟩
  let c : Basis (Fin (finrank ℝ E + 1)) ℝ F :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simpa using h)
  have hc : ∀ i, c i = (Fin.cons ν (L ∘ b') : Fin (finrank ℝ E + 1) → F) i := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) i
  refine ⟨c.reindex (finCongr h), ?_, fun i => ?_⟩
  · show IsOutwardPointing J (j x) (c.reindex (finCongr h) (Fin.cast h 0))
    rw [Basis.reindex_apply, show (finCongr h).symm (Fin.cast h 0) = 0 from rfl, hc, Fin.cons_zero]
    exact hν
  · refine (?_ : c.reindex (finCongr h) (Fin.cast h i.succ) = L (b' i))
    rw [Basis.reindex_apply, show (finCongr h).symm (Fin.cast h i.succ) = i.succ from rfl, hc,
      Fin.cons_succ, comp_apply]

section Orientation

variable [IsManifold I 1 M] [BoundarylessManifold I M] [FiniteDimensional ℝ E]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  [BoundarylessManifold I M'] [IsManifold J 1 W]
  [FiniteDimensional ℝ F'] [IsManifold J' 1 W']
  {oM : Orientation I M} {oM' : Orientation I M'} {oW : Orientation J W}
  {oW' : Orientation J' W'} {j : M → W} {j' : M' → W'} {f : W' → W}

omit [BoundarylessManifold I M] in
/-- **Boundary orientations correspond**: an orientation-preserving map of manifolds carries the
boundary orientation at a point to the boundary orientation at the image, along any isomorphism
of the tangent spaces of the boundaries compatible with its differential. -/
theorem Orientation.IsBoundary.map_toFun_of_mfderiv_eq (h' : oM'.IsBoundary j' oW')
    (h : oM.IsBoundary j oW) {x : M'} {y : M} (hxy : f (j' x) = j y)
    (hf : MDifferentiableAt J' J f (j' x)) (hfo : oW'.PreservesAt oW f (j' x))
    (L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y)
    (hL : ∀ v, @id F (mfderiv J' J f (j' x) (mfderiv I J' j' x v)) = mfderiv I J j y (L v)) :
    _root_.Orientation.map (Fin (finrank ℝ E)) L (oM'.toFun x) = oM.toFun y := by
  obtain ⟨hj', -, hr', hinj', hd', hor'⟩ := h'
  obtain ⟨-, -, hr, -, hd, hor⟩ := h
  obtain ⟨A, hA, hAo⟩ := hfo
  have hbd' : J'.IsBoundaryPoint (j' x) := by
    have hx : j' x ∈ J'.boundary W' := hr' ▸ mem_range_self x
    exact hx
  have hbd : J.IsBoundaryPoint (j y) := by
    have hy : j y ∈ J.boundary W := hr ▸ mem_range_self y
    exact hy
  have hbij : Bijective (mfderiv J' J f (j' x)) :=
    (funext hA : ⇑A = ⇑(mfderiv J' J f (j' x))) ▸ A.bijective
  have key : ∀ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      b.orientation = oM'.toFun x ↔ (b.map L).orientation = oM.toFun y := by
    intro b
    obtain ⟨c, hc0, hci⟩ := exists_outward_basis ((hj' x).mdifferentiableAt one_ne_zero)
      BoundarylessManifold.isInteriorPoint hbd' (hinj' x) hd' b
    let c₂ : Basis (Fin (finrank ℝ F)) ℝ (TangentSpace J (j y)) :=
      (c.map A).reindex (finCongr A.finrank_eq)
    have e : ∀ i : Fin (finrank ℝ E + 1), @id F (c₂ (Fin.cast hd i)) =
        mfderiv J' J f (j' x) (c (Fin.cast hd' i)) := fun i => by
      show (c.map A).reindex (finCongr A.finrank_eq) (Fin.cast hd i) = _
      exact (Basis.reindex_apply _ _ _).trans ((Basis.map_apply _ _ _).trans (hA _))
    have hc₂0 : IsOutwardPointing J (j y) (c₂ (Fin.cast hd 0)) := by
      have hout : IsOutwardPointing J (f (j' x)) (mfderiv J' J f (j' x) (c (Fin.cast hd' 0))) :=
        hc0.map_mfderiv hf hbij (hxy ▸ hbd)
      have hgen : ∀ (q q' : W) (v : F), q = q' → IsOutwardPointing J q v →
          IsOutwardPointing J q' v := by
        rintro q q' v rfl hv
        exact hv
      exact hgen _ _ _ hxy
        ((congrArg (fun a : F => IsOutwardPointing J (f (j' x)) a) (e 0)).mpr hout)
    have hc₂i : ∀ i : Fin (finrank ℝ E), c₂ (Fin.cast hd i.succ) = mfderiv I J j y (b.map L i) :=
      fun i => by
        show @id F (c₂ (Fin.cast hd i.succ)) = _
        rw [e i.succ, hci, Basis.map_apply]
        exact hL (b i)
    refine (hor' x b c hc0 hci).trans (Iff.trans ?_ (hor y (b.map L) c₂ hc₂0 hc₂i).symm)
    have hoW : @Eq (_root_.Orientation ℝ F (Fin (finrank ℝ F))) (oW.toFun (f (j' x)))
        (oW.toFun (j y)) :=
      (fun q q' (hq : q = q') => hq ▸ rfl : ∀ q q' : W, q = q' →
        @Eq (_root_.Orientation ℝ F (Fin (finrank ℝ F))) (oW.toFun q) (oW.toFun q')) _ _ hxy
    have hc₂o : c₂.orientation = _root_.Orientation.reindex ℝ (TangentSpace J (f (j' x)))
        (finCongr A.finrank_eq) (_root_.Orientation.map _ A c.orientation) :=
      ((c.map A).orientation_reindex (finCongr A.finrank_eq)).trans
        (congrArg (_root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)) (c.orientation_map A))
    constructor
    · intro hc
      rw [hc₂o, hc]
      exact hAo.trans hoW
    · intro hc
      refine (_root_.Orientation.map _ A).injective
        ((_root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)).injective ?_)
      exact hc₂o.symm.trans (hc.trans (hAo.trans hoW).symm)
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := Module.finBasis ℝ E
  have hkey := key b
  rw [Basis.orientation_map] at hkey
  by_cases hb : b.orientation = oM'.toFun x
  · rw [← hb]
    exact hkey.1 hb
  · have h1 : oM'.toFun x = -b.orientation := (b.orientation_ne_iff_eq_neg _).1 (Ne.symm hb)
    have h2 : oM.toFun y = -(b.map L).orientation :=
      ((b.map L).orientation_ne_iff_eq_neg _).1
        fun h3 => hb (hkey.2 (by rw [← Basis.orientation_map]; exact h3.symm))
    rw [h1, h2, _root_.Orientation.map_neg, Basis.orientation_map]

omit [BoundarylessManifold I M] in
/-- A map of boundaries that commutes with an orientation-preserving map of the manifolds
preserves the boundary orientations. -/
theorem Orientation.IsBoundary.preserves_of_comp (h' : oM'.IsBoundary j' oW')
    (h : oM.IsBoundary j oW) (hf : MDifferentiable J' J f) (hfo : oW'.Preserves oW f)
    {k : M' → M} (hk : MDifferentiable I I k) (hcomm : f ∘ j' = j ∘ k) :
    oM'.Preserves oM k := by
  rw [Orientation.preserves_iff]
  intro x
  obtain ⟨A, hA, -⟩ := hfo (j' x)
  have hd : (mfderiv J' J f (j' x)).comp (mfderiv I J' j' x) =
      (mfderiv I J j (k x)).comp (mfderiv I I k x) := by
    rw [← mfderiv_comp x (hf _) ((h'.1 x).mdifferentiableAt one_ne_zero), hcomm,
      mfderiv_comp x ((h.1 (k x)).mdifferentiableAt one_ne_zero) (hk x)]
  have hinj : Injective (mfderiv I I k x) := fun v w hvw => by
    refine h'.2.2.2.1 x (A.injective ((hA _).trans (Eq.trans ?_ (hA _).symm)))
    exact (DFunLike.congr_fun hd v).trans
      ((congrArg (mfderiv I J j (k x)) hvw).trans (DFunLike.congr_fun hd w).symm)
  let D : E →ₗ[ℝ] E := (mfderiv I I k x : E →L[ℝ] E).toLinearMap
  have hD : Injective D := hinj
  let L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (k x) :=
    LinearEquiv.ofBijective D ⟨hD, LinearMap.injective_iff_surjective.1 hD⟩
  exact ⟨L, fun v => rfl, h'.map_toFun_of_mfderiv_eq h (congrFun hcomm x) (hf _) (hfo _) L
    fun v => DFunLike.congr_fun hd v⟩

end Orientation

end Manifold
