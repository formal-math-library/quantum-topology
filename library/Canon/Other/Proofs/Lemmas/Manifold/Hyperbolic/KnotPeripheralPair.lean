import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Pieces
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspPeripheralPair
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Collar
import Mathlib.Topology.Homotopy.Lifting

/-!
# The meridian of a uniformized knot exterior

If a group uniformizes the interior of the exterior of a tube in the three-sphere, the first
element of a peripheral pair generates it normally.

## Main results

* `Canon.IsTube.manifoldInterior_knotExterior`
* `Canon.IsTube.eq_one_of_isPeripheralPair`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups unitInterval

namespace Canon

open UpperHalfSpace3

/-- A loop with a constant tail before and after it is the loop, up to homotopy. -/
theorem trans_trans_symm_homotopic {Y : Type*} [TopologicalSpace Y] {x y : Y} (p : Path x y)
    (hp : ∀ t, p t = x) (s : Path y y) (h : x = y) :
    ((p.trans s).trans p.symm).Homotopic (s.cast h h) := by
  subst h
  obtain rfl : p = Path.refl x := Path.ext (funext hp)
  rw [Path.refl_symm, Path.cast_rfl_rfl]
  exact ⟨(Path.Homotopy.transRefl _).trans (Path.Homotopy.reflTrans s)⟩

variable {τ : SolidTorus → SphereThree}

/-- The interior of the exterior of a tube in the three-sphere is the exterior less its torus. -/
theorem IsTube.manifoldInterior_knotExterior (hτ : IsTube τ) :
    manifoldInterior 3 ↥(knotExterior τ) = (range hτ.exteriorTorusMap)ᶜ :=
  eq_compl_comm.1 (hτ.manifoldBoundary_knotExterior manifoldInterior_sphereThree).symm

/-- A homomorphism of the uniformizing group of a knot exterior that kills the meridian of a
peripheral pair is trivial. -/
theorem IsTube.eq_one_of_isPeripheralPair (hτ : IsTube τ)
    {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    (hΓ : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3))
    {φ : manifoldInterior 3 ↥(knotExterior τ) ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
    {m l : Γ} (hp : IsPeripheralPair (fun _ : Unit => ⇑hτ.exteriorTorusMap) φ () m l)
    {G : Type*} [Group G] (ψ : Γ →* G) (hψ : ψ m = 1) : ψ = 1 := by
  obtain ⟨c, -, hc, hc0, -⟩ := hτ.exists_collar
  have hU := hτ.manifoldInterior_knotExterior
  have hmem : ∀ z, c (z, ⟨1, mem_Ici.2 zero_le_one⟩) ∈ manifoldInterior 3 ↥(knotExterior τ) :=
    fun z => CuspCollar.collar_mem (e := fun _ : Unit => ⇑hτ.exteriorTorusMap) hc hc0 hU z _ one_pos
  obtain ⟨w, hw, hwv⟩ := CuspCollar.exists_isTorusLift
    (e := fun _ : Unit => ⇑hτ.exteriorTorusMap) hc hc0 hU hΓ hp hmem
  obtain ⟨P, hP0, hPU, hPc⟩ := CuspCollar.exists_push
    (e := fun _ : Unit => ⇑hτ.exteriorTorusMap) hc hc0 hU
  obtain ⟨r, hr⟩ := hτ.exists_retraction
  have := hΓ.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  let p : UpperHalfSpace3 → MulAction.orbitRel.Quotient Γ UpperHalfSpace3 :=
    Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)
  have hq : IsQuotientCoveringMap p Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := UpperHalfSpace3)
  -- the retraction of the complement followed by the push
  let R : C(↥(tubeCore τ)ᶜ, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨fun a => φ ⟨P (1, r a), hPU 1 _ (Or.inl (show (0 : ℝ) < (1 : I) from one_pos))⟩,
      φ.continuous.comp ((P.continuous.comp (continuous_const.prodMk r.continuous)).subtype_mk _)⟩
  have hRext : ∀ x, R (knotExteriorToCompl τ x) =
      φ ⟨P (1, x), hPU 1 _ (Or.inl (show (0 : ℝ) < (1 : I) from one_pos))⟩ := fun x =>
    congrArg φ (Subtype.ext (congrArg (fun y => P (1, y)) (hr x)))
  have hRtorus : ∀ z, R (hτ.torusInCompl z) = CuspCollar.torus (φ := φ) hmem z := fun z => by
    show R (knotExteriorToCompl τ (hτ.exteriorTorusMap z)) = _
    rw [hRext]
    refine congrArg φ (Subtype.ext ?_)
    show P (1, hτ.exteriorTorusMap z) = c (z, _)
    rw [← hc0, hPc]
    exact congrArg c (Prod.ext rfl (Subtype.ext (by simp)))
  have hw0 : p (w (0, 0)) = R (hτ.torusInCompl (1, 1)) := by
    rw [hRtorus]
    refine (hwv (0, 0)).trans (congrArg _ ?_)
    simp [Gaussian.torusExp]
  let e₀ : p ⁻¹' {R (hτ.torusInCompl (1, 1))} := ⟨w (0, 0), hw0⟩
  let Θ := (hq.fundamentalGroupToMulOpposite e₀).comp
    (FundamentalGroup.map R (hτ.torusInCompl (1, 1)))
  -- every element comes from a loop in the complement
  have hsurj : Function.Surjective Θ := fun g => by
    let ρ : Path (w (0, 0)) (g.unop • w (0, 0)) := PathConnectedSpace.somePath _ _
    have hρ0 : p (g.unop • w (0, 0)) = p (w (0, 0)) := hq.map_smul _
    let x₁ : ↥(knotExterior τ) := c ((1, 1), ⟨1, mem_Ici.2 zero_le_one⟩)
    have hx₁ : (φ.symm (p (w (0, 0))) : ↥(knotExterior τ)) = x₁ := by
      rw [hw0, hRtorus]
      show (φ.symm (φ _)).1 = _
      rw [φ.symm_apply_apply]
      rfl
    let α : Path (knotExteriorToCompl τ x₁) (knotExteriorToCompl τ x₁) :=
      ((ρ.map (f := fun q => knotExteriorToCompl τ (φ.symm (p q)).1)
        ((knotExteriorToCompl τ).continuous.comp (continuous_subtype_val.comp
          (φ.symm.continuous.comp hq.continuous)))).cast (by rw [hx₁]) (by rw [hρ0, hx₁]))
    let δ : Path (hτ.torusInCompl (1, 1)) (knotExteriorToCompl τ x₁) :=
      { toFun := fun t => knotExteriorToCompl τ (c ((1, 1), ⟨t, mem_Ici.2 t.2.1⟩))
        continuous_toFun :=
          (knotExteriorToCompl τ).continuous.comp (c.continuous.comp (by fun_prop))
        source' := by
          show knotExteriorToCompl τ _ = knotExteriorToCompl τ _
          exact congrArg _ (hc0 (1, 1))
        target' := rfl }
    have hδ : ∀ t, R (δ t) = R (hτ.torusInCompl (1, 1)) := fun t => by
      show R (knotExteriorToCompl τ _) = _
      rw [hRext, hRtorus]
      refine congrArg φ (Subtype.ext ?_)
      show P (1, c _) = c _
      rw [hPc]
      exact congrArg c (Prod.ext rfl (Subtype.ext (max_eq_right t.2.2)))
    have hRx₁ : R (knotExteriorToCompl τ x₁) = R (hτ.torusInCompl (1, 1)) :=
      (congrArg R δ.target).symm.trans (hδ 1)
    let ρ' : Path (R (hτ.torusInCompl (1, 1))) (R (hτ.torusInCompl (1, 1))) :=
      (ρ.map hq.continuous).cast hw0.symm (hρ0.trans hw0).symm
    have hmemU : ∀ x : I × I,
        P (x.1, (φ.symm (p (ρ x.2))).1) ∈ manifoldInterior 3 ↥(knotExterior τ) :=
      fun x => hPU _ _ (Or.inr (φ.symm _).2)
    have hfix : ∀ u : I, ∀ t : I, p (ρ t) = p (w (0, 0)) →
        φ ⟨P (u, (φ.symm (p (ρ t))).1), hmemU (u, t)⟩ = p (w (0, 0)) := fun u t ht => by
      rw [← φ.eq_symm_apply]
      refine Subtype.ext ?_
      show P (u, (φ.symm (p (ρ t))).1) = (φ.symm (p (w (0, 0)))).1
      rw [ht, hx₁, hPc]
      exact congrArg c (Prod.ext rfl (Subtype.ext (max_eq_left u.2.2)))
    let K : C(I × I, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
      ⟨fun x => φ ⟨P (x.1, (φ.symm (p (ρ x.2))).1), hmemU x⟩,
        φ.continuous.comp ((P.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
          (φ.symm.continuous.comp (hq.continuous.comp
            (ρ.continuous.comp continuous_snd)))))).subtype_mk _)⟩
    have hK : ρ'.Homotopic ((α.map R.continuous).cast hRx₁.symm hRx₁.symm) := ⟨{
      toContinuousMap := K
      map_zero_left := fun t => by
        show φ ⟨P (0, (φ.symm (p (ρ t))).1), _⟩ = p (ρ t)
        rw [← φ.eq_symm_apply]
        exact Subtype.ext (hP0 _)
      map_one_left := fun t => by
        show φ ⟨P (1, (φ.symm (p (ρ t))).1), _⟩ =
          R (knotExteriorToCompl τ (φ.symm (p (ρ t))).1)
        rw [hRext]
      prop' := fun u t ht => by
        show φ ⟨P (u, (φ.symm (p (ρ t))).1), _⟩ = p (ρ t)
        rcases ht with rfl | rfl
        · rw [hfix u 0 (congrArg p ρ.source), ρ.source]
        · rw [hfix u 1 ((congrArg p ρ.target).trans hρ0), ρ.target, hρ0] }⟩
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((δ.trans α).trans δ.symm)), ?_⟩
    show hq.fundamentalGroupToMulOpposite e₀ _ = g
    rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
    let e₁ : p ⁻¹' {R (hτ.torusInCompl (1, 1))} := ⟨g.unop • w (0, 0), hρ0.trans hw0⟩
    refine (congrArg Subtype.val (hq.isCoveringMap.monodromy_eq_of_map_eq (ey := e₁)
      (Path.Homotopic.Quotient.mk ρ) ?_)).symm
    refine Path.Homotopic.Quotient.eq.2 ?_
    have hconj : (((δ.trans α).trans δ.symm).map R.continuous).Homotopic ρ' := by
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
      exact (trans_trans_symm_homotopic (δ.map R.continuous) hδ (α.map R.continuous)
        hRx₁.symm).trans hK.symm
    obtain ⟨F⟩ := hconj.symm
    exact ⟨F.cast rfl rfl⟩
  -- the meridian goes to the first element
  have hmer : Θ (hτ.slopeLoopClass 1 0) = MulOpposite.op m := by
    show hq.fundamentalGroupToMulOpposite e₀ _ = _
    rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
    let e₁ : p ⁻¹' {R (hτ.torusInCompl (1, 1))} := ⟨m • w (0, 0), (hq.map_smul m).trans hw0⟩
    let L : Path (w (0, 0)) (m • w (0, 0)) :=
      { toFun := fun t => w (0, t)
        continuous_toFun := w.continuous.comp (by fun_prop)
        source' := by simp
        target' := by simpa using (hw 0 0).2 }
    refine (congrArg Subtype.val (hq.isCoveringMap.monodromy_eq_of_map_eq (ey := e₁)
      (Path.Homotopic.Quotient.mk L) ?_)).symm
    have hloop : hτ.slopeLoopClass 1 0 = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((circlePath.map (torusCurve 1 0).continuous).map
          hτ.torusInCompl.continuous).cast (by simp [torusCurve]) (by simp [torusCurve]))) := by
      simp only [IsTube.slopeLoopClass, torusBaseClass, FundamentalGroup.mapOfEq_apply]
      rfl
    rw [hloop]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    show p (w (0, t)) = R (hτ.torusInCompl _)
    rw [hRtorus]
    refine (hwv (0, t)).trans (congrArg _ ?_)
    show _ = torusCurve 1 0 (Circle.exp (2 * Real.pi * t))
    simp [Gaussian.torusExp, torusCurve]
  let ψ' := ψ.op.comp Θ
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have hψ' : ψ' = 1 := hτ.eq_one_of_meridian (EuclideanSpace ℝ (Fin 3)) ψ' (by
    show ψ.op (Θ (hτ.slopeLoopClass 1 0)) = 1
    rw [hmer]
    exact congrArg MulOpposite.op hψ)
  refine MonoidHom.ext fun g => ?_
  obtain ⟨γ, hγ⟩ := hsurj (MulOpposite.op g)
  have := DFunLike.congr_fun hψ' γ
  rw [show ψ' γ = ψ.op (Θ γ) from rfl, hγ] at this
  exact congrArg MulOpposite.unop this

end Canon
