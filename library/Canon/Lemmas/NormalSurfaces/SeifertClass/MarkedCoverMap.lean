/-
The lift of a homeomorphism to marked covers.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.NormalSurfaces.SeifertClass.Monodromy
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Lifting a homeomorphism

A homeomorphism of two manifolds with marked covers gives an isomorphism of their groups.  When
this respects the maps to the orbifold groups it lifts to a homeomorphism of the covers that is
equivariant for the isomorphism of the orbifold groups, and the exponent of the fibre is then the
degree of the lift along the circles.

## Main results

* `NormalSurfaces.SeifertClass.FibreCover.exists_equivariant_lift`: the lift.
* `NormalSurfaces.SeifertClass.MarkedCover.exists_groupMap`: the isomorphism and its lift.
-/

open Manifold3
open scoped Manifold unitInterval

universe u v

noncomputable section

namespace NormalSurfaces.SeifertClass

/-- The circle through a point, run once forwards. -/
def circleThrough (a : ℂ × Circle) : Path a a where
  toFun t := (a.1, a.2 * Circle.exp (2 * Real.pi * (t : ℝ)))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The degree along the circle of the circle through a point. -/
theorem fundamentalGroupEquiv_circleThrough (a : ℂ × Circle) :
    Circle.fundamentalGroupEquiv a.2 (FundamentalGroup.map (ContinuousMap.snd : C(ℂ × Circle,
      Circle)) a (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleThrough a)))) =
      Multiplicative.ofAdd 1 := by
  obtain ⟨θ, hθ⟩ := (⟨(a.2 : ℂ).arg, Circle.exp_arg a.2⟩ : ∃ θ, Circle.exp θ = a.2)
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff
    ((circleThrough a).map continuous_snd) ⟨fun t => θ + 2 * Real.pi * (t : ℝ), by fun_prop⟩
    (fun t => ?_) 1).2 ?_
  · show Circle.exp (θ + 2 * Real.pi * (t : ℝ)) = _
    rw [Circle.exp_add, hθ]
    rfl
  · simp

/-- The degree along the circle of the image of a circle under a map of degree `k` on circles. -/
theorem fundamentalGroupEquiv_map_circleThrough (H : C(ℂ × Circle, ℂ × Circle)) {a e : ℂ × Circle}
    (ha : H a = e) {k : ℤ} {l : ℂ × Circle → ℝ} (hl : Continuous l)
    (hH : ∀ y, (H y).2 = y.2 ^ k * Circle.exp (l y)) :
    Circle.fundamentalGroupEquiv e.2 (FundamentalGroup.map (ContinuousMap.snd : C(ℂ × Circle,
      Circle)) e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((circleThrough a).map H.continuous).cast ha.symm ha.symm)))) =
      Multiplicative.ofAdd k := by
  obtain ⟨θ, hθ⟩ := (⟨(a.2 : ℂ).arg, Circle.exp_arg a.2⟩ : ∃ θ, Circle.exp θ = a.2)
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff
    ((((circleThrough a).map H.continuous).cast ha.symm ha.symm).map continuous_snd)
    ⟨fun t => k * (θ + 2 * Real.pi * (t : ℝ)) + l (circleThrough a t), by fun_prop⟩
    (fun t => ?_) k).2 ?_
  · show Circle.exp (k * (θ + 2 * Real.pi * (t : ℝ)) + l (circleThrough a t)) =
      (H (circleThrough a t)).2
    rw [hH, Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_add, hθ]
    rfl
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, Path.source, Path.target]
    ring

namespace FibreCover

variable {M : Type u} [TopologicalSpace M] {S : SeifertFibration M} {G : Type*} [Group G]
  (P : FibreCover S G) {N : Type v} [TopologicalSpace N] {S' : SeifertFibration N} {G' : Type*}
  [Group G'] (P' : FibreCover S' G')

/-- **The equivariant lift of a homeomorphism.** -/
theorem exists_equivariant_lift (f : M ≃ₜ N) (θ : G ≃* G') {a e : ℂ × Circle}
    (he : P'.proj e = f (P.proj a))
    (hkey : ∀ c : FundamentalGroup M (P.proj a),
      (P'.isCoveringMap.monodromy (FundamentalGroup.map (f : C(M, N)) _ c) ⟨e, he⟩ : ℂ × Circle) =
        P'.deck (θ (P.monodromyHom a c))⁻¹ e) :
    ∃ H : ℂ × Circle ≃ₜ ℂ × Circle, H a = e ∧ (∀ x, P'.proj (H x) = f (P.proj x)) ∧
      ∀ q x, H (P.deck q x) = P'.deck (θ q) (H x) := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  let := P.action
  let := P'.action
  let p : C(ℂ × Circle, M) := ⟨P.proj, P.isCoveringMap.continuous⟩
  let F : C(ℂ × Circle, N) := (f : C(M, N)).comp p
  obtain ⟨H, ⟨hHa, hH⟩, -⟩ :=
    P'.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le (f := F) (a₀ := a) (e₀ := e) he
      (by
        rw [← P'.isQuotientCoveringMap.ker_monodromyPerm (x := F a) ⟨e, he⟩]
        rintro _ ⟨l, rfl⟩
        have hone : P.monodromyHom a (FundamentalGroup.map p a l) = 1 := by
          rw [← inv_one]
          refine P.monodromyHom_eq ?_
          rw [P.deck_one]
          exact congrArg Subtype.val (P.isCoveringMap.monodromy_map l)
        have hmap : FundamentalGroup.map F a l =
            FundamentalGroup.map (f : C(M, N)) _ (FundamentalGroup.map p a l) := by
          induction l using Quotient.inductionOn with | _ L => rfl
        rw [MonoidHom.mem_ker]
        refine DFunLike.ext' ?_
        rw [IsCoveringMap.coe_monodromyPerm]
        refine (P'.isQuotientCoveringMap.monodromy_eq_id_iff ⟨e, he⟩).2 (Subtype.ext ?_)
        have h := hkey (FundamentalGroup.map p a l)
        rw [hone, map_one, inv_one, P'.deck_one] at h
        rw [hmap]
        exact h)
  have hproj : ∀ x, P'.proj (H x) = f (P.proj x) := congrFun hH
  have hbase : ∀ q, H (P.deck q a) = P'.deck (θ q) e := fun q => by
    let L : Path a (P.deck q a) := PathConnectedSpace.somePath _ _
    let γ : Path (P.proj a) (P.proj a) :=
      (L.map P.isCoveringMap.continuous).cast rfl (P.proj_deck q a).symm
    have h := hkey (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    rw [P.monodromyHom_fromPath L γ (fun _ => rfl), map_inv, inv_inv] at h
    rw [← h]
    exact (P'.monodromy_eq_of_lift (γ.map f.continuous) (e := ⟨e, he⟩)
      ((L.map H.continuous).cast hHa.symm rfl) fun t => (hproj (L t)).symm).symm
  have heq : ∀ q x, H (P.deck q x) = P'.deck (θ q) (H x) := fun q => congrFun <|
    P'.isCoveringMap.eq_of_comp_eq (H.continuous.comp (P.continuous_deck q))
      ((P'.continuous_deck _).comp H.continuous)
      (funext fun x => by simp [hproj, P.proj_deck, P'.proj_deck]) a (by simp [hbase, hHa])
  have hloc : IsLocalHomeomorph H := by
    refine IsLocalHomeomorph.of_comp (g := P'.proj) ?_ P'.isCoveringMap.isLocalHomeomorph
      H.continuous
    rw [hH]
    exact f.isLocalHomeomorph.comp P.isCoveringMap.isLocalHomeomorph
  have hbij : Function.Bijective H := by
    refine ⟨fun x y hxy => ?_, fun z => ?_⟩
    · obtain ⟨q, rfl⟩ := P.exists_deck_eq (f.injective (by rw [← hproj, ← hproj, hxy]) :
        P.proj x = P.proj y)
      rw [heq] at hxy
      have : θ q = 1 := P'.deck_left_injective (H y) (by simpa using hxy)
      rw [map_eq_one_iff θ θ.injective] at this
      rw [this, P.deck_one]
    · obtain ⟨x, hx⟩ := P.isQuotientCoveringMap.surjective (f.symm (P'.proj z))
      obtain ⟨q, rfl⟩ := P'.exists_deck_eq (a := z) (b := H x)
        (by rw [hproj, hx, f.apply_symm_apply])
      exact ⟨P.deck (θ.symm q) x, by rw [heq, θ.apply_symm_apply]⟩
  exact ⟨hloc.toHomeomorphOfBijective hbij, hHa, hproj, heq⟩

end FibreCover

namespace MarkedCover

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {ε : Bool}
  {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ} {N : Type v} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]
  {o' : Manifold.Orientation (𝓡 3) N} {S' : SeifertFibration N} {ε' : Bool} {g' r' : ℕ}
  {α' : Fin r' → ℕ} {β' : Fin r' → ℤ} {b' : ℤ}

/-- **The isomorphism of the groups of a homeomorphism, with its lift.** -/
theorem exists_groupMap [ConnectedSpace N] (P : MarkedCover o S ε g α β b)
    (P' : MarkedCover o' S' ε' g' α' β' b') (f : M ≃ₜ N) :
    ∃ φ : SeifertGroup ε g α β b ≃* SeifertGroup ε' g' α' β' b',
      (∃ δ : Path (f (P.proj P.basePoint)) (P'.proj P'.basePoint), ∀ x,
        P'.presentation (φ x) = FundamentalGroup.fundamentalGroupMulEquivOfPath δ
          (FundamentalGroup.map (f : C(M, N)) _ (P.presentation x))) ∧
      ∀ (eQ : OrbifoldGroup ε g α ≃* OrbifoldGroup ε' g' α') (s : ℤˣ),
        (∀ x, eQ (toOrbifold ε g α β b x) = toOrbifold ε' g' α' β' b' (φ x)) →
        φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ) →
        ∃ H : ℂ × Circle ≃ₜ ℂ × Circle, (∀ a, P'.proj (H a) = f (P.proj a)) ∧
          (∀ q a, H (P.toFibreCover.deck q a) = P'.toFibreCover.deck (eQ q) (H a)) ∧
          ∀ (s' : ℤ) (l : ℂ × Circle → ℝ), Continuous l →
            (∀ y, (H y).2 = y.2 ^ s' * Circle.exp (l y)) → s' = s := by
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have : PathConnectedSpace N := PathConnectedSpace.of_locallyPathConnectedSpace
  let δ : Path (f (P.proj P.basePoint)) (P'.proj P'.basePoint) := PathConnectedSpace.somePath _ _
  let fstar := MulEquiv.ofBijective (FundamentalGroup.map (f : C(M, N)) (P.proj P.basePoint))
    (FundamentalGroup.map_homeomorph_bijective f _)
  refine ⟨P.presentation.trans (fstar.trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).trans P'.presentation.symm)),
    ⟨δ, fun x => by simp [fstar]⟩, fun eQ s hcomm hfib => ?_⟩
  have hcov := P'.toFibreCover.isCoveringMap
  obtain ⟨⟨e, he⟩, he'⟩ : ∃ z, z = hcov.monodromy (Path.Homotopic.Quotient.mk δ.symm)
      ⟨P'.basePoint, rfl⟩ := ⟨_, rfl⟩
  -- the lift of the tether
  have hδ : (hcov.monodromy (Path.Homotopic.Quotient.mk δ) ⟨e, he⟩ : ℂ × Circle) =
      P'.basePoint := by
    rw [he', ← hcov.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reflSymmTrans δ).symm⟩,
      Path.Homotopic.Quotient.mk_refl, hcov.monodromy_refl]
    rfl
  obtain ⟨H, hHa, hproj, heq⟩ := P.toFibreCover.exists_equivariant_lift P'.toFibreCover f eQ he
    fun c => by
      have hν := hcomm (P.presentation.symm c)
      rw [← P.monodromyHom_presentation, ← P'.monodromyHom_presentation] at hν
      simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply] at hν
      have h := P'.toFibreCover.deck_monodromyHom P'.basePoint
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ (fstar c))
      rw [← hν, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
        hcov.monodromy_trans_apply, hcov.monodromy_trans_apply] at h
      refine congrArg Subtype.val ((hcov.monodromy_bijective
        (Path.Homotopic.Quotient.mk δ)).1 (a₂ := ⟨P'.toFibreCover.deck _ e,
          (P'.toFibreCover.proj_deck _ e).trans he⟩) (Subtype.ext ?_))
      rw [P'.toFibreCover.monodromy_deck (Path.Homotopic.Quotient.mk δ) _ ⟨e, he⟩, hδ, h, ← he']
      rfl
  refine ⟨H, hproj, heq, fun s' l hl hH2 => ?_⟩
  -- the lifts of the fibre
  have hδ0 : δ.toContinuousMap 0 = P'.proj e := δ.source.trans he.symm
  let Δ : Path e P'.basePoint :=
    ⟨hcov.liftPath δ.toContinuousMap e hδ0, hcov.liftPath_zero _ _ _, hδ⟩
  let A : Path e e := ((circleThrough P.basePoint).map H.continuous).cast hHa.symm hHa.symm
  let p' : C(ℂ × Circle, N) := ⟨P'.proj, hcov.continuous⟩
  let pr : C(ℂ × Circle, Circle) := ContinuousMap.snd
  obtain ⟨γ, hγ, hPh⟩ := P.presentation_fibre
  obtain ⟨γ', hγ', hPh'⟩ := P'.presentation_fibre
  have hclass : FundamentalGroup.map p' _ (FundamentalGroup.fundamentalGroupMulEquivOfPath Δ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk A))) =
      FundamentalGroup.map p' _ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (circleThrough P'.basePoint))) ^ (s : ℤ) := by
    have e₁ : FundamentalGroup.map p' _ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (circleThrough P'.basePoint))) =
        P'.presentation (PresentedGroup.of none) := by
      rw [hPh']
      exact congrArg (fun z => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk z))
        (Path.ext (funext fun t => (hγ' t).symm))
    rw [e₁, ← map_zpow, ← hfib]
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, hPh]
    exact congrArg (fun z => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk z))
      (Path.ext (funext fun t => by
        simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
        split_ifs <;>
        first
          | exact congrFun (hcov.liftPath_lifts δ.toContinuousMap e hδ0) _
          | (show P'.proj (H _) = f _; rw [hproj, hγ]; rfl)))
  rw [← map_zpow] at hclass
  have hlift : FundamentalGroup.fundamentalGroupMulEquivOfPath Δ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk A)) = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (circleThrough P'.basePoint)) ^ (s : ℤ) :=
    hcov.injective_path_homotopic_map P'.basePoint P'.basePoint hclass
  have hdeg := congrArg (fun z => Circle.fundamentalGroupEquiv P'.basePoint.2
    (FundamentalGroup.map pr P'.basePoint z)) hlift
  simp only [map_zpow, pr] at hdeg
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath] at hdeg
  have hA : Circle.fundamentalGroupEquiv e.2 (FundamentalGroup.map pr e
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk A))) = Multiplicative.ofAdd s' :=
    fundamentalGroupEquiv_map_circleThrough (H : C(ℂ × Circle, ℂ × Circle)) hHa hl hH2
  have hdeg' : Multiplicative.ofAdd s' = Multiplicative.ofAdd 1 ^ (s : ℤ) :=
    (hA.symm.trans
      (Circle.fundamentalGroupEquiv_mulEquivOfPath (Δ.map continuous_snd) _).symm).trans
      (hdeg.trans ((map_zpow _ _ _).trans
        (congrArg (· ^ (s : ℤ)) (fundamentalGroupEquiv_circleThrough P'.basePoint))))
  have := congrArg Multiplicative.toAdd hdeg'
  simpa using this

end MarkedCover

end NormalSurfaces.SeifertClass
