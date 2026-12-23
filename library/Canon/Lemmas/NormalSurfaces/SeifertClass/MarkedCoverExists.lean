/-
A marked presentation makes a cover by the plane times the circle a marked one.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedPresentation
import Canon.Lemmas.NormalSurfaces.SeifertClass.TubeTurning
import Canon.Lemmas.NormalSurfaces.SeifertClass.TurningLift
import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# Marking a cover

A cover by the plane times the circle whose deck group reads the loops of a marked presentation
becomes a marked cover: the generators are lifted off the core of the regular tube, and there the
relator of the base is the meridian, whose lifts turn once in all about the centre of the tube,
while the relators of the cone points are fibres, whose lifts do not turn.

## Main results

* `NormalSurfaces.SeifertClass.exists_fibre_lift`: the closed lift of the fibre of the torus.
* `NormalSurfaces.SeifertClass.liftStep_tether_conj`: the action of the loops of the torus.
* `NormalSurfaces.SeifertClass.exists_markedCover_of_fibreCover`: the marked cover.
-/

open Set Function Manifold3 FundamentalGroup
open scoped Manifold unitInterval

noncomputable section

universe u

namespace NormalSurfaces.SeifertClass

/-- A finitely presented group is countable. -/
theorem countable_presentedGroup {X : Type*} [Countable X] (R : Set (FreeGroup X)) :
    Countable (PresentedGroup R) :=
  (PresentedGroup.mk_surjective R).countable

/-- Lifts of homotopic paths from one point reach one point. -/
theorem lift_end_eq {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (cov : IsCoveringMap p) {x x' : X} {γ γ' : Path x x'} (h : γ.Homotopic γ') {a b b' : E}
    (Γ : Path a b) (Γ' : Path a b') (hΓ : ∀ t, p (Γ t) = γ t) (hΓ' : ∀ t, p (Γ' t) = γ' t) :
    b = b' := by
  have h₀ : γ.toContinuousMap 0 = p a := by
    rw [← Γ.source]
    exact (hΓ 0).symm
  have h₁ : γ'.toContinuousMap 0 = p a := by
    rw [← Γ'.source]
    exact (hΓ' 0).symm
  have := cov.liftPath_apply_one_eq_of_homotopicRel h a h₀ h₁
  rw [← (cov.eq_liftPath_iff' h₀ (Γ := Γ.toContinuousMap)).2 ⟨funext hΓ, Γ.source⟩,
    ← (cov.eq_liftPath_iff' h₁ (Γ := Γ'.toContinuousMap)).2 ⟨funext hΓ', Γ'.source⟩] at this
  exact (Γ.target.symm.trans this).trans Γ'.target

/-- Lifts with common ends of homotopic paths are homotopic. -/
theorem lift_homotopic {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (cov : IsCoveringMap p) {x x' : X} {γ γ' : Path x x'} (h : γ.Homotopic γ') {a b : E}
    (Γ Γ' : Path a b) (hΓ : ∀ t, p (Γ t) = γ t) (hΓ' : ∀ t, p (Γ' t) = γ' t) :
    Γ.Homotopic Γ' := by
  refine (cov.homotopicRel_iff_comp (f₀ := Γ.toContinuousMap) (f₁ := Γ'.toContinuousMap)
    (S := {0, 1}) ⟨0, Or.inl rfl, Γ.source.trans Γ'.source.symm⟩).2 ?_
  rwa [show ContinuousMap.comp ⟨p, cov.continuous⟩ Γ.toContinuousMap = γ.toContinuousMap from
      ContinuousMap.ext hΓ,
    show ContinuousMap.comp ⟨p, cov.continuous⟩ Γ'.toContinuousMap = γ'.toContinuousMap from
      ContinuousMap.ext hΓ']

/-- The angle gained along a closed lift of a fibre is a full turn: a lift of a loop and a
conjugate of it by a path reach the same real number. -/
theorem angle_fibre_eq {a₀ t₀ : ℂ × Circle} {Pτ : Path a₀ t₀} {PF : Path t₀ t₀}
    {c : Path a₀ a₀} (hhom : ((Pτ.trans PF).trans Pτ.symm).Homotopic c) {u v w : C(I, ℝ)}
    (hu : ∀ t, Circle.exp (u t) = (Pτ t).2) (hv : ∀ t, Circle.exp (v t) = (PF t).2)
    (huv : v 0 = u 1) (hw : ∀ t, Circle.exp (w t) = (c t).2) (hw0 : w 0 = u 0) :
    v 1 - v 0 = w 1 - w 0 := by
  let p₁ : Path (u 0) (u 1) := ⟨u, rfl, rfl⟩
  let p₂ : Path (u 1) (v 1) := ⟨v, huv, rfl⟩
  let p₃ : Path (v 1) (u 0 + (v 1 - u 1)) :=
    ⟨⟨fun t => u (unitInterval.symm t) + (v 1 - u 1), by fun_prop⟩, by simp, by simp⟩
  have hv1 : Circle.exp (v 1) = Circle.exp (u 1) := by rw [hv, hu, PF.target, Pτ.target]
  have he : ∀ t, Circle.exp (((p₁.trans p₂).trans p₃) t) =
      (((Pτ.trans PF).trans Pτ.symm) t).2 := fun t => by
    simp only [Path.trans_apply]
    split_ifs
    · exact hu _
    · exact hv _
    · show Circle.exp (u (unitInterval.symm _) + (v 1 - u 1)) = (Pτ (unitInterval.symm _)).2
      rw [Circle.exp_add, Circle.exp_sub, hv1, div_self', mul_one, hu]
  have := lift_end_eq Circle.isCoveringMap_exp (hhom.map ⟨Prod.snd, continuous_snd⟩)
    ((p₁.trans p₂).trans p₃) (⟨w, hw0, rfl⟩ : Path (u 0) (w 1)) he hw
  linarith

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- The tether lifts from the base point, the fibre of the torus lifts from its end to a loop,
and conjugated by the tether this loop is the circle through the base point. -/
theorem exists_fibre_lift (P : MarkedPresentation o S ε g α β b)
    (C : FibreCover S (OrbifoldGroup ε g α)) {a₀ : ℂ × Circle} (ha₀ : C.proj a₀ = P.basePoint)
    {γc : Path (P.basePoint : M) P.basePoint}
    (hγc : ∀ t : I, γc t = C.proj (a₀.1, a₀.2 * Circle.exp (2 * Real.pi * (t : ℝ))))
    (hγcc : P.presentation (PresentedGroup.of none) =
      fromPath (Path.Homotopic.Quotient.mk γc)) :
    ∃ (t₀ : ℂ × Circle) (Pτ : Path a₀ t₀) (PF : Path t₀ t₀) (circ : Path a₀ a₀),
      (∀ t, C.proj (Pτ t) = (P.tether t : M)) ∧
      (∀ t, C.proj (PF t) = (P.torusFibre t : M)) ∧
      (∀ t : I, circ t = (a₀.1, a₀.2 * Circle.exp (2 * Real.pi * (t : ℝ)))) ∧
      ((Pτ.trans PF).trans Pτ.symm).Homotopic circ := by
  let := C.action
  have hcov := C.isCoveringMap
  let inc : C(↥(P.tube.coreᶜ), M) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the lift of the tether
  let tet : C(I, M) := ⟨fun t => (P.tether t : M), continuous_subtype_val.comp P.tether.continuous⟩
  have htet : tet 0 = C.proj a₀ := by simp [tet, ha₀]
  set τ := hcov.liftPath tet a₀ htet
  have hτp : ∀ t, C.proj (τ t) = (P.tether t : M) := congrFun (hcov.liftPath_lifts tet a₀ htet)
  have hτ0 : τ 0 = a₀ := hcov.liftPath_zero tet a₀ htet
  set t₀ := τ 1
  let Pτ : Path a₀ t₀ := ⟨τ, hτ0, rfl⟩
  have hPτ : ∀ t, C.proj (Pτ t) = (P.tether t : M) := hτp
  have hPτs : ∀ t, C.proj (Pτ.symm t) = (P.tether.symm t : M) := fun t => hτp _
  have ht₀ : C.proj t₀ = P.tube.boundaryPoint (1, 1) := by
    rw [show C.proj t₀ = _ from hτp 1, P.tether.target, P.torusPoint_eq]
  -- the lift of the fibre on the torus
  let fib : C(I, M) :=
    ⟨fun t => (P.torusFibre t : M), continuous_subtype_val.comp P.torusFibre.continuous⟩
  have hfib0 : fib 0 = C.proj t₀ := by simp [fib, ht₀, P.torusPoint_eq]
  set F := hcov.liftPath fib t₀ hfib0
  have hFp : ∀ t, C.proj (F t) = (P.torusFibre t : M) :=
    congrFun (hcov.liftPath_lifts fib t₀ hfib0)
  have hF0 : F 0 = t₀ := hcov.liftPath_zero fib t₀ hfib0
  let bk : C(I, M) :=
    ⟨fun t => (P.tether.symm t : M), continuous_subtype_val.comp P.tether.symm.continuous⟩
  have hbk : bk 0 = C.proj (F 1) := by simp [bk, hFp 1]
  set R := hcov.liftPath bk (F 1) hbk
  have hRp : ∀ t, C.proj (R t) = (P.tether.symm t : M) :=
    congrFun (hcov.liftPath_lifts bk (F 1) hbk)
  let P₁ : Path a₀ (R 1) := (Pτ.trans (⟨F, hF0, rfl⟩ : Path t₀ (F 1))).trans
    (⟨R, hcov.liftPath_zero bk (F 1) hbk, rfl⟩ : Path (F 1) (R 1))
  let δ : Path P.basePoint P.basePoint := (P.tether.trans P.torusFibre).trans P.tether.symm
  have hP₁ : ∀ t, C.proj (P₁ t) = (δ t : M) := fun t => by
    simp only [P₁, δ, Path.trans_apply]
    split_ifs
    exacts [hPτ _, hFp _, hRp _]
  -- the circle through the base point
  have hh : γc.Homotopic (δ.map inc.continuous) := by
    have h := hγcc.symm.trans ((P.presentation_of none).trans
      (congrArg (FundamentalGroup.map inc P.basePoint) P.gen_none))
    exact Path.Homotopic.Quotient.exact h
  let circ : Path a₀ a₀ := ⟨⟨fun t => (a₀.1, a₀.2 * Circle.exp (2 * Real.pi * (t : ℝ))),
    by fun_prop⟩, by simp, by simp⟩
  have hcirc : ∀ t, C.proj (circ t) = γc t := fun t => (hγc t).symm
  have hR1 : R 1 = a₀ := (lift_end_eq hcov hh circ P₁ hcirc hP₁).symm
  have hRτ : ∀ t, R t = τ (unitInterval.symm t) := by
    have := hcov.eq_of_comp_eq (g₁ := fun t => R t) (g₂ := fun t => τ (unitInterval.symm t))
      R.continuous (τ.continuous.comp unitInterval.continuous_symm)
      (funext fun t => (hRp t).trans (hτp _).symm) 1 (by simp [hR1, hτ0])
    exact congrFun this
  have hF1 : F 1 = t₀ := by
    rw [← hcov.liftPath_zero bk (F 1) hbk, show R 0 = _ from hRτ 0, unitInterval.symm_zero]
  let PF : Path t₀ t₀ := ⟨F, hF0, hF1⟩
  have hhom : ((Pτ.trans PF).trans Pτ.symm).Homotopic circ := by
    refine lift_homotopic hcov hh.symm _ circ (fun t => ?_) hcirc
    simp only [Path.trans_apply, Path.map_coe, comp_apply, inc, δ]
    split_ifs
    · exact hPτ _
    · exact hFp _
    · exact hPτs _
  exact ⟨t₀, Pτ, PF, circ, hPτ, hFp, fun t => rfl, hhom⟩

/-- The angle along the closed lift of the fibre of the torus gains a full turn. -/
theorem exists_angle_fibre {a₀ t₀ : ℂ × Circle} (Pτ : Path a₀ t₀) (PF : Path t₀ t₀)
    {circ : Path a₀ a₀}
    (hcirc : ∀ t : I, circ t = (a₀.1, a₀.2 * Circle.exp (2 * Real.pi * (t : ℝ))))
    (hhom : ((Pτ.trans PF).trans Pτ.symm).Homotopic circ) :
    ∃ v : C(I, ℝ), (∀ t, Circle.exp (v t) = (PF t).2) ∧ v 1 = v 0 + 2 * Real.pi := by
  obtain ⟨u₀, hu₀⟩ := Circle.exp_surjective a₀.2
  set u := Circle.isCoveringMap_exp.liftPath ⟨fun t => (Pτ t).2, by fun_prop⟩ u₀
    (by show (Pτ 0).2 = _; rw [hu₀, Pτ.source]) with hu
  have hue : ∀ t, Circle.exp (u t) = (Pτ t).2 :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ _ _)
  set v := Circle.isCoveringMap_exp.liftPath ⟨fun t => (PF t).2, by fun_prop⟩ (u 1)
    (by show (PF 0).2 = _; rw [PF.source, hue, Pτ.target]) with hv
  have hve : ∀ t, Circle.exp (v t) = (PF t).2 :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ _ _)
  have hv0 : v 0 = u 1 := Circle.isCoveringMap_exp.liftPath_zero _ _ _
  have hu0 : u 0 = u₀ := Circle.isCoveringMap_exp.liftPath_zero _ _ _
  have hturn : v 1 = v 0 + 2 * Real.pi := by
    have := angle_fibre_eq (Pτ := Pτ) (PF := PF) hhom (u := u) (v := v)
      (w := ⟨fun t => u₀ + 2 * Real.pi * (t : ℝ), by fun_prop⟩) hue hve hv0
      (fun t => by simp [hcirc, Circle.exp_add, hu₀]) (by simp [hu0])
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero] at this
    linarith
  exact ⟨v, hve, hturn⟩

/-- A loop of the class of the inverse of a generator lifts to an edge. -/
theorem exists_edge_lift (P : MarkedPresentation o S ε g α β b)
    (C : FibreCover S (OrbifoldGroup ε g α)) {a₀ : ℂ × Circle} (ha₀ : C.proj a₀ = P.basePoint)
    (hlift : ∀ (γ : Path (P.basePoint : M) P.basePoint) (Γ : I → ℂ × Circle), Continuous Γ →
      (∀ t, C.proj (Γ t) = γ t) → Γ 0 = a₀ → Γ 1 = C.deck (toOrbifold ε g α β b
        (P.presentation.symm (fromPath (Path.Homotopic.Quotient.mk γ)))⁻¹) a₀)
    (a : Gen ε g r) {γe : Path P.basePoint P.basePoint}
    (hγe : fromPath (Path.Homotopic.Quotient.mk γe) = (P.gen (some a))⁻¹) :
    ∃ e : Path a₀ (C.deck (PresentedGroup.of a) a₀), ∀ t, C.proj (e t) = (γe t : M) := by
  let := C.action
  have hcov := C.isCoveringMap
  let inc : C(↥(P.tube.coreᶜ), M) := ⟨Subtype.val, continuous_subtype_val⟩
  let γM : C(I, M) := ⟨fun t => (γe t : M), continuous_subtype_val.comp γe.continuous⟩
  have h0 : γM 0 = C.proj a₀ := by simp [γM, ha₀]
  set Γ := hcov.liftPath γM a₀ h0
  have hp : ∀ t, C.proj (Γ t) = (γe t : M) := congrFun (hcov.liftPath_lifts γM a₀ h0)
  have h1 := hlift (γe.map inc.continuous) Γ Γ.continuous hp
    (hcov.liftPath_zero γM a₀ h0)
  have hcl : fromPath (Path.Homotopic.Quotient.mk (γe.map inc.continuous)) =
      P.presentation (PresentedGroup.of (some a))⁻¹ := by
    rw [map_inv, P.presentation_of, ← map_inv, ← hγe]
    rfl
  rw [hcl, MulEquiv.symm_apply_apply, inv_inv] at h1
  exact ⟨⟨Γ, hcov.liftPath_zero γM a₀ h0, h1.trans (by simp [toOrbifold])⟩, hp⟩

/-- A loop of the torus carried along the tether acts by the turnings of its closed lift. -/
theorem liftStep_tether_conj (P : MarkedPresentation o S ε g α β b)
    (C : FibreCover S (OrbifoldGroup ε g α)) {y : ℂ}
    (hC : ∀ (q : OrbifoldGroup ε g α) (e : ℂ × Circle), e.1 = C.planeMap q y →
      C.proj e ∈ P.tube.core) {a₀ t₀ : ℂ × Circle} {Pτ : Path a₀ t₀}
    (hPτ : ∀ t, C.proj (Pτ t) = (P.tether t : M))
    {Φ : FundamentalGroup ↥(P.tube.coreᶜ) P.basePoint →* Equiv.Perm (OrbifoldGroup ε g α × ℝ)}
    (hΦ : letI := C.action; ∀ γ : Path P.basePoint P.basePoint,
      IsLiftStep C.proj (fun e : ℂ × Circle => e.1) y a₀ (fun t => (γ t).1)
        (Φ (fromPath (Path.Homotopic.Quotient.mk γ))))
    (γ : Path P.torusPoint P.torusPoint) (L : Path t₀ t₀)
    (hL : ∀ s, C.proj (L s) = (γ s : M)) (q : OrbifoldGroup ε g α) (t : ℝ) :
    Φ (fromPath (Path.Homotopic.Quotient.mk ((P.tether.trans γ).trans P.tether.symm))) (q, t) =
      (q, t + turning y fun s => C.planeMap q (L s).1) := by
  let := C.action
  have hdeck : ∀ q e, C.proj (C.deck q e) = C.proj e := C.proj_deck
  have hPτs : ∀ t, C.proj (Pτ.symm t) = (P.tether.symm t : M) := fun t => hPτ _
  set D : Path a₀ a₀ := (Pτ.trans L).trans Pτ.symm
  have hDp : ∀ s, C.proj (D s) = (((P.tether.trans γ).trans P.tether.symm) s : M) := fun s => by
    simp only [D, Path.trans_apply]
    split_ifs
    · exact hPτ _
    · exact hL _
    · exact hPτs _
  obtain ⟨h1, h2⟩ := hΦ ((P.tether.trans γ).trans P.tether.symm) q (fun s => C.deck q (D s))
    ((C.continuous_deck q).comp D.continuous) (funext fun s => (hdeck q _).trans (hDp s))
    (by simp; rfl) t
  refine Prod.ext (C.deck_left_injective a₀ (h1.symm.trans (by simp))) (h2.trans ?_)
  congr 1
  have hne : ∀ e : ℂ × Circle, C.proj e ∉ P.tube.core → C.planeMap q e.1 ≠ y := fun e he h =>
    he (hdeck q e ▸ hC 1 (C.deck q e) (by rw [C.fst_deck, h, C.planeMap_one]))
  have hm : Continuous fun e : ℂ × Circle => C.planeMap q e.1 :=
    (C.continuous_planeMap q).comp continuous_fst
  rw [show ((fun e : ℂ × Circle => e.1) ∘ fun s => C.deck q (D s)) =
      ⇑(((Pτ.map hm).trans (L.map hm)).trans (Pτ.map hm).symm) by
    funext s
    simp only [comp_apply, C.fst_deck, D, Path.trans_apply, Path.map_coe, Path.symm_apply]
    split_ifs <;> rfl]
  have hτn : ∀ s, Pτ.map hm s ≠ y := fun s => hne _ (hPτ s ▸ (P.tether s).2)
  have hLn : ∀ s, L.map hm s ≠ y := fun s => hne _ (hL s ▸ (γ s).2)
  rw [turning_trans _ (Pτ.map hm).symm (fun s => ?_) (fun s => hτn _), turning_trans _ _ hτn hLn,
    turning_symm _ hτn]
  · simp [Function.comp_def]
  · simp only [Path.trans_apply]
    split_ifs
    · exact hτn _
    · exact hLn _

/-- The lift of the fibre of the torus stays over one point of the plane. -/
theorem fst_lift_torusFibre (P : MarkedPresentation o S ε g α β b)
    (C : FibreCover S (OrbifoldGroup ε g α)) [Countable (OrbifoldGroup ε g α)] {t₀ : ℂ × Circle}
    (PF : Path t₀ t₀) (hFp : ∀ t, C.proj (PF t) = (P.torusFibre t : M)) (s : I) :
    (PF s).1 = t₀.1 := by
  let := C.action
  refine Eq.trans ?_ (congrArg Prod.fst PF.source)
  exact C.fst_eq_of_fibres PF.continuous (fun s s' => by
    rw [hFp, hFp, P.torusFibre_eq, P.torusFibre_eq,
      SeifertFibration.FibredTube.boundaryPoint, SeifertFibration.FibredTube.boundaryPoint,
      P.tube.rel_toFun_iff]
    refine ⟨Circle.exp (2 * Real.pi * (s' : ℝ)) * (Circle.exp (2 * Real.pi * (s : ℝ)))⁻¹,
      Prod.ext (Subtype.ext ?_) ?_⟩
    · simp only [solidTorusAct_fst]
      rw [← Circle.coe_mul, ← mul_zpow, inv_mul_cancel_right]
    · simp [solidTorusAct_snd, P.α_eq]) s 0

/-- **Marking a cover.**  If the lifts of loops end where the presentation says and the circle
through the base point is the fibre, the cover can be marked. -/
theorem exists_markedCover_of_fibreCover (P : MarkedPresentation o S ε g α β b)
    (C : FibreCover S (OrbifoldGroup ε g α)) (hpos : ∀ a, IsPositiveAt o C.proj a)
    {a₀ : ℂ × Circle} (ha₀ : C.proj a₀ = P.basePoint)
    (hlift : ∀ (γ : Path (P.basePoint : M) P.basePoint) (Γ : I → ℂ × Circle), Continuous Γ →
      (∀ t, C.proj (Γ t) = γ t) → Γ 0 = a₀ → Γ 1 = C.deck (toOrbifold ε g α β b
        (P.presentation.symm (fromPath (Path.Homotopic.Quotient.mk γ)))⁻¹) a₀)
    (hfib : ∃ γ : Path (P.basePoint : M) P.basePoint,
      (∀ t : I, γ t = C.proj (a₀.1, a₀.2 * Circle.exp (2 * Real.pi * (t : ℝ)))) ∧
        P.presentation (PresentedGroup.of none) = fromPath (Path.Homotopic.Quotient.mk γ)) :
    ∃ Q : MarkedCover o S ε g α β b, Q.toFibreCover = C := by
  let := C.action
  have : Countable (cond ε Bool Unit) := by
    cases ε <;> simp only [cond_true, cond_false] <;> infer_instance
  have : Countable (OrbifoldGroup ε g α) := countable_presentedGroup _
  let inc : C(↥(P.tube.coreᶜ), M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨γc, hγc, hγcc⟩ := hfib
  obtain ⟨t₀, Pτ, PF, circ, hPτ, hFp, hcirc, hhom⟩ := exists_fibre_lift P C ha₀ hγc hγcc
  have ht₀ : C.proj t₀ = P.tube.boundaryPoint (1, 1) := by
    rw [← Pτ.target, hPτ 1, P.tether.target, P.torusPoint_eq]
  obtain ⟨v, hve, hturn⟩ := exists_angle_fibre Pτ PF hcirc hhom
  -- the meridian
  obtain ⟨y, m, hmc, hm0, hm1, hmp, hcore, hone, hzero⟩ :=
    exists_meridian_lift (P := C) P.α_eq P.isPositive hpos ht₀ PF.continuous PF.source PF.target
      (fun t => (hFp t).trans (P.torusFibre_eq t)) v.continuous hve hturn
  have hC : ∀ (q : OrbifoldGroup ε g α) (e : ℂ × Circle), e.1 = C.planeMap q y →
      C.proj e ∈ P.tube.core := fun q e he => by
    have hy := hcore 1
    rw [P.tube.core_eq_fibre_centre] at hy ⊢
    exact S.fibres.trans' hy ((C.fibres_iff (y, 1) e).2 ⟨q, he.symm⟩)
  obtain ⟨Φ, hΦ⟩ := exists_liftStep (π := fun e : ℂ × Circle => e.1) (y := y) (C := P.tube.core)
    (a₀ := a₀) C.isQuotientCoveringMap continuous_fst
    (fun e he => hC 1 e (by rw [C.planeMap_one, he])) P.basePoint ha₀
  -- the edges
  have hex : ∀ a : Gen ε g r, ∃ γ : Path P.basePoint P.basePoint,
      fromPath (Path.Homotopic.Quotient.mk γ) = (P.gen (some a))⁻¹ := fun a =>
    Path.Homotopic.Quotient.mk_surjective _
  choose γe hγe using hex
  have hex' := fun a => exists_edge_lift P C ha₀ hlift a (hγe a)
  choose edge hedge using hex'
  set c : Gen ε g r → OrbifoldGroup ε g α → ℝ :=
    fun a q => turning y fun t => (C.deck q (edge a t)).1
  have hdeck : ∀ q e, C.proj (C.deck q e) = C.proj e := C.proj_deck
  have hstep : ∀ a, Φ (P.gen (some a))⁻¹ = letterStep PresentedGroup.of c a := fun a =>
    Equiv.ext fun ⟨q, t⟩ => by
      rw [← hγe a]
      obtain ⟨h1, h2⟩ := hΦ (γe a) q (fun s => C.deck q (edge a s))
        ((C.continuous_deck q).comp (edge a).continuous)
        (funext fun s => (hdeck q _).trans (hedge a s)) (by simp; rfl) t
      refine Prod.ext (C.deck_left_injective a₀ (h1.symm.trans ?_)) h2
      simp [letterStep, C.deck_mul]
  have hconj := liftStep_tether_conj P C hC hPτ hΦ
  have hnone : Φ (P.gen none) = 1 := Equiv.ext fun ⟨q, t⟩ => by
    rw [P.gen_none, hconj P.torusFibre PF hFp q t]
    have hconst := fst_lift_torusFibre P C PF hFp
    simp [hconst, turning_const]
  have hword : ∀ W, wordStep PresentedGroup.of c W =
      MulOpposite.op (Φ (FreeGroup.lift P.gen (liftWord W)))⁻¹ := fun W =>
    DFunLike.congr_fun (FreeGroup.ext_hom (wordStep PresentedGroup.of c)
      ((MulEquiv.inv' (Equiv.Perm (OrbifoldGroup ε g α × ℝ))).toMonoidHom.comp
        (Φ.comp ((FreeGroup.lift P.gen).comp liftWord))) fun a => by
      simp [wordStep, liftWord, ← map_inv, hstep]) W
  have hfibre : ∀ (W : FreeGroup (Option (Gen ε g r))) (k : ℤ),
      Φ (FreeGroup.lift P.gen (W * fibreGen ^ k)) = Φ (FreeGroup.lift P.gen W) := fun W k => by
    rw [map_mul, map_mul, map_zpow, map_zpow, fibreGen, FreeGroup.lift_apply_of, hnone, one_zpow,
      mul_one]
  have hbase : ∀ q, wordSum PresentedGroup.of c (baseWord ε g r) q =
      -turning y fun s => C.planeMap q (m s).1 := fun q => by
    rw [wordSum, hword, MulOpposite.unop_op, ← hfibre _ (-b), P.lift_baseWord]
    set Ψ := Φ (fromPath (Path.Homotopic.Quotient.mk
      ((P.tether.trans P.meridian).trans P.tether.symm)))
    have h := hconj P.meridian ⟨⟨m, hmc⟩, hm0, hm1⟩
      (fun s => (hmp s).trans (P.meridian_eq s).symm) q (-turning y fun s => C.planeMap q (m s).1)
    simp only [Path.coe_mk_mk, neg_add_cancel] at h
    rw [Equiv.Perm.inv_def, ← (Equiv.eq_symm_apply Ψ).2 h]
  have hcone : ∀ i q, wordSum PresentedGroup.of c (coneWord ε g α i) q = 0 := fun i q => by
    rw [wordSum, hword, MulOpposite.unop_op, ← hfibre _ (β i), P.lift_coneWord, map_one, inv_one]
    rfl
  -- the marked cover
  have hgen : ∀ a, ∃ γ : Path (P.basePoint : M) P.basePoint, (∀ t, γ t = C.proj (edge a t)) ∧
      (P.presentation (PresentedGroup.of (some a)))⁻¹ =
        fromPath (Path.Homotopic.Quotient.mk γ) := fun a =>
    ⟨(γe a).map inc.continuous, fun t => (hedge a t).symm, by
      rw [P.presentation_of, ← map_inv, ← hγe a]
      rfl⟩
  have key : ∀ (x : M) (pres : SeifertGroup ε g α β b ≃* FundamentalGroup M x), C.proj a₀ = x →
      (∃ γ : Path x x, (∀ t : I, γ t = C.proj (a₀.1, a₀.2 * Circle.exp (2 * Real.pi * (t : ℝ)))) ∧
        pres (PresentedGroup.of none) = fromPath (Path.Homotopic.Quotient.mk γ)) →
      (∀ a, ∃ γ : Path x x, (∀ t, γ t = C.proj (edge a t)) ∧
        (pres (PresentedGroup.of (some a)))⁻¹ = fromPath (Path.Homotopic.Quotient.mk γ)) →
      ∃ Q : MarkedCover o S ε g α β b, Q.toFibreCover = C := by
    rintro x pres rfl hf hg
    exact ⟨
      { toFibreCover := C
        isPositiveAt := hpos
        basePoint := a₀
        centre := y
        edge := edge
        edge_ne := fun a q q' t h => (γe a t).2 (hedge a t ▸ hdeck q (edge a t) ▸ hC q' _ h)
        presentation := pres
        presentation_fibre := hf
        presentation_gen := hg
        signedTotal_baseWord := by
          rw [signedTotal, finsum_eq_single _ 1 fun q hq => ?_]
          · show ((orbifoldSign ε g α 1 : ℤ) : ℝ) * wordSum PresentedGroup.of c _ 1 = -1
            rw [hbase, hone, map_one]
            simp
          · show _ * wordSum PresentedGroup.of c _ q = 0
            rw [hbase, hzero q hq, neg_zero, mul_zero]
        signedTotal_coneWord := fun i => by
          rw [signedTotal]
          exact finsum_eq_zero_of_forall_eq_zero fun q => mul_eq_zero_of_right _ (hcone i q) },
      rfl⟩
  exact key _ P.presentation ha₀ ⟨γc, hγc, hγcc⟩ hgen

end NormalSurfaces.SeifertClass
