/-
The linearised equations of surfaces before and after a deformation, with their signs.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.BorderOrder
import Canon.Lemmas.FloerApplications.Taubes.Systems.ComplexTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitBorders
import Canon.Lemmas.SeibergWitten.VortexSurface.TurningEnds

/-!
# The systems before and after

The linearised equations of the surfaces of a current become complex linear between two large times.
Before the deformation these times are at the negative ends, and after it the interval contains the
time zero. In both cases the equations are uniquely solvable, with functions near the closed orbits,
and their signs are products of the signs at the orbits and of the sign of the equations that are
real everywhere, or complex linear everywhere.

## Main result

* `SeibergWitten.VortexSurface.OrbitEnds.exists_isRegular_before_after`
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold3 Set SeibergWitten.VortexLine
open FurtherProofs.InstantonKnot (BorderFunction)
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

attribute [local instance] circleBorel borelSpace_circle

private theorem timeSwitch_eq {a b : ℝ} (hab : a ≤ b) (t : ℝ) : timeSwitch a b t =
    Real.smoothTransition (b + 1 - t) + Real.smoothTransition (t - a + 1) - 1 := by
  rw [timeSwitch]
  rcases le_total a t with h | h
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ t - a + 1 by linarith)]
    ring
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ b + 1 - t by linarith)]
    ring

/-- Functions with compact support are zero for small and for large times. -/
private theorem eventually_eq_zero {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {h : ℝ → Y → ℍ[ℝ]} (hh : IsTestField univ h) :
    ∀ᶠ R : ℝ in atTop, ∀ t y, R ≤ |t| → h t y = 0 := by
  obtain ⟨C, hC⟩ := (hh.2.1.isCompact.image continuous_fst).isBounded.exists_norm_le
  filter_upwards [eventually_gt_atTop C] with R hR t y ht
  by_contra h1
  exact (hR.trans_le ht).not_ge (hC t ⟨(t, y), subset_tsupport _ h1, rfl⟩)

private theorem isRegular_mono {M : Type u} {v : Parametrisation M} [T1Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {X : v.Domain → ℂ}
    {hX : IsSurfaceField v σ l X} {S : SurfaceSystem v} {κ κ' : ℝ} (h : S.IsRegular hX κ)
    (hκ' : 0 < κ') (hκ : κ' ≤ κ) : S.IsRegular hX κ' :=
  { h with
    pos := hκ'
    le_norm := fun x => (mul_le_mul_of_nonneg_right hκ (norm_nonneg x)).trans (h.le_norm x) }

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T}
  (hJ : IsCompatibleStructure α J) {n : ℕ}
  {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} (N : OrbitEnds G T)
  {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (hσ : AreLoopSigns σ₀ dg) {O : Type*} [LinearOrder O]
  {r : (graphsCurve G).Domain → O} {ν : SurfaceSystem (graphsCurve G) → ℤ}
  (hν : AreSurfaceSigns σ₀ dg (isSurfaceField_graphs G) r ν) {δ : ℝ}

/-- The limits at orbits without shear are complex linear. -/
private theorem OrbitEnds.limit_commutes {p : (graphsCurve G).Domain}
    (hp : (T (N.orbit p)).shear = 0) (t : ℝ) (z : ℂ) :
    N.limit p (fun i t => R.flow i (1, t)) t (I * z) =
      I * N.limit p (fun i t => R.flow i (1, t)) t z := by
  simp [OrbitEnds.limit, framedLoop, R.flow_one, hp]
  ring

include hP hα hn hJ hσ hν

/-- The equations turn at the ends of one side, with functions near the orbits with shear. -/
private theorem OrbitEnds.exists_isRegular_tubeBorders (hδ : 0 < δ) (τ τ' : ℤˣ)
    (hA : ∀ p ∈ (graphsCurve G).punctures,
      Ends.IsSymmetricLoop (N.limit p fun i t => R.flow i (1, t)))
    (hc : ∀ p ∈ (graphsCurve G).punctures, (T (N.orbit p)).shear ≠ 0 → N.cover p = 1 ∧
      ∀ q ∈ (graphsCurve G).punctures, onSum (.refl _) (fun k => (G k).side) q =
        onSum (.refl _) (fun k => (G k).side) p → N.orbit q = N.orbit p → q = p)
    (hs : ∀ p ∈ (graphsCurve G).punctures, (T (N.orbit p)).shear = 0 → ∀ x ∈ Icc 0 δ,
      IsNondegeneratePotential fun t =>
        N.limit p (fun i t => R.flow i (1, t)) t - (x * N.period p) • .id ℝ ℂ)
    {f : ι → ValueBorder (ℝ × ℝ)}
    (hf : ∀ p ∈ (graphsCurve G).punctures, (T (N.orbit p)).shear ≠ 0 → (f (N.orbit p)).IsTest ∧
      (turningSystem (N.period p) δ τ' (N.limit p fun i t => R.flow i (1, t))
        (N.border p f)).IsRegular)
    {l : List (graphsCurve G).Domain} (hl : l.Nodup ∧
      ∀ p, p ∈ l ↔ p ∈ (graphsCurve G).punctures ∧ onSum (.refl _) (fun k => (G k).side) p = τ ∧
        (T (N.orbit p)).shear ≠ 0) (m n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    let σ : (graphsCurve G).Domain → ℤˣ := onSum (.refl _) fun k => (G k).side
    let A p := N.limit p fun i t => R.flow i (1, t)
    let D p (t : ℝ) : ℂ →L[ℝ] ℂ := complexPart (A p t) - (δ * N.period p) • .id ℝ ℂ
    let ℓ p := turningSystem (N.period p) δ τ' (A p) (N.border p f)
    ∃ s₀ κ' : ℝ, 0 < κ' ∧ ∀ (s u : ℝ) (θ θ' : ℝ → ℝ)
      (B B' : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ) (b : FunctionBorder Y), b.m = m → b.n = n →
        (graphsSystem G δ θ B b).IsRegular (isSurfaceField_graphs G) κ →
        (∀ p ∈ (graphsCurve G).punctures, σ p = τ → B p = if -τ = τ' then A p else D p) →
        (∀ p ∈ (graphsCurve G).punctures,
          B' p = if σ p = τ then if τ = τ' then A p else D p else B p) →
        Continuous θ' → (∀ h, θ' h ∈ Icc 0 1) →
        (∀ h, θ' h = θ h + Real.smoothTransition (1 - (τ' : ℤ) * (h - (τ : ℤ) * s)) -
          if -τ = τ' then 0 else 1) →
        (∀ h, u ≤ (τ : ℤ) * h → θ h = if -τ = τ' then 0 else 1) →
        (∀ H ∈ range b.unknown ∪ range b.equation, ∀ t y, u ≤ (τ : ℤ) * t → H t y = 0) →
        s₀ ≤ s → u + s₀ ≤ s →
        let S' := graphsSystem G δ θ' B'
          (b.append ((tubeBorders T f (l.map N.orbit)).move ((τ : ℤ) * s)))
        S'.IsRegular (isSurfaceField_graphs G) κ' ∧ ν S' = attachSign σ r dg B n
          (l.map fun p => (p, ℓ p)) *
            (ν (graphsSystem G δ θ B b) * (l.map fun p => (ℓ p).signBy σ₀).prod) := by
  classical
  intro σ A D ℓ
  let l' := (graphsCurve G).punctures.toList.filter fun p => σ p = τ ∧ (T (N.orbit p)).shear = 0
  let b p : ValueBorder (ℝ × ℝ) :=
    if (T (N.orbit p)).shear = 0 then ⟨0, 0, Fin.elim0, Fin.elim0⟩ else N.border p f
  have hl' (p) : p ∈ l' ↔ p ∈ (graphsCurve G).punctures ∧ σ p = τ ∧ (T (N.orbit p)).shear = 0 := by
    simp [l']
  have h1 : (l ++ l').Nodup ∧ ∀ p, p ∈ l ++ l' ↔ p ∈ (graphsCurve G).punctures ∧ σ p = τ := by
    refine ⟨hl.1.append ((Finset.nodup_toList _).filter _) fun p hp hp' =>
      ((hl.2 p).1 hp).2.2 ((hl' p).1 hp').2.2, fun p => ?_⟩
    rw [List.mem_append, hl.2, hl', ← and_or_left, ← and_or_left]
    exact and_congr_right fun _ => and_iff_left (em' _)
  have hb {p} (hp : p ∈ l) : b p = N.border p f := if_neg ((hl.2 p).1 hp).2.2
  have hb' {p} (hp : p ∈ l') : b p = ⟨0, 0, Fin.elim0, Fin.elim0⟩ := if_pos ((hl' p).1 hp).2.2
  have h2 {p} (hp : p ∈ l') : (turningSystem (N.period p) δ τ' (A p) (b p)).IsRegular ∧
      (turningSystem (N.period p) δ τ' (A p) (b p)).signBy σ₀ = 1 := by
    obtain ⟨h2, -, h3⟩ := (hl' p).1 hp
    rw [hb' hp]
    exact hσ.turningSystem (N.period_pos hP hα hn hJ h2) hδ.le (hA p h2) (N.limit_commutes h3)
      (hs p h2 h3) τ'
  obtain ⟨s₀, κ', hκ', h3⟩ := N.exists_isRegular_turn hP hα hn hJ h1 (τ' := τ') hν hA (b := b)
    (fun p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · rw [hb hp]
        exact (hf p ((hl.2 p).1 hp).1 ((hl.2 p).1 hp).2.2).2
      · exact (h2 hp).1) (c := tubeBorders T f (l.map N.orbit)) (fun ε hε => by
      filter_upwards [N.eventually_isNear_tubeBorders hP hα hn hJ (τ := τ) (f := f) (ps := l)
        (fun p hp => by
          obtain ⟨h3, h4, h5⟩ := (hl.2 p).1 hp
          exact ⟨h3, h4, (hc p h3 h5).1, (hc p h3 h5).2, (hf p h3 h5).1⟩) hε] with s hs c' A'
      rw [List.foldl_append, List.foldl_ext _ (fun b' _ => b') _ fun b' p hp => ?_,
        List.foldl_fixed]
      · rw [List.foldl_ext _ _ _ fun b' p hp => by rw [hb hp]]
        exact hs c' A'
      · rw [hb' hp]
        exact congrArg₂ (ValueBorder.mk _ _) (Fin.append_right_nil _ _ rfl)
          (Fin.append_right_nil _ _ rfl)) m n hκ
  refine ⟨s₀, κ', hκ', fun s u θ θ' B B' c' hm hn' hS hB hB' hθc hθI hθ hθu hc' hs hus => ?_⟩
  obtain ⟨h4, h5⟩ := h3 s u θ θ' B B' c' hm hn' hS
    (fun p hp => (hB p ((h1.2 p).1 hp).1 ((h1.2 p).1 hp).2).trans limit_turningSystem.symm)
    (fun p hp => (hB' p hp).trans (by rw [limit_turningSystem])) hθc hθI hθ hθu hc' hs hus
  have h6 {p} (hp : p ∈ l) : turningSystem (N.period p) δ τ' (A p) (b p) = ℓ p := by rw [hb hp]
  refine ⟨h4, h5.trans (congrArg₂ (· * ·) ?_ (congrArg (_ * ·) ?_))⟩
  · refine (congrArg (attachSign σ r dg B n) List.map_append).trans ((attachSign_append
      (fun q hq => ?_) B n).trans (congrArg (attachSign σ r dg B n)
        (List.map_congr_left fun p hp => congrArg (Prod.mk p) (h6 hp))))
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact congrArg ValueBorder.n (hb' hp)
  · rw [List.map_append, List.prod_append, List.prod_eq_one (l := l'.map _) fun x hx => ?_, mul_one]
    · exact congrArg List.prod (List.map_congr_left fun p hp =>
        congrArg (CylinderSystem.signBy σ₀) (h6 hp))
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact (h2 hp).2

omit hP hα hn hJ hν in
/-- The order of the unknowns and equations, if the equations become complex linear at the negative
ends. -/
private theorem OrbitEnds.attachSign_eq_one_of_neg
    {b : (graphsCurve G).Domain → ValueBorder (ℝ × ℝ)} {l : List (graphsCurve G).Domain}
    (hl : l.Pairwise (fun p q => r p < r q) ∧ ∀ p, p ∈ l ↔ p ∈ (graphsCurve G).punctures ∧
      onSum (.refl _) (fun k => (G k).side) p = -1 ∧ (T (N.orbit p)).shear ≠ 0)
    (hb : ∀ p ∈ l, (turningSystem (N.period p) δ 1 (N.limit p fun i t => R.flow i (1, t))
      (b p)).IsRegular)
    (h : ∀ p ∈ (graphsCurve G).punctures,
      Ends.IsSymmetricLoop (N.limit p fun i t => R.flow i (1, t)) ∧
        IsNondegeneratePotential (N.limit p fun i t => R.flow i (1, t))) (m : ℕ) :
    attachSign (onSum (.refl _) fun k => (G k).side) r dg
      (fun p => N.limit p fun i t => R.flow i (1, t)) m (l.map fun p =>
        (p, turningSystem (N.period p) δ 1 (N.limit p fun i t => R.flow i (1, t)) (b p))) = 1 := by
  refine attachSign_eq_one (s := -1) (List.pairwise_map.2 hl.1) (fun q hq => ?_) (fun q hq => ?_)
    (fun p hp hp' h1 => ?_) fun h => absurd h (by decide)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact ⟨((hl.2 p).1 hp).1, ((hl.2 p).1 hp).2.1⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    rw [if_neg (by decide), add_zero]
    exact hσ.eq_zero ⟨_, (hb p hp).isSymmetricLoop (-1), (hb p hp).isNondegeneratePotential (-1)⟩
      (limit_turningSystem_commutes (b := b p) (by decide))
  · refine hσ.eq_zero ⟨_, h p hp⟩ (N.limit_commutes ?_)
    by_contra h2
    exact h1 (List.mem_map.2 ⟨_, List.mem_map_of_mem ((hl.2 p).2 ⟨hp, hp', h2⟩), rfl⟩)

omit hP hα hn hJ hν in
/-- The order of the unknowns and equations, if the equations become real at the positive ends. -/
private theorem OrbitEnds.attachSign_eq_one_of_pos
    {b : (graphsCurve G).Domain → ValueBorder (ℝ × ℝ)} {l : List (graphsCurve G).Domain}
    (hl : l.Pairwise (fun p q => r p < r q) ∧ ∀ p, p ∈ l ↔ p ∈ (graphsCurve G).punctures ∧
      onSum (.refl _) (fun k => (G k).side) p = 1 ∧ (T (N.orbit p)).shear ≠ 0)
    (hb : ∀ p ∈ l, (turningSystem (N.period p) δ 1 (N.limit p fun i t => R.flow i (1, t))
      (b p)).IsRegular) {D : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ}
    (h : ∀ p ∈ (graphsCurve G).punctures, Ends.IsSymmetricLoop (D p) ∧
      IsNondegeneratePotential (D p) ∧ ∀ t z, D p t (I * z) = I * D p t z) {m : ℕ} (hm : Even m) :
    attachSign (onSum (.refl _) fun k => (G k).side) r dg D m (l.map fun p =>
      (p, turningSystem (N.period p) δ 1 (N.limit p fun i t => R.flow i (1, t)) (b p))) = 1 := by
  refine attachSign_eq_one (s := 1) (List.pairwise_map.2 hl.1) (fun q hq => ?_) (fun q hq => ?_)
    (fun p hp _ _ => hσ.eq_zero ⟨_, (h p hp).1, (h p hp).2.1⟩ (h p hp).2.2) fun _ => hm
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    exact ⟨((hl.2 p).1 hp).1, ((hl.2 p).1 hp).2.1⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    rw [if_pos rfl, hσ.natCast_n (hb p hp), hσ.eq_zero ⟨_, (hb p hp).isSymmetricLoop (-1),
      (hb p hp).isNondegeneratePotential (-1)⟩
        (limit_turningSystem_commutes (b := b p) (by decide)), add_zero, CharTwo.add_self_eq_zero]

omit hP hα hn hJ hσ in
/-- Two families of functions in the other order. -/
private theorem append_comm_graphsSystem {θ : ℝ → ℝ} {B : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ}
    {b c : FunctionBorder Y} {κ : ℝ} (hbc : Even b.m ∧ Even b.n)
    (h : (graphsSystem G δ θ B (b.append c)).IsRegular (isSurfaceField_graphs G) κ) :
    (graphsSystem G δ θ B (c.append b)).IsRegular (isSurfaceField_graphs G) κ ∧
      ν (graphsSystem G δ θ B (c.append b)) = ν (graphsSystem G δ θ B (b.append c)) := by
  have h1 (b c : FunctionBorder Y) : graphsSystem G δ θ B (b.append c) = ⟨graphsTerm G δ θ, B,
      (graphsSystem G δ θ B b).border.append (graphsSystem G δ θ B c).border⟩ :=
    congrArg (SurfaceSystem.mk _ _) (border_graphsSystem_append G δ θ B b c)
  rw [h1] at h ⊢
  rw [h1]
  exact hν.append_comm h ((hbc.1.mul_right _).add (hbc.2.mul_right _))

/-- **The systems before and after, with their signs.** -/
theorem OrbitEnds.exists_isRegular_before_after {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ p ∈ (graphsCurve G).punctures, (T (N.orbit p)).shear ≠ 0 → N.cover p = 1 ∧
      ∀ q ∈ (graphsCurve G).punctures, onSum (.refl _) (fun k => (G k).side) q =
        onSum (.refl _) (fun k => (G k).side) p → N.orbit q = N.orbit p → q = p)
    (hs : ∀ p ∈ (graphsCurve G).punctures, (T (N.orbit p)).shear = 0 → ∀ x ∈ Icc 0 δ,
      IsNondegeneratePotential fun t =>
        N.limit p (fun i t => R.flow i (1, t)) t - (x * N.period p) • .id ℝ ℂ)
    {f f' : ι → ValueBorder (ℝ × ℝ)}
    (hf : ∀ p ∈ (graphsCurve G).punctures, (T (N.orbit p)).shear ≠ 0 →
      (f (N.orbit p)).IsTest ∧ (f' (N.orbit p)).IsTest ∧
      (turningSystem (N.period p) δ 1 (N.limit p fun i t => R.flow i (1, t))
        (N.border p f)).IsRegular ∧
      (turningSystem (N.period p) δ (-1) (N.limit p fun i t => R.flow i (1, t))
        (N.border p f')).IsRegular)
    {l : ℤˣ → List (graphsCurve G).Domain} (hl : ∀ τ, (l τ).Pairwise (fun p q => r p < r q) ∧
      ∀ p, p ∈ l τ ↔ p ∈ (graphsCurve G).punctures ∧ onSum (.refl _) (fun k => (G k).side) p = τ ∧
        (T (N.orbit p)).shear ≠ 0)
    {b b' : FunctionBorder Y} (hb : ∀ h ∈ range b.unknown ∪ range b.equation ∪ range b'.unknown ∪
      range b'.equation, IsTestField univ h) (hb' : Even b'.m ∧ Even b'.n) {κ : ℝ}
    (h0 : (graphsSystem G δ 0 (fun p => N.limit p fun i t => R.flow i (1, t)) b).IsRegular
      (isSurfaceField_graphs G) κ)
    (h1 : (graphsSystem G δ 1 (fun p t => complexPart (N.limit p (fun i t => R.flow i (1, t)) t) -
      (δ * N.period p) • .id ℝ ℂ) b').IsRegular (isSurfaceField_graphs G) κ) :
    ∃ (s₀ κ' : ℝ) (e : ℤ), e * e = 1 ∧ ∀ s s', s₀ ≤ s → s₀ ≤ s' →
      let A p := N.limit p fun i t => R.flow i (1, t)
      let F (τ : ℤˣ) := tubeBorders T f ((l τ).map N.orbit)
      let F' := tubeBorders T f' ((l (-1)).map N.orbit)
      let w (τ τ' : ℤˣ) (f : ι → ValueBorder (ℝ × ℝ)) : ℤ := ((l τ).map fun p =>
        (turningSystem (N.period p) δ τ' (A p) (N.border p f)).signBy σ₀).prod
      let S := graphsSystem G δ (timeSwitch (-s') (-s)) A (b.before (F (-1)) F' s s')
      let S' := graphsSystem G δ (timeSwitch (-s') s) A ((F 1).after b' F' s s')
      (s + s₀ ≤ s' → S.IsRegular (isSurfaceField_graphs G) κ' ∧
        ν S = e * w (-1) (-1) f' * (w (-1) 1 f * ν (graphsSystem G δ 0 A b))) ∧
      S'.IsRegular (isSurfaceField_graphs G) κ' ∧
        ν S' = e * w (-1) (-1) f' * (w 1 1 f * ν (graphsSystem G δ 1 (fun p t =>
          complexPart (A p t) - (δ * N.period p) • .id ℝ ℂ) b')) := by
  let σ : (graphsCurve G).Domain → ℤˣ := onSum (.refl _) fun k => (G k).side
  let A p := N.limit p fun i t => R.flow i (1, t)
  let D p (t : ℝ) : ℂ →L[ℝ] ℂ := complexPart (A p t) - (δ * N.period p) • .id ℝ ℂ
  let F (τ : ℤˣ) := tubeBorders T f ((l τ).map N.orbit)
  have hA : ∀ p ∈ (graphsCurve G).punctures, Ends.IsSymmetricLoop (A p) := h0.isSymmetricLoop
  have hl' (τ : ℤˣ) : (l τ).Nodup ∧ ∀ p, p ∈ l τ ↔ p ∈ (graphsCurve G).punctures ∧ σ p = τ ∧
      (T (N.orbit p)).shear ≠ 0 :=
    ⟨(hl τ).1.imp fun h h' => h.ne (congrArg r h'), (hl τ).2⟩
  -- the functions vanish for large times
  have hf' (τ : ℤˣ) {p} (hp : p ∈ l τ) := hf p (((hl τ).2 p).1 hp).1 (((hl τ).2 p).1 hp).2.2
  have hF (τ : ℤˣ) := eventually_tubeBorders_eq_zero T (f := f) (l := (l τ).map N.orbit)
    fun i hi => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
      exact (hf' τ hp).1
  have hbb : ∀ᶠ R₀ : ℝ in atTop, ∀ h ∈ range b.unknown ∪ range b.equation ∪ (range b'.unknown ∪
      range b'.equation), ∀ t y, R₀ ≤ |t| → h t y = 0 := by
    rw [union_assoc (range b.unknown ∪ range b.equation)] at hb
    exact (eventually_all_finite (((finite_range _).union (finite_range _)).union
      ((finite_range _).union (finite_range _)))).2 fun h hh => eventually_eq_zero (hb h hh)
  obtain ⟨R₀, ⟨hF, hF'⟩, hbb, hR₀⟩ :=
    (((hF 1).and (hF (-1))).and (hbb.and (eventually_ge_atTop 0))).exists
  -- the four steps
  obtain ⟨s₁, κ₁, hκ₁, h2⟩ := N.exists_isRegular_tubeBorders hP hα hn hJ hσ hν hδ (-1) 1 hA hc hs
    (fun p hp h => ⟨(hf p hp h).1, (hf p hp h).2.2.1⟩) (hl' (-1)) b.m b.n h0.pos
  obtain ⟨s₂, κ₂, hκ₂, h3⟩ := N.exists_isRegular_tubeBorders hP hα hn hJ hσ hν hδ (-1) (-1) hA hc hs
    (fun p hp h => ⟨(hf p hp h).2.1, (hf p hp h).2.2.2⟩) (hl' (-1)) (b.m + (F (-1)).m)
      (b.n + (F (-1)).n) hκ₁
  obtain ⟨s₃, κ₃, hκ₃, h4⟩ := N.exists_isRegular_tubeBorders hP hα hn hJ hσ hν hδ 1 1 hA hc hs
    (fun p hp h => ⟨(hf p hp h).1, (hf p hp h).2.2.1⟩) (hl' 1) b'.m b'.n h0.pos
  obtain ⟨s₄, κ₄, hκ₄, h5⟩ := N.exists_isRegular_tubeBorders hP hα hn hJ hσ hν hδ (-1) (-1) hA hc hs
    (fun p hp h => ⟨(hf p hp h).2.1, (hf p hp h).2.2.2⟩) (hl' (-1)) ((F 1).m + b'.m)
      ((F 1).n + b'.n) hκ₃
  have e1 (x : ℝ) : (((-1 : ℤˣ) : ℤ) : ℝ) * x = -x := by simp
  have e2 (x : ℝ) : (((1 : ℤˣ) : ℤ) : ℝ) * x = x := by simp
  have e3 : ((-1 : ℤˣ) = 1) = False := eq_false (by decide)
  have e4 : ((1 : ℤˣ) = -1) = False := eq_false (by decide)
  simp only [e1, e2, e3, e4, sub_neg_eq_add, neg_neg, if_true, if_false, sub_zero] at h2 h3 h4 h5
  obtain ⟨s₀, hs₀, h12, h13, h14, h15⟩ : ∃ s₀ : ℝ, 0 ≤ s₀ ∧ R₀ + s₁ ≤ s₀ ∧ R₀ + s₂ ≤ s₀ ∧
      R₀ + s₃ ≤ s₀ ∧ R₀ + s₄ ≤ s₀ :=
    ((eventually_ge_atTop 0).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and (eventually_ge_atTop _))))).exists
  have hc (a : ℝ) : Continuous fun h => Real.smoothTransition (a + 1 - h) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  have hI (x : ℝ) : Real.smoothTransition x ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hc' (a b : ℝ) : Continuous (timeSwitch a b) :=
    (Real.smoothTransition.continuous.comp (by fun_prop)).mul (hc b)
  have hI' (a b h : ℝ) : timeSwitch a b h ∈ Icc 0 1 :=
    ⟨mul_nonneg (hI _).1 (hI _).1, mul_le_one₀ (hI _).2 (hI _).1 (hI _).2⟩
  have hmove (c : FunctionBorder Y) (a : ℝ)
      (h : ∀ H ∈ range c.unknown ∪ range c.equation, ∀ t y, R₀ ≤ |t| → H t y = 0) :
      ∀ H ∈ range (c.move a).unknown ∪ range (c.move a).equation, ∀ t y,
        R₀ ≤ |t - a| → H t y = 0 := by
    rintro H (⟨i, rfl⟩ | ⟨i, rfl⟩) t y ht
    · exact h _ (.inl ⟨i, rfl⟩) _ y ht
    · exact h _ (.inr ⟨i, rfl⟩) _ y ht
  have hsign (B : (graphsCurve G).Domain → ℝ → ℂ →L[ℝ] ℂ) (k : ℕ)
      (hB : ∀ p ∈ (graphsCurve G).punctures, σ p = -1 → B p = D p) :
      attachSign σ r dg B k ((l (-1)).map fun p => (p, turningSystem (N.period p) δ (-1) (A p)
        (N.border p f'))) = attachSign σ r dg D 0 ((l (-1)).map fun p =>
          (p, turningSystem (N.period p) δ (-1) (A p) (N.border p f'))) :=
    attachSign_congr (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact (((hl (-1)).2 p).1 hp).2.1) k 0 hB
  have hring {a e x a' z w w' : ℤ} (h1 : a = e) (h2 : x = a' * (z * w)) (h3 : a' = 1) :
      a * (x * w') = e * w' * (w * z) := by
    rw [h1, h2, h3]
    ring
  refine ⟨s₀, min κ₂ κ₄, attachSign σ r dg D 0 ((l (-1)).map fun p =>
    (p, turningSystem (N.period p) δ (-1) (A p) (N.border p f'))), attachSign_mul_self _ _,
      fun s s' hs hs' => ⟨fun hss => ?_, ?_⟩⟩
  · let B p := if σ p = -1 then D p else A p
    obtain ⟨h6, h7⟩ := h2 s R₀ 0 (fun h => Real.smoothTransition (-s + 1 - h)) A B b rfl rfl h0
      (fun _ _ _ => rfl) (fun _ _ => rfl) (hc _) (fun _ => hI _)
      (fun h => (congrArg _ (by ring)).trans (zero_add _).symm) (fun _ _ => rfl)
      (fun H hH t y ht => hbb H (.inl hH) t y (ht.trans (neg_le_abs t)))
      (by linarith) (by linarith)
    obtain ⟨h8, h9⟩ := h3 s' (s + R₀) (fun h => Real.smoothTransition (-s + 1 - h))
      (timeSwitch (-s') (-s)) B A _ rfl rfl h6 (fun p _ hp => if_pos hp) (fun p _ => by
        by_cases hp : σ p = -1
        · exact (if_pos hp).symm
        · exact (if_neg hp).symm.trans (if_neg hp).symm) (hc' _ _) (hI' _ _)
      (fun h => (timeSwitch_eq (by linarith) h).trans (by ring_nf))
      (fun h hh => Real.smoothTransition.one_of_one_le (by linarith)) (by
        rw [FunctionBorder.range_append]
        rintro H (hH | hH) t y ht
        · exact hbb H (.inl hH) t y (by linarith [neg_le_abs t])
        · exact hmove _ _ hF' H hH t y (by linarith [neg_le_abs (t - -s)]))
      (by linarith) (by linarith)
    refine ⟨isRegular_mono h8 (lt_min hκ₂ hκ₄) (min_le_left _ _), h9.trans ?_⟩
    exact hring (hsign B _ fun p _ hp => if_pos hp) h7 (N.attachSign_eq_one_of_neg hσ (hl (-1))
      (b := fun p => N.border p f) (fun p hp => (hf' (-1) hp).2.2.1)
        (fun p hp => ⟨hA p hp, h0.isNondegeneratePotential p hp⟩) b.n)
  · let B p := if σ p = 1 then A p else D p
    obtain ⟨h6, h7⟩ := h4 s R₀ 1 (fun h => Real.smoothTransition (s + 1 - h)) D B b' rfl rfl h1
      (fun _ _ _ => rfl) (fun _ _ => rfl) (hc _) (fun _ => hI _)
      (fun h => by rw [Pi.one_apply]; ring_nf) (fun _ _ => rfl)
      (fun H hH t y ht => hbb H (.inr hH) t y (ht.trans (le_abs_self t)))
      (by linarith) (by linarith)
    obtain ⟨h8, h9⟩ := append_comm_graphsSystem hν hb' h6
    obtain ⟨h10, h11⟩ := h5 s' R₀ (fun h => Real.smoothTransition (s + 1 - h))
      (timeSwitch (-s') s) B A _ rfl rfl h8
      (fun p _ hp => if_neg (by rw [show σ p = -1 from hp]; decide)) (fun p _ => by
        by_cases hp : σ p = -1
        · exact (if_pos hp).symm
        · exact (if_pos ((Int.units_eq_one_or (σ p)).resolve_right hp)).symm.trans (if_neg hp).symm)
      (hc' _ _) (hI' _ _) (fun h => (timeSwitch_eq (by linarith) h).trans (by ring_nf))
      (fun h hh => Real.smoothTransition.one_of_one_le (by linarith)) (by
        rw [FunctionBorder.range_append]
        rintro H (hH | hH) t y ht
        · exact hmove _ _ hF H hH t y (by linarith [neg_le_abs (t - s)])
        · exact hbb H (.inr hH) t y (by linarith [neg_le_abs t]))
      (by linarith) (by linarith)
    refine ⟨isRegular_mono h10 (lt_min hκ₂ hκ₄) (min_le_right _ _), h11.trans ?_⟩
    exact hring (hsign B _ fun p _ hp => if_neg (by rw [show σ p = -1 from hp]; decide))
      (h9.trans h7) (N.attachSign_eq_one_of_pos hσ (hl 1) (b := fun p => N.border p f)
        (fun p hp => (hf' 1 hp).2.2.1) (D := D) (fun p hp => ⟨h1.isSymmetricLoop p hp,
          h1.isNondegeneratePotential p hp, fun t => complexPart_sub_smul_commutes _ _⟩) hb'.2)

end SeibergWitten.VortexSurface
