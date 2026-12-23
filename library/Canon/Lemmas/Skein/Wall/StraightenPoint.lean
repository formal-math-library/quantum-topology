/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ChartPush
import Canon.Lemmas.Skein.Wall.Framing
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.StraightenRoute
import Canon.Lemmas.Skein.Wall.CoreNear
import Canon.Lemmas.Skein.Wall.OffWall

/-!
# Straightening the bands of a family of germs of tangles near a point of a core

Let `(C, A)` be a smooth family of germs of tangles of the thickened surface `S × ℝ` and `P` a
point of a core at a time `u₀`, over a wall chart in which the shadow of the core has nonzero
velocity at `P`.  The bands are straightened in the chart (`Skein.Fibred.straighten`) with
coefficients which are functions of the points of `S × ℝ` only: a bump function about `P`
composed with a route which leads, in two legs through a horizontal vector normal to the shadow
of the core, from "no change" to "the vertical line".  For the times near `u₀` the result is a
family of germs of tangles with the same cores, framings in the class of the given ones, whose
transversals through the core points near `P` are vertical lines, and which is not changed at
the parameters whose core point is away from `P`.

## Main results

* `Skein.KRel.IsTangleGerm.straighten`: the straightening of a germ of a tangle is a germ of a
  tangle if the differentials along the cores stay injective.
* `Skein.KRel.exists_nhds_route_linearIndependent`: the route is admissible at the times and
  parameters near the point.
* `Skein.KRel.IsTangleGerm.straighten_route`: the germ straightened with the coefficients of an
  admissible route is a germ of a tangle, at every stage.
* `Skein.KRel.exists_straighten_of_isWallChart`: the statement above.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {n m : ℕ} {o : Manifold.Orientation I S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {χ : EuclideanSpace ℝ (Fin 3) → ℝ}
  {α : S × ℝ → ℝ} {Δ : S × ℝ → EuclideanSpace ℝ (Fin 3)}

/-! ### The straightening of a germ of a tangle -/

/-- **The straightening of a germ of a tangle is a germ of a tangle**, if the coefficients are
`1` and `0` off a closed set `K` inside the chart and the differentials of the straightened bands
are injective at the points of the cores in `K`. -/
theorem IsTangleGerm.straighten [T2Space S] {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    (h : Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hα : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ α)
    (hΔ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Δ)
    {K : Set (S × ℝ)} (hK : IsClosed K) (hKψ : K ⊆ range ψ)
    (htriv : ∀ q ∉ K, α q = 1 ∧ Δ q = 0)
    (hinj : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ K →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (Fibred.straighten ψ χ α Δ (Sum.elim c a k)) (s, 0))) :
    IsTangleGerm I X (fun i => Fibred.straighten ψ χ α Δ (c i))
      (fun j => Fibred.straighten ψ χ α Δ (a j)) := by
  have hcoreC : ∀ i s, Fibred.straighten ψ χ α Δ (c i) (s, 0) = c i (s, 0) := fun i s =>
    h.straighten_apply_zero s
  have hcoreA : ∀ j s, Fibred.straighten ψ χ α Δ (a j) (s, 0) = a j (s, 0) := fun j s =>
    h.straighten_apply_zero s
  -- the points of the boundary are off `K`
  have hbK : ∀ q : S × ℝ, q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) → q ∉ K := by
    intro q hq hqK
    obtain ⟨Q, rfl⟩ := hKψ hqK
    exact (((I.prod 𝓘(ℝ, ℝ)).isBoundaryPoint_iff_not_isInteriorPoint _).1 hq)
      (h.isInteriorPoint Q)
  -- the ends do not change
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s,
      Fibred.straighten ψ χ α Δ (a j) (t, s) = a j (t, s) := by
    intro j t ht s
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl
      · exact left_mem_Icc.2 zero_le_one
      · exact right_mem_Icc.2 zero_le_one
    obtain ⟨h1, h2⟩ := htriv _ (hbK _ ((hg.mem_boundary_iff j t ht' 0).2 ht))
    exact h.straighten_of_eq h1 h2 s
  refine ⟨⟨fun i => ?_, fun i s t => Fibred.straighten_add_one (hg.closed.2.1 i) s t,
    fun i s => ?_, fun i j s s' heq => ?_, fun i s => ?_⟩, fun j => ?_, fun j t ht => ?_,
    fun j j' t ht t' ht' heq => ?_, fun i s j t ht => ?_, fun j t ht s => ?_,
    fun j t ht s => ?_, fun j t ht => ?_, fun j j' t ht t' ht' => ?_⟩
  · -- the closed bands are smooth
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (c i) ((univ : Set ℝ) ×ˢ univ) :=
      (hg.closed.1 i).contMDiffOn
    have h2 := h.contMDiffOn_straighten_band hχ hc hα hΔ h1
    rw [univ_prod_univ] at h2
    exact contMDiffOn_univ.1 h2
  · -- the differentials along the closed cores
    by_cases hq : c i (s, 0) ∈ K
    · exact hinj (Sum.inl i) s (mem_univ _) hq
    · have hcont : ContinuousWithinAt (fun s => c i (s, 0)) univ s :=
        ((hg.closed.1 i).continuous.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
      have hev := h.eventually_straighten_eq (χ := χ) hK htriv (t₀ := 0) hcont hq
      rw [univ_prod_univ, nhdsWithin_univ] at hev
      have hev' : Fibred.straighten ψ χ α Δ (c i) =ᶠ[𝓝 (s, 0)] c i := hev
      rw [hev'.mfderiv_eq]
      exact hg.closed.2.2.1 i s
  · simp only [hcoreC] at heq
    exact hg.closed.2.2.2.1 i j s s' heq
  · simp only [hcoreC]
    exact hg.closed.2.2.2.2 i s
  · exact h.contMDiffOn_straighten_band hχ hc hα hΔ (hg.contMDiffOn j)
  · -- the differentials along the cores of the arcs
    by_cases hq : a j (t, 0) ∈ K
    · -- an interior parameter: the strip is a neighbourhood
      have hint : t ∈ Ioo (0 : ℝ) 1 := by
        have hnb : a j (t, 0) ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun hb => hbK _ hb hq
        have h01 : ¬(t = 0 ∨ t = 1) := fun h' => hnb ((hg.mem_boundary_iff j t ht 0).2 h')
        exact ⟨lt_of_le_of_ne ht.1 fun h' => h01 (Or.inl h'.symm),
          lt_of_le_of_ne ht.2 fun h' => h01 (Or.inr h')⟩
      have hnhds : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 ((t, 0) : ℝ × ℝ) :=
        prod_mem_nhds (Icc_mem_nhds hint.1 hint.2) Filter.univ_mem
      rw [mfderivWithin_of_mem_nhds hnhds]
      exact hinj (Sum.inr j) t ht hq
    · have hcont : ContinuousWithinAt (fun s => a j (s, 0)) (Icc (0 : ℝ) 1) t :=
        ((hg.contMDiffOn j).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun s hs => ⟨hs, mem_univ _⟩) t ht
      have hev : Fibred.straighten ψ χ α Δ (a j) =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (t, 0)] a j :=
        h.eventually_straighten_eq (χ := χ) hK htriv (t₀ := 0) hcont hq
      rw [hev.mfderivWithin_eq (hcoreA j t)]
      exact hg.injective_mfderivWithin j t ht
  · simp only [hcoreA] at heq
    exact hg.arc_injective j j' t ht t' ht' heq
  · simp only [hcoreC, hcoreA]
    exact hg.closed_ne_arc i s j t ht
  · -- a transversal of an arc meets the boundary exactly at the ends
    have h1 : Fibred.straighten ψ χ α Δ (a j) (t, s) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
        a j (t, s * α (a j (t, 0))) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
      change (I.prod 𝓘(ℝ, ℝ)).IsBoundaryPoint _ ↔ (I.prod 𝓘(ℝ, ℝ)).IsBoundaryPoint _
      rw [(I.prod 𝓘(ℝ, ℝ)).isBoundaryPoint_iff_not_isInteriorPoint,
        (I.prod 𝓘(ℝ, ℝ)).isBoundaryPoint_iff_not_isInteriorPoint, not_iff_not]
      exact h.isInteriorPoint_straighten_iff s
    rw [h1]
    exact hg.mem_boundary_iff j t ht _
  · simp only [hend j t ht s, hend j t ht 0]
    exact hg.end_vertical j t ht s
  · have h1 : (fun s => (Fibred.straighten ψ χ α Δ (a j) (t, s)).2) = fun s => (a j (t, s)).2 :=
      funext fun s => by rw [hend j t ht s]
    rw [h1]
    exact hg.end_upward j t ht
  · simp only [hcoreA]
    exact hg.end_height j j' t ht t' ht'

/-! ### The route -/

/-- The first step of the route: it vanishes up to `0` and is `1` from `1 / 2` on. -/
def routeFst (β : ℝ) : ℝ :=
  Real.smoothTransition (2 * β)

/-- The second step of the route: it vanishes up to `1 / 2` and is `1` from `1` on. -/
def routeSnd (β : ℝ) : ℝ :=
  Real.smoothTransition (2 * β - 1)

/-- The first step of the route is smooth. -/
theorem contDiff_routeFst : ContDiff ℝ ∞ routeFst :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The second step of the route is smooth. -/
theorem contDiff_routeSnd : ContDiff ℝ ∞ routeSnd :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The first step of the route has values in `[0, 1]`. -/
theorem routeFst_mem_Icc (β : ℝ) : routeFst β ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The second step of the route has values in `[0, 1]`. -/
theorem routeSnd_mem_Icc (β : ℝ) : routeSnd β ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The route starts at no change. -/
theorem routeFst_zero : routeFst 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

/-- The route starts at no change. -/
theorem routeSnd_zero : routeSnd 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

/-- The route ends at the vertical line. -/
theorem routeFst_one : routeFst 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- The route ends at the vertical line. -/
theorem routeSnd_one : routeSnd 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- The second leg of the route begins when the first has ended. -/
theorem routeFst_eq_one_or (β : ℝ) : routeFst β = 1 ∨ routeSnd β = 0 := by
  rcases le_total β (1 / 2) with h | h
  · exact Or.inr (Real.smoothTransition.zero_of_nonpos (by linarith))
  · exact Or.inl (Real.smoothTransition.one_of_one_le (by linarith))

/-! ### The neighbourhood on which the route is admissible -/

/-- The linear map `(x, y) ↦ x • v + y • w` is injective exactly if `v`, `w` are linearly
independent. -/
theorem injective_smulRight_add_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v w : V) : Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w) ↔ LinearIndependent ℝ ![v, w] := by
  rw [LinearIndependent.pair_iff, injective_iff_map_eq_zero]
  constructor
  · intro h x y hxy
    have := h (x, y) (by simpa using hxy)
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · rintro h ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := h x y (by simpa using hxy)
    exact Prod.ext hx hy

/-- **The route is admissible near the point.**  Let `Φ` be a smooth family of bands, and at the
time `u₀` and the parameter `s₀` let the core point lie in the chart, the differential of the
band be injective and the core not be vertical.  There is a horizontal vector `Z` such that, at
the times and parameters near `(u₀, s₀)`, no vector of the two legs from the transversal
derivative through `Z` to the vertical is, read in the chart, a multiple of the velocity of the
core. -/
theorem exists_nhds_route_linearIndependent
    (h : Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ)
    {Φ : ℝ × ℝ × ℝ → S × ℝ} {D₁ : Set ℝ}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ Φ (univ ×ˢ (D₁ ×ˢ univ)))
    {u₀ s₀ : ℝ} (hs₀ : s₀ ∈ interior D₁) (hP : Φ (u₀, s₀, 0) ∈ range ψ)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => Φ (u₀, q)) (s₀, 0)))
    (hnv : Reidemeister.shadowL
      (fderiv ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (Φ (u₀, q))) (s₀, 0) (1, 0)) ≠ 0) :
    ∃ Z : EuclideanSpace ℝ (Fin 3), ∀ᶠ x : ℝ × ℝ in 𝓝 (u₀, s₀), x.2 ∈ interior D₁ ∧
      Φ (x.1, x.2, 0) ∈ range ψ ∧ ∀ σ₁ ∈ Icc (0 : ℝ) 1, ∀ σ₂ ∈ Icc (0 : ℝ) 1,
        (σ₁ = 1 ∨ σ₂ = 0) → LinearIndependent ℝ
          ![fderiv ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (Φ (x.1, q))) (x.2, 0) (1, 0),
            (1 - σ₁) • fderiv ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (Φ (x.1, q))) (x.2, 0)
              (0, 1) + (σ₁ * (1 - σ₂)) • Z +
              σ₂ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := by
  -- the family read in the chart
  set Ω : Set (ℝ × ℝ × ℝ) := {x | x.2.1 ∈ interior D₁} ∩ Φ ⁻¹' range ψ with hΩ
  have hO1 : IsOpen {x : ℝ × ℝ × ℝ | x.2.1 ∈ interior D₁} :=
    isOpen_interior.preimage (by fun_prop)
  have hsub : {x : ℝ × ℝ × ℝ | x.2.1 ∈ interior D₁} ⊆ univ ×ˢ (D₁ ×ˢ univ) := fun x hx =>
    ⟨mem_univ _, interior_subset hx, mem_univ _⟩
  have hΩo : IsOpen Ω := (hΦ.continuousOn.mono hsub).isOpen_inter_preimage hO1 h.isOpen_range
  have hΦat : ∀ x ∈ Ω, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ Φ x := fun x hx =>
    (hΦ x (hsub hx.1)).contMDiffAt (Filter.mem_of_superset (hO1.mem_nhds hx.1) hsub)
  set Φc : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x => Fibred.fibreInv ψ (Φ x) with hΦc
  have hΦcd : ContDiffOn ℝ ∞ Φc Ω := fun x hx =>
    (contMDiffAt_iff_contDiffAt.1
      ((h.contMDiffAt_fibreInv hx.2).comp x (hΦat x hx))).contDiffWithinAt
  have hG : ContinuousOn (fun x => fderiv ℝ Φc x) Ω :=
    hΦcd.continuousOn_fderiv_of_isOpen hΩo (by simp)
  -- the derivative of a slice
  have hslice : ∀ x ∈ Ω, fderiv ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (Φ (x.1, q))) x.2 =
      (fderiv ℝ Φc x).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := by
    intro x hx
    have hd : DifferentiableAt ℝ Φc x :=
      (hΦcd.contDiffAt (hΩo.mem_nhds hx)).differentiableAt (by simp)
    have hι : HasFDerivAt (fun q : ℝ × ℝ => (x.1, q)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
        x.2 :=
      (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
    exact (HasFDerivAt.comp x.2 (by exact hd.hasFDerivAt) hι).fderiv
  set Ω' : Set (ℝ × ℝ) := {y | (y.1, y.2, (0 : ℝ)) ∈ Ω} with hΩ'
  have hι0 : Continuous fun y : ℝ × ℝ => (y.1, y.2, (0 : ℝ)) := by fun_prop
  have hΩ'o : IsOpen Ω' := hΩo.preimage hι0
  have hy₀ : ((u₀, s₀) : ℝ × ℝ) ∈ Ω' := ⟨hs₀, hP⟩
  set gs : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun y =>
    fderiv ℝ Φc (y.1, y.2, 0) (0, 1, 0) with hgs
  set gt : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun y =>
    fderiv ℝ Φc (y.1, y.2, 0) (0, 0, 1) with hgt
  have hgsc : ContinuousOn gs Ω' :=
    (hG.comp hι0.continuousOn fun y hy => hy).clm_apply continuousOn_const
  have hgtc : ContinuousOn gt Ω' :=
    (hG.comp hι0.continuousOn fun y hy => hy).clm_apply continuousOn_const
  have hs1 : ∀ y ∈ Ω',
      fderiv ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (Φ (y.1, q))) (y.2, 0) (1, 0) = gs y := by
    intro y hy
    have := hslice (y.1, y.2, 0) hy
    simp only at this
    rw [this]
    simp [hgs]
  have hs2 : ∀ y ∈ Ω',
      fderiv ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (Φ (y.1, q))) (y.2, 0) (0, 1) = gt y := by
    intro y hy
    have := hslice (y.1, y.2, 0) hy
    simp only at this
    rw [this]
    simp [hgt]
  -- the route at the point
  have hfat : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ => Φ (u₀, q))
      (s₀, 0) := by
    have hι : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ => (u₀, q) :=
      contMDiff_iff_contDiff.2 (by fun_prop)
    exact ContMDiffAt.comp (g := Φ) (s₀, 0) (hΦat (u₀, s₀, 0) hy₀) hι.contMDiffAt
  have hinj' := h.injective_fderiv_fibreInv_comp_of_contMDiffAt hfat hP hinj
  have hlin₀ : LinearIndependent ℝ ![gs (u₀, s₀), gt (u₀, s₀)] := by
    rw [← hs1 _ hy₀, ← hs2 _ hy₀, LinearIndependent.pair_iff]
    intro x y hxy
    rw [← map_smul, ← map_smul, ← map_add] at hxy
    have := hinj' (hxy.trans (map_zero _).symm)
    simpa using this
  have hnv₀ : Reidemeister.shadowL (gs (u₀, s₀)) ≠ 0 := by
    rw [← hs1 _ hy₀]
    exact hnv
  obtain ⟨Z, hZ⟩ := exists_route_linearIndependent hlin₀ hnv₀
  refine ⟨Z, ?_⟩
  -- the linear maps of the route
  set vec : (ℝ × ℝ) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3) := fun p =>
    (1 - p.2.1) • gt p.1 + (p.2.1 * (1 - p.2.2)) • Z +
      p.2.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with hvec
  set Λ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := fun p =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (gs p.1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (vec p) with hΛ
  have hvecc : ContinuousOn vec (Ω' ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gt p.1) (Ω' ×ˢ univ) :=
      hgtc.comp continuous_fst.continuousOn fun p hp => hp.1
    have h2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => 1 - p.2.1 := by fun_prop
    have h3 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.2.1 * (1 - p.2.2)) • Z +
        p.2.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by fun_prop
    have := (h2.continuousOn.smul h1).add h3.continuousOn
    refine this.congr fun p _ => ?_
    simp only [hvec, add_assoc]
    rfl
  have hΛc : ContinuousOn Λ (Ω' ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gs p.1) (Ω' ×ˢ univ) :=
      hgsc.comp continuous_fst.continuousOn fun p hp => hp.1
    have e1 := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3))
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp_continuousOn h1
    have e2 := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3))
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp_continuousOn hvecc
    exact e1.add e2
  -- the tube lemma over the route
  set Sr : Set (ℝ × ℝ) := {σ | σ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ (σ.1 = 1 ∨ σ.2 = 0)}
    with hSr
  have hSc : IsCompact Sr := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ fun σ hσ => hσ.1
    refine (isClosed_Icc.prod isClosed_Icc).inter ?_
    exact (isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd continuous_const)
  have hno : IsOpen ((Ω' ×ˢ (univ : Set (ℝ × ℝ))) ∩ Λ ⁻¹' {L | Injective L}) :=
    hΛc.isOpen_inter_preimage (hΩ'o.prod isOpen_univ) ContinuousLinearMap.isOpen_injective
  have hsubn : ({((u₀, s₀) : ℝ × ℝ)} : Set (ℝ × ℝ)) ×ˢ Sr ⊆
      (Ω' ×ˢ (univ : Set (ℝ × ℝ))) ∩ Λ ⁻¹' {L | Injective L} := by
    rintro ⟨y, σ⟩ ⟨hy, hσ⟩
    rw [mem_singleton_iff] at hy
    change y = (u₀, s₀) at hy
    subst hy
    refine ⟨⟨hy₀, mem_univ _⟩, ?_⟩
    rw [mem_preimage, mem_ofPred_eq, hΛ, injective_smulRight_add_iff]
    exact hZ σ.1 hσ.1.1 σ.2 hσ.1.2 hσ.2
  obtain ⟨U, V, hU, -, hsU, htV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hSc hno hsubn
  filter_upwards [hU.mem_nhds (hsU rfl)] with y hy
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ Sr :=
    ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, Or.inl rfl⟩
  have hyΩ : y ∈ Ω' :=
    (hUV (show (y, ((1 : ℝ), (0 : ℝ))) ∈ U ×ˢ V from ⟨hy, htV h10⟩)).1.1
  refine ⟨hyΩ.1, hyΩ.2, fun σ₁ h1 σ₂ h2 hor => ?_⟩
  have hmem : (y, (σ₁, σ₂)) ∈ (Ω' ×ˢ (univ : Set (ℝ × ℝ))) ∩ Λ ⁻¹' {L | Injective L} :=
    hUV (show (y, (σ₁, σ₂)) ∈ U ×ˢ V from ⟨hy, htV ⟨⟨h1, h2⟩, hor⟩⟩)
  have hinjΛ : Injective (Λ (y, (σ₁, σ₂))) := hmem.2
  rw [hΛ, injective_smulRight_add_iff] at hinjΛ
  rw [hs1 y hyΩ, hs2 y hyΩ]
  exact hinjΛ

/-! ### The coefficients of the route -/

/-- The scaling coefficient of the route at the stage `β`: the transversal of the band is kept
at the stages up to `0` and forgotten from the stage `1 / 2` on. -/
def routeScale (β : ℝ) : ℝ :=
  1 - routeFst β

/-- The direction coefficient of the route through the vector `Z` at the stage `β`: it vanishes
at the stage `0` and is the vertical unit vector at the stage `1`. -/
def routeDir (Z : EuclideanSpace ℝ (Fin 3)) (β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (routeFst β * (1 - routeSnd β)) • Z + routeSnd β • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The route does not scale at the stage `0`. -/
theorem routeScale_zero : routeScale 0 = 1 := by
  rw [routeScale, routeFst_zero, sub_zero]

/-- The route adds nothing at the stage `0`. -/
theorem routeDir_zero (Z : EuclideanSpace ℝ (Fin 3)) : routeDir Z 0 = 0 := by
  rw [routeDir, routeFst_zero, routeSnd_zero, zero_mul, zero_smul, zero_smul, add_zero]

/-- The route has forgotten the transversal at the stage `1`. -/
theorem routeScale_one : routeScale 1 = 0 := by
  rw [routeScale, routeFst_one, sub_self]

/-- The route ends at the vertical unit vector. -/
theorem routeDir_one (Z : EuclideanSpace ℝ (Fin 3)) :
    routeDir Z 1 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  rw [routeDir, routeFst_one, routeSnd_one, sub_self, mul_zero, zero_smul, zero_add, one_smul]

/-- The scaling coefficient of the route is smooth. -/
theorem contDiff_routeScale : ContDiff ℝ ∞ routeScale :=
  contDiff_const.sub contDiff_routeFst

/-- The direction coefficient of the route is smooth. -/
theorem contDiff_routeDir (Z : EuclideanSpace ℝ (Fin 3)) : ContDiff ℝ ∞ (routeDir Z) :=
  ((contDiff_routeFst.mul (contDiff_const.sub contDiff_routeSnd)).smul contDiff_const).add
    (contDiff_routeSnd.smul contDiff_const)

variable {b : S × ℝ → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The scaling coefficient of the route at the stages `v * b`, for a smooth function `b`, is
smooth in `v` and the point. -/
theorem contMDiff_routeScale_mul (hb : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ b) :
    ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ) ∞
      fun y : ℝ × S × ℝ => routeScale (y.1 * b y.2) := by
  have hvb : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ) ∞
      fun y : ℝ × S × ℝ => y.1 * b y.2 :=
    contMDiff_fst.smul (hb.comp contMDiff_snd)
  exact contDiff_routeScale.contMDiff.comp hvb

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The direction coefficient of the route at the stages `v * b`, for a smooth function `b`, is
smooth in `v` and the point. -/
theorem contMDiff_routeDir_mul (hb : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ b)
    (Z : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun y : ℝ × S × ℝ => routeDir Z (y.1 * b y.2) := by
  have hvb : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ) ∞
      fun y : ℝ × S × ℝ => y.1 * b y.2 :=
    contMDiff_fst.smul (hb.comp contMDiff_snd)
  exact (contDiff_routeDir Z).contMDiff.comp hvb

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The scaling coefficient of the route at the stages `v * b`, for a smooth function `b`, is
smooth. -/
theorem contMDiff_routeScale_const_mul (hb : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ b) (v : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ fun q => routeScale (v * b q) := by
  have hv : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ fun _ : S × ℝ => v := contMDiff_const
  have hvb : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ fun q => v * b q := hv.smul hb
  exact contDiff_routeScale.contMDiff.comp hvb

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The direction coefficient of the route at the stages `v * b`, for a smooth function `b`, is
smooth. -/
theorem contMDiff_routeDir_const_mul (hb : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ b)
    (Z : EuclideanSpace ℝ (Fin 3)) (v : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ fun q => routeDir Z (v * b q) := by
  have hv : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ fun _ : S × ℝ => v := contMDiff_const
  have hvb : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ fun q => v * b q := hv.smul hb
  exact (contDiff_routeDir Z).contMDiff.comp hvb

/-- The band straightened with the coefficients of the route is not changed where `v * b`
vanishes. -/
theorem straighten_route_of_mul_eq_zero
    (h : Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ)
    {Z : EuclideanSpace ℝ (Fin 3)} {v : ℝ} {f : ℝ × ℝ → S × ℝ} {s : ℝ}
    (hb : v * b (f (s, 0)) = 0) (t : ℝ) :
    Fibred.straighten ψ χ (fun q => routeScale (v * b q)) (fun q => routeDir Z (v * b q)) f
      (s, t) = f (s, t) :=
  h.straighten_of_eq (a := fun q => routeScale (v * b q)) (D := fun q => routeDir Z (v * b q))
    (by simp only [hb, routeScale_zero]) (by simp only [hb, routeDir_zero]) t

/-- Where the bump function is `1`, the transversals of the band straightened to the end of the
route in a wall chart are vertical lines. -/
theorem IsWallChart.straighten_route_of_eq_one {W : Set S} (hψ : IsWallChart o W e ψ)
    {Z : EuclideanSpace ℝ (Fin 3)} {f : ℝ × ℝ → S × ℝ} {s : ℝ} (hq : f (s, 0) ∈ range ψ)
    (hχ : χ (Fibred.fibreInv ψ (f (s, 0))) = 1) (hb : b (f (s, 0)) = 1) (t : ℝ) :
    Fibred.straighten ψ χ (fun q => routeScale (1 * b q)) (fun q => routeDir Z (1 * b q)) f
      (s, t) = ((f (s, 0)).1, (f (s, 0)).2 + t) := by
  have hα0 : (fun q => routeScale (1 * b q)) (f (s, 0)) = 0 := by
    simp only [hb, mul_one, routeScale_one]
  rw [Fibred.straighten_of_eq_zero hα0 t]
  simp only [hb, mul_one, routeDir_one]
  obtain ⟨Q, hQ⟩ := hq
  rw [Fibred.chartPush_of_mem ⟨Q, hQ⟩, hχ, one_smul, ← hQ, hψ.isFibreChart.fibreInv_apply,
    hψ.apply_eq, hψ.apply_eq]
  refine Prod.ext ?_ ?_
  · simp
  · simp

/-- **The germ of a tangle straightened along the route.**  Let `b` be a bump function with
support in the chart on which the cut-off is `1`.  If at every parameter whose core point lies
in the support of `b` no vector of the route from the transversal derivative through `Z` to the
vertical is, read in the chart, a multiple of the velocity of the core, then the germ
straightened with the coefficients of the route at any stage `v` is a germ of a tangle. -/
theorem IsTangleGerm.straighten_route [T2Space S] {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    (h : Fibred.IsFibreChart (thickenedOrientation o) Prod.fst e ψ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hb : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞ b) (hbψ : tsupport b ⊆ range ψ)
    (hbχ : ∀ x ∈ tsupport b, χ (Fibred.fibreInv ψ x) = 1)
    (Z : EuclideanSpace ℝ (Fin 3)) (v : ℝ)
    (hroute : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ tsupport b →
      s ∈ interior (coreDom (n := n) (m := m) k) ∧
      ∀ σ₁ ∈ Icc (0 : ℝ) 1, ∀ σ₂ ∈ Icc (0 : ℝ) 1, (σ₁ = 1 ∨ σ₂ = 0) → LinearIndependent ℝ
        ![fderiv ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (Sum.elim c a k q)) (s, 0) (1, 0),
          (1 - σ₁) • fderiv ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (Sum.elim c a k q)) (s, 0)
            (0, 1) + (σ₁ * (1 - σ₂)) • Z +
            σ₂ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)]) :
    IsTangleGerm I X
      (fun i => Fibred.straighten ψ χ (fun q => routeScale (v * b q))
        (fun q => routeDir Z (v * b q)) (c i))
      (fun j => Fibred.straighten ψ χ (fun q => routeScale (v * b q))
        (fun q => routeDir Z (v * b q)) (a j)) := by
  have hb0 : ∀ q ∉ tsupport b, v * b q = 0 := fun q hq => by
    rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]
  have hα := contMDiff_routeScale_const_mul hb v
  have hΔ := contMDiff_routeDir_const_mul hb Z v
  refine hg.straighten h hχ hc hα hΔ (isClosed_tsupport b) hbψ (fun q hq => by
    simp only [hb0 q hq, routeScale_zero, routeDir_zero, and_self]) ?_
  intro k s hs hq
  obtain ⟨hsi, hlin⟩ := hroute k s hs hq
  rw [core_eq_elim] at hq
  have hfat : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim c a k) (s, 0) := by
    rcases k with i | j
    · exact (hg.closed.1 i).contMDiffAt
    · exact (hg.contMDiffOn j (s, 0) ⟨interior_subset hsi, mem_univ _⟩).contMDiffAt
        (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hsi) Filter.univ_mem)
  refine h.injective_mfderiv_straighten hχ hα hΔ hfat (hbψ hq) ?_
  rw [hbχ _ hq, one_smul]
  have := hlin (routeFst (v * b (Sum.elim c a k (s, 0)))) (routeFst_mem_Icc _)
    (routeSnd (v * b (Sum.elim c a k (s, 0)))) (routeSnd_mem_Icc _) (routeFst_eq_one_or _)
  simp only [routeScale, routeDir, ← add_assoc]
  exact this

/-! ### One point of a core -/

/-- The differential of a map of the strip with period `1` in the first variable has period
`1`. -/
theorem fderiv_add_int_of_periodic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ × ℝ → V} (hper : ∀ s t, g (s + 1, t) = g (s, t)) (z : ℤ) (s t : ℝ) :
    fderiv ℝ g (s + z, t) = fderiv ℝ g (s, t) := by
  have e : (fun q : ℝ × ℝ => g (q + ((z : ℝ), (0 : ℝ)))) = g := by
    funext q
    have hq : q + ((z : ℝ), (0 : ℝ)) = (q.1 + z, q.2) := Prod.ext rfl (add_zero q.2)
    rw [hq, apply_add_int_of_periodic hper z q.1 q.2]
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := (s, t)) ((z : ℝ), (0 : ℝ))
  rw [e, Prod.mk_add_mk, add_zero] at h1
  exact h1.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A slice of a family of bands which is smooth on a strip is smooth at the interior parameters
of the strip. -/
theorem contMDiffAt_slice_of_mem_interior {Φ : ℝ × ℝ × ℝ → S × ℝ} {D₁ : Set ℝ}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ Φ (univ ×ˢ (D₁ ×ˢ univ)))
    (u : ℝ) {s : ℝ} (hs : s ∈ interior D₁) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ => Φ (u, q)) (s, t) := by
  have hnhds : (univ : Set ℝ) ×ˢ (D₁ ×ˢ (univ : Set ℝ)) ∈ 𝓝 ((u, s, t) : ℝ × ℝ × ℝ) :=
    prod_mem_nhds Filter.univ_mem (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hs) Filter.univ_mem)
  have hι : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ => (u, q) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  exact ContMDiffAt.comp (g := Φ) (s, t)
    ((hΦ (u, s, t) ⟨mem_univ _, interior_subset hs, mem_univ _⟩).contMDiffAt hnhds)
    hι.contMDiffAt

/-- **The route at a point of a core over a wall chart.**  Let `(C, A)` be jointly smooth and a
germ of a tangle at the time `u₀`, and let the core point of the parameter `(k₀, s₀)` at this
time lie over a wall chart in which the shadow of the core has nonzero velocity there.  There is
a vector `Z` such that at the times and parameters near `(u₀, s₀)` no vector of the route from
the transversal derivative through `Z` to the vertical is, read in the chart, a multiple of the
velocity of the core. -/
theorem exists_nhds_route_of_isWallChart [T2Space S] {W : Set S}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2)
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    {u₀ : ℝ} (hg₀ : IsTangleGerm I X (C u₀) (A u₀))
    {k₀ : Fin n ⊕ Fin m} {s₀ : ℝ} (hs₀ : s₀ ∈ coreDom (n := n) (m := m) k₀)
    (hψ : IsWallChart o W e ψ) (hsrc : (core (C u₀) (A u₀) k₀ s₀).1 ∈ e.source)
    (hnv : deriv (fun s' => e (core (C u₀) (A u₀) k₀ s').1) s₀ ≠ 0) :
    ∃ Z : EuclideanSpace ℝ (Fin 3), ∀ᶠ x : ℝ × ℝ in 𝓝 (u₀, s₀),
      x.2 ∈ interior (coreDom (n := n) (m := m) k₀) ∧
      ∀ σ₁ ∈ Icc (0 : ℝ) 1, ∀ σ₂ ∈ Icc (0 : ℝ) 1, (σ₁ = 1 ∨ σ₂ = 0) → LinearIndependent ℝ
        ![fderiv ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (Sum.elim (C x.1) (A x.1) k₀ q))
            (x.2, 0) (1, 0),
          (1 - σ₁) • fderiv ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (Sum.elim (C x.1) (A x.1) k₀ q))
            (x.2, 0) (0, 1) + (σ₁ * (1 - σ₂)) • Z +
            σ₂ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := by
  have h := hψ.isFibreChart
  have hPr : core (C u₀) (A u₀) k₀ s₀ ∈ range ψ := hψ.mem_range_iff.2 hsrc
  -- the parameter is an interior parameter
  have hs₀i : s₀ ∈ interior (coreDom (n := n) (m := m) k₀) := by
    rcases k₀ with i | j
    · simp
    · have h' := hψ.mem_Ioo_of_arc_mem_source hg₀ hs₀ hsrc
      exact mem_interior_iff_mem_nhds.2 (Icc_mem_nhds h'.1 h'.2)
  -- the component as a family of bands
  set Φ : ℝ × ℝ × ℝ → S × ℝ := fun x => Sum.elim (C x.1) (A x.1) k₀ x.2 with hΦdef
  have hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ Φ
      (univ ×ˢ (coreDom (n := n) (m := m) k₀ ×ˢ univ)) := by
    rcases k₀ with i | j
    · exact (hC i).contMDiffOn
    · exact hA j
  have hcoreΦ : ∀ s, core (C u₀) (A u₀) k₀ s = Φ (u₀, s, 0) := fun s => core_eq_elim _ _ _ _
  have hPr' : Φ (u₀, s₀, 0) ∈ range ψ := by
    rw [← hcoreΦ]
    exact hPr
  have hfat₀ := contMDiffAt_slice_of_mem_interior hΦ u₀ hs₀i 0
  have hinj₀ : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => Φ (u₀, q)) (s₀, 0)) := by
    rcases k₀ with i | j
    · exact hg₀.closed.2.2.1 i s₀
    · have h' := hψ.mem_Ioo_of_arc_mem_source hg₀ hs₀ hsrc
      have hnhds : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 ((s₀, 0) : ℝ × ℝ) :=
        prod_mem_nhds (Icc_mem_nhds h'.1 h'.2) Filter.univ_mem
      have := hg₀.injective_mfderivWithin j s₀ hs₀
      rwa [mfderivWithin_of_mem_nhds hnhds] at this
  -- the core is not vertical, read in the chart
  have hnv' : Reidemeister.shadowL
      (fderiv ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (Φ (u₀, q))) (s₀, 0) (1, 0)) ≠ 0 := by
    obtain ⟨-, hd⟩ := h.deriv_chart_shadow (hψ.contMDiffAt_core hg₀ hs₀ hsrc) hPr
    have hFd : DifferentiableAt ℝ (fun q : ℝ × ℝ => Fibred.fibreInv ψ (Φ (u₀, q))) (s₀, 0) :=
      (contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_fibreInv hPr').comp (s₀, 0)
        hfat₀)).differentiableAt (by simp)
    have hι : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) s₀ :=
      (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℝ))
    have hcomp := HasFDerivAt.comp_hasDerivAt s₀ hFd.hasFDerivAt hι
    have heq : (fun t => Fibred.fibreInv ψ (core (C u₀) (A u₀) k₀ t)) =
        (fun q : ℝ × ℝ => Fibred.fibreInv ψ (Φ (u₀, q))) ∘ fun t : ℝ => ((t, 0) : ℝ × ℝ) :=
      funext fun t => by rw [hcoreΦ]; rfl
    rw [heq, hcomp.deriv] at hd
    rw [← hd]
    exact hnv
  obtain ⟨Z, hZ⟩ := exists_nhds_route_linearIndependent h hΦ hs₀i hPr' hinj₀ hnv'
  exact ⟨Z, hZ.mono fun x hx => ⟨hx.1, hx.2.2⟩⟩

/-- **One point of a core.**  Let `(C, A)` be jointly smooth and a germ of a tangle at the times
of `T`, and let `(k₀, s₀)` be a parameter at the time `u₀ ∈ T` whose core point `P` lies over a
wall chart in which the shadow of the core has nonzero velocity there.  For every neighbourhood
`U` of `P` there are `δ > 0`, a neighbourhood `V` of `P` and a jointly smooth `(C', A')` with the
same cores which, at the times of `T` within `δ` of `u₀`, is a germ of a tangle and a framing in
the class of `(C, A)`; whose transversals are those of `(C, A)` at the parameters with core point
off `U`, and are the vertical lines `t ↦ (q.1, q.2 + t)` at the parameters with core point `q`
in `V`; and a transversal of `(C', A')` depends only on the transversal of `(C, A)` at the same
parameter. -/
theorem exists_straighten_of_isWallChart [T2Space S] {W : Set S}
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2)
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    {T : Set ℝ} (hT : ∀ u ∈ T, IsTangleGerm I X (C u) (A u)) {u₀ : ℝ} (hu₀ : u₀ ∈ T)
    {k₀ : Fin n ⊕ Fin m} {s₀ : ℝ} (hs₀ : s₀ ∈ coreDom (n := n) (m := m) k₀)
    (hψ : IsWallChart o W e ψ) (hsrc : (core (C u₀) (A u₀) k₀ s₀).1 ∈ e.source)
    (hnv : deriv (fun s' => e (core (C u₀) (A u₀) k₀ s').1) s₀ ≠ 0)
    {U : Set (S × ℝ)} (hU : U ∈ 𝓝 (core (C u₀) (A u₀) k₀ s₀)) :
    ∃ δ > 0, ∃ V ∈ 𝓝 (core (C u₀) (A u₀) k₀ s₀),
      ∃ (C' : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A' : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C' q.1 i q.2) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × ℝ × ℝ => A' q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) ∧
      (∀ u, core (C' u) (A' u) = core (C u) (A u)) ∧
      (∀ u ∈ T, |u - u₀| ≤ δ → IsTangleGerm I X (C' u) (A' u) ∧
        FramingHomotopic I X (C u) (C' u) (A u) (A' u)) ∧
      (∀ u k, ∀ s ∈ coreDom (n := n) (m := m) k, core (C u) (A u) k s ∉ U →
        ∀ t, Sum.elim (C' u) (A' u) k (s, t) = Sum.elim (C u) (A u) k (s, t)) ∧
      (∀ u k, ∀ s ∈ coreDom (n := n) (m := m) k, core (C u) (A u) k s ∈ V →
        ∀ t, Sum.elim (C' u) (A' u) k (s, t) =
          ((core (C u) (A u) k s).1, (core (C u) (A u) k s).2 + t)) ∧
      ∀ u u' k, ∀ s ∈ coreDom (n := n) (m := m) k,
        (∀ t, Sum.elim (C u) (A u) k (s, t) = Sum.elim (C u') (A u') k (s, t)) →
        ∀ t, Sum.elim (C' u) (A' u) k (s, t) = Sum.elim (C' u') (A' u') k (s, t) := by
  have h := hψ.isFibreChart
  have hPr : core (C u₀) (A u₀) k₀ s₀ ∈ range ψ := hψ.mem_range_iff.2 hsrc
  -- the route, the neighbourhood of the point and the bump function
  obtain ⟨Z, hZ⟩ := exists_nhds_route_of_isWallChart hC hA (hT u₀ hu₀) hs₀ hψ hsrc hnv
  obtain ⟨δ, hδ, U₁, hU₁, hloc⟩ :=
    exists_nhds_forall_sameParam_of_core_mem hC hA hT hu₀ hs₀ hZ
  obtain ⟨b, χ, hb, hχ, hχc, -, hbsupp, hbχ, hb1⟩ :=
    h.exists_bump hPr (Filter.inter_mem hU hU₁)
  have hKψ : tsupport b ⊆ range ψ := fun q hq => (hbsupp hq).2
  have hb0 : ∀ q ∉ tsupport b, b q = 0 := fun q hq => image_eq_zero_of_notMem_tsupport hq
  have hαs := contMDiff_routeScale_mul hb
  have hΔs := contMDiff_routeDir_mul hb Z
  -- the straightened bands are germs of tangles at the times near `u₀`, at every stage
  have key : ∀ u ∈ T, |u - u₀| ≤ δ → ∀ v : ℝ, IsTangleGerm I X
      (fun i => Fibred.straighten ψ χ (fun q => routeScale (v * b q))
        (fun q => routeDir Z (v * b q)) (C u i))
      (fun j => Fibred.straighten ψ χ (fun q => routeScale (v * b q))
        (fun q => routeDir Z (v * b q)) (A u j)) := by
    intro u hu hδu v
    have hg := hT u hu
    refine hg.straighten_route h hχ hχc hb hKψ hbχ Z v fun k s hs hq => ?_
    obtain ⟨s', ⟨rfl, hss⟩, hs'i, hlin⟩ := hloc u hu hδu k s hs (hbsupp hq).1.2
    rcases hss with rfl | ⟨hleft, z, rfl⟩
    · exact ⟨hs'i, hlin⟩
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hleft
      refine ⟨by simp, ?_⟩
      have hper := fderiv_add_int_of_periodic
        (g := fun q : ℝ × ℝ => Fibred.fibreInv ψ (Sum.elim (C u) (A u) (Sum.inl i) q))
        (fun s t => congrArg (Fibred.fibreInv ψ) (hg.closed.2.1 i s t)) z s 0
      rw [← hper]
      exact hlin
  refine ⟨δ, hδ, {x | b x = 1}, hb1,
    fun u i => Fibred.straighten ψ χ (fun q => routeScale (1 * b q))
      (fun q => routeDir Z (1 * b q)) (C u i),
    fun u j => Fibred.straighten ψ χ (fun q => routeScale (1 * b q))
      (fun q => routeDir Z (1 * b q)) (A u j),
    fun i => ?_, fun j => ?_, fun u => ?_, fun u hu hδu => ⟨key u hu hδu 1, ?_⟩,
    fun u k s hs hq t => ?_, fun u k s hs hq t => ?_, fun u u' k s hs hfg t => ?_⟩
  · -- the closed components are jointly smooth
    have h1 := h.contMDiffOn_straighten hχ hχc (P := ℝ)
      (a := fun _ q => routeScale (1 * b q)) (D := fun _ q => routeDir Z (1 * b q))
      (f := fun u => C u i) (D₁ := univ)
      ((contMDiff_routeScale_const_mul hb 1).comp contMDiff_snd)
      ((contMDiff_routeDir_const_mul hb Z 1).comp contMDiff_snd) (hC i).contMDiffOn
    rw [univ_prod_univ, univ_prod_univ] at h1
    exact contMDiffOn_univ.1 h1
  · exact h.contMDiffOn_straighten hχ hχc (P := ℝ)
      (a := fun _ q => routeScale (1 * b q)) (D := fun _ q => routeDir Z (1 * b q))
      (f := fun u => A u j)
      ((contMDiff_routeScale_const_mul hb 1).comp contMDiff_snd)
      ((contMDiff_routeDir_const_mul hb Z 1).comp contMDiff_snd) (hA j)
  · funext k s
    rcases k with i | j
    · simp only [core_inl]
      exact h.straighten_apply_zero s
    · simp only [core_inr]
      exact h.straighten_apply_zero s
  · -- the framing homotopy: the bump function is scaled
    have hg := hT u hu
    refine ⟨fun v i => Fibred.straighten ψ χ (fun q => routeScale (v * b q))
        (fun q => routeDir Z (v * b q)) (C u i),
      fun v j => Fibred.straighten ψ χ (fun q => routeScale (v * b q))
        (fun q => routeDir Z (v * b q)) (A u j),
      ⟨fun i => ?_, fun j => ?_, fun v _ => key u hu hδu v⟩, ?_, ?_, rfl, rfl,
      fun v _ k s _ => ?_⟩
    · have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun x : ℝ × ℝ × ℝ => C u i x.2) (univ ×ˢ (univ ×ˢ univ)) :=
        ((hg.closed.1 i).comp contDiff_snd.contMDiff).contMDiffOn
      have h1 := h.contMDiffOn_straighten hχ hχc (P := ℝ)
        (a := fun v q => routeScale (v * b q)) (D := fun v q => routeDir Z (v * b q))
        (f := fun _ => C u i) (D₁ := univ) hαs hΔs hf
      rw [univ_prod_univ, univ_prod_univ] at h1
      exact contMDiffOn_univ.1 h1
    · have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun x : ℝ × ℝ × ℝ => A u j x.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
        (hg.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2
      exact h.contMDiffOn_straighten hχ hχc (P := ℝ)
        (a := fun v q => routeScale (v * b q)) (D := fun v q => routeDir Z (v * b q))
        (f := fun _ => A u j) hαs hΔs hf
    · funext i q
      exact straighten_route_of_mul_eq_zero h (f := C u i) (s := q.1) (zero_mul _) q.2
    · funext j q
      exact straighten_route_of_mul_eq_zero h (f := A u j) (s := q.1) (zero_mul _) q.2
    · rcases k with i | j
      · simp only [core_inl]
        exact h.straighten_apply_zero s
      · simp only [core_inr]
        exact h.straighten_apply_zero s
  · -- no change at the parameters with core point off `U`
    have hq' : core (C u) (A u) k s ∉ tsupport b := fun hmem => hq (hbsupp hmem).1.1
    have hb' : 1 * b (core (C u) (A u) k s) = 0 := mul_eq_zero_of_right 1 (hb0 _ hq')
    rcases k with i | j
    · exact straighten_route_of_mul_eq_zero h (f := C u i) hb' t
    · exact straighten_route_of_mul_eq_zero h (f := A u j) hb' t
  · -- vertical lines at the parameters with core point in `V`
    have hb1' : b (core (C u) (A u) k s) = 1 := hq
    have hts : core (C u) (A u) k s ∈ tsupport b :=
      subset_tsupport _ (by rw [mem_support, hb1']; exact one_ne_zero)
    rcases k with i | j <;>
      exact hψ.straighten_route_of_eq_one (hKψ hts) (hbχ _ hts) hb1' t
  · rcases k with i | j
    · simp only [Sum.elim_inl] at hfg ⊢
      exact Fibred.straighten_congr hfg t
    · simp only [Sum.elim_inr] at hfg ⊢
      exact Fibred.straighten_congr hfg t

end Skein.KRel
