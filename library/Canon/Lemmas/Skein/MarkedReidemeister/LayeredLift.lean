/-
Lifting the arcs of the cores of a framed link over a disc to layered heights.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.LiftIsotopy
import Canon.Lemmas.Skein.MarkedReidemeister.ArcCollar
import Canon.Lemmas.Diagram.MarkedRealization.Shadow
import Canon.Lemmas.Diagram.MarkedShadow.Regular
import Canon.Lemmas.Diagram.MarkedChart

/-!
# Layered heights over a disc

Let the marked diagram `D` be a marked shadow of the cores of a family of bands `g`, and let
`χ` be a fibre chart over a chart `e₁` of the surface.  Given arcs `[lo κ, hi κ]` of the circles
whose collars run in the chart, and heights `A κ + B κ * u` on the arcs which are compatible
with the marks of `D` at the vertices on the arcs, an ambient isotopy moves the cores along the
fibres so that over the arcs (and a little beyond) they run at the given heights.

* `Diagram.MarkedDiagram.markedDir_eq_of_sameParam`: the direction of the marked half-branch
  depends only on the point of the circle.
* `Diagram.MarkedDiagram.exists_diffeomorph_layered_lift`: the lift.
-/

open scoped ContDiff Manifold Topology

open Set

noncomputable section

namespace Diagram.MarkedDiagram

open Skein Skein.Fibred Skein.VerticalMove Reidemeister

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {D : MarkedDiagram J F n} {o : Manifold.Orientation I M} {p : M → F} {sec : F → M}
  {e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {χ : EuclideanSpace ℝ (Fin 3) → M}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] in
/-- Shifting the first parameter by a multiple of `2π` does not change the point of the
circles. -/
theorem sameParam_add_left {i j : Fin n} {s t : ℝ} (k : ℤ) :
    SameParam i j (s + k * (2 * Real.pi)) t ↔ SameParam i j s t := by
  constructor
  · rintro ⟨rfl, m, hm⟩
    exact ⟨rfl, m - k, by push_cast; linarith⟩
  · rintro ⟨rfl, m, hm⟩
    exact ⟨rfl, m + k, by push_cast; linarith⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] in
/-- Shifting the second parameter by a multiple of `2π` does not change the point of the
circles. -/
theorem sameParam_add_right {i j : Fin n} {s t : ℝ} (k : ℤ) :
    SameParam i j s (t + k * (2 * Real.pi)) ↔ SameParam i j s t := by
  constructor
  · rintro ⟨rfl, m, hm⟩
    exact ⟨rfl, m + k, by push_cast; linarith⟩
  · rintro ⟨rfl, m, hm⟩
    exact ⟨rfl, m - k, by push_cast; linarith⟩

/-- The direction of the marked half-branch read in a chart is the same at two parameters of
the same point of a circle. -/
theorem markedDir_eq_of_sameParam (D : MarkedDiagram J F n)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) {i j : Fin n} {s t : ℝ}
    (h : SameParam i j s t) : D.markedDir e i s = D.markedDir e j t := by
  unfold markedDir
  rw [D.aheadSign_eq_of_sameParam h,
    deriv_eq_of_sameParam (f := fun i u => e (D i u)) (fun i u => congrArg e (D.periodic i u)) h]

/-- The direction of the marked half-branch read in a chart is not changed by a shift of the
parameter by a multiple of `2π`. -/
theorem markedDir_add_int_mul (D : MarkedDiagram J F n)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (i : Fin n) (s : ℝ) (k : ℤ) :
    D.markedDir e i (s + k * (2 * Real.pi)) = D.markedDir e i s :=
  D.markedDir_eq_of_sameParam e ⟨rfl, k, by ring⟩

/-- The shadow of the velocity of the core of a band, read in a fibre chart, is the velocity of
the shadow of the core read in the chart of the base. -/
theorem shadowL_bandFrame (hχ : IsFibreChart o p e₁ χ) {b : ℝ × ℝ → M}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) {s : ℝ} (hs : b (s, 0) ∈ range χ) :
    shadowL (bandFrame χ b s (1, 0)) = deriv (fun u => e₁ (p (b (u, 0)))) s := by
  have hA : HasFDerivAt (fun q => fibreInv χ (b q)) (bandFrame χ b s) (s, 0) :=
    ((contDiffAt_fibreInv_comp hχ hb hs).differentiableAt (by simp)).hasFDerivAt
  have hι : HasDerivAt (fun u : ℝ => ((u, 0) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  have hA' : HasFDerivAt (fun q => fibreInv χ (b q)) (bandFrame χ b s)
      ((fun u : ℝ => ((u, 0) : ℝ × ℝ)) s) := hA
  have hcomp' : HasDerivAt ((fun q : ℝ × ℝ => fibreInv χ (b q)) ∘
      fun u : ℝ => ((u, 0) : ℝ × ℝ)) (bandFrame χ b s (1, 0)) s := hA'.comp_hasDerivAt s hι
  have hcomp : HasDerivAt (fun u => fibreInv χ (b (u, 0))) (bandFrame χ b s (1, 0)) s := hcomp'
  have hσ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun u : ℝ => b (u, 0)) s :=
    (hb.comp (contDiff_id.prodMk contDiff_const).contMDiff).contMDiffAt
  rw [(hχ.deriv_chart_shadow hσ hs).2, hcomp.deriv]

variable [T2Space M]

/-- **Layered heights.**  Let the marked diagram `D` be a marked shadow of the cores of the
family of bands `g` in a Hausdorff three-manifold, and `χ` a fibre chart over the chart `e₁` of
the surface.  Let `[lo κ, hi κ]` be arcs of the circles, the `κ`-th on the circle `comp κ`, with
collars of width `η` which are pairwise disjoint as arcs of the circles, run in the chart and
contain no parameter of a vertex; let every vertex of `D` on an arc be a vertex of two arcs, and
at such a vertex let the determinant of the marked directions have the sign of the difference
of the heights `A κ + B κ * u` of the two branches.  Then there is a diffeomorphism `Θ`, the end
of an ambient isotopy, which moves the points of the cores over the arcs and the inner halves of
their collars along the fibres to the heights `A κ + B κ * u`, moves the other points of the
cores over the collars along their fibres, and fixes the points of the cores outside the
collars. -/
theorem exists_diffeomorph_layered_lift (hE : Module.finrank ℝ E = 3)
    (hps : IsSectioned I J p sec) {g : Fin n → ℝ × ℝ → M} (hg : IsTwistedBandFamily I g)
    (hsh : D.IsMarkedShadow o p (fun i s => g i (s, 0))) (hχ : IsFibreChart o p e₁ χ) {m : ℕ}
    (comp : Fin m → Fin n) (lo hi A B : Fin m → ℝ) {η : ℝ} (hη : 0 < η)
    (hlo : ∀ κ, lo κ ≤ hi κ) (hlen : ∀ κ, hi κ - lo κ + 2 * η < 2 * Real.pi)
    (hdisj : ∀ κ μ, κ ≠ μ → comp κ = comp μ → ∀ u ∈ Icc (lo κ - η) (hi κ + η), ∀ k : ℤ,
      u + k * (2 * Real.pi) ∉ Icc (lo μ - η) (hi μ + η))
    (hsrc : ∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), D (comp κ) u ∈ e₁.source)
    (hcol : ∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), u ∉ Icc (lo κ) (hi κ) →
      ∀ j t, D (comp κ) u = D j t → SameParam (comp κ) j u t)
    (hD : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), ∀ j t, D (comp κ) u = D j t →
      ∃ μ, comp μ = j ∧ ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Icc (lo μ) (hi μ))
    (hmarks : ∀ κ μ, ∀ u ∈ Icc (lo κ) (hi κ), ∀ v ∈ Icc (lo μ) (hi μ),
      D (comp κ) u = D (comp μ) v → ¬ SameParam (comp κ) (comp μ) u v →
      0 < planeDet (D.markedDir e₁ (comp κ) u) (D.markedDir e₁ (comp μ) v) *
        (A κ + B κ * u - (A μ + B μ * v))) :
    ∃ Θ : M ≃ₘ⟮I, I⟯ M, IsotopyCarries I univ (id : M → M) Θ ∧
      (∀ κ, ∀ u ∈ Icc (lo κ - η / 2) (hi κ + η / 2),
        Θ (g (comp κ) (u, 0)) =
          χ (planeLift (e₁ (D (comp κ) u)) + heightLift (A κ + B κ * u))) ∧
      (∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η), ∃ z,
        Θ (g (comp κ) (u, 0)) = χ (planeLift (e₁ (D (comp κ) u)) + heightLift z)) ∧
      ∀ l s, (∀ κ, comp κ = l → ∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc (lo κ - η) (hi κ + η)) →
        Θ (g l (s, 0)) = g l (s, 0) := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hcs := isCoreSystem_of_isTwistedBandFamily hg
  have hcsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s => g i (s, 0)) := fun i =>
    hcs.contMDiff_of_two_pi (c := fun i s => g i (s, 0)) i
  have hcper : ∀ i (s : ℝ) (k : ℤ), g i (s + k * (2 * Real.pi), 0) = g i (s, 0) := fun i s k =>
    (hcs.periodic_of_two_pi (c := fun i s => g i (s, 0)) i).int_mul k s
  have hint : ∀ i s, I.IsInteriorPoint (g i (s, 0)) := fun i s =>
    hcs.isInteriorPoint_of_two_pi (c := fun i s => g i (s, 0)) i s
  have hinj : ∀ k l u v, g k (u, 0) = g l (v, 0) → SameParam k l u v := fun k l u v h =>
    hcs.sameParam_of_eq (c := fun i s => g i (s, 0)) h
  have hpc : ∀ i s, p (g i (s, 0)) = D i s := hsh.1
  have hDper : ∀ i (s : ℝ) (k : ℤ), D i (s + k * (2 * Real.pi)) = D i s := fun i s k =>
    (D.periodic i).int_mul k s
  have hrange : ∀ i s, D i s ∈ e₁.source → g i (s, 0) ∈ range χ := fun i s h =>
    hχ.mem_range _ (hint i s) (by rw [hpc]; exact h)
  have hsource : ∀ i s, g i (s, 0) ∈ range χ → D i s ∈ e₁.source := fun i s h => by
    rw [← hpc]
    exact (hχ.mem_range_iff (hint i s)).1 h
  have he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e₁ e₁.source :=
    hχ.contMDiffOn_chart hps
  have he' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e₁.symm e₁.target :=
    (hχ.contMDiff_symm hps.contMDiff_proj).contMDiffOn
  -- the heights of the cores
  set ht : Fin n → ℝ → ℝ := fun i s => fibreInv χ (g i (s, 0)) 2 with hht
  have hhtsm : ∀ i s, D i s ∈ e₁.source → ContDiffAt ℝ ∞ (ht i) s := by
    intro i s hs
    have h1 := (hχ.deriv_chart_shadow (hcsm i).contMDiffAt (hrange i s hs)).1
    exact (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt.comp s h1
  have hhtper : ∀ i (s : ℝ) (k : ℤ), ht i (s + k * (2 * Real.pi)) = ht i s := fun i s k => by
    simp only [hht, hcper]
  -- the point of the core in the chart
  have hpoint : ∀ i s, D i s ∈ e₁.source →
      fibreInv χ (g i (s, 0)) = planeLift (e₁ (D i s)) + heightLift (ht i s) := by
    intro i s hs
    have h1 := hχ.chart_proj_fibreInv (hrange i s hs)
    rw [hpc] at h1
    rw [h1]
    exact (planeLift_add_heightLift _).symm
  -- cut-offs
  have hθex : ∀ κ, ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ s ∈ Icc (lo κ - η / 2) (hi κ + η / 2), θ s = 1) ∧
      ∀ s, s ∉ Ioo (lo κ - 3 * η / 4) (hi κ + 3 * η / 4) → θ s = 0 := fun κ =>
    ArcCollar.exists_plateau (by linarith) (by linarith)
  choose θ hθsm hθ1 hθ0 using hθex
  set f : Fin m → ℝ → ℝ := fun κ u => θ κ u * (A κ + B κ * u - ht (comp κ) u) with hf
  have hfsm : ∀ κ, ContDiff ℝ ∞ (f κ) := by
    intro κ
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ Icc (lo κ - η) (hi κ + η)
    · exact (hθsm κ).contDiffAt.mul ((contDiffAt_const.add
        (contDiffAt_const.mul contDiffAt_id)).sub (hhtsm _ u (hsrc κ u hu)))
    · have hopen : IsOpen (Icc (lo κ - 3 * η / 4) (hi κ + 3 * η / 4))ᶜ :=
        isClosed_Icc.isOpen_compl
      have hmem : u ∈ (Icc (lo κ - 3 * η / 4) (hi κ + 3 * η / 4))ᶜ := fun h =>
        hu ⟨by linarith [h.1], by linarith [h.2]⟩
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with v hv
      show θ κ v * _ = 0
      rw [hθ0 κ v (fun h => hv ⟨h.1.le, h.2.le⟩), zero_mul]
  obtain ⟨δ, hδ, hδper, hδeq, hδ0, hδsupp⟩ := ArcCollar.exists_periodic_sum comp
    (a := fun κ => lo κ - η) (b := fun κ => hi κ + η) (a' := fun κ => lo κ - 3 * η / 4)
    (b' := fun κ => hi κ + 3 * η / 4) hfsm (fun κ => by linarith) (fun κ => by linarith [hlo κ])
    (fun κ => by linarith) (fun κ => by linarith [hlen κ])
    (fun κ s hs => by
      show θ κ s * _ = 0
      rw [hθ0 κ s (fun h => hs ⟨h.1.le, h.2.le⟩), zero_mul]) hdisj
  have hδint : ∀ i (s : ℝ) (k : ℤ), δ i (s + k * (2 * Real.pi)) = δ i s := fun i s k =>
    (hδper i).int_mul k s
  -- `δ` vanishes off the collars
  have hδoff : ∀ l s,
      (∀ κ, comp κ = l → ∀ k : ℤ, s + k * (2 * Real.pi) ∉ Icc (lo κ - η) (hi κ + η)) →
      δ l s = 0 := fun l s h =>
    hδ0 l s fun κ hκ k hk => h κ hκ k ⟨by linarith [hk.1], by linarith [hk.2]⟩
  -- on the arcs the new height is the layered one
  have hδarc : ∀ κ, ∀ u ∈ Icc (lo κ - η / 2) (hi κ + η / 2),
      ht (comp κ) u + δ (comp κ) u = A κ + B κ * u := by
    intro κ u hu
    rw [hδeq κ u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    show ht (comp κ) u + θ κ u * _ = _
    rw [hθ1 κ u hu]
    ring
  -- at a vertex both parameters lie on arcs, or nothing moves
  have hone : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → δ i s ≠ 0 →
      ∃ κ μ, comp κ = i ∧ comp μ = j ∧ ∃ k k' : ℤ,
        s + k * (2 * Real.pi) ∈ Icc (lo κ) (hi κ) ∧
        t + k' * (2 * Real.pi) ∈ Icc (lo μ) (hi μ) := by
    intro i j s t hst hns hδne
    by_contra hcon
    refine hδne (hδoff i s fun κ hκ k hk => ?_)
    subst hκ
    by_cases hu : s + k * (2 * Real.pi) ∈ Icc (lo κ) (hi κ)
    · obtain ⟨μ, hμ, k', hk'⟩ := hD κ _ hu j t (by rw [hDper]; exact hst)
      exact hcon ⟨κ, μ, rfl, hμ, k, k', hu, hk'⟩
    · exact hns ((sameParam_add_left k).1 (hcol κ _ hk hu j t (by rw [hDper]; exact hst)))
  have hvertex : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      (δ i s = 0 ∧ δ j t = 0) ∨ ∃ κ μ, comp κ = i ∧ comp μ = j ∧ ∃ k k' : ℤ,
        s + k * (2 * Real.pi) ∈ Icc (lo κ) (hi κ) ∧
        t + k' * (2 * Real.pi) ∈ Icc (lo μ) (hi μ) := by
    intro i j s t hst hns
    by_cases h1 : δ i s = 0
    · by_cases h2 : δ j t = 0
      · exact Or.inl ⟨h1, h2⟩
      · obtain ⟨μ, κ, hμ, hκ, k', k, hk', hk⟩ :=
          hone j i t s hst.symm (fun h => hns h.symm) h2
        exact Or.inr ⟨κ, μ, hκ, hμ, k, k', hk, hk'⟩
    · exact Or.inr (hone i j s t hst hns h1)
  have hsupp : ∀ i, ∀ s ∈ tsupport (δ i), D i s ∈ e₁.source := by
    intro i s hs
    obtain ⟨κ, hκ, k, hk⟩ := hδsupp i s hs
    subst hκ
    rw [← hDper _ s k]
    exact hsrc κ _ hk
  obtain ⟨Θ, hΘ, hΘ1, hΘ0⟩ := exists_diffeomorph_lift hE hχ hg hδ hδper
    (fun i s hs => hrange i s (hsupp i s hs))
    (fun i s hs => by
      rw [shadowL_bandFrame hχ (hg.1 i) (hrange i s (hsupp i s hs))]
      have h1 : (fun u => e₁ (p (g i (u, 0)))) = fun u => e₁ (D i u) :=
        funext fun u => by rw [hpc]
      rw [h1]
      exact D.deriv_chart_ne_zero he he' i (hsupp i s hs))
    (by
      intro lam hlam i j s t hs ht' hne hri hrj hpp
      have hst : D i s = D j t := by
        rw [← hpc, ← hpc]
        exact hpp
      have hns : ¬ SameParam i j s t := by
        rintro ⟨rfl, k, hk⟩
        have h1 : |(k : ℝ)| < 1 := by
          rw [abs_lt]
          constructor
          · by_contra hc
            rw [not_lt] at hc
            have := mul_le_mul_of_nonneg_right hc hT.le
            linarith [hs.1, hs.2, ht'.1, ht'.2]
          · by_contra hc
            rw [not_lt] at hc
            have := mul_le_mul_of_nonneg_right hc hT.le
            linarith [hs.1, hs.2, ht'.1, ht'.2]
        have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
        subst hk0
        simp only [Int.cast_zero, zero_mul] at hk
        exact hne (Prod.ext rfl (by linarith))
      have hP := hsh.planeDet_mul_chartHeight_sub_pos hint hinj hχ hst hns (hsource i s hri)
      beta_reduce at hP
      rw [hχ.chartHeight_eq hri, hχ.chartHeight_eq hrj] at hP
      rcases hvertex i j s t hst hns with ⟨h1, h2⟩ | ⟨κ, μ, rfl, rfl, k, k', hk, hk'⟩
      · rw [h1, h2, mul_zero, add_zero, add_zero]
        intro heq
        rw [heq, sub_self, mul_zero] at hP
        exact lt_irrefl _ hP
      · have e1 : ht (comp κ) s + δ (comp κ) s = A κ + B κ * (s + k * (2 * Real.pi)) := by
          rw [← hhtper _ s k, ← hδint _ s k]
          exact hδarc κ _ ⟨by linarith [hk.1], by linarith [hk.2]⟩
        have e2 : ht (comp μ) t + δ (comp μ) t = A μ + B μ * (t + k' * (2 * Real.pi)) := by
          rw [← hhtper _ t k', ← hδint _ t k']
          exact hδarc μ _ ⟨by linarith [hk'.1], by linarith [hk'.2]⟩
        have hm := hmarks κ μ _ hk _ hk' (by rw [hDper, hDper]; exact hst)
          (by rw [sameParam_add_left, sameParam_add_right]; exact hns)
        rw [markedDir_add_int_mul, markedDir_add_int_mul, ← e1, ← e2] at hm
        intro heq
        change ht (comp κ) s + lam * δ (comp κ) s = ht (comp μ) t + lam * δ (comp μ) t at heq
        change 0 < planeDet (D.markedDir e₁ (comp κ) s) (D.markedDir e₁ (comp μ) t) *
          (ht (comp κ) s - ht (comp μ) t) at hP
        set d := planeDet (D.markedDir e₁ (comp κ) s) (D.markedDir e₁ (comp μ) t) with hd
        have h3 : (1 - lam) * (d * (ht (comp κ) s - ht (comp μ) t)) +
            lam * (d * (ht (comp κ) s + δ (comp κ) s - (ht (comp μ) t + δ (comp μ) t))) = 0 := by
          have h4 : ht (comp κ) s - ht (comp μ) t + lam * (δ (comp κ) s - δ (comp μ) t) = 0 := by
            linarith
          have h5 : (1 - lam) * (d * (ht (comp κ) s - ht (comp μ) t)) +
              lam * (d * (ht (comp κ) s + δ (comp κ) s - (ht (comp μ) t + δ (comp μ) t))) =
              d * (ht (comp κ) s - ht (comp μ) t + lam * (δ (comp κ) s - δ (comp μ) t)) := by
            ring
          rw [h5, h4, mul_zero]
        have h6 : 0 ≤ (1 - lam) * (d * (ht (comp κ) s - ht (comp μ) t)) :=
          mul_nonneg (by linarith [hlam.2]) hP.le
        rcases eq_or_lt_of_le hlam.1 with h0 | h0
        · rw [← h0] at h3
          linarith
        · have h7 := mul_pos h0 hm
          linarith)
  have hform : ∀ i s, D i s ∈ e₁.source →
      Θ (g i (s, 0)) = χ (planeLift (e₁ (D i s)) + heightLift (ht i s + δ i s)) := by
    intro i s hs
    rw [hΘ1 i s (hrange i s hs), hpoint i s hs, map_add, add_assoc]
  refine ⟨Θ, hΘ, fun κ u hu => ?_, fun κ u hu => ⟨_, hform _ u (hsrc κ u hu)⟩,
    fun l s h => hΘ0 l s (hδoff l s h)⟩
  rw [hform _ u (hsrc κ u ⟨by linarith [hu.1], by linarith [hu.2]⟩), hδarc κ u hu]

end Diagram.MarkedDiagram
