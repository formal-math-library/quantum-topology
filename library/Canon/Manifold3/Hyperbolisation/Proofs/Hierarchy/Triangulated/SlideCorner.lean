/-
The two ends of a slide.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.BandSides
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.BoundaryMove
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.PolyhedralBand
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.SlideSquare
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Crosscut

/-!
# The corners of a bigon

Where an arc of the rim of a polyhedral band meets a transverse arc of a locally line-like graph
on the rim of the middle square of a chart of the boundary, the rim goes on outside the square
along a ray, and the graph goes on outside on the far side of that ray.

## Main results

* `Manifold3.Hyperbolisation.exists_open_chart`.
* `Manifold3.Hyperbolisation.exists_slideCorner`.
-/

open Set Function Topology Filter Metric Canon TopManifold

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A neighbourhood in a square of the boundary is one in the boundary. -/
theorem exists_open_chart {A : Set E} (hM : IsTopologicalManifold 3 A) {j : (Fin 2 → ℝ) → E}
    (hj : IsPiecewiseAffineBijOn j (plBall 2) (j '' plBall 2))
    (hjA : j '' plBall 2 ⊆ setBoundary A) {x : Fin 2 → ℝ} (hx : x ∈ ball 0 1)
    {Y : Set (Fin 2 → ℝ)} (hY : Y ∈ 𝓝 x) :
    ∃ O : Set E, IsOpen O ∧ j x ∈ O ∧ O ∩ setBoundary A ⊆ j '' Y := by
  have hb : ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 := plBall_eq_closedBall 2 ▸ ball_subset_closedBall
  have hV : ball (0 : Fin 2 → ℝ) 1 ∩ interior Y ⊆ plBall 2 := inter_subset_left.trans hb
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 (isOpen_image_setBoundary hM
    (isOpen_ball.inter isOpen_interior) (hj.isPiecewiseAffineOn.1.mono hV)
    (hj.bijOn.injOn.mono hV) fun y hy => hjA (mem_image_of_mem j (hV hy)))
  refine ⟨O, hO, ?_, fun y ⟨hyO, hyA⟩ => ?_⟩
  · exact (Set.ext_iff.1 hOeq ⟨j x, hjA (mem_image_of_mem j (hb hx))⟩).2
      (mem_image_of_mem j ⟨hx, mem_interior_iff_mem_nhds.2 hY⟩)
  · exact image_mono (inter_subset_right.trans interior_subset)
      ((Set.ext_iff.1 hOeq ⟨y, hyA⟩).1 hyO)

omit [NormedSpace ℝ E] in
/-- What holds near a point of the boundary within a set holds near it in the square. -/
theorem eventually_chart {j : (Fin 2 → ℝ) → E} (hj : ContinuousOn j (plBall 2))
    {x : Fin 2 → ℝ} (hx : x ∈ ball 0 1) {T : Set E} {p : E → Prop}
    (h : ∀ᶠ y in 𝓝[T] j x, p y) : ∀ᶠ u in 𝓝 x, j u ∈ T → p (j u) := by
  have hb : plBall 2 ∈ 𝓝 x :=
    mem_of_superset (isOpen_ball.mem_nhds hx) (plBall_eq_closedBall 2 ▸ ball_subset_closedBall)
  exact (hj.continuousAt hb).eventually (eventually_nhdsWithin_iff.1 h)

/-- **A corner of a bigon.** -/
theorem exists_slideCorner [FiniteDimensional ℝ E] {A S H Q : Set E}
    (hM : IsTopologicalManifold 3 A) (hb : IsPolyhedralBand A S H) (hQA : Q ⊆ setBoundary A)
    (hQS : IsTransverseBand S H Q) {j : (Fin 2 → ℝ) → E}
    (hj : IsPiecewiseAffineBijOn j (plBall 2) (j '' plBall 2))
    (hjA : j '' plBall 2 ⊆ setBoundary A) {G : Finset ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    (hG : plBall 2 ∩ j ⁻¹' (S ∩ setBoundary A) = ⋃ p ∈ G, segment ℝ p.1 p.2)
    {α δ : Set E} (hαS : α ⊆ S) (hδQ : δ ⊆ Q)
    (hjα : j '' {x ∈ sphere 0 (1 / 2) | 0 ≤ x 0} = α)
    (hjδ : j '' {x ∈ sphere 0 (1 / 2) | x 0 ≤ 0} = δ)
    (hD : ∀ x ∈ closedBall (0 : Fin 2 → ℝ) (1 / 2), j x ∈ S → x ∈ sphere 0 (1 / 2) ∧ 0 ≤ x 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a' a'' : E}
    (hα : Jordan.IsArc α (j ![0, σ / 2]) a') (hδ : Jordan.IsArc δ (j ![0, σ / 2]) a'')
    (hline : ∃ γ : ℝ → E, ContinuousOn γ (Icc (-1) 1) ∧ InjOn γ (Icc (-1) 1) ∧
      γ 0 = j ![0, σ / 2] ∧ γ '' Icc (-1) 1 ⊆ Q ∧
      ∀ᶠ y in 𝓝[Q] j ![0, σ / 2], y ∈ γ '' Ioo (-1) 1) :
    ∃ s ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ x ∈ ball ![0, σ / 2] ε,
      (j x ∈ S ↔ σ * x 1 = 1 / 2 ∧ 0 ≤ x 0 ∨ 1 / 2 < σ * x 1 ∧ x 0 = s * (σ * x 1 - 1 / 2)) ∧
      (j x ∈ Q → σ * x 1 = 1 / 2 ∧ x 0 ≤ 0 ∨ 1 / 2 < σ * x 1 ∧ s * (σ * x 1 - 1 / 2) < x 0) := by
  classical
  set c : Fin 2 → ℝ := ![0, σ / 2]
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hbB : ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 := plBall_eq_closedBall 2 ▸ ball_subset_closedBall
  have hhalf : sphere (0 : Fin 2 → ℝ) (1 / 2) ⊆ ball 0 1 :=
    sphere_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  -- the square near the corner
  have hnear : ∀ x ∈ ball c (1 / 4), |x 0| < 1 / 4 ∧ |σ * x 1 - 1 / 2| < 1 / 4 ∧
      x ∈ ball (0 : Fin 2 → ℝ) 1 ∧ |x 1| = σ * x 1 := fun x hx => by
    rw [mem_ball, dist_pi_lt_iff (by norm_num), Fin.forall_fin_two] at hx
    simp only [c, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hx
    have h1 : |σ * x 1 - 1 / 2| < 1 / 4 := by
      rw [show σ * x 1 - 1 / 2 = σ * (x 1 - σ / 2) by linear_combination -(1 / 2 : ℝ) * hσ2.symm,
        abs_mul, hσa, one_mul]
      exact hx.2
    have h2 : |x 1| = σ * x 1 := by
      rw [← abs_of_pos (show 0 < σ * x 1 by linarith [abs_lt.1 h1]), abs_mul, hσa, one_mul]
    refine ⟨hx.1, h1, ?_, h2⟩
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos, Fin.forall_fin_two]
    simp only [Real.norm_eq_abs]
    exact ⟨by linarith, by linarith [abs_lt.1 h1]⟩
  have hsph : ∀ x ∈ ball c (1 / 4), (x ∈ sphere (0 : Fin 2 → ℝ) (1 / 2) ↔ σ * x 1 = 1 / 2) ∧
      (x ∈ closedBall (0 : Fin 2 → ℝ) (1 / 2) ↔ σ * x 1 ≤ 1 / 2) := fun x hx => by
    obtain ⟨h0, h1, -, h2⟩ := hnear x hx
    have hle : ∀ ρ : ℝ, 1 / 4 ≤ ρ → (‖x‖ ≤ ρ ↔ σ * x 1 ≤ ρ) := fun ρ hρ => by
      rw [pi_norm_le_iff_of_nonneg (by linarith), Fin.forall_fin_two, Real.norm_eq_abs,
        Real.norm_eq_abs, h2]
      exact and_iff_right (by linarith)
    refine ⟨?_, mem_closedBall_zero_iff.trans (hle _ (by norm_num))⟩
    rw [mem_sphere_zero_iff_norm]
    constructor <;> intro h
    · refine le_antisymm ((hle _ (by norm_num)).1 h.le) ?_
      exact h ▸ (hle _ (by linarith [abs_lt.1 h1])).2 le_rfl
    · refine le_antisymm ((hle _ (by norm_num)).2 h.le) ?_
      exact h ▸ h2.ge.trans (norm_le_pi_norm x 1)
  have hcb : c ∈ ball (0 : Fin 2 → ℝ) 1 := (hnear c (mem_ball_self (by norm_num))).2.2.1
  have hinv : ∀ {x y : Fin 2 → ℝ}, x ∈ ball (0 : Fin 2 → ℝ) 1 → y ∈ ball (0 : Fin 2 → ℝ) 1 →
      j x = j y → x = y := fun hx hy h => hj.bijOn.injOn (hbB hx) (hbB hy) h
  have hjball : ∀ {x}, x ∈ ball c (1 / 4) → j x ∈ setBoundary A := fun {x} hx =>
    hjA (mem_image_of_mem j (hbB (hnear x hx).2.2.1))
  have hjαx : ∀ {x}, x ∈ ball c (1 / 4) → (j x ∈ α ↔ σ * x 1 = 1 / 2 ∧ 0 ≤ x 0) := fun {x} hx => by
    rw [← hjα]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain rfl := hinv (hhalf hy.1) (hnear x hx).2.2.1 h
      exact ⟨(hsph y hx).1.1 hy.1, hy.2⟩
    · exact fun h => mem_image_of_mem j ⟨(hsph x hx).1.2 h.1, h.2⟩
  have hjδx : ∀ {x}, x ∈ ball c (1 / 4) → (j x ∈ δ ↔ σ * x 1 = 1 / 2 ∧ x 0 ≤ 0) := fun {x} hx => by
    rw [← hjδ]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain rfl := hinv (hhalf hy.1) (hnear x hx).2.2.1 h
      exact ⟨(hsph y hx).1.1 hy.1, hy.2⟩
    · exact fun h => mem_image_of_mem j ⟨(hsph x hx).1.2 h.1, h.2⟩
  obtain ⟨q, hq, hqinv⟩ := (MarkedSphere.IsConvexUnion.of_convex (convex_plBall 2)
    (isCompact_plBall 2)).exists_inverse hj
  have hpull : ∀ {C : Set E} {ε : ℝ}, IsPreconnected C → ε ≤ 1 / 4 → C ⊆ j '' ball c ε →
      IsPreconnected (q '' C) ∧ ∀ x ∈ q '' C, x ∈ ball c ε ∧ j x ∈ C := fun {C ε} hC hε hCj => by
    have hN : C ⊆ j '' plBall 2 := hCj.trans
      (image_mono fun x hx => hbB (hnear x (ball_subset_ball hε hx)).2.2.1)
    refine ⟨hC.image q (hq.isPiecewiseAffineOn.1.mono hN), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hCj hy
    rw [hqinv.1 (hbB (hnear x (ball_subset_ball hε hx)).2.2.1)]
    exact ⟨hx, hy⟩
  have haS : j c ∈ S ∩ setBoundary A := ⟨hαS hα.left_mem, hjA (mem_image_of_mem j (hbB hcb))⟩
  have hαT : α ⊆ S ∩ setBoundary A := by
    rintro y hy
    refine ⟨hαS hy, ?_⟩
    rw [← hjα] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hjA (mem_image_of_mem j (hbB (hhalf hx.1)))
  -- the branch of the rim
  obtain ⟨εr, hεr, hray⟩ := exists_ray G c
  set ε₁ := min εr (1 / 4)
  have hε₁ : 0 < ε₁ := lt_min hεr (by norm_num)
  obtain ⟨γ, hγ, hγi, hγ0, hγS, hγev⟩ := hb.rim_isLine haS
  obtain ⟨O₁, hO₁, hcO₁, hO₁j⟩ := exists_open_chart hM hj hjA hcb (ball_mem_nhds c hε₁)
  obtain ⟨C, hC, hCne, hCsub, hCev⟩ :=
    exists_branch hα hαT hγ hγi hγ0 hγS hγev (hO₁.mem_nhds hcO₁)
  obtain ⟨hC', hCball⟩ := hpull hC (min_le_right _ _) fun y hy =>
    hO₁j ⟨(hCsub hy).2, (hCsub hy).1.1.2⟩
  have hout : ∀ x ∈ q '' C, 1 / 2 < σ * x 1 ∧ x ≠ c := fun x hx => by
    obtain ⟨hxb, hxC⟩ := hCball x hx
    have hxb' := ball_subset_ball (min_le_right _ _) hxb
    refine ⟨lt_of_not_ge fun h => (hCsub hxC).1.2 ((hjαx hxb').2 ?_),
      fun h => (hCsub hxC).1.2 (h ▸ hα.left_mem)⟩
    obtain ⟨hs, h0⟩ := hD x ((hsph x hxb').2.2 h) (hCsub hxC).1.1.1
    exact ⟨(hsph x hxb').1.1 hs, h0⟩
  obtain ⟨v, -, hv⟩ := hray _ hC' (fun x hx => ⟨hG.subset
    ⟨hbB (hnear x (ball_subset_ball (min_le_right _ _) (hCball x hx).1)).2.2.1,
      (hCsub (hCball x hx).2).1.1⟩, ball_subset_ball (min_le_left _ _) (hCball x hx).1,
      (hout x hx).2⟩) (hCne.image q)
  have hcv : ∀ (t : ℝ), σ * (c + t • v) 1 - 1 / 2 = t * (σ * v 1) := fun t => by
    simp [c]
    linear_combination (1 / 2 : ℝ) * hσ2
  have hv1 : 0 < σ * v 1 := by
    obtain ⟨x, hx⟩ := hCne.image q
    obtain ⟨t, ht, rfl⟩ := hv x hx
    by_contra h
    nlinarith [(hout _ hx).1, hcv t]
  set s := v 0 / (σ * v 1)
  have hline₁ : ∀ x ∈ q '' C, 1 / 2 < σ * x 1 ∧ x 0 = s * (σ * x 1 - 1 / 2) := fun x hx => by
    refine ⟨(hout x hx).1, ?_⟩
    obtain ⟨t, -, rfl⟩ := hv x hx
    rw [hcv, show (c + t • v) 0 = t * v 0 by simp [c], show s * (t * (σ * v 1)) = t * (s * (σ * v 1))
      by ring, div_mul_cancel₀ _ hv1.ne']
  obtain ⟨ε₂, hε₂, hε₂'⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_chart hj.isPiecewiseAffineOn.1 hcb hCev)
  have hback : ∀ {x}, x ∈ ball c (1 / 4) → j x ∈ C → x ∈ q '' C := fun {x} hx h =>
    ⟨j x, h, hqinv.1 (hbB (hnear x hx).2.2.1)⟩
  -- the whole ray near the corner is in the rim
  set g : (Fin 2 → ℝ) → ℝ := fun x => σ * x 1 - 1 / 2
  have hI : IsPreconnected (g '' (q '' C)) := hC'.image g (by fun_prop)
  obtain ⟨x₁, hx₁⟩ := hCne.image q
  have hsmall : ∀ τ, 0 < τ → ∃ x ∈ q '' C, g x < τ := fun τ hτ => by
    set ε := min (min ε₂ (1 / 4)) τ
    obtain ⟨O, hO, hcO, hOj⟩ := exists_open_chart hM hj hjA hcb
      (ball_mem_nhds c (lt_min (lt_min hε₂ (by norm_num)) hτ : 0 < ε))
    obtain ⟨C₂, -, ⟨y, hy⟩, hC₂, -⟩ :=
      exists_branch hα hαT hγ hγi hγ0 hγS hγev (hO.mem_nhds hcO)
    obtain ⟨x, hx, rfl⟩ := hOj ⟨(hC₂ hy).2, (hC₂ hy).1.1.2⟩
    have hx' := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _) : ε ≤ 1 / 4) hx
    rcases hε₂' x (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx) (hC₂ hy).1.1
      with h | h
    · exact absurd h (hC₂ hy).1.2
    · refine ⟨x, hback hx' h, ?_⟩
      rw [mem_ball, dist_pi_lt_iff (by positivity), Fin.forall_fin_two] at hx
      simp only [c, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hx
      calc g x = σ * (x 1 - σ / 2) := by simp only [g]; linear_combination (1 / 2 : ℝ) * hσ2
        _ ≤ |σ * (x 1 - σ / 2)| := le_abs_self _
        _ < τ := by rw [abs_mul, hσa, one_mul]; exact hx.2.trans_le (min_le_right _ _)
  set t₁ := g x₁
  have ht₁ : 0 < t₁ := sub_pos.2 (hout x₁ hx₁).1
  have hrayS : ∀ x ∈ ball c (1 / 4), 1 / 2 < σ * x 1 → g x ≤ t₁ →
      x 0 = s * (σ * x 1 - 1 / 2) → j x ∈ S := fun x hxb h1 ht h0 => by
    obtain ⟨z, hz, hzlt⟩ := hsmall (g x) (sub_pos.2 h1)
    obtain ⟨y, hy, hyx⟩ := hI.ordConnected.out (mem_image_of_mem g hz) (mem_image_of_mem g hx₁)
      ⟨hzlt.le, ht⟩
    have h1' : σ * y 1 = σ * x 1 := by simp only [g] at hyx; linarith
    have hyx' : y = x := funext fun i => by
      fin_cases i
      · simpa [h0, h1'] using (hline₁ y hy).2
      · calc y 1 = σ * (σ * y 1) := by rw [← mul_assoc, hσ2, one_mul]
          _ = x 1 := by rw [h1', ← mul_assoc, hσ2, one_mul]
    exact (hCsub (hCball x (hyx' ▸ hy)).2).1.1.1
  -- the sides
  obtain ⟨W, hW, hSW, hWo, hsides⟩ := hb.exists_sides
  obtain ⟨ε₃, hε₃, hε₃W⟩ := Metric.eventually_nhds_iff_ball.1
    ((hj.isPiecewiseAffineOn.1.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hcb) hbB)
      ).eventually (hW.mem_nhds (hSW haS)))
  set ε := min (min ε₂ ε₃) (min t₁ (1 / 4))
  have hε : 0 < ε := lt_min (lt_min hε₂ hε₃) (lt_min ht₁ (by norm_num))
  have hε4 : ε ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hεS : ∀ x ∈ ball c ε,
      j x ∈ S ↔ σ * x 1 = 1 / 2 ∧ 0 ≤ x 0 ∨ 1 / 2 < σ * x 1 ∧ x 0 = s * (σ * x 1 - 1 / 2) := by
    intro x hx
    have hx4 := ball_subset_ball hε4 hx
    constructor
    · intro h
      rcases hε₂' x (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx)
        ⟨h, hjball hx4⟩ with h | h
      · exact .inl ((hjαx hx4).1 h)
      · exact .inr (hline₁ x (hback hx4 h))
    · rintro (h | ⟨h1, h0⟩)
      · exact hαS ((hjαx hx4).2 h)
      · refine hrayS x hx4 h1 ?_ h0
        rw [mem_ball, dist_pi_lt_iff hε, Fin.forall_fin_two] at hx
        simp only [c, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hx
        calc g x = σ * (x 1 - σ / 2) := by simp only [g]; linear_combination (1 / 2 : ℝ) * hσ2
          _ ≤ |σ * (x 1 - σ / 2)| := le_abs_self _
          _ ≤ t₁ := by
            rw [abs_mul, hσa, one_mul]
            exact (hx.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  set V₁ : Set (Fin 2 → ℝ) := (ball c ε ∩ {x | σ * x 1 < 1 / 2}) ∪
    (ball c ε ∩ {x | x 0 < s * (σ * x 1 - 1 / 2)})
  set V₂ : Set (Fin 2 → ℝ) :=
    ball c ε ∩ {x | 1 / 2 < σ * x 1 ∧ s * (σ * x 1 - 1 / 2) < x 0}
  have hV₁ : IsPreconnected V₁ := by
    have hcv₁ : Convex ℝ (ball c ε ∩ {x : Fin 2 → ℝ | σ * x 1 < 1 / 2}) :=
      (convex_ball c ε).inter (convex_halfSpace_lt
        (f := fun x : Fin 2 → ℝ => σ * x 1) (IsLinearMap.mk (fun x y => mul_add σ _ _)
          fun a x => by simp; ring) _)
    have hcv₂ : Convex ℝ (ball c ε ∩ {x : Fin 2 → ℝ | x 0 < s * (σ * x 1 - 1 / 2)}) := by
      refine (convex_ball c ε).inter ?_
      have he : {x : Fin 2 → ℝ | x 0 < s * (σ * x 1 - 1 / 2)} =
          {x : Fin 2 → ℝ | x 0 - s * σ * x 1 < -(s / 2)} := by
        ext x
        simp only [mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [he]
      exact convex_halfSpace_lt (IsLinearMap.mk (fun x y => by simp; ring)
        fun a x => by simp; ring) _
    refine hcv₁.isPreconnected.union' ?_ hcv₂.isPreconnected
    set η := ε / (2 * (1 + |s|))
    have hη : 0 < η := by positivity
    refine ⟨c + ![-((1 + |s|) * η), -(σ * η)], ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [mem_ball, dist_self_add_left, pi_norm_lt_iff hε, Fin.forall_fin_two]
      have h2 : (1 + |s|) * η = ε / 2 := by simp only [η]; field_simp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_neg, abs_mul, hσa,
        one_mul]
      rw [abs_of_pos hη, abs_of_pos (by positivity : 0 < 1 + |s|), h2]
      constructor <;> nlinarith [mul_nonneg (abs_nonneg s) hη.le]
    · show σ * _ < 1 / 2
      simp [c]
      nlinarith [hσ2]
    · rw [mem_ball, dist_self_add_left, pi_norm_lt_iff hε, Fin.forall_fin_two]
      have h2 : (1 + |s|) * η = ε / 2 := by simp only [η]; field_simp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_neg, abs_mul, hσa,
        one_mul]
      rw [abs_of_pos hη, abs_of_pos (by positivity : 0 < 1 + |s|), h2]
      constructor <;> nlinarith [mul_nonneg (abs_nonneg s) hη.le]
    · show (c + ![-((1 + |s|) * η), -(σ * η)]) 0 <
        s * (σ * (c + ![-((1 + |s|) * η), -(σ * η)]) 1 - 1 / 2)
      have h3 : σ * (σ / 2 + -(σ * η)) - 1 / 2 = -η := by linear_combination (1 / 2 - η) * hσ2
      simp only [c, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
      rw [h3]
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self s) hη.le]
  have hV₂ : IsPreconnected V₂ := by
    refine ((convex_ball c ε).inter ?_).isPreconnected
    have he : {x : Fin 2 → ℝ | 1 / 2 < σ * x 1 ∧ s * (σ * x 1 - 1 / 2) < x 0} =
        {x : Fin 2 → ℝ | -(σ * x 1) < -(1 / 2)} ∩ {x : Fin 2 → ℝ | s * σ * x 1 - x 0 < s / 2} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, neg_lt_neg_iff, and_congr_right_iff]
      intro _
      constructor <;> intro h <;> linarith
    rw [he]
    exact (convex_halfSpace_lt (IsLinearMap.mk (fun x y => by simp; ring)
        fun a x => by simp; ring) _).inter
      (convex_halfSpace_lt (IsLinearMap.mk (fun x y => by simp; ring)
        fun a x => by simp; ring) _)
  have hV₁b : V₁ ⊆ ball c ε := union_subset inter_subset_left inter_subset_left
  have hjV : ∀ {V : Set (Fin 2 → ℝ)}, V ⊆ ball c ε → (∀ x ∈ V, j x ∉ S) →
      IsPreconnected V → IsPreconnected (j '' V) ∧ j '' V ⊆ (W \ S) ∩ setBoundary A := by
    intro V hVb hVS hV
    refine ⟨hV.image j (hj.isPiecewiseAffineOn.1.mono fun x hx =>
      hbB (hnear x (ball_subset_ball hε4 (hVb hx))).2.2.1), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨hε₃W x (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) (hVb hx)),
      hVS x hx⟩, hjball (ball_subset_ball hε4 (hVb hx))⟩
  have hV₁S : ∀ x ∈ V₁, j x ∉ S := fun x hx h => by
    rcases (hεS x (hV₁b hx)).1 h with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases hx with ⟨-, hx⟩ | ⟨-, hx⟩ <;>
      simp only [mem_ofPred_eq] at hx <;>
      first | linarith | (rw [e, sub_self, mul_zero] at hx; linarith)
  have hV₂S : ∀ x ∈ V₂, j x ∉ S := fun x ⟨hxb, h1, h0⟩ h => by
    rcases (hεS x hxb).1 h with ⟨e, -⟩ | ⟨-, e⟩ <;> linarith
  have hcover : ∀ x ∈ ball c ε, j x ∉ S → x ∈ V₁ ∪ V₂ := fun x hx hS => by
    have hn := mt (hεS x hx).2 hS
    push Not at hn
    rcases lt_trichotomy (σ * x 1) (1 / 2) with h | h | h
    · exact .inl (.inl ⟨hx, h⟩)
    · exact .inl (.inr ⟨hx, show x 0 < s * (σ * x 1 - 1 / 2) by
        rw [h, sub_self, mul_zero]; exact hn.1 h⟩)
    · rcases lt_or_gt_of_ne (hn.2 h) with h' | h'
      · exact .inl (.inr ⟨hx, h'⟩)
      · exact .inr ⟨hx, h, h'⟩
  obtain ⟨hp₁, hW₁⟩ := hjV hV₁b hV₁S hV₁
  obtain ⟨hp₂, hW₂⟩ := hjV inter_subset_left hV₂S hV₂
  obtain ⟨O, hO, hcO, hOj⟩ := exists_open_chart hM hj hjA hcb (ball_mem_nhds c hε)
  have hside := (hb.transverse_of_sides hWo hp₁ hp₂ hW₁ hW₂ (hsides _ haS) hO hcO
    fun y ⟨hy, hyS⟩ => by
      obtain ⟨x, hx, rfl⟩ := hOj hy
      exact (hcover x hx hyS).imp (mem_image_of_mem j) (mem_image_of_mem j)).2
  -- the branch of the graph
  set F := (Q ∩ S) \ {j c}
  have hF : IsClosed F := (hQS.1.sdiff).isClosed
  obtain ⟨γ', hγ', hγ'i, hγ'0, hγ'Q, hγ'ev⟩ := hline
  obtain ⟨C', hC₁, -, hC'sub, hC'ev⟩ := exists_branch hδ hδQ hγ' hγ'i hγ'0 hγ'Q hγ'ev
    ((hO.inter hF.isOpen_compl).mem_nhds ⟨hcO, fun h => h.2 rfl⟩)
  obtain ⟨hC'p, hC'ball⟩ := hpull hC₁ hε4 fun y hy =>
    hOj ⟨(hC'sub hy).2.1, hQA (hC'sub hy).1.1⟩
  have hC'V : q '' C' ⊆ V₁ ∪ V₂ := fun x hx => by
    obtain ⟨hxb, hxC⟩ := hC'ball x hx
    refine hcover x hxb fun h => (hC'sub hxC).2.2 ⟨⟨(hC'sub hxC).1.1, h⟩, fun e => ?_⟩
    exact (hC'sub hxC).1.2 (mem_singleton_iff.1 e ▸ hδ.left_mem)
  obtain ⟨ε₄, hε₄, hε₄'⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_chart hj.isPiecewiseAffineOn.1 hcb hC'ev)
  have hin : q '' C' ⊆ V₂ := by
    have hg : Continuous fun x : Fin 2 → ℝ => σ * x 1 := by fun_prop
    have ho₁ : IsOpen V₁ := (isOpen_ball.inter (isOpen_lt hg continuous_const)).union
      (isOpen_ball.inter (isOpen_lt (continuous_apply 0) (by fun_prop)))
    have ho₂ : IsOpen V₂ := by
      refine isOpen_ball.inter ?_
      rw [ofPred_and]
      exact (isOpen_lt continuous_const hg).inter (isOpen_lt (by fun_prop) (continuous_apply 0))
    have hdisj : Disjoint V₁ V₂ := disjoint_left.2 fun x h₁ ⟨_, h, h'⟩ => by
      rcases h₁ with ⟨-, h₁⟩ | ⟨-, h₁⟩ <;> simp only [mem_ofPred_eq] at h₁ <;> linarith
    rcases hC'p.subset_or_subset ho₁ ho₂ hdisj hC'V with h | h
    swap
    · exact h
    exfalso
    obtain ⟨O', hO', hcO', hO'j⟩ :=
      exists_open_chart hM hj hjA hcb (ball_mem_nhds c (lt_min hε hε₄ : 0 < min ε ε₄))
    have hV : ∀ y ∈ O' ∩ Q, y ≠ j c → y ∈ j '' V₁ := fun y ⟨hyO, hyQ⟩ hne => by
      obtain ⟨x, hx, rfl⟩ := hO'j ⟨hyO, hQA hyQ⟩
      have hx' := ball_subset_ball (min_le_left _ _) hx
      have hx4 := ball_subset_ball hε4 hx'
      refine mem_image_of_mem j ?_
      rcases hε₄' x (ball_subset_ball (min_le_right _ _) hx) hyQ with h' | h'
      · obtain ⟨h1, h0⟩ := (hjδx hx4).1 h'
        refine .inr ⟨hx', show x 0 < s * (σ * x 1 - 1 / 2) from ?_⟩
        rw [h1, sub_self, mul_zero]
        refine lt_of_le_of_ne h0 fun h0' => hne (congrArg j (funext fun i => ?_))
        fin_cases i
        · simpa [c] using h0'
        · simp [c]; linear_combination σ * h1 - x 1 * hσ2
      · exact h ⟨j x, h', hqinv.1 (hbB (hnear x hx4).2.2.1)⟩
    obtain ⟨y, hyO, hyQ, hyH, hyS⟩ := mem_closure_iff.1 (hQS.2 _ ⟨hδQ hδ.left_mem, haS.1⟩).1 O' hO' hcO'
    obtain ⟨z, hzO, hzQ, hzH⟩ := mem_closure_iff.1 (hQS.2 _ ⟨hδQ hδ.left_mem, haS.1⟩).2 O' hO' hcO'
    have hy := hV y ⟨hyO, hyQ⟩ fun e => hyS (e ▸ haS.1)
    have hz := hV z ⟨hzO, hzQ⟩ fun e => hzH (hb.surface_subset (e ▸ haS.1))
    rcases hside with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact hzH (h₁ hz)
    · exact disjoint_left.1 h₁ hy hyH
  refine ⟨s, min ε ε₄, lt_min hε hε₄, (min_le_left _ _).trans hε4,
    fun x hx => ⟨hεS x (ball_subset_ball (min_le_left _ _) hx), fun hxQ => ?_⟩⟩
  have hx4 := ball_subset_ball hε4 (ball_subset_ball (min_le_left _ _) hx)
  rcases hε₄' x (ball_subset_ball (min_le_right _ _) hx) hxQ with h | h
  · exact .inl ((hjδx hx4).1 h)
  · exact .inr (hin ⟨j x, h, hqinv.1 (hbB (hnear x hx4).2.2.1)⟩).2

end Manifold3.Hyperbolisation
