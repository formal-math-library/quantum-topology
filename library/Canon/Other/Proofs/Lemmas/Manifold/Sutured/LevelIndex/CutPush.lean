import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutCurves
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Pushing curves past the carried chords

A free chord is slid across its disc of the sheet to the seam segment and then off the seam along
the collar, with the two pieces of the collar on the level that end in it. The sutures of the
pattern are met by the new path nowhere, so each carried chord saves two crossings; nothing is
moved on or to the filled sutures.

## Main results

* `Canon.Sutured.IsCutLevel.minCrossing_add_le`
-/

noncomputable section

open Set Metric Function Topology
open scoped Real unitInterval

namespace Canon.Sutured

/-- A map into a subset, continuous where the given one is and takes values there. -/
theorem exists_lift_subtype {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {s : Set X} {B : Set Y} (hc : ContinuousOn f s) (hm : MapsTo f s B) {y : Y} (hy : y ∈ B) :
    ∃ f' : X → B, ContinuousOn f' s ∧ ∀ x ∈ s, (f' x : Y) = f x := by
  classical
  let f' : X → B := fun x => if h : f x ∈ B then ⟨f x, h⟩ else ⟨y, hy⟩
  have he : ∀ x ∈ s, (f' x : Y) = f x := fun x hx => by simp [f', hm hx]
  exact ⟨f', IsInducing.subtypeVal.continuousOn_iff.2 (hc.congr he), he⟩

namespace IsCutLevel

variable {N : Type*} [TopologicalSpace N] {p : Pattern N} {q : Bool → Pattern N} {L : Set N}
  {b : Bool} {c γ : Set N} {g : N × ℝ → N}

/-- A disc in the sheets has none of its inner points on the old edge. -/
theorem notMem_edge_of_mem_ball (h : IsCutLevel p q L) {f : ℂ → N} (hf : IsDiscMap f)
    (hm : MapsTo f (closedBall 0 1) (sheet q)) {z : ℂ} (hz : ‖z‖ < 1) : f z ∉ p.edge := fun he => by
  have hzs : f z ∈ seam p q := ⟨he, hm (mem_closedBall_zero_iff.2 hz.le)⟩
  obtain ⟨g, hgc, -, hg⟩ := h.collar false
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
  obtain ⟨f', hf'c, hf'⟩ := exists_lift_subtype (hf.continuousOn.mono ball_subset_closedBall)
    (fun w hw => h.sheet_subset_edge false (hm (ball_subset_closedBall hw)))
    (h.sheet_subset_edge false hzs.2)
  have hopen : IsOpen (f' '' ball 0 1) :=
    isOpen_image_of_planeCharts hasPlaneCharts_plane (h.hasPlaneCharts_edge false) isOpen_ball
      hf'c fun u hu v hv e => hf.injOn (ball_subset_closedBall hu) (ball_subset_closedBall hv) (by
        rw [← hf' u hu, ← hf' v hv, e])
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 hopen
  have hzO : f z ∈ O := by
    have : f' z ∈ (Subtype.val ⁻¹' O : Set ↥(q false).edge) := hOe ▸ mem_image_of_mem f' hzb
    rwa [mem_preimage, hf' z hzb] at this
  have hpath : ContinuousOn (fun t : ℝ => g (f z, t)) (Icc 0 1) :=
    hgc.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hzs, ht⟩
  obtain ⟨V, hV, hVe⟩ := (continuousOn_iff'.1 hpath) O hO
  have h0V : (0 : ℝ) ∈ V := by
    have : (0 : ℝ) ∈ (fun t : ℝ => g (f z, t)) ⁻¹' O ∩ Icc 0 1 :=
      ⟨show g (f z, 0) ∈ O by rw [(hg _ hzs).1]; exact hzO, by simp⟩
    exact (hVe ▸ this : (0 : ℝ) ∈ V ∩ Icc 0 1).1
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 h0V
  set t := min (ε / 2) 1
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩
  have htV : t ∈ V ∩ Icc (0 : ℝ) 1 := ⟨hεV (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht.1]
    exact (min_le_left _ _).trans_lt (by linarith)), ht.1.le, ht.2⟩
  have htO : g (f z, t) ∈ O := (hVe.symm ▸ htV : t ∈ (fun t : ℝ => g (f z, t)) ⁻¹' O ∩ Icc 0 1).1
  obtain ⟨-, hgt⟩ := hg _ hzs
  obtain ⟨hgt1, hgt2, -⟩ := hgt t ht
  have hgedge : g (f z, t) ∈ (q false).edge := by
    rw [h.edge_eq]
    exact Or.inl hgt1
  obtain ⟨w, hw, hwe⟩ : (⟨_, hgedge⟩ : ↥(q false).edge) ∈ f' '' ball 0 1 := hOe ▸ htO
  have hwe' : f w = g (f z, t) := (hf' w hw).symm.trans (congrArg Subtype.val hwe)
  exact hgt2 (hwe' ▸ sheet_subset_side _ (hm (ball_subset_closedBall hw)))

/-- A carried chord, continued along the collar by the level, moves off the sutures with its two
ends fixed. -/
theorem exists_push (h : IsCutLevel p q L) (hc : c ∈ (q b).curves L)
    (hγ : γ ∈ carriedChords p q L b c)
    (hgc : ContinuousOn g (seam p q ×ˢ Icc 0 1)) (hgi : InjOn g (seam p q ×ˢ Icc 0 1))
    (hg : ∀ x ∈ seam p q, g (x, 0) = x ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      g (x, t) ∈ p.edge ∩ (q b).side ∧ g (x, t) ∉ (q !b).side ∧ g (x, t) ∉ p.filled ∧
      (g (x, t) ∈ p.sutures ↔ x ∈ p.sutures) ∧ (g (x, t) ∈ L ↔ x ∈ L)) :
    ∃ K : ℝ × ℝ → N, ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1) ∧
      InjOn (fun u => K (0, u)) (Icc 0 1) ∧ (∀ u ∈ Icc (0 : ℝ) 1, K (0, u) ∈ c) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, K (s, 0) = K (0, 0) ∧ K (s, 1) = K (0, 1)) ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, K w ∈ (q b).edge ∧ K w ∉ (q b).filled) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, K (1, u) ∉ (q b).sutures) ∧
      γ ⊆ (fun u => K (0, u)) '' Icc 0 1 ∧
      (∀ u ∈ Icc (0 : ℝ) 1, K (0, u) ∈ γ ∨
        ∃ x ∈ γ ∩ p.edge, ∃ t ∈ Ioc (0 : ℝ) 1, K (0, u) = g (x, t)) ∧
      2 ≤ (γ ∩ (q b).sutures).encard := by
  classical
  obtain ⟨⟨hγs, f, hf, hfm, hup, hlo⟩, hγc, y, hyγ, hyS⟩ := hγ
  obtain ⟨x₀, hx₀, rfl⟩ := hγs
  set γ := connectedComponentIn (sheet q ∩ L) x₀
  have hγsub : γ ⊆ sheet q ∩ L := connectedComponentIn_subset _ _
  -- the parameters
  let v : ℝ → ℝ := fun u => max 0 (min 1 (3 * u - 1))
  let τ : ℝ → ℝ := fun u => max (max (1 - 3 * u) (3 * u - 2)) 0
  let z : ℝ → ℝ → ℂ := fun k u => ⟨Real.cos (π * v u), k * Real.sin (π * v u)⟩
  have hv : ∀ u, v u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hτ : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨le_max_right _ _, max_le (max_le (by linarith [hu.1]) (by linarith [hu.2])) zero_le_one⟩
  have hsin : ∀ u, 0 ≤ Real.sin (π * v u) := fun u =>
    Real.sin_nonneg_of_mem_Icc ⟨mul_nonneg Real.pi_pos.le (hv u).1, by
      nlinarith [(hv u).2, Real.pi_pos]⟩
  have hnorm : ∀ k u, ‖z k u‖ ^ 2 = 1 - (1 - k ^ 2) * Real.sin (π * v u) ^ 2 := fun k u => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linear_combination Real.sin_sq_add_cos_sq (π * v u)
  have hzball : ∀ k ∈ Icc (-1 : ℝ) 1, ∀ u, z k u ∈ closedBall (0 : ℂ) 1 := fun k hk u => by
    rw [mem_closedBall_zero_iff]
    nlinarith [hnorm k u, norm_nonneg (z k u),
      mul_nonneg (show (0 : ℝ) ≤ 1 - k ^ 2 by nlinarith [hk.1, hk.2])
        (sq_nonneg (Real.sin (π * v u)))]
  have hz1 : ∀ k, k ^ 2 = 1 → ∀ u, ‖z k u‖ = 1 := fun k hk u => by
    nlinarith [hnorm k u, norm_nonneg (z k u)]
  have hzc : Continuous fun w : ℝ × ℝ => z w.1 w.2 := by
    have : (fun w : ℝ × ℝ => z w.1 w.2) = fun w => Complex.equivRealProdCLM.symm
        (Real.cos (π * v w.2), w.1 * Real.sin (π * v w.2)) := by
      funext w
      exact Complex.ext (by simp [z]) (by simp [z])
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  -- the segment
  let S : ℝ → N := fun u => f (z (-1) u)
  have hSmem : ∀ u, z (-1) u ∈ {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} := fun u =>
    ⟨hz1 _ (by norm_num) u, show -1 * Real.sin (π * v u) ≤ 0 by linarith [hsin u]⟩
  have hS : ∀ u, S u ∈ seam p q \ (p.sutures ∪ (q false).filled ∪ (q true).filled) := fun u =>
    hlo (hSmem u)
  have hmid : ∀ u, τ u = 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3 := fun u hu => by
    have h1 := (le_max_left (1 - 3 * u) (3 * u - 2)).trans (le_max_left _ (0 : ℝ))
    have h2 := (le_max_right (1 - 3 * u) (3 * u - 2)).trans (le_max_left _ (0 : ℝ))
    simp only [τ] at hu
    constructor <;> linarith
  have hτmid : ∀ u ∈ Icc (1 / 3 : ℝ) (2 / 3), τ u = 0 := fun u hu =>
    max_eq_right (max_le (by linarith [hu.1]) (by linarith [hu.2]))
  have hvlo : ∀ u ≤ (1 / 3 : ℝ), v u = 0 := fun u hu =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hvhi : ∀ u, (2 / 3 : ℝ) ≤ u → v u = 1 := fun u hu => by
    simp only [v]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hend : ∀ k u, u ≤ 1 / 3 ∨ 2 / 3 ≤ u → z k u = z (-1) u := fun k u hu => by
    rcases hu with hu | hu
    · simp [z, hvlo u hu]
    · simp [z, hvhi u hu]
  let G : ℝ → ℝ → N := fun u t => g (S u, t)
  have hG0 : ∀ u, G u 0 = S u := fun u => (hg _ (hS u).1).1
  let K : ℝ × ℝ → N := fun w =>
    if w.1 ≤ 1 / 2 then (if w.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) then f (z (1 - 4 * w.1) w.2)
      else G w.2 (τ w.2)) else G w.2 (max (τ w.2) (2 * w.1 - 1))
  -- the points passed
  have hnf : ∀ x, x ∈ seam p q \ (p.sutures ∪ (q false).filled ∪ (q true).filled) →
      x ∉ (q b).filled := fun x hx hF => hx.2 (by
    cases b
    exacts [Or.inl (Or.inr hF), Or.inr hF])
  have hGmem : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, G u t ∈ (q b).edge ∧ G u t ∉ (q b).filled ∧
      (0 < t → G u t ∉ (q b).sutures ∧ G u t ∉ (q !b).side) := fun u t ht => by
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [hG0]
      exact ⟨h.sheet_subset_edge b (hS u).1.2, hnf _ (hS u), fun h' => absurd h' (lt_irrefl 0)⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := (hg _ (hS u).1).2 t ⟨h0, ht.2⟩
      refine ⟨by rw [h.edge_eq]; exact Or.inl h1, fun hF => h3 ((h.filled_iff b _ h1 h2).1 hF),
        fun _ => ⟨fun hs => ?_, h2⟩⟩
      exact (hS u).2 (Or.inl (Or.inl (h4.1 ((h.sutures_iff b _ h1 h2).1 hs))))
  have hγoff : ∀ w : ℂ, ‖w‖ ≤ 1 → f w ∈ p.edge → ‖w‖ = 1 := fun w hw he =>
    hw.eq_or_lt.resolve_right fun hlt => h.notMem_edge_of_mem_ball hf hfm hlt he
  have hupmem : ∀ u, f (z 1 u) ∈ γ := fun u =>
    hup ▸ mem_image_of_mem f ⟨hz1 1 (by norm_num) u,
      show 0 ≤ 1 * Real.sin (π * v u) by linarith [hsin u]⟩
  have hupedge : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.im → f w ∉ p.edge := fun w hw hwi he => by
    obtain ⟨u₁, hu₁, hw₁⟩ : ∃ u₁ : ℂ, u₁ ∈ ({1, -1} : Set ℂ) ∧ f w = f u₁ := by
      rcases h.sheet_arc_or_circle x₀ hx₀ with ⟨δ, -, hδ, hδe⟩ | ⟨δ, -, -, hδ, hδe⟩
      · obtain ⟨t, ht⟩ : f w ∈ range δ :=
          hδ.symm.subset (hup.subset (mem_image_of_mem f ⟨hw, hwi.le⟩))
        exact absurd (ht ▸ he) (hδe t)
      · have key : ∀ u : ℂ, ‖u‖ = 1 → 0 ≤ u.im → f u ∈ p.edge → f u = δ 0 ∨ f u = δ 1 := by
          intro u hu hui hue
          obtain ⟨t, ht, hte⟩ : f u ∈ δ '' Icc 0 1 :=
            hδ.symm.subset (hup.subset (mem_image_of_mem f ⟨hu, hui⟩))
          rw [← hte] at hue ⊢
          rcases (hδe t ht).1 hue with rfl | rfl
          exacts [Or.inl rfl, Or.inr rfl]
        have h1 := key 1 (by simp) (by simp) (hlo (x := (1 : ℂ)) ⟨by simp, by simp⟩).1.1
        have h2 := key (-1) (by simp) (by simp) (hlo (x := (-1 : ℂ)) ⟨by simp, by simp⟩).1.1
        have h12 : f 1 ≠ f (-1) := fun e => by
          have := hf.injOn (by simp) (by simp) e
          norm_num at this
        rcases key w hw hwi.le he with e | e <;> rcases h1 with e1 | e1 <;>
          rcases h2 with e2 | e2
        all_goals first
          | exact ⟨1, Or.inl rfl, e.trans e1.symm⟩
          | exact ⟨-1, Or.inr rfl, e.trans e2.symm⟩
          | exact absurd (e1.trans e2.symm) h12
    have := hf.injOn (mem_closedBall_zero_iff.2 hw.le)
      (by rcases hu₁ with rfl | rfl <;> simp) hw₁
    subst this
    rcases hu₁ with rfl | rfl <;> simp at hwi
  have hfmem : ∀ k ∈ Icc (-1 : ℝ) 1, ∀ u, f (z k u) ∈ (q b).edge ∧ f (z k u) ∉ (q b).filled :=
    fun k hk u => by
    refine ⟨h.sheet_subset_edge b (hfm (hzball k hk u)), fun hF => ?_⟩
    have he : f (z k u) ∈ p.edge := (h.sutures_subset b (h.filled_subset b hF)).1
    have h1 := hγoff _ (mem_closedBall_zero_iff.1 (hzball k hk u)) he
    rcases le_or_gt (z k u).im 0 with hi | hi
    · exact hnf _ (hlo ⟨h1, hi⟩) hF
    · exact hupedge _ h1 hi he
  have hK : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      K w ∈ (q b).edge ∧ K w ∉ (q b).filled := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    dsimp only [K]
    split_ifs with h1 h2
    · exact hfmem _ ⟨by linarith, by linarith [hs.1]⟩ u
    · exact ⟨(hGmem u _ (hτ u hu)).1, (hGmem u _ (hτ u hu)).2.1⟩
    · have ht : max (τ u) (2 * s - 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨(hτ u hu).1.trans (le_max_left _ _), max_le (hτ u hu).2 (by linarith [hs.2])⟩
      exact ⟨(hGmem u _ ht).1, (hGmem u _ ht).2.1⟩
  have hK0 : ∀ u, K (0, u) = if u ∈ Icc (1 / 3 : ℝ) (2 / 3) then f (z 1 u) else G u (τ u) :=
    fun u => by simp [K]
  have hout : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Icc (1 / 3 : ℝ) (2 / 3) →
      0 < τ u ∧ (u ≤ 1 / 3 ∨ 2 / 3 ≤ u) := fun u hu hn => by
    refine ⟨(hτ u hu).1.lt_of_ne fun e => hn (hmid u e.symm), ?_⟩
    by_contra! hh
    exact hn ⟨hh.1.le, hh.2.le⟩
  have hK0L : ∀ u ∈ Icc (0 : ℝ) 1, K (0, u) ∈ γ ∨
      ∃ x ∈ γ ∩ p.edge, ∃ t ∈ Ioc (0 : ℝ) 1, K (0, u) = g (x, t) := fun u hu => by
    rw [hK0]
    split_ifs with h1
    · exact Or.inl (hupmem u)
    · obtain ⟨h0, h2⟩ := hout u hu h1
      refine Or.inr ⟨S u, ⟨?_, (hS u).1.1⟩, τ u, ⟨h0, (hτ u hu).2⟩, rfl⟩
      show f (z (-1) u) ∈ γ
      rw [← hend 1 u h2]
      exact hupmem u
  have hsq : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (S w.2, τ w.2) ∈ seam p q ×ˢ Icc (0 : ℝ) 1 :=
    fun w hw => ⟨(hS w.2).1, hτ w.2 hw.2⟩
  have hKc : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1) := by
    have hbox : IsClosed (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isClosed_Icc.prod isClosed_Icc
    have hSc : Continuous fun w : ℝ × ℝ => S w.2 :=
      hf.continuousOn.comp_continuous (hzc.comp (continuous_const.prodMk continuous_snd))
        fun w => mem_closedBall_zero_iff.2 (hSmem w.2).1.le
    have hτc : Continuous fun w : ℝ × ℝ => τ w.2 := by fun_prop
    let A₁ : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ∩ {w | w.1 ≤ 1 / 2} ∩
      {w | w.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)}
    let A₂ : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ∩ {w | w.1 ≤ 1 / 2} ∩
      {w | w.2 ≤ 1 / 3 ∨ 2 / 3 ≤ w.2}
    let A₃ : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ∩ {w | 1 / 2 ≤ w.1}
    have h1c : IsClosed A₁ := (hbox.inter (isClosed_le continuous_fst continuous_const)).inter
      (isClosed_Icc.preimage continuous_snd)
    have h2c : IsClosed A₂ := (hbox.inter (isClosed_le continuous_fst continuous_const)).inter
      ((isClosed_le continuous_snd continuous_const).union
        (isClosed_le continuous_const continuous_snd))
    have h3c : IsClosed A₃ := hbox.inter (isClosed_le continuous_const continuous_fst)
    have hcov : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ A₁ ∪ A₂ ∪ A₃ := fun w hw => by
      rcases le_total w.1 (1 / 2) with h1 | h1
      · by_cases h2 : w.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)
        · exact Or.inl (Or.inl ⟨⟨hw, h1⟩, h2⟩)
        · exact Or.inl (Or.inr ⟨⟨hw, h1⟩, (hout w.2 hw.2 h2).2⟩)
      · exact Or.inr ⟨hw, h1⟩
    refine ((ContinuousOn.union_of_isClosed ?_ ?_ h1c h2c).union_of_isClosed ?_
      (h1c.union h2c) h3c).mono hcov
    · refine (hf.continuousOn.comp (hzc.comp
        ((by fun_prop : Continuous fun w : ℝ × ℝ => 1 - 4 * w.1).prodMk
          continuous_snd)).continuousOn fun w hw => hzball _ ⟨?_, ?_⟩ _).congr fun w hw => ?_
      · show (-1 : ℝ) ≤ 1 - 4 * w.1
        have h' : w.1 ≤ 1 / 2 := hw.1.2
        linarith
      · show 1 - 4 * w.1 ≤ (1 : ℝ)
        linarith [hw.1.1.1.1]
      · exact (if_pos hw.1.2).trans (if_pos hw.2)
    · refine (hgc.comp (hSc.prodMk hτc).continuousOn fun w hw => hsq w hw.1.1).congr
        fun w hw => ?_
      refine (if_pos hw.1.2).trans ?_
      split_ifs with h2
      · show f (z _ w.2) = G w.2 (τ w.2)
        rw [hτmid _ h2, hG0, hend _ _ hw.2]
      · rfl
    · refine (hgc.comp (hSc.prodMk (hτc.max
        (by fun_prop : Continuous fun w : ℝ × ℝ => 2 * w.1 - 1))).continuousOn fun w hw =>
          ⟨(hS w.2).1, (hτ _ hw.1.2).1.trans (le_max_left _ _),
            max_le (hτ _ hw.1.2).2 (by linarith [hw.1.1.2])⟩).congr fun w hw => ?_
      by_cases h1 : w.1 ≤ 1 / 2
      · have e : w.1 = 1 / 2 := le_antisymm h1 hw.2
        refine (if_pos h1).trans ?_
        show _ = g (S w.2, max (τ w.2) (2 * w.1 - 1))
        rw [e, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, max_eq_left (hτ _ hw.1.2).1]
        split_ifs with h2
        · show _ = G w.2 (τ w.2)
          rw [hτmid _ h2, hG0]
          norm_num [S]
        · rfl
      · exact if_neg h1
  have hKi : InjOn (fun u => K (0, u)) (Icc 0 1) := by
    intro u hu u' hu' e
    simp only [hK0] at e
    have hvinj : ∀ {k k' : ℝ}, z k u = z k' u' → v u = v u' := fun {k k'} h' => by
      have h2 := Real.injOn_cos ⟨mul_nonneg Real.pi_pos.le (hv u).1, by
          nlinarith [(hv u).2, Real.pi_pos]⟩
        ⟨mul_nonneg Real.pi_pos.le (hv u').1, by nlinarith [(hv u').2, Real.pi_pos]⟩
        (show Real.cos (π * v u) = Real.cos (π * v u') by simpa [z] using congrArg Complex.re h')
      exact mul_left_cancel₀ Real.pi_ne_zero h2
    have hmixed : ∀ u u', u' ∈ Icc (0 : ℝ) 1 → u' ∉ Icc (1 / 3 : ℝ) (2 / 3) →
        f (z 1 u) ≠ G u' (τ u') := fun u u' hu' hn he =>
      ((hGmem u' _ (hτ u' hu')).2.2 (hout u' hu' hn).1).2
        (he ▸ sheet_subset_side _ (hγsub (hupmem u)).1)
    by_cases h1 : u ∈ Icc (1 / 3 : ℝ) (2 / 3) <;> by_cases h2 : u' ∈ Icc (1 / 3 : ℝ) (2 / 3)
    · rw [if_pos h1, if_pos h2] at e
      have := hvinj (hf.injOn (hzball 1 (by simp) u) (hzball 1 (by simp) u') e)
      simp only [v] at this
      rw [min_eq_right (by linarith [h1.2]), max_eq_right (by linarith [h1.1]),
        min_eq_right (by linarith [h2.2]), max_eq_right (by linarith [h2.1])] at this
      linarith
    · rw [if_pos h1, if_neg h2] at e
      exact absurd e (hmixed u u' hu' h2)
    · rw [if_neg h1, if_pos h2] at e
      exact absurd e.symm (hmixed u' u hu h1)
    · rw [if_neg h1, if_neg h2] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hgi (hsq (0, u) ⟨by simp, hu⟩) (hsq (0, u') ⟨by simp, hu'⟩) e)
      have hvv := hvinj (hf.injOn (hzball _ (by simp) u) (hzball _ (by simp) u') e1)
      simp only [τ] at e2
      rcases (hout u hu h1).2 with ha | ha <;> rcases (hout u' hu' h2).2 with hb | hb
      · rw [max_eq_left (by linarith : 3 * u - 2 ≤ 1 - 3 * u),
          max_eq_left (by linarith : 3 * u' - 2 ≤ 1 - 3 * u'), max_eq_left (by linarith),
          max_eq_left (by linarith)] at e2
        linarith
      · rw [hvlo u ha, hvhi u' hb] at hvv
        norm_num at hvv
      · rw [hvhi u ha, hvlo u' hb] at hvv
        norm_num at hvv
      · rw [max_eq_right (by linarith : 1 - 3 * u ≤ 3 * u - 2),
          max_eq_right (by linarith : 1 - 3 * u' ≤ 3 * u' - 2), max_eq_left (by linarith),
          max_eq_left (by linarith)] at e2
        linarith
  have hcover : γ ⊆ (fun u => K (0, u)) '' Icc 0 1 := by
    intro x hx
    rw [← hup] at hx
    obtain ⟨w, ⟨hw, hwi⟩, rfl⟩ := hx
    have hre : |w.re| ≤ 1 := hw ▸ Complex.abs_re_le_norm w
    set a := Real.arccos w.re / π
    have ha : a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩
    refine ⟨(1 + a) / 3, ⟨by linarith [ha.1], by linarith [ha.2]⟩, ?_⟩
    show K (0, _) = _
    rw [hK0, if_pos ⟨by linarith [ha.1], by linarith [ha.2]⟩]
    congr 1
    have hva : v ((1 + a) / 3) = a := by
      simp only [v]
      rw [show 3 * ((1 + a) / 3) - 1 = a by ring, min_eq_right ha.2, max_eq_right ha.1]
    have hcos : Real.cos (π * a) = w.re := by
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos (abs_le.1 hre).1 (abs_le.1 hre).2]
    refine Complex.ext (by simp [z, hva, hcos]) ?_
    show 1 * Real.sin (π * v _) = w.im
    rw [hva, mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arccos, one_mul]
    have hn : w.re * w.re + w.im * w.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
    rw [show 1 - w.re ^ 2 = w.im ^ 2 by nlinarith, Real.sqrt_sq hwi]
  have hK0c : ∀ u ∈ Icc (0 : ℝ) 1, K (0, u) ∈ c := by
    have hpre : IsPreconnected ((fun u => K (0, u)) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (hKc.comp (continuousOn_const.prodMk continuousOn_id)
        fun u hu => ⟨⟨le_rfl, zero_le_one⟩, hu⟩)
    obtain ⟨a, -, rfl⟩ := hc
    intro u hu
    have hxγ : x₀ ∈ γ := mem_connectedComponentIn hx₀
    rw [connectedComponentIn_eq (hγc hxγ)]
    refine hpre.subset_connectedComponentIn (hcover hxγ) ?_ (mem_image_of_mem _ hu)
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨(hK (0, u) ⟨by simp, hu⟩).1, ?_⟩
    rcases hK0L u hu with hm | ⟨x, hx, t, ht, he⟩
    · exact (hγsub hm).2
    · show K (0, u) ∈ L
      rw [he]
      exact ((hg x ⟨hx.2, (hγsub hx.1).1⟩).2 t ht).2.2.2.2.2 (hγsub hx.1).2
  refine ⟨K, hKc, hKi, hK0c, fun s hs => ?_, hK, fun u hu => ?_, hcover, hK0L, ?_⟩
  · have hm : ∀ u : ℝ, u = 0 ∨ u = 1 → u ∉ Icc (1 / 3 : ℝ) (2 / 3) ∧ τ u = 1 := by
      rintro u (rfl | rfl) <;> exact ⟨fun h' => by linarith [h'.1, h'.2], by norm_num [τ]⟩
    have : ∀ u : ℝ, u = 0 ∨ u = 1 → K (s, u) = G u 1 ∧ K (0, u) = G u 1 := fun u hu => by
      obtain ⟨hn, ht⟩ := hm u hu
      refine ⟨?_, by rw [hK0, if_neg hn, ht]⟩
      dsimp only [K]
      rw [if_neg hn, ht, max_eq_left (by linarith [hs.2]), ite_self]
    exact ⟨(this 0 (Or.inl rfl)).1.trans (this 0 (Or.inl rfl)).2.symm,
      (this 1 (Or.inr rfl)).1.trans (this 1 (Or.inr rfl)).2.symm⟩
  · have : K (1, u) = G u 1 := by
      dsimp only [K]
      rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, max_eq_right (hτ u hu).2]
    rw [this]
    exact ((hGmem u 1 ⟨zero_le_one, le_rfl⟩).2.2 one_pos).1
  · -- both ends cross
    set T := f '' {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0}
    have hT : T ⊆ seam p q \ p.sutures := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨(hlo hw).1, fun hs => (hlo hw).2 (Or.inl (Or.inl hs))⟩
    have hyT : y ∈ T := by
      rw [← hup] at hyγ
      obtain ⟨w, ⟨hw, hwi⟩, rfl⟩ := hyγ
      rcases hwi.eq_or_lt with e | e
      · exact ⟨w, ⟨hw, e.ge⟩, rfl⟩
      · exact absurd (h.sutures_subset b hyS).1 (hupedge w hw e)
    have hall : T ⊆ (q b).sutures := h.sutures_preconnected b T hT
      (isPreconnected_lower_semicircle.image f
        (hf.continuousOn.mono fun w hw => mem_closedBall_zero_iff.2 hw.1.le)) ⟨y, hyT, hyS⟩
    have hsub : ({f 1, f (-1)} : Set N) ⊆ γ ∩ (q b).sutures := by
      rintro _ (rfl | rfl)
      exacts [⟨hup ▸ mem_image_of_mem f ⟨by simp, by simp⟩, hall ⟨1, ⟨by simp, by simp⟩, rfl⟩⟩,
        ⟨hup ▸ mem_image_of_mem f ⟨by simp, by simp⟩, hall ⟨-1, ⟨by simp, by simp⟩, rfl⟩⟩]
    refine le_trans ?_ (encard_le_encard hsub)
    rw [encard_pair fun e => by
      have := hf.injOn (by simp) (by simp) e
      norm_num at this]

variable [T2Space N]

/-- Pushing past the carried chords saves two crossings for each. -/
theorem minCrossing_add_le (h : IsCutLevel p q L) (hc : c ∈ (q b).curves L) :
    2 * (carriedChords p q L b c).ncard ≤ (c ∩ (q b).sutures).ncard ∧
      (¬ (q b).IsTrivial c →
        (q b).minCrossing c + 2 * (carriedChords p q L b c).ncard ≤
          (c ∩ (q b).sutures).ncard) := by
  classical
  obtain ⟨g, hgc, hgi, hg⟩ := h.collar b
  choose K hKc hKi hK0c hKend hK hK1 hcover hK0L htwo using
    fun γ : carriedChords p q L b c => h.exists_push hc γ.2 hgc hgi hg
  have hkf : (carriedChords p q L b c).Finite := h.sheet_components.subset fun _ hγ => hγ.1.1
  have : Finite (carriedChords p q L b c) := hkf.to_subtype
  have := Fintype.ofFinite (carriedChords p q L b c)
  have hcfin : (c ∩ (q b).sutures).Finite :=
    ((h.finite_sutures.union h.finite_seam).subset fun x hx => by
      have hxe := h.sutures_subset b hx.2
      have hxL : x ∈ L := (Pattern.subset_of_mem_curves L hc hx.1).2
      by_cases hs : x ∈ (q !b).side
      · exact Or.inr ⟨⟨hxe.1, mem_sheet hxe.2 hs⟩, hxL⟩
      · exact Or.inl ⟨(h.sutures_iff b x hxe hs).1 hx.2, hxL⟩)
  have hdisj : ∀ γ γ' : carriedChords p q L b c, ∀ x, x ∈ (γ : Set N) → x ∈ (γ' : Set N) →
      γ = γ' := fun γ γ' x hx hx' => by
    obtain ⟨a, -, ha⟩ := γ.2.1.1
    obtain ⟨a', -, ha'⟩ := γ'.2.1.1
    refine Subtype.ext ?_
    rw [← ha] at hx
    rw [← ha'] at hx'
    rw [← ha, ← ha']
    exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
  set Ends := ⋃ γ : carriedChords p q L b c, (γ : Set N) ∩ (q b).sutures
  have hEsub : Ends ⊆ c ∩ (q b).sutures :=
    iUnion_subset fun γ => inter_subset_inter_left _ γ.2.2.1
  have hEcard : 2 * (carriedChords p q L b c).ncard ≤ Ends.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      ncard_iUnion_of_finite (fun γ => hcfin.subset ((subset_iUnion _ γ).trans hEsub))
        fun γ γ' hne => disjoint_left.2 fun x hx hx' => hne (hdisj γ γ' x hx.1 hx'.1),
      finsum_eq_sum_of_fintype]
    refine le_trans (by simp [mul_comm]) (Finset.sum_le_sum fun γ _ => ?_ :
      ∑ _γ : carriedChords p q L b c, 2 ≤ _)
    have := htwo γ
    rw [← (hcfin.subset ((subset_iUnion _ γ).trans hEsub)).cast_ncard_eq] at this
    exact_mod_cast this
  have hfirst := hEcard.trans (ncard_le_ncard hEsub hcfin)
  refine ⟨hfirst, fun _ => ?_⟩
  -- the extended chords are apart
  let E : carriedChords p q L b c → Set N := fun γ => (fun u => K γ (0, u)) '' Icc 0 1
  have hEdisj : ∀ γ γ', ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      K γ (0, u) = K γ' (0, u') → γ = γ' := fun γ γ' u hu u' hu' e => by
    have hsheet : ∀ δ : carriedChords p q L b c, (δ : Set N) ⊆ sheet q := fun δ => by
      obtain ⟨a, -, ha⟩ := δ.2.1.1
      exact ha ▸ (connectedComponentIn_subset _ _).trans inter_subset_left
    have hcol : ∀ (δ δ' : carriedChords p q L b c) {w : N} {x : N} {t : ℝ},
        w ∈ (δ : Set N) → x ∈ (δ' : Set N) ∩ p.edge → t ∈ Ioc (0 : ℝ) 1 → w ≠ g (x, t) :=
      fun δ δ' w x t hw hx ht he =>
        ((hg x ⟨hx.2, hsheet δ' hx.1⟩).2 t ht).2.1 (he ▸ sheet_subset_side _ (hsheet δ hw))
    rcases hK0L γ u hu with h1 | ⟨x, hx, t, ht, he⟩ <;>
      rcases hK0L γ' u' hu' with h2 | ⟨x', hx', t', ht', he'⟩
    · exact hdisj _ _ _ h1 (e ▸ h2)
    · exact absurd (e.trans he') (hcol γ γ' h1 hx' ht')
    · exact absurd (e.symm.trans he) (hcol γ' γ h2 hx ht)
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (hgi ⟨⟨hx.2, hsheet γ hx.1⟩, ⟨ht.1.le, ht.2⟩⟩
        ⟨⟨hx'.2, hsheet γ' hx'.1⟩, ⟨ht'.1.le, ht'.2⟩⟩ (he.symm.trans (e.trans he')))
      exact hdisj _ _ _ hx.1 hx'.1
  obtain ⟨a, ha, hca⟩ := id hc
  obtain ⟨δ, hδi, hδ⟩ := (h.bordered_side b).exists_circle ha
  have hδ' : range δ = c := hδ.trans hca
  -- the homotopy of the curve
  let u₀ : ∀ γ, N → ℝ := fun γ => invFunOn (fun u => K γ (0, u)) (Icc 0 1)
  have hu₀ : ∀ γ, ∀ x ∈ E γ, u₀ γ x ∈ Icc (0 : ℝ) 1 ∧ K γ (0, u₀ γ x) = x :=
    fun γ x hx => ⟨invFunOn_mem hx, invFunOn_eq hx⟩
  have hu₀' : ∀ γ, ∀ u ∈ Icc (0 : ℝ) 1, u₀ γ (K γ (0, u)) = u := fun γ u hu =>
    (hKi γ).leftInvOn_invFunOn hu
  let H : I × ↥c → N := fun w => if hx : ∃ γ, (w.2 : N) ∈ E γ
    then K hx.choose (w.1, u₀ hx.choose w.2) else w.2
  have hHE : ∀ γ (s : I) (x : ↥c), (x : N) ∈ E γ → H (s, x) = K γ (s, u₀ γ x) := fun γ s x hx => by
    have hex : ∃ γ, (x : N) ∈ E γ := ⟨γ, hx⟩
    obtain ⟨u, hu, he⟩ := hex.choose_spec
    obtain ⟨u', hu', he'⟩ := hx
    have := hEdisj _ _ u hu u' hu' (he.trans he'.symm)
    simp only [H, dif_pos hex, this]
  have hHn : ∀ (s : I) (x : ↥c), (∀ γ, (x : N) ∉ E γ) → H (s, x) = x := fun s x hx =>
    dif_neg fun ⟨γ, hγ⟩ => hx γ hγ
  have hEcl : ∀ γ, IsClosed (E γ) := fun γ =>
    (isCompact_Icc.image_of_continuousOn ((hKc γ).comp (continuousOn_const.prodMk continuousOn_id)
      fun u hu => ⟨⟨le_rfl, zero_le_one⟩, hu⟩)).isClosed
  have hEopen : ∀ γ, IsOpen (Subtype.val ⁻¹' ((fun u => K γ (0, u)) '' Ioo 0 1) : Set ↥c) := by
    intro γ
    have hcB : c ⊆ (q b).edge ∩ L := Pattern.subset_of_mem_curves L hc
    have hmaps : MapsTo (fun u => K γ (0, u)) (Ioo (0 : ℝ) 1) ((q b).edge ∩ L) :=
      fun u hu => hcB (hK0c γ u (Ioo_subset_Icc_self hu))
    obtain ⟨F, hFc, hF⟩ := exists_lift_subtype
      ((hKc γ).comp (continuousOn_const.prodMk continuousOn_id)
        fun u hu => ⟨⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self hu⟩) hmaps ha
    have hFo := (h.bordered_side b).hasArcs_border.isOpen_image isOpen_Ioo hFc fun u hu u' hu' e =>
      hKi γ (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hu')
        ((hF u hu).symm.trans ((congrArg Subtype.val e).trans (hF u' hu')))
    convert hFo.preimage (continuous_inclusion hcB) using 1
    ext x
    constructor
    · rintro ⟨u, hu, he⟩
      exact ⟨u, hu, Subtype.ext ((hF u hu).trans he)⟩
    · rintro ⟨u, hu, he⟩
      exact ⟨u, hu, (hF u hu).symm.trans (congrArg Subtype.val he)⟩
  let R : Set ↥c := (⋃ γ, Subtype.val ⁻¹' ((fun u => K γ (0, u)) '' Ioo 0 1))ᶜ
  have hR : ∀ x ∈ R, ∀ s : I, H (s, x) = x := fun x hx s => by
    by_cases hex : ∀ γ, (x : N) ∉ E γ
    · exact hHn s x hex
    · push Not at hex
      obtain ⟨γ, hγ⟩ := hex
      obtain ⟨hu, he⟩ := hu₀ γ x hγ
      rw [hHE γ s x hγ]
      have hne : u₀ γ x = 0 ∨ u₀ γ x = 1 := by
        by_contra! hne
        exact hx (mem_iUnion.2
          ⟨γ, u₀ γ x, ⟨hu.1.lt_of_ne (Ne.symm hne.1), hu.2.lt_of_ne hne.2⟩, he⟩)
      rcases hne with e | e <;> rw [e] at he ⊢
      · exact ((hKend γ s s.2).1).trans he
      · exact ((hKend γ s s.2).2).trans he
  have hHc : Continuous H := by
    let C : Option (carriedChords p q L b c) → Set (I × ↥c) := fun o =>
      o.elim (Prod.snd ⁻¹' R) fun γ => Prod.snd ⁻¹' (Subtype.val ⁻¹' E γ)
    refine (locallyFinite_of_finite C).continuous ?_ ?_ ?_
    · refine eq_univ_of_forall fun w => mem_iUnion.2 ?_
      by_cases hw : ∃ γ, (w.2 : N) ∈ E γ
      · exact ⟨some hw.choose, hw.choose_spec⟩
      · refine ⟨none, fun hR' => ?_⟩
        obtain ⟨γ, u, hu, he⟩ := mem_iUnion.1 hR'
        exact hw ⟨γ, u, Ioo_subset_Icc_self hu, he⟩
    · rintro (_ | γ)
      · exact (isOpen_iUnion hEopen).isClosed_compl.preimage continuous_snd
      · exact ((hEcl γ).preimage continuous_subtype_val).preimage continuous_snd
    · rintro (_ | γ)
      · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun w hw =>
          hR w.2 hw w.1
      · have hinv : ContinuousOn (u₀ γ) (E γ) := continuousOn_invFunOn isCompact_Icc
          ((hKc γ).comp (continuousOn_const.prodMk continuousOn_id)
            fun u hu => ⟨⟨le_rfl, zero_le_one⟩, hu⟩) (hKi γ)
        refine ((hKc γ).comp ((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
          (hinv.comp (continuous_subtype_val.comp continuous_snd).continuousOn fun w hw => hw))
          fun w hw => ⟨w.1.2, (hu₀ γ _ hw).1⟩).congr fun w hw => ?_
        exact hHE γ w.1 w.2 hw
  have hH0 : ∀ x : ↥c, H (0, x) = x := fun x => by
    by_cases hex : ∃ γ, (x : N) ∈ E γ
    · obtain ⟨γ, hγ⟩ := hex
      rw [hHE γ 0 x hγ]
      exact (hu₀ γ x hγ).2
    · exact hHn 0 x fun γ hγ => hex ⟨γ, hγ⟩
  let θc : C(Circle, ↥c) := ⟨fun θ => ⟨δ θ, hδ'.subset (mem_range_self θ)⟩, by fun_prop⟩
  let HH : C(I × Circle, N) := ⟨fun w => H (w.1, θc w.2),
    hHc.comp (continuous_fst.prodMk (θc.continuous.comp continuous_snd))⟩
  let γ' : C(Circle, N) := ⟨fun θ => H (1, θc θ),
    hHc.comp (continuous_const.prodMk θc.continuous)⟩
  have hH0' : (fun θ => HH (0, θ)) = δ := funext fun θ => hH0 (θc θ)
  have hmoved : (q b).IsMoved c γ' := by
    refine ⟨HH, hH0' ▸ hδi, hH0' ▸ hδ', fun θ => rfl, fun t θ => ?_⟩
    show H (t, θc θ) ∈ _ ∧ (H (t, θc θ) ∈ _ ↔ H (0, θc θ) ∈ _) ∧ _
    rw [hH0]
    by_cases hex : ∃ γ, ((θc θ : ↥c) : N) ∈ E γ
    · obtain ⟨γ, hγ⟩ := hex
      obtain ⟨hu, he⟩ := hu₀ γ _ hγ
      obtain ⟨h1, h2⟩ := hK γ (t, u₀ γ (θc θ)) ⟨t.2, hu⟩
      have h0 : ((θc θ : ↥c) : N) ∉ (q b).filled :=
        he ▸ (hK γ (0, u₀ γ (θc θ)) ⟨by simp, hu⟩).2
      rw [← hHE γ t _ hγ] at h1 h2
      refine ⟨h1, iff_of_false h2 h0, fun hF => ?_⟩
      exact absurd (show ((θc θ : ↥c) : N) ∈ (q b).filled by simpa [HH, hH0] using hF) h0
    · rw [hHn t _ fun γ hγ => hex ⟨γ, hγ⟩]
      refine ⟨(Pattern.subset_of_mem_curves L hc (θc θ).2).1, Iff.rfl, fun _ => ?_⟩
      show H (t, θc θ) = H (0, θc θ)
      rw [hH0, hHn t _ fun γ hγ => hex ⟨γ, hγ⟩]
  -- the crossings left
  have hpre : δ '' (γ' ⁻¹' (q b).sutures) ⊆ (c ∩ (q b).sutures) \ Ends := by
    rintro _ ⟨θ, hθ, rfl⟩
    have hn : ∀ γ, δ θ ∉ E γ := fun γ hγ => by
      have hm : H (1, θc θ) ∈ (q b).sutures := hθ
      rw [hHE γ 1 _ hγ] at hm
      exact hK1 γ _ (hu₀ γ _ hγ).1 hm
    have hm : H (1, θc θ) ∈ (q b).sutures := hθ
    rw [hHn 1 _ hn] at hm
    refine ⟨⟨hδ'.subset (mem_range_self θ), hm⟩, fun hE => ?_⟩
    obtain ⟨γ, hγ, -⟩ := mem_iUnion.1 hE
    exact hn γ (hcover γ hγ)
  have hfin : (γ' ⁻¹' (q b).sutures).Finite :=
    Finite.of_finite_image ((hcfin.subset sdiff_subset).subset hpre) hδi.injOn
  calc (q b).minCrossing c + 2 * (carriedChords p q L b c).ncard
      ≤ (γ' ⁻¹' (q b).sutures).ncard + Ends.ncard :=
        Nat.add_le_add (Pattern.minCrossing_le hmoved hfin) hEcard
    _ ≤ ((c ∩ (q b).sutures) \ Ends).ncard + Ends.ncard := by
        rw [← ncard_image_of_injective _ hδi]
        exact Nat.add_le_add_right (ncard_le_ncard hpre (hcfin.subset sdiff_subset)) _
    _ = (c ∩ (q b).sutures).ncard := ncard_sdiff_add_ncard_of_subset hEsub hcfin

end IsCutLevel

end Canon.Sutured

end
