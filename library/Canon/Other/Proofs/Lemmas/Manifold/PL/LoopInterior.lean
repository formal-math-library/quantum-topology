import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SemilocallySimplyConnected
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Canon.Other.Proofs.Manifold.PL.Surface
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Loops in a surface of the boundary pushed off the rim

A piecewise-linear surface in the boundary of a 3-manifold is open in the boundary away from its
own rim. Every loop in it is homotopic in it to a piecewise-linear loop that avoids the rim, so a
non-injective map of fundamental groups gives a singular disc with such a boundary loop.
-/

open Set Topology Metric Filter
open scoped Manifold unitInterval

namespace Canon

/-- Clamping into the square. -/
def squareClamp (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ max (-1) (min 1 (y i))

/-- Clamping is continuous. -/
theorem continuous_squareClamp : Continuous squareClamp :=
  continuous_pi fun _ ↦ continuous_const.max (continuous_const.min (continuous_apply _))

/-- Clamping lands in the square. -/
theorem squareClamp_mem (y : Fin 2 → ℝ) : squareClamp y ∈ plBall 2 :=
  fun _ ↦ abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Clamping fixes the square. -/
theorem squareClamp_of_mem {y : Fin 2 → ℝ} (hy : y ∈ plBall 2) : squareClamp y = y :=
  funext fun i ↦ by
    obtain ⟨h1, h2⟩ := abs_le.1 (hy i)
    simp [squareClamp, h1, h2]

/-- A loop killed by a map gives a map of the square which on the rim is the map after a map that
is not null-homotopic: the loop along the bottom edge, its base point elsewhere. -/
theorem exists_square_of_map_homotopic_refl {T Y : Type*} [TopologicalSpace T] [TopologicalSpace Y]
    {P : C(T, Y)} {a : T} {q : Path a a}
    (hnull : (q.map P.continuous).Homotopic (Path.refl (P a)))
    (hne : ¬ q.Homotopic (Path.refl a)) :
    ∃ (f : C(Fin 2 → ℝ, Y)) (γ : C(plSphere 1, T)), (∀ w : plSphere 1, f w = P (γ w)) ∧
      ¬ γ.Nullhomotopic ∧ (∀ w : plSphere 1, w.1 1 ≠ -1 → γ w = a) ∧
      ∀ w : plSphere 1, w.1 1 = -1 → γ w = q.extend ((w.1 0 + 1) / 2) := by
  obtain ⟨K⟩ := hnull
  let π : ℝ → I := fun u ↦ projIcc 0 1 zero_le_one ((u + 1) / 2)
  have hπ : Continuous π := continuous_projIcc.comp (by fun_prop)
  have hoff : ∀ w : plSphere 1, w.1 1 ≠ -1 → w.1 1 = 1 ∨ |w.1 0| = 1 := by
    rintro ⟨w, hw, i, hi⟩ hne
    fin_cases i
    · exact .inr hi
    · exact .inl (((abs_eq zero_le_one).1 hi).resolve_right hne)
  let γ : C(plSphere 1, T) :=
    ⟨fun w ↦ if w.1 1 = -1 then q.extend ((w.1 0 + 1) / 2) else a, by
      refine continuous_if (fun w hw ↦ ?_)
        ((q.continuous_extend.comp (((continuous_apply 0).comp continuous_subtype_val).add
          continuous_const |>.div_const _)).continuousOn) continuousOn_const
      obtain ⟨h₁, h₂⟩ : w.1 1 = -1 ∧ (w.1 1 = 1 ∨ |w.1 0| = 1) := by
        rw [frontier_eq_closure_inter_closure] at hw
        have hc : ∀ i, Continuous fun v : plSphere 1 ↦ v.1 i := fun i ↦
          (continuous_apply i).comp continuous_subtype_val
        exact ⟨closure_minimal (t := {v : plSphere 1 | v.1 1 = -1}) (fun _ h ↦ h)
            (isClosed_eq (hc 1) continuous_const) hw.1,
          closure_minimal (t := {v : plSphere 1 | v.1 1 = 1} ∪ {v | |v.1 0| = 1})
            (fun v hv ↦ hoff v hv) ((isClosed_eq (hc 1) continuous_const).union
              (isClosed_eq (hc 0).abs continuous_const)) hw.2⟩
      rcases h₂ with h₂ | h₂
      · rw [h₁] at h₂
        norm_num at h₂
      · rcases (abs_eq zero_le_one).1 h₂ with h₂ | h₂ <;> norm_num [h₂]⟩
  have hside : ∀ w : plSphere 1, w.1 1 ≠ -1 → γ w = a := fun w hw ↦ if_neg hw
  have hbot : ∀ w : plSphere 1, w.1 1 = -1 → γ w = q.extend ((w.1 0 + 1) / 2) :=
    fun w hw ↦ if_pos hw
  let f : C(Fin 2 → ℝ, Y) := ⟨fun w ↦ K (π (w 1), π (w 0)), by fun_prop⟩
  refine ⟨f, γ, fun w ↦ ?_, fun hγ ↦ hne ?_, hside, hbot⟩
  · by_cases h : w.1 1 = -1
    · rw [hbot w h]
      simp [f, π, h, Path.extend, IccExtend]
    · rw [hside w h]
      rcases hoff w h with h₁ | h₁
      · simp [f, π, h₁]
      · rcases (abs_eq zero_le_one).1 h₁ with h₁ | h₁ <;> simp [f, π, h₁]
  · -- two ways round the rim from one bottom corner to the other
    let bot : I → plSphere 1 := fun u ↦ ⟨![2 * (u : ℝ) - 1, -1],
      Fin.forall_fin_two.2 ⟨abs_le.2 ⟨by simp; linarith [u.2.1], by simp; linarith [u.2.2]⟩,
        by simp⟩, 1, by simp⟩
    let h₁ : ℝ → ℝ := fun u ↦ max (-1) (min 1 (6 * u - 3))
    let h₂ : ℝ → ℝ := fun u ↦ max (-1) (min 1 (min (6 * u - 1) (5 - 6 * u)))
    have hrest : ∀ u ∈ Icc (0 : ℝ) 1,
        ![h₁ u, h₂ u] ∈ plSphere 1 ∧ (|h₁ u| = 1 ∨ h₂ u = 1) := by
      intro u hu
      have h : |h₁ u| = 1 ∨ h₂ u = 1 := by
        by_cases h1 : 6 * u ≤ 2
        · left
          simp only [h₁]
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          norm_num
        · by_cases h2 : 4 ≤ 6 * u
          · left
            simp only [h₁]
            rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
            norm_num
          · right
            simp only [h₂]
            rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right (by norm_num)]
      exact ⟨⟨fun i ↦ by
        fin_cases i <;> exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
        h.elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, by simp [h]⟩⟩, h⟩
    let P₁ : Path (bot 0) (bot 1) :=
      { toFun := bot, source' := rfl, target' := rfl
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _ }
    let P₂ : Path (bot 0) (bot 1) :=
      { toFun := fun u ↦ ⟨![h₁ u, h₂ u], (hrest u u.2).1⟩
        continuous_toFun := Continuous.subtype_mk (by simp only [h₁, h₂]; fun_prop) _
        source' := Subtype.ext (by norm_num [bot, h₁, h₂])
        target' := Subtype.ext (by norm_num [bot, h₁, h₂]) }
    have hb0 : γ (bot 0) = a := by rw [hbot _ (by simp [bot])]; simp [bot]
    have hb1 : γ (bot 1) = a := by rw [hbot _ (by simp [bot])]; norm_num [bot]
    obtain ⟨Fh⟩ : (P₁.map γ.continuous).Homotopic (P₂.map γ.continuous) :=
      hγ.path_map_homotopic P₁ P₂
    have hh' : ((P₁.map γ.continuous).cast hb0.symm hb1.symm).Homotopic
        ((P₂.map γ.continuous).cast hb0.symm hb1.symm) := ⟨Fh.pathCast hb0.symm hb1.symm⟩
    have e₁ : (P₁.map γ.continuous).cast hb0.symm hb1.symm = q := Path.ext <| funext fun u ↦ by
      change γ (bot u) = _
      rw [hbot _ (by simp [bot])]
      simp [bot, q.extend_apply u.2]
    have e₂ : (P₂.map γ.continuous).cast hb0.symm hb1.symm = Path.refl a :=
      Path.ext <| funext fun u ↦ by
        change γ ⟨![h₁ u, h₂ u], _⟩ = a
        by_cases h : h₂ u = -1
        · rw [hbot _ (by simpa using h)]
          rcases (hrest u u.2).2 with h' | h'
          · rcases (abs_eq zero_le_one).1 h' with h' | h' <;> norm_num [h']
          · rw [h] at h'; norm_num at h'
        · exact hside _ (by simpa using h)
    exact e₁ ▸ e₂ ▸ hh'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- In any chart the boundary points are those sent to the bounding plane. -/
theorem mem_boundary_iff_extChartAt_zero {p y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 3) p).source) :
    y ∈ (𝓡∂ 3).boundary M ↔ extChartAt (𝓡∂ 3) p y 0 = 0 := by
  rw [← manifoldBoundary_eq_boundary,
    OpenPartialHomeomorph.mem_manifoldBoundary_iff _ hy, mem_manifoldBoundary_halfSpace_iff]
  rfl

/-- An injective continuous image of an open set of the plane in the boundary of a 3-manifold is
a neighbourhood, in the boundary, of each of its points. -/
theorem image_mem_nhdsWithin_boundary {f : (Fin 2 → ℝ) → M} {V : Set (Fin 2 → ℝ)} (hV : IsOpen V)
    (hf : ContinuousOn f V) (hinj : InjOn f V) (hb : MapsTo f V ((𝓡∂ 3).boundary M))
    {v : Fin 2 → ℝ} (hv : v ∈ V) : f '' V ∈ 𝓝[(𝓡∂ 3).boundary M] f v := by
  let c := chartAt (EuclideanHalfSpace 3) (f v)
  let π : EuclideanSpace ℝ (Fin 3) → Fin 2 → ℝ := fun z ↦ ![z 1, z 2]
  have hπ : Continuous π := by fun_prop
  let V' := V ∩ f ⁻¹' c.source
  have hV' : IsOpen V' := hf.isOpen_inter_preimage hV c.open_source
  have hext : ContinuousOn (extChartAt (𝓡∂ 3) (f v)) c.source :=
    extChartAt_source (𝓡∂ 3) (f v) ▸ continuousOn_extChartAt (f v)
  have heq : ∀ y ∈ c.source, ∀ y' ∈ c.source, y ∈ (𝓡∂ 3).boundary M → y' ∈ (𝓡∂ 3).boundary M →
      π (extChartAt (𝓡∂ 3) (f v) y) = π (extChartAt (𝓡∂ 3) (f v) y') → y = y' := by
    intro y hy y' hy' hyb hyb' h
    refine (extChartAt (𝓡∂ 3) (f v)).injOn (by simpa using hy) (by simpa using hy') ?_
    ext i
    fin_cases i
    · exact ((mem_boundary_iff_extChartAt_zero hy).1 hyb).trans
        ((mem_boundary_iff_extChartAt_zero hy').1 hyb').symm
    · exact congrFun h 0
    · exact congrFun h 1
  let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w ↦ π (extChartAt (𝓡∂ 3) (f v) (f w))
  have hgc : ContinuousOn g V' :=
    hπ.comp_continuousOn (hext.comp (hf.mono inter_subset_left) fun w hw ↦ hw.2)
  have hW := isOpen_image_of_continuousOn_injOn hV' hgc fun w hw w' hw' h ↦
    hinj hw.1 hw'.1 (heq _ hw.2 _ hw'.2 (hb hw.1) (hb hw'.1) h)
  have hnhds : c.source ∩ (fun y ↦ π (extChartAt (𝓡∂ 3) (f v) y)) ⁻¹' (g '' V') ∈ 𝓝 (f v) :=
    ((hπ.comp_continuousOn hext).isOpen_inter_preimage c.open_source hW).mem_nhds
      ⟨mem_chart_source _ _, v, ⟨hv, mem_chart_source _ _⟩, rfl⟩
  refine mem_of_superset (inter_mem_nhdsWithin _ hnhds) ?_
  rintro y ⟨hyb, hys, w, hw, hwy⟩
  exact ⟨w, hw.1, heq _ hw.2 _ hys (hb hw.1) hyb hwy⟩

/-- The boundary circle of the square has no interior in the plane. -/
theorem not_subset_plSphere {G : Set (Fin 2 → ℝ)} (hG : IsOpen G) (h : (G ∩ plBall 2).Nonempty) :
    ∃ w ∈ G, w ∈ ball 0 1 := by
  have hball := plBall_eq_closedBall 2
  obtain ⟨y, hyG, hy⟩ := h
  rw [hball, ← closure_ball _ one_ne_zero] at hy
  obtain ⟨w, hwG, hw⟩ := mem_closure_iff.1 hy G hG hyG
  exact ⟨w, hwG, hw⟩

variable [IsPLManifold (𝓡∂ 3) M] {F : Set M}

/-- Every loop in a piecewise-linear surface of the boundary is freely homotopic in the surface to
a piecewise-linear loop near each point of which the surface fills the boundary. -/
theorem exists_loop_off_rim (hFM : F ⊆ (𝓡∂ 3).boundary M) (hF : IsPLSurface (𝓡∂ 3) F) {x : F}
    (p : Path x x) :
    ∃ (a : F) (q : Path a a) (c : Path x a),
      (p.trans c).Homotopic (c.trans q) ∧
      IsPLMapOn (𝓡∂ 3) (fun u ↦ (q.extend u : M)) (Icc 0 1) ∧
      ∀ t, F ∈ 𝓝[(𝓡∂ 3).boundary M] (q t : M) := by
  classical
  have hne : Nonempty M := ⟨x⟩
  choose Q hQ hQF hQn using fun y : F ↦ hF y y.2
  have hQc : ∀ y, ContinuousOn (Q y) (plBall 2) := fun y ↦ (hQ y).1.1
  have hQi : ∀ y, InjOn (Q y) (plBall 2) := fun y ↦ injOn_iff_injective.2 (hQ y).2.injective
  have hball := plBall_eq_closedBall 2
  have hcpt : IsCompact (plBall 2) := hball ▸ isCompact_closedBall _ _
  have hopen : ball (0 : Fin 2 → ℝ) 1 ⊆ plBall 2 := hball ▸ ball_subset_closedBall
  -- the open square is open in the boundary
  have hO : ∀ y, ∀ w ∈ ball (0 : Fin 2 → ℝ) 1, ∀ G, IsOpen G → w ∈ G →
      Q y '' (ball 0 1 ∩ G) ∈ 𝓝[(𝓡∂ 3).boundary M] Q y w := fun y w hw G hG hwG ↦
    image_mem_nhdsWithin_boundary (isOpen_ball.inter hG)
      ((hQc y).mono (inter_subset_left.trans hopen)) ((hQi y).mono (inter_subset_left.trans hopen))
      (fun z hz ↦ hFM (hQF y (mem_image_of_mem _ (hopen hz.1)))) ⟨hw, hwG⟩
  -- a subdivision of the loop subordinate to the squares
  choose W hW hWo hWx using fun y : F ↦
    mem_nhds_iff.1 (preimage_coe_mem_nhds_subtype.2 (hQn y))
  obtain ⟨δ, hδ, hδW⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := I))
    (c := fun y : F ↦ p ⁻¹' W y) (fun y ↦ (hWo y).preimage p.continuous)
    fun t _ ↦ mem_iUnion.2 ⟨p t, hWx _⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hnpos : 0 < n := by exact_mod_cast hn0
  let t : ℕ → ℝ := fun k ↦ k / n
  have ht0 : t 0 = 0 := by simp [t]
  have htn : t n = 1 := div_self hn0.ne'
  have htI : ∀ k ≤ n, t k ∈ Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨by positivity, (div_le_one hn0).2 (Nat.cast_le.2 hk)⟩
  have htsucc : ∀ k, t (k + 1) = t k + 1 / n := fun k ↦ by simp [t]; ring
  have hsmall : ∀ k : Fin n, ∃ y : F, ∀ u ∈ Icc (t k) (t (k + 1)), p.extend u ∈ W y := by
    intro k
    obtain ⟨y, hy⟩ := hδW ⟨t k, htI k k.2.le⟩ (mem_univ _)
    refine ⟨y, fun u hu ↦ ?_⟩
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨(htI k k.2.le).1.trans hu.1, hu.2.trans (htI (k + 1) k.2).2⟩
    rw [p.extend_apply huI]
    refine @hy ⟨u, huI⟩ ?_
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
    have : 1 / (n : ℝ) < δ := by
      rw [div_lt_iff₀ hδ] at hn
      rw [div_lt_iff₀ hn0]
      linarith
    linarith [hu.2, htsucc k]
  choose y hy using hsmall
  let prev : Fin n → Fin n := fun j ↦
    if h : (j : ℕ) = 0 then ⟨n - 1, by omega⟩ else ⟨j - 1, by omega⟩
  have hprev : ∀ k : Fin n, ∀ h : (k : ℕ) + 1 < n, prev ⟨k + 1, h⟩ = k := fun k h ↦ by simp [prev]
  -- junction paths into the open squares on both sides
  have hjunction : ∀ j : Fin n, ∃ c : ℝ → M, ContinuousOn c I ∧ c 0 = p.extend (t j) ∧
      (∀ s ∈ I, c s ∈ Q (y (prev j)) '' plBall 2 ∧ c s ∈ Q (y j) '' plBall 2) ∧
      c 1 ∈ Q (y (prev j)) '' ball 0 1 ∧ c 1 ∈ Q (y j) '' ball 0 1 := by
    intro j
    have hj : t j ∈ Icc (t j) (t (j + 1)) := ⟨le_rfl, by linarith [htsucc j, one_div_pos.2 hn0]⟩
    have hj' : p.extend (t j) ∈ W (y (prev j)) := by
      by_cases h0 : (j : ℕ) = 0
      · have := hy (prev j) 1 (by simp [prev, h0, ← htn, Nat.sub_add_cancel hnpos,
          show t (n - 1) ≤ t n from div_le_div_of_nonneg_right (by simp) hn0.le])
        rwa [p.extend_one, ← p.extend_zero, ← ht0, ← h0] at this
      · refine hy (prev j) (t j) ?_
        have : ((prev j : Fin n) : ℕ) + 1 = j := by simp [prev, h0]; omega
        rw [← this]
        exact ⟨by linarith [htsucc (prev j), one_div_pos.2 hn0], le_rfl⟩
    obtain ⟨u₀, hu₀, hu₀p⟩ := hW _ hj'
    have hpre : Subtype.val ⁻¹' (Q (y j) '' plBall 2) ∈ 𝓝 (p.extend (t j)) :=
      mem_of_superset ((hWo _).mem_nhds (hy j _ hj)) (hW _)
    rw [preimage_coe_mem_nhds_subtype, ← hu₀p] at hpre
    have hmem : Q (y (prev j)) ⁻¹' (Q (y j) '' plBall 2) ∈ 𝓝[plBall 2] u₀ :=
      ((hQc _ u₀ hu₀).tendsto_nhdsWithin fun z hz ↦ hQF _ (mem_image_of_mem _ hz)) hpre
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.1 hmem
    obtain ⟨w₀, hw₀r, hw₀⟩ := not_subset_plSphere isOpen_ball ⟨u₀, mem_ball_self hr, hu₀⟩
    -- avoid the rim of the second square
    have hnhds := hO (y (prev j)) w₀ hw₀ (ball u₀ r) isOpen_ball hw₀r
    obtain ⟨U, hUo, hw₀U, hUsub⟩ := mem_nhdsWithin.1 hnhds
    obtain ⟨v₀, hv₀, hv₀eq⟩ := hrsub ⟨hw₀r, hopen hw₀⟩
    obtain ⟨G, hG, hGeq⟩ := continuousOn_iff'.1 (hQc (y j)) U hUo
    obtain ⟨v₁, hv₁G, hv₁⟩ := not_subset_plSphere hG
      ⟨v₀, (hGeq.subset ⟨by rwa [mem_preimage, hv₀eq], hv₀⟩).1, hv₀⟩
    have hv₁U : Q (y j) v₁ ∈ U := (hGeq.superset ⟨hv₁G, hopen hv₁⟩).1
    obtain ⟨w₁, ⟨hw₁, hw₁r⟩, hw₁eq⟩ :=
      hUsub ⟨hv₁U, hFM (hQF _ (mem_image_of_mem _ (hopen hv₁)))⟩
    have hseg : MapsTo (fun s : ℝ ↦ u₀ + s • (w₁ - u₀)) I (ball u₀ r ∩ plBall 2) := fun s hs ↦
      ⟨(convex_ball u₀ r).add_smul_sub_mem (mem_ball_self hr) hw₁r hs,
        (hball ▸ convex_closedBall 0 1 : Convex ℝ (plBall 2)).add_smul_sub_mem hu₀ (hopen hw₁) hs⟩
    refine ⟨fun s ↦ Q (y (prev j)) (u₀ + s • (w₁ - u₀)),
      (hQc _).comp (by fun_prop) fun s hs ↦ (hseg hs).2, by simpa using hu₀p,
      fun s hs ↦ ⟨mem_image_of_mem _ (hseg hs).2, hrsub (hseg hs)⟩,
      ⟨w₁, hw₁, by simp⟩, ⟨v₁, hv₁, by simp [hw₁eq]⟩⟩
  choose c hcc hc0 hcmem hc1 hc1' using hjunction
  -- the junction at the end of a piece
  let next : Fin n → Fin n := fun k ↦ if h : (k : ℕ) + 1 < n then ⟨k + 1, h⟩ else ⟨0, hnpos⟩
  have hnext : ∀ k, prev (next k) = k ∧ p.extend (t (next k)) = p.extend (t (k + 1)) := by
    intro k
    by_cases h : (k : ℕ) + 1 < n
    · simp [next, h, hprev]
    · have hk : (k : ℕ) + 1 = n := by omega
      simp only [next, dif_neg h, hk, ht0, htn, p.extend_zero, p.extend_one, and_true]
      exact Fin.ext (by simp [prev]; omega)
  -- in each square, a homotopy to a segment, moving the ends along the junction paths
  let g : Fin n → M → Fin 2 → ℝ := fun k ↦ Function.invFunOn (Q (y k)) (plBall 2)
  have hgc : ∀ k, ContinuousOn (g k) (Q (y k) '' plBall 2) := fun k ↦
    continuousOn_invFunOn hcpt (hQc _) (hQi _)
  have hgQ : ∀ k, ∀ z ∈ Q (y k) '' plBall 2, Q (y k) (g k z) = z := fun k z hz ↦
    Function.invFunOn_eq hz
  have hgmem : ∀ k, ∀ z ∈ Q (y k) '' plBall 2, g k z ∈ plBall 2 := fun k z hz ↦
    Function.invFunOn_mem hz
  have hgball : ∀ k, ∀ z ∈ Q (y k) '' ball 0 1, g k z ∈ ball (0 : Fin 2 → ℝ) 1 := by
    rintro k _ ⟨w, hw, rfl⟩
    rwa [show g k (Q (y k) w) = w from (hQi _).leftInvOn_invFunOn (hopen hw)]
  have hpQ : ∀ k : Fin n, ∀ u ∈ Icc (t k) (t (k + 1)), (p.extend u : M) ∈ Q (y k) '' plBall 2 :=
    fun k u hu ↦ hW _ (hy k u hu)
  let a₀ : Fin n → ℝ → Fin 2 → ℝ := fun k s ↦ g k (c k s)
  let a₁ : Fin n → ℝ → Fin 2 → ℝ := fun k s ↦ g k (c (next k) s)
  let τ : Fin n → ℝ → ℝ := fun k u ↦ (u - t k) * n
  let coord : Fin n → ℝ × ℝ → Fin 2 → ℝ := fun k z ↦
    squareClamp ((1 - z.1) • (g k (p.extend z.2) - ((1 - τ k z.2) • a₀ k 0 + τ k z.2 • a₁ k 0)) +
      ((1 - τ k z.2) • a₀ k z.1 + τ k z.2 • a₁ k z.1))
  let slab : Fin n → Set (ℝ × ℝ) := fun k ↦ I ×ˢ Icc (t k) (t (k + 1))
  have hmem₁ : ∀ k, ∀ s ∈ I, c (next k) s ∈ Q (y k) '' plBall 2 := fun k s hs ↦ by
    have := (hcmem (next k) s hs).1
    rwa [(hnext k).1] at this
  have hslab : ∀ k, ContinuousOn (fun z ↦ Q (y k) (coord k z)) (slab k) := by
    intro k
    refine (hQc _).comp (continuous_squareClamp.comp_continuousOn ?_)
      fun z _ ↦ squareClamp_mem _
    have h1 : ContinuousOn (fun z : ℝ × ℝ ↦ g k (p.extend z.2)) (slab k) :=
      (hgc k).comp ((continuous_subtype_val.comp
        (p.continuous_extend.comp continuous_snd)).continuousOn) fun z hz ↦ hpQ k _ hz.2
    have h2 : ContinuousOn (fun z : ℝ × ℝ ↦ a₀ k z.1) (slab k) :=
      (hgc k).comp ((hcc k).comp continuous_fst.continuousOn fun z hz ↦ hz.1)
        fun z hz ↦ (hcmem k _ hz.1).2
    have h3 : ContinuousOn (fun z : ℝ × ℝ ↦ a₁ k z.1) (slab k) :=
      (hgc k).comp ((hcc _).comp continuous_fst.continuousOn fun z hz ↦ hz.1)
        fun z hz ↦ hmem₁ k _ hz.1
    have hτc : ContinuousOn (fun z : ℝ × ℝ ↦ τ k z.2) (slab k) :=
      ((continuous_snd.sub continuous_const).mul continuous_const).continuousOn
    exact ((continuousOn_const.sub continuous_fst.continuousOn).smul
      (h1.sub (((continuousOn_const.sub hτc).smul continuousOn_const).add
        (hτc.smul continuousOn_const)))).add
      (((continuousOn_const.sub hτc).smul h2).add (hτc.smul h3))
  have hleft : ∀ k, ∀ s ∈ I, Q (y k) (coord k (s, t k)) = c k s := by
    intro k s hs
    have : g k (p.extend (t k)) = a₀ k 0 := by simp [a₀, hc0]
    simp only [coord, τ, sub_self, zero_mul, sub_zero, one_smul, zero_smul, add_zero, this,
      smul_zero, zero_add]
    rw [squareClamp_of_mem (hgmem k _ (hcmem k s hs).2)]
    exact hgQ k _ (hcmem k s hs).2
  have hτ1 : ∀ k, τ k (t (k + 1)) = 1 := fun k ↦ by
    simp only [τ, htsucc, add_sub_cancel_left]
    field_simp
  have hright : ∀ k, ∀ s ∈ I, Q (y k) (coord k (s, t (k + 1))) = c (next k) s := by
    intro k s hs
    have : g k (p.extend (t (k + 1))) = a₁ k 0 := by simp [a₁, hc0, (hnext k).2]
    simp only [coord, hτ1, sub_self, one_smul, zero_smul, zero_add, this, smul_zero]
    rw [squareClamp_of_mem (hgmem k _ (hmem₁ k s hs))]
    exact hgQ k _ (hmem₁ k s hs)
  have hagree : ∀ j k : Fin n, ∀ z ∈ slab j, z ∈ slab k →
      Q (y j) (coord j z) = Q (y k) (coord k z) := by
    have key : ∀ j k : Fin n, (j : ℕ) < k → ∀ z ∈ slab j, z ∈ slab k →
        Q (y j) (coord j z) = Q (y k) (coord k z) := by
      rintro j k hjk ⟨s, u⟩ ⟨hs, hu⟩ ⟨-, hu'⟩
      have hcast : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hjk
      have h1 : t (j + 1) ≤ t k := by
        simp only [t]; gcongr; exact_mod_cast hjk
      obtain rfl : u = t (j + 1) := le_antisymm hu.2 (h1.trans hu'.1)
      have hk : ((j : ℕ) + 1 : ℕ) = k := by
        have h2 : t (j + 1) = t k := le_antisymm h1 hu'.1
        simp only [t] at h2
        exact Nat.cast_injective ((div_left_inj' hn0.ne').1 h2)
      rw [hright j s hs, hk, hleft k s hs]
      congr
      simp only [next, hk, k.2, dif_pos]
    intro j k z hzj hzk
    rcases lt_trichotomy (j : ℕ) k with h | h | h
    · exact key j k h z hzj hzk
    · rw [Fin.ext h]
    · exact (key k j h z hzk hzj).symm
  let H : ℝ × ℝ → M := fun z ↦
    if h : ∃ k, z ∈ slab k then Q (y h.choose) (coord h.choose z) else x
  have hH : ∀ k, EqOn H (fun z ↦ Q (y k) (coord k z)) (slab k) := fun k z hz ↦ by
    have h : ∃ k, z ∈ slab k := ⟨k, hz⟩
    simp only [H, dif_pos h]
    exact hagree _ k z h.choose_spec hz
  have hcover : ∀ u ∈ Icc (0 : ℝ) 1, ∃ k : Fin n, u ∈ Icc (t k) (t (k + 1)) := by
    intro u hu
    rcases hu.2.eq_or_lt with rfl | hu1
    · exact ⟨⟨n - 1, by omega⟩, (htI (n - 1) (by omega)).2,
        by simp [Nat.sub_add_cancel hnpos, htn]⟩
    · refine ⟨⟨⌊u * n⌋₊, (Nat.floor_lt (by positivity [hu.1])).2 (by nlinarith)⟩, ?_, ?_⟩
      · exact (div_le_iff₀ hn0).2 (Nat.floor_le (mul_nonneg hu.1 hn0.le))
      · simp only [t, Nat.cast_add, Nat.cast_one]
        exact (le_div_iff₀ hn0).2 (Nat.lt_floor_add_one _).le
  have hHc : ContinuousOn H (I ×ˢ Icc (0 : ℝ) 1) :=
    ((locallyFinite_of_finite slab).continuousOn_iUnion
      (fun k ↦ isClosed_Icc.prod isClosed_Icc) fun k ↦ (hslab k).congr (hH k)).mono fun z hz ↦
        mem_iUnion.2 ((hcover _ hz.2).imp fun k hk ↦ ⟨hz.1, hk⟩)
  have hHF : ∀ z ∈ I ×ˢ Icc (0 : ℝ) 1, H z ∈ F := fun z hz ↦ by
    obtain ⟨k, hk⟩ := hcover _ hz.2
    rw [hH k ⟨hz.1, hk⟩]
    exact hQF _ (mem_image_of_mem _ (squareClamp_mem _))
  have hH0 : ∀ u ∈ Icc (0 : ℝ) 1, H (0, u) = p.extend u := fun u hu ↦ by
    obtain ⟨k, hk⟩ := hcover u hu
    rw [hH k ⟨⟨le_rfl, zero_le_one⟩, hk⟩]
    simp only [coord, sub_zero, one_smul, sub_add_cancel]
    rw [squareClamp_of_mem (hgmem k _ (hpQ k u hk))]
    exact hgQ k _ (hpQ k u hk)
  let k₀ : Fin n := ⟨0, hnpos⟩
  let kₙ : Fin n := ⟨n - 1, by omega⟩
  have hnextₙ : next kₙ = k₀ := by simp [next, kₙ, k₀, Nat.sub_add_cancel hnpos]
  have hends : ∀ s ∈ I, H (s, 0) = c k₀ s ∧ H (s, 1) = c k₀ s := fun s hs ↦ by
    constructor
    · rw [← ht0, ← hleft k₀ s hs]
      exact hH k₀ ⟨hs, le_rfl, by linarith [htsucc k₀, one_div_pos.2 hn0]⟩
    · have h1 : t ((kₙ : ℕ) + 1) = 1 := by simp [kₙ, Nat.sub_add_cancel hnpos, htn]
      rw [← hnextₙ, ← hright kₙ s hs, h1]
      refine hH kₙ ⟨hs, ?_, h1.ge⟩
      exact (htI _ kₙ.2.le).2
  -- the new loop
  let a : F := ⟨H (1, 0), hHF _ ⟨⟨zero_le_one, le_rfl⟩, le_rfl, zero_le_one⟩⟩
  let f₀ : C(I, F) := ⟨fun u ↦ p u, p.continuous⟩
  let f₁ : C(I, F) := ⟨fun u ↦ ⟨H (1, u), hHF _ ⟨⟨zero_le_one, le_rfl⟩, u.2⟩⟩,
    (hHc.comp_continuous (by fun_prop) fun u ↦ ⟨⟨zero_le_one, le_rfl⟩, u.2⟩).subtype_mk _⟩
  let Φ : f₀.Homotopy f₁ :=
    { toFun := fun z ↦ ⟨H (z.1, z.2), hHF _ ⟨z.1.2, z.2.2⟩⟩
      continuous_toFun := (hHc.comp_continuous (by fun_prop) fun z ↦ ⟨z.1.2, z.2.2⟩).subtype_mk _
      map_zero_left := fun u ↦ Subtype.ext ((hH0 u u.2).trans (by simp [f₀, p.extend_apply u.2]))
      map_one_left := fun u ↦ rfl }
  let id01 : Path (0 : I) 1 := { toFun := id, source' := rfl, target' := rfl }
  have hsrc : f₀ 0 = x := p.source
  have htgt : f₀ 1 = x := p.target
  have hf1 : f₁ 1 = a := Subtype.ext (((hends 1 ⟨zero_le_one, le_rfl⟩).2).trans
    (hends 1 ⟨zero_le_one, le_rfl⟩).1.symm)
  let q : Path a a := (id01.map (map_continuous f₁)).cast rfl hf1.symm
  let cpath : Path x a := (Φ.evalAt 0).cast hsrc.symm rfl
  refine ⟨a, q, cpath, ?_, ?_, fun u ↦ ?_⟩
  · have h := Path.Homotopic.map_trans_evalAt Φ id01
    have heq : Φ.evalAt 1 = cpath.cast htgt hf1 := by
      ext s
      change H (s, 1) = H (s, 0)
      rw [(hends s s.2).1, (hends s s.2).2]
    rw [heq] at h
    exact h
  · obtain ⟨G, hG, hGeq⟩ : ∃ G : ℝ → M, IsPLMapOn (𝓡∂ 3) G (⋃ k : Fin n, Icc (t k) (t (k + 1))) ∧
        ∀ k : Fin n, EqOn G (fun u ↦ H (1, u)) (Icc (t k) (t (k + 1))) := by
      refine exists_isPLMapOn_glue (fun _ ↦ isClosed_Icc) (fun k ↦ ?_) (fun _ _ _ _ _ ↦ rfl)
      let L : ℝ →ᴬ[ℝ] Fin 2 → ℝ := ((ContinuousLinearMap.id ℝ ℝ).smulRight
        ((n : ℝ) • (a₁ k 1 - a₀ k 1))).toContinuousAffineMap.comp
          (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ (t k)) +
        ContinuousAffineMap.const ℝ ℝ (a₀ k 1)
      have hL : ∀ u, L u = (1 - τ k u) • a₀ k 1 + τ k u • a₁ k 1 := fun u ↦ by
        simp [L, τ, smul_sub, smul_smul, sub_smul]
        module
      have h0 := hgball k _ (hc1' k)
      have h1 : a₁ k 1 ∈ ball (0 : Fin 2 → ℝ) 1 := by
        refine hgball k _ ?_
        have := hc1 (next k)
        rwa [(hnext k).1] at this
      have hτI : ∀ u ∈ Icc (t k) (t (k + 1)), τ k u ∈ Icc (0 : ℝ) 1 := fun u hu ↦
        ⟨mul_nonneg (sub_nonneg.2 hu.1) hn0.le, by
          rw [← hτ1 k]; exact mul_le_mul_of_nonneg_right (by linarith [hu.2]) hn0.le⟩
      have hLball : MapsTo L (Icc (t k) (t (k + 1))) (ball 0 1) := fun u hu ↦ by
        rw [hL]
        exact convex_ball 0 1 h0 h1 (by linarith [(hτI u hu).2]) (hτI u hu).1 (sub_add_cancel _ _)
      refine (((hQ (y k)).1.comp_affine L fun u hu ↦ hopen (hLball hu))).congr fun u hu ↦ ?_
      have hz : ((1 : ℝ), u) ∈ slab k := ⟨⟨zero_le_one, le_rfl⟩, hu⟩
      simp only [hH k hz, coord, Function.comp_apply, sub_self, zero_smul, zero_add, ← hL]
      rw [squareClamp_of_mem (hopen (hLball hu))]
    refine (hG.mono fun u hu ↦ mem_iUnion.2 (hcover u hu)).congr fun u hu ↦ ?_
    obtain ⟨k, hk⟩ := hcover u hu
    rw [hGeq k hk, q.extend_apply hu]
    rfl
  · obtain ⟨k, hk⟩ := hcover u u.2
    change F ∈ 𝓝[_] H (1, (u : ℝ))
    rw [hH k ⟨⟨zero_le_one, le_rfl⟩, hk⟩]
    have hmem : coord k (1, u) ∈ ball (0 : Fin 2 → ℝ) 1 := by
      have h0 := hgball k _ (hc1' k)
      have h1 : a₁ k 1 ∈ ball (0 : Fin 2 → ℝ) 1 := by
        refine hgball k _ ?_
        have := hc1 (next k)
        rwa [(hnext k).1] at this
      have hconv : (1 - τ k u) • a₀ k 1 + τ k u • a₁ k 1 ∈ ball (0 : Fin 2 → ℝ) 1 :=
        convex_ball 0 1 h0 h1
          (sub_nonneg.2 (by
            rw [← hτ1 k]; exact mul_le_mul_of_nonneg_right (by linarith [hk.2]) hn0.le))
          (mul_nonneg (sub_nonneg.2 hk.1) hn0.le) (sub_add_cancel _ _)
      simp only [coord, sub_self, zero_smul, zero_add]
      rwa [squareClamp_of_mem (hopen hconv)]
    exact mem_of_superset (hO (y k) _ hmem univ isOpen_univ (mem_univ _))
      ((image_mono (inter_subset_left.trans hopen)).trans (hQF _))

/-- If a piecewise-linear surface in the boundary of a 3-manifold is not π₁-injective, a singular
disc has a piecewise-linear rim off the rim of the surface and not null-homotopic in it. -/
theorem exists_singular_disc (hFM : F ⊆ (𝓡∂ 3).boundary M) (hF : IsPLSurface (𝓡∂ 3) F) (x : F)
    (hker : ¬ Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, M)) x)) :
    ∃ f : (Fin 2 → ℝ) → M, ContinuousOn f (plBall 2) ∧ IsPLMapOn (𝓡∂ 3) f (plSphere 1) ∧
      (∀ w : plSphere 1, F ∈ 𝓝[(𝓡∂ 3).boundary M] f w) ∧
      ∃ γ : C(plSphere 1, F), (∀ w : plSphere 1, (γ w : M) = f w) ∧ ¬ γ.Nullhomotopic := by
  obtain ⟨e, he, he1⟩ : ∃ e, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, M))
      x e = 1 ∧ e ≠ 1 := by
    by_contra! h
    exact hker ((injective_iff_map_eq_one _).2 h)
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath e)
  obtain ⟨a, q, c, hpq, hqPL, hqF⟩ := exists_loop_off_rim hFM hF p
  have hval : Continuous (Subtype.val : F → M) := continuous_subtype_val
  have hqM : (q.map hval).Homotopic (Path.refl (a : M)) := by
    have h0 : (p.map hval).Homotopic (Path.refl (x : M)) := by
      refine Path.Homotopic.Quotient.eq.1 ?_
      have := he
      rw [show e = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) from hp.symm] at this
      exact this
    have h1 := hpq.map ⟨Subtype.val, hval⟩
    simp only [ContinuousMap.coe_mk, Path.map_trans] at h1
    refine Path.Homotopic.Quotient.eq.1 ?_
    have e1 := Path.Homotopic.Quotient.eq.2 h1
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 h0,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans] at e1
    have := congrArg (fun r ↦ (Path.Homotopic.Quotient.mk (c.map hval)).symm.trans r) e1
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at this
    exact this.symm
  have hqne : ¬ q.Homotopic (Path.refl a) := fun h ↦ he1 <| by
    rw [show e = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) from hp.symm]
    have e1 := Path.Homotopic.Quotient.eq.2 hpq
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 h,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at e1
    have := congrArg (fun r ↦ r.trans (Path.Homotopic.Quotient.mk c).symm) e1
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at this
    exact this
  obtain ⟨f, γ, hfγ, hγn, hγside, hγbot⟩ :=
    exists_square_of_map_homotopic_refl (P := ⟨Subtype.val, hval⟩) hqM hqne
  have hside : ∀ w ∈ plSphere 1, w 1 ≠ -1 → f w = a := fun w hw h ↦
    (hfγ ⟨w, hw⟩).trans (congrArg Subtype.val (hγside ⟨w, hw⟩ h))
  have hbot : ∀ w ∈ plSphere 1, w 1 = -1 → f w = (q.extend ((w 0 + 1) / 2) : M) := fun w hw h ↦
    (hfγ ⟨w, hw⟩).trans (congrArg Subtype.val (hγbot ⟨w, hw⟩ h))
  have hfF : ∀ w ∈ plSphere 1, F ∈ 𝓝[(𝓡∂ 3).boundary M] f w := by
    intro w hw
    by_cases h : w 1 = -1
    · rw [hbot w hw h]
      simpa [Path.extend, IccExtend] using hqF _
    · rw [hside w hw h]
      simpa using hqF 0
  refine ⟨f, f.continuous.continuousOn, ?_, fun w ↦ hfF w w.2, γ, fun w ↦ (hfγ w).symm, hγn⟩
  let s : Bool → Set (Fin 2 → ℝ) := fun b ↦
    if b then {w | w ∈ plSphere 1 ∧ w 1 = -1}
    else {w | w ∈ plBall 2 ∧ (w 1 = 1 ∨ |w 0| = 1)}
  have hball : IsClosed (plBall 2) := by
    simp only [plBall, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  have hconst : ∀ S : Set (Fin 2 → ℝ), IsPLMapOn (𝓡∂ 3) (fun _ ↦ (a : M)) S := fun S ↦
    isPLMapOn_of_chart (chart_mem_atlas _ (a : M)) (fun _ _ ↦ mem_chart_source _ _)
      continuousOn_const ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ _
        (extChartAt (𝓡∂ 3) (a : M) a)) S).congr fun _ _ ↦ rfl)
  have : Nonempty M := ⟨x⟩
  obtain ⟨G, hG, hGeq⟩ : ∃ G : (Fin 2 → ℝ) → M, IsPLMapOn (𝓡∂ 3) G (⋃ b, s b) ∧
      ∀ b, EqOn G f (s b) := exists_isPLMapOn_glue (g := fun _ ↦ f)
    (fun b ↦ by
      cases b
      · exact hball.inter ((isClosed_eq (by fun_prop) continuous_const).union
          (isClosed_eq (by fun_prop) continuous_const))
      · refine (IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const))
        simp only [plSphere, Set.ofPred_and, Set.ofPred_exists]
        exact hball.inter (isClosed_iUnion_of_finite fun i ↦
          isClosed_eq (by fun_prop) continuous_const))
    (fun b ↦ by
      cases b
      · refine (hconst _).congr fun w hw ↦ ?_
        simp only [s, Bool.false_eq_true, if_false, mem_ofPred_eq] at hw
        by_cases h : w 1 = -1
        · have h0 := hw.2.resolve_left (by rw [h]; norm_num)
          rw [hbot w ⟨hw.1, 0, h0⟩ h]
          rcases (abs_eq zero_le_one).1 h0 with h0 | h0 <;> norm_num [h0]
        · refine hside w ⟨hw.1, ?_⟩ h
          rcases hw.2 with h' | h'
          · exact ⟨1, by simp [h']⟩
          · exact ⟨0, h'⟩
      · refine (hqPL.comp_affine ((2 : ℝ)⁻¹ • ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 2 ↦ ℝ) 0).toContinuousAffineMap +
          ContinuousAffineMap.const ℝ (Fin 2 → ℝ) (1 : ℝ))) fun w hw ↦ ?_).congr fun w hw ↦ ?_
        · obtain ⟨h1, h2⟩ := abs_le.1 (hw.1.1 0)
          simp only [mem_Icc]
          constructor <;> simp <;> linarith
        · rw [hbot w hw.1 hw.2]
          simp [div_eq_inv_mul, mul_add]) fun _ _ _ _ _ ↦ rfl
  have hcov : plSphere 1 ⊆ ⋃ b, s b := fun w hw ↦ by
    by_cases h : w 1 = -1
    · exact mem_iUnion.2 ⟨true, hw, h⟩
    · obtain ⟨i, hi⟩ := hw.2
      refine mem_iUnion.2 ⟨false, hw.1, ?_⟩
      fin_cases i
      · exact .inr hi
      · exact .inl (((abs_eq zero_le_one).1 hi).resolve_right h)
  refine (hG.mono hcov).congr fun w hw ↦ ?_
  obtain ⟨b, hb⟩ := mem_iUnion.1 (hcov hw)
  exact (hGeq b hb).symm

end Canon
