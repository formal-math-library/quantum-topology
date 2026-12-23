/-
The parts of a surface in a plug, between the zeros of a field and the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedShort
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortOrbit
import Canon.Lemmas.SeibergWitten.VortexEnd.InvertibleSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.StartPartition
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink

/-!
# The parts of a surface in a plug

A surface in a plug runs into the zeros of the field, and at late times it approaches the short
orbit. We cut it off near the zeros and near the ends of a long interval of times. What remains are
the parts on which the linearised equation is solved.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_hasParts`: the parts of a surface.
-/

open Complex Manifold Metric Set SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten

/-- The parts where a surface is simple are inner parts of larger ones. -/
private theorem simpleRegion_subset_interior {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {J : Type*} [Finite J] {T : J → LinearTube e} (k m m' : J → ℕ) {S S' r r' a a' : ℝ}
    (hS : S < S') (hr : r' < r) (ha : a' < a) (hrT : ∀ i, r' < (T i).radius) (ha1 : a' < 1) :
    simpleRegion T k m m' S r a ⊆ interior (simpleRegion T k m m' S' r' a') := fun p hp => by
  have h1 (i : J) {c c' : ℝ} (hc : c' < c) (hcT : c' < (T i).radius) (h : p.2 ∉ (T i).image c) :
      ∀ᶠ x : ℝ × Y in 𝓝 p, x.2 ∉ (T i).image c' := by
    filter_upwards [continuousAt_snd.eventually_mem (((T i).isClosed_image_le
      hcT).isOpen_compl.mem_nhds fun ⟨q, hq, hqp⟩ => h ⟨q, lt_of_le_of_lt hq hc, hqp⟩)] with x hx
    exact fun ⟨q, (hq : ‖q.2‖ < c'), hqx⟩ => hx ⟨q, hq.le, hqx⟩
  have h2 (i : J) : a' * (T i).radius < a * (T i).radius ∧ a' * (T i).radius < (T i).radius :=
    ⟨mul_lt_mul_of_pos_right ha (T i).radius_pos, mul_lt_of_lt_one_left (T i).radius_pos ha1⟩
  refine mem_interior_iff_mem_nhds.2 (Filter.eventually_all.2 fun i => ?_)
  refine (Filter.eventually_imp_distrib_left.2 fun hi => h1 i hr (hrT i) ((hp i).1 hi)).and
    ((Filter.eventually_imp_distrib_left.2 fun hi => ?_).and
      (Filter.eventually_imp_distrib_left.2 fun hi => ?_))
  · obtain h3 | h3 := lt_or_ge p.1 (-S)
    · exact (h1 i (h2 i).1 (h2 i).2 ((hp i).2.1 hi h3)).mono fun _ h _ => h
    · filter_upwards [continuousAt_fst.eventually_const_lt (show -S' < p.1 by linarith)] with x hx h
      exact absurd h hx.not_gt
  · obtain h3 | h3 := lt_or_ge S p.1
    · exact (h1 i (h2 i).1 (h2 i).2 ((hp i).2.2 hi h3)).mono fun _ h _ => h
    · filter_upwards [continuousAt_fst.eventually_lt_const (show p.1 < S' by linarith)] with x hx h
      exact absurd h hx.not_gt

namespace HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {Γ : Set (ℝ × M)}

omit [T2Space M] in
/-- Near the short orbit there are no early points of the surface, and late points are as near as we
like. -/
private theorem exists_late {R : ℝ} (hT : 0 < T) (hR : ∀ p ∈ Γ, ‖F.winding p.2‖ < 1 / 2 →
      ∃ y ∈ Icc (-R) R, ‖F.winding p.2‖ = Real.exp (2 * Real.pi / T * (y - p.1)))
    {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (hρF : ρ ≤ F.short.radius) :
    ∃ S₀ : ℝ, ∀ p ∈ Γ, ‖F.winding p.2‖ < 1 / 2 →
      -S₀ ≤ p.1 ∧ (S₀ < p.1 → ‖F.winding p.2‖ < t ∧ p.2 ∈ F.short.image ρ) := by
  obtain ⟨t', ht', h1⟩ := F.exists_forall_mem_short hρ hρF
  have hα : 0 < 2 * Real.pi / T := by positivity
  set R' := R - Real.log (min t t') / (2 * Real.pi / T) with hR'
  refine ⟨max R R', fun p hp hw => ?_⟩
  obtain ⟨y, hy, h2⟩ := hR p hp hw
  refine ⟨?_, fun h3 => ?_⟩
  · by_contra! h3
    have h4 : 0 ≤ y - p.1 := by linarith [hy.1, le_max_left R R']
    rw [h2] at hw
    linarith [Real.one_le_exp (mul_nonneg hα.le h4)]
  · have h4 := (le_max_right _ _).trans_lt h3
    have h5 : ‖F.winding p.2‖ < min t t' := by
      rw [h2, ← Real.lt_log_iff_exp_lt (by positivity), ← lt_div_iff₀' hα]
      linarith [hy.2]
    exact ⟨h5.trans_le (min_le_left _ _), h1 _ (h5.trans_le (min_le_right _ _))⟩

/-- **The parts of a surface in a plug.** The surface `Γ` approaches the short orbit exponentially.
Between the zeros of a field, in `W`, and the ends of the interval `J` of times it has a part `Z'`,
and a smaller part `Z` which ends at the distance `L₀` from the ends of `J`. -/
theorem PlugField.exists_hasParts (hT : 0 < T)
    (hF : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (hFe : ∀ y ∈ F.short.image F.short.radius, ∀ k, e k y = F.frame k y)
    {u : (y : M) → TangentSpace (𝓡 3) y} {I : Type*} {St : StillSet he u I} {χ : I → M → ℝ}
    {W : Set M} {v : ℝ → M → Fin 3 → ℝ} {ρ : ℝ} {hρ : 0 < ρ} {hρF : ρ ≤ F.short.radius} {k k' : ℕ}
    (hk : 1 < k → 1 < k') (hW : IsOpen W) (hStW : St.carrier ⊆ W)
    (hSt : Disjoint St.carrier (F.short.image ρ)) {R : ℝ}
    (hR : ∀ p ∈ Γ, ‖F.winding p.2‖ < 1 / 2 →
      ∃ y ∈ Icc (-R) R, ‖F.winding p.2‖ = Real.exp (2 * Real.pi / T * (y - p.1)))
    (hΓ : ∀ p ∈ Γ, p.2 ∈ W → ∃ j, ∀ᶠ y in 𝓝 p.2, χ j y = 1) {n : ℕ}
    {b₀ : Fin n → ℝ → ℝ} {θ : Fin n → M → Fin 3 → ℝ} (hθ : ∀ i, HasCompactSupport (b₀ i) ∧
      ∀ y ∈ tsupport (θ i), F.winding y ≠ 0 ∧ y ∉ W ∧ ∀ j, χ j y = 0) {t : ℝ} (ht : 0 < t)
    (L₀ : ℝ) :
    let T' (_ : Unit) : LinearTube e := (F.short.congr hFe).shrink hρ hρF
    ∃ l₁ : ℝ, ∀ l L : ℝ, 0 ≤ l → l + l₁ ≤ L → ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ r, 0 < r →
      r ≤ r₀ → ∃ (J : Set ℝ) (W' : Set M) (Z Z' : Set (ℝ × M)), IsOpen J ∧ J.OrdConnected ∧
        Icc (-S) S ⊆ J ∧
        (∀ p, p.2 ∉ W → p.1 ∈ J → p ∈ Γ ∨ t ≤ ‖F.winding p.2‖ → p ∈ Z') ∧
        (∀ p ∈ Γ, p.2 ∉ W → t ≤ ‖F.winding p.2‖ → p ∈ Z') ∧
        ((1 < k ∧ ∀ s x, (x, F.short (s, 0)) ∉ Z') ∨
          (k ≤ 1 ∧ ∀ s, ∀ x ∈ J, (x, F.short (s, 0)) ∈ Z')) ∧
        (∀ p ∈ Z, p ∈ Γ ∨ F.winding p.2 = 0 → (∀ j, ¬∀ᶠ y in 𝓝 p.2, χ j y = 1) ∧
          (p.2 ∈ F.short.image F.short.radius → Icc (p.1 - L₀) (p.1 + L₀) ⊆ J)) ∧ IsClosed Z ∧
        ∀ σ : ℝ → M → ℍ[ℝ], (∀ p ∈ simpleRegion T' (fun _ => k) (fun _ => k) (fun _ => k') (S + L) r
          (1 / 2) \ {p | p.2 ∈ interior St.carrier}, σ p.1 p.2 = 0 → p ∈ Γ ∨ F.winding p.2 = 0) →
          St.HasParts χ v T' (fun _ => k) (fun _ => k) (fun _ => k') b₀ θ S l L r σ W' Z Z' := by
  intro T'
  have hsub {x y : ℝ} (hxy : x ≤ y) : F.short.image x ⊆ F.short.image y :=
    image_mono fun _ hp => lt_of_lt_of_le hp hxy
  have hw0 (s : ℝ) : F.winding (F.short (s, 0)) = 0 := (F.winding_eq_zero_iff _).2 ⟨s, rfl⟩
  have hcore0 {x : ℝ} (hx : 0 < x) (s : ℝ) : F.short (s, 0) ∈ F.short.image x :=
    ⟨(s, 0), by simpa using hx, rfl⟩
  have hα : 0 < 2 * Real.pi / T := by positivity
  -- the numbers
  obtain ⟨S₁, hS₁⟩ := exists_late hT hR ht (ρ := ρ / 4) (by positivity) (by linarith)
  obtain ⟨S₂, hS₂⟩ := (isCompact_iUnion fun i => (hθ i).1).isBounded.exists_norm_le
  obtain ⟨w₀, hw₀, hw₀'⟩ := (isCompact_iUnion fun i =>
    (isClosed_tsupport (θ i)).isCompact).exists_forall_le'
      F.contMDiff_winding.continuous.norm.continuousOn (a := 0) fun y hy => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact norm_pos_iff.2 ((hθ i).2 y hi).1
  refine ⟨|L₀| + 3, fun l L hl hL => ⟨max S₁ S₂, fun S' hS' => ?_⟩⟩
  obtain ⟨hS₁', hS₂'⟩ : S₁ ≤ S' ∧ S₂ ≤ S' := by simpa using hS'
  have hL₀ := abs_nonneg L₀
  set c₁ := min (min t w₀) (Real.exp (2 * Real.pi / T * (-R - (S' + L))))
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨r₁, hr₁, hr₁'⟩ := F.short.exists_image_subset
    (isOpen_lt F.contMDiff_winding.continuous.norm continuous_const) (U := {y | ‖F.winding y‖ < c₁})
    fun s => by simpa [hw0] using hc₁
  refine ⟨min (r₁ / 2) (ρ / 8), lt_min (half_pos hr₁.1) (by positivity), fun r hr hr₀ => ?_⟩
  obtain ⟨hrr₁, hrρ⟩ := le_min_iff.1 hr₀
  have hnear (y : M) (hy : y ∈ F.short.image (2 * r)) : ‖F.winding y‖ < c₁ :=
    hr₁' (hsub (by linarith) hy)
  have hfar (y : M) (hy : t ≤ ‖F.winding y‖) : y ∉ F.short.image (3 / 2 * r) := fun h1 =>
    (hnear _ (hsub (by linarith) h1)).not_ge (((min_le_left _ _).trans (min_le_left _ _)).trans hy)
  have hnearΓ (p : ℝ × M) (hp : p ∈ Γ) (hy : p.2 ∈ F.short.image (2 * r)) : S' + L < p.1 := by
    have h1 := (hnear _ hy).trans_le (min_le_right _ _)
    obtain ⟨y, hy, h2⟩ := hR p hp (hF _ (hsub (by linarith) hy))
    rw [h2, Real.exp_lt_exp] at h1
    linarith [hy.1, lt_of_mul_lt_mul_left h1 hα.le]
  -- the parts of the surface
  have hreg {x r' a : ℝ} {p : ℝ × M} :
      p ∈ simpleRegion T' (fun _ => k) (fun _ => k) (fun _ => k') x r' a ↔
        (1 < k → p.2 ∉ F.short.image r') ∧ (1 < k → p.1 < -x → p.2 ∉ F.short.image (a * ρ)) ∧
          (1 < k' → x < p.1 → p.2 ∉ F.short.image (a * ρ)) := ⟨fun h => h (), fun h _ => h⟩
  let W' : Set M := W \ F.short '' {p | ‖p.2‖ ≤ ρ / 2}
  let Z' : Set (ℝ × M) := {p | p ∈ simpleRegion T' (fun _ => k) (fun _ => k) (fun _ => k')
    (S' + L - 1) (3 / 2 * r) (3 / 5) ∧ p.2 ∉ W'}
  let Z : Set (ℝ × M) := Z' ∩ (simpleRegion T' (fun _ => k) (fun _ => k) (fun _ => k') (S' + l) r
    (1 / 2) ∩ ⋂ j, {p | p.2 ∉ interior {y | χ j y = 1}})
  have hW' : IsOpen W' := hW.sdiff ((T' ()).isClosed_image_le (half_lt_self hρ))
  have hStW' : St.carrier ⊆ W' := fun y hy => ⟨hStW hy, fun ⟨p, hp, hpy⟩ =>
    disjoint_left.1 hSt hy ⟨p, lt_of_le_of_lt hp (half_lt_self hρ), hpy⟩⟩
  have hcoreW (s : ℝ) : F.short (s, 0) ∉ W' := fun h1 =>
    h1.2 ⟨(s, 0), by simpa using (half_pos hρ).le, rfl⟩
  have hclosed {x r' a : ℝ} (hr' : r' ≤ ρ) (ha : a ≤ 1) :
      IsClosed (simpleRegion T' (fun _ => k) (fun _ => k) (fun _ => k') x r' a) :=
    isClosed_simpleRegion he _ _ _ _ (fun _ => hr') ha
  have hZ' : IsClosed Z' := (hclosed (by linarith) (by norm_num)).inter
    (hW'.isClosed_compl.preimage continuous_snd)
  have hZ'i : Z' ⊆ interior (simpleRegion T' (fun _ => k) (fun _ => k) (fun _ => k') (S' + L) r
      (1 / 2) \ {p | p.2 ∈ interior St.carrier}) := fun p hp =>
    mem_interior_iff_mem_nhds.2 <| Filter.inter_mem
      (mem_interior_iff_mem_nhds.1 (simpleRegion_subset_interior _ _ _ (by linarith) (by linarith)
        (by norm_num) (fun _ => show r < ρ by linarith) (by norm_num) hp.1))
      (Filter.mem_of_superset ((St.isClosed_carrier.isOpen_compl.preimage continuous_snd).mem_nhds
        fun h => hp.2 (hStW' h)) fun x hx h => hx (interior_subset h))
  have hmem (p : ℝ × M) (hpW : p.2 ∉ W') (h1 : 1 < k → p.2 ∉ F.short.image (3 / 2 * r))
      (h2 : p.2 ∈ F.short.image (3 / 5 * ρ) →
        (1 < k → -(S' + L - 1) ≤ p.1) ∧ (1 < k' → p.1 ≤ S' + L - 1)) : p ∈ Z' :=
    ⟨hreg.2 ⟨h1, fun hk hp h3 => ((h2 h3).1 hk).not_gt hp,
      fun hk hp h3 => ((h2 h3).2 hk).not_gt hp⟩, hpW⟩
  refine ⟨{s | (1 < k → -(S' + L - 1) < s) ∧ (1 < k' → s < S' + L - 1)}, W', Z, Z', ?_,
    ⟨fun s hs s' hs' x hx => ⟨fun h1 => (hs.1 h1).trans_le hx.1,
      fun h1 => hx.2.trans_lt (hs'.2 h1)⟩⟩, fun s hs => ⟨fun _ => by linarith [hs.1],
        fun _ => by linarith [hs.2]⟩, fun p hpW hpJ hp => ?_, fun p hp hpW hpt => ?_, ?_,
    fun p hp hpΓ => ?_, ?_, fun σ hσ => ⟨hW', hStW', hZ', inter_subset_left, hZ'i, fun p hp => hp,
      fun p h0 hp hpS hpχ => ?_, fun p h0 i hi => ?_⟩⟩
  · simp only [ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun _ => isOpen_Ioi).inter
      (isOpen_iInter_of_finite fun _ => isOpen_Iio)
  · refine hmem p (fun h1 => hpW h1.1) (fun hk1 h1 => ?_) fun _ =>
      ⟨fun hk1 => (hpJ.1 hk1).le, fun hk1 => (hpJ.2 hk1).le⟩
    obtain hp | hp := hp
    · linarith [hnearΓ p hp (hsub (by linarith) h1), hpJ.2 (hk hk1)]
    · exact hfar _ hp h1
  · refine hmem p (fun h1 => hpW h1.1) (fun _ => hfar _ hpt) fun h1 => ?_
    have h2 := hS₁ p hp (hF _ (hsub (by linarith) h1))
    refine ⟨fun _ => by linarith, fun _ => not_lt.1 fun h3 => ?_⟩
    exact (h2.2 (by linarith)).1.not_ge hpt
  · obtain hk1 | hk1 := lt_or_ge 1 k
    · exact .inl ⟨hk1, fun s x h1 => (hreg.1 h1.1).1 hk1 (hcore0 (by positivity) s)⟩
    · exact .inr ⟨hk1, fun s x hx => hmem _ (hcoreW s) (fun h1 => absurd h1 hk1.not_gt)
        fun _ => ⟨fun h1 => absurd h1 hk1.not_gt, fun hk' => (hx.2 hk').le⟩⟩
  · obtain ⟨h1, -, h3⟩ := hreg.1 hp.2.1
    refine ⟨fun j h => mem_iInter.1 hp.2.2 j (mem_interior_iff_mem_nhds.2 h), fun hpF => ?_⟩
    have hJ (hk1 : 1 < k → -S' ≤ p.1) (hk2 : 1 < k' → p.1 ≤ S' + l) : Icc (p.1 - L₀) (p.1 + L₀) ⊆
        {s | (1 < k → -(S' + L - 1) < s) ∧ (1 < k' → s < S' + L - 1)} := fun x hx =>
      ⟨fun h4 => by linarith [hk1 h4, hx.1, le_abs_self L₀],
        fun h4 => by linarith [hk2 h4, hx.2, le_abs_self L₀]⟩
    obtain hpΓ | hpΓ := hpΓ
    · have h5 := hS₁ p hpΓ (hF _ hpF)
      exact hJ (fun _ => by linarith) fun hk' => not_lt.1 fun h6 =>
        h3 hk' h6 (hsub (by linarith) (h5.2 (by linarith)).2)
    · obtain ⟨s, h4⟩ := (F.winding_eq_zero_iff _).1 hpΓ
      rw [h4] at h1 h3
      exact hJ (fun hk1 => absurd (hcore0 hr s) (h1 hk1)) fun hk' => not_lt.1 fun h6 =>
        h3 hk' h6 (hcore0 (by positivity) s)
  · exact hZ'.inter ((hclosed (by linarith) (by norm_num)).inter
      (isClosed_iInter fun j => isOpen_interior.isClosed_compl.preimage continuous_snd))
  · -- the part `Z` contains the zeros where the field is not cut off
    obtain ⟨h1, h2, h3⟩ := hreg.1 hp
    refine ⟨?_, hp, mem_iInter.2 fun j h => hpχ j (mem_interior_iff_mem_nhds.1 h)⟩
    obtain h4 | h4 := hσ p ⟨hreg.2 ⟨h1, fun hk h => h2 hk (by linarith),
      fun hk h => h3 hk (by linarith)⟩, fun h => hpS (interior_subset h)⟩ h0
    · refine hmem p (fun h5 => ?_) (fun hk1 h5 => ?_) fun h5 => ?_
      · obtain ⟨j, h6⟩ := hΓ p h4 h5.1
        exact hpχ j h6
      · exact h3 (hk hk1) (by linarith [hnearΓ p h4 (hsub (by linarith) h5)])
          (hsub (by linarith) h5)
      · have h6 := hS₁ p h4 (hF _ (hsub (by linarith) h5))
        exact ⟨fun _ => by linarith, fun hk' => not_lt.1 fun h7 =>
          h3 hk' (by linarith) (hsub (by linarith) (h6.2 (by linarith)).2)⟩
    · obtain ⟨s, h4⟩ := (F.winding_eq_zero_iff _).1 h4
      rw [h4] at h1 h3
      exact hmem p (h4 ▸ hcoreW s) (fun hk1 => absurd (hcore0 hr s) (h1 hk1)) fun _ =>
        ⟨fun hk1 => absurd (hcore0 hr s) (h1 hk1), fun hk' => not_lt.1 fun h7 =>
          h3 hk' (by linarith) (hcore0 (by positivity) s)⟩
  · -- the clocks
    obtain ⟨h1, h2⟩ := mem_tsupport_of_clockNormal_ne_zero hi
    obtain ⟨-, h3, h6⟩ := (hθ i).2 _ h2
    have h4 := abs_le.1 ((hS₂ p.1 (mem_iUnion.2 ⟨i, subset_tsupport _ h1⟩)).trans hS₂')
    have h5 : p.2 ∉ F.short.image (2 * r) := fun h5 => (hnear _ h5).not_ge
      (((min_le_left _ _).trans (min_le_right _ _)).trans (hw₀' _ (mem_iUnion.2 ⟨i, h2⟩)))
    exact ⟨⟨hmem p (fun h7 => h3 h7.1) (fun _ h7 => h5 (hsub (by linarith) h7))
      fun _ => ⟨fun _ => by linarith, fun _ => by linarith⟩, hreg.2 ⟨fun _ => h5,
        fun _ h7 => absurd h7 (by linarith), fun _ h7 => absurd h7 (by linarith)⟩⟩, h6⟩

end HeegaardPlug

end SeibergWitten
