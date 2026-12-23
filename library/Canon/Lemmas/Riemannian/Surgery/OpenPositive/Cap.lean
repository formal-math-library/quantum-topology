/-
Bicollared spheres in an open manifold of positive sectional curvature bound balls.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Chart
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Product
import Canon.Lemmas.Riemannian.Surgery.OpenPositive.Cells
import Canon.Lemmas.Schoenflies.Bounded

/-!
# Spheres in open manifolds of positive curvature bound balls

A bicollared sphere whose middle lies in an open cell bounds a compact ball by the generalized
Schoenflies theorem, and the ball contains exactly one of the two sides of the collar.  In a
complete noncompact manifold of positive sectional curvature every compact set lies in an open
cell, so this holds for every bicollared sphere, in particular for the middle sphere of a neck.

* `NecksCaps.exists_isBallWith_of_bicollar`: the topological statement.
* `Riemannian.exists_isBallWith_of_bicollar`: bicollared spheres in open manifolds of positive
  curvature.
* `Riemannian.Surgery.IsNeck.exists_isBallWith_middle`: the cap cut off by a neck.
-/

open Bundle Set Filter Metric Topology
open scoped Manifold ContDiff ENNReal Real

set_option maxSynthPendingDepth 6

namespace NecksCaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]

omit [NormedSpace ℝ E] in
/-- A collar whose middle lies in an open set has a thinner collar with the same middle inside
that set. -/
theorem exists_thin_collar [ProperSpace E] {c : sphere (0 : E) 1 × ℝ → X} (hc : IsOpenEmbedding c)
    {U : Set X} (hU : IsOpen U) (hmid : ∀ s, c (s, 0) ∈ U) :
    ∃ c' : sphere (0 : E) 1 × ℝ → X, IsOpenEmbedding c' ∧ range c' ⊆ U ∧
      ∀ s, c' (s, 0) = c (s, 0) := by
  obtain ⟨V, W, -, hW, hV, h0, hVW⟩ := generalized_tube_lemma
    (isCompact_univ (X := sphere (0 : E) 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hU.preimage hc.continuous) (fun q hq => by
      obtain ⟨s, t⟩ := q
      obtain rfl : t = 0 := hq.2
      exact hmid s)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW 0 (h0 rfl)
  have ha : δ / π ≠ 0 := by positivity
  let h : ℝ → ℝ := fun t => δ / π * Real.arctan t
  have hh : IsOpenEmbedding h :=
    (Homeomorph.mulLeft₀ _ ha).isOpenEmbedding.comp
      (Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl)
  refine ⟨fun q => c (q.1, h q.2), hc.comp (IsOpenEmbedding.id.prodMap hh), ?_, fun s => ?_⟩
  · rintro _ ⟨⟨s, t⟩, rfl⟩
    refine hVW ⟨hV (mem_univ s), hball (mem_ball_zero_iff.2 ?_)⟩
    have h1 : |Real.arctan t| < π / 2 :=
      abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have h2 : δ / π * (π / 2) = δ / 2 := by field_simp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < δ / π)]
    nlinarith [mul_lt_mul_of_pos_left h1 (by positivity : 0 < δ / π)]
  · simp [h]

/-- **A bicollared sphere in an open cell bounds a ball on one side.** If the middle of an open
embedding of `S × ℝ` lies in the range of an open embedding of the vector space, then it is the
rim of a compact ball in that range which contains one closed side of the collar and misses the
other side. -/
theorem exists_isBallWith_of_bicollar [T2Space X] [FiniteDimensional ℝ E]
    (hE : 1 < Module.rank ℝ E) {c : sphere (0 : E) 1 × ℝ → X} (hc : IsOpenEmbedding c)
    {ψ : E → X} (hψ : IsOpenEmbedding ψ) (hmid : ∀ s, c (s, 0) ∈ range ψ) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ range ψ ∧ IsBallWith E K (range fun s => c (s, 0)) ∧
      ((c '' (univ ×ˢ Iic (0 : ℝ)) ⊆ K ∧ Disjoint (c '' (univ ×ˢ Ioi (0 : ℝ))) K) ∨
        (c '' (univ ×ˢ Ici (0 : ℝ)) ⊆ K ∧ Disjoint (c '' (univ ×ˢ Iio (0 : ℝ))) K)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hE)
  obtain ⟨c', hc', hc'U, hc'0⟩ := exists_thin_collar hc hψ.isOpen_range hmid
  choose d hd using fun q => hc'U (mem_range_self q)
  have hd' : IsOpenEmbedding d := IsOpenEmbedding.of_comp d hψ (by
    rwa [show ψ ∘ d = c' from funext hd])
  obtain ⟨f, hf, hfo, hfs⟩ := Schoenflies.exists_ball_of_bicollar hE hd'
  set m : Set X := range fun s => c (s, 0)
  set K : Set X := range (ψ ∘ f)
  set U : Set X := ψ '' (f '' {x | ‖(x : E)‖ < 1})
  have hb : IsEmbedding (ψ ∘ f) := hψ.isEmbedding.comp hf
  have hrim : (ψ ∘ f) '' {x | ‖(x : E)‖ = 1} = m := by
    rw [image_comp, hfs, ← range_comp]
    exact congrArg range (funext fun s => (hd _).trans (hc'0 s))
  have hball : IsBallWith E K m := by
    refine ⟨ψ ∘ f, hb, rfl, ?_⟩
    rw [← hrim]
    ext x
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.1 θ.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, mem_sphere_zero_iff_norm.2 hy⟩, rfl⟩
  have hKc : IsCompact K := isCompact_range hb.continuous
  have hU : IsOpen U := hψ.isOpenMap _ hfo
  have hUK : U ⊆ K := by
    rw [show U = (ψ ∘ f) '' {x | ‖(x : E)‖ < 1} from (image_comp ψ f _).symm]
    exact image_subset_range _ _
  have hmK : m ⊆ K := hrim ▸ image_subset_range _ _
  have hKU : K ⊆ U ∪ m := by
    rintro _ ⟨y, rfl⟩
    rcases (mem_closedBall_zero_iff.1 y.2).lt_or_eq with hy | hy
    · exact Or.inl ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    · exact Or.inr (hrim ▸ ⟨y, hy, rfl⟩)
  have hUm : Disjoint U m := by
    rw [← hrim, show U = (ψ ∘ f) '' {x | ‖(x : E)‖ < 1} from (image_comp ψ f _).symm,
      disjoint_image_iff hb.injective, disjoint_left]
    exact fun y h1 h2 => (show ‖(y : E)‖ < 1 from h1).ne h2
  -- each open side of the collar is connected and avoids the middle
  have hside : ∀ I : Set ℝ, IsConnected I → (0 : ℝ) ∉ I →
      c '' (univ ×ˢ I) ⊆ U ∨ Disjoint (c '' (univ ×ˢ I)) K := fun I hI h0 => by
    have : ConnectedSpace (sphere (0 : E) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere hE 0 zero_le_one)
    have hcon : IsPreconnected (c '' (univ ×ˢ I)) :=
      ((isConnected_univ.prod hI).image c hc.continuous.continuousOn).isPreconnected
    have havoid : Disjoint (c '' (univ ×ˢ I)) m := disjoint_left.2 fun x hx hxm => by
      obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hx
      obtain ⟨s, hs⟩ := hxm
      have h : (s, (0 : ℝ)) = q := hc.injective hs
      exact h0 (by rwa [← h] at hq)
    have hcover : c '' (univ ×ˢ I) ⊆ U ∪ Kᶜ := fun x hx => by
      by_cases hxK : x ∈ K
      · exact Or.inl ((hKU hxK).resolve_right (disjoint_left.1 havoid hx))
      · exact Or.inr hxK
    rcases hcon.subset_or_subset hU hKc.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left hUK) hcover with h | h
    · exact Or.inl h
    · exact Or.inr (disjoint_left.2 fun x hx => h hx)
  have hmid0 : ∀ s, c (s, 0) ∈ m := fun s => ⟨s, rfl⟩
  have hsplit : ∀ q, c q ∈ c '' (univ ×ˢ Iio (0 : ℝ)) ∨ c q ∈ m ∨
      c q ∈ c '' (univ ×ˢ Ioi (0 : ℝ)) := by
    rintro ⟨s, t⟩
    rcases lt_trichotomy t 0 with h | rfl | h
    exacts [Or.inl ⟨(s, t), ⟨mem_univ _, h⟩, rfl⟩, Or.inr (Or.inl (hmid0 s)),
      Or.inr (Or.inr ⟨(s, t), ⟨mem_univ _, h⟩, rfl⟩)]
  -- a ball is not open, so not both sides are inside
  have hnot : ¬ range c ⊆ K := fun hcK => by
    have hopen : IsOpen K := by
      rw [show K = U ∪ range c from subset_antisymm
        (hKU.trans (union_subset_union_right _ (range_comp_subset_range _ _)))
        (union_subset hUK hcK)]
      exact hU.union hc.isOpen_range
    have hfo' : IsOpen (range f) := by
      have := hopen.preimage hψ.continuous
      rwa [show K = ψ '' range f from range_comp ψ f, preimage_image_eq _ hψ.injective] at this
    have hfu : range f = univ :=
      IsClopen.eq_univ ⟨(isCompact_range hf.continuous).isClosed, hfo'⟩
        ⟨f ⟨0, mem_closedBall_self zero_le_one⟩, mem_range_self _⟩
    exact noncompact_univ E (hfu ▸ isCompact_range hf.continuous)
  -- the rim is approached from inside, so not both sides are outside
  have hmeet : ∃ q, c q ∈ U := by
    obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
    let y : closedBall (0 : E) 1 := ⟨v, mem_closedBall_zero_iff.2 hv.le⟩
    have hy : ψ (f y) ∈ range c := by
      have : ψ (f y) ∈ m := hrim ▸ ⟨y, hv, rfl⟩
      obtain ⟨s, hs⟩ := this
      exact ⟨_, hs⟩
    have hcl : y ∈ closure {x : closedBall (0 : E) 1 | ‖(x : E)‖ < 1} := by
      rw [closure_subtype]
      refine closure_mono (s := ball (0 : E) 1) (fun z hz => ?_) ?_
      · exact ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩
      · rw [closure_ball _ one_ne_zero]
        exact y.2
    obtain ⟨z, ⟨q, hq⟩, hz⟩ := mem_closure_iff.1 hcl ((ψ ∘ f) ⁻¹' range c)
      (hc.isOpen_range.preimage hb.continuous) hy
    exact ⟨q, hq ▸ ⟨_, ⟨z, hz, rfl⟩, rfl⟩⟩
  refine ⟨K, hKc, range_comp_subset_range _ _, hball, ?_⟩
  rcases hside _ (isConnected_Iio (a := 0)) (by simp) with hn | hn <;>
    rcases hside _ (isConnected_Ioi (a := 0)) (by simp) with hp | hp
  · refine absurd ?_ hnot
    rintro _ ⟨q, rfl⟩
    rcases hsplit q with h | h | h
    exacts [hUK (hn h), hmK h, hUK (hp h)]
  · refine Or.inl ⟨?_, hp⟩
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    rcases (show t ≤ 0 from ht).lt_or_eq with h | rfl
    exacts [hUK (hn ⟨(s, t), ⟨mem_univ _, h⟩, rfl⟩), hmK (hmid0 s)]
  · refine Or.inr ⟨?_, hn⟩
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    rcases (show 0 ≤ t from ht).lt_or_eq with h | rfl
    exacts [hUK (hp ⟨(s, t), ⟨mem_univ _, h⟩, rfl⟩), hmK (hmid0 s)]
  · obtain ⟨q, hq⟩ := hmeet
    rcases hsplit q with h | h | h
    exacts [absurd (hUK hq) (disjoint_left.1 hn h), absurd h (disjoint_left.1 hUm hq),
      absurd (hUK hq) (disjoint_left.1 hp h)]

end NecksCaps

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [ProperSpace M]
  [NoncompactSpace M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
  (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))

include hd

/-- **Spheres bound balls.** In a complete noncompact manifold of positive sectional curvature
of dimension at least two, a bicollared sphere is the rim of a compact ball which contains one
closed side of the collar and misses the other side. -/
theorem exists_isBallWith_of_bicollar (hE : 1 < Module.rank ℝ E)
    (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ u v : E, LinearIndependent ℝ ![u, v] →
      0 < sectionalCurvature (chartMetric g.inner e) y u v)
    {c : sphere (0 : E) 1 × ℝ → M} (hc : IsOpenEmbedding c) :
    ∃ K : Set M, IsCompact K ∧ NecksCaps.IsBallWith E K (range fun s => c (s, 0)) ∧
      ((c '' (univ ×ˢ Iic (0 : ℝ)) ⊆ K ∧ Disjoint (c '' (univ ×ˢ Ioi (0 : ℝ))) K) ∨
        (c '' (univ ×ˢ Ici (0 : ℝ)) ⊆ K ∧ Disjoint (c '' (univ ×ˢ Iio (0 : ℝ))) K)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨ψ, hψ, -, hsub⟩ := exists_openCell_of_isCompact g hd hK
    (isCompact_range (f := fun s : sphere (0 : E) 1 => c (s, 0))
      (hc.continuous.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨K, hKc, -, h⟩ :=
    NecksCaps.exists_isBallWith_of_bicollar hE hc hψ fun s => hsub ⟨s, rfl⟩
  exact ⟨K, hKc, h⟩

end Riemannian

namespace Riemannian.Surgery

open Coord (Space)
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {M : Type*} [MetricSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {ε Q : ℝ} {φ : Space 3 → M}

omit [MetricSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] in
/-- The chart at shift zero carries the height zero to the middle sphere. -/
theorem neckChart_zero (φ : Space 3 → M) (v : sphere (0 : Space 3) 1) :
    neckChart ε 0 φ (v, 0) = φ v := by
  simp [neckChart, neckHeight]

/-- **A neck in an open manifold of positive curvature cuts off a cap.** The middle sphere of the
neck is the rim of a compact ball which contains one closed half of the neck and misses the other
open half. -/
theorem IsNeck.exists_isBallWith_middle [ProperSpace M] [NoncompactSpace M]
    (h : IsNeck g ε Q φ) (hε : ε < 2)
    (g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g'.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    (hK : ∀ e ∈ atlas (Space 3) M, ∀ y ∈ e.target, ∀ u v : Space 3,
      LinearIndependent ℝ ![u, v] → 0 < sectionalCurvature (chartMetric g'.inner e) y u v) :
    ∃ K : Set M, IsCompact K ∧
      NecksCaps.IsBallWith (Space 3) K (φ '' sphere (0 : Space 3) 1) ∧
      ((φ '' (shell 3 ε⁻¹ ∩ {x | ‖x‖ ≤ 1}) ⊆ K ∧
          Disjoint (φ '' (shell 3 ε⁻¹ ∩ {x | 1 < ‖x‖})) K) ∨
        (φ '' (shell 3 ε⁻¹ ∩ {x | 1 ≤ ‖x‖}) ⊆ K ∧
          Disjoint (φ '' (shell 3 ε⁻¹ ∩ {x | ‖x‖ < 1})) K)) := by
  have hε0 := h.quality_pos
  set a := 2 / (π * ε) with ha_def
  have ha : 0 < a := by positivity
  -- the point of the chart over a point of the shell, and the sign of its height
  have hpre : ∀ x ∈ shell 3 ε⁻¹, ∃ q : sphere (0 : Space 3) 1 × ℝ,
      neckChart ε 0 φ q = φ x ∧ Real.exp (neckHeight ε 0 q.2) = ‖x‖ := fun x hx => by
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (ne_zero_of_mem_shell hx)
    have hv : ‖x‖⁻¹ • x ∈ sphere (0 : Space 3) 1 := mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne'])
    have hs : |Real.log ‖x‖| < ε⁻¹ :=
      abs_lt.2 ⟨(Real.lt_log_iff_exp_lt hx0).2 hx.1, (Real.log_lt_iff_lt_exp hx0).2 hx.2⟩
    refine ⟨(⟨_, hv⟩, 0 + a * Real.tan (Real.log ‖x‖ / a)), ?_, ?_⟩
    · rw [neckChart_tan hε0 0 hs, Real.exp_log hx0, smul_inv_smul₀ hx0.ne']
    · rw [neckHeight_tan hε0 0 hs, Real.exp_log hx0]
  have hsign : ∀ t : ℝ, (1 < Real.exp (neckHeight ε 0 t) ↔ 0 < t) ∧
      (Real.exp (neckHeight ε 0 t) < 1 ↔ t < 0) := fun t => by
    have e : neckHeight ε 0 t = a * Real.arctan (t / a) := by simp [neckHeight, ha_def]
    rw [e, Real.one_lt_exp_iff, Real.exp_lt_one_iff, mul_pos_iff_of_pos_left ha,
      ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left ha, neg_pos, Real.arctan_pos,
      Real.arctan_lt_zero, div_pos_iff_of_pos_right ha, div_lt_iff₀ ha, zero_mul]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hrank : 1 < Module.rank ℝ (Space 3) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨K, hKc, hball, hsides⟩ := Riemannian.exists_isBallWith_of_bicollar g' hd hrank hK
    (h.isOpenEmbedding_neckChart hε 0)
  have hmid : (range fun s => neckChart ε 0 φ (s, 0)) = φ '' sphere (0 : Space 3) 1 := by
    rw [image_eq_range]
    exact congrArg range (funext fun s => neckChart_zero φ s)
  refine ⟨K, hKc, hmid ▸ hball, hsides.imp (fun ⟨h1, h2⟩ => ⟨?_, ?_⟩) (fun ⟨h1, h2⟩ => ⟨?_, ?_⟩)⟩
  · rintro _ ⟨x, ⟨hx, hx1⟩, rfl⟩
    obtain ⟨q, hq, hqe⟩ := hpre x hx
    exact hq ▸ h1 ⟨q, ⟨mem_univ _, not_lt.1 fun hlt =>
      (show ‖x‖ ≤ 1 from hx1).not_gt (hqe ▸ (hsign q.2).1.2 hlt)⟩, rfl⟩
  · refine h2.mono_left ?_
    rintro _ ⟨x, ⟨hx, hx1⟩, rfl⟩
    obtain ⟨q, hq, hqe⟩ := hpre x hx
    exact hq ▸ ⟨q, ⟨mem_univ _, (hsign q.2).1.1 (hqe ▸ hx1)⟩, rfl⟩
  · rintro _ ⟨x, ⟨hx, hx1⟩, rfl⟩
    obtain ⟨q, hq, hqe⟩ := hpre x hx
    exact hq ▸ h1 ⟨q, ⟨mem_univ _, not_lt.1 fun hlt =>
      (show 1 ≤ ‖x‖ from hx1).not_gt (hqe ▸ (hsign q.2).2.2 hlt)⟩, rfl⟩
  · refine h2.mono_left ?_
    rintro _ ⟨x, ⟨hx, hx1⟩, rfl⟩
    obtain ⟨q, hq, hqe⟩ := hpre x hx
    exact hq ▸ ⟨q, ⟨mem_univ _, (hsign q.2).2.1 (hqe ▸ hx1)⟩, rfl⟩

end Riemannian.Surgery
