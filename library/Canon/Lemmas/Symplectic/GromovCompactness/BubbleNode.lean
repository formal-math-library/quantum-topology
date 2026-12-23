/-
One bubble and the sequences at its points of concentration.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleScale
import Canon.Lemmas.Symplectic.GromovCompactness.Local.Energy

/-!
# Bubbles

A bubble of a sequence with the amount `m` of energy concentrating at the origin is a limit of
the sequence seen at centres and scales that tend to zero: it carries, with its points of
concentration, all of `m`, its neck shrinks to the value `q` of the outer limit, and it is stable.
At each of its points the sequence seen there has again one point of concentration, on the same
side if the point is on the edge or the side is the plane, and on the plane otherwise.

## Main definition

* `Symplectic.GromovCompactness.IsBubbleNode`: the bubble.

## Main results

* `Symplectic.GromovCompactness.IsBubbleNode.comp`: subsequences.
* `Symplectic.GromovCompactness.exists_isBubbleSeq_translate`: maps translated to a point of
  concentration.
* `Symplectic.GromovCompactness.IsBubbleNode.exists_isBubbleSeq_child`: the sequence at a point.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The bubble `u` of the maps `v k` at the origin, seen at the centres `p k` and scales `δ k`,
with the points `B` of concentration of the amounts `mass`: with them it carries `m`, the amounts
on admissible points are at most `m - ħ / 2`, the neck shrinks to `q`, and it is stable. -/
structure IsBubbleNode (L : Set X) (e : X → W) (Ω : X → W →L[ℝ] W →L[ℝ] ℝ)
    (J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (ħ : ℝ)
    (S : Set (ℝ × ℝ)) (v : ℕ → ℝ × ℝ → X) (q : X) (m : ℝ) (p : ℕ → ℝ × ℝ) (δ : ℕ → ℝ)
    (u : ℝ × ℝ → X) (B : Finset (ℝ × ℝ)) (mass : ℝ × ℝ → ℝ) : Prop where
  /-- The centres are admissible. -/
  centre_mem : ∀ k, p k ∈ scalingCentres S
  /-- The scales are positive. -/
  scale_pos : ∀ k, 0 < δ k
  /-- The centres tend to the origin. -/
  tendsto_centre : Tendsto p atTop (𝓝 0)
  /-- The scales tend to zero. -/
  tendsto_scale : Tendsto δ atTop (𝓝 0)
  /-- The bubble is holomorphic on the whole side. -/
  holomorphic : IsHolomorphicOn L J₀ S univ u
  /-- Its energy is finite. -/
  energy_ne_top : energyOn Ω e S u univ ≠ ⊤
  /-- The points lie on the side. -/
  subset : (B : Set (ℝ × ℝ)) ⊆ S
  /-- Off the points the maps seen converge to it. -/
  tendsto : TendstoSmoothlyOn e S ((B : Set (ℝ × ℝ))ᶜ)
    (fun k => v k ∘ affineMap (p k) (δ k)) u
  /-- The amounts concentrate at the points. -/
  hasMassAt : ∀ z ∈ B, HasMassAt Ω e S (fun k => v k ∘ affineMap (p k) (δ k)) z (mass z)
  /-- Each amount is at least the quantum. -/
  le_mass : ∀ z ∈ B, ħ ≤ mass z
  /-- Nothing is lost. -/
  mass_eq : m = (energyOn Ω e S u univ).toReal + ∑ z ∈ B, mass z
  /-- At admissible points the amount drops by half the quantum. -/
  mass_le_sub : ∀ z ∈ B, z ∈ scalingCentres S → mass z ≤ m - ħ / 2
  /-- The bubble is stable. -/
  stable : energyOn Ω e S u univ ≠ 0 ∨ 2 ≤ B.card ∨ ∃ z ∈ B, z ∉ scalingCentres S
  /-- The neck shrinks to `q`. -/
  neck : ∀ η > 0, ∃ R : ℝ, ∃ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ S,
    R * δ k ≤ dist x (p k) → dist x (p k) ≤ ε → dist (e (v k x)) (e q) ≤ η

variable {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] in
/-- Concentration passes to subsequences. -/
theorem HasMassAt.comp_subseq {S : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {z : ℝ × ℝ} {m : ℝ}
    (h : HasMassAt Ω e S v z m) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    HasMassAt Ω e S (fun k => v (φ k)) z m := fun ε hε =>
  (h ε hε).imp fun _ hδ => ⟨hδ.1, fun r hr => hφ.eventually (hδ.2 r hr)⟩

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] in
/-- Smooth convergence passes to subsequences. -/
theorem TendstoSmoothlyOn.comp_subseq {S U : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X}
    (h : TendstoSmoothlyOn e S U v w) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoSmoothlyOn e S U (fun k => v (φ k)) w := fun j s hs x hx =>
  (h j s hs x hx).imp fun _ ht => ⟨ht.1, hφ.eventually ht.2⟩

variable {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {ħ : ℝ}
  {S : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {q : X} {m : ℝ} {p : ℕ → ℝ × ℝ} {δ : ℕ → ℝ}
  {u : ℝ × ℝ → X} {B : Finset (ℝ × ℝ)} {mass : ℝ × ℝ → ℝ}

/-- A subsequence has the same bubble. -/
theorem IsBubbleNode.comp (h : IsBubbleNode L e Ω J₀ ħ S v q m p δ u B mass) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    IsBubbleNode L e Ω J₀ ħ S (fun k => v (φ k)) q m (p ∘ φ) (δ ∘ φ) u B mass where
  centre_mem k := h.centre_mem (φ k)
  scale_pos k := h.scale_pos (φ k)
  tendsto_centre := h.tendsto_centre.comp hφ
  tendsto_scale := h.tendsto_scale.comp hφ
  holomorphic := h.holomorphic
  energy_ne_top := h.energy_ne_top
  subset := h.subset
  tendsto := h.tendsto.comp_subseq hφ
  hasMassAt z hz := (h.hasMassAt z hz).comp_subseq hφ
  le_mass := h.le_mass
  mass_eq := h.mass_eq
  mass_le_sub := h.mass_le_sub
  stable := h.stable
  neck η hη := (h.neck η hη).imp fun _ ⟨ε, hε, hk⟩ => ⟨ε, hε, hφ.eventually hk⟩

/-- No amount at a point exceeds `m`. -/
theorem IsBubbleNode.mass_le (h : IsBubbleNode L e Ω J₀ ħ S v q m p δ u B mass) (hħ : 0 ≤ ħ)
    {z : ℝ × ℝ} (hz : z ∈ B) : mass z ≤ m := by
  have h1 := Finset.single_le_sum (fun y hy => hħ.trans (h.le_mass y hy)) hz
  linarith [h.mass_eq, (ENNReal.toReal_nonneg : 0 ≤ (energyOn Ω e S u univ).toReal)]

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] in
/-- Two rescalings make one. -/
theorem affineMap_comp_translate (c z : ℝ × ℝ) (r : ℝ) :
    affineMap c r ∘ affineMap z 1 = affineMap (affineMap c r z) r := by
  funext x
  simp [affineMap, smul_add, add_assoc]

/-- About a point of a side there is a side and a square on which translation by the point
carries the one to the other: the same side at an admissible point, the plane otherwise. -/
theorem IsCurveSide.exists_side_at (hS : IsCurveSide S) {z : ℝ × ℝ} (hz : z ∈ S) :
    ∃ S', IsCurveSide S' ∧ (z ∈ scalingCentres S → S' = S) ∧
      (z ∉ scalingCentres S → S' = univ) ∧ ∃ ρ > 0, ∀ ζ ∈ ball (0 : ℝ × ℝ) ρ,
        affineMap z 1 ζ ∈ S ↔ ζ ∈ S' := by
  by_cases hc : z ∈ scalingCentres S
  · exact ⟨S, hS, fun _ => rfl, absurd hc, 1, one_pos, fun ζ _ => hc 1 one_pos ζ⟩
  · obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.1
      (mem_interior_iff_mem_nhds.1 (hS.mem_interior_of_notMem hz hc))
    refine ⟨univ, Or.inl rfl, fun h => absurd h hc, fun _ => rfl, ρ, hρ, fun ζ hζ => ?_⟩
    refine iff_of_true (hsub ?_) trivial
    simpa [affineMap, mem_ball, dist_eq_norm] using hζ

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] in
/-- Smooth convergence after a translation. -/
theorem TendstoSmoothlyOn.comp_translate {S S' U U' : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X}
    {w : ℝ × ℝ → X} (h : TendstoSmoothlyOn e S U v w) (c : ℝ × ℝ) (hU' : IsOpen U')
    (hmaps : MapsTo (affineMap c 1) U' U)
    (hside : ∀ ζ ∈ U', affineMap c 1 ζ ∈ S ↔ ζ ∈ S') (hS : UniqueDiffOn ℝ S) :
    TendstoSmoothlyOn e S' U' (fun n => v n ∘ affineMap c 1) (w ∘ affineMap c 1) := by
  intro k
  have key : ∀ (f : ℝ × ℝ → X), ∀ ζ ∈ U' ∩ S',
      iteratedFDerivWithin ℝ k (e ∘ (f ∘ affineMap c 1)) S' ζ =
        (iteratedFDerivWithin ℝ k (e ∘ f) S ∘ affineMap c 1) ζ := fun f ζ hζ => by
    rw [← Function.comp_assoc,
      iteratedFDerivWithin_comp_affine one_ne_zero hU' hside hS (e ∘ f) hζ.1 hζ.2, one_pow,
      one_smul, Function.comp_apply]
  exact (((h k).comp (affineMap c 1) (fun ζ hζ => ⟨hmaps hζ.1, (hside ζ hζ.1).2 hζ.2⟩)
    (contDiff_affineMap (n := 0)).continuous.continuousOn).congr
      fun n ζ hζ => (key (v n) ζ hζ).symm).congr_right fun ζ hζ => (key w ζ hζ).symm

variable [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **Maps translated to a point of concentration** of a limit off finitely many points have one
point of concentration, on the side `S'` of the point. -/
theorem exists_isBubbleSeq_translate [IsManifold 𝓘(ℝ, E) ∞ X] (hS : IsCurveSide S) {z : ℝ × ℝ}
    (hz : z ∈ S) {D : ℕ → Set (ℝ × ℝ)} {f : ℕ → ℝ × ℝ → X} {r : ℝ} (hr : 0 < r)
    (hf : ∀ n, IsHolomorphicOn L (J (some n)) S (D n) (f n))
    (hfD : ∀ n, closedBall z r ⊆ D n) (hfin : ∀ n, energyOn Ω e S (f n) (closedBall z r) ≠ ⊤)
    (hu : IsHolomorphicOn L (J none) S univ u)
    (hconv : TendstoSmoothlyOn e S ((B : Set (ℝ × ℝ))ᶜ) f u)
    {m : ℝ} (hm : HasMassAt Ω e S f z m) (hm0 : 0 < m) :
    ∃ (S' : Set (ℝ × ℝ)) (ρ : ℝ), (z ∈ scalingCentres S → S' = S) ∧
      (z ∉ scalingCentres S → S' = univ) ∧
      IsBubbleSeq L e Ω J S' ρ (fun n => f n ∘ affineMap z 1) (u ∘ affineMap z 1) m := by
  classical
  obtain ⟨S', hS', hin, hout, ρ₁, hρ₁, hmatch₁⟩ := hS.exists_side_at hz
  obtain ⟨ρ₂, hρ₂, hsep⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((B.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show z ∈ ((B.erase z : Finset _) : Set (ℝ × ℝ))ᶜ by simp))
  set ρ := min r (min ρ₁ ρ₂) with hρdef
  have hρ : 0 < ρ := lt_min hr (lt_min hρ₁ hρ₂)
  have hmatch : ∀ ζ ∈ ball (0 : ℝ × ℝ) ρ, affineMap z 1 ζ ∈ S ↔ ζ ∈ S' := fun ζ hζ =>
    hmatch₁ ζ (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hζ)
  have hto : ∀ ζ ∈ ball (0 : ℝ × ℝ) ρ, affineMap z 1 ζ ∈ closedBall z ρ := fun ζ hζ => by
    simpa [affineMap, mem_closedBall, dist_eq_norm] using (mem_ball_zero_iff.1 hζ).le
  have hsub : closedBall z ρ ⊆ closedBall z r := closedBall_subset_closedBall (min_le_left _ _)
  have henergy : ∀ n {A : Set (ℝ × ℝ)}, MeasurableSet A → A ⊆ ball 0 ρ →
      energyOn Ω e S' (f n ∘ affineMap z 1) A = energyOn Ω e S (f n) (affineMap z 1 '' A) :=
    fun n _ hA hAb => energyOn_comp_affine one_pos isOpen_ball hmatch hS.uniqueDiffOn
      hS'.uniqueDiffOn hS'.isClosed.measurableSet hA hAb
  refine ⟨S', ρ, hin, hout,
    { side := hS'
      pos := hρ
      holomorphic := fun n => (hf n).comp_affine one_ne_zero isOpen_ball
        (fun ζ hζ => hfD n (hsub (hto ζ hζ))) hmatch
      finite := fun n => by
        rw [henergy n measurableSet_ball Subset.rfl]
        exact ne_top_of_le_ne_top (hfin n)
          (energyOn_mono ((show affineMap z 1 '' ball 0 ρ ⊆ closedBall z ρ from image_subset_iff.2 hto).trans
            hsub))
      limit := hu.comp_affine one_ne_zero isOpen_ball (mapsTo_univ _ _) hmatch
      tendsto := hconv.comp_translate z (isOpen_ball.sdiff isClosed_singleton) (fun ζ hζ hB => ?_)
        (fun ζ hζ => hmatch ζ hζ.1) hS.uniqueDiffOn
      mass_pos := hm0
      mass := fun ε hε => ?_ }⟩
  · have hmem : affineMap z 1 ζ ∈ closedBall z ρ₂ :=
      closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _)) (hto ζ hζ.1)
    have hnot := hsep hmem
    simp only [mem_compl_iff, Finset.mem_coe, Finset.mem_erase, not_and] at hnot
    exact hnot (fun heq => hζ.2 (by simpa [affineMap] using heq)) hB
  · obtain ⟨d, hd, hmd⟩ := hm ε hε
    refine ⟨min d (ρ / 2), lt_min hd (half_pos hρ), fun s hs =>
      (hmd s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).mono fun n hn => ?_⟩
    rw [henergy n measurableSet_closedBall
      (closedBall_subset_ball (by linarith [hs.2.trans (min_le_right d (ρ / 2))])),
      affineMap_image_closedBall one_pos, one_mul, show affineMap z 1 0 = z by simp]
    exact hn

/-- **The sequence at a point of a bubble.**  Eventually the maps seen at the centres and scales,
translated to a point of concentration, have one point of concentration. -/
theorem IsBubbleNode.exists_isBubbleSeq_child (hset : IsCurveSetting L e Ω J)
    {ρ : ℝ} {w : ℝ × ℝ → X} (hv : IsBubbleSeq L e Ω J S ρ v w m) (hħ : 0 < ħ)
    (h : IsBubbleNode L e Ω (J none) ħ S v q m p δ u B mass) {z : ℝ × ℝ} (hz : z ∈ B) :
    ∃ (N : ℕ) (S' : Set (ℝ × ℝ)) (ρ' : ℝ), (z ∈ scalingCentres S → S' = S) ∧
      (z ∉ scalingCentres S → S' = univ) ∧
      IsBubbleSeq L e Ω (J ∘ Option.map fun k => k + N) S' ρ'
        (fun k => v (k + N) ∘ affineMap (affineMap (p (k + N)) (δ (k + N)) z) (δ (k + N)))
        (u ∘ affineMap z 1) (mass z) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_affine_mem_ball h.tendsto_centre h.tendsto_scale hv.pos z 1)
  have hshift : Tendsto (fun k => k + N) atTop atTop := tendsto_add_atTop_nat N
  have hfun : ∀ k, v (k + N) ∘ affineMap (affineMap (p (k + N)) (δ (k + N)) z) (δ (k + N)) =
      (v (k + N) ∘ affineMap (p (k + N)) (δ (k + N))) ∘ affineMap z 1 := fun k => by
    rw [Function.comp_assoc, affineMap_comp_translate]
  refine ⟨N, ?_⟩
  simp only [hfun]
  have hholo : ∀ k, IsHolomorphicOn L ((J ∘ Option.map fun k => k + N) (some k)) S
      (affineMap (p (k + N)) (δ (k + N)) ⁻¹' ball 0 ρ)
      (v (k + N) ∘ affineMap (p (k + N)) (δ (k + N))) := fun k =>
    hv.isHolomorphicOn_comp_affine _ (h.centre_mem _) (h.scale_pos _)
  have hsub : ∀ k, closedBall z 1 ⊆ affineMap (p (k + N)) (δ (k + N)) ⁻¹' ball 0 ρ :=
    fun k => hN _ (Nat.le_add_left N k)
  obtain ⟨S', ρ', hin, hout, hseq⟩ := exists_isBubbleSeq_translate
    (J := J ∘ Option.map fun k => k + N) hv.side (h.subset hz) one_pos hholo hsub
    (fun k => energyOn_ne_top_of_isCompact (hholo k) hset.target.contMDiff hset.continuous_form
      hv.side.isSideSet (isCompact_closedBall z 1) (hsub k))
    h.holomorphic (h.tendsto.comp_subseq hshift) ((h.hasMassAt z hz).comp_subseq hshift)
    (hħ.trans_le (h.le_mass z hz))
  exact ⟨S', ρ', hin, hout, hseq⟩

end Symplectic.GromovCompactness
