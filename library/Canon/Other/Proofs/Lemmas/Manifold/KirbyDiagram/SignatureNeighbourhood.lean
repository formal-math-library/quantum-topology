import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Exchange
import Canon.Other.Proofs.Manifold.KirbyDiagram

/-!
# Compact exhaustions of the interior of a handlebody

The interior of the handlebody of a Kirby diagram is exhausted by compact pieces: the dotted ball
up to a radius below one and off a neighbourhood of the pushed discs, with compact bidiscs in the
handles. The points of the dotted ball outside such a piece form the free region: near the pushed
discs, or beyond the radius and off the cones over closed tubes of the undotted components.

## Main definitions

* `Canon.Link.tubeCone`, `Canon.Link.freeRegion`, `Canon.Link.keptSet`

## Main results

* `Canon.SpatialFramedLink.IsHandlebodyEmbedding.exists_subset_keptSet`
* `Canon.SpatialFramedLink.IsHandlebodyEmbedding.ball_mem_keptSet_iff`
* `Canon.SpatialFramedLink.IsHandlebodyEmbedding.handle_mem_keptSet`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Filter Topology

namespace Canon

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

namespace Link

variable (L : Link) (S : Finset (Fin L.numComponents))
  (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
  (Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3))

/-- The cone between the radii `1 / √2` and `1` over the closed tubes of radius `R` around the
components outside `S`. -/
def tubeCone (R : ℝ) : Set E4 :=
  {x | ∃ i ∉ S, ∃ t z, ‖z‖ ≤ R ∧ ∃ s ∈ Icc (√2)⁻¹ 1, x = s • (toSphereThree (τ i (t, z))).1}

/-- The points of the dotted ball at distance less than `ε` from the pushed discs, or beyond the
radius `ρ` and off the cone over the closed tubes of radius `R`. -/
def freeRegion (ε ρ R : ℝ) : Set ↥(L.dottedBall S Δ) :=
  {x | x.1 ∈ thickening ε (L.pushedDiscs S Δ) ∨ (ρ < ‖x.1‖ ∧ x.1 ∉ L.tubeCone S τ R)}

/-- The dotted ball up to the radius of the handle coordinate `r` and at distance at least `ε`
from the pushed discs, with the bidiscs of radii `r` and `R` in the handles. -/
def keptSet {W : Type*} (ψ : E4 → W) (σ : {i // i ∉ S} → ℂ × ℂ → W) (ε r R : ℝ) : Set W :=
  ψ '' (closedBall 0 (collarRadius r) \ thickening ε (L.pushedDiscs S Δ)) ∪
    ⋃ i, σ i '' (closedBall 0 r ×ˢ closedBall 0 R)

end Link

namespace Link

/-- The radius of the collar is one at the modulus one. -/
theorem collarRadius_one : collarRadius 1 = 1 := by norm_num [collarRadius]

/-- One half is below the inner radius of the collar. -/
theorem half_lt : (1 / 2 : ℝ) < (√2)⁻¹ := by
  rw [one_div, inv_lt_inv₀ two_pos (by positivity), Real.sqrt_lt' two_pos]
  norm_num

/-- The radius of the collar is non-negative. -/
theorem collarRadius_nonneg (r : ℝ) : 0 ≤ collarRadius r := Real.sqrt_nonneg _

/-- The radius of the collar decreases. -/
theorem collarRadius_lt_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    collarRadius r < collarRadius s ↔ s < r := by
  rw [collarRadius, collarRadius, Real.sqrt_lt_sqrt_iff (by positivity),
    div_lt_div_iff_of_pos_right two_pos, add_lt_add_iff_left,
    inv_lt_inv₀ (by positivity) (by positivity), sq_lt_sq₀ hs.le hr.le]

/-- The radius of the collar decreases, in the weak order. -/
theorem collarRadius_le_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    collarRadius r ≤ collarRadius s ↔ s ≤ r := by
  rw [← not_lt, collarRadius_lt_iff hs hr, not_lt]

/-- Above one the radius of the collar lies strictly between its inner radius and one. -/
theorem collarRadius_mem {r : ℝ} (hr : 1 < r) : collarRadius r ∈ Ioo (√2)⁻¹ 1 := by
  constructor
  · rw [← Real.sqrt_inv]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    have : 0 < (r ^ 2)⁻¹ := by positivity
    linarith
  · calc collarRadius r < collarRadius 1 := (collarRadius_lt_iff (by linarith) one_pos).2 hr
      _ = 1 := collarRadius_one

/-- Every radius strictly between the inner one and one is a radius of the collar. -/
theorem exists_collarRadius_eq {ρ : ℝ} (hρ : ρ ∈ Ioo (√2)⁻¹ 1) :
    ∃ r, 1 < r ∧ collarRadius r = ρ := by
  have h0 : 0 < ρ := lt_trans (by positivity) hρ.1
  have h1 : 0 < 2 * ρ ^ 2 - 1 := by
    have h := pow_lt_pow_left₀ hρ.1 (by positivity) two_ne_zero
    rw [inv_pow, Real.sq_sqrt two_pos.le] at h
    linarith
  have h2 : 2 * ρ ^ 2 - 1 < 1 := by nlinarith [hρ.2]
  refine ⟨√(2 * ρ ^ 2 - 1)⁻¹, ?_, ?_⟩
  · rw [Real.lt_sqrt zero_le_one, one_pow]
    exact (one_lt_inv₀ h1).2 h2
  · rw [collarRadius, Real.sq_sqrt (inv_nonneg.2 h1.le), inv_inv, Real.sqrt_eq_iff_eq_sq
      (by positivity) h0.le]
    ring

/-- The radius of the collar is continuous at one. -/
theorem continuous_collarRadius_comp : ContinuousAt collarRadius 1 := by
  unfold collarRadius
  fun_prop (disch := norm_num)

variable {L : Link} {S : Finset (Fin L.numComponents)}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}

/-- A point on the ray over a point of space has the given radius as norm. -/
theorem norm_smul_toSphereThree {s : ℝ} (hs : 0 ≤ s) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖s • (toSphereThree p).1‖ = s := by
  rw [norm_smul, mem_sphere_zero_iff_norm.1 (toSphereThree p).2, mul_one,
    Real.norm_of_nonneg hs]

/-- Points at positive radii over space agree only when their radii and their points agree. -/
theorem smul_toSphereThree_inj {s s' : ℝ} (hs : 0 < s) (hs' : 0 ≤ s')
    {p p' : EuclideanSpace ℝ (Fin 3)}
    (h : s • (toSphereThree p).1 = s' • (toSphereThree p').1) : s = s' ∧ p = p' := by
  have hn : s = s' := by rw [← norm_smul_toSphereThree hs.le p, h, norm_smul_toSphereThree hs']
  subst hn
  exact ⟨rfl, toSphereThree_injective (Subtype.ext (smul_right_injective E4 hs.ne' h))⟩

/-- The pushed discs are compact. -/
theorem isCompact_pushedDiscs (hΔ : L.IsSpanningDiscs S Δ) :
    IsCompact (L.pushedDiscs S Δ) := by
  have hA : IsCompact (⋃ i ∈ S, (fun p : ℝ × ℝ => p.2 • (toSphereThree (L.curve i p.1)).1) ''
      (Icc 0 1 ×ˢ Icc (1 / 2 : ℝ) 1)) :=
    S.isCompact_biUnion fun i _ => (isCompact_Icc.prod isCompact_Icc).image
      (continuous_snd.smul (continuous_subtype_val.comp (continuous_toSphereThree.comp
        ((L.smooth i).continuous.comp continuous_fst))))
  have hB : IsCompact (⋃ i ∈ S, (fun z => (1 / 2 : ℝ) • (toSphereThree (Δ i z)).1) ''
      closedBall (0 : ℂ) 1) :=
    S.isCompact_biUnion fun i hi => (isCompact_closedBall _ _).image
      ((continuous_subtype_val.comp (continuous_toSphereThree.comp
        (hΔ.smooth i hi).continuous)).const_smul (1 / 2 : ℝ))
  convert hA.union hB using 1
  ext x
  simp only [pushedDiscs, mem_ofPred_eq, mem_union, mem_iUnion₂, mem_image, mem_prod, Prod.exists]
  constructor
  · rintro (⟨i, hi, t, s, hs, rfl⟩ | ⟨i, hi, z, hz, rfl⟩)
    · obtain ⟨t', ht', he⟩ := (L.periodic i).exists_mem_Ico₀ one_pos t
      exact .inl ⟨i, hi, t', s, ⟨Ico_subset_Icc_self ht', hs⟩, by rw [he]⟩
    · exact .inr ⟨i, hi, z, hz, rfl⟩
  · rintro (⟨i, hi, t, s, ⟨-, hs⟩, rfl⟩ | ⟨i, hi, z, hz, rfl⟩)
    exacts [.inl ⟨i, hi, t, s, hs, rfl⟩, .inr ⟨i, hi, z, hz, rfl⟩]

/-- The dotted ball is open. -/
theorem isOpen_dottedBall (hΔ : L.IsSpanningDiscs S Δ) : IsOpen (L.dottedBall S Δ) :=
  isOpen_ball.sdiff (isCompact_pushedDiscs hΔ).isClosed

/-- Space at a radius above `1 / 2`, off the components, is in the dotted ball. -/
theorem smul_toSphereThree_mem_dottedBall {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ L.complement) :
    ρ • (toSphereThree q).1 ∈ L.dottedBall S Δ := by
  have h0 : 0 < ρ := by linarith [hρ.1]
  refine ⟨by rw [mem_ball_zero_iff, norm_smul_toSphereThree h0.le]; exact hρ.2, ?_⟩
  rintro (⟨i, -, t, s, hs, he⟩ | ⟨i, -, w, -, he⟩)
  · obtain ⟨-, he⟩ := smul_toSphereThree_inj h0 (by linarith [hs.1]) he
    exact hq (mem_iUnion.2 ⟨i, t, he.symm⟩)
  · linarith [(smul_toSphereThree_inj h0 (by norm_num) he).1, hρ.1]

/-- A piece lies in the interior of the handlebody. -/
theorem keptSet_subset {W : Type*} {ψ : E4 → W} {σ : {i // i ∉ S} → ℂ × ℂ → W} {ε r : ℝ}
    (hε : 0 < ε) (hr : 1 < r) (R : ℝ) :
    L.keptSet S Δ ψ σ ε r R ⊆ ψ '' L.dottedBall S Δ ∪ ⋃ i, range (σ i) :=
  union_subset_union (image_mono fun _ hx =>
    ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx.1).trans_lt (collarRadius_mem hr).2),
      fun hd => hx.2 (self_subset_thickening hε _ hd)⟩)
    (iUnion_mono fun _ => image_subset_range _ _)

namespace IsOpenTubeFamily

/-- The cone on the closed tubes is compact. -/
theorem isCompact_tubeCone (h : L.IsOpenTubeFamily τ) (R : ℝ) :
    IsCompact (L.tubeCone S τ R) := by
  have hA : IsCompact (⋃ i ∈ Finset.univ \ S, (fun p : (ℝ × ℂ) × ℝ =>
      p.2 • (toSphereThree (τ i p.1)).1) '' ((Icc 0 1 ×ˢ closedBall 0 R) ×ˢ Icc (√2)⁻¹ 1)) :=
    (Finset.univ \ S).isCompact_biUnion fun i _ =>
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).prod isCompact_Icc).image
      (continuous_snd.smul (continuous_subtype_val.comp (continuous_toSphereThree.comp
        ((h.smooth i).continuous.comp continuous_fst))))
  convert hA using 1
  ext x
  simp only [tubeCone, mem_ofPred_eq, mem_iUnion₂, mem_image, mem_prod, Prod.exists,
    Finset.mem_sdiff, Finset.mem_univ, true_and, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨i, hi, t, z, hz, s, hs, rfl⟩
    obtain ⟨t', ht', he⟩ := (show Function.Periodic (fun t => τ i (t, z)) 1 from
      fun t => h.periodic i t z).exists_mem_Ico₀ one_pos t
    exact ⟨i, hi, t', z, s, ⟨⟨Ico_subset_Icc_self ht', hz⟩, hs⟩, congrArg
      (fun p => s • (toSphereThree p).1) he.symm⟩
  · rintro ⟨i, hi, t, z, s, ⟨⟨-, hz⟩, hs⟩, rfl⟩
    exact ⟨i, hi, t, z, hz, s, hs, rfl⟩

/-- The cone over the undotted tubes misses the pushed discs. -/
theorem disjoint_pushedDiscs_tubeCone (h : L.IsOpenTubeFamily τ) (R : ℝ) :
    Disjoint (L.pushedDiscs S Δ) (L.tubeCone S τ R) := by
  rw [disjoint_left]
  rintro x hx ⟨i, hi, t, z, -, s, hs, rfl⟩
  have h0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  rcases hx with ⟨j, hj, t', s', hs', he⟩ | ⟨j, -, w, -, he⟩
  · obtain ⟨-, he⟩ := smul_toSphereThree_inj h0 (by linarith [hs'.1]) he
    rw [← h.core] at he
    exact hi ((h.eq_imp i j _ _ he).1 ▸ hj)
  · obtain ⟨hse, -⟩ := smul_toSphereThree_inj h0 (by norm_num) he
    linarith [hs.1, half_lt]

/-- Some thickening of the pushed discs misses the cone on the closed tubes. -/
theorem exists_disjoint_thickening (h : L.IsOpenTubeFamily τ) (hΔ : L.IsSpanningDiscs S Δ)
    (R : ℝ) : ∃ ε, 0 < ε ∧
      Disjoint (thickening ε (L.pushedDiscs S Δ)) (L.tubeCone S τ R) := by
  obtain ⟨ε, hε, hd⟩ := (h.disjoint_pushedDiscs_tubeCone (Δ := Δ) R).exists_thickenings
    (isCompact_pushedDiscs hΔ) (h.isCompact_tubeCone R).isClosed
  exact ⟨ε, hε, hd.mono_right (self_subset_thickening hε _)⟩

end IsOpenTubeFamily

end Link

namespace SpatialFramedLink.IsHandlebodyEmbedding

open Link

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] {F : SpatialFramedLink} {S : Finset (Fin F.numComponents)}
  {o : ManifoldOrientation (𝓡 4) W}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : E4 → W}
  {σ : {i // i ∉ S} → ℂ × ℂ → W}

/-- The collar of an undotted tube is in the dotted ball. -/
theorem smul_mem_dottedBall (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) (i : {i // i ∉ S}) (t : ℝ)
    (z : ℂ) {s : ℝ} (hs : s ∈ Ico (√2)⁻¹ 1) :
    s • (toSphereThree (τ i (t, z))).1 ∈ F.toLink.dottedBall S Δ := by
  have h0 : 0 ≤ s := le_trans (by positivity) hs.1
  refine ⟨by rw [mem_ball_zero_iff, norm_smul_toSphereThree h0]; exact hs.2,
    fun hp => disjoint_left.1 (h.tubes.1.disjoint_pushedDiscs_tubeCone ‖z‖) hp
      ⟨i, i.2, t, z, le_rfl, s, Ico_subset_Icc_self hs, rfl⟩⟩

/-- A handle point off the new part is a point of the collar. -/
theorem exists_collar (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) (i : {i // i ∉ S}) {p : ℂ × ℂ}
    (hp : 1 < ‖p.1‖) :
    ∃ t, p.1 = ‖p.1‖ * unitPoint t ∧
      σ i p = ψ (collarRadius ‖p.1‖ • (toSphereThree (τ i (t, p.2))).1) := by
  obtain ⟨r, t, hr, he⟩ := exists_eq_mul_unitPoint (z := p.1) (norm_pos_iff.1 (by linarith))
  have hn : ‖p.1‖ = r := by
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, unitPoint, Circle.norm_coe,
      mul_one]
  refine ⟨t, by rw [hn]; exact he, ?_⟩
  rw [hn, ← h.attach i t p.2 r (hn ▸ hp), ← he]

/-- A point of a handle is in the image of the ball exactly on the collar. -/
theorem handle_mem_image_ball_iff (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) (i : {i // i ∉ S})
    (p : ℂ × ℂ) : σ i p ∈ ψ '' F.toLink.dottedBall S Δ ↔ 1 < ‖p.1‖ := by
  refine ⟨fun hm => not_le.1 fun hle => h.core_notMem i p hle hm, fun hp => ?_⟩
  obtain ⟨t, -, he⟩ := h.exists_collar i hp
  exact ⟨_, h.smul_mem_dottedBall i t p.2 (Ioo_subset_Ico_self (collarRadius_mem hp)), he.symm⟩

/-- The dotted ball, as an open embedding. -/
theorem isOpenEmbedding_ball (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) :
    IsOpenEmbedding fun x : ↥(F.toLink.dottedBall S Δ) => ψ x := by
  have hon : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ ψ (F.toLink.dottedBall S Δ) :=
    fun x => h.ball_localDiffeomorph x x.2
  have hloc := hon.isLocalHomeomorphOn
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2
    fun x => (hloc.continuousAt x.2).comp continuous_subtype_val.continuousAt)
    (fun x y hxy => Subtype.ext (h.ball_injective x.2 y.2 hxy))
    (isOpenMap_iff_nhds_le.2 fun x => ?_)
  rw [show (fun y : ↥(F.toLink.dottedBall S Δ) => ψ y) = ψ ∘ Subtype.val from rfl, ← map_map,
    (isOpen_dottedBall h.discs).isOpenEmbedding_subtypeVal.map_nhds_eq, hloc.map_nhds_eq x.2]

/-- A handle is openly embedded in the manifold. -/
theorem isOpenEmbedding_handle (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) (i : {i // i ∉ S}) :
    IsOpenEmbedding (σ i) :=
  (show IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (σ i) from h.handle_localDiffeomorph i)
    |>.isLocalHomeomorph.isOpenEmbedding_of_injective fun p q hpq =>
      (h.handle_injective i i p q hpq).2

/-- The kept set is compact. -/
theorem isCompact_keptSet (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) {ε r : ℝ} (hε : 0 < ε)
    (hr : 1 < r) (R : ℝ) : IsCompact (F.toLink.keptSet S Δ ψ σ ε r R) := by
  have hsub : closedBall 0 (collarRadius r) \ thickening ε (F.toLink.pushedDiscs S Δ) ⊆
      F.toLink.dottedBall S Δ := fun x hx =>
    ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx.1).trans_lt (collarRadius_mem hr).2),
      fun hd => hx.2 (self_subset_thickening hε _ hd)⟩
  refine (((isCompact_closedBall _ _).diff isOpen_thickening).image_of_continuousOn
    fun x hx => ((h.ball_localDiffeomorph x (hsub hx)).contMDiffAt.continuousAt
      ).continuousWithinAt).union (isCompact_iUnion fun i => ?_)
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
    (h.isOpenEmbedding_handle i).continuous

/-- The complement of a piece in the dotted ball is the free region. -/
theorem ball_mem_keptSet_iff (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) {ε r R : ℝ} (hε : 0 < ε)
    (hr : 1 < r) (ha : Disjoint (thickening ε (F.toLink.pushedDiscs S Δ)) (F.toLink.tubeCone S τ R))
    (x : ↥(F.toLink.dottedBall S Δ)) :
    ψ x ∈ F.toLink.keptSet S Δ ψ σ ε r R ↔ x ∉ F.toLink.freeRegion S τ Δ ε (collarRadius r) R := by
  have hx1 : ‖x.1‖ < 1 := mem_ball_zero_iff.1 x.2.1
  constructor
  · rintro hx hfree
    rcases hx with ⟨y, hy, he⟩ | hx
    · have hyC : y ∈ F.toLink.dottedBall S Δ :=
        ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy.1).trans_lt (collarRadius_mem hr).2),
          fun hd => hy.2 (self_subset_thickening hε _ hd)⟩
      obtain rfl := h.ball_injective hyC x.2 he
      rcases hfree with hf | ⟨hf, -⟩
      exacts [hy.2 hf, absurd (mem_closedBall_zero_iff.1 hy.1) (not_le.2 hf)]
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hx
      have hp1 : 1 < ‖p.1‖ := (h.handle_mem_image_ball_iff i p).1 (he ▸ mem_image_of_mem ψ x.2)
      obtain ⟨t, -, hc⟩ := h.exists_collar i hp1
      have hx' : x.1 = collarRadius ‖p.1‖ • (toSphereThree (τ i (t, p.2))).1 :=
        h.ball_injective x.2 (h.smul_mem_dottedBall i t p.2
          (Ioo_subset_Ico_self (collarRadius_mem hp1))) (he.symm.trans hc)
      have hcone : x.1 ∈ F.toLink.tubeCone S τ R :=
        ⟨i, i.2, t, p.2, mem_closedBall_zero_iff.1 hp.2, _,
          Ioo_subset_Icc_self (collarRadius_mem hp1), hx'⟩
      rcases hfree with hf | ⟨-, hf⟩
      exacts [disjoint_left.1 ha hf hcone, hf hcone]
  · intro hfree
    simp only [Link.freeRegion, mem_ofPred_eq, not_or, not_and, not_not] at hfree
    by_cases hle : ‖x.1‖ ≤ collarRadius r
    · exact .inl ⟨x, ⟨mem_closedBall_zero_iff.2 hle, hfree.1⟩, rfl⟩
    · obtain ⟨i, hi, t, z, hz, s, hs, he⟩ := hfree.2 (not_le.1 hle)
      have hsn : ‖x.1‖ = s := by
        rw [he, norm_smul_toSphereThree (le_trans (by positivity) hs.1)]
      obtain ⟨r', hr', rfl⟩ := exists_collarRadius_eq (ρ := s)
        ⟨((collarRadius_mem hr).1.trans (not_le.1 hle)).trans_eq hsn, hsn ▸ hx1⟩
      have hlt : r' < r :=
        (collarRadius_lt_iff (by linarith) (by linarith)).1 (hsn ▸ not_le.1 hle)
      refine .inr (mem_iUnion.2 ⟨⟨i, hi⟩, (r' * unitPoint t, z), ⟨?_, ?_⟩, ?_⟩)
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, unitPoint, Circle.norm_coe,
          mul_one, Real.norm_of_nonneg (by linarith)]
        exact hlt.le
      · exact mem_closedBall_zero_iff.2 hz
      · rw [h.attach ⟨i, hi⟩ t z r' hr', he]

/-- Handle points with a short second coordinate are kept. -/
theorem handle_mem_keptSet (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) {ε r R : ℝ} (hr : 1 < r)
    (ha : Disjoint (thickening ε (F.toLink.pushedDiscs S Δ)) (F.toLink.tubeCone S τ R))
    (i : {i // i ∉ S}) {p : ℂ × ℂ} (hp : ‖p.2‖ ≤ R) :
    σ i p ∈ F.toLink.keptSet S Δ ψ σ ε r R := by
  by_cases hle : ‖p.1‖ ≤ r
  · exact .inr (mem_iUnion.2
      ⟨i, p, ⟨mem_closedBall_zero_iff.2 hle, mem_closedBall_zero_iff.2 hp⟩, rfl⟩)
  · have hp1 : 1 < ‖p.1‖ := hr.trans (not_le.1 hle)
    obtain ⟨t, -, hc⟩ := h.exists_collar i hp1
    refine .inl ⟨_, ⟨?_, fun ht => disjoint_left.1 ha ht
      ⟨i, i.2, t, p.2, hp, _, Ioo_subset_Icc_self (collarRadius_mem hp1), rfl⟩⟩, hc.symm⟩
    rw [mem_closedBall_zero_iff, norm_smul_toSphereThree (collarRadius_nonneg _)]
    exact (collarRadius_le_iff (by linarith) (by linarith)).2 (not_le.1 hle).le

/-- Handle points below the radius `r` with a long second coordinate are not kept. -/
theorem handle_notMem_keptSet (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) {ε r R : ℝ} (hε : 0 < ε)
    (hr : 1 < r) (i : {i // i ∉ S}) {p : ℂ × ℂ} (hpr : ‖p.1‖ < r) (hpR : R < ‖p.2‖) :
    σ i p ∉ F.toLink.keptSet S Δ ψ σ ε r R := by
  rintro (⟨y, hy, he⟩ | hm)
  · have hyC : y ∈ F.toLink.dottedBall S Δ :=
      ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy.1).trans_lt (collarRadius_mem hr).2),
        fun hd => hy.2 (self_subset_thickening hε _ hd)⟩
    have hp1 : 1 < ‖p.1‖ := (h.handle_mem_image_ball_iff i p).1 (he ▸ mem_image_of_mem ψ hyC)
    obtain ⟨t, -, hc⟩ := h.exists_collar i hp1
    have hy' := h.ball_injective hyC (h.smul_mem_dottedBall i t p.2
      (Ioo_subset_Ico_self (collarRadius_mem hp1))) (he.trans hc)
    have hn := mem_closedBall_zero_iff.1 hy.1
    rw [hy', norm_smul_toSphereThree (collarRadius_nonneg _),
      collarRadius_le_iff (by linarith) (by linarith)] at hn
    linarith
  · obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 hm
    obtain ⟨-, rfl⟩ := h.handle_injective j i q p he
    linarith [mem_closedBall_zero_iff.1 hq.2]

/-- Every compact set of the interior of the handlebody is in one of the pieces. -/
theorem exists_subset_keptSet (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) {K : Set W}
    (hK : IsCompact K) (hKX : K ⊆ ψ '' F.toLink.dottedBall S Δ ∪ ⋃ i, range (σ i)) :
    ∃ ε r R : ℝ, 0 < ε ∧ 1 < r ∧ 0 ≤ R ∧
      Disjoint (thickening ε (F.toLink.pushedDiscs S Δ)) (F.toLink.tubeCone S τ R) ∧
      K ⊆ F.toLink.keptSet S Δ ψ σ ε r R := by
  set C := F.toLink.dottedBall S Δ
  set D := F.toLink.pushedDiscs S Δ
  let a : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have ha0 : ∀ n, 0 < a n := fun n => by positivity
  let U : ℕ → Set E4 := fun n => ball 0 (1 - a n) \ cthickening (a n) D
  let Ω : ℕ → Set W := fun n =>
    (fun x : ↥C => ψ x) '' (Subtype.val ⁻¹' U n) ∪
      ⋃ i, σ i '' (ball 0 n ×ˢ ball 0 n)
  have hopen : ∀ n, IsOpen (Ω n) := fun n =>
    (h.isOpenEmbedding_ball.isOpenMap _ ((isOpen_ball.sdiff isClosed_cthickening).preimage
      continuous_subtype_val)).union (isOpen_iUnion fun i =>
        (h.isOpenEmbedding_handle i).isOpenMap _ (isOpen_ball.prod isOpen_ball))
  have hanti : ∀ {m n : ℕ}, m ≤ n → a n ≤ a m := fun hmn =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hmono : Monotone Ω := fun m n hmn => union_subset_union
    (image_mono (preimage_mono (sdiff_subset_sdiff (ball_subset_ball (by linarith [hanti hmn]))
      (cthickening_mono (hanti hmn) _))))
    (iUnion_mono fun i => image_mono (prod_mono (ball_subset_ball (by exact_mod_cast hmn))
      (ball_subset_ball (by exact_mod_cast hmn))))
  have hcover : K ⊆ ⋃ n, Ω n := fun w hw => by
    rcases hKX hw with ⟨x, hx, rfl⟩ | hw
    · have hD : IsClosed D := (isCompact_pushedDiscs h.discs).isClosed
      obtain ⟨δ, hδ, hd⟩ : ∃ δ > 0, x ∉ cthickening δ D := by
        have h' : x ∉ closure D := by rw [hD.closure_eq]; exact hx.2
        rw [closure_eq_iInter_cthickening] at h'
        simpa only [mem_iInter, not_forall, exists_prop] using h'
      have hx1 := mem_ball_zero_iff.1 hx.1
      obtain ⟨n, hn⟩ := exists_nat_gt (max δ⁻¹ (1 - ‖x‖)⁻¹)
      have hn1 : a n < δ ∧ a n < 1 - ‖x‖ := by
        constructor <;>
        · rw [show a n = ((n : ℝ) + 1)⁻¹ from one_div _, inv_lt_comm₀ (by positivity) (by linarith)]
          linarith [le_max_left δ⁻¹ (1 - ‖x‖)⁻¹, le_max_right δ⁻¹ (1 - ‖x‖)⁻¹]
      exact mem_iUnion.2 ⟨n, .inl ⟨⟨x, hx⟩, ⟨mem_ball_zero_iff.2 (by linarith [hn1.2]),
        fun hc => hd (cthickening_mono hn1.1.le _ hc)⟩, rfl⟩⟩
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨n, hn⟩ := exists_nat_gt (max ‖p.1‖ ‖p.2‖)
      exact mem_iUnion.2 ⟨n, .inr (mem_iUnion.2 ⟨i, p,
        ⟨mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt hn),
          mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt hn)⟩, rfl⟩)⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover Ω hopen hcover hmono.directed_le
  obtain ⟨ε₀, hε₀, had⟩ := h.tubes.1.exists_disjoint_thickening h.discs (n : ℝ)
  obtain ⟨r, hr, hrn⟩ : ∃ r, 1 < r ∧ 1 - a n < collarRadius r := by
    have ht : ∀ᶠ r in 𝓝 (1 : ℝ), 1 - a n < collarRadius r :=
      continuous_collarRadius_comp.eventually_const_lt (by rw [collarRadius_one]; linarith [ha0 n])
    exact (eventually_nhdsWithin_of_forall (s := Ioi (1 : ℝ)) fun _ h => h).and
      (nhdsWithin_le_nhds ht) |>.exists
  refine ⟨min ε₀ (a n), r, n, lt_min hε₀ (ha0 n), hr, Nat.cast_nonneg n,
    had.mono_left (thickening_mono (min_le_left _ _) _), fun w hw => ?_⟩
  rcases hn hw with ⟨x, ⟨hx1, hx2⟩, rfl⟩ | hw
  · exact .inl ⟨x, ⟨mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hx1).trans hrn).le,
      fun ht => hx2 (thickening_subset_cthickening _ _ (thickening_mono (min_le_right _ _) _ ht))⟩,
        rfl⟩
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hw
    exact h.handle_mem_keptSet hr (had.mono_left (thickening_mono (min_le_left _ _) _)) i
      (mem_ball_zero_iff.1 hp.2).le

end SpatialFramedLink.IsHandlebodyEmbedding

end Canon

end
