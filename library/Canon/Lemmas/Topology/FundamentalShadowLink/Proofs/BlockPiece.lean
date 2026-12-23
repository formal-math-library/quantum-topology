/-
The inside of a doubled block is a punctured three-sphere.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Systems
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Checks.ShadowLink.Block
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The inside of a doubled block

The doubled truncated tetrahedron without its truncation triangles is the three-sphere without four
disjoint closed balls, which is homeomorphic to the three-sphere without four points.

## Main results

* `FundamentalShadowLink.isOpenEmbedding_of_injective_sphere_prod`: invariance of domain for maps of
  the sphere times the line.
* `FundamentalShadowLink.isTrivialPiece_sphereBlock`: the inside of the doubled block.
-/

open Set Metric Topology Function KneserMilnor Checks.ShadowLinkBlocks

noncomputable section

namespace FundamentalShadowLink

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

private theorem finrank_E4 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] finrank_E4

/-- A continuous injective map of the sphere times the line to a three-manifold without boundary is
an open embedding. -/
theorem isOpenEmbedding_of_injective_sphere_prod {Z : Type*} [TopologicalSpace Z]
    (hZ : ∀ z : Z, z ∈ Canon.manifoldInterior 3 Z) {c : S2 × ℝ → Z} (hc : Continuous c)
    (hi : Injective c) : IsOpenEmbedding c := by
  obtain ⟨r, hr, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial E3
  obtain ⟨v⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : Nonempty (S2 × ℝ) := ⟨(v, 0)⟩
  exact .of_continuous_injective_isOpenMap hc hi
    (Brouwer.isOpenMap_of_continuous_of_injective (F := E3) rfl continuous_id injective_id
      (fun p => ⟨hr.toOpenPartialHomeomorph r, trivial⟩) hZ hc hi)

/-- The points of the three-sphere inside the doubled block. -/
def sphereBlock : Set S3 := {x | ∀ i, x.1 i - mean x.1 < 5 / 3 * size x.1}

/-- The boundary sphere of the doubled block at a corner. -/
def rim (i : Fin 4) : Set S3 := {x | x.1 i - mean x.1 = 5 / 3 * size x.1}

private theorem continuous_excess (i : Fin 4) : Continuous fun x : S3 => x.1 i - mean x.1 := by
  have h : Continuous fun x : S3 => (x.1 : Fin 4 → ℝ) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  exact ((continuous_apply i).comp h).sub (continuous_mean.comp h)

private theorem continuous_size_sphere : Continuous fun x : S3 => 5 / 3 * size x.1 :=
  continuous_const.mul (continuous_size.comp
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))

theorem isOpen_sphereBlock : IsOpen sphereBlock := by
  simp only [sphereBlock, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_excess i) continuous_size_sphere

/-- A point of the doubled block is inside when no coordinate is `2 / 3`. -/
theorem toSphere_mem_sphereBlock_iff {x : Block × Bool} :
    toSphere x ∈ sphereBlock ↔ ∀ i, x.1.1 i < 2 / 3 := by
  obtain ⟨c, hc, h1, h2⟩ := excess_toSphere x
  refine forall_congr' fun i => ?_
  rw [h1, h2]
  constructor <;> intro h <;> nlinarith

theorem sphereBlock_subset : sphereBlock ⊆ range toSphere := fun _ hx =>
  mem_range_toSphere_iff.2 fun i => (hx i).le

private theorem isBicollared_rim (i : Fin 4) : IsBicollared (rim i) := by
  obtain ⟨h, h1, h2⟩ := exists_homeomorph_ball
  obtain ⟨r, hr, hr', hrange⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial E3
  have hc : Continuous fun p : S2 × ℝ => corner i (h.symm (r p)) :=
    (continuous_corner i).comp (h.symm.continuous.comp hr.continuous)
  refine ⟨fun p => corner i (h.symm (r p)), isOpenEmbedding_of_injective_sphere_prod
    (fun z => ⟨chartAt E3 z, mem_chart_source _ z⟩) hc
    ((injective_corner i).comp (h.symm.injective.comp hr.injective)), ?_⟩
  have hn : ∀ y, ‖h y‖ = 1 ↔ size y = 1 / 5 := fun y => by
    have h3 : ‖h y‖ < 1 ↔ size y < 1 / 5 := by
      rw [← mem_ball_zero_iff, ← h1, h.injective.mem_set_image]
      rfl
    have h4 : ‖h y‖ ≤ 1 ↔ size y ≤ 1 / 5 := by
      rw [← mem_closedBall_zero_iff, ← h2, h.injective.mem_set_image]
      rfl
    exact ⟨fun e => le_antisymm (h4.1 e.le) (not_lt.1 fun e' => (h3.2 e').ne e),
      fun e => le_antisymm (h4.2 e.le) (not_lt.1 fun e' => (h3.1 e').ne e)⟩
  have key : ∀ y, corner i y ∈ rim i ↔ ‖h y‖ = 1 := fun y => by
    obtain ⟨c, hc, e1, e2⟩ := excess_corner i y
    show _ = _ ↔ _
    rw [e1, e2, hn]
    constructor
    · intro e
      have : c * (3 / 4 - 5 / 3 * (1 / 4 + size y)) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hc.ne']
    · intro e
      rw [e]
      ring
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    rw [key, h.apply_symm_apply, hr']
    simp
  · intro hx
    have hpos : 0 < x.1 i - mean x.1 := by
      rw [show x.1 i - mean x.1 = 5 / 3 * size x.1 from hx]
      have := size_sphere_pos x
      positivity
    obtain ⟨y, rfl⟩ := exists_corner_eq hpos
    refine ⟨⟨h y, mem_sphere_zero_iff_norm.2 ((key y).1 hx)⟩, ?_⟩
    simp only [hr', Real.exp_zero, one_smul, h.symm_apply_apply]

/-- The two layers of the inside of the block are connected and meet. -/
theorem isConnected_image_sphereBlock {X : Type*} [TopologicalSpace X] {q : Block × Bool → X}
    (hq : Continuous q) (h : ∀ p : Block, (∃ i, p.1 i = 0) → q (p, false) = q (p, true)) :
    IsConnected (q '' {x | ∀ i, x.1.1 i < 2 / 3}) := by
  set C : Set Block := {p | ∀ i, p.1 i < 2 / 3}
  have hC : IsPreconnected C := by
    have h1 : Convex ℝ {p : Fin 4 → ℝ | (∀ i, 0 ≤ p i ∧ p i < 2 / 3) ∧ ∑ i, p i = 1} := by
      rintro p ⟨hp, hp1⟩ q ⟨hq, hq1⟩ a b ha hb hab
      refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
      · have := (hp i).1
        have := (hq i).1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        positivity
      · have h1 := (hp i).2
        have h2 := (hq i).2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases ha.eq_or_lt with rfl | ha
        · obtain rfl : b = 1 := by linarith
          linarith
        · nlinarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hp1, hq1]
        linarith
    have hind : IsInducing fun p : Block => p.1 := ⟨rfl⟩
    rw [← hind.isPreconnected_image]
    convert h1.isPreconnected using 1
    ext p
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨fun i => ⟨(p.2.1 i).1, hp i⟩, p.2.2⟩
    · rintro ⟨hp, hp1⟩
      exact ⟨⟨p, fun i => ⟨(hp i).1, (hp i).2.le⟩, hp1⟩, fun i => (hp i).2, rfl⟩
  let p₀ : Block := ⟨![0, 1 / 3, 1 / 3, 1 / 3],
    fun i => by fin_cases i <;> norm_num [Matrix.cons_val], by simp [Fin.sum_univ_four]; norm_num⟩
  have hp₀ : p₀ ∈ C := fun i => by fin_cases i <;> norm_num [p₀, Matrix.cons_val]
  have hl : ∀ b, IsPreconnected ((fun p => q (p, b)) '' C) := fun b =>
    hC.image _ (hq.comp (continuous_id.prodMk continuous_const)).continuousOn
  have he : q '' {x | ∀ i, x.1.1 i < 2 / 3} =
      (fun p => q (p, false)) '' C ∪ (fun p => q (p, true)) '' C := by
    ext y
    constructor
    · rintro ⟨⟨p, b⟩, hp, rfl⟩
      cases b
      exacts [.inl ⟨p, hp, rfl⟩, .inr ⟨p, hp, rfl⟩]
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      exacts [⟨(p, false), hp, rfl⟩, ⟨(p, true), hp, rfl⟩]
  rw [he]
  exact ⟨⟨_, .inl ⟨p₀, hp₀, rfl⟩⟩, (hl false).union (q (p₀, false)) ⟨p₀, hp₀, rfl⟩
    ⟨p₀, hp₀, (h p₀ ⟨0, rfl⟩).symm⟩ (hl true)⟩

private theorem toSphere_image : toSphere '' {x | ∀ i, x.1.1 i < 2 / 3} = sphereBlock := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact toSphere_mem_sphereBlock_iff.2 hy
  · intro hx
    obtain ⟨y, rfl⟩ := sphereBlock_subset hx
    exact ⟨y, toSphere_mem_sphereBlock_iff.1 hx, rfl⟩

/-- **The inside of the doubled block** is the three-sphere without finitely many points. -/
theorem isTrivialPiece_sphereBlock : IsTrivialPiece sphereBlock := by
  have hF : IsSphereFamily (range rim) := by
    refine ⟨finite_range rim, ?_, by rintro _ ⟨i, rfl⟩; exact isBicollared_rim i⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact disjoint_left.2 fun x hi hj => hij (congrArg rim (eq_of_corner
      (show x.1 i - mean x.1 = _ from hi).ge (show x.1 j - mean x.1 = _ from hj).ge))
  have hcl : closure sphereBlock ⊆ {x | ∀ i, x.1 i - mean x.1 ≤ 5 / 3 * size x.1} := by
    refine closure_minimal (fun x hx i => (hx i).le) ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_excess i) continuous_size_sphere
  have hconn : IsConnected sphereBlock := toSphere_image ▸
    isConnected_image_sphereBlock continuous_toSphere fun p hp => toSphere_eq_iff.2 ⟨rfl, .inr hp⟩
  have : LocallyConnectedSpace S3 := ChartedSpace.locallyConnectedSpace E3 S3
  refine isTrivialPiece_of_isPlanar hF (mem_cutComponents_of_closure_subset isOpen_sphereBlock
    hconn.isPreconnected hconn.nonempty ?_ fun x hx => ?_) isClosed_closure.isCompact ?_
  · rintro x hx ⟨_, ⟨i, rfl⟩, hxi⟩
    exact (hx i).ne hxi
  · by_cases h : x ∈ sphereBlock
    · exact .inl h
    · obtain ⟨i, hi⟩ := not_forall.1 h
      exact .inr ⟨_, ⟨i, rfl⟩, le_antisymm (hcl hx i) (not_lt.1 hi)⟩
  · -- the closure misses a corner
    set x₀ := corner 0 0
    have hx₀ : x₀ ∉ closure sphereBlock := fun h => by
      obtain ⟨c, hc, e1, e2⟩ := excess_corner 0 0
      have := hcl h 0
      rw [e1, e2] at this
      have h0 : size ((0 : E3) : Fin 3 → ℝ) = 0 := by simp [size, mean, low]
      rw [h0] at this
      nlinarith
    refine ⟨{x₀}ᶜ, isOpen_compl_singleton, fun x hx h => hx₀ (h ▸ hx), stereographic' 3 x₀, ?_⟩
    rw [← stereographic'_source (n := 3) x₀]
    exact (stereographic' 3 x₀).isOpenEmbedding_restrict

end FundamentalShadowLink
