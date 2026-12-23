/-
The homeomorphisms of a product whose second coordinate depends on the second coordinate alone.
-/
import Canon.Lemmas.Brouwer.Convex
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Topology.Pseudogroup.CodimensionFoliation

/-!
# Local homeomorphisms of the shape `(f (x, y), g y)`

A homeomorphism `φ` between open subsets of `ℝᵃ × ℝᵇ` belongs to the horizontal pseudogroup when
locally its second coordinate is `g y` for a homeomorphism `g` between open subsets of `ℝᵇ`.  It
is enough that the second coordinate depends on `y` alone: by the fixed point theorem of Brouwer
and invariance of domain the function `g` is then a homeomorphism near every point.

## Main results

* `Topology.Pseudogroup.mem_horizontal_iff_eventually_snd_eq`: the horizontal pseudogroup.
* `Topology.Pseudogroup.codimensionFoliation_eq`: foliations of codimension `k` are the manifolds
  modelled on the pseudogroup of the local homeomorphisms `(x, y) ↦ (f (x, y), g y)`.
-/

open Filter Metric Set Topology

namespace Topology.Pseudogroup

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- If near `z` the second coordinate of a homeomorphism between open subsets of `E × N` is a
function of the second coordinate, this function is continuous and injective near `z.2`. -/
theorem exists_injOn_of_eventually_snd_eq {φ : OpenPartialHomeomorph (E × N) (E × N)} {z : E × N}
    (hz : z ∈ φ.source) {g : N → N} (hg : ∀ᶠ q in 𝓝 z, (φ q).2 = g q.2) :
    ∃ δ > 0, ContinuousOn g (ball z.2 δ) ∧ InjOn g (ball z.2 δ) := by
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (φ.open_source.mem_nhds hz) hg)
  have hmem : ∀ x ∈ closedBall z.1 r, ∀ y ∈ closedBall z.2 r, (x, y) ∈ closedBall z r :=
    fun x hx y hy => mem_closedBall.2 (Prod.dist_eq.trans_le (max_le hx hy))
  have hz1 : z.1 ∈ closedBall z.1 r := mem_closedBall_self hr.le
  have hz2 : z.2 ∈ closedBall z.2 r := mem_closedBall_self hr.le
  have hsnd : ∀ x ∈ closedBall z.1 r, ∀ y ∈ closedBall z.2 r, (φ (x, y)).2 = g y :=
    fun x hx y hy => (hrs (hmem x hx y hy)).2
  have hcont : ContinuousOn φ (closedBall z r) := φ.continuousOn.mono fun q hq => (hrs hq).1
  -- the slice through `z` covers a ball around the image of `z`
  let F : E → E := fun x => (φ (x, z.2)).1
  have hF : InjOn F (closedBall z.1 r) := fun x hx x' hx' h =>
    congrArg Prod.fst (φ.injOn (hrs (hmem x hx _ hz2)).1 (hrs (hmem x' hx' _ hz2)).1
      (Prod.ext h ((hsnd x hx _ hz2).trans (hsnd x' hx' _ hz2).symm)))
  have hFc : ContinuousOn F (closedBall z.1 r) := continuous_fst.comp_continuousOn
    (hcont.comp (by fun_prop) fun x hx => hmem x hx _ hz2)
  obtain ⟨ρ, hρ, hρF⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1
    (Brouwer.mem_interior_image_of_injOn rfl hFc hF
      (mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ hr))))
  let G : E → E := fun w => (φ.symm (w, g z.2)).1
  have hG : ∀ w ∈ closedBall (F z.1) ρ,
      G w ∈ closedBall z.1 r ∧ F (G w) = w ∧ (w, g z.2) ∈ φ.target := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := hρF hw
    have hs := (hrs (hmem x hx _ hz2)).1
    have h1 : (F x, g z.2) = φ (x, z.2) := Prod.ext rfl (hsnd x hx _ hz2).symm
    have h2 : G (F x) = x := by
      show (φ.symm (F x, g z.2)).1 = x
      rw [h1, φ.left_inv hs]
    exact ⟨h2.symm ▸ hx, congrArg F h2, h1 ▸ φ.map_source hs⟩
  have hGc : ContinuousOn G (closedBall (F z.1) ρ) := continuous_fst.comp_continuousOn
    (φ.continuousOn_symm.comp (by fun_prop) fun w hw => (hG w hw).2.2)
  -- so do the slices near it
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_closedBall z r).uniformContinuousOn_of_continuous
      (continuous_fst.comp_continuousOn hcont)) ρ hρ
  have hsub : ∀ y ∈ ball z.2 (min δ r), y ∈ closedBall z.2 r := fun y hy =>
    ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hy)
  have key : ∀ y ∈ ball z.2 (min δ r), ∃ x ∈ closedBall z.1 r, (φ (x, y)).1 = F z.1 := by
    intro y hy
    have hyr := hsub y hy
    obtain ⟨w, hw, hfix⟩ := KashaevVolumeConjecture.exists_fixedPoint_of_convex
      (convex_closedBall (F z.1) ρ) (isCompact_closedBall (F z.1) ρ) ⟨_, mem_closedBall_self hρ.le⟩
      (F := fun w => w - (φ (G w, y)).1 + F z.1)
      (((continuousOn_id.sub (continuous_fst.comp_continuousOn (hcont.comp
        (hGc.prodMk continuousOn_const) fun w hw => hmem _ (hG w hw).1 _ hyr))).add
          continuousOn_const)) fun w hw => by
        have h1 := hclose _ (hmem _ (hG w hw).1 _ hz2) _ (hmem _ (hG w hw).1 _ hyr) (by
          rw [Prod.dist_eq, dist_self, dist_comm]
          exact max_le hδ.le (hy.le.trans (min_le_left _ _)))
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, ← dist_eq_norm]
        exact (congrArg (dist · _) (hG w hw).2.1).symm.trans_le h1
    refine ⟨G w, (hG w hw).1, ?_⟩
    have h2 : F z.1 - (φ (G w, y)).1 = 0 := by
      have h3 : w - (φ (G w, y)).1 + F z.1 = w := hfix
      rw [sub_add_eq_add_sub, sub_eq_iff_eq_add] at h3
      rw [sub_eq_zero]
      exact add_left_cancel h3
    exact (sub_eq_zero.1 h2).symm
  refine ⟨min δ r, lt_min hδ hr, ?_, fun y hy y' hy' h => ?_⟩
  · exact (continuous_snd.comp_continuousOn (hcont.comp (by fun_prop)
      fun y hy => hmem _ hz1 _ (hsub y hy))).congr fun y hy => (hsnd _ hz1 _ (hsub y hy)).symm
  · obtain ⟨x, hx, hxe⟩ := key y hy
    obtain ⟨x', hx', hxe'⟩ := key y' hy'
    have hs := hsnd x hx y (hsub y hy)
    have hs' := hsnd x' hx' y' (hsub y' hy')
    exact congrArg Prod.snd (φ.injOn (hrs (hmem x hx y (hsub y hy))).1
      (hrs (hmem x' hx' y' (hsub y' hy'))).1
      (Prod.ext (hxe.trans hxe'.symm) (hs.trans (h.trans hs'.symm))))

/-- **The maps of the shape `(f (x, y), g y)`.**  A homeomorphism between open subsets of `E × N`
belongs to the horizontal pseudogroup if and only if near every point of its domain the second
coordinate of its value is a function of the second coordinate alone. -/
theorem mem_horizontal_iff_eventually_snd_eq {φ : OpenPartialHomeomorph (E × N) (E × N)} :
    φ ∈ horizontal E N ↔ ∀ z ∈ φ.source, ∃ g : N → N, ∀ᶠ q in 𝓝 z, (φ q).2 = g q.2 := by
  refine ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · obtain ⟨g, -, -, hg⟩ := h z hz
    exact ⟨g, hg⟩
  · obtain ⟨g, hg⟩ := h z hz
    obtain ⟨δ, hδ, hc, hi⟩ := exists_injOn_of_eventually_snd_eq hz hg
    have hopen : IsOpenMap ((ball z.2 δ).domRestrict g) := fun U hU => by
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
      rw [image_domRestrict]
      exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hV.inter isOpen_ball)
        (hc.mono inter_subset_right) (hi.mono inter_subset_right)
    exact ⟨.ofContinuousOpenRestrict hi.toPartialEquiv hc hopen isOpen_ball, mem_univ _,
      mem_ball_self hδ, hg⟩

/-- **Foliations of codimension `k`** are the manifolds modelled on the pseudogroup `G` of the
homeomorphisms between open subsets of `ℝⁿ⁻ᵏ × ℝᵏ` that locally have the shape
`(x, y) ↦ (f (x, y), g y)`. -/
theorem codimensionFoliation_eq {n k : ℕ} {M : Type*} [TopologicalSpace M]
    {G : Pseudogroup (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k))}
    (hG : ∀ φ, φ ∈ G ↔ ∀ z ∈ φ.source,
      ∃ g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k), ∀ᶠ q in 𝓝 z, (φ q).2 = g q.2) :
    CodimensionFoliation n k M = G.Manifold M := by
  have h : G = horizontal _ _ := by
    have h1 : G.members = (horizontal _ _).members :=
      Set.ext fun φ => (hG φ).trans mem_horizontal_iff_eventually_snd_eq.symm
    cases G
    cases h1
    rfl
  rw [h]

end Topology.Pseudogroup
