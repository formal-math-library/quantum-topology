/-
Flatness of the branch set in a totally branched completion.
-/
import Canon.Lemmas.CassonGordon.SliceCover.SquareModel
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionChart
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CyclicDeck
import Canon.Lemmas.TopManifold.ProdSlice

/-!
# The branch set of a totally branched completion is flat

Let `p` be a covering of the complement of `Z` with deck transformation `T` whose powers are
transitive on the fibres.  It is totally branched over `Z` if arbitrarily near every point of `Z`
some point is joined to its translate by `T` in the covering.  Then the preimages of all punctured
tubes are connected, so over a flat chart of `Z`, inner or at the boundary, the completion has a
flat chart of the branch set.

## Main definitions

* `FarTopology.CG.IsTotallyBranched p T`: the condition at the branch set.
* `FarTopology.CG.planeTubeCoordinates`, `FarTopology.CG.halfPlaneTubeCoordinates`: coordinates.

## Main results

* `FarTopology.CG.exists_tube`: tubes in charts.
* `FarTopology.CG.IsTotallyBranched.hasFlatChartAt`,
  `FarTopology.CG.IsTotallyBranched.hasBoundaryChartAt`: the charts upstairs.
-/

open Set Metric Topology Function CassonGordon TopManifold

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] {Z : Set X} {E : Type} [TopologicalSpace E]

/-- The covering `p` of the complement of `Z` is totally branched over `Z`: the powers of the deck
transformation `T` are transitive on the fibres, and near every point of `Z` a point of the
covering is joined to its translate by `T`. -/
def IsTotallyBranched (p : E → ↥Zᶜ) (T : E ≃ₜ E) : Prop :=
  (∀ a, p (T a) = p a) ∧ (∀ a b, p a = p b → ∃ k : ℤ, (T ^ k) a = b) ∧
    ∀ x ∈ Z, ∀ U ∈ 𝓝 x, ∃ e, JoinedIn (p ⁻¹' (Subtype.val ⁻¹' U)) e (T e)

/-- The coordinates of a tube of a plane in four-space. -/
def planeTubeCoordinates : EuclideanSpace ℝ (Fin 2) × ℂ ≃ₜ EuclideanSpace ℝ (Fin 4) :=
  ((Homeomorph.refl _).prodCongr complexPlane.toHomeomorph).trans (euclideanAppend 2 2)

/-- The plane is the middle of its tube. -/
theorem planeTubeCoordinates_mem_coordPlane (y : EuclideanSpace ℝ (Fin 2) × ℂ) :
    planeTubeCoordinates y ∈ coordPlane 4 2 ↔ y.2 = 0 :=
  (euclideanAppend_mem_coordPlane _ _).trans
    (map_eq_zero_iff complexPlane complexPlane.injective)

/-- The coordinates of a tube of a half-plane in the half-space. -/
def halfPlaneTubeCoordinates :
    ↥{a : EuclideanSpace ℝ (Fin 2) | 0 ≤ a 0} × ℂ ≃ₜ EuclideanHalfSpace 4 :=
  ((Homeomorph.refl _).prodCongr complexPlane.toHomeomorph).trans (halfSpaceAppend 2 2)

/-- The half-plane is the middle of its tube. -/
theorem halfPlaneTubeCoordinates_mem_coordPlane
    (y : ↥{a : EuclideanSpace ℝ (Fin 2) | 0 ≤ a 0} × ℂ) :
    (halfPlaneTubeCoordinates y).1 ∈ coordPlane 4 2 ↔ y.2 = 0 :=
  (euclideanAppend_mem_coordPlane _ _).trans
    (map_eq_zero_iff complexPlane complexPlane.injective)

/-- The tube of the half-plane keeps the boundary coordinate. -/
theorem halfPlaneTubeCoordinates_apply_zero
    (y : ↥{a : EuclideanSpace ℝ (Fin 2) | 0 ≤ a 0} × ℂ) :
    (halfPlaneTubeCoordinates y).1 0 = y.1.1 0 :=
  euclideanAppend_apply_zero (k := 2) (m := 2) _ _

/-- A ball of a convex set of a normed space is contractible and locally path connected. -/
theorem contractible_ball_subtype {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set F}
    (hs : Convex ℝ s) (a : s) {r : ℝ} (hr : 0 < r) :
    ContractibleSpace ↥(ball a r) ∧ LocallyPathConnectedSpace ↥(ball a r) := by
  have : LocallyPathConnectedSpace s := hs.locallyPathConnectedSpace
  refine ⟨?_, isOpen_ball.locallyPathConnectedSpace⟩
  have : ContractibleSpace ↥(s ∩ ball (a : F) r) :=
    (hs.inter (convex_ball _ _)).contractibleSpace ⟨a, a.2, mem_ball_self hr⟩
  exact Homeomorph.contractibleSpace (Y := ↥(s ∩ ball (a : F) r))
    { toFun := fun b => ⟨b.1.1, b.1.2, b.2⟩
      invFun := fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Tubes in a chart.**  A chart which carries `Z` to the middle of coordinates `B × ℂ` gives
arbitrarily small tubes of `Z`. -/
theorem exists_tube {H B : Type} [TopologicalSpace H] [PseudoMetricSpace B] (Ψ : B × ℂ ≃ₜ H)
    {P : Set H} (hP : ∀ y, Ψ y ∈ P ↔ y.2 = 0) (Φ : OpenPartialHomeomorph X H) {x : X}
    (hx : x ∈ Φ.source) (hΦ : Φ '' (Φ.source ∩ Z) = Φ.target ∩ P) (hxZ : x ∈ Z) {U : Set X}
    (hU : U ∈ 𝓝 x) :
    ∃ (b : B) (r : ℝ) (hr : 0 < r) (ι : ↥(ball b r) × ↥(ball (0 : ℂ) r) → X),
      Φ x = Ψ (b, 0) ∧ IsOpenEmbedding ι ∧ range ι ⊆ U ∧
      ι (⟨b, mem_ball_self hr⟩, ⟨0, mem_ball_self hr⟩) = x ∧
      (∀ y, ι y ∈ Z ↔ (y.2 : ℂ) = 0) ∧
      ∀ y, ι y ∈ Φ.source ∧ Φ (ι y) = Ψ ((y.1 : B), (y.2 : ℂ)) := by
  obtain ⟨⟨b, v⟩, hbv⟩ := Ψ.surjective (Φ x)
  obtain rfl : v = 0 := (hP (b, v)).1 (hbv ▸ (mem_iff_of_image_source_inter_eq Φ hΦ hx).1 hxZ)
  have hW : Ψ ⁻¹' (Φ.target ∩ Φ.symm ⁻¹' interior U) ∈ 𝓝 (b, (0 : ℂ)) := by
    refine ((Φ.symm.isOpen_inter_preimage isOpen_interior).preimage Ψ.continuous).mem_nhds ?_
    simp only [mem_preimage, mem_inter_iff, hbv, OpenPartialHomeomorph.symm_source,
      Φ.map_source hx, Φ.left_inv hx, true_and]
    exact mem_interior_iff_mem_nhds.2 hU
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  rw [← ball_prod_same] at hrW
  let ι : ↥(ball b r) × ↥(ball (0 : ℂ) r) → X := fun y => Φ.symm (Ψ ((y.1 : B), (y.2 : ℂ)))
  have hmem : ∀ y : ↥(ball b r) × ↥(ball (0 : ℂ) r),
      Ψ ((y.1 : B), (y.2 : ℂ)) ∈ Φ.target ∧ ι y ∈ interior U := fun y => hrW ⟨y.1.2, y.2.2⟩
  have hin : IsOpenEmbedding fun y : ↥(ball b r) × ↥(ball (0 : ℂ) r) =>
      Ψ ((y.1 : B), (y.2 : ℂ)) :=
    Ψ.isOpenEmbedding.comp
      (isOpen_ball.isOpenEmbedding_subtypeVal.prodMap isOpen_ball.isOpenEmbedding_subtypeVal)
  refine ⟨b, r, hr, ι, hbv.symm, ?_, ?_, ?_, fun y => ?_,
    fun y => ⟨Φ.map_target (hmem y).1, Φ.right_inv (hmem y).1⟩⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (Φ.continuousOn_symm.comp_continuous hin.continuous fun y => (hmem y).1) (fun y y' h => ?_)
      fun O hO => ?_
    · exact hin.injective (Φ.symm.injOn (hmem y).1 (hmem y').1 h)
    · rw [show ι '' O = Φ.symm '' ((fun y => Ψ ((y.1 : B), (y.2 : ℂ))) '' O) from
        image_comp Φ.symm _ O]
      exact Φ.symm.isOpen_image_of_subset_source (hin.isOpenMap _ hO)
        (by rintro _ ⟨y, -, rfl⟩; exact (hmem y).1)
  · rintro _ ⟨y, rfl⟩
    exact interior_subset (hmem y).2
  · show Φ.symm (Ψ (b, 0)) = x
    rw [hbv, Φ.left_inv hx]
  · rw [mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target (hmem y).1), Φ.right_inv (hmem y).1]
    exact hP _

variable {p : E → ↥Zᶜ} {T : E ≃ₜ E}

/-- **Connected preimages.**  A path connected set of the complement over which some point is
joined to its translate has path connected preimage. -/
theorem IsTotallyBranched.isPathConnected_preimage (h : IsTotallyBranched p T)
    (hp : IsCoveringMap p) {B : Set ↥Zᶜ} (hB : IsPathConnected B) {e : E}
    (he : JoinedIn (p ⁻¹' B) e (T e)) : IsPathConnected (p ⁻¹' B) :=
  isPathConnected_preimage_of_joinedIn hp h.1 h.2.1 hB he

/-- The chart of the completion over a tube, in the coordinates of the tube. -/
theorem IsTotallyBranched.exists_chart (h : IsTotallyBranched p T) (hp : IsCoveringMap p) {n : ℕ}
    (hn : 0 < n) (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = n) {H B : Type} [TopologicalSpace H]
    [PseudoMetricSpace B]
    (hball : ∀ (b : B) {r : ℝ}, 0 < r →
      ContractibleSpace ↥(ball b r) ∧ LocallyPathConnectedSpace ↥(ball b r))
    (Ψ : B × ℂ ≃ₜ H) {P : Set H} (hP : ∀ y, Ψ y ∈ P ↔ y.2 = 0)
    (Φ : OpenPartialHomeomorph X H) {x : X} (hx : x ∈ Φ.source)
    (hΦ : Φ '' (Φ.source ∩ Z) = Φ.target ∩ P) (hxZ : x ∈ Z) :
    ∃ (b : B) (Φ' : OpenPartialHomeomorph (Completion p) H), Φ x = Ψ (b, 0) ∧
      Completion.ofBranch ⟨x, hxZ⟩ ∈ Φ'.source ∧
      Φ' (Completion.ofBranch ⟨x, hxZ⟩) = Ψ (b, 0) ∧
      Φ' '' (Φ'.source ∩ Completion.proj ⁻¹' Z) = Φ'.target ∩ P ∧
      IsPathConnected (Φ'.source ∩ range Completion.ofCover) := by
  obtain ⟨b, r, hr, ι, hb, hι, -, hι0, hιZ, -⟩ := exists_tube Ψ hP Φ hx hΦ hxZ Filter.univ_mem
  obtain ⟨_, _⟩ := hball b hr
  obtain ⟨e, he⟩ := h.2.2 x hxZ (range ι) (hι.isOpen_range.mem_nhds ⟨_, hι0⟩)
  have hpc : IsPathConnected (Subtype.val ⁻¹' range ι : Set ↥Zᶜ) := by
    have hi : IsInducing (Subtype.val : ↥Zᶜ → X) := IsInducing.subtypeVal
    rw [hi.isPathConnected_iff, Subtype.image_preimage_coe]
    have hm : IsPathConnected ((univ : Set ↥(ball b r)) ×ˢ
        (Subtype.val ⁻¹' ({0}ᶜ : Set ℂ) : Set ↥(ball (0 : ℂ) r))) := by
      refine isPathConnected_univ.prod ?_
      rw [IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe]
      have h1 : IsPathConnected (ball (0 : ℂ) r \ {0}) := by
        rw [← show Complex.exp '' (Complex.exp ⁻¹' (ball (0 : ℂ) r \ {0})) = ball 0 r \ {0} from
          image_preimage_eq_of_subset fun v hv => ⟨Complex.log v, Complex.exp_log hv.2⟩]
        refine IsPathConnected.image ?_ Complex.continuous_exp
        rw [preimage_exp_punctured hr]
        refine (convex_halfSpace_lt Complex.reLm.isLinear _).isPathConnected
          ⟨((Real.log r - 1 : ℝ) : ℂ), ?_⟩
        simp
      exact h1
    convert hm.image hι.continuous using 1
    ext z
    constructor
    · rintro ⟨hz, y, rfl⟩
      exact ⟨y, ⟨trivial, fun h0 => hz ((hιZ y).2 h0)⟩, rfl⟩
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩
      exact ⟨fun h0 => hy ((hιZ y).1 h0), y, rfl⟩
  have hpre := h.isPathConnected_preimage hp hpc he
  obtain ⟨g, hg, hproj, hgr⟩ := exists_completionChart hp hn hcard hr hι hιZ hpre
  have hD : IsOpen (rootDisc r n) := isOpen_ball.preimage (continuous_pow n)
  let j : ↥(ball b r) × ↥(rootDisc r n) → H := fun y => Ψ ((y.1 : B), (y.2 : ℂ))
  have hj : IsOpenEmbedding j := Ψ.isOpenEmbedding.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.prodMap hD.isOpenEmbedding_subtypeVal)
  have h0 : (0 : ℂ) ∈ rootDisc r n := by
    show (0 : ℂ) ^ n ∈ ball 0 r
    rw [zero_pow hn.ne']
    exact mem_ball_self hr
  let y₀ : ↥(ball b r) × ↥(rootDisc r n) := (⟨b, mem_ball_self hr⟩, ⟨0, h0⟩)
  have : Nonempty (↥(ball b r) × ↥(rootDisc r n)) := ⟨y₀⟩
  let G := hg.toOpenPartialHomeomorph g
  let J := hj.toOpenPartialHomeomorph j
  have hG : ∀ y, G.symm (g y) = y := fun y => G.left_inv (mem_univ y)
  have hZ' : ∀ y, g y ∈ Completion.proj ⁻¹' Z ↔ (y.2 : ℂ) = 0 := fun y => by
    rw [mem_preimage, hproj, hιZ, snd_rootPoint_eq_zero_iff hn]
  have hgy : g y₀ = Completion.ofBranch ⟨x, hxZ⟩ := by
    rw [Completion.eq_ofBranch_of_proj_mem ((hZ' y₀).2 rfl)]
    refine congrArg Completion.ofBranch (Subtype.ext ?_)
    show Completion.proj (g y₀) = x
    rw [hproj, ← hι0]
    exact congrArg ι (Prod.ext rfl (Subtype.ext (zero_pow hn.ne')))
  have hsrc : (G.symm.trans J).source = range g := by
    simp [G, J]
  have happ : ∀ y, (G.symm.trans J) (g y) = j y := fun y => congrArg j (hG y)
  refine ⟨b, G.symm.trans J, hb, ?_, ?_, ?_, ?_⟩
  · rw [hsrc, ← hgy]
    exact mem_range_self _
  · rw [← hgy, happ]
  rotate_left
  · have hc := hpre.image (Completion.isOpenEmbedding_ofCover (p := p) hp.continuous).continuous
    rw [hsrc, hgr, inter_comm, ← image_preimage_eq_range_inter]
    exact hc
  · rw [← (G.symm.trans J).image_source_eq_target, hsrc]
    ext z
    constructor
    · rintro ⟨_, ⟨⟨y, rfl⟩, hy⟩, rfl⟩
      exact ⟨⟨g y, mem_range_self y, rfl⟩, by rw [happ]; exact (hP _).2 ((hZ' y).1 hy)⟩
    · rintro ⟨⟨_, ⟨y, rfl⟩, rfl⟩, hy⟩
      rw [happ] at hy
      exact ⟨g y, ⟨mem_range_self y, (hZ' y).2 ((hP _).1 hy)⟩, rfl⟩

/-- **The branch set is flat.** -/
theorem IsTotallyBranched.hasFlatChartAt (h : IsTotallyBranched p T) (hp : IsCoveringMap p)
    {n : ℕ} (hn : 0 < n) (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = n) (z : Z)
    (hflat : HasFlatChartAt 4 2 Z (z : X)) :
    HasFlatChartAt 4 2 (Completion.proj (p := p) ⁻¹' Z) (Completion.ofBranch z) := by
  obtain ⟨Φ, hx, hΦ⟩ := hflat
  obtain ⟨b, Φ', -, hsrc, -, him, -⟩ := h.exists_chart hp hn hcard
    (fun b _ hr => ⟨(convex_ball b _).contractibleSpace ⟨b, mem_ball_self hr⟩,
      isOpen_ball.locallyPathConnectedSpace⟩)
    planeTubeCoordinates planeTubeCoordinates_mem_coordPlane Φ hx hΦ z.2
  exact ⟨Φ', hsrc, him⟩

/-- **The branch set is flat at the boundary.** -/
theorem IsTotallyBranched.hasBoundaryChartAt (h : IsTotallyBranched p T) (hp : IsCoveringMap p)
    {n : ℕ} (hn : 0 < n) (hcard : ∀ y, Nat.card (p ⁻¹' {y}) = n) (z : Z)
    (hflat : HasBoundaryChartAt 4 2 Z (z : X)) :
    HasBoundaryChartAt 4 2 (Completion.proj (p := p) ⁻¹' Z) (Completion.ofBranch z) := by
  obtain ⟨h2, Φ, hx, hx0, hΦ⟩ := hflat
  obtain ⟨b, Φ', hb, hsrc, hb', him, -⟩ := h.exists_chart hp hn hcard
    (fun b _ hr => contractible_ball_subtype
      (convex_halfSpace_ge (LinearMap.isLinear (PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0)) 0) b hr)
    halfPlaneTubeCoordinates (P := {y | y.1 ∈ coordPlane 4 2})
    halfPlaneTubeCoordinates_mem_coordPlane Φ hx hΦ z.2
  exact ⟨h2, Φ', hsrc, by rw [hb', ← hb]; exact hx0, him⟩

end FarTopology.CG
