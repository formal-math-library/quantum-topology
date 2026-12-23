import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleSlices
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PresentedLevel

/-!
# The pieces of a level at a saddle of index one

The legs of a saddle lie in pieces of the level below, as discs. Putting the tube in place of
their unit balls gives slices of the punctured pieces, with the spin structures of the pieces off
the closed balls, which meet the orbits of the level above once.

## Main definitions

* `Canon.IsFlowSliceAt`, `Canon.insertAlong`.

## Main results

* `Canon.IsFlowSliceAt.insertAlong`, `Canon.IsFlowSlice.agreesAlong`,
  `Canon.exists_lift_of_sigma`, `Canon.IsFlowSlice.exists_disc_lift`,
  `Canon.IsSaddleBox.isPresentedLevel_upper`.
-/

noncomputable section

open Module Set Filter Function Metric Bundle TopologicalSpace Topology
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {oX : ManifoldOrientation (𝓡 4) X}
  {v : X → EuclideanSpace ℝ (Fin 4)}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E₃ Y] [IsManifold (𝓡 3) ∞ Y]
  {o : ManifoldOrientation (𝓡 3) Y}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace E₃ Z] [IsManifold (𝓡 3) ∞ Z]
  {oZ : ManifoldOrientation (𝓡 3) Z}

/-- The map is smooth at the point and some positive frame there completes to a positive
frame. -/
def IsFlowSliceAt (oX : ManifoldOrientation (𝓡 4) X) (v : X → EuclideanSpace ℝ (Fin 4))
    (o : ManifoldOrientation (𝓡 3) Y) (κ : Y → X) (y : Y) : Prop :=
  ContMDiffAt (𝓡 3) (𝓡 4) ∞ κ y ∧ ∃ e : Fin 3 → TangentBundle (𝓡 3) Y, (∀ i, (e i).proj = y) ∧
    IsPositiveTangentFrame o e ∧ IsPositiveTangentFrame oX (sliceTuple v κ e)

/-- A slice is a slice at each point. -/
theorem IsFlowSlice.isFlowSliceAt {κ : Y → X} (h : IsFlowSlice oX v o κ) (y : Y) :
    IsFlowSliceAt oX v o κ y := by
  obtain ⟨e, he, hep⟩ := exists_isPositiveTangentFrame o y
  exact ⟨h.contMDiff.contMDiffAt, e, he, hep, h.oriented e hep⟩

namespace IsFlowSliceAt

variable {κ κ' : Y → X} {y : Y}

/-- Being a slice at every point is being a slice. -/
theorem isFlowSlice (h : ∀ y, IsFlowSliceAt oX v o κ y) : IsFlowSlice oX v o κ :=
  IsFlowSlice.mk_of_exists (fun y => (h y).1) fun y => (h y).2

/-- Being a slice at a point depends on the map near the point only. -/
theorem congr (h : IsFlowSliceAt oX v o κ y) (he : κ' =ᶠ[𝓝 y] κ) :
    IsFlowSliceAt oX v o κ' y := by
  obtain ⟨hs, e, hey, hep, ht⟩ := h
  refine ⟨hs.congr_of_eventuallyEq he, e, hey, hep, ?_⟩
  convert ht using 1
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · rw [sliceTuple_last, sliceTuple_last, hey 0, he.eq_of_nhds]
  · rw [sliceTuple_castSucc, sliceTuple_castSucc, tangentMap, tangentMap, hey l, he.mfderiv_eq]
    exact TotalSpace.ext he.eq_of_nhds HEq.rfl

/-- A slice at the image of a point composed with a map preserving orientation. -/
theorem comp {g : Z → Y} {z : Z} (h : IsFlowSliceAt oX v o κ (g z))
    (hg : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g z) (hgo : PreservesOrientationAt oZ o g z) :
    IsFlowSliceAt oX v oZ (κ ∘ g) z := by
  obtain ⟨hs, e, he, hep, ht⟩ := h
  obtain ⟨a, ha, hap⟩ := exists_isPositiveTangentFrame oZ z
  refine ⟨hs.comp z hg, a, ha, hap, ?_⟩
  rw [← IsFlowSlice.sliceTuple_comp (hs.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp)) ha]
  exact isPositiveTangentFrame_sliceTuple_of_one he (fun i => congrArg g (ha i)) hep
    (hgo.isPositiveTangentFrame_map ha hap) ht

/-- A composite with an orientation-preserving local diffeomorphism is a slice only if the map is
one at the image. -/
theorem of_comp {g : Z → Y} {z : Z} (h : IsFlowSliceAt oX v oZ (κ ∘ g) z)
    (hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z) (hgo : PreservesOrientationAt oZ o g z) :
    IsFlowSliceAt oX v o κ (g z) := by
  obtain ⟨hs, e, he, hep, ht⟩ := h
  have hκ : ContMDiffAt (𝓡 3) (𝓡 4) ∞ κ (g z) := hg.contMDiffAt_comp_iff_o.1 hs
  refine ⟨hκ, fun i => tangentMap (𝓡 3) (𝓡 3) g (e i), fun i => congrArg g (he i),
    hgo.isPositiveTangentFrame_map he hep, ?_⟩
  rw [IsFlowSlice.sliceTuple_comp (hκ.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp)) he]
  exact ht

end IsFlowSliceAt

open Classical in
/-- The map `κ` with `γ` in place of its values on the unit ball of the disc `i`. -/
def insertAlong (κ : Y → X) (i : E₃ → Y) (γ : E₃ → X) (y : Y) : X :=
  if y ∈ i '' ball 0 1 then γ (invFun i y) else κ y

variable {κ : Y → X} {i : E₃ → Y} {γ : E₃ → X}

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E₃ Y] [IsManifold (𝓡 3) ∞ Y] in
/-- On the unit ball of the disc the value is the inserted one. -/
theorem insertAlong_of_lt (hi : Injective i) {w : E₃} (hw : ‖w‖ < 1) :
    insertAlong κ i γ (i w) = γ w := by
  rw [insertAlong, if_pos (mem_image_of_mem i (mem_ball_zero_iff.2 hw)),
    leftInverse_invFun hi w]

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E₃ Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Off the unit ball of the disc the value is the old one. -/
theorem insertAlong_of_notMem {y : Y} (hy : y ∉ i '' ball 0 1) :
    insertAlong κ i γ y = κ y := if_neg hy

/-- Inserting a slice of the punctured ball which agrees near the unit sphere gives a slice away
from the centre. -/
theorem IsFlowSliceAt.insertAlong [T2Space Y] {oi : ManifoldOrientation (𝓡 3) E₃}
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i) (hinj : Injective i)
    (hio : IsOrientationPreserving oi o i)
    (hγ : IsFlowSlice oX v (oi.restrict ⟨puncturedUnitBall 3, isOpen_puncturedUnitBall 3⟩)
      (γ ∘ Subtype.val))
    (hend : ∀ w, 3 / 4 ≤ ‖w‖ → ‖w‖ < 1 → γ w = κ (i w)) {y : Y} (hy : y ≠ i 0)
    (hκ : y ∉ i '' closedBall 0 (3 / 4) → IsFlowSliceAt oX v o κ y) :
    IsFlowSliceAt oX v o (Canon.insertAlong κ i γ) y := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  by_cases hin : y ∈ i '' ball 0 1
  · obtain ⟨w, hw, rfl⟩ := hin
    set U : Opens E₃ := ⟨puncturedUnitBall 3, isOpen_puncturedUnitBall 3⟩
    let z : U := ⟨w, hw, fun e => hy (congrArg i e)⟩
    have he : Canon.insertAlong κ i γ ∘ (i ∘ Subtype.val) = (γ ∘ Subtype.val : U → X) :=
      funext fun u => insertAlong_of_lt hinj (mem_ball_zero_iff.1 u.2.1)
    refine IsFlowSliceAt.of_comp (g := i ∘ Subtype.val) (z := z) (he ▸ hγ.isFlowSliceAt z)
      ((U.isLocalDiffeomorph_val z).comp (K := 𝓡 3) (P := Y) (hi w)) ?_
    exact PreservesOrientationAt.comp (hio w) (oi.isOrientationPreserving_restrict U z)
      ((hi w).mdifferentiableAt hn) ((U.isLocalDiffeomorph_val z).mdifferentiableAt hn)
  · have hC : IsClosed (i '' closedBall 0 (3 / 4)) :=
      ((isCompact_closedBall _ _).image hi.contMDiff.continuous).isClosed
    have hout : y ∉ i '' closedBall 0 (3 / 4) := fun h =>
      hin (image_mono (closedBall_subset_ball (by norm_num)) h)
    refine (hκ hout).congr ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hout] with u hu
    by_cases h : u ∈ i '' ball 0 1
    · obtain ⟨w, hw, rfl⟩ := h
      rw [insertAlong_of_lt hinj (mem_ball_zero_iff.1 hw),
        hend w (not_lt.1 fun hlt => hu ⟨w, mem_closedBall_zero_iff.2 hlt.le, rfl⟩)
          (mem_ball_zero_iff.1 hw)]
    · exact insertAlong_of_notMem h

/-- Slices equal off a closed set give spin structures agreeing off it. -/
theorem IsFlowSlice.agreesAlong {φ : ℝ → X → X}
    {hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X)}
    (hφ : IsFlowOf φ v) {κ' : Z → X} (h : IsFlowSlice oX v o κ) (h' : IsFlowSlice oX v oZ κ')
    (τ : ManifoldSpinStructure oX 4) {U : Opens Y} {ψ : U → Z}
    (hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) {K : Set Y} (hK : IsClosed K)
    (heq : ∀ u : U, (u : Y) ∉ K → κ' (ψ u) = κ u) :
    (h.restrictSpin hv τ).AgreesAlong (h'.restrictSpin hv τ) ψ K := by
  intro e g d hoff hg hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have : Nonempty Z := ⟨ψ (e 1 0).proj⟩
  let j : Y → Z := Function.extend Subtype.val ψ fun _ => ψ (e 1 0).proj
  have hj : j ∘ Subtype.val = ψ :=
    funext fun u => Subtype.val_injective.extend_apply ψ (fun _ => ψ (e 1 0).proj) u
  refine h.monodromy_eq_of_retime hv h' hφ (U.isOpen.sdiff hK) (T := fun _ => 0) (j := j)
    contMDiffOn_const (fun y hy => ?_) (fun y hy => ?_) τ g d (fun z => ?_) fun z k => ?_
  · refine (contMDiffAt_subtype_iff (x := (⟨y, hy.1⟩ : U)).1 ?_).contMDiffWithinAt
    rw [show (fun u : U => j u) = ψ from hj]
    exact hψ.contMDiffAt
  · rw [show j y = ψ ⟨y, hy.1⟩ from congrFun hj ⟨y, hy.1⟩, heq ⟨y, hy.1⟩ hy.2, hφ.map_zero]
  · rw [hg z 0]
    exact ⟨(e z 0).proj.2, hoff z 0⟩
  · rw [hd z k, hg z k, ← hj]
    refine tangentMap_comp_at (e z k) ((contMDiffAt_subtype_iff.1 ?_).mdifferentiableAt hn)
      ((U.isLocalDiffeomorph_val _).mdifferentiableAt hn)
    rw [show (fun u : U => j u) = ψ from hj]
    exact hψ.contMDiffAt

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] in
/-- A continuous map of a preconnected space into a finite disjoint union of compact slices lifts
to one of them. -/
theorem exists_lift_of_sigma [T2Space X] {ι : Type} [Finite ι] {M : ι → Type}
    [∀ k, TopologicalSpace (M k)] [∀ k, CompactSpace (M k)] {κ : ∀ k, M k → X}
    (hκ : ∀ k, Continuous (κ k)) (hinj : Injective fun p : Σ k, M k => κ p.1 p.2)
    {W : Type} [TopologicalSpace W] [PreconnectedSpace W] [Nonempty W] {g : W → X}
    (hg : Continuous g) (hrange : ∀ w, g w ∈ ⋃ k, range (κ k)) :
    ∃ (k : ι) (l : W → M k), Continuous l ∧ ∀ w, κ k (l w) = g w := by
  have hc : Continuous fun p : Σ k, M k => κ p.1 p.2 := continuous_sigma hκ
  have hemb := (hc.isClosedEmbedding hinj).isEmbedding
  have hmem : ∀ w, g w ∈ range fun p : Σ k, M k => κ p.1 p.2 := fun w => by
    obtain ⟨k, y, hy⟩ := mem_iUnion.1 (hrange w)
    exact ⟨⟨k, y⟩, hy⟩
  choose L hL using hmem
  have hLc : Continuous L := hemb.continuous_iff.2 (hg.congr fun w => (hL w).symm)
  obtain ⟨k, hk⟩ : ∃ k, range L ⊆ range (Sigma.mk k) := by
    obtain ⟨w₀⟩ := ‹Nonempty W›
    refine ⟨(L w₀).1, ?_⟩
    have h1 : IsClopen (range (Sigma.mk (β := M) (L w₀).1)) :=
      ⟨isClosed_range_sigmaMk, isOpen_range_sigmaMk⟩
    exact (isPreconnected_range hLc).subset_isClopen h1
      ⟨L w₀, mem_range_self w₀, (L w₀).2, rfl⟩
  choose l hl using fun w => hk (mem_range_self w)
  refine ⟨k, l, (IsEmbedding.sigmaMk.continuous_iff).2 (hLc.congr fun w => (hl w).symm),
    fun w => ?_⟩
  exact (congrArg (fun p : Σ k, M k => κ p.1 p.2) (hl w)).trans (hL w)

/-- An injective slice of three-space lifted to a slice is a disc. -/
theorem IsFlowSlice.exists_disc_lift {P : Type} [TopologicalSpace P] [ChartedSpace E₃ P]
    [IsManifold (𝓡 3) ∞ P] {oP : ManifoldOrientation (𝓡 3) P} {κ : P → X}
    (h : IsFlowSlice oX v oP κ) {oi : ManifoldOrientation (𝓡 3) E₃} {γ : E₃ → X}
    (hγ : IsFlowSlice oX v oi γ) (hinj : Injective γ) {i : E₃ → P} (hi : Continuous i)
    (he : ∀ w, κ (i w) = γ w) :
    IsOpenEmbedding i ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i ∧
      IsOrientationPreserving oi oP i := by
  obtain rfl : κ ∘ i = γ := funext he
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ i := fun w =>
    h.contMDiffAt_lift hi.continuousAt hγ.contMDiff.contMDiffAt
  have hb := fun w => h.preservesOrientationAt_lift (hs.mdifferentiable (by simp) w) hγ
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i := fun w =>
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint univ_mem
      hs.contMDiffOn (hb w).1
  exact ⟨.of_continuous_injective_isOpenMap hi hinj.of_comp hl.isOpenMap, hl, fun w => (hb w).2⟩

namespace IsSaddleBox

variable {f : X → ℝ} {φ : ℝ → X → X} {p : X}
  {χ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4))} {r δ ε : ℝ}
  (hb : IsSaddleBox f v p χ r δ ε)
  {hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X)}
include hb

/-- The tube over the reversed radius, a slice of the punctured unit ball for the opposite
orientation. -/
theorem isFlowSlice_tube_radiusFlip
    (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X))
    (hsign : IsPositiveTangentFrame oX (sliceTuple v (saddleLeg χ δ ε (-1))
      fun i => ⟨0, EuclideanSpace.single i 1⟩)) :
    IsFlowSlice oX v ((-standardOrientation 3).restrict
        ⟨puncturedUnitBall 3, isOpen_puncturedUnitBall 3⟩)
      (saddleBoxTube χ δ ε ∘ radiusFlip ∘ Subtype.val) := by
  set U : Opens E₃ := ⟨puncturedUnitBall 3, isOpen_puncturedUnitBall 3⟩
  refine IsFlowSliceAt.isFlowSlice fun z => ?_
  have hw : radiusFlip (z : E₃) ∈ puncturedUnitBall 3 := radiusFlip_mem z.2
  have hT : IsFlowSliceAt oX v (standardOrientation 3) (saddleBoxTube χ δ ε)
      (radiusFlip (z : E₃)) :=
    IsFlowSliceAt.of_comp (g := Subtype.val) (z := (⟨_, hw⟩ : U))
      ((hb.isFlowSlice_tube hv hsign).isFlowSliceAt _) (U.isLocalDiffeomorph_val _)
      ((standardOrientation 3).isOrientationPreserving_restrict U _)
  have hflip := isLocalDiffeomorphAt_radiusFlip z.2
  have hval : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → E₃) z :=
    U.isLocalDiffeomorph_val z
  refine hT.comp (g := radiusFlip ∘ Subtype.val)
    (hflip.contMDiffAt.comp z hval.contMDiffAt) ?_
  refine PreservesOrientationAt.comp (o' := -standardOrientation 3) ?_
    ((-standardOrientation 3).isOrientationPreserving_restrict U z)
    (hflip.mdifferentiableAt (by simp)) (hval.mdifferentiableAt (by simp))
  exact preservesOrientationAt_neg_left_iff.2 (preservesOrientationAt_radiusFlip (m := 2) z.2)

omit [IsManifold (𝓡 4) ∞ X] in
/-- Near the unit sphere the tube over the reversed radius is the positive leg. -/
theorem saddleBoxTube_radiusFlip {w : E₃} (hw : 3 / 4 ≤ ‖w‖) (hw1 : ‖w‖ < 1) :
    saddleBoxTube χ δ ε (radiusFlip w) = saddleLeg χ δ ε 1 w := by
  have hU : w ∈ puncturedUnitBall 3 := ⟨mem_ball_zero_iff.2 hw1, fun e => by
    rw [mem_singleton_iff.1 e, norm_zero] at hw
    norm_num at hw⟩
  have h' := radiusFlip_mem hU
  rw [saddleBoxTube_of_le χ hb.ε_pos (fun e => h'.2 e) (by rw [norm_radiusFlip hU]; linarith)]
  exact congrArg _ (radiusFlip_radiusFlip hU)

variable {τ : ManifoldSpinStructure oX 4} {fl : Prop} {m : ZMod 16}

/-- A presented level below the saddle gives one above once the pieces at the legs are replaced by
a slice parametrising them without the open unit balls of the legs, with the tube. -/
theorem isPresentedLevel_upper [T2Space X] (hg : IsGradientLike f v) (hφ : IsFlowOf φ v)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hinj : InjOn f {q | IsCriticalPoint (𝓡 4) f q})
    {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → PresentedSlice hv τ fl}
    (hP : Injective fun p : Σ k, (P k).space.carrier => (P p.1).map p.2)
    (hrange : (⋃ k, range (P k).map) = f ⁻¹' {f p - δ}) (hm : ∑ k, (P k).residue = m)
    (S : Finset ι)
    (hlegs : saddleLeg χ δ ε (-1) '' ball 0 1 ∪ saddleLeg χ δ ε 1 '' ball 0 1 ⊆
      ⋃ k ∈ S, range (P k).map)
    {Q : PresentedSlice hv τ fl} (hQres : Q.residue = ∑ k ∈ S, (P k).residue)
    (hQinj : Injective Q.map)
    (hQ : range Q.map = (⋃ k ∈ S, range (P k).map) \
        (saddleLeg χ δ ε (-1) '' ball 0 1 ∪ saddleLeg χ δ ε 1 '' ball 0 1) ∪
      saddleBoxTube χ δ ε '' puncturedUnitBall 3) :
    IsPresentedLevel hv τ f (f p + δ) m fl := by
  set B := saddleLeg χ δ ε (-1) '' ball 0 1 ∪ saddleLeg χ δ ε 1 '' ball 0 1
  have hB : ∀ {s : ℝ}, s = 1 ∨ s = -1 → saddleLeg χ δ ε s '' ball 0 1 ⊆ B := by
    rintro s (rfl | rfl)
    exacts [subset_union_right, subset_union_left]
  have hlow : ∀ k y, f ((P k).map y) = f p - δ := fun k y =>
    hrange.subset (mem_iUnion_of_mem k (mem_range_self y))
  have huniq : ∀ {k l : ι} {y : (P k).space.carrier} {z : (P l).space.carrier},
      (P k).map y = (P l).map z → k = l := fun {k l y z} e =>
    congrArg Sigma.fst (@hP ⟨k, y⟩ ⟨l, z⟩ e)
  let R : Option {k // k ∉ S} → PresentedSlice hv τ fl := fun o => o.elim Q fun k => P k.1
  -- the points of the new slices
  have hR : ∀ (q : Σ o, (R o).space.carrier),
      (f ((R q.1).map q.2) = f p - δ ∧ (R q.1).map q.2 ∉ B) ∨
        (R q.1).map q.2 ∈ saddleBoxTube χ δ ε '' puncturedUnitBall 3 := by
    rintro ⟨_ | ⟨k, hk⟩, y⟩
    · rcases hQ.subset (mem_range_self y) with ⟨h1, h2⟩ | h
      · refine .inl ⟨?_, h2⟩
        obtain ⟨k, -, z, hz⟩ := mem_iUnion₂.1 h1
        exact (congrArg f hz).symm.trans (hlow k z)
      · exact .inr h
    · refine .inl ⟨hlow k y, fun h => hk ?_⟩
      obtain ⟨l, hl, z, hz⟩ := mem_iUnion₂.1 (hlegs h)
      obtain rfl : l = k := huniq hz
      exact hl
  have hkey : ∀ (w : E₃) (z : X) (t : ℝ), w ∈ puncturedUnitBall 3 → f z = f p - δ → z ∉ B →
      φ t (saddleBoxTube χ δ ε w) ≠ z := fun w z t hw hz hzB e => by
    obtain ⟨s, hs, w', hw', rfl, -⟩ := hb.exists_leg_of_flow_tube hg hφ hf hv (fun h => hw.2 h)
      (mem_ball_zero_iff.1 hw.1) hz e
    exact hzB (hB hs (mem_image_of_mem _ (mem_ball_zero_iff.2 hw')))
  have hsame : ∀ (q q' : Σ o, (R o).space.carrier), (R q.1).map q.2 = (R q'.1).map q'.2 →
      q = q' := by
    have hcase : ∀ (k : {k // k ∉ S}) (y : (P k.1).space.carrier) (z : Q.space.carrier),
        (P k.1).map y ≠ Q.map z := fun k y z e => by
      rcases hQ.subset (mem_range_self z) with ⟨h1, -⟩ | ⟨w, hw, hwe⟩
      · obtain ⟨l, hl, u, hu⟩ := mem_iUnion₂.1 h1
        exact k.2 (by rw [← huniq (hu.trans e.symm)]; exact hl)
      · rcases hR ⟨some k, y⟩ with ⟨h1, h2⟩ | h
        · exact hkey w _ 0 hw h1 h2 (by rw [hφ.map_zero]; exact hwe.trans e.symm)
        · obtain ⟨w', hw', h'⟩ := h
          refine hkey w' _ 0 hw' (hlow k.1 y) (fun hB' => k.2 ?_) (by rw [hφ.map_zero]; exact h')
          obtain ⟨l, hl, u, hu⟩ := mem_iUnion₂.1 (hlegs hB')
          rw [← huniq hu]
          exact hl
    rintro ⟨_ | k, y⟩ ⟨_ | l, z⟩ e
    · exact congrArg _ (hQinj e)
    · exact absurd e.symm (hcase l z y)
    · exact absurd e (hcase k y z)
    · obtain rfl : k = l := Subtype.ext (huniq e)
      exact congrArg _ (eq_of_heq (Sigma.mk.inj (@hP ⟨k.1, y⟩ ⟨k.1, z⟩ e)).2)
  refine IsPresentedLevel.of_orbits hg hφ hf hb.level_upper_ne R (fun o y => ?_)
    (fun q q' t e => hsame q q' ?_) (fun x hx => ?_) ?_
  · rcases hR ⟨o, y⟩ with ⟨h1, h2⟩ | ⟨w, hw, hwe⟩
    · exact hb.mem_levelReach_of_lower hg hφ hf hv hinj h1 fun s hs e =>
        h2 (hB hs ⟨0, mem_ball_self one_pos, e.symm⟩)
    · exact hwe ▸ hb.saddleBoxTube_mem_levelReach hg hφ hf hv hinj fun h => hw.2 h
  · have hback : φ (-t) ((R q'.1).map q'.2) = (R q.1).map q.2 := by
      rw [← e, ← hφ.map_add, neg_add_cancel, hφ.map_zero]
    rcases hR q with ⟨h1, h2⟩ | ⟨w, hw, hwe⟩ <;> rcases hR q' with ⟨h1', h2'⟩ | ⟨w', hw', hwe'⟩
    · have ht := hg.levelTime_eq hφ hf hb.level_lower_ne (x := (R q.1).map q.2) (t := t)
        (e ▸ h1')
      rw [hg.levelTime_eq hφ hf hb.level_lower_ne (t := 0) (by rw [hφ.map_zero]; exact h1)] at ht
      rwa [← ht, hφ.map_zero] at e
    · exact absurd (hwe' ▸ hback) (hkey w' _ _ hw' h1 h2)
    · exact absurd (hwe ▸ e) (hkey w _ _ hw h1' h2')
    · rw [← hwe, ← hwe'] at e ⊢
      rw [hb.eq_of_flow_tube hg hφ hf hv (fun h => hw.2 h) (mem_ball_zero_iff.1 hw.1)
        (fun h => hw'.2 h) (mem_ball_zero_iff.1 hw'.1) e]
  · have htube : ∀ (w : E₃) (t : ℝ), w ∈ puncturedUnitBall 3 →
        φ t (saddleBoxTube χ δ ε w) = x → ∃ o y t, φ t ((R o).map y) = x := fun w t hw e => by
      obtain ⟨y, hy⟩ := hQ.superset (.inr (mem_image_of_mem _ hw))
      exact ⟨none, y, t, by rw [show (R none).map y = saddleBoxTube χ δ ε w from hy]; exact e⟩
    rcases hb.reach_or_tube hg hφ hf hv hinj hx with ⟨t, ht⟩ | ⟨w, hw0, hw1, t, e⟩
    · set z := φ t x
      have hzx : φ (-t) z = x := by rw [← hφ.map_add, neg_add_cancel, hφ.map_zero]
      by_cases hzB : z ∈ B
      · obtain ⟨s, hs, w, hw, hwz⟩ : ∃ s, (s = 1 ∨ s = -1) ∧
            ∃ w ∈ ball (0 : E₃) 1, saddleLeg χ δ ε s w = z :=
          hzB.elim (fun h => ⟨-1, .inr rfl, h⟩) fun h => ⟨1, .inl rfl, h⟩
        have hw0 : w ≠ 0 := by
          rintro rfl
          exact hb.leg_zero_notMem_levelReach hg hφ hf hv hs ⟨-t, by rw [hwz, hzx]; exact hx⟩
        obtain ⟨w', hw', hw'1, t', e⟩ :=
          hb.exists_flow_tube_eq_leg hφ hv hs hw0 (mem_ball_zero_iff.1 hw)
        exact htube w' (-t + t') ⟨mem_ball_zero_iff.2 hw'1, hw'⟩
          (by rw [hφ.map_add, e, hwz, hzx])
      · obtain ⟨k, y, hy⟩ := mem_iUnion.1 (hrange.superset ht)
        by_cases hk : k ∈ S
        · obtain ⟨y', hy'⟩ := hQ.superset
            (.inl ⟨mem_iUnion₂.2 ⟨k, hk, y, hy⟩, hzB⟩)
          exact ⟨none, y', -t, by rw [show (R none).map y' = z from hy']; exact hzx⟩
        · exact ⟨some ⟨k, hk⟩, y, -t, by rw [show (R (some ⟨k, hk⟩)).map y = z from hy]; exact hzx⟩
    · exact htube w t ⟨mem_ball_zero_iff.2 hw1, hw0⟩ e
  · rw [Fintype.sum_option, ← hm, ← Finset.sum_add_sum_compl S fun k => (P k).residue]
    refine congrArg₂ (· + ·) hQres ?_
    rw [Finset.sum_subtype (Sᶜ) (p := fun k => k ∉ S) (fun k => Finset.mem_compl)]
    rfl

end IsSaddleBox

end Canon

end
