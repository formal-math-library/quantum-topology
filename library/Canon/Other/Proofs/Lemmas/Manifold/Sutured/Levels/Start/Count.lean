import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.BorderedEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Finite
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.LevelRegion
import Canon.Other.Proofs.Lemmas.Topology.CutComponents
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The index of a spherical level with all sutures filled

The essential curves of a spherical level cut it into one part more than there are curves. A part
next to an essential curve on the side of the piece has a kept face. When no curve without sutures
is the one essential curve of a component of the level outside the piece, every other part has two
essential curves on its border or one with sutures, and so the index is at most twice the sutures
on the level less four.

## Main results

* `Canon.Sutured.Piece.IsRegularLevel.levelIndex_le_of_filled`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- Let the parts of a space where `f` is positive be locally connected at its non-negative
points and dense there. Then the points where `f` is non-negative next to the positive part of one
component of a set that holds all positive points make a union of components. -/
theorem subset_closure_component_inter {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hloc : ∀ x, ∃ W, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ {y | 0 < f y}))
    (hdense : ∀ x, 0 ≤ f x → x ∈ closure {y | 0 < f y}) {M K Y : Set X}
    (hM : {y | 0 < f y} ⊆ M) (hK : K ∈ connectedComponentIn M '' M) (hY : IsPreconnected Y)
    (hYf : Y ⊆ {y | 0 ≤ f y}) (hne : (Y ∩ closure (K ∩ {y | 0 < f y})).Nonempty) :
    Y ⊆ closure (K ∩ {y | 0 < f y}) := by
  set S := closure (K ∩ {y | 0 < f y})
  set U := ⋃₀ {W | IsOpen W ∧ W ∩ {y | 0 < f y} ⊆ K}
  have hSU : S ⊆ U := fun x hx => by
    obtain ⟨W, hW, hxW, hWp⟩ := hloc x
    obtain ⟨y, hyW, hyK, hy⟩ := mem_closure_iff.1 hx W hW hxW
    refine ⟨W, ⟨hW, fun u hu => ?_⟩, hxW⟩
    obtain ⟨a, -, rfl⟩ := hK
    rw [connectedComponentIn_eq hyK]
    exact hWp.subset_connectedComponentIn ⟨hyW, hy⟩ (fun v hv => hM hv.2) hu
  have hUS : Y ∩ U ⊆ S := fun x ⟨hxY, W, ⟨hW, hWK⟩, hxW⟩ =>
    mem_closure_iff.2 fun V hV hxV => by
      obtain ⟨y, ⟨hyV, hyW⟩, hy⟩ :=
        mem_closure_iff.1 (hdense x (hYf hxY)) (V ∩ W) (hV.inter hW) ⟨hxV, hxW⟩
      exact ⟨y, hyV, hWK ⟨hyW, hy⟩, hy⟩
  intro x hx
  by_contra hxS
  obtain ⟨a, haY, haS⟩ := hne
  obtain ⟨y, hyY, hyU, hyS⟩ := hY U Sᶜ (isOpen_sUnion fun W hW => hW.1)
    isClosed_closure.isOpen_compl (fun y _ => (em (y ∈ S)).imp (fun h => hSU h) id)
    ⟨a, haY, hSU haS⟩ ⟨x, hx, hxS⟩
  exact hyS (hUS ⟨hyY, hyU⟩)

/-- Only one component reaches such a point. -/
theorem component_eq_of_mem_closure {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hloc : ∀ x, ∃ W, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ {y | 0 < f y})) {M K K' : Set X}
    (hM : {y | 0 < f y} ⊆ M) (hK : K ∈ connectedComponentIn M '' M)
    (hK' : K' ∈ connectedComponentIn M '' M) {x : X} (hx : x ∈ closure (K ∩ {y | 0 < f y}))
    (hx' : x ∈ closure (K' ∩ {y | 0 < f y})) : K = K' := by
  obtain ⟨W, hW, hxW, hWp⟩ := hloc x
  obtain ⟨y, hyW, hyK, hy⟩ := mem_closure_iff.1 hx W hW hxW
  obtain ⟨y', hyW', hyK', hy'⟩ := mem_closure_iff.1 hx' W hW hxW
  obtain ⟨a, -, rfl⟩ := hK
  obtain ⟨b, -, rfl⟩ := hK'
  have h := hWp.subset_connectedComponentIn (F := M) ⟨hyW, hy⟩ (fun v hv => hM hv.2) ⟨hyW', hy'⟩
  rw [connectedComponentIn_eq hyK, connectedComponentIn_eq h, connectedComponentIn_eq hyK']

namespace Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {P : Piece N} {z : N → ℝ} {r : ℝ}

omit [T2Space N] in
/-- Near each point of a regular level the two sides are connected, and a point that is not on a
side is next to the other. -/
private theorem IsRegularLevel.exists_sides (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) [LocallyConnectedSpace (z ⁻¹' {r} : Set N)]
    (x : (z ⁻¹' {r} : Set N)) {U : Set N} (hU : IsOpen U) (hxU : x.1 ∈ U) :
    ∃ W : Set (z ⁻¹' {r} : Set N), IsOpen W ∧ x ∈ W ∧ W ⊆ Subtype.val ⁻¹' U ∧ ∀ s : ℝ, s ≠ 0 →
      IsPreconnected (W ∩ {y | 0 < s * P.height y.1}) ∧
        (0 ≤ s * P.height x.1 → x ∈ closure {y : (z ⁻¹' {r} : Set N) | 0 < s * P.height y.1}) := by
  have hc : Continuous fun y : (z ⁻¹' {r} : Set N) => P.height y.1 :=
    P.continuous_height.comp continuous_subtype_val
  by_cases hx : P.height x.1 = 0
  swap
  · set V : Set (z ⁻¹' {r} : Set N) := Subtype.val ⁻¹' U ∩ {y | 0 < P.height x.1 * P.height y.1}
    have hV : IsOpen V := (hU.preimage continuous_subtype_val).inter
      (isOpen_lt continuous_const (continuous_const.mul hc))
    have hxV : x ∈ V := ⟨hxU, mul_self_pos.2 hx⟩
    refine ⟨connectedComponentIn V x, hV.connectedComponentIn, mem_connectedComponentIn hxV,
      (connectedComponentIn_subset _ _).trans inter_subset_left, fun s hs => ⟨?_, fun hsx =>
        subset_closure (lt_of_le_of_ne hsx (mul_ne_zero hs hx).symm)⟩⟩
    rcases lt_or_gt_of_ne (mul_ne_zero hs hx) with h | h
    · convert isPreconnected_empty
      refine eq_empty_iff_forall_notMem.2 fun y ⟨hy, hy'⟩ => ?_
      have h1 : 0 < P.height x.1 * P.height y.1 := (connectedComponentIn_subset _ _ hy).2
      nlinarith [mul_pos h1 (show 0 < s * s from mul_self_pos.2 hs),
        mul_pos (show 0 < s * P.height y.1 from hy') (neg_pos.2 h)]
    · rw [inter_eq_left.2 fun y hy => ?_]
      · exact isPreconnected_connectedComponentIn
      · have h1 : 0 < P.height x.1 * P.height y.1 := (connectedComponentIn_subset _ _ hy).2
        show 0 < s * P.height y.1
        by_contra! hle
        nlinarith [mul_pos h1 (show 0 < s * s from mul_self_pos.2 hs),
          mul_nonneg (neg_nonneg.2 hle) h.le]
  obtain ⟨g, O, hg, hO, hrange, hg0, hiff, hOU⟩ :=
    (hl.isBorderedRegion hz).exists_chart_subset (show x.1 ∈ P.edge ∩ z ⁻¹' {r} from ⟨hx, x.2⟩)
      hU hxU
  have hgL : ∀ w, g w ∈ z ⁻¹' {r} := fun w => (hrange ▸ mem_range_self w : g w ∈ _ ∩ O).1
  set G : ℂ → (z ⁻¹' {r} : Set N) := fun w => ⟨g w, hgL w⟩
  have hGc : Continuous G := hg.continuous.subtype_mk _
  have hsign : ∀ w, (0 < P.height (g w) ↔ 0 < w.im) ∧ (P.height (g w) < 0 ↔ w.im < 0) := by
    intro w
    have h1 : 0 ≤ P.height (g w) ↔ 0 ≤ w.im := ⟨fun h => (hiff w).1.1 ⟨h, hgL w⟩,
      fun h => ((hiff w).1.2 h).1⟩
    have h2 : P.height (g w) = 0 ↔ w.im = 0 := ⟨fun h => (hiff w).2.1 ⟨h, hgL w⟩,
      fun h => ((hiff w).2.2 h).1⟩
    refine ⟨?_, by rw [← not_le, ← not_le, h1]⟩
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, h1, ne_comm, Ne, h2, ← ne_eq, ne_comm]
  have hmul : ∀ (s : ℝ), s ≠ 0 → ∀ w, (0 < s * P.height (g w) ↔ 0 < s * w.im) := by
    intro s hs w
    rcases lt_or_gt_of_ne hs with h | h
    · rw [← neg_mul_neg s, ← neg_mul_neg s w.im, mul_pos_iff_of_pos_left (neg_pos.2 h),
        mul_pos_iff_of_pos_left (neg_pos.2 h), neg_pos, neg_pos]
      exact (hsign w).2
    · rw [mul_pos_iff_of_pos_left h, mul_pos_iff_of_pos_left h]
      exact (hsign w).1
  refine ⟨Subtype.val ⁻¹' O, hO.preimage continuous_subtype_val,
    show x.1 ∈ O from hg0 ▸ (hrange.subset (mem_range_self 0)).2, preimage_mono hOU,
    fun s hs => ⟨?_, ?_⟩⟩
  · rw [show Subtype.val ⁻¹' O ∩ {y : (z ⁻¹' {r} : Set N) | 0 < s * P.height y.1} =
        G '' {w | 0 < s * w.im} by
      ext y
      constructor
      · rintro ⟨hyO, hy⟩
        obtain ⟨w, hw⟩ : y.1 ∈ range g := hrange ▸ ⟨y.2, hyO⟩
        exact ⟨w, (hmul s hs w).1 (show 0 < s * P.height (g w) from hw ▸ hy), Subtype.ext hw⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(hrange ▸ mem_range_self w : g w ∈ _ ∩ O).2, (hmul s hs w).2 hw⟩]
    exact ((convex_Ioi 0).linear_preimage
      ((LinearMap.lsmul ℝ ℝ s).comp Complex.imLm)).isPreconnected.image G hGc.continuousOn
  · intro _
    rw [show x = G 0 from Subtype.ext hg0.symm]
    refine map_mem_closure hGc (s := {w : ℂ | 0 < s * w.im}) ?_ fun w hw => (hmul s hs w).2 hw
    refine mem_closure_of_tendsto (f := fun t : ℝ => ((t * s : ℝ) : ℂ) * Complex.I)
      (b := 𝓝[>] (0 : ℝ)) (tendsto_nhdsWithin_of_tendsto_nhds
        ((Complex.continuous_ofReal.comp (continuous_mul_const s)).mul continuous_const |>.tendsto'
          0 0 (by simp))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    show 0 < s * (((t * s : ℝ) : ℂ) * Complex.I).im
    simp only [Complex.mul_I_im, Complex.ofReal_re]
    nlinarith [mul_pos (show (0 : ℝ) < t from ht) (mul_self_pos.2 hs)]

/-- The index of a spherical level of a piece with all sutures filled is at most twice the sutures
on the level less four, when a curve with sutures has two and no curve without is the one
essential curve of a component of the level outside the piece. -/
theorem IsRegularLevel.levelIndex_le_of_filled (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hsphere : Nonempty ((z ⁻¹' {r} : Set N) ≃ₜ TwoSphere))
    (hfilled : P.filled = P.sutures) (hfin : (P.sutures ∩ z ⁻¹' {r}).Finite)
    (hne : (P.sutures ∩ z ⁻¹' {r}).Nonempty)
    (htwo : ∀ d ∈ P.levelCurves z r, (d ∩ P.sutures).Nonempty → 2 ≤ (d ∩ P.sutures).ncard)
    (houter : ∀ d ∈ P.essentialCurves z r, Disjoint d P.sutures → ∀ x ∈ d,
      ∃ d' ∈ P.essentialCurves z r, d' ≠ d ∧
        d' ⊆ connectedComponentIn ({y | P.height y ≤ 0} ∩ z ⁻¹' {r}) x) :
    P.levelIndex z r ≤ 2 * ((P.sutures ∩ z ⁻¹' {r}).ncard : ℤ) - 4 := by
  classical
  set L : Set N := z ⁻¹' {r} with hL
  obtain ⟨e⟩ := hsphere
  have hLclosed : IsClosed L := isClosed_singleton.preimage hz.continuous
  have : CompactSpace L := e.symm.compactSpace
  have : SimplyConnectedSpace TwoSphere := simplyConnectedSpace_sphere (by simp)
  have : SimplyConnectedSpace L := e.toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace TwoSphere :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) TwoSphere
  have : LocallyPathConnectedSpace L := e.isOpenEmbedding.locallyPathConnectedSpace
  have hcurves := hl.finite_levelCurves hz
  have hcompact : ∀ d ∈ P.levelCurves z r, IsCompact d := fun d hd => by
    obtain ⟨γ, -, rfl⟩ := hl.exists_circle hz hd
    exact isCompact_range γ.continuous
  have hdne : ∀ d ∈ P.levelCurves z r, d.Nonempty := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, mem_connectedComponentIn ha⟩
  have hpre : ∀ d ∈ P.levelCurves z r, IsPreconnected d := by
    rintro _ ⟨a, -, rfl⟩
    exact isPreconnected_connectedComponentIn
  have hsub : ∀ d ∈ P.levelCurves z r, d ⊆ P.edge ∩ L := fun d hd =>
    P.pattern.subset_of_mem_curves L hd
  have heq : ∀ {d d'}, d ∈ P.levelCurves z r → d' ∈ P.levelCurves z r → ∀ {x}, x ∈ d →
      x ∈ d' → d = d' := by
    rintro _ _ ⟨a, -, rfl⟩ ⟨b, -, rfl⟩ x hxa hxb
    exact (connectedComponentIn_eq hxa).trans (connectedComponentIn_eq hxb).symm
  have hfinE : (P.essentialCurves z r).Finite := hl.finite_essentialCurves hz
  have := hfinE.fintype
  have hne₀ : (P.essentialCurves z r).Nonempty := by
    obtain ⟨x, hxs, hxL⟩ := hne
    exact ⟨_, mem_image_of_mem _ (show x ∈ P.edge ∩ L from ⟨hxs.1, hxL⟩),
      fun ⟨f, _, hmaps, hrim⟩ => by
        obtain ⟨w, hw, rfl⟩ := hrim.ge
          (mem_connectedComponentIn (show x ∈ P.edge ∩ L from ⟨hxs.1, hxL⟩))
        exact (hmaps (sphere_subset_closedBall hw)).2 (hfilled.ge hxs)⟩
  have := hne₀.to_subtype
  -- the parts of the level
  let A : P.essentialCurves z r → Set L := fun d => Subtype.val ⁻¹' d.1
  have himage : ∀ d : P.essentialCurves z r, Subtype.val '' A d = d.1 := fun d => by
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
    exact inter_eq_left.2 ((hsub d.1 d.2.1).trans inter_subset_right)
  have hAconn : ∀ d, IsConnected (A d) := fun d =>
    ⟨image_nonempty.1 ((himage d).symm ▸ hdne d.1 d.2.1),
      IsInducing.subtypeVal.isPreconnected_image.1 ((himage d).symm ▸ hpre d.1 d.2.1)⟩
  have hAclosed : ∀ d, IsClosed (A d) := fun d =>
    (hcompact d.1 d.2.1).isClosed.preimage continuous_subtype_val
  have hAdisj : Pairwise (Disjoint on A) := fun i j hij => disjoint_left.2 fun x hi hj =>
    hij (Subtype.ext (heq i.2.1 j.2.1 hi hj))
  set v : L → ℝ := fun x => P.height x.1
  have hv : Continuous v := P.continuous_height.comp continuous_subtype_val
  set M : Set L := (⋃ d, A d)ᶜ
  have hMopen : IsOpen M := (isClosed_iUnion_of_finite hAclosed).isOpen_compl
  have hvM : ∀ x : L, v x ≠ 0 → x ∈ M := fun x hx h => by
    obtain ⟨d, hd⟩ := mem_iUnion.1 h
    exact hx (hsub d.1 d.2.1 hd).1
  set U : Set N := (⋃ d ∈ P.levelCurves z r \ P.essentialCurves z r, d)ᶜ
  have hU : IsOpen U :=
    (hcurves.sdiff.isClosed_biUnion fun d hd => (hcompact d hd.1).isClosed).isOpen_compl
  have hAU : ∀ d : P.essentialCurves z r, ∀ x ∈ d.1, x ∈ U := fun d x hx h => by
    obtain ⟨d', hd', hxd'⟩ := mem_iUnion₂.1 h
    exact hd'.2 (heq d.2.1 hd'.1 hx hxd' ▸ d.2)
  have hzero : (Subtype.val ⁻¹' U : Set L) ∩ {x | v x = 0} = ⋃ d, A d := by
    ext x
    refine ⟨fun ⟨hxU, hx0⟩ => ?_, fun hx => ?_⟩
    · have hxe : x.1 ∈ P.edge ∩ L := ⟨hx0, x.2⟩
      by_contra hxA
      exact hxU (mem_iUnion₂.2 ⟨_, ⟨mem_image_of_mem _ hxe, fun h =>
        hxA (mem_iUnion.2 ⟨⟨_, h⟩, mem_connectedComponentIn hxe⟩)⟩,
        mem_connectedComponentIn hxe⟩)
    · obtain ⟨d, hd⟩ := mem_iUnion.1 hx
      exact ⟨hAU d _ hd, (hsub d.1 d.2.1 hd).1⟩
  choose W hWo hxW hWU hWs using fun x : L => fun {U : Set N} (hU : IsOpen U) (hxU : x.1 ∈ U) =>
    hl.exists_sides hz x hU hxU
  have hcard := ncard_components_cut (X := L) (A := A) (v := v) (O := Subtype.val ⁻¹' U) (M := M)
    hAconn hAclosed hAdisj hv (hU.preimage continuous_subtype_val) hzero disjoint_compl_left
    (fun x hx => ⟨connectedComponentIn M x,
      hMopen.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx),
      by rw [inter_eq_left.2 (connectedComponentIn_subset _ _)]
         exact isPreconnected_connectedComponentIn, subset_closure hx⟩)
    (fun x hx => by
      have hxU := (hzero.ge hx).1
      refine ⟨W x hU hxU, (hWo x hU hxU).mem_nhds (hxW x hU hxU), hWU x hU hxU, fun s hs => ?_⟩
      have hMs : {y : L | 0 < s * v y} ⊆ M := fun y hy =>
        hvM y (right_ne_zero_of_mul (show 0 < s * v y from hy).ne')
      obtain ⟨h1, h2⟩ := hWs x hU hxU s hs
      rw [inter_assoc, inter_eq_right.2 hMs]
      exact ⟨h1, h2 (le_of_eq (mul_eq_zero_of_right _ (hzero.ge hx).2).symm)⟩)
  set parts := connectedComponentIn M '' M
  have hparts : parts.Finite :=
    finite_of_ncard_pos (by rw [hcard]; exact Nat.succ_pos _)
  -- the part on either side of each essential curve
  have hloc : ∀ s : ℝ, s ≠ 0 → ∀ x : L, ∃ W, IsOpen W ∧ x ∈ W ∧
      IsPreconnected (W ∩ {y | 0 < s * v y}) := fun s hs x =>
    ⟨W x isOpen_univ (mem_univ _), hWo _ _ _, hxW _ _ _, (hWs x isOpen_univ (mem_univ _) s hs).1⟩
  have hdense : ∀ s : ℝ, s ≠ 0 → ∀ x : L, 0 ≤ s * v x → x ∈ closure {y | 0 < s * v y} :=
    fun s hs x => (hWs x isOpen_univ (mem_univ _) s hs).2
  have hposM : ∀ s : ℝ, {y : L | 0 < s * v y} ⊆ M := fun s y hy =>
    hvM y (right_ne_zero_of_mul (show 0 < s * v y from hy).ne')
  have hside : ∀ s : ℝ, s ≠ 0 → ∀ d : P.essentialCurves z r, ∃ K ∈ parts,
      A d ⊆ closure (K ∩ {y | 0 < s * v y}) := by
    intro s hs d
    obtain ⟨x, hx⟩ := (hAconn d).nonempty
    have hx0 : v x = 0 := (hsub d.1 d.2.1 hx).1
    obtain ⟨W', hW', hxW', hWp⟩ := hloc s hs x
    obtain ⟨y, hyW, hy⟩ :=
      mem_closure_iff.1 (hdense s hs x (by rw [hx0, mul_zero])) W' hW' hxW'
    have hK : connectedComponentIn M y ∈ parts := mem_image_of_mem _ (hposM s hy)
    refine ⟨_, hK, subset_closure_component_inter (hloc s hs) (hdense s hs) (hposM s) hK
      (hAconn d).isPreconnected (fun a ha => ?_) ⟨x, hx, mem_closure_iff.2 fun V hV hxV => ?_⟩⟩
    · show 0 ≤ s * v a
      rw [show v a = 0 from (hsub d.1 d.2.1 ha).1, mul_zero]
    · obtain ⟨u, ⟨huV, huW⟩, hu⟩ :=
        mem_closure_iff.1 (hdense s hs x (by rw [hx0, mul_zero])) (V ∩ W') (hV.inter hW')
          ⟨hxV, hxW'⟩
      exact ⟨u, huV, hWp.subset_connectedComponentIn ⟨hyW, hy⟩ (fun a ha => hposM s ha.2)
        ⟨huW, hu⟩, hu⟩
  choose side hside hsideA using hside
  set inner : P.essentialCurves z r → Set L := side 1 one_ne_zero
  set outer : P.essentialCurves z r → Set L := side (-1) (by norm_num)
  -- each part with an inner curve holds a kept face
  have hkept : (range inner).ncard ≤ (P.pattern.kept L).ncard := by
    have hedgeside : P.pattern.edge ⊆ P.pattern.side := fun x hx => le_of_eq (Eq.symm hx)
    choose F hF hdF using fun d : P.essentialCurves z r =>
      P.pattern.exists_face_superset L hedgeside d.2.1
    choose! D hD using fun K (hK : K ∈ range inner) => hK
    have hnear : ∀ d, Subtype.val ⁻¹' F d ⊆ closure (inner d ∩ {y : L | 0 < 1 * v y}) := by
      intro d
      obtain ⟨a, ha, hFa⟩ := hF d
      have hFs : F d ⊆ P.side ∩ L := hFa ▸ connectedComponentIn_subset _ _
      obtain ⟨x, hx⟩ := (hAconn d).nonempty
      refine subset_closure_component_inter (hloc 1 one_ne_zero) (hdense 1 one_ne_zero) (hposM 1)
        (hside _ _ d) (IsInducing.subtypeVal.isPreconnected_image.1 ?_)
        (fun y hy => show 0 ≤ 1 * v y from (one_mul (v y)).symm ▸ (hFs hy).1)
        ⟨x, hdF d hx, hsideA _ _ d hx⟩
      rw [image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.2 (hFs.trans inter_subset_right), ← hFa]
      exact isPreconnected_connectedComponentIn
    refine ncard_le_ncard_of_injOn (fun K => F (D K))
      (fun K _ => ⟨hF _, (D K).1, (D K).2, hdF _⟩) (fun K hK K' hK' hFF => ?_)
      (hl.finite_keptFaces hz)
    obtain ⟨x, hx⟩ := (hAconn (D K')).nonempty
    have h1 := hnear (D K) (show x.1 ∈ F (D K) from (show F (D K) = F (D K') from hFF) ▸
      hdF (D K') hx)
    have h2 := hsideA 1 one_ne_zero (D K') hx
    rw [hD K hK] at h1
    rw [show side 1 one_ne_zero (D K') = K' from hD K' hK'] at h2
    exact component_eq_of_mem_closure (hloc 1 one_ne_zero) (hposM 1)
      (hD K hK ▸ hside 1 one_ne_zero _)
      (hD K' hK' ▸ hside 1 one_ne_zero _) h1 h2
  -- every other part has two essential curves or one with sutures
  set bad := parts \ range inner
  have hbad : ∀ K ∈ bad, ∃ d, outer d = K ∧
      ((d.1 ∩ P.sutures).Nonempty ∨ ∃ d', d' ≠ d ∧ outer d' = K) := by
    rintro K ⟨⟨y₀, hy₀, rfl⟩, hK⟩
    set K := connectedComponentIn M y₀
    have hKM : K ⊆ M := connectedComponentIn_subset _ _
    have hKparts : K ∈ parts := mem_image_of_mem _ hy₀
    obtain ⟨x, hxcl, hxA⟩ : (closure K ∩ ⋃ d, A d).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      have hclM : closure K ⊆ M := fun w hw hwA => eq_empty_iff_forall_notMem.1 h w ⟨hw, hwA⟩
      have hcl : IsClosed K := closure_subset_iff_isClosed.1
        (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure (mem_connectedComponentIn hy₀)) hclM)
      have huniv : K = univ := IsClopen.eq_univ ⟨hcl, hMopen.connectedComponentIn⟩
        ⟨y₀, mem_connectedComponentIn hy₀⟩
      obtain ⟨d, hd⟩ := hne₀
      obtain ⟨a, ha⟩ := (hAconn ⟨d, hd⟩).nonempty
      exact hKM (huniv ▸ mem_univ a) (mem_iUnion.2 ⟨_, ha⟩)
    obtain ⟨d, hd⟩ := mem_iUnion.1 hxA
    have hxU := hAU d _ hd
    obtain ⟨y, hyW, hyK⟩ := mem_closure_iff.1 hxcl _ (hWo x hU hxU) (hxW x hU hxU)
    obtain ⟨s, hs, hys⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * v y := by
      rcases lt_trichotomy (v y) 0 with h | h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact absurd (hzero.le ⟨hWU x hU hxU hyW, h⟩) (hKM hyK)
      · exact ⟨1, Or.inl rfl, by linarith⟩
    have hs0 : s ≠ 0 := left_ne_zero_of_mul hys.ne'
    have hxK : x ∈ closure (K ∩ {u | 0 < s * v u}) := mem_closure_iff.2 fun V hV hxV => by
      obtain ⟨u, ⟨huV, huW⟩, hu⟩ := mem_closure_iff.1
        ((hWs x hU hxU s hs0).2 (by rw [show P.height x.1 = 0 from (hsub d.1 d.2.1 hd).1,
          mul_zero])) (V ∩ W x hU hxU) (hV.inter (hWo x hU hxU)) ⟨hxV, hxW x hU hxU⟩
      refine ⟨u, huV, ?_, hu⟩
      rw [show K = connectedComponentIn M y from connectedComponentIn_eq hyK]
      exact (hWs x hU hxU s hs0).1.subset_connectedComponentIn ⟨hyW, hys⟩
        (fun a ha => hposM s ha.2) ⟨huW, hu⟩
    rcases hs with rfl | rfl
    · exact absurd ⟨d, component_eq_of_mem_closure (hloc 1 one_ne_zero) (hposM 1) (hside _ _ d)
        hKparts (hsideA _ _ d hd) hxK⟩ hK
    have hdK : outer d = K := component_eq_of_mem_closure (hloc _ hs0) (hposM _) (hside _ _ d)
      hKparts (hsideA _ _ d hd) hxK
    refine ⟨d, hdK, ?_⟩
    rcases (d.1 ∩ P.sutures).eq_empty_or_nonempty with h | h
    swap
    · exact Or.inl h
    obtain ⟨d', hd', hne', hd'Y⟩ :=
      houter d.1 d.2 (disjoint_iff_inter_eq_empty.2 h) x.1 hd
    refine Or.inr ⟨⟨d', hd'⟩, fun h => hne' (congrArg Subtype.val h), ?_⟩
    set Y := connectedComponentIn ({y | P.height y ≤ 0} ∩ L) x.1
    have hYs : Y ⊆ {y | P.height y ≤ 0} ∩ L := connectedComponentIn_subset _ _
    have hY : Subtype.val ⁻¹' Y ⊆ closure (K ∩ {u : L | 0 < (-1 : ℝ) * v u}) := by
      refine subset_closure_component_inter (hloc _ hs0) (hdense _ hs0) (hposM _) hKparts
        (IsInducing.subtypeVal.isPreconnected_image.1 ?_)
        (fun u hu => by simpa [v] using (hYs hu).1)
        ⟨x, mem_connectedComponentIn (show x.1 ∈ {y | P.height y ≤ 0} ∩ L from
          ⟨le_of_eq (hsub d.1 d.2.1 hd).1, x.2⟩), hxK⟩
      rw [image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_left.2 (hYs.trans inter_subset_right)]
      exact isPreconnected_connectedComponentIn
    obtain ⟨a, ha⟩ := (hAconn ⟨d', hd'⟩).nonempty
    exact component_eq_of_mem_closure (hloc _ hs0) (hposM _) (hside _ _ _) hKparts
      (hsideA _ _ _ ha) (hY (hd'Y ha))
  -- the count
  set j : P.essentialCurves z r → ℕ := fun d => (d.1 ∩ P.sutures).ncard
  set wt : P.essentialCurves z r → ℕ := fun d => if j d = 0 then 1 else 2
  have hjfin : ∀ d : P.essentialCurves z r, (d.1 ∩ P.sutures).Finite := fun d =>
    hfin.subset fun x hx => ⟨hx.2, (hsub d.1 d.2.1 hx.1).2⟩
  have hbadfin : bad.Finite := hparts.sdiff
  have hwt : 2 * bad.ncard ≤ ∑ d, wt d := by
    rw [ncard_eq_toFinset_card _ hbadfin, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun K hK => ?_).trans
      (Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg (g := outer) (f := wt)
        (t := hbadfin.toFinset)
        (s := Finset.univ) fun y _ => Nat.zero_le _)
    obtain ⟨d, hd, h | ⟨d', hne', hd'⟩⟩ := hbad K (hbadfin.mem_toFinset.1 hK)
    · refine le_trans ?_ (Finset.single_le_sum (fun i _ => Nat.zero_le (wt i))
        (Finset.mem_filter.2 ⟨Finset.mem_univ d, hd⟩))
      simp [wt, j, ((ncard_pos (hjfin d)).2 h).ne']
    · refine le_trans ?_ (Finset.sum_le_sum_of_subset (s := {d, d'}) fun i hi => ?_)
      · rw [Finset.sum_pair hne'.symm]
        simp only [wt]
        split_ifs <;> omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [hd, hd']
  have hkc : Fintype.card (P.essentialCurves z r) + 1 ≤
      (P.pattern.kept L).ncard + bad.ncard := by
    rw [← hcard]
    exact (ncard_le_ncard_sdiff_add_ncard parts (range inner) (finite_range _)).trans
      ((Nat.add_le_add_left hkept _).trans (le_of_eq (add_comm _ _)))
  have hx : ∀ d : P.essentialCurves z r, P.minCrossing d.1 ≤ j d := fun d => by
    obtain ⟨γ, hγ, hr⟩ := hl.exists_circle hz d.2.1
    exact Pattern.minCrossing_le_ncard_inter hγ hr ((hsub d.1 d.2.1).trans inter_subset_left)
      (hjfin d)
  have hjsum : ∑ d, j d ≤ (P.sutures ∩ L).ncard := by
    have h := (finite_univ (α := P.essentialCurves z r)).ncard_biUnion
      (s := fun d : P.essentialCurves z r => d.1 ∩ P.sutures)
      (fun d _ => hjfin d) fun a _ b _ hab =>
        disjoint_left.2 fun x hxa hxb => hab (Subtype.ext (heq a.2.1 b.2.1 hxa.1 hxb.1))
    rw [finsum_mem_univ, finsum_eq_sum_of_fintype] at h
    exact h ▸ ncard_le_ncard (iUnion₂_subset fun d _ x hx =>
      ⟨hx.2, (hsub d.1 d.2.1 hx.1).2⟩) hfin
  have hterm : ∀ d : P.essentialCurves z r, P.minCrossing d.1 + 2 * wt d ≤ 2 * j d + 2 := by
    intro d
    have h1 := hx d
    simp only [wt]
    split_ifs with h
    · omega
    · have := htwo d.1 d.2.1 ((ncard_pos (hjfin d)).1 (Nat.pos_of_ne_zero h))
      simp only [j] at h1 ⊢
      omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun d (_ : d ∈ Finset.univ) => hterm d
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  show (∑ᶠ d ∈ P.essentialCurves z r, ((P.minCrossing d : ℤ) + 2)) -
    4 * ((P.pattern.kept L).ncard : ℤ) ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfinE, ← Finset.sum_coe_sort]
  have hkey : ∑ d : P.essentialCurves z r, ((P.minCrossing d.1 : ℤ) + 2) =
      ((∑ d : P.essentialCurves z r, P.minCrossing d.1 : ℕ) : ℤ) +
        2 * (Fintype.card (P.essentialCurves z r) : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.cast_sum, nsmul_eq_mul]
    ring
  rw [show (∑ d : hfinE.toFinset, ((P.minCrossing d.1 : ℤ) + 2)) =
    ∑ d : P.essentialCurves z r, ((P.minCrossing d.1 : ℤ) + 2) from
      Fintype.sum_equiv hfinE.subtypeEquivToFinset.symm _ _ fun _ => rfl, hkey]
  omega

end Sutured.Piece

end Canon

end
