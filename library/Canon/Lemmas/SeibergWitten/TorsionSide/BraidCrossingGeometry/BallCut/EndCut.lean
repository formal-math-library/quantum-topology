/-
Link complements cut at balls in the solid tori of some components.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ThinTube
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CutGluing

/-!
# Link complements cut at balls

Let a map `g : M → Y` be a diffeomorphism onto its image on an open set `U` whose complement lies
in the open solid tori of some components of a link `L₀`, carry the other components onto
components of a link `L'`, and meet `L'` only in the image of `L₀`.  For thin tubes `g` then
embeds the exterior of the chosen components in the complement of `L'`: this is the cutting datum
by which the complement of `L'` is glued from the complement of `L₀` and a band piece, as for the
band sum of `L₀` at two balls.

## Main results

* `SeibergWitten.TorsionSide.BallCut.exists_endTube`: the thin tube of the new link.
* `SeibergWitten.TorsionSide.BallCut.exists_endCut_of_thin`,
  `SeibergWitten.TorsionSide.BallCut.exists_endCut`: the tubes and the cutting datum.
-/

open scoped Manifold ContDiff Topology
open Set Knot Function

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m r : ℕ}
  {L' : Link (𝓡 3) Y m}

omit [SecondCountableTopology Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The complement of a link with a tube is not empty unless the manifold is. -/
private theorem exists_mem_complement (T' : Tube L') (y : Y) : ∃ z, z ∈ L'.complement := by
  by_cases hy : y ∈ L'.complement
  · exact ⟨y, hy⟩
  rw [Link.mem_complement] at hy
  push Not at hy
  obtain ⟨i, t, -⟩ := hy
  refine ⟨T' i (t, 1), (Link.mem_complement L' _).2 fun j s e => ?_⟩
  rw [← T'.core] at e
  exact one_ne_zero (T'.injective e).2.1.symm

omit [SecondCountableTopology M] [CompactSpace M] in
/-- A point off the link in an open solid torus lies in the positive half of the end. -/
private theorem mem_image_punctEnd (T : Tube L₀) (i : Fin n)
    {x : L₀.complement} (h : (x : M) ∈ T i '' {p | ‖p.2‖ < 1}) :
    x ∈ punctEnd T i '' {p | 0 ≤ p.2} := by
  obtain ⟨⟨t, w⟩, hw, e⟩ := h
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact (Link.mem_complement L₀ _).1 x.2 i t ((T.core i t).symm.trans e)
  obtain ⟨p, hp, hp'⟩ : (x : M) ∈ punctMap T i '' {p | 0 ≤ p.2} := by
    rw [image_punctMap T i fun s => 0 ≤ s]
    exact ⟨(t, w), ⟨hw0, neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) hw.le)⟩, e⟩
  exact ⟨p, hp, Subtype.ext hp'⟩

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M] [SecondCountableTopology Y]
  [CompactSpace Y] in
/-- Any tube of `L'` is thinned to one whose solid tori lie in the images of the solid tori of the
other components, or miss the image of the exterior of the chosen ones. -/
theorem exists_endTube {oY : Manifold.Orientation (𝓡 3) Y} {g : M → Y} {U : Set M} (hU : IsOpen U)
    (hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x) (T : Tube L₀)
    (T' : Tube L') (hT' : T'.PreservesOrientation oY) (slot : Fin r ↪ Fin n)
    (kept : {i // i ∉ range slot} ↪ Fin m)
    (hkept : ∀ i t, L₀ i.1 t ∈ U ∧ g (L₀ i.1 t) = L' (kept i) t)
    (hslot : Uᶜ ⊆ ⋃ j, T (slot j) '' {p | ‖p.2‖ < 1})
    (hcarrier : ∀ x ∈ U, g x ∈ L'.carrier → x ∈ L₀.carrier) :
    ∃ T₁ : Tube L', T₁.PreservesOrientation oY ∧ (∀ i, range (T₁ i) ⊆ range (T' i)) ∧
      (∀ i, range (T₁ (kept i)) ⊆ g '' (U ∩ range (T i.1))) ∧
      ∀ j ∉ range kept,
        range (T₁ j) ⊆ (g '' (⋃ j, T (slot j) '' {p | ‖p.2‖ < 1})ᶜ)ᶜ := by
  classical
  set Kc : Set M := (⋃ j, T (slot j) '' {p | ‖p.2‖ < 1})ᶜ with hKc
  have hKU : Kc ⊆ U := compl_subset_comm.1 hslot
  have hKclosed : IsClosed (g '' Kc) :=
    (IsCompact.image_of_continuousOn (isOpen_iUnion fun j => T.isOpenMap _ _
      (isOpen_lt continuous_snd.norm continuous_const)).isClosed_compl.isCompact
        fun x hx => (hloc x (hKU hx)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hgopen : ∀ V ⊆ U, IsOpen V → IsOpen (g '' V) := fun V hVU hV => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨Φ, hzΦ, hΦ⟩ := hloc z (hVU hz)
    refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter hV) inter_subset_left).mem_nhds ⟨z, ⟨hzΦ, hz⟩, (hΦ hzΦ).symm⟩) ?_
    rintro _ ⟨y, ⟨hyΦ, hy⟩, rfl⟩
    exact ⟨y, hy, hΦ hyΦ⟩
  let W : Fin m → Set Y := fun j =>
    if h : j ∈ range kept then g '' (U ∩ range (T h.choose.1)) else (g '' Kc)ᶜ
  have hWkept : ∀ i, W (kept i) = g '' (U ∩ range (T i.1)) := fun i => by
    have h : kept i ∈ range kept := ⟨i, rfl⟩
    simp only [W, dif_pos h, kept.injective h.choose_spec]
  have hWout : ∀ j ∉ range kept, W j = (g '' Kc)ᶜ := fun j hj => by simp only [W, dif_neg hj]
  obtain ⟨T₁, hT₁, hT₁W⟩ := exists_thin_tube T' hT' (W := W) (fun j => by
    by_cases hj : j ∈ range kept
    · obtain ⟨i, rfl⟩ := hj
      rw [hWkept]
      exact hgopen _ inter_subset_left (hU.inter (T.isOpenMap _).isOpen_range)
    · rw [hWout j hj]
      exact hKclosed.isOpen_compl) fun j t => by
    by_cases hj : j ∈ range kept
    · obtain ⟨i, rfl⟩ := hj
      rw [hWkept]
      exact ⟨_, ⟨(hkept i t).1, (t, 0), T.core _ _⟩, (hkept i t).2⟩
    · rw [hWout j hj]
      rintro ⟨x, hx, e⟩
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1
        (hcarrier x (hKU hx) (e ▸ mem_iUnion.2 ⟨j, t, rfl⟩))
      by_cases hi : i ∈ range slot
      · obtain ⟨k, rfl⟩ := hi
        exact hx (mem_iUnion.2 ⟨k, (s, 0), by simp, T.core _ _⟩)
      · rw [(hkept ⟨i, hi⟩ s).2] at e
        exact hj ⟨⟨i, hi⟩, (L'.injective e).1⟩
  refine ⟨T₁, hT₁, fun i => (hT₁W i).trans inter_subset_right, fun i => ?_, fun j hj => ?_⟩
  · rw [← hWkept i]
    exact (hT₁W _).trans inter_subset_left
  · rw [← hWout j hj]
    exact (hT₁W _).trans inter_subset_left

/-- **Cutting at balls**, for a tube of `L'` that is thin enough: it is kept. -/
theorem exists_endCut_of_thin {o : Manifold.Orientation (𝓡 3) M}
    {oY : Manifold.Orientation (𝓡 3) Y} {g : M → Y} {U : Set M} (hU : IsOpen U) (hinj : InjOn g U)
    (hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x)
    (hor : ∀ x ∈ U, o.PreservesAt oY g x) (T : Tube L₀) (hT : T.PreservesOrientation o)
    (T' : Tube L') (hT' : T'.PreservesOrientation oY) (slot : Fin r ↪ Fin n)
    (kept : {i // i ∉ range slot} ↪ Fin m)
    (hkept : ∀ i t, L₀ i.1 t ∈ U ∧ g (L₀ i.1 t) = L' (kept i) t)
    (hslot : Uᶜ ⊆ ⋃ j, T (slot j) '' {p | ‖p.2‖ < 1})
    (hcarrier : ∀ x ∈ U, g x ∈ L'.carrier → x ∈ L₀.carrier)
    (hkeptT : ∀ i, range (T' (kept i)) ⊆ g '' (U ∩ range (T i.1)))
    (hfreeT : ∀ j ∉ range kept,
      range (T' j) ⊆ (g '' (⋃ j, T (slot j) '' {p | ‖p.2‖ < 1})ᶜ)ᶜ) :
    ∃ (T₀ : Tube L₀) (K : TorusManifold.EndCut (linkPiece T₀ o) (linkPiece T' oY)),
      T₀.PreservesOrientation o ∧ (∀ j, T₀ (slot j) = T (slot j)) ∧
      (∀ i p, T₀ i.1 p ∈ U ∧ g (T₀ i.1 p) = T' (kept i) p) ∧
      range K.slot = range slot ∧
      ∀ x : L₀.complement, (x : M) ∈ U → ((K.toFun x).1 : Y) = g x := by
  classical
  set Kc : Set M := (⋃ j, T (slot j) '' {p | ‖p.2‖ < 1})ᶜ with hKc
  have hKU : Kc ⊆ U := compl_subset_comm.1 hslot
  -- the tube of `L₀`: pulled back on the other components
  have hback : ∀ (i : {i // i ∉ range slot}) p, ∃ x, (x ∈ U ∧ x ∈ range (T i.1)) ∧
      g x = T' (kept i) p := fun i p => hkeptT i ⟨p, rfl⟩
  let f₀ : Fin n → ℝ × ℂ → M := fun i =>
    if h : i ∈ range slot then T i else fun p => (hback ⟨i, h⟩ p).choose
  have hf₀slot : ∀ j, f₀ (slot j) = T (slot j) := fun j => dif_pos ⟨j, rfl⟩
  have hf₀ : ∀ (i : {i // i ∉ range slot}) p,
      (f₀ i.1 p ∈ U ∧ f₀ i.1 p ∈ range (T i.1)) ∧ g (f₀ i.1 p) = T' (kept i) p := fun i p => by
    simp only [f₀, dif_neg i.2]
    exact (hback i p).choose_spec
  have hf₀range : ∀ i p, f₀ i p ∈ range (T i) := fun i p => by
    by_cases hi : i ∈ range slot
    · simp only [f₀, dif_pos hi]
      exact ⟨p, rfl⟩
    · exact (hf₀ ⟨i, hi⟩ p).1.2
  have hf₀inv : ∀ (i : {i // i ∉ range slot}) (p : ℝ × ℂ), ∃ h : Y → M,
      f₀ i.1 =ᶠ[𝓝 p] h ∘ T' (kept i) ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h (T' (kept i) p) ∧
      oY.PreservesAt o h (T' (kept i) p) := fun i p => by
    have : Nonempty M := ⟨f₀ i.1 p⟩
    refine ⟨invFunOn g U, Filter.Eventually.of_forall fun q => ?_, ?_, ?_⟩
    · rw [comp_apply, ← (hf₀ i q).2]
      exact (hinj.leftInvOn_invFunOn (hf₀ i q).1.1).symm
    · rw [← (hf₀ i p).2]
      exact Manifold.isLocalDiffeomorphAt_invFunOn hU hinj (hf₀ i p).1.1
        (hloc _ (hf₀ i p).1.1)
    · rw [← (hf₀ i p).2]
      have hx := (hf₀ i p).1.1
      refine Manifold.Orientation.PreservesAt.of_comp_right (hor _ hx)
        ((o.preservesAt_id _).congr_of_eventuallyEq ?_)
        ((Manifold.isLocalDiffeomorphAt_invFunOn hU hinj hx (hloc _ hx)).mdifferentiableAt
          (by simp)) ((hloc _ hx).mdifferentiableAt (by simp))
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hinj.leftInvOn_invFunOn hy).symm
  have hinj₀ : ∀ (i j : Fin n) (s t : ℝ) (w w' : ℂ), f₀ i (s, w) = f₀ j (t, w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun i j s t w w' e => by
    obtain ⟨⟨s', v⟩, hv⟩ := hf₀range i (s, w)
    obtain ⟨⟨t', v'⟩, hv'⟩ := hf₀range j (t, w')
    obtain rfl := (T.injective (hv.trans (e.trans hv'.symm))).1
    refine ⟨rfl, ?_⟩
    by_cases hi : i ∈ range slot
    · simp only [f₀, dif_pos hi] at e
      exact (T.injective e).2
    · have e' := congrArg g e
      rw [(hf₀ ⟨i, hi⟩ _).2, (hf₀ ⟨i, hi⟩ _).2] at e'
      exact (T'.injective e').2
  have hsmooth : ∀ i p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (f₀ i) p := fun i p => by
    by_cases hi : i ∈ range slot
    · simp only [f₀, dif_pos hi]
      exact T.contMDiff_self i p
    · obtain ⟨h, he, hd, -⟩ := hf₀inv ⟨i, hi⟩ p
      exact (hd.contMDiffAt.comp p (T'.contMDiff_self _ p)).congr_of_eventuallyEq he
  have hderiv : ∀ i p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f₀ i) p) := fun i p => by
    by_cases hi : i ∈ range slot
    · rw [show f₀ i = T i from dif_pos hi]
      exact T.mfderiv_self_injective i p
    · obtain ⟨h, he, hd, -⟩ := hf₀inv ⟨i, hi⟩ p
      rw [he.mfderiv_eq, mfderiv_comp p (hd.mdifferentiableAt (by simp))
        ((T'.contMDiff_self _ p).mdifferentiableAt (by simp))]
      exact (hd.mfderivToContinuousLinearEquiv (by simp)).injective.comp
        (T'.mfderiv_self_injective _ p)
  let T₀ : Tube L₀ :=
    { toFun := f₀
      contMDiff' := fun i => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact fun p => hsmooth i p
      periodic' := fun i t w => by
        by_cases hi : i ∈ range slot
        · simp only [f₀, dif_pos hi]
          exact T.periodic i t w
        · refine hinj (hf₀ ⟨i, hi⟩ _).1.1 (hf₀ ⟨i, hi⟩ _).1.1 ?_
          rw [(hf₀ ⟨i, hi⟩ _).2, (hf₀ ⟨i, hi⟩ _).2]
          exact T'.periodic _ t w
      mfderiv_injective' := fun i p => by
        have h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f₀ i) p) := hderiv i p
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact h
      injective' := hinj₀
      core' := fun i t => by
        by_cases hi : i ∈ range slot
        · simp only [f₀, dif_pos hi]
          exact T.core i t
        · refine hinj (hf₀ ⟨i, hi⟩ _).1.1 (hkept ⟨i, hi⟩ t).1 ?_
          rw [(hf₀ ⟨i, hi⟩ _).2, (hkept ⟨i, hi⟩ t).2, T'.core] }
  have hT₀ : T₀.PreservesOrientation o := fun i p => by
    by_cases hi : i ∈ range slot
    · show Manifold.Orientation.PreservesAt _ o (f₀ i) p
      simp only [f₀, dif_pos hi]
      exact hT i p
    · obtain ⟨h, he, hd, hp⟩ := hf₀inv ⟨i, hi⟩ p
      exact ((hp.comp (hT' _ p) (hd.mdifferentiableAt (by simp))
        ((T'.contMDiff_self _ p).mdifferentiableAt (by simp))).congr_of_eventuallyEq he.symm)
  -- the map of the complements
  let dom : Set L₀.complement := (⋃ j, punctEnd T₀ (slot j) '' {p | 0 ≤ p.2})ᶜ
  have hdomK : ∀ x ∈ dom, (x : M) ∈ Kc := fun x hx hK => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hK
    have hj' : (x : M) ∈ T₀ (slot j) '' {p | ‖p.2‖ < 1} := by
      show _ ∈ f₀ (slot j) '' _
      rwa [hf₀slot]
    exact hx (mem_iUnion.2 ⟨j, mem_image_punctEnd T₀ _ hj'⟩)
  have hgU : ∀ x : L₀.complement, (x : M) ∈ U → g x ∈ L'.complement := fun x hx =>
    (Link.mem_complement L' _).2 fun j t e => by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hcarrier x hx (mem_iUnion.2 ⟨j, t, e⟩))
      exact (Link.mem_complement L₀ _).1 x.2 i s hs
  let G : L₀.complement → L'.complement := fun x =>
    if h : g x ∈ L'.complement then ⟨g x, h⟩
    else ⟨_, (exists_mem_complement T' (g x)).choose_spec⟩
  have hG : ∀ x : L₀.complement, (x : M) ∈ U → (G x : Y) = g x := fun x hx => by
    simp only [G, dif_pos (hgU x hx)]
  have hGev : ∀ x : L₀.complement, (x : M) ∈ U →
      (fun y => (G y : Y)) =ᶠ[𝓝 x] fun y => g y := fun x hx => by
    filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds hx] with y hy
    exact hG y hy
  have hGloc : ∀ x : L₀.complement, (x : M) ∈ U →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val _ _)
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓡 3) Y (Manifold.isLocalDiffeomorph_subtype_val _ x)
          (hloc x hx)) (hGev x hx).symm)
  have hGpres : ∀ x : L₀.complement, (x : M) ∈ U →
      (o.restrictOpens L₀.complement).PreservesAt (oY.restrictOpens L'.complement) G x :=
    fun x hx => by
    obtain ⟨A, hA, hAo⟩ := hor x hx
    have h1 : mfderiv (𝓡 3) (𝓡 3) (g ∘ Subtype.val) x = mfderiv (𝓡 3) (𝓡 3) g (x : M) := by
      rw [mfderiv_comp x ((hloc x hx).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
        Manifold.mfderiv_opens_subtype_val]
      rfl
    have h2 : mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ G) x = mfderiv (𝓡 3) (𝓡 3) G x := by
      rw [mfderiv_comp x ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        ((hGloc x hx).mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val]
      rfl
    have h3 : mfderiv (𝓡 3) (𝓡 3) (g ∘ Subtype.val) x =
        mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ G) x := (hGev x hx).symm.mfderiv_eq
    refine ⟨A, fun v => (hA v).trans (DFunLike.congr_fun (h1.symm.trans (h3.trans h2)) v :), ?_⟩
    refine hAo.trans ?_
    show oY.toFun (g x) = oY.toFun (G x : Y)
    rw [hG x hx]
  refine ⟨T₀,
    { toFun := G
      numSlots := r
      slot := slot
      injOn := fun x hx y hy e => Subtype.ext (hinj (hKU (hdomK x hx)) (hKU (hdomK y hy)) (by
        rw [← hG x (hKU (hdomK x hx)), ← hG y (hKU (hdomK y hy))]
        exact congrArg Subtype.val e))
      isLocalDiffeomorphAt := fun x hx => hGloc x (hKU (hdomK x hx))
      preservesAt := fun x hx => hGpres x (hKU (hdomK x hx))
      keptEnd := kept
      apply_torusEnd := fun i p => Subtype.ext ?_
      disjoint_image := fun j hj => ?_ }, hT₀, hf₀slot, fun i p => ⟨(hf₀ i p).1.1, (hf₀ i p).2⟩,
    rfl, hG⟩
  · exact (hG _ (hf₀ i _).1.1).trans (hf₀ i _).2
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨x, hx, e⟩
    have h : punctMap T' j p ∈ (g '' Kc)ᶜ := hfreeT j hj ⟨_, rfl⟩
    exact h ⟨x.1, hdomK x hx, (hG x (hKU (hdomK x hx))).symm.trans (congrArg Subtype.val e)⟩

/-- **Cutting at balls.** -/
theorem exists_endCut {o : Manifold.Orientation (𝓡 3) M} {oY : Manifold.Orientation (𝓡 3) Y}
    {g : M → Y} {U : Set M} (hU : IsOpen U) (hinj : InjOn g U)
    (hloc : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x)
    (hor : ∀ x ∈ U, o.PreservesAt oY g x) (T : Tube L₀) (hT : T.PreservesOrientation o)
    (T' : Tube L') (hT' : T'.PreservesOrientation oY) (slot : Fin r ↪ Fin n)
    (kept : {i // i ∉ range slot} ↪ Fin m)
    (hkept : ∀ i t, L₀ i.1 t ∈ U ∧ g (L₀ i.1 t) = L' (kept i) t)
    (hslot : Uᶜ ⊆ ⋃ j, T (slot j) '' {p | ‖p.2‖ < 1})
    (hcarrier : ∀ x ∈ U, g x ∈ L'.carrier → x ∈ L₀.carrier) :
    ∃ (T₀ : Tube L₀) (T₁ : Tube L')
      (K : TorusManifold.EndCut (linkPiece T₀ o) (linkPiece T₁ oY)),
      T₀.PreservesOrientation o ∧ T₁.PreservesOrientation oY ∧
      (∀ i, range (T₁ i) ⊆ range (T' i)) ∧ (∀ j, T₀ (slot j) = T (slot j)) ∧
      (∀ i p, T₀ i.1 p ∈ U ∧ g (T₀ i.1 p) = T₁ (kept i) p) ∧
      range K.slot = range slot ∧
      ∀ x : L₀.complement, (x : M) ∈ U → ((K.toFun x).1 : Y) = g x := by
  obtain ⟨T₁, hT₁, hsub, hkeptT, hfreeT⟩ :=
    exists_endTube hU hloc T T' hT' slot kept hkept hslot hcarrier
  obtain ⟨T₀, K, hT₀, hslot₀, hkept₀, hrange, hK⟩ := exists_endCut_of_thin hU hinj hloc hor T hT
    T₁ hT₁ slot kept hkept hslot hcarrier hkeptT hfreeT
  exact ⟨T₀, T₁, K, hT₀, hT₁, hsub, hslot₀, hkept₀, hrange, hK⟩

end SeibergWitten.TorsionSide.BallCut

end
