/-
Gluings cut out by an embedding of one factor.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Drilling
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndPush
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Gluing

/-!
# Gluings cut out by an embedding

Let a map `g` from a piece `E` to a piece `M` be an embedding of the part below the height `0` of
some chosen ends, carry the other ends onto ends of `M`, and miss the remaining ends of `M`.  The
complement in `M` of the image of the part of `E` off the chosen ends is a piece, with one end for
each chosen end, and `M` is glued from `E` and it.  So band pieces and cable spaces need not be
given coordinates to be glued.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.EndCut`: the data.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.EndCut.exists_gluing`: the second piece and the
  gluing.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

/-- A map of `E` to `M` embedding the part below height `0` of some chosen ends of `E`. -/
structure EndCut (E M : TorusManifold) where
  /-- The map. -/
  toFun : E.carrier → M.carrier
  /-- The number of chosen ends. -/
  numSlots : ℕ
  /-- The chosen ends. -/
  slot : Fin numSlots ↪ Fin E.numEnds
  /-- The map is injective below height `0`. -/
  injOn : InjOn toFun (⋃ j, E.torusEnd (slot j) '' {p | 0 ≤ p.2})ᶜ
  /-- It is smooth there, as is its inverse. -/
  isLocalDiffeomorphAt : ∀ x ∈ (⋃ j, E.torusEnd (slot j) '' {p | 0 ≤ p.2})ᶜ,
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toFun x
  /-- It preserves orientation there. -/
  preservesAt : ∀ x ∈ (⋃ j, E.torusEnd (slot j) '' {p | 0 ≤ p.2})ᶜ,
    E.orientation.PreservesAt M.orientation toFun x
  /-- The ends of `M` to which the other ends go. -/
  keptEnd : {i // i ∉ range slot} ↪ Fin M.numEnds
  /-- They go there. -/
  apply_torusEnd : ∀ i p, toFun (E.torusEnd i.1 p) = M.torusEnd (keptEnd i) p
  /-- The remaining ends of `M` are missed. -/
  disjoint_image : ∀ i ∉ range keptEnd,
    Disjoint (range (M.torusEnd i)) (toFun '' (⋃ j, E.torusEnd (slot j) '' {p | 0 ≤ p.2})ᶜ)

namespace EndCut

variable {E M : TorusManifold} (K : EndCut E M)

/-- The part of `E` below height `0` of the chosen ends. -/
private def dom : Set E.carrier :=
  (⋃ j, E.torusEnd (K.slot j) '' {p | 0 ≤ p.2})ᶜ

/-- The part of `E` off the chosen ends. -/
private def coreSet : Set E.carrier :=
  (⋃ j, range (E.torusEnd (K.slot j)))ᶜ

private theorem isOpen_dom : IsOpen K.dom :=
  (isClosed_iUnion_of_finite fun j => E.isClosed_image_torusEnd (K.slot j)).isOpen_compl

private theorem coreSet_subset_dom : K.coreSet ⊆ K.dom :=
  compl_subset_compl.2 (iUnion_mono fun _ => image_subset_range _ _)

private theorem idx {i j : Fin K.numSlots} {p q : Torus × ℝ}
    (h : E.torusEnd (K.slot i) p = E.torusEnd (K.slot j) q) : i = j ∧ p = q := by
  obtain rfl : i = j := by
    by_contra hne
    exact disjoint_left.1 (E.disjoint_torusEnd fun e => hne (K.slot.injective e)) ⟨p, rfl⟩
      ⟨q, h.symm⟩
  exact ⟨rfl, (E.isOpenEmbedding_torusEnd _).injective h⟩

private theorem torusEnd_mem_dom {j : Fin K.numSlots} {p : Torus × ℝ} (hp : p.2 < 0) :
    E.torusEnd (K.slot j) p ∈ K.dom := fun h => by
  obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
  obtain ⟨rfl, rfl⟩ := K.idx e
  exact absurd (show 0 ≤ q.2 from hq) (not_le.2 hp)

private theorem torusEnd_kept_mem_coreSet (i : {i // i ∉ range K.slot}) (p : Torus × ℝ) :
    E.torusEnd i.1 p ∈ K.coreSet := fun h => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (E.disjoint_torusEnd fun e => i.2 ⟨j, e⟩) hj ⟨p, rfl⟩

private theorem isOpen_image {U : Set E.carrier} (hU : IsOpen U) (hUD : U ⊆ K.dom) :
    IsOpen (K.toFun '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := K.isLocalDiffeomorphAt x (hUD hx)
  have ho := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (Φ.open_source.inter hU) inter_subset_left
  refine mem_of_superset (ho.mem_nhds ⟨x, ⟨hxΦ, hx⟩, (hΦ hxΦ).symm⟩) ?_
  rintro _ ⟨y, ⟨hyΦ, hyU⟩, rfl⟩
  exact ⟨y, hyU, hΦ hyΦ⟩

/-- A closed set below height `0` of the chosen ends has closed image. -/
private theorem isClosed_image {A : Set E.carrier} (hA : IsClosed A) (hAD : A ⊆ K.dom) :
    IsClosed (K.toFun '' A) := by
  set C := (⋃ i, E.torusEnd i '' {p | 0 < p.2})ᶜ with hC
  have hA' : A = A ∩ C ∪ ⋃ i : {i // i ∉ range K.slot},
      E.torusEnd i.1 '' ({p | 0 ≤ p.2} ∩ E.torusEnd i.1 ⁻¹' A) := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset inter_subset_left ?_)
    · by_cases hxC : x ∈ C
      · exact Or.inl ⟨hx, hxC⟩
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hxC)
      refine Or.inr (mem_iUnion.2 ⟨⟨i, ?_⟩, p, ⟨(show (0 : ℝ) < p.2 from hp).le, hx⟩, rfl⟩)
      rintro ⟨j, rfl⟩
      exact hAD hx (mem_iUnion.2 ⟨j, p, (show (0 : ℝ) < p.2 from hp).le, rfl⟩)
    · exact iUnion_subset fun i => image_subset_iff.2 fun p hp => hp.2
  have himg : K.toFun '' A = K.toFun '' (A ∩ C) ∪ ⋃ i : {i // i ∉ range K.slot},
      M.torusEnd (K.keptEnd i) '' ({p | 0 ≤ p.2} ∩ E.torusEnd i.1 ⁻¹' A) := by
    conv_lhs => rw [hA', image_union, image_iUnion]
    refine congrArg _ (iUnion_congr fun i => ?_)
    rw [← image_comp]
    exact image_congr fun p _ => K.apply_torusEnd i p
  rw [himg]
  refine (IsCompact.image_of_continuousOn (E.isCompact_compl.inter_left hA) fun x hx =>
    (K.isLocalDiffeomorphAt x
      (hAD hx.1)).contMDiffAt.continuousAt.continuousWithinAt).isClosed.union
    (isClosed_iUnion_of_finite fun i => M.isClosed_image_torusEnd_of_le _
      ((isClosed_le continuous_const continuous_snd).inter
        (hA.preimage (E.torusEnd i.1).continuous)) fun _ hp => hp.1)

private theorem isClosed_core : IsClosed (K.toFun '' K.coreSet) :=
  K.isClosed_image (isOpen_iUnion fun j =>
    (E.isOpenEmbedding_torusEnd (K.slot j)).isOpen_range).isClosed_compl K.coreSet_subset_dom

/-- The complement of the image of the part off the chosen ends. -/
private def region : TopologicalSpace.Opens M.carrier :=
  ⟨(K.toFun '' K.coreSet)ᶜ, K.isClosed_core.isOpen_compl⟩

variable (f : C(ℝ, ℝ))

/-- The ends of the region, in `M`. -/
private def regionEnd : Fin K.numSlots ⊕ {i // i ∉ range K.keptEnd} → Torus × ℝ → M.carrier
  | Sum.inl j, p => K.toFun (E.torusEnd (K.slot j) (p.1, f (-p.2)))
  | Sum.inr i, p => M.torusEnd i.1 p

variable {f} (hneg : ∀ s, f s < 0)
include hneg

private theorem regionEnd_mem : ∀ x p, K.regionEnd f x p ∈ K.region
  | Sum.inl j, p => by
    rintro ⟨y, hy, e⟩
    rw [K.injOn (K.coreSet_subset_dom hy) (K.torusEnd_mem_dom (hneg _)) e] at hy
    exact hy (mem_iUnion.2 ⟨j, mem_range_self _⟩)
  | Sum.inr i, p => fun h =>
    disjoint_left.1 (K.disjoint_image i.1 i.2) ⟨p, rfl⟩ (image_mono K.coreSet_subset_dom h)

private theorem disjoint_regionEnd {x y} (hxy : x ≠ y) :
    Disjoint (range (K.regionEnd f x)) (range (K.regionEnd f y)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  obtain j | i := x <;> obtain j' | i' := y
  · exact hxy (congrArg Sum.inl
      (K.idx (K.injOn (K.torusEnd_mem_dom (hneg _)) (K.torusEnd_mem_dom (hneg _)) hq.symm)).1)
  · exact disjoint_left.1 (K.disjoint_image i'.1 i'.2) ⟨q, hq⟩
      ⟨_, K.torusEnd_mem_dom (hneg _), rfl⟩
  · exact disjoint_left.1 (K.disjoint_image i.1 i.2) ⟨p, rfl⟩
      ⟨_, K.torusEnd_mem_dom (hneg _), hq⟩
  · exact disjoint_left.1 (M.disjoint_torusEnd fun e => hxy (congrArg Sum.inr (Subtype.ext e)))
      ⟨p, rfl⟩ ⟨q, hq⟩

variable (hsm : ContDiff ℝ ∞ f) (hder : ∀ s, 0 < deriv f s)
include hsm hder

omit hneg in
private theorem isLocalDiffeomorph_reverse :
    IsLocalDiffeomorph endModel endModel ∞ fun p : Torus × ℝ => (p.1, f (-p.2)) := by
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t => f (-t) := fun t => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall (hsm.comp contDiff_id.neg).contMDiff) ?_
    have h : HasDerivAt (fun t => f (-t)) (deriv f (-t) * -1) t :=
      ((hsm.differentiable (by simp)) _).hasDerivAt.comp t (hasDerivAt_neg t)
    rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
    have hne : deriv f (-t) * -1 ≠ 0 := mul_ne_zero (hder _).ne' (by norm_num)
    exact show Function.Bijective fun u : ℝ => u * (deriv f (-t) * -1) from
      ⟨fun u v h => mul_right_cancel₀ hne h, fun v => ⟨v / _, div_mul_cancel₀ v hne⟩⟩
  exact (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) Torus ∞).isLocalDiffeomorph.prodMap hl

private theorem isLocalDiffeomorph_regionEnd :
    ∀ x, IsLocalDiffeomorph endModel (𝓡 3) ∞ (K.regionEnd f x)
  | Sum.inl _ => fun p => IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
      (IsLocalDiffeomorphAt.comp (𝓡 3) E.carrier (isLocalDiffeomorph_reverse hsm hder p)
        (E.isLocalDiffeomorph_torusEnd _ _))
      (K.isLocalDiffeomorphAt _ (K.torusEnd_mem_dom (hneg _)))
  | Sum.inr i => M.isLocalDiffeomorph_torusEnd i.1

omit hsm in
private theorem injective_regionEnd : ∀ x, Function.Injective (K.regionEnd f x)
  | Sum.inl _ => fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1
      (K.idx (K.injOn (K.torusEnd_mem_dom (hneg _)) (K.torusEnd_mem_dom (hneg _)) h)).2
    exact Prod.ext h1 (neg_injective ((strictMono_of_deriv_pos hder).injective h2))
  | Sum.inr i => (M.isOpenEmbedding_torusEnd i.1).injective

private theorem isLocalDiffeomorph_regionEnd_mk (x) :
    IsLocalDiffeomorph endModel (𝓡 3) ∞
      fun p => (⟨K.regionEnd f x p, K.regionEnd_mem hneg x p⟩ : K.region) :=
  isLocalDiffeomorph_of_comp_left
    ((K.isLocalDiffeomorph_regionEnd hneg hsm hder x).contMDiff.continuous.subtype_mk _)
    (Manifold.isLocalDiffeomorph_subtype_val K.region)
    (K.isLocalDiffeomorph_regionEnd hneg hsm hder x)

variable (hsurj : ∀ y ≤ f 0, ∃ s ≤ 0, f s = y)
include hsurj

omit hsm in
private theorem isClosed_image_regionEnd (x) :
    IsClosed ((fun p => (⟨K.regionEnd f x p, K.regionEnd_mem hneg x p⟩ : K.region)) ''
      {p | 0 ≤ p.2}) := by
  have hval : ∀ S : Set M.carrier, S ⊆ K.region → IsClosed S →
      IsClosed ((Subtype.val : K.region → M.carrier) ⁻¹' S) := fun S _ hS =>
    hS.preimage continuous_subtype_val
  obtain j | i := x
  · set O : Set E.carrier := (⋃ i : {i // i ≠ j}, range (E.torusEnd (K.slot i.1))) ∪
      E.torusEnd (K.slot j) '' {p | f 0 < p.2} with hO
    have hOo : IsOpen O := (isOpen_iUnion fun i =>
      (E.isOpenEmbedding_torusEnd _).isOpen_range).union
        ((E.isOpenEmbedding_torusEnd _).isOpenMap _ (isOpen_lt continuous_const continuous_snd))
    have hOD : Oᶜ ⊆ K.dom := fun y hy hyD => by
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hyD
      by_cases hij : i = j
      · subst hij
        exact hy (Or.inr ⟨p, (hneg 0).trans_le hp, rfl⟩)
      · exact hy (Or.inl (mem_iUnion.2 ⟨⟨i, hij⟩, mem_range_self p⟩))
    convert (K.isClosed_image hOo.isClosed_compl hOD).preimage
      (continuous_subtype_val (p := (· ∈ K.region))) using 1
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨E.torusEnd (K.slot j) (p.1, f (-p.2)), ?_, rfl⟩
      rintro (h | ⟨q, hq, e⟩)
      · obtain ⟨⟨i, hi⟩, q, hq⟩ := mem_iUnion.1 h
        exact hi (K.idx hq).1
      · rw [(E.isOpenEmbedding_torusEnd _).injective e] at hq
        exact absurd ((strictMono_of_deriv_pos hder).monotone (neg_nonpos.2 hp)) (not_le.2 hq)
    · rintro ⟨y, hy, hz⟩
      have hyc : y ∉ K.coreSet := fun h => z.2 ⟨y, h, hz⟩
      obtain ⟨i, q, rfl⟩ := mem_iUnion.1 (not_not.1 hyc)
      obtain rfl : i = j := by
        by_contra hij
        exact hy (Or.inl (mem_iUnion.2 ⟨⟨i, hij⟩, mem_range_self q⟩))
      obtain ⟨s, hs, hfs⟩ := hsurj q.2 (not_lt.1 fun h => hy (Or.inr ⟨q, h, rfl⟩))
      refine ⟨(q.1, -s), neg_nonneg.2 hs, Subtype.ext ?_⟩
      show K.toFun (E.torusEnd (K.slot i) (q.1, f (- -s))) = _
      rw [neg_neg, hfs]
      exact hz
  · convert (M.isClosed_image_torusEnd i.1).preimage
      (continuous_subtype_val (p := (· ∈ K.region))) using 1
    ext z
    exact ⟨fun ⟨p, hp, e⟩ => ⟨p, hp, congrArg Subtype.val e⟩,
      fun ⟨p, hp, e⟩ => ⟨p, hp, Subtype.ext e⟩⟩

omit hsm in
private theorem isCompact_compl_regionEnd :
    IsCompact (⋃ x, (fun p => (⟨K.regionEnd f x p, K.regionEnd_mem hneg x p⟩ : K.region)) ''
      {p | 0 < p.2})ᶜ := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  set O : Set E.carrier := (⋃ j, E.torusEnd (K.slot j) '' {p | f 0 ≤ p.2})ᶜ with hO
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun j => E.isClosed_image_torusEnd_of_le _
    (isClosed_le continuous_const continuous_snd) fun _ hp => hp).isOpen_compl
  have hOD : O ⊆ K.dom := compl_subset_compl.2
    (iUnion_mono fun j => image_mono fun p hp => (hneg 0).le.trans hp)
  refine Eq.mp (congrArg IsCompact ?_)
    (M.isCompact_compl.inter_right (K.isOpen_image hOo hOD).isClosed_compl)
  refine Eq.symm (Set.ext fun m => ?_)
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
      by_cases hi : i ∈ range K.keptEnd
      · obtain ⟨i, rfl⟩ := hi
        exact z.2 ⟨_, K.torusEnd_kept_mem_coreSet i p, (K.apply_torusEnd i p).trans e⟩
      · exact hz (mem_iUnion.2 ⟨Sum.inr ⟨i, hi⟩, p, hp, Subtype.ext e⟩)
    · rintro ⟨y, hy, e⟩
      obtain ⟨j, q, rfl⟩ := mem_iUnion.1 (not_not.1 fun h : y ∈ K.coreSet => z.2 ⟨y, h, e⟩)
      have hq : q.2 < f 0 := not_le.1 fun h => hy (mem_iUnion.2 ⟨j, q, h, rfl⟩)
      obtain ⟨s, hs, hfs⟩ := hsurj q.2 hq.le
      have hs' : s ≠ 0 := fun h => hq.ne (by rw [← hfs, h])
      refine hz (mem_iUnion.2 ⟨Sum.inl j, (q.1, -s), neg_pos.2 (lt_of_le_of_ne hs hs'),
        Subtype.ext ?_⟩)
      show K.toFun (E.torusEnd (K.slot j) (q.1, f (- -s))) = _
      rw [neg_neg, hfs]
      exact e
  · rintro ⟨hmM, hmO⟩
    have hm : m ∈ K.region := fun ⟨y, hy, e⟩ =>
      hmO ⟨y, fun h => hy (iUnion_mono (fun _ => image_subset_range _ _) h), e⟩
    refine ⟨⟨m, hm⟩, fun h => ?_, rfl⟩
    obtain ⟨j | i, p, hp, e⟩ := mem_iUnion.1 h
    · refine hmO ⟨E.torusEnd (K.slot j) (p.1, f (-p.2)), fun h' => ?_, congrArg Subtype.val e⟩
      obtain ⟨j', q, hq, e'⟩ := mem_iUnion.1 h'
      obtain ⟨-, rfl⟩ := K.idx e'
      exact absurd hq (not_le.2 (strictMono_of_deriv_pos hder (neg_neg_of_pos hp)))
    · exact hmM (mem_iUnion.2 ⟨i.1, p, hp, congrArg Subtype.val e⟩)

open Classical in
/-- The piece on the region. -/
private def piece : TorusManifold :=
  let e := (Fintype.equivFin (Fin K.numSlots ⊕ {i // i ∉ range K.keptEnd})).symm
  have hlf := K.isLocalDiffeomorph_regionEnd_mk hneg hsm hder
  { carrier := K.region
    secondCountable := inferInstanceAs (SecondCountableTopology ↥(K.region : Set M.carrier))
    orientation := M.orientation.restrictOpens K.region
    numEnds := Fintype.card (Fin K.numSlots ⊕ {i // i ∉ range K.keptEnd})
    torusEnd := fun i => ⟨_, (hlf (e i)).contMDiff.continuous⟩
    isOpenEmbedding_torusEnd := fun i =>
      .of_continuous_injective_isOpenMap (hlf (e i)).contMDiff.continuous
        (fun _ _ h => K.injective_regionEnd hneg hder (e i) (congrArg Subtype.val h))
        (hlf (e i)).isOpenMap
    isLocalDiffeomorph_torusEnd := fun i => hlf (e i)
    disjoint_torusEnd := fun i j h => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
      disjoint_left.1 (K.disjoint_regionEnd hneg fun he => h (e.injective he))
        ⟨p, congrArg Subtype.val hp⟩ ⟨q, congrArg Subtype.val hq⟩
    isClosed_image_torusEnd := fun i => K.isClosed_image_regionEnd hneg hder hsurj (e i)
    isCompact_compl := by
      have h := K.isCompact_compl_regionEnd hneg hder hsurj
      rwa [← e.surjective.iUnion_comp] at h }

end EndCut

namespace EndCut

variable {E M : TorusManifold} (K : EndCut E M)

/-- **The gluing cut out by an embedding**: `M` is glued from `E` along its chosen ends and a
piece whose image is the complement of that of the part of `E` off these ends.  The inclusion of
`E` is the given map off the chosen ends and, on each of them, the given map at a height below `0`
increasing smoothly with the height; the seams are matched by the identity. -/
theorem exists_gluing : ∃ (B : TorusManifold) (G : TorusGluing E B M),
    G.IsLinear ∧ range G.slot₁ = range K.slot ∧
    (∀ k, G.seamMap k = Diffeomorph.refl _ _ _) ∧
    (∀ x, (∀ j, x ∉ range (E.torusEnd (K.slot j))) → G.incl₁ x = K.toFun x) ∧
    (∃ f : C(ℝ, ℝ), ContDiff ℝ ∞ f ∧ (∀ s, 0 < deriv f s) ∧ (∀ s, f s < 0) ∧ ∀ j p,
      G.incl₁ (E.torusEnd (K.slot j) p) = K.toFun (E.torusEnd (K.slot j) (p.1, f p.2))) ∧
    range G.incl₂ = (K.toFun '' (⋃ j, range (E.torusEnd (K.slot j)))ᶜ)ᶜ := by
  classical
  obtain ⟨f, push, hsm, hder, hneg, hsurj, hlp, hinj, hor, happly, hoff⟩ := E.exists_endPush K.slot
  let e := Fintype.equivFin (Fin K.numSlots ⊕ {i // i ∉ range K.keptEnd})
  let B := K.piece hneg hsm hder hsurj
  have hpush : ∀ x, push x ∈ K.dom := fun x => by
    by_cases h : ∀ j, x ∉ range (E.torusEnd (K.slot j))
    · rw [hoff x h]
      exact K.coreSet_subset_dom fun hx => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact h j hj
    · push Not at h
      obtain ⟨j, p, rfl⟩ := h
      rw [happly]
      exact K.torusEnd_mem_dom (hneg _)
  have hlf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (K.toFun ∘ push) := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier (hlp x) (K.isLocalDiffeomorphAt _ (hpush x))
  have hi : Function.Injective (K.toFun ∘ push) := fun x y h =>
    hinj (K.injOn (hpush x) (hpush y) h)
  let incl₁ : C(E.carrier, M.carrier) := ⟨K.toFun ∘ push, hlf.contMDiff.continuous⟩
  let incl₂ : C(B.carrier, M.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  have hB : ∀ x p, incl₂ (B.torusEnd (e x) p) = K.regionEnd f x p := fun x p =>
    congrArg (fun y => K.regionEnd f y p) (e.symm_apply_apply x)
  have hkept : ∀ i : {i // i ∉ range K.slot}, ∀ p,
      push (E.torusEnd i.1 p) = E.torusEnd i.1 p := fun i p => hoff _ fun j hj =>
    K.torusEnd_kept_mem_coreSet i p (mem_iUnion.2 ⟨j, hj⟩)
  let slot₂ : Fin K.numSlots ↪ Fin B.numEnds :=
    ⟨fun j => e (Sum.inl j), e.injective.comp Sum.inl_injective⟩
  have hfree : ∀ i : {i // i ∉ range slot₂}, ∃ k : {i // i ∉ range K.keptEnd},
      e (Sum.inr k) = i.1 := fun i => by
    obtain ⟨j | k, hk⟩ := e.surjective i.1
    · exact absurd ⟨j, hk⟩ i.2
    · exact ⟨k, hk⟩
  choose free hfree using hfree
  let kept : {i // i ∉ range K.slot} ⊕ {i // i ∉ range slot₂} → Fin M.numEnds :=
    Sum.elim K.keptEnd fun i => (free i).1
  have hbij : Function.Bijective kept := by
    refine ⟨K.keptEnd.injective.sumElim
      (fun i i' h => Subtype.ext (by rw [← hfree i, ← hfree i', Subtype.ext h]))
      fun a b h => (free b).2 ⟨a, h⟩, fun i => ?_⟩
    by_cases hi : i ∈ range K.keptEnd
    · obtain ⟨a, rfl⟩ := hi
      exact ⟨Sum.inl a, rfl⟩
    · have hm : e (Sum.inr ⟨i, hi⟩) ∉ range slot₂ := fun ⟨j, hj⟩ =>
        Sum.inl_ne_inr (e.injective hj)
      refine ⟨Sum.inr ⟨_, hm⟩, ?_⟩
      have := e.injective (hfree ⟨_, hm⟩)
      exact congrArg Subtype.val (Sum.inr.inj this)
  let G : TorusGluing E B M :=
    { incl₁ := incl₁
      incl₂ := incl₂
      isOpenEmbedding_incl₁ := .of_continuous_injective_isOpenMap
        hlf.contMDiff.continuous hi hlf.isOpenMap
      isOpenEmbedding_incl₂ := K.region.2.isOpenEmbedding_subtypeVal
      isLocalDiffeomorph_incl₁ := hlf
      isLocalDiffeomorph_incl₂ := Manifold.isLocalDiffeomorph_subtype_val K.region
      preserves_incl₁ := by
        rw [Manifold.Orientation.preserves_iff_forall_preservesAt]
        exact fun x => (K.preservesAt _ (hpush x)).comp (hor x)
          ((K.isLocalDiffeomorphAt _ (hpush x)).mdifferentiableAt (by simp))
          ((hlp x).mdifferentiableAt (by simp))
      preserves_incl₂ := M.orientation.restrictOpens_preserves K.region
      numSeams := K.numSlots
      slot₁ := K.slot
      slot₂ := slot₂
      seamMap := fun _ => Diffeomorph.refl _ _ _
      incl_seam := fun j q t => by
        show K.toFun (push _) = incl₂ (B.torusEnd (e (Sum.inl j)) (q, -t))
        rw [happly, hB]
        show _ = K.toFun (E.torusEnd (K.slot j) (q, f (- -t)))
        rw [neg_neg]
      range_union := eq_univ_of_forall fun m => by
        by_cases hm : m ∈ K.region
        · exact Or.inr ⟨⟨m, hm⟩, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := not_not.1 hm
          refine Or.inl ⟨y, congrArg K.toFun (hoff y fun j hj => hy ?_)⟩
          exact mem_iUnion.2 ⟨j, hj⟩
      range_inter := by
        ext m
        constructor
        · rintro ⟨⟨x, rfl⟩, z, hz⟩
          have hx : x ∉ K.coreSet := fun hx => z.2 ⟨x, hx, by
            rw [show z.1 = K.toFun (push x) from hz, hoff x fun j hj =>
              hx (mem_iUnion.2 ⟨j, hj⟩)]⟩
          obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 hx)
          exact mem_iUnion.2 ⟨j, x, hj, rfl⟩
        · intro hm
          obtain ⟨j, x, ⟨p, rfl⟩, rfl⟩ := mem_iUnion.1 hm
          refine ⟨mem_range_self _, B.torusEnd (e (Sum.inl j)) (p.1, -p.2), ?_⟩
          rw [hB]
          show K.toFun (E.torusEnd (K.slot j) (p.1, f (- -p.2))) = K.toFun (push _)
          rw [neg_neg, happly]
      endEquiv := Equiv.ofBijective kept hbij
      incl₁_torusEnd := fun i p => by
        show K.toFun (push _) = _
        rw [hkept i p, K.apply_torusEnd]
        rfl
      incl₂_torusEnd := fun i p => by
        rw [← hfree i, hB]
        rfl }
  exact ⟨B, G, fun _ _ _ => rfl, rfl, fun _ => rfl, fun x hx => congrArg K.toFun (hoff x hx),
    ⟨f, hsm, hder, hneg, fun j p => congrArg K.toFun (happly j p)⟩,
    Subtype.range_val⟩

end EndCut

end SeibergWitten.TorsionSide.TorusManifold

end
