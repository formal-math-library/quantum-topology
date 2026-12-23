import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Topology.CollarRetract
import Canon.Other.Proofs.Lemmas.Topology.EmbeddingComponents

/-!
# Bands about the filled sutures

Any family of bands about the filled sutures, with the signs of the suture function, has a core,
the edge without their interiors. A component of the edge off the filled sutures is homotopy
equivalent to its part of the core, and which halves of bands lie in it does not depend on the
family.

## Main definitions

* `Canon.Sutured.Piece.IsBands`, `Canon.Sutured.Piece.bandSides`

## Main results

* `Canon.Sutured.Piece.IsBands.exists_homotopyEquiv`
* `Canon.Sutured.Piece.IsBands.bandSides_eq`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (P : Piece N)

/-- The components of the filled sutures. -/
def filledCircles : Set (Set N) := connectedComponentIn P.filled '' P.filled

/-- The sign of a side of a suture. -/
def sideSign : Bool → ℝ
  | true => 1
  | false => -1

/-- A band about each filled suture, which is its middle circle, with the signs of the suture
function; the bands are disjoint and their interiors are open in the edge. -/
structure IsBands (b : P.filledCircles → Circle × ℝ → N) : Prop where
  continuousOn : ∀ C, ContinuousOn (b C) (univ ×ˢ Icc (-1) 1)
  injOn : ∀ C, InjOn (b C) (univ ×ˢ Icc (-1) 1)
  mapsTo : ∀ C, MapsTo (b C) (univ ×ˢ Icc (-1) 1) P.edge
  zero : ∀ C : P.filledCircles, b C '' (univ ×ˢ {0}) = C
  sign_pos : ∀ C z, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < P.sign (b C (z, t)) ↔ 0 < t
  disjoint : Pairwise fun C D =>
    Disjoint (b C '' (univ ×ˢ Icc (-1) 1)) (b D '' (univ ×ˢ Icc (-1) 1))
  isOpen : ∀ C, IsOpen ((↑) ⁻¹' (b C '' (univ ×ˢ Ioo (-1) 1)) : Set P.edge)

/-- The edge without the interiors of the bands. -/
def bandCore (b : P.filledCircles → Circle × ℝ → N) : Set N :=
  P.edge \ ⋃ C, b C '' (univ ×ˢ Ioo (-1) 1)

/-- The component of a point in the edge off the filled sutures. -/
def offFilled (y : N) : Set N := connectedComponentIn (P.edge \ P.filled) y

/-- The sides of filled sutures towards the component of `y` off them. -/
def bandSides (b : P.filledCircles → Circle × ℝ → N) (y : N) : Set (P.filledCircles × Bool) :=
  {p | b p.1 (1, sideSign p.2) ∈ P.offFilled y}

variable {P}

/-- Each filled point is on its circle. -/
theorem exists_mem_filledCircle {x : N} (hx : x ∈ P.filled) : ∃ C : P.filledCircles,
    x ∈ (C : Set N) :=
  ⟨⟨_, mem_image_of_mem _ hx⟩, mem_connectedComponentIn hx⟩

theorem filledCircle_subset (C : P.filledCircles) : (C : Set N) ⊆ P.filled := by
  obtain ⟨x, -, hx⟩ := C.2
  exact hx ▸ connectedComponentIn_subset _ _

variable (P) in
/-- There are finitely many filled sutures. -/
theorem finite_filledCircles [T2Space N] [IsManifold (𝓡 3) ∞ N] : P.filledCircles.Finite := by
  refine P.finite_sutures_components.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, P.filled_subset hx, connectedComponentIn_filled hx⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A component of an open part of the edge is open in the edge. -/
theorem isOpen_connectedComponentIn_edge {S : Set N} (hS : S ⊆ P.edge)
    (hSo : IsOpen ((↑) ⁻¹' S : Set P.edge)) (y : N) :
    IsOpen ((↑) ⁻¹' connectedComponentIn S y : Set P.edge) := by
  have : LocallyPathConnectedSpace P.edge :=
    (Chartwise.isTopologicalManifoldWithBoundary_zeros P.isCompactSide.contMDiff
      P.isCompactSide.regular P.isCompact_edge).locallyPathConnectedSpace
  by_cases hy : y ∈ S
  · have hi := IsEmbedding.subtypeVal.image_connectedComponentIn
      (show (⟨y, hS hy⟩ : P.edge) ∈ ((↑) ⁻¹' S : Set P.edge) from hy)
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hS] at hi
    rw [← hi, preimage_image_eq _ Subtype.val_injective]
    exact hSo.connectedComponentIn
  · rw [connectedComponentIn_eq_empty hy]
    exact isOpen_empty

theorem side_mem {σ : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : sideSign σ * t ∈ Icc (-1 : ℝ) 1 := by
  cases σ <;> simp [sideSign] <;> constructor <;> linarith [ht.1, ht.2]

theorem sideSign_mem (σ : Bool) : sideSign σ ∈ Icc (-1 : ℝ) 1 := by
  simpa using side_mem (σ := σ) (right_mem_Icc.2 zero_le_one)

namespace IsBands

variable {b b' : P.filledCircles → Circle × ℝ → N} (hb : P.IsBands b) {y : N}
include hb

/-- The interiors of the bands hold the filled sutures. -/
theorem filled_subset : P.filled ⊆ ⋃ C, b C '' (univ ×ˢ Ioo (-1) 1) := fun x hx => by
  obtain ⟨C, hC⟩ := exists_mem_filledCircle hx
  rw [← hb.zero C] at hC
  obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hC
  refine mem_iUnion.2 ⟨C, p, ⟨trivial, ?_⟩, rfl⟩
  rw [mem_singleton_iff.1 hp]
  norm_num

theorem core_subset : P.bandCore b ⊆ P.edge \ P.filled := fun _ hx =>
  ⟨hx.1, fun h => hx.2 (hb.filled_subset h)⟩

/-- A band meets the filled sutures only in its middle. -/
theorem mem_filled_iff {C : P.filledCircles} {z : Circle} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    b C (z, t) ∈ P.filled ↔ t = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨D, hD⟩ := exists_mem_filledCircle h
    rw [← hb.zero D] at hD
    obtain ⟨⟨w, u⟩, ⟨-, rfl : u = 0⟩, hw⟩ := hD
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    obtain rfl : C = D := by_contra fun hne => disjoint_left.1 (hb.disjoint hne)
      ⟨(z, t), ⟨trivial, ht⟩, rfl⟩ ⟨(w, 0), ⟨trivial, h0⟩, hw⟩
    exact (congrArg Prod.snd (hb.injOn C ⟨trivial, h0⟩ ⟨trivial, ht⟩ hw)).symm
  · rintro rfl
    exact filledCircle_subset C (hb.zero C ▸ ⟨(z, 0), ⟨trivial, rfl⟩, rfl⟩)

/-- The open half of a band is off the filled sutures. -/
theorem half_subset {C : P.filledCircles} {σ : Bool} {z : Circle} {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : b C (z, sideSign σ * t) ∈ P.edge \ P.filled :=
  ⟨hb.mapsTo C ⟨trivial, side_mem (Ioc_subset_Icc_self ht)⟩, fun h => by
    have := (hb.mem_filled_iff (side_mem (Ioc_subset_Icc_self ht))).1 h
    cases σ <;> simp [sideSign] at this <;> linarith [ht.1]⟩

/-- A half of a band is in the component as a whole or not at all. -/
theorem half_mem_iff {C : P.filledCircles} {σ : Bool} {z : Circle} {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    b C (z, sideSign σ * t) ∈ P.offFilled y ↔ (C, σ) ∈ P.bandSides b y := by
  let H : Set N := (fun p : Circle × ℝ => b C (p.1, sideSign σ * p.2)) '' (univ ×ˢ Ioc 0 1)
  have hH : IsPreconnected H := by
    have : PreconnectedSpace Circle := inferInstance
    exact (isPreconnected_univ.prod isPreconnected_Ioc).image _ ((hb.continuousOn C).comp
      (by fun_prop) fun p hp => ⟨trivial, side_mem (Ioc_subset_Icc_self hp.2)⟩)
  have hHW : H ⊆ P.edge \ P.filled := by
    rintro _ ⟨p, hp, rfl⟩
    exact hb.half_subset hp.2
  have h1 : b C (1, sideSign σ) ∈ H := ⟨(1, 1), ⟨trivial, right_mem_Ioc.2 one_pos⟩, by simp⟩
  have hz : b C (z, sideSign σ * t) ∈ H := ⟨(z, t), ⟨trivial, ht⟩, rfl⟩
  have key : ∀ u ∈ H, ∀ v ∈ H, u ∈ P.offFilled y → v ∈ P.offFilled y := fun u hu v hv h => by
    rw [offFilled, connectedComponentIn_eq h]
    exact hH.subset_connectedComponentIn hu hHW hv
  exact ⟨key _ hz _ h1, key _ h1 _ hz⟩

theorem half_mem_one {C : P.filledCircles} {σ : Bool} {z : Circle} :
    b C (z, sideSign σ) ∈ P.offFilled y ↔ (C, σ) ∈ P.bandSides b y := by
  simpa using hb.half_mem_iff (y := y) (C := C) (σ := σ) (z := z) (right_mem_Ioc.2 one_pos)

/-- Which sides lie in a component does not depend on the bands. -/
theorem bandSides_eq (hb' : P.IsBands b') : P.bandSides b y = P.bandSides b' y := by
  ext ⟨C, σ⟩
  -- near the middle a half of one band is in the same half of the other
  obtain ⟨z', hz'⟩ : ∃ z', b' C (z', 0) = b C (1, 0) := by
    have h : b C (1, 0) ∈ (C : Set N) := hb.zero C ▸ ⟨(1, 0), ⟨trivial, rfl⟩, rfl⟩
    rw [← hb'.zero C] at h
    obtain ⟨⟨z', t⟩, ⟨-, rfl : t = 0⟩, h⟩ := h
    exact ⟨z', h⟩
  obtain ⟨O, hO, hOb⟩ := isOpen_induced_iff.1 (hb'.isOpen C)
  have hmem : b C (1, 0) ∈ O := by
    have he : b C (1, 0) ∈ P.edge := hb.mapsTo C ⟨trivial, by norm_num⟩
    exact (Set.ext_iff.1 hOb ⟨_, he⟩).2 ⟨(z', 0), ⟨trivial, by norm_num⟩, hz'⟩
  have hc : ContinuousWithinAt (fun t : ℝ => b C (1, sideSign σ * t)) (Icc 0 1) 0 :=
    ((hb.continuousOn C).comp (by fun_prop) fun t ht => ⟨trivial, side_mem ht⟩) 0
      (left_mem_Icc.2 zero_le_one)
  obtain ⟨t, htO, ht⟩ : ∃ t : ℝ, b C (1, sideSign σ * t) ∈ O ∧ t ∈ Ioc (0 : ℝ) 1 := by
    have h1 : (fun t : ℝ => b C (1, sideSign σ * t)) ⁻¹' O ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
      hc.preimage_mem_nhdsWithin (hO.mem_nhds (by simpa using hmem))
    have h2 : (fun t : ℝ => b C (1, sideSign σ * t)) ⁻¹' O ∈ 𝓝[Ioc 0 1] (0 : ℝ) :=
      nhdsWithin_mono _ Ioc_subset_Icc_self h1
    have : NeBot (𝓝[Ioc (0 : ℝ) 1] 0) := left_nhdsWithin_Ioc_neBot one_pos
    exact (Filter.nonempty_of_mem (inter_mem h2 self_mem_nhdsWithin))
  obtain ⟨⟨w, u⟩, ⟨-, hu⟩, hwu⟩ :=
    (Set.ext_iff.1 hOb ⟨_, (hb.half_subset ht).1⟩).1 htO
  change b' C (w, u) = b C (1, sideSign σ * t) at hwu
  have hu' : u ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hu
  have hne : u ≠ 0 := fun h => (hb.half_subset (C := C) (σ := σ) (z := 1) ht).2
    (hwu ▸ (hb'.mem_filled_iff hu').2 h)
  have hsgn : 0 < sideSign σ * t ↔ 0 < u := by
    rw [← hb.sign_pos C 1 _ (side_mem (Ioc_subset_Icc_self ht)), ← hwu]
    exact hb'.sign_pos C w u hu'
  obtain ⟨r, hr, hru⟩ : ∃ r ∈ Ioc (0 : ℝ) 1, sideSign σ * r = u := by
    cases σ
    · have hneg : u < 0 := lt_of_le_of_ne (not_lt.1 fun h => by
        have := hsgn.2 h; simp [sideSign] at this; linarith [ht.1]) hne
      exact ⟨-u, ⟨by linarith, by linarith [hu'.1]⟩, by simp [sideSign]⟩
    · exact ⟨u, ⟨hsgn.1 (by simp [sideSign]; exact ht.1), hu'.2⟩, by simp [sideSign]⟩
  rw [← hb.half_mem_iff (z := 1) ht, ← hb'.half_mem_iff (z := w) hr, hru, hwu]

variable [T2Space N]

omit [T2Space N] in
/-- The core is closed in the edge, so compact. -/
theorem isCompact_core : IsCompact (P.bandCore b) := by
  have := isCompact_iff_compactSpace.1 P.isCompact_edge
  have h : P.bandCore b =
    Subtype.val '' ((⋃ C, (↑) ⁻¹' (b C '' (univ ×ˢ Ioo (-1) 1)))ᶜ : Set P.edge) := by
    ext x
    refine ⟨fun hx => ⟨⟨x, hx.1⟩, fun h => hx.2 (by simpa using h), rfl⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, fun h => hz (by simpa using h)⟩
  rw [h]
  exact ((isOpen_iUnion hb.isOpen).isClosed_compl.isCompact).image continuous_subtype_val

variable [IsManifold (𝓡 3) ∞ N]

/-- A component off the filled sutures is open in the edge. -/
theorem isOpen_offFilled : IsOpen ((↑) ⁻¹' P.offFilled y : Set P.edge) := by
  have hF : IsClosed P.filled := by
    have h : P.filled = ⋃ C, b C '' (univ ×ˢ {0}) := by
      ext x
      simp only [hb.zero, mem_iUnion]
      exact ⟨exists_mem_filledCircle, fun ⟨C, hC⟩ => filledCircle_subset C hC⟩
    have := (P.finite_filledCircles).to_subtype
    rw [h]
    exact isClosed_iUnion_of_finite fun C =>
      ((isCompact_univ.prod isCompact_singleton).image_of_continuousOn
      ((hb.continuousOn C).mono (prod_mono_right (by simp)))).isClosed
  refine isOpen_connectedComponentIn_edge sdiff_subset ?_ y
  rw [show ((↑) ⁻¹' (P.edge \ P.filled) : Set P.edge) = ((↑) ⁻¹' P.filled)ᶜ from
    Set.ext fun z => ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩]
  exact (hF.preimage continuous_subtype_val).isOpen_compl

omit [IsManifold (𝓡 3) ∞ N] in
/-- The part of the core in a component is compact. -/
theorem isCompact_inter : IsCompact (P.offFilled y ∩ P.bandCore b) := by
  refine hb.isCompact_core.of_isClosed_subset ?_ inter_subset_right
  refine closure_subset_iff_isClosed.1 fun x hx => ?_
  have hx2 : x ∈ P.bandCore b :=
    hb.isCompact_core.isClosed.closure_subset_iff.2 inter_subset_right hx
  refine ⟨?_, hx2⟩
  by_cases hy : y ∈ P.edge \ P.filled
  · exact ((isPreconnected_connectedComponentIn).subset_closure (t := insert x (P.offFilled y))
      (subset_insert _ _) (insert_subset (closure_mono inter_subset_left hx) subset_closure)
      ).subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hy))
      (insert_subset (hb.core_subset hx2) (connectedComponentIn_subset _ _)) (mem_insert _ _)
  · simp [offFilled, connectedComponentIn_eq_empty hy] at hx

/-- The rest of the core is compact. -/
theorem isCompact_sdiff : IsCompact (P.bandCore b \ P.offFilled y) := by
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 (hb.isOpen_offFilled (y := y))
  rw [show P.bandCore b \ P.offFilled y = P.bandCore b \ O from Set.ext fun x =>
    and_congr_right fun hx => not_congr (Set.ext_iff.1 hOeq ⟨x, hx.1⟩).symm]
  exact hb.isCompact_core.diff hO

omit [IsManifold (𝓡 3) ∞ N] in
/-- A component off the filled sutures shrinks onto its part of the core. -/
theorem exists_homotopyEquiv [Finite P.filledCircles] :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(P.offFilled y ∩ P.bandCore b) (P.offFilled y),
      Surjective e.invFun := by
  set K := P.offFilled y
  let f : ∀ p : P.bandSides b y, Circle × Icc (0 : ℝ) 1 → N := fun p q =>
    b p.1.1 (q.1, sideSign p.1.2 * q.2)
  have hf : ∀ p, IsClosedEmbedding (f p) := fun p =>
    ((hb.continuousOn p.1.1).comp_continuous (by fun_prop)
      fun q => ⟨trivial, side_mem q.2.2⟩).isClosedEmbedding fun q r hqr => by
      have h :=
        Prod.ext_iff.1 (hb.injOn p.1.1 ⟨trivial, side_mem q.2.2⟩ ⟨trivial, side_mem r.2.2⟩ hqr)
      refine Prod.ext h.1 (Subtype.ext (mul_left_cancel₀ ?_ h.2))
      cases p.1.2 <;> simp [sideSign]
  let j : P.bandSides b y → Circle × Ioc (0 : ℝ) 1 → K := fun p q =>
    ⟨b p.1.1 (q.1, sideSign p.1.2 * q.2), (hb.half_mem_iff q.2.2).2 p.2⟩
  have hj : ∀ p, IsClosedEmbedding (j p) := fun p => by
    have hpre : ∀ q, f p q ∈ K → (0 : ℝ) < q.2 := fun q hq => by
      refine lt_of_le_of_ne q.2.2.1 fun h0 => ?_
      have h2 : f p q ∉ P.filled := (connectedComponentIn_subset _ _ hq).2
      refine h2 ((hb.mem_filled_iff (side_mem q.2.2)).2 ?_)
      rw [← h0, mul_zero]
    let φ : Circle × Ioc (0 : ℝ) 1 ≃ₜ f p ⁻¹' K :=
      { toFun := fun q => ⟨(q.1, ⟨q.2, Ioc_subset_Icc_self q.2.2⟩), (hb.half_mem_iff q.2.2).2 p.2⟩
        invFun := fun q => (q.1.1, ⟨q.1.2, hpre q.1 q.2, q.1.2.2.2⟩)
        left_inv := fun q => rfl
        right_inv := fun q => rfl }
    exact ((hf p).restrictPreimage K).comp φ.isClosedEmbedding
  have hj1 : ∀ p q, j p q ∈ (Subtype.val ⁻¹' P.bandCore b : Set K) ↔ (q.2 : ℝ) = 1 := by
    intro p q
    have hm := side_mem (σ := p.1.2) (Ioc_subset_Icc_self q.2.2)
    refine ⟨fun h => ?_, fun h => ⟨(hb.half_subset q.2.2).1, ?_⟩⟩
    · by_contra hne
      have hlt : (q.2 : ℝ) < 1 := lt_of_le_of_ne q.2.2.2 hne
      refine h.2 (mem_iUnion.2 ⟨p.1.1, _, ⟨trivial, ?_⟩, rfl⟩)
      obtain ⟨⟨C, σ⟩, hp⟩ := p
      cases σ <;> simp [sideSign] <;> constructor <;> linarith [q.2.2.1]
    · intro hU
      obtain ⟨D, ⟨w, u⟩, ⟨-, hu⟩, hwu⟩ := mem_iUnion.1 hU
      obtain rfl : D = p.1.1 := by_contra fun hne => disjoint_left.1 (hb.disjoint hne)
        ⟨_, ⟨trivial, Ioo_subset_Icc_self hu⟩, rfl⟩ ⟨_, ⟨trivial, hm⟩, hwu.symm⟩
      have := (Prod.ext_iff.1 (hb.injOn _ ⟨trivial, Ioo_subset_Icc_self hu⟩ ⟨trivial, hm⟩ hwu)).2
      obtain ⟨⟨C, σ⟩, hp⟩ := p
      simp only [h] at this
      cases σ <;> simp [sideSign] at this <;> subst this <;> simp at hu
  have hd : ∀ p p' q q', p ≠ p' → j p q = j p' q' →
    j p q ∈ (Subtype.val ⁻¹' P.bandCore b : Set K) := by
    rintro ⟨⟨C, σ⟩, hp⟩ ⟨⟨D, τ⟩, hp'⟩ q q' hne h
    exfalso
    have h' : b C (q.1, sideSign σ * q.2) = b D (q'.1, sideSign τ * q'.2) := congrArg Subtype.val h
    have hm := side_mem (σ := σ) (Ioc_subset_Icc_self q.2.2)
    have hm' := side_mem (σ := τ) (Ioc_subset_Icc_self q'.2.2)
    obtain rfl : C = D := by_contra fun hCD => disjoint_left.1 (hb.disjoint hCD)
      ⟨_, ⟨trivial, hm⟩, rfl⟩ ⟨_, ⟨trivial, hm'⟩, h'.symm⟩
    have := (Prod.ext_iff.1 (hb.injOn _ ⟨trivial, hm⟩ ⟨trivial, hm'⟩ h')).2
    refine hne (Subtype.ext (Prod.ext rfl ?_))
    cases σ <;> cases τ <;> first | rfl | (simp [sideSign] at this; linarith [q.2.2.1, q'.2.2.1])
  have hA : IsClosed (Subtype.val ⁻¹' P.bandCore b : Set K) :=
    hb.isCompact_core.isClosed.preimage continuous_subtype_val
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_halfCollars hA j hj hj1 hd fun x => by
    refine or_iff_not_imp_left.2 fun hx => ?_
    have hxW := connectedComponentIn_subset _ _ x.2
    obtain ⟨C, ⟨w, u⟩, ⟨-, hu⟩, hwu⟩ := mem_iUnion.1 (not_not.1 fun h => hx ⟨hxW.1, h⟩)
    have hne : u ≠ 0 := fun h => hxW.2 (hwu ▸ (hb.mem_filled_iff (Ioo_subset_Icc_self hu)).2 h)
    obtain ⟨σ, r, hr, hru⟩ : ∃ σ, ∃ r ∈ Ioc (0 : ℝ) 1, sideSign σ * r = u := by
      rcases hne.lt_or_gt with h | h
      · exact ⟨false, -u, ⟨by linarith, by linarith [hu.1]⟩, by simp [sideSign]⟩
      · exact ⟨true, u, ⟨h, hu.2.le⟩, by simp [sideSign]⟩
    refine ⟨⟨(C, σ), (hb.half_mem_iff (z := w) hr).1 ?_⟩, (w, ⟨r, hr⟩), Subtype.ext ?_⟩
    · rw [hru, hwu]; exact x.2
    · show b C (w, sideSign σ * r) = x
      rw [hru, hwu]
  let φ : ↥(K ∩ P.bandCore b) ≃ₜ ↥(Subtype.val ⁻¹' P.bandCore b : Set K) :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  exact ⟨φ.toHomotopyEquiv.trans e, φ.symm.surjective.comp he⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The part of the core in a component is connected. -/
theorem isConnected_inter [Finite P.filledCircles] (hy : y ∈ P.edge \ P.filled) :
    IsConnected (P.offFilled y ∩ P.bandCore b) := by
  obtain ⟨e, he⟩ := hb.exists_homotopyEquiv (y := y)
  have : ConnectedSpace (P.offFilled y) :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hy)
  exact isConnected_iff_connectedSpace.2 (he.connectedSpace e.invFun.continuous)

end IsBands

end Canon.Sutured.Piece

end
