import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TamingMove
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.InsertionFamily
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.Images
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SameImage

/-!
# A realised box move is surgery on a clasper in the surface cylinder

When surgery on a tame clasper in the box, off the obstacles, turns the other slots into the
inserted strands, the slab map carries the clasper into the cylinder, and surgery on it turns the
image of the tangle into the image of the moved tangle.

## Main results

* `Canon.SlabMap.isAkEquivalent_of_isInserted`
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n h N : ℕ}
  {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)} {x : Fin n → S}

namespace SlabTangle

/-- A slot lies in the box. -/
theorem slot_subset_slotBox (p : Fin N) : slot p ⊆ slotBox N := by
  rintro _ ⟨z, hz, rfl⟩
  exact strand_mem_slotBox _ p hz

/-- A point lies in at most one slot. -/
theorem slot_unique {p q : Fin N} {r : V} (hp : r ∈ slot p) (hq : r ∈ slot q) : p = q := by
  obtain ⟨z, -, rfl⟩ := hp
  obtain ⟨z', -, e⟩ := hq
  exact ((BraidWord.strand_injective _ e).1).symm

end SlabTangle

namespace SlabMap

variable [T2Space S]

/-- The points of an image are the images of the points of the tangle. -/
theorem IsImage.mem_image_iff {F : SlabMap o x h} {γ : SlabTangle n h}
    {L : SurfaceStringLink I x} (hL : F.IsImage γ L) {y : S × unitInterval} :
    y ∈ L.toProperLink.image ↔ ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, F.toFun (γ.toFun i t) = y := by
  constructor
  · rintro (hy | hy)
    · exact (mem_iUnion.1 hy).choose.elim0
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hy
      exact ⟨i, t, ht, (hL i t ht).symm⟩
  · rintro ⟨i, t, ht, rfl⟩
    exact Or.inr (mem_iUnion.2 ⟨i, t, ht, hL i t ht⟩)

/-- A point of an image that comes from the slab comes from that point of the tangle. -/
theorem IsImage.eq_of_apply_eq {F : SlabMap o x h} {γ : SlabTangle n h}
    {L : SurfaceStringLink I x} (hL : F.IsImage γ L) {i : Fin n} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {q : V} (hq : q ∈ slabDomain n h)
    (he : F.toFun (γ.toFun i t) = F.toFun q) : γ.toFun i t = q := by
  refine F.isPositiveEmbeddingOn.injOn (γ.mem_slabDomain i ?_) hq he
  by_contra hne
  refine ((surfaceCylinderModel I).isBoundaryPoint_iff_not_isInteriorPoint _).1
    ((L.toProperLink.isProperLinkFamily.arc_boundary i t ht).2 ?_)
    (((hL i t ht).trans he).symm ▸ F.isInteriorPoint_apply hq)
  simp only [mem_Ioo, not_and_or, not_lt] at hne
  exact hne.imp (fun a => le_antisymm a ht.1) fun a => le_antisymm ht.2 a

open SlabTangle in
/-- A box move whose strands are made by surgery on an admissible tame clasper of A-degree at
least `k` in the box acts on images as an `A_k`-move. -/
theorem isAkEquivalent_of_isInserted {F : SlabMap o x h} {γ γ' : SlabTangle n h}
    {L L' : SurfaceStringLink I x} (hL : F.IsImage γ L) (hL' : F.IsImage γ' L')
    {obst : Finset (Fin N)} {X : Fin N → Set V} {e : V → V}
    (hins : IsInserted e obst X γ γ') {G : GraphClasper (standardOrientation 3)} {φ : V → V}
    (hadm : G.IsAdmissible) (hreg : G.region ⊆ interior (slotBox N) \ ⋃ p ∈ obst, slot p)
    (hfor : G.IsFor (⋃ p ∉ obst, slot p)) (hφ : G.IsTamingMap φ)
    (hX : ∀ p ∉ obst, φ '' slot p = X p) {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ G.aDegree) :
    L.toProperLink.IsAkEquivalent o k L'.toProperLink := by
  obtain ⟨hpos, hslab, hlines, hγ, hγ', hout⟩ := hins
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact .rel _ _ (Or.inr (ProperLink.isIsotopic_of_eqOn (fun i => i.elim0)
      fun i => isEmptyElim i))
  have hinj := hpos.1.injective
  set U : Set V := e ⁻¹' slabDomain n h
  have hU : IsOpen U := (isOpen_slabDomain n h).preimage hpos.1.continuous
  have hboxU : ∀ r ∈ slotBox N, r ∉ ⋃ p ∈ obst, slot p → r ∈ U := fun r hr hno =>
    ⟨hslab r hr, fun hm => hno <| by
      obtain ⟨r', hr', e'⟩ := hlines.le ⟨hm, mem_image_of_mem e hr⟩
      exact hinj e' ▸ hr'⟩
  have hGU : G.region ⊆ U := fun r hr =>
    hboxU r (interior_subset (hreg hr).1) (hreg hr).2
  have hSU : (⋃ p ∉ obst, slot p) ⊆ U := fun r hr => by
    obtain ⟨p, hp, hrp⟩ := mem_iUnion₂.1 hr
    refine hboxU r (slot_subset_slotBox p hrp) fun hm => ?_
    obtain ⟨q, hq, hrq⟩ := mem_iUnion₂.1 hm
    exact hp (slot_unique hrp hrq ▸ hq)
  have he : Clasper.IsPositiveEmbeddingOn (standardOrientation 3) U e := by
    obtain ⟨he₁, he₂, hd, he₃⟩ := hpos
    exact ⟨he₁.comp hU.isOpenEmbedding_subtypeVal, he₂.contMDiffOn, hd, fun p _ => he₃ p⟩
  have hg : IsOpenPush (standardOrientation 3) o U (F.toFun ∘ e) :=
    (F.isOpenPush.isPositiveEmbeddingOn_comp hU he fun _ hr => hr).isOpenPush hU
  obtain ⟨ψ, hψ, hψg, hψout⟩ := hφ.exists_transport hg hGU
  -- off the box the images are fixed
  have hfix : ∀ (δ : SlabTangle n h) (M : SurfaceStringLink I x), F.IsImage δ M → ∀ i,
      ∀ t ∈ Icc (0 : ℝ) 1, δ.toFun i t ∉ e '' slotBox N →
        ψ (F.toFun (δ.toFun i t)) = F.toFun (δ.toFun i t) := by
    intro δ M hM i t ht hnb
    refine hψout _ ?_
    rintro ⟨r, hr, hre⟩
    exact hnb ⟨r, interior_subset (hreg hr).1, (hM.eq_of_apply_eq ht (hGU hr) hre.symm).symm⟩
  have hfor' : (G.transport hg hGU).IsFor L.toProperLink.image := by
    refine ((G.isFor_transport hg hGU hSU).1 hfor).congr ?_
    rw [G.transport_region hg hGU]
    ext y
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, hy⟩
      obtain ⟨p, hp, hrp⟩ := mem_iUnion₂.1 hr
      obtain ⟨i, t, ht, hit⟩ := mem_iUnion.1
        (hγ.ge (mem_image_of_mem e hr)).1
      exact ⟨hL.mem_image_iff.2 ⟨i, t, ht, congrArg F.toFun hit⟩, hy⟩
    · rintro ⟨hy, r, hr, rfl⟩
      refine ⟨?_, mem_image_of_mem _ hr⟩
      obtain ⟨i, t, ht, hit⟩ := hL.mem_image_iff.1 hy
      obtain ⟨r', hr', e'⟩ := hγ.le
        ⟨mem_iUnion.2 ⟨i, t, ht, hL.eq_of_apply_eq ht (hGU hr) hit⟩,
          mem_image_of_mem e (interior_subset (hreg hr).1)⟩
      exact mem_image_of_mem _ (hinj e' ▸ hr')
  obtain ⟨L'', hc, ha⟩ := hψ.exists_link_eq_comp L.toProperLink hfor'
  have hends : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), L''.arc i t = L.toProperLink.arc i t := by
    intro i t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    rw [ha]
    refine hψout _ ?_
    rintro ⟨r, hr, hre⟩
    exact ((surfaceCylinderModel I).isBoundaryPoint_iff_not_isInteriorPoint _).1
      ((L.toProperLink.isProperLinkFamily.arc_boundary i t htI).2 ht)
      (hre ▸ F.isInteriorPoint_apply (hGU hr))
  have himage : L''.image = L'.toProperLink.image := by
    ext y
    constructor
    · rintro (hy | hy)
      · exact (mem_iUnion.1 hy).choose.elim0
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hy
      rw [hL'.mem_image_iff, ha, hL i t ht]
      by_cases hb : γ.toFun i t ∈ e '' slotBox N
      · obtain ⟨r, hr, hre⟩ := hγ.le ⟨mem_iUnion.2 ⟨i, t, ht, rfl⟩, hb⟩
        obtain ⟨p, hp, hrp⟩ := mem_iUnion₂.1 hr
        have hm : φ r ∈ X p := hX p hp ▸ mem_image_of_mem φ hrp
        obtain ⟨j, s, hs, hjs⟩ := mem_iUnion.1
          (hγ'.ge (mem_image_of_mem e (mem_iUnion₂.2 ⟨p, hp, hm⟩))).1
        refine ⟨j, s, hs, ?_⟩
        rw [hjs, ← hre]
        exact (hψg r (hSU hr)).symm
      · obtain ⟨s, hs, hse⟩ := ((hout i).le ⟨mem_image_of_mem _ ht, hb⟩).1
        exact ⟨i, s, hs, by rw [hse, hfix γ L hL i t ht hb]⟩
    · rw [hL'.mem_image_iff]
      rintro ⟨i, t, ht, rfl⟩
      refine Or.inr (mem_iUnion.2 ?_)
      by_cases hb : γ'.toFun i t ∈ e '' slotBox N
      · obtain ⟨r', hr', hre⟩ := hγ'.le ⟨mem_iUnion.2 ⟨i, t, ht, rfl⟩, hb⟩
        obtain ⟨p, hp, hrp⟩ := mem_iUnion₂.1 hr'
        obtain ⟨r, hr, rfl⟩ := (hX p hp).ge hrp
        have hrS : r ∈ ⋃ q ∉ obst, slot q := mem_iUnion₂.2 ⟨p, hp, hr⟩
        obtain ⟨j, s, hs, hjs⟩ := mem_iUnion.1 (hγ.ge (mem_image_of_mem e hrS)).1
        refine ⟨j, s, hs, ?_⟩
        rw [ha, hL j s hs, hjs, ← hre]
        exact hψg r (hSU hrS)
      · obtain ⟨s, hs, hse⟩ := ((hout i).ge ⟨mem_image_of_mem _ ht, hb⟩).1
        refine ⟨i, s, hs, ?_⟩
        rw [ha, hL i s hs, hfix γ L hL i s hs (hse ▸ hb), hse]
  have hiso : L''.IsIsotopic L'.toProperLink := ProperLink.isIsotopic_of_image_eq himage
    (fun i => ((hends i 0 (by simp)).trans (L.arc_zero i)).trans (L'.arc_zero i).symm)
    fun i => ((hends i 1 (by simp)).trans (L.arc_one i)).trans (L'.arc_one i).symm
  have hres : (G.transport hg hGU).IsSurgeryResult L.toProperLink L'.toProperLink :=
    ⟨hfor', ψ, hψ, L'', hc, fun i t _ => ha i t, hiso⟩
  let i₀ : Fin n := Classical.arbitrary _
  exact .rel _ _ (Or.inl (hres.isAkMove_of_le (G := G.transport hg hGU) hadm hk hle
    ((L.toProperLink.isProperLinkFamily.arc_boundary i₀ 0 (by simp)).2 (Or.inl rfl))))

end SlabMap

end Canon

end
