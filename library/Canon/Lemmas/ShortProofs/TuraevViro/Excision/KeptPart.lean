/-
The kept part of a replacement from the vertices that the two surfaces share.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.PartSwap

/-!
# The kept part of a replacement

The two surfaces of a replacement share the simplices that have the same place in the union.
Their triangles off the replaced parts are among these, so they form a kept part as soon as
shared triangles are positive together.

## Main definitions

* `TuraevViro.Excision.keptComplex`: the simplices on common vertices that lie in both surfaces.
* `TuraevViro.Excision.imageUnion`: the union of the images of two complexes.

## Main results

* `TuraevViro.Excision.exists_keptVertices`: the common vertices.
* `TuraevViro.Excision.IsReplacement.isKeptPart`: **the kept part.**
-/

noncomputable section

namespace TuraevViro.Excision

open PreAbstractSimplicialComplex RelativeComplex

variable {n₁ n₂ nS nS' nR mW mM : ℕ}

/-- The simplices on the common vertices that lie in both surfaces. -/
def keptComplex (A : PreAbstractSimplicialComplex (Fin n₁))
    (B : PreAbstractSimplicialComplex (Fin n₂)) (iR : Fin nR → Fin n₁) (iR' : Fin nR → Fin n₂) :
    PreAbstractSimplicialComplex (Fin nR) where
  faces := {s | s.image iR ∈ A.faces ∧ s.image iR' ∈ B.faces}
  isRelLowerSet_faces := fun _ hs => ⟨Finset.image_nonempty.1 (A.isRelLowerSet_faces hs.1).1,
    fun _ hts ht =>
      ⟨(A.isRelLowerSet_faces hs.1).2 (Finset.image_subset_image hts) (ht.image _),
        (B.isRelLowerSet_faces hs.2).2 (Finset.image_subset_image hts) (ht.image _)⟩⟩

/-- The union of the images of two complexes. -/
def imageUnion (A : PreAbstractSimplicialComplex (Fin n₁))
    (B : PreAbstractSimplicialComplex (Fin n₂)) (f : Fin n₁ → Fin mM) (g : Fin n₂ → Fin mM) :
    PreAbstractSimplicialComplex (Fin mM) where
  faces := {s | (∃ t ∈ A.faces, t.image f = s) ∨ ∃ t ∈ B.faces, t.image g = s}
  isRelLowerSet_faces := fun s hs => by
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · refine ⟨(A.isRelLowerSet_faces ht).1.image f, fun u hu hne => ?_⟩
      obtain ⟨u, hut, rfl⟩ := Finset.subset_image_iff.1 hu
      exact Or.inl ⟨u, (A.isRelLowerSet_faces ht).2 hut (Finset.image_nonempty.1 hne), rfl⟩
    · refine ⟨(B.isRelLowerSet_faces ht).1.image g, fun u hu hne => ?_⟩
      obtain ⟨u, hut, rfl⟩ := Finset.subset_image_iff.1 hu
      exact Or.inr ⟨u, (B.isRelLowerSet_faces ht).2 hut (Finset.image_nonempty.1 hne), rfl⟩

/-- **The common vertices** of two increasing maps. -/
theorem exists_keptVertices {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM} (hq : StrictMono q)
    (hq' : StrictMono q') : ∃ (nR : ℕ) (iR : Fin nR → Fin n₁) (iR' : Fin nR → Fin n₂),
      StrictMono iR ∧ StrictMono iR' ∧ (∀ x, q (iR x) = q' (iR' x)) ∧
        ∀ x y, q x = q' y → ∃ z, iR z = x ∧ iR' z = y := by
  classical
  let s : Finset (Fin n₁) := Finset.univ.filter fun x => ∃ y, q' y = q x
  let i := s.orderEmbOfFin rfl
  have hi : ∀ z, ∃ y, q' y = q (i z) := fun z =>
    (Finset.mem_filter.1 (s.orderEmbOfFin_mem rfl z)).2
  choose i' hi' using hi
  refine ⟨_, i, i', i.strictMono, fun a b hab => hq'.lt_iff_lt.1 ?_, fun x => (hi' x).symm,
    fun x y hxy => ?_⟩
  · rw [hi', hi']
    exact hq (i.strictMono hab)
  · have hx : x ∈ (s : Set (Fin n₁)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hxy.symm⟩
    rw [← Finset.range_orderEmbOfFin s rfl] at hx
    obtain ⟨z, rfl⟩ := hx
    exact ⟨z, rfl, hq'.injective ((hi' z).trans hxy)⟩

variable {ι ι' : Type} {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)}
  {v₁ : ι → Fin n₁} {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)}
  {v₂ : ι → Fin n₂} {KS : PreAbstractSimplicialComplex (Fin nS)} {PS : Set (Fin 3 → Fin nS)}
  {vS : ι' → Fin nS} {KS' : PreAbstractSimplicialComplex (Fin nS')}
  {PS' : Set (Fin 3 → Fin nS')} {vS' : ι' → Fin nS'}
  {T : DiscClosure K₁ P₁ v₁} {T' : DiscClosure K₂ P₂ v₂}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {QW : Set (Fin 4 → Fin mW)}
  {M : PreAbstractSimplicialComplex (Fin mM)}
  {W : RelativeComplex S S' LW QW} {e : Fin nS → Fin n₁} {e' : Fin nS' → Fin n₂}
  {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM} {g : Fin mW → Fin mM}
  {iR : Fin nR → Fin n₁} {iR' : Fin nR → Fin n₂}

/-- A triangle has three vertices. -/
theorem card_ordTriangle {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (t : K.OrdTriangle) :
    ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)).card = 3 :=
  Finset.card_eq_three.2
    ⟨_, _, _, t.2.1.ne, (t.2.1.trans t.2.2.1).ne, t.2.2.1.ne, rfl⟩

/-- No triangle of the first surface in the part has the place of a simplex of the second one. -/
theorem IsReplacement.image_ne_of_part (h : IsReplacement W T T' M e e' q q' g)
    (t : KS.OrdTriangle) {s' : Finset (Fin n₂)} (hs' : s' ∈ K₂.faces) :
    s'.image q' ≠ (({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin nS)).image e).image q := by
  intro he
  set s : Finset (Fin nS) := {t.1.1, t.1.2.1, t.1.2.2} with hs
  have hg : (s.image e).image q = (s.image W.source).image g := by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => h.source_pushout.comp_eq x
  obtain ⟨u, hu, hus⟩ := h.target_pushout.common s' hs' _
    (h.source_pushout.image_right_mem s t.2.2.2) (he.trans hg)
  have hcom : s.image W.source = u.image W.target := by
    refine Finset.image_injective h.source_pushout.strictMono_inr.injective ?_
    rw [← hg, ← he, ← hus, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => h.target_pushout.comp_eq x
  obtain ⟨j, d, -, hsub⟩ := W.common_faces s t.2.2.2 u hu hcom
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [hs, card_ordTriangle] at this
  omega

/-- **The kept part:** the simplices on the common vertices in both surfaces, when the shared
triangles are positive together. -/
theorem IsReplacement.isKeptPart (h : IsReplacement W T T' M e e' q q' g) (hiR : StrictMono iR)
    (hiR' : StrictMono iR') (hcomp : ∀ x, q (iR x) = q' (iR' x))
    (hcover : ∀ x y, q x = q' y → ∃ z, iR z = x ∧ iR' z = y)
    (hor : ∀ a b c a' b' c', q a = q' a' → q b = q' b' → q c = q' c' → {a, b, c} ∈ K₁.faces →
      {a', b', c'} ∈ K₂.faces → (![a, b, c] ∈ P₁ ↔ ![a', b', c'] ∈ P₂)) :
    IsKeptPart h (keptComplex K₁ K₂ iR iR') iR iR' := by
  classical
  have hqq : ∀ s : Finset (Fin nR), (s.image iR).image q = (s.image iR').image q' := fun s => by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => hcomp x
  have hlift : ∀ (s : Finset (Fin n₁)) (s' : Finset (Fin n₂)), s.image q = s'.image q' →
      ∃ u : Finset (Fin nR), u.image iR = s ∧ u.image iR' = s' := by
    intro s s' he
    refine ⟨Finset.univ.filter fun z => iR z ∈ s, ?_, ?_⟩ <;> ext x <;>
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    · refine ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ hz, fun hx => ?_⟩
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he.subset (Finset.mem_image_of_mem q hx))
      obtain ⟨z, rfl, -⟩ := hcover x y hy.symm
      exact ⟨z, hx, rfl⟩
    · refine ⟨fun ⟨z, hz, hzx⟩ => ?_, fun hx => ?_⟩
      · obtain ⟨y, hy, hyz⟩ := Finset.mem_image.1 (he.subset (Finset.mem_image_of_mem q hz))
        rwa [← hzx, ← h.target_pushout.strictMono_inl.injective (hyz.trans (hcomp z))]
      · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (he.symm.subset (Finset.mem_image_of_mem q' hx))
        obtain ⟨z, rfl, rfl⟩ := hcover y x hyx
        exact ⟨z, hy, rfl⟩
  refine ⟨hiR, hiR', fun s hs => hs.1, fun s hs => hs.2, hcomp, ?_, ?_,
    fun t => hor _ _ _ _ _ _ (hcomp _) (hcomp _) (hcomp _) ?_ ?_⟩
  · refine ⟨Function.Injective.sumElim (mapTriangle_injective _ _ _) (mapTriangle_injective _ _ _)
      fun t u hne => ?_, fun x => ?_⟩
    · refine h.image_ne_of_part u t.2.2.2.2 ((hqq _).symm.trans ?_)
      have hv := congrArg (fun y : OrdTriangle K₁ => ({y.1.1, y.1.2.1, y.1.2.2} : Finset _)) hne
      simp only [mapTriangle] at hv
      exact congrArg (Finset.image q) (by simpa using hv)
    · rcases (h.target_pushout.faces_iff _).1 (h.source_pushout.image_inl_mem _ x.2.2.2) with
        ⟨s', hs', he⟩ | ⟨s, hs, he⟩
      · obtain ⟨u, hu, hu'⟩ := hlift _ _ he.symm
        obtain ⟨t, ht⟩ := exists_mapTriangle_eq (A := keptComplex K₁ K₂ iR iR') iR hiR
          (fun s hs => hs.1) x (s := u) ⟨hu ▸ x.2.2.2, hu' ▸ hs'⟩ hu
        exact ⟨Sum.inl t, ht⟩
      · obtain ⟨u, hu, hux⟩ := h.source_pushout.common _ x.2.2.2 s hs he.symm
        obtain ⟨t, ht⟩ := exists_mapTriangle_eq e h.source_pushout.strictMono_left
          h.source_pushout.image_left_mem x hu hux
        exact ⟨Sum.inr t, ht⟩
  · refine ⟨Function.Injective.sumElim (mapTriangle_injective _ _ _) (mapTriangle_injective _ _ _)
      fun t u hne => ?_, fun x => ?_⟩
    · have hv := congrArg (fun y : OrdTriangle K₂ => ({y.1.1, y.1.2.1, y.1.2.2} : Finset _)) hne
      simp only [mapTriangle] at hv
      set su : Finset (Fin nS') := {u.1.1, u.1.2.1, u.1.2.2} with hsu
      have hv' : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin nR)).image iR' = su.image e' := by
        simpa [hsu] using hv
      have hg : (({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin nR)).image iR).image q =
          (su.image W.target).image g := by
        rw [hqq, hv', Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun x _ => h.target_pushout.comp_eq x
      obtain ⟨w, hw, hws⟩ := h.source_pushout.common _ t.2.2.2.1 _
        (h.target_pushout.image_right_mem su u.2.2.2) hg
      have hcom : w.image W.source = su.image W.target := by
        refine Finset.image_injective h.source_pushout.strictMono_inr.injective ?_
        rw [← hg, ← hws, Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun x _ => (h.source_pushout.comp_eq x).symm
      obtain ⟨j, d, -, hsub⟩ := W.common_faces w hw su u.2.2.2 hcom
      have h₂ := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [← Finset.card_image_of_injective w h.source_pushout.strictMono_right.injective, hcom,
        Finset.card_image_of_injective su h.target_pushout.strictMono_right.injective, hsu,
        card_ordTriangle] at h₂
      omega
    · rcases (h.source_pushout.faces_iff _).1 (h.target_pushout.image_inl_mem _ x.2.2.2) with
        ⟨s, hs, he⟩ | ⟨s, hs, he⟩
      · obtain ⟨u, hu, hu'⟩ := hlift _ _ he
        obtain ⟨t, ht⟩ := exists_mapTriangle_eq (A := keptComplex K₁ K₂ iR iR') iR' hiR'
          (fun s hs => hs.2) x (s := u) ⟨hu ▸ hs, hu' ▸ x.2.2.2⟩ hu'
        exact ⟨Sum.inl t, ht⟩
      · obtain ⟨u, hu, hux⟩ := h.target_pushout.common _ x.2.2.2 s hs he.symm
        obtain ⟨t, ht⟩ := exists_mapTriangle_eq e' h.target_pushout.strictMono_left
          h.target_pushout.image_left_mem x hu hux
        exact ⟨Sum.inr t, ht⟩
  · simpa using t.2.2.2.1
  · simpa using t.2.2.2.2

end TuraevViro.Excision
