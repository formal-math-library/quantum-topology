/-
A banded surface stays banded when a part of its part is replaced.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.KeptPart
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.ReplacedClosure
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandReplacement
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedGlue

/-!
# Bands and replaced parts

Let a banded surface be given and let a complex inside its part be swapped for another one.  The
simplices of the new surface at the places of the old part or of the swap form a part with the
same rims, and the new surface is banded over it, unless a new simplex joins the two rims.

## Main definitions

* `TuraevViro.Excision.replacedPart`: the part of the new surface.

## Main results

* `TuraevViro.Excision.IsPartSwap.swap_parts`: the swap inside the parts.
* `TuraevViro.Excision.IsPartSwap.exists_isBanded`: **the new surface is banded.**
-/

open PreAbstractSimplicialComplex Function
open TuraevViro.Surfaces

noncomputable section

namespace TuraevViro.Excision

variable {nS nS' n₁ n₂ mW mM N : ℕ} {J : Type}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {KS' : PreAbstractSimplicialComplex (Fin nS')}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {K₂ : PreAbstractSimplicialComplex (Fin n₂)}
  {K₀ : PreAbstractSimplicialComplex (Fin n₁)}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {M : PreAbstractSimplicialComplex (Fin mM)}
  {PS : Set (Fin 3 → Fin nS)} {PS' : Set (Fin 3 → Fin nS')} {P₁ : Set (Fin 3 → Fin n₁)}
  {P₀ : Set (Fin 3 → Fin n₁)} {P₂ : Set (Fin 3 → Fin n₂)} {e : Fin nS → Fin n₁}
  {e' : Fin nS' → Fin n₂} {src : Fin nS → Fin mW} {tgt : Fin nS' → Fin mW}
  {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM} {g : Fin mW → Fin mM}
  {gA gR : Fin N → Fin n₁} {col : Fin N → J} {nxt : Equiv.Perm (Fin N)}

/-- The simplices of the second surface at places of the part `K₀` or of `LW`. -/
def replacedPart (K₂ : PreAbstractSimplicialComplex (Fin n₂))
    (K₀ : PreAbstractSimplicialComplex (Fin n₁)) (LW : PreAbstractSimplicialComplex (Fin mW))
    (q : Fin n₁ → Fin mM) (q' : Fin n₂ → Fin mM) (g : Fin mW → Fin mM) :
    PreAbstractSimplicialComplex (Fin n₂) where
  faces := {s | s ∈ K₂.faces ∧ s.image q' ∈ (imageUnion K₀ LW q g).faces}
  isRelLowerSet_faces := fun _ hs => ⟨(K₂.isRelLowerSet_faces hs.1).1, fun _ hts ht =>
    ⟨(K₂.isRelLowerSet_faces hs.1).2 hts ht,
      ((imageUnion K₀ LW q g).isRelLowerSet_faces hs.2).2 (Finset.image_subset_image hts)
        (ht.image _)⟩⟩

namespace IsPartSwap

variable (h : IsPartSwap KS PS KS' PS' K₁ P₁ K₂ P₂ LW M e e' src tgt q q' g)
include h

/-- The places of the new part are those of the old one and of the swap. -/
theorem part_iff (hin : ∀ s ∈ KS.faces, s.image e ∈ K₀.faces) {s : Finset (Fin n₁)}
    (hs : s ∈ K₁.faces) {s' : Finset (Fin n₂)} (hs' : s' ∈ K₂.faces)
    (he : s.image q = s'.image q') :
    s ∈ K₀.faces ↔ s' ∈ (replacedPart K₂ K₀ LW q q' g).faces := by
  refine ⟨fun h₀ => ⟨hs', Or.inl ⟨s, h₀, he⟩⟩, fun ⟨_, h₀⟩ => ?_⟩
  rcases h₀ with ⟨t, ht, hts⟩ | ⟨w, hw, hws⟩
  · rwa [Finset.image_injective h.left.strictMono_inl.injective (he.trans hts.symm)]
  · obtain ⟨u, hu, hus⟩ := h.left.common s hs w hw (he.trans hws.symm)
    exact hus ▸ hin u hu

/-- A simplex outside the part has its place in the second surface, outside the new part. -/
theorem exists_band (hin : ∀ s ∈ KS.faces, s.image e ∈ K₀.faces) {s : Finset (Fin n₁)}
    (hs : s ∈ K₁.faces) (hout : s ∉ K₀.faces) :
    ∃ s' ∈ K₂.faces, s' ∉ (replacedPart K₂ K₀ LW q q' g).faces ∧ s'.image q' = s.image q := by
  obtain ⟨s', hs', -, he⟩ :=
    h.left.exists_outside h.right hs fun u hu hus => hout (hus ▸ hin u hu)
  exact ⟨s', hs', fun hp => hout ((h.part_iff hin hs hs' he.symm).2 hp), he⟩

/-- A simplex of the second surface outside the new part has its place outside the part. -/
theorem exists_band_symm {s' : Finset (Fin n₂)} (hs' : s' ∈ K₂.faces)
    (hout : s' ∉ (replacedPart K₂ K₀ LW q q' g).faces) :
    ∃ s ∈ K₁.faces, s ∉ K₀.faces ∧ s.image q = s'.image q' := by
  rcases (h.left.faces_iff _).1 (h.right.image_inl_mem _ hs') with ⟨s, hs, he⟩ | ⟨w, hw, he⟩
  · exact ⟨s, hs, fun h₀ => hout ⟨hs', Or.inl ⟨s, h₀, he⟩⟩, he⟩
  · exact absurd ⟨hs', Or.inr ⟨w, hw, he⟩⟩ hout

/-- Triangles at one place are positive together. -/
theorem positive_iff {a b c : Fin n₁} {a' b' c' : Fin n₂} (ha : q a = q' a') (hb : q b = q' b')
    (hc : q c = q' c') (hf : ({a, b, c} : Finset _) ∈ K₁.faces)
    (hf' : ({a', b', c'} : Finset _) ∈ K₂.faces) : ![a, b, c] ∈ P₁ ↔ ![a', b', c'] ∈ P₂ := by
  by_cases hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · refine h.outside a b c a' b' c' ha hb hc hf fun u hu he => ?_
    have hcard : u.card = 3 := by
      rw [← Finset.card_image_of_injective u h.left.strictMono_left.injective, he]
      exact Finset.card_eq_three.2 ⟨a, b, c, hdist.1, hdist.2.1, hdist.2.2, rfl⟩
    have hg : (u.image src).image g = ({a', b', c'} : Finset _).image q' := by
      rw [image_triple, ← ha, ← hb, ← hc, ← image_triple, ← he, Finset.image_image,
        Finset.image_image]
      exact Finset.image_congr fun x _ => (h.left.comp_eq x).symm
    obtain ⟨u', hu', he'⟩ :=
      h.right.common _ hf' _ (h.left.image_right_mem u hu) hg.symm
    obtain ⟨d, -, hsub⟩ := h.seam u hu u' hu' (Finset.image_injective
      h.left.strictMono_inr.injective (by
        rw [hg, ← he', Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun x _ => h.right.comp_eq x))
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  · refine iff_of_false (fun hp => hdist ?_) (fun hp => hdist ?_)
    · obtain ⟨h₁, h₂, h₃, -⟩ := h.order_left.triangle _ _ _ hp
      exact ⟨h₁, h₂, h₃⟩
    · obtain ⟨h₁, h₂, h₃, -⟩ := h.order_right.triangle _ _ _ hp
      exact ⟨fun e => h₁ (h.right.strictMono_inl.injective (by rw [← ha, ← hb, e])),
        fun e => h₂ (h.right.strictMono_inl.injective (by rw [← ha, ← hc, e])),
        fun e => h₃ (h.right.strictMono_inl.injective (by rw [← hb, ← hc, e]))⟩

variable (hb : IsBanded K₁ P₁ K₀ P₀ gA gR col nxt) (hin : ∀ s ∈ KS.faces, s.image e ∈ K₀.faces)
include hb hin

/-- **The swap inside the parts.** -/
theorem swap_parts : IsPartSwap KS PS KS' PS' K₀ P₀ (replacedPart K₂ K₀ LW q q' g)
    (partOrientation P₂ (replacedPart K₂ K₀ LW q q' g)) LW (imageUnion K₀ LW q g) e e' src tgt
    q q' g := by
  classical
  have hall : ∀ x, ({x} : Finset (Fin n₁)) ∈ K₀.faces := fun x => by
    rcases hb.split _ (h.left.singleton_mem_left x) with hx | ⟨j, hj⟩
    · exact hx
    · obtain ⟨u, -, rfl | rfl⟩ := hj x (Finset.mem_singleton_self x)
      · exact (K₀.isRelLowerSet_faces (hb.edge u)).2 (by simp) (Finset.singleton_nonempty _)
      · obtain ⟨d, -, hd⟩ := hb.free_next u
        refine (K₀.isRelLowerSet_faces d.2.2).2 ?_ (Finset.singleton_nonempty _)
        simp [hd]
  have hM : ∀ s ∈ (imageUnion K₀ LW q g).faces, s ∈ M.faces := by
    rintro s (⟨t, ht, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact h.left.image_inl_mem t (hb.le t ht)
    · exact h.left.image_inr_mem w hw
  have hsingle : ∀ x, ({x} : Finset (Fin mM)) ∈ (imageUnion K₀ LW q g).faces := fun x => by
    rcases (h.left.faces_iff _).1 (h.left.singleton_mem x) with ⟨t, ht, htx⟩ | ⟨w, hw, hwx⟩
    · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (htx.ge (Finset.mem_singleton_self x))
      exact Or.inl ⟨{y}, hall y, by simp [hy]⟩
    · exact Or.inr ⟨w, hw, hwx⟩
  refine
    { left := ⟨h.left.strictMono_left, h.left.strictMono_right, h.left.strictMono_inl,
        h.left.strictMono_inr, hin, h.left.image_right_mem, h.left.comp_eq, fun _ => Iff.rfl,
        fun t ht => h.left.common t (hb.le t ht), hall, h.left.singleton_mem_right, hsingle⟩
      right := ⟨h.right.strictMono_left, h.right.strictMono_right, h.right.strictMono_inl,
        h.right.strictMono_inr, fun u hu => ⟨h.right.image_left_mem u hu,
          Or.inr ⟨_, h.right.image_right_mem u hu, ?_⟩⟩, h.right.image_right_mem, h.right.comp_eq,
        fun s => ⟨fun hs => ?_, ?_⟩, fun t ht => h.right.common t ht.1,
        fun x => ⟨h.right.singleton_mem_left x, ?_⟩, h.right.singleton_mem_right, hsingle⟩
      order_left := ⟨hb.coherent₀.rotate, hb.coherent₀.triangle, hb.coherent₀.positive,
        hb.coherent₀.asymm⟩
      order_right := ⟨fun a b c hp => ⟨h.order_right.rotate a b c hp.1, ?_⟩,
        fun a b c hp => ?_, fun a b c hab hac hbc hf => ?_,
        fun a b c hp hq => h.order_right.asymm a b c hp.1 hq.1⟩
      part_left := h.part_left
      part_right := h.part_right
      map_left := fun a b c hp => (hb.orientation_iff _ _ _).2 ⟨h.map_left a b c hp, ?_⟩
      map_right := fun a b c hp => ⟨h.map_right a b c hp, ?_⟩
      outside := fun a b c a' b' c' ha hb' hc hf hout => ?_
      rim_left := h.rim_left
      rim_right := h.rim_right
      seam := h.seam }
  · rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => (h.right.comp_eq x).symm
  · rcases (h.right.faces_iff s).1 (hM s hs) with ⟨t, ht, rfl⟩ | hw
    · exact Or.inl ⟨t, ⟨ht, hs⟩, rfl⟩
    · exact Or.inr hw
  · rintro (⟨t, ht, rfl⟩ | hw)
    · exact ht.2
    · exact Or.inr hw
  · rw [Finset.image_singleton]
    exact hsingle _
  · show ({b, c, a} : Finset _) ∈ _
    convert hp.2 using 1
    ext
    simp only [Finset.mem_insert, Finset.mem_singleton]
    show _ ↔ _ = a ∨ _ = b ∨ _ = c
    tauto
  · obtain ⟨h₁, h₂, h₃, -⟩ := h.order_right.triangle _ _ _ hp.1
    exact ⟨h₁, h₂, h₃, hp.2⟩
  · refine (h.order_right.positive a b c hab hac hbc hf.1).imp (fun hp => ⟨hp, hf⟩)
      fun hp => ⟨hp, ?_⟩
    show ({a, c, b} : Finset _) ∈ _
    rwa [Finset.pair_comm c b]
  · rw [← image_triple]
    exact hin _ (h.part_left.triangle _ _ _ hp).2.2.2
  · obtain ⟨-, -, -, hf⟩ := h.part_right.triangle _ _ _ hp
    refine ⟨(h.order_right.triangle _ _ _ (h.map_right a b c hp)).2.2.2,
      Or.inr ⟨_, h.right.image_right_mem _ hf, ?_⟩⟩
    rw [image_triple, image_triple]
    show _ = ({e' a, e' b, e' c} : Finset _).image q'
    rw [image_triple, h.right.comp_eq, h.right.comp_eq, h.right.comp_eq]
  · obtain ⟨s, hs, -, hse⟩ := h.left.exists_outside h.right (hb.le _ hf) hout
    obtain rfl : s = {a', b', c'} := Finset.image_injective h.right.strictMono_inl.injective
      (hse.trans (by rw [image_triple, image_triple, ha, hb', hc]))
    exact (hb.orientation_iff a b c).trans ((and_iff_left hf).trans
      ((h.outside a b c a' b' c' ha hb' hc (hb.le _ hf) hout).trans
        (and_iff_left ⟨hs, Or.inl ⟨_, hf, hse.symm⟩⟩).symm))

/-- **The new surface is banded over the new part, with the rims at the same places**, when no
new simplex joins the two rims. -/
theorem exists_isBanded
    (hjoin : ∀ u w x y, {x, y} ∈ KS'.faces → q' (e' x) = q (gA u) → q' (e' y) = q (gR w) →
      False) :
    ∃ gA' gR' : Fin N → Fin n₂,
      IsBanded K₂ P₂ (replacedPart K₂ K₀ LW q q' g)
        (partOrientation P₂ (replacedPart K₂ K₀ LW q q' g)) gA' gR' col nxt ∧
      IsBandedReplacement KS KS' e e' q q' K₁ P₁ K₀ gA gR K₂ P₂
        (replacedPart K₂ K₀ LW q q' g) gA' gR' := by
  classical
  have h₀ := h.swap_parts hb hin
  have hq := h.left.strictMono_inl.injective
  have hq' := h.right.strictMono_inl.injective
  -- the rims at their places in the second surface
  have hA : ∀ u, ∃ x, q' x = q (gA u) := fun u => by
    obtain ⟨d, hd, hd₁⟩ := hb.free_prev u
    obtain ⟨d', -, -, h2⟩ := h₀.exists_free hd
    exact ⟨d'.1.2, by rw [h2, hd₁]⟩
  have hR : ∀ u, ∃ x, q' x = q (gR u) := fun u => by
    obtain ⟨d, hd, hd₁⟩ := hb.free_next u
    obtain ⟨d', -, h1, -⟩ := h₀.exists_free hd
    exact ⟨d'.1.1, by rw [h1, hd₁]⟩
  choose gA' hA' using hA
  choose gR' hR' using hR
  have hband : ∀ {a b c : Fin n₁} {a' b' c' : Fin n₂}, q' a' = q a → q' b' = q b → q' c' = q c →
      ({a, b, c} : Finset _) ∈ K₁.faces → ({a, b, c} : Finset _) ∉ K₀.faces →
        ({a', b', c'} : Finset _) ∈ K₂.faces := fun {a b c a' b' c'} ha hb' hc hf hout => by
    obtain ⟨s, hs, -, hse⟩ := h.exists_band hin hf hout
    obtain rfl : s = {a', b', c'} := Finset.image_injective hq'
      (hse.trans (by rw [image_triple, image_triple, ha, hb', hc]))
    exact hs
  refine ⟨gA', gR', ⟨h.isCoherent hb.coherent, h₀.isCoherent hb.coherent₀, fun s hs => hs.1,
    fun a b c hp => hp.1, ?_, ?_, ?_, hb.col_nxt, hb.connected, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hin, h₀.right.image_left_mem, fun u => (hA' u).symm, fun u => (hR' u).symm,
      fun s hs s' hs' he => h.part_iff hin hs hs' he,
      fun a b c a' b' c' ha hb hc hf hf' => h.positive_iff ha hb hc hf hf'⟩⟩
  · intro u w huw
    have key : ∀ u, q' ((Fin.addCases gR' gA' : Fin (N + N) → Fin n₂) u) =
        q ((Fin.addCases gR gA : Fin (N + N) → Fin n₁) u) := fun u => by
      induction u using Fin.addCases with
      | left u => simp only [Fin.addCases_left, hR']
      | right u => simp only [Fin.addCases_right, hA']
    exact h.right.strictMono_inl.lt_iff_lt.1 (by
      rw [key, key]
      exact h.left.strictMono_inl (hb.strictMono huw))
  · intro s hs u w hu hw
    rcases hs.2 with ⟨t, ht, hts⟩ | ⟨t, ht, hts⟩
    · have hmem : ∀ {x : Fin n₁} {x' : Fin n₂}, x' ∈ s → q' x' = q x → x ∈ t :=
        fun {x x'} hx' he => by
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hts.ge (Finset.mem_image_of_mem q' hx'))
          rwa [hq (hyx.trans he)] at hy
      exact hb.apart t ht u w (hmem hu (hA' u)) (hmem hw (hR' w))
    · obtain ⟨v, hv, hvs⟩ := h.right.common s hs.1 t ht hts.symm
      obtain ⟨x, hx, hxu⟩ := Finset.mem_image.1 (hvs.ge hu)
      obtain ⟨y, hy, hyw⟩ := Finset.mem_image.1 (hvs.ge hw)
      exact hjoin u w x y ((KS'.isRelLowerSet_faces hv).2
        (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy)) (Finset.insert_nonempty _ _))
        (by rw [hxu, hA']) (by rw [hyw, hR'])
  · intro s hs
    refine or_iff_not_imp_left.2 fun hout => ?_
    obtain ⟨t, ht, htout, hts⟩ := h.exists_band_symm hs hout
    obtain ⟨j, hj⟩ := (hb.split t ht).resolve_left htout
    refine ⟨j, fun x hx => ?_⟩
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hts.ge (Finset.mem_image_of_mem q' hx))
    obtain ⟨u, hu, hyu⟩ := hj y hy
    exact ⟨u, hu, hyu.imp (fun e₁ => hq' (by rw [hA', ← e₁, hyx]))
      fun e₁ => hq' (by rw [hR', ← e₁, hyx])⟩
  · intro u
    obtain ⟨d, hd, hd₁⟩ := hb.free_next u
    obtain ⟨d', hd', h1, h2⟩ := h₀.exists_free hd
    exact ⟨d', hd', Prod.ext (hq' (by rw [h1, hd₁, hR'])) (hq' (by rw [h2, hd₁, hR']))⟩
  · intro u
    obtain ⟨d, hd, hd₁⟩ := hb.free_prev u
    obtain ⟨d', -, h1, h2⟩ := h₀.exists_free hd
    have he₁ : d'.1.1 = gA' (nxt u) := hq' (by rw [h1, hd₁, hA'])
    have he₂ : d'.1.2 = gA' u := hq' (by rw [h2, hd₁, hA'])
    exact he₁ ▸ he₂ ▸ d'.2.2
  · intro u
    obtain ⟨h₁, h₂⟩ := hb.square u
    exact ⟨hband (hR' _) (hR' _) (hA' _) h₁
        fun ht => hb.apart _ ht (min u (nxt u)) u (by simp) (by simp),
      hband (hA' _) (hA' _) (hR' _) h₂
        fun ht => hb.apart _ ht u (max u (nxt u)) (by simp) (by simp)⟩
  · intro a b c hab hac hbc hf hout
    obtain ⟨t, ht, htout, hts⟩ := h.exists_band_symm hf hout
    have hcard : t.card = 3 := by
      rw [← Finset.card_image_of_injective t hq, hts, Finset.card_image_of_injective _ hq']
      exact Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
    obtain ⟨a₁, b₁, c₁, h12, h13, h23, rfl⟩ := Finset.card_eq_three.1 hcard
    obtain ⟨u, hu⟩ := hb.square_cases _ _ _ h12 h13 h23 ht htout
    refine ⟨u, hu.imp (fun e₁ => Finset.image_injective hq' ?_)
      fun e₁ => Finset.image_injective hq' ?_⟩
    all_goals rw [← hts, e₁, image_triple, image_triple, hR', hA']
    · rw [hR']
    · rw [hA']
  · intro d hd u
    obtain ⟨d₁, hd₁, h1, -⟩ := h.symm.exists_free hd
    exact ⟨fun e => (hb.free_off d₁ hd₁ u).1 (hq (by rw [h1, e, hA'])),
      fun e => (hb.free_off d₁ hd₁ u).2 (hq (by rw [h1, e, hR']))⟩

end IsPartSwap

end TuraevViro.Excision
