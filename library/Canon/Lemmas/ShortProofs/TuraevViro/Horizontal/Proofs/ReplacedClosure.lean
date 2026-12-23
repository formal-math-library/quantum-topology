/-
The closure of a surface in which a part has been replaced.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Replacement
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Coherence

/-!
# The closure of a surface with a part replaced

Two surface complexes lie in one complex, each the union, with one and the same complex, of a part
of itself; the two parts have the same rims there and share nothing else, and outside the parts
the triangles are positive together.  When the orderings of the first surface are coherent and it
is closed by discs, so is the second, with the same sides of the discs.

## Main definitions

* `TuraevViro.Excision.IsPartSwap`: the hypotheses.

## Main results

* `TuraevViro.Excision.IsPartSwap.symm`: they are symmetric in the two surfaces.
* `TuraevViro.Excision.IsPartSwap.isCoherent`: the orderings of the second surface are coherent.
* `TuraevViro.Excision.IsPartSwap.exists_discClosure`: its closure by discs.
-/

open PreAbstractSimplicialComplex Function
open TuraevViro.Surfaces

noncomputable section

namespace TuraevViro.Excision

variable {nS nS' n₁ n₂ mW mM : ℕ}
  {KS : PreAbstractSimplicialComplex (Fin nS)} {KS' : PreAbstractSimplicialComplex (Fin nS')}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {K₂ : PreAbstractSimplicialComplex (Fin n₂)}
  {LW : PreAbstractSimplicialComplex (Fin mW)} {M : PreAbstractSimplicialComplex (Fin mM)}
  {PS : Set (Fin 3 → Fin nS)} {PS' : Set (Fin 3 → Fin nS')} {P₁ : Set (Fin 3 → Fin n₁)}
  {P₂ : Set (Fin 3 → Fin n₂)} {e : Fin nS → Fin n₁} {e' : Fin nS' → Fin n₂}
  {src : Fin nS → Fin mW} {tgt : Fin nS' → Fin mW} {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM}
  {g : Fin mW → Fin mM}

/-- The surface complexes `K₁` and `K₂` lie in `M`, which is the union of `LW` with either of
them along its part `KS`, resp. `KS'`.  The two parts are oriented coherently and have the same
rims in `LW`, outside which they share nothing; outside the parts the triangles of `K₁` and `K₂`
at the same place are positive together. -/
structure IsPartSwap (KS : PreAbstractSimplicialComplex (Fin nS)) (PS : Set (Fin 3 → Fin nS))
    (KS' : PreAbstractSimplicialComplex (Fin nS')) (PS' : Set (Fin 3 → Fin nS'))
    (K₁ : PreAbstractSimplicialComplex (Fin n₁)) (P₁ : Set (Fin 3 → Fin n₁))
    (K₂ : PreAbstractSimplicialComplex (Fin n₂)) (P₂ : Set (Fin 3 → Fin n₂))
    (LW : PreAbstractSimplicialComplex (Fin mW)) (M : PreAbstractSimplicialComplex (Fin mM))
    (e : Fin nS → Fin n₁) (e' : Fin nS' → Fin n₂) (src : Fin nS → Fin mW)
    (tgt : Fin nS' → Fin mW) (q : Fin n₁ → Fin mM) (q' : Fin n₂ → Fin mM)
    (g : Fin mW → Fin mM) : Prop where
  left : IsPushout KS K₁ LW M e src q g
  right : IsPushout KS' K₂ LW M e' tgt q' g
  order_left : IsTriangleOrder K₁ P₁
  order_right : IsTriangleOrder K₂ P₂
  part_left : IsCoherent KS PS
  part_right : IsCoherent KS' PS'
  map_left : ∀ a b c, ![a, b, c] ∈ PS → ![e a, e b, e c] ∈ P₁
  map_right : ∀ a b c, ![a, b, c] ∈ PS' → ![e' a, e' b, e' c] ∈ P₂
  outside : ∀ a b c a' b' c', q a = q' a' → q b = q' b' → q c = q' c' →
    {a, b, c} ∈ K₁.faces → (∀ u ∈ KS.faces, u.image e ≠ {a, b, c}) →
      (![a, b, c] ∈ P₁ ↔ ![a', b', c'] ∈ P₂)
  rim_left : ∀ d : KS.Dart, IsFree PS d →
    ∃ d' : KS'.Dart, IsFree PS' d' ∧ tgt d'.1.1 = src d.1.1 ∧ tgt d'.1.2 = src d.1.2
  rim_right : ∀ d' : KS'.Dart, IsFree PS' d' →
    ∃ d : KS.Dart, IsFree PS d ∧ src d.1.1 = tgt d'.1.1 ∧ src d.1.2 = tgt d'.1.2
  seam : ∀ s ∈ KS.faces, ∀ s' ∈ KS'.faces, s.image src = s'.image tgt →
    ∃ d : KS.Dart, IsFree PS d ∧ s ⊆ {d.1.1, d.1.2}

namespace IsPartSwap

/-- A simplex of the first surface outside the part has its place in the second one, outside the
part there. -/
theorem _root_.TuraevViro.Excision.IsPushout.exists_outside
    (hl : IsPushout KS K₁ LW M e src q g) (hr : IsPushout KS' K₂ LW M e' tgt q' g)
    {s : Finset (Fin n₁)} (hs : s ∈ K₁.faces) (hout : ∀ u ∈ KS.faces, u.image e ≠ s) :
    ∃ s' ∈ K₂.faces, (∀ u ∈ KS'.faces, u.image e' ≠ s') ∧ s'.image q' = s.image q := by
  rcases (hr.faces_iff _).1 (hl.image_inl_mem s hs) with ⟨t, ht, hts⟩ | ⟨t, ht, hts⟩
  · refine ⟨t, ht, fun u hu he => ?_, hts⟩
    subst he
    have hg : s.image q = (u.image tgt).image g := by
      rw [← hts, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => hr.comp_eq x
    obtain ⟨w, hw, hws⟩ := hl.common s hs _ (hr.image_right_mem u hu) hg
    exact hout w hw hws
  · obtain ⟨w, hw, hws⟩ := hl.common s hs t ht hts.symm
    exact absurd hws (hout w hw)

/-- The image of a pair. -/
theorem image_pair {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (a b : α) :
    ({a, b} : Finset α).image f = {f a, f b} := by simp

/-- The image of a triple. -/
theorem image_triple {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (a b c : α) :
    ({a, b, c} : Finset α).image f = {f a, f b, f c} := by simp

/-- Every edge of a coherently oriented complex is in a triangle. -/
theorem exists_triangle_on {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} (hK : IsCoherent K P) (d : K.Dart) :
    ∃ z, z ≠ d.1.1 ∧ z ≠ d.1.2 ∧ ({z, d.1.1, d.1.2} : Finset _) ∈ K.faces ∧
      ({z, d.1.1, d.1.2} : Finset _).card = 3 := by
  obtain ⟨z, hz₁, hz₂, hf⟩ : ∃ z, z ≠ d.1.1 ∧ z ≠ d.1.2 ∧
      ({z, d.1.1, d.1.2} : Finset _) ∈ K.faces := by
    by_cases hfree : IsFree P d
    · obtain ⟨z, hz⟩ := Classical.not_forall_not.1 (hK.oneSided d hfree)
      obtain ⟨-, h13, h23, hf⟩ := hK.triangle _ _ _ hz
      refine ⟨z, h23.symm, h13.symm, ?_⟩
      convert hf using 1
      ext
      simp only [Dart.swap, Finset.mem_insert, Finset.mem_singleton]
      tauto
    · obtain ⟨z, hz⟩ := Classical.not_forall_not.1 hfree
      obtain ⟨-, h13, h23, hf⟩ := hK.triangle _ _ _ hz
      refine ⟨z, h13.symm, h23.symm, ?_⟩
      convert hf using 1
      ext
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  exact ⟨z, hz₁, hz₂, hf, Finset.card_eq_three.2 ⟨_, _, _, hz₁, hz₂, d.2.1, rfl⟩⟩

variable (h : IsPartSwap KS PS KS' PS' K₁ P₁ K₂ P₂ LW M e e' src tgt q q' g)
include h

/-- The hypotheses with the surfaces exchanged. -/
theorem symm : IsPartSwap KS' PS' KS PS K₂ P₂ K₁ P₁ LW M e' e tgt src q' q g where
  left := h.right
  right := h.left
  order_left := h.order_right
  order_right := h.order_left
  part_left := h.part_right
  part_right := h.part_left
  map_left := h.map_right
  map_right := h.map_left
  outside a b c a' b' c' ha hb hc hf hout := by
    obtain ⟨s, hs, hsout, hsq⟩ := h.right.exists_outside h.left hf hout
    have hse : s = {a', b', c'} := Finset.image_injective h.left.strictMono_inl.injective
      (hsq.trans (by rw [image_triple, image_triple, ha, hb, hc]))
    subst hse
    exact (h.outside a' b' c' a b c ha.symm hb.symm hc.symm hs hsout).symm
  rim_left := h.rim_right
  rim_right := h.rim_left
  seam s hs s' hs' he := by
    obtain ⟨d, hd, hsub⟩ := h.seam s' hs' s hs he.symm
    obtain ⟨d', hd', h1, h2⟩ := h.rim_left d hd
    refine ⟨d', hd', fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (he.le (Finset.mem_image_of_mem tgt hx))
    have hy' := hsub hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy' ⊢
    exact hy'.imp (fun hy' => h.right.strictMono_right.injective (by rw [h1, ← hy', hxy]))
      fun hy' => h.right.strictMono_right.injective (by rw [h2, ← hy', hxy])

/-- A positive triangle inside the part comes from a positive one of the part. -/
theorem exists_part {a b c : Fin n₁} (hP : ![a, b, c] ∈ P₁) {u : Finset (Fin nS)}
    (hu : u ∈ KS.faces) (he : u.image e = {a, b, c}) :
    ∃ x y z, e x = a ∧ e y = b ∧ e z = c ∧ ![x, y, z] ∈ PS := by
  have hmem : ∀ v ∈ ({a, b, c} : Finset (Fin n₁)), ∃ x ∈ u, e x = v := fun v hv => by
    rw [← he] at hv
    exact Finset.mem_image.1 hv
  obtain ⟨x, hx, rfl⟩ := hmem a (by simp)
  obtain ⟨y, hy, rfl⟩ := hmem b (by simp)
  obtain ⟨z, hz, rfl⟩ := hmem c (by simp)
  obtain ⟨hab, hac, hbc, -⟩ := h.order_left.triangle _ _ _ hP
  have hu' : ({x, y, z} : Finset (Fin nS)) ∈ KS.faces := (KS.isRelLowerSet_faces hu).2
    (by simp [Finset.insert_subset_iff, hx, hy, hz]) (Finset.insert_nonempty _ _)
  refine ⟨x, y, z, rfl, rfl, rfl, ?_⟩
  exact (h.part_left.positive x y z (ne_of_apply_ne e hab) (ne_of_apply_ne e hac)
    (ne_of_apply_ne e hbc) hu').resolve_right
      fun hq => h.order_left.asymm _ _ _ hP (h.map_left _ _ _ hq)

/-- A positive triangle outside the part has a positive one at its place in the second surface. -/
theorem exists_mirror {a b c : Fin n₁} (hP : ![a, b, c] ∈ P₁)
    (hout : ∀ u ∈ KS.faces, u.image e ≠ {a, b, c}) {a' b' : Fin n₂} (ha : q a = q' a')
    (hb : q b = q' b') :
    ∃ c', q c = q' c' ∧ ![a', b', c'] ∈ P₂ ∧ ∀ u ∈ KS'.faces, u.image e' ≠ {a', b', c'} := by
  obtain ⟨-, hac, hbc, hf⟩ := h.order_left.triangle _ _ _ hP
  obtain ⟨s, hs, hsout, hsq⟩ := h.left.exists_outside h.right hf hout
  obtain ⟨c', hc', hcq⟩ :=
    Finset.mem_image.1 (hsq.ge (Finset.mem_image_of_mem q (by simp : c ∈ ({a, b, c} : Finset _))))
  have hse : s = {a', b', c'} := Finset.image_injective h.right.strictMono_inl.injective
    (hsq.trans (by rw [image_triple, image_triple, ha, hb, hcq]))
  subst hse
  exact ⟨c', hcq.symm, (h.outside _ _ _ _ _ _ ha hb hcq.symm hf hout).1 hP, hsout⟩

/-- A free dart of the first surface has a free one at its place in the second. -/
theorem exists_free {d : K₁.Dart} (hd : IsFree P₁ d) :
    ∃ d' : K₂.Dart, IsFree P₂ d' ∧ q' d'.1.1 = q d.1.1 ∧ q' d'.1.2 = q d.1.2 := by
  by_cases hin : ∃ u ∈ KS.faces, u.image e = {d.1.1, d.1.2}
  · -- on the rim of the part
    obtain ⟨u, hu, he⟩ := hin
    obtain ⟨x, hx, hxd⟩ := Finset.mem_image.1 (he.ge (Finset.mem_insert_self _ _))
    obtain ⟨y, hy, hyd⟩ := Finset.mem_image.1
      (he.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    let dS : KS.Dart := ⟨(x, y), fun hxy : x = y => d.2.1 (by rw [← hxd, ← hyd, hxy]),
      (KS.isRelLowerSet_faces hu).2 (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))
        (Finset.insert_nonempty _ _)⟩
    have hdS : IsFree PS dS := fun z hz => hd (e z) (by
      rw [← hxd, ← hyd]
      exact h.map_left _ _ _ hz)
    obtain ⟨dS', hdS', h1, h2⟩ := h.rim_left dS hdS
    let d' : K₂.Dart := ⟨(e' dS'.1.1, e' dS'.1.2), h.right.strictMono_left.injective.ne dS'.2.1,
      image_pair e' _ _ ▸ h.right.image_left_mem _ dS'.2.2⟩
    have h1' : q' d'.1.1 = q d.1.1 := by
      rw [show q' d'.1.1 = g (tgt dS'.1.1) from h.right.comp_eq _, h1, ← hxd, h.left.comp_eq]
    have h2' : q' d'.1.2 = q d.1.2 := by
      rw [show q' d'.1.2 = g (tgt dS'.1.2) from h.right.comp_eq _, h2, ← hyd, h.left.comp_eq]
    refine ⟨d', fun c' hc' => ?_, h1', h2'⟩
    by_cases hc : ∃ u ∈ KS'.faces, u.image e' = {d'.1.1, d'.1.2, c'}
    · obtain ⟨u', hu', he'⟩ := hc
      obtain ⟨x', y', z', hx', hy', -, hP⟩ := h.symm.exists_part hc' hu' he'
      rw [h.right.strictMono_left.injective hx', h.right.strictMono_left.injective hy'] at hP
      exact hdS' z' hP
    · obtain ⟨c, -, hc₁, -⟩ := h.symm.exists_mirror hc'
        (fun u hu' he' => hc ⟨u, hu', he'⟩) h1' h2'
      exact hd c hc₁
  · -- outside the part
    obtain ⟨s, hs, hsout, hsq⟩ :=
      h.left.exists_outside h.right d.2.2 fun u hu he => hin ⟨u, hu, he⟩
    obtain ⟨a', ha', haq⟩ :=
      Finset.mem_image.1 (hsq.ge (Finset.mem_image_of_mem q (Finset.mem_insert_self _ _)))
    obtain ⟨b', hb', hbq⟩ := Finset.mem_image.1 (hsq.ge (Finset.mem_image_of_mem q
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    have hab : a' ≠ b' := fun hab => d.2.1 (h.left.strictMono_inl.injective
      (by rw [← haq, ← hbq, hab]))
    have hse : s = {a', b'} := Finset.image_injective h.right.strictMono_inl.injective
      (hsq.trans (by rw [image_pair, image_pair, haq, hbq]))
    subst hse
    refine ⟨⟨(a', b'), hab, hs⟩, fun c' hc' => ?_, haq, hbq⟩
    have hc : ∀ u ∈ KS'.faces, u.image e' ≠ {a', b', c'} := fun u hu he => by
      obtain ⟨x', y', z', hx', hy', -, hP⟩ := h.symm.exists_part hc' hu he
      obtain ⟨-, -, -, hf⟩ := h.part_right.triangle _ _ _ hP
      exact hsout {x', y'} ((KS'.isRelLowerSet_faces hf).2 (by simp [Finset.insert_subset_iff])
        (Finset.insert_nonempty _ _)) (by rw [image_pair, hx', hy'])
    obtain ⟨c, -, hc₁, -⟩ := h.symm.exists_mirror hc' hc haq hbq
    exact hd c hc₁

/-- No positive triangle outside the part shares a side with one inside it on the same side. -/
theorem not_inside_and_outside (hK : IsCoherent K₁ P₁) {a b c c' : Fin n₂}
    (hP : ![a, b, c] ∈ P₂) (hin : ∃ u ∈ KS'.faces, u.image e' = {a, b, c})
    (hP' : ![a, b, c'] ∈ P₂) (hout : ∀ u ∈ KS'.faces, u.image e' ≠ {a, b, c'}) : False := by
  obtain ⟨u, hu, he⟩ := hin
  obtain ⟨x, y, z, rfl, rfl, -, hPS'⟩ := h.symm.exists_part hP hu he
  obtain ⟨hxy, -, -, hf⟩ := h.part_right.triangle _ _ _ hPS'
  have hxyf : ({x, y} : Finset _) ∈ KS'.faces := (KS'.isRelLowerSet_faces hf).2
    (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)
  obtain ⟨-, -, -, hf'⟩ := h.order_right.triangle _ _ _ hP'
  -- the triangle outside, in the first surface
  obtain ⟨s, hs, hsout, hsq⟩ := h.right.exists_outside h.left hf' hout
  obtain ⟨a₁, ha₁, haq⟩ :=
    Finset.mem_image.1 (hsq.ge (Finset.mem_image_of_mem q' (Finset.mem_insert_self _ _)))
  obtain ⟨b₁, hb₁, hbq⟩ := Finset.mem_image.1 (hsq.ge (Finset.mem_image_of_mem q'
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  obtain ⟨c₁, -, hc₁, hc₁out⟩ := h.symm.exists_mirror hP' hout haq.symm hbq.symm
  -- the common side is on the rim
  have hedge : ({a₁, b₁} : Finset _) ∈ K₁.faces := (K₁.isRelLowerSet_faces hs).2
    (Finset.insert_subset ha₁ (Finset.singleton_subset_iff.2 hb₁)) (Finset.insert_nonempty _ _)
  obtain ⟨v, hv, hve⟩ := h.left.common _ hedge _ (h.right.image_right_mem _ hxyf) (by
    rw [image_pair, image_pair, image_pair, haq, hbq, h.right.comp_eq, h.right.comp_eq])
  obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 (hve.ge (Finset.mem_insert_self _ _))
  obtain ⟨y₁, hy₁, rfl⟩ :=
    Finset.mem_image.1 (hve.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hsx : src x₁ = tgt x := h.left.strictMono_inr.injective
    (by rw [← h.left.comp_eq, haq, h.right.comp_eq])
  have hsy : src y₁ = tgt y := h.left.strictMono_inr.injective
    (by rw [← h.left.comp_eq, hbq, h.right.comp_eq])
  have hne : x₁ ≠ y₁ := fun he' => hxy (h.right.strictMono_right.injective
    (by rw [← hsx, ← hsy, he']))
  let dS : KS.Dart := ⟨(x₁, y₁), hne, (KS.isRelLowerSet_faces hv).2
    (Finset.insert_subset hx₁ (Finset.singleton_subset_iff.2 hy₁)) (Finset.insert_nonempty _ _)⟩
  obtain ⟨d, hd, hsub⟩ := h.seam {x₁, y₁} dS.2.2 {x, y} hxyf
    (by rw [image_pair, image_pair, hsx, hsy])
  have hcase : d = dS ∨ d = dS.swap := by
    have hx₁' := hsub (Finset.mem_insert_self x₁ {y₁})
    have hy₁' := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁' hy₁'
    rcases hx₁' with h1 | h1 <;> rcases hy₁' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inl (Subtype.ext (Prod.ext h1.symm h2.symm))
    · exact Or.inr (Subtype.ext (Prod.ext h2.symm h1.symm))
    · exact absurd (h1.trans h2.symm) hne
  rcases hcase with rfl | rfl
  · obtain ⟨d', hd', h1, h2⟩ := h.rim_left _ hd
    refine hd' z ?_
    rw [h.right.strictMono_right.injective (h1.trans hsx),
      h.right.strictMono_right.injective (h2.trans hsy)]
    exact hPS'
  · obtain ⟨w, hw⟩ := Classical.not_forall_not.1 fun hfree : IsFree PS dS =>
      h.part_left.oneSided dS hfree hd
    obtain ⟨-, -, -, hwf⟩ := h.part_left.triangle _ _ _ hw
    refine hc₁out _ hwf ?_
    rw [image_triple, hK.unique _ _ _ _ (h.map_left _ _ _ hw) hc₁]

/-- A simplex of the second surface outside the part, at its place in the first. -/
theorem exists_place {s : Finset (Fin n₂)} (hs : s ∈ K₂.faces)
    (hout : ∀ u ∈ KS'.faces, u.image e' ≠ s) {x : Fin n₂} (hx : x ∈ s) :
    ∃ t ∈ K₁.faces, (∀ u ∈ KS.faces, u.image e ≠ t) ∧ t.image q = s.image q' ∧
      t.card = s.card ∧ ∃ x₁ ∈ t, q x₁ = q' x := by
  obtain ⟨t, ht, htout, htq⟩ := h.right.exists_outside h.left hs hout
  refine ⟨t, ht, htout, htq, ?_,
    Finset.mem_image.1 (htq.ge (Finset.mem_image_of_mem q' hx))⟩
  rw [← Finset.card_image_of_injective t h.left.strictMono_inl.injective, htq,
    Finset.card_image_of_injective s h.right.strictMono_inl.injective]

/-- **The orderings of the second surface are coherent.** -/
theorem isCoherent (hK : IsCoherent K₁ P₁) : IsCoherent K₂ P₂ where
  rotate := h.order_right.rotate
  triangle := h.order_right.triangle
  positive := h.order_right.positive
  asymm := h.order_right.asymm
  card_le_three s hs := by
    by_cases hin : ∃ u ∈ KS'.faces, u.image e' = s
    · obtain ⟨u, hu, rfl⟩ := hin
      exact Finset.card_image_le.trans (h.part_right.card_le_three u hu)
    · obtain ⟨x, hx⟩ := (K₂.isRelLowerSet_faces hs).1
      obtain ⟨t, ht, -, -, htc, -⟩ := h.exists_place hs (fun u hu he => hin ⟨u, hu, he⟩) hx
      exact htc ▸ hK.card_le_three t ht
  dart_at x := by
    by_cases hin : ∃ u ∈ KS'.faces, u.image e' = {x}
    · obtain ⟨u, -, hu⟩ := hin
      have hne : u.Nonempty := Finset.image_nonempty.1 (hu ▸ Finset.singleton_nonempty x)
      obtain ⟨y, hy⟩ := hne
      obtain rfl : e' y = x := Finset.mem_singleton.1 (hu ▸ Finset.mem_image_of_mem e' hy)
      obtain ⟨d, rfl⟩ := h.part_right.dart_at y
      exact ⟨⟨(e' d.1.1, e' d.1.2), h.right.strictMono_left.injective.ne d.2.1,
        image_pair e' _ _ ▸ h.right.image_left_mem _ d.2.2⟩, rfl⟩
    · obtain ⟨t, ht, htout, htq, htc, x₁, hx₁, hxq⟩ := h.exists_place (h.right.singleton_mem_left x)
        (fun u hu he => hin ⟨u, hu, he⟩) (Finset.mem_singleton_self x)
      rw [Finset.card_singleton] at htc
      obtain rfl : t = {x₁} := (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.2 hx₁) (by simp [htc])).symm
      obtain ⟨d, hd⟩ := hK.dart_at x₁
      have hd' : ∀ u ∈ KS.faces, u.image e ≠ {d.1.1, d.1.2} := fun u hu he => by
        obtain ⟨y, hy, hyd⟩ := Finset.mem_image.1 (he.ge (Finset.mem_insert_self _ _))
        refine htout {y} ((KS.isRelLowerSet_faces hu).2
          (Finset.singleton_subset_iff.2 hy) (Finset.singleton_nonempty y)) ?_
        rw [Finset.image_singleton, hyd, hd]
      obtain ⟨s, hs, -, hsq⟩ := h.left.exists_outside h.right d.2.2 hd'
      obtain ⟨a', ha', haq⟩ :=
        Finset.mem_image.1 (hsq.ge (Finset.mem_image_of_mem q (Finset.mem_insert_self _ _)))
      obtain ⟨b', hb', hbq⟩ := Finset.mem_image.1 (hsq.ge (Finset.mem_image_of_mem q
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      have hab : a' ≠ b' := fun hab => d.2.1 (h.left.strictMono_inl.injective
        (by rw [← haq, ← hbq, hab]))
      refine ⟨⟨(a', b'), hab, (K₂.isRelLowerSet_faces hs).2
        (Finset.insert_subset ha' (Finset.singleton_subset_iff.2 hb'))
        (Finset.insert_nonempty _ _)⟩, h.right.strictMono_inl.injective ?_⟩
      rw [haq, hd, hxq]
  unique a b c c' hP hP' := by
    by_cases hc : ∃ u ∈ KS'.faces, u.image e' = {a, b, c} <;>
      by_cases hc' : ∃ u ∈ KS'.faces, u.image e' = {a, b, c'}
    · obtain ⟨u, hu, he⟩ := hc
      obtain ⟨x, y, z, rfl, rfl, rfl, hz⟩ := h.symm.exists_part hP hu he
      obtain ⟨u', hu', he'⟩ := hc'
      obtain ⟨x', y', z', hx', hy', rfl, hz'⟩ := h.symm.exists_part hP' hu' he'
      rw [h.right.strictMono_left.injective hx', h.right.strictMono_left.injective hy'] at hz'
      rw [h.part_right.unique _ _ _ _ hz hz']
    · exact (h.not_inside_and_outside hK hP hc hP' fun u hu he => hc' ⟨u, hu, he⟩).elim
    · exact (h.not_inside_and_outside hK hP' hc' hP fun u hu he => hc ⟨u, hu, he⟩).elim
    · obtain ⟨-, -, -, hf⟩ := h.order_right.triangle _ _ _ hP
      obtain ⟨s, -, -, hsq⟩ := h.right.exists_outside h.left hf fun u hu he => hc ⟨u, hu, he⟩
      obtain ⟨a₁, -, haq⟩ :=
        Finset.mem_image.1 (hsq.ge (Finset.mem_image_of_mem q' (Finset.mem_insert_self _ _)))
      obtain ⟨b₁, -, hbq⟩ := Finset.mem_image.1 (hsq.ge (Finset.mem_image_of_mem q'
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      obtain ⟨c₁, hc₁q, hc₁, -⟩ :=
        h.symm.exists_mirror hP (fun u hu he => hc ⟨u, hu, he⟩) haq.symm hbq.symm
      obtain ⟨c₁', hc₁'q, hc₁', -⟩ :=
        h.symm.exists_mirror hP' (fun u hu he => hc' ⟨u, hu, he⟩) haq.symm hbq.symm
      obtain rfl := hK.unique _ _ _ _ hc₁ hc₁'
      exact h.right.strictMono_inl.injective (hc₁q.trans hc₁'q.symm)
  oneSided d hd hd' := by
    obtain ⟨d₁, hd₁, h1, h2⟩ := h.symm.exists_free hd
    obtain ⟨d₂, hd₂, h3, h4⟩ := h.symm.exists_free hd'
    obtain rfl : d₂ = d₁.swap := Subtype.ext (Prod.ext
      (h.left.strictMono_inl.injective (h3.trans h2.symm))
      (h.left.strictMono_inl.injective (h4.trans h1.symm)))
    exact hK.oneSided d₁ hd₁ hd₂
  twoFree d d' f hd hd' hf hdd hfd := by
    obtain ⟨d₁, hd₁, h1, h2⟩ := h.symm.exists_free hd
    obtain ⟨d₁', hd₁', h1', h2'⟩ := h.symm.exists_free hd'
    obtain ⟨f₁, hf₁, -, h4⟩ := h.symm.exists_free hf
    obtain rfl := hK.twoFree d₁ d₁' f₁ hd₁ hd₁' hf₁
      (h.left.strictMono_inl.injective (by rw [h1, h1', hdd]))
      (h.left.strictMono_inl.injective (by rw [h4, h1, hfd]))
    exact Subtype.ext (Prod.ext hdd
      (h.right.strictMono_inl.injective (h2.symm.trans h2')))
  joined w F hF s t hs ht hs3 ht3 hws hwt hFs := by
    classical
    -- the triangles of the part about a vertex agree
    have hpart : ∀ u₁ ∈ KS'.faces, ∀ u₂ ∈ KS'.faces, u₁.card = 3 → u₂.card = 3 →
        w ∈ u₁.image e' → w ∈ u₂.image e' → F (u₁.image e') → F (u₂.image e') := by
      intro u₁ hu₁ u₂ hu₂ h₁3 h₂3 hw₁ hw₂
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw₁
      obtain ⟨y', hy', hyy⟩ := Finset.mem_image.1 hw₂
      obtain rfl := h.right.strictMono_left.injective hyy
      refine h.part_right.joined y' (fun v => F (v.image e'))
        (fun u a b hu hau haw hbu hbw ha hb => ?_) u₁ u₂ hu₁ hu₂ h₁3 h₂3 hy hy'
      have hinj := h.right.strictMono_left.injective
      have ha' := h.right.image_left_mem _ ha
      have hb' := h.right.image_left_mem _ hb
      rw [image_triple] at ha' hb' ⊢
      rw [image_triple]
      exact hF (e' u) (e' a) (e' b) (hinj.ne hu) (hinj.ne hau) (hinj.ne haw) (hinj.ne hbu)
        (hinj.ne hbw) ha' hb'
    let inner : Prop := ∀ u ∈ KS'.faces, u.card = 3 → w ∈ u.image e' → F (u.image e')
    let F₁ : Finset (Fin n₁) → Prop := fun a =>
      if ∃ u ∈ KS.faces, u.image e = a then inner
      else ∀ a' ∈ K₂.faces, a'.image q' = a.image q → F a'
    have hout₁ : ∀ a ∈ K₂.faces, (∀ u ∈ KS'.faces, u.image e' ≠ a) → ∀ a₁,
        (∀ u ∈ KS.faces, u.image e ≠ a₁) → a₁.image q = a.image q' → (F₁ a₁ ↔ F a) := by
      intro a ha _ a₁ ha₁ haq
      simp only [F₁]
      rw [if_neg fun ⟨u, hu, he⟩ => ha₁ u hu he]
      refine ⟨fun hall => hall a ha haq.symm, fun hFa a' _ ha' => ?_⟩
      rwa [Finset.image_injective h.right.strictMono_inl.injective (ha'.trans haq)]
    -- two outside triangles, or one and the inner ones
    have hmix : ∀ a₁ ∈ K₁.faces, ∀ w₁, q w₁ = q' w → ∀ u v z, u ≠ w₁ → v ≠ u → v ≠ w₁ →
        z ≠ u → z ≠ w₁ → {v, u, w₁} = a₁ → (∀ x ∈ KS.faces, x.image e ≠ {v, u, w₁}) →
        {z, u, w₁} ∈ K₁.faces → (∃ x ∈ KS.faces, x.image e = {z, u, w₁}) →
        (F₁ {v, u, w₁} ↔ inner) := by
      intro a₁ ha₁ w₁ hw₁ u v z huw hvu hvw hzu hzw hva hvout _ hzin
      subst hva
      obtain ⟨a', ha', ha'out, ha'q⟩ := h.left.exists_outside h.right ha₁ hvout
      obtain ⟨v', hv', hvq⟩ :=
        Finset.mem_image.1 (ha'q.ge (Finset.mem_image_of_mem q (Finset.mem_insert_self _ _)))
      obtain ⟨u', hu', huq⟩ := Finset.mem_image.1 (ha'q.ge (Finset.mem_image_of_mem q
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      have hae : a' = {v', u', w} := Finset.image_injective h.right.strictMono_inl.injective
        (ha'q.trans (by rw [image_triple, image_triple, hvq, huq, hw₁]))
      subst hae
      obtain ⟨x, hx, hxe⟩ := hzin
      obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.1
        (hxe.ge (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.1 (hxe.ge (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      -- the common side in the second part
      obtain ⟨r, hr, hre⟩ := h.right.common {u', w}
        ((K₂.isRelLowerSet_faces ha').2 (Finset.subset_insert _ _) (Finset.insert_nonempty _ _))
        (({u₀, w₀} : Finset _).image src)
        (h.left.image_right_mem _ ((KS.isRelLowerSet_faces hx).2
          (Finset.insert_subset hu₀ (Finset.singleton_subset_iff.2 hw₀))
          (Finset.insert_nonempty _ _)))
        (by rw [image_pair, image_pair, image_pair, huq, ← hw₁, h.left.comp_eq, h.left.comp_eq])
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (hre.ge (Finset.mem_insert_self _ _))
      obtain ⟨y', hy', hyw⟩ :=
        Finset.mem_image.1 (hre.ge (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hu'w : e' x' ≠ w := fun he => huw (h.left.strictMono_inl.injective
        (by rw [← huq, hw₁, he]))
      let dS' : KS'.Dart := ⟨(x', y'), fun he : x' = y' => hu'w (by rw [he, hyw]),
        (KS'.isRelLowerSet_faces hr).2
          (Finset.insert_subset hx' (Finset.singleton_subset_iff.2 hy'))
          (Finset.insert_nonempty _ _)⟩
      -- a triangle of the second part on it
      obtain ⟨z', hz'x, hz'y, hz'f, hc3⟩ := exists_triangle_on h.part_right dS'
      have hinj := h.right.strictMono_left.injective
      have hw' : w ∈ ({z', x', y'} : Finset _).image e' := by simp [hyw]
      have key : F {v', e' x', w} ↔ F (({z', x', y'} : Finset _).image e') := by
        rw [image_triple, hyw]
        have hface := h.right.image_left_mem _ hz'f
        rw [image_triple, hyw] at hface
        exact hF (e' x') v' (e' z') hu'w
          (fun he => hvu (h.left.strictMono_inl.injective (by rw [← hvq, ← huq, he])))
          (fun he => hvw (h.left.strictMono_inl.injective (by rw [← hvq, hw₁, he])))
          (hinj.ne hz'x) (fun he => hz'y (hinj (he.trans hyw.symm))) ha' hface
      rw [hout₁ _ ha' ha'out _ hvout ha'q.symm, key]
      exact ⟨fun hz u hu hu3 hwu => hpart _ hz'f _ hu hc3 hu3 hw' hwu hz,
        fun hall => hall _ hz'f hc3 hw'⟩
    have hF₁ : ∀ w₁, q w₁ = q' w → ∀ u a b, u ≠ w₁ → a ≠ u → a ≠ w₁ → b ≠ u → b ≠ w₁ →
        {a, u, w₁} ∈ K₁.faces → {b, u, w₁} ∈ K₁.faces → (F₁ {a, u, w₁} ↔ F₁ {b, u, w₁}) := by
      intro w₁ hw₁ u a b huw hau haw hbu hbw ha hb
      by_cases hain : ∃ x ∈ KS.faces, x.image e = {a, u, w₁} <;>
        by_cases hbin : ∃ x ∈ KS.faces, x.image e = {b, u, w₁}
      · simp only [F₁, if_pos hain, if_pos hbin]
      · rw [hmix _ hb w₁ hw₁ u b a huw hbu hbw hau haw rfl (fun x hx he => hbin ⟨x, hx, he⟩) ha
          hain]
        simp only [F₁, if_pos hain]
      · rw [hmix _ ha w₁ hw₁ u a b huw hau haw hbu hbw rfl (fun x hx he => hain ⟨x, hx, he⟩) hb
          hbin]
        simp only [F₁, if_pos hbin]
      · obtain ⟨a', ha', ha'out, ha'q⟩ :=
          h.left.exists_outside h.right ha fun x hx he => hain ⟨x, hx, he⟩
        obtain ⟨b', hb', hb'out, hb'q⟩ :=
          h.left.exists_outside h.right hb fun x hx he => hbin ⟨x, hx, he⟩
        obtain ⟨a₂, -, haq⟩ :=
          Finset.mem_image.1 (ha'q.ge (Finset.mem_image_of_mem q (Finset.mem_insert_self _ _)))
        obtain ⟨u₂, -, huq⟩ := Finset.mem_image.1 (ha'q.ge (Finset.mem_image_of_mem q
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
        obtain ⟨b₂, -, hbq⟩ :=
          Finset.mem_image.1 (hb'q.ge (Finset.mem_image_of_mem q (Finset.mem_insert_self _ _)))
        have hae : a' = {a₂, u₂, w} := Finset.image_injective h.right.strictMono_inl.injective
          (ha'q.trans (by rw [image_triple, image_triple, haq, huq, hw₁]))
        have hbe : b' = {b₂, u₂, w} := Finset.image_injective h.right.strictMono_inl.injective
          (hb'q.trans (by rw [image_triple, image_triple, hbq, huq, hw₁]))
        rw [hout₁ _ ha' ha'out _ (fun x hx he => hain ⟨x, hx, he⟩) ha'q.symm,
          hout₁ _ hb' hb'out _ (fun x hx he => hbin ⟨x, hx, he⟩) hb'q.symm, hae, hbe]
        have hqn : ∀ {i j i' j'}, q' i = q i' → q' j = q j' → i' ≠ j' → i ≠ j :=
          fun hi hj hne he => hne (h.left.strictMono_inl.injective (by rw [← hi, ← hj, he]))
        exact hF u₂ a₂ b₂ (hqn huq hw₁.symm huw) (hqn haq huq hau) (hqn haq hw₁.symm haw)
          (hqn hbq huq hbu) (hqn hbq hw₁.symm hbw) (hae ▸ ha') (hbe ▸ hb')
    by_cases hsin : ∃ x ∈ KS'.faces, x.image e' = s <;>
      by_cases htin : ∃ x ∈ KS'.faces, x.image e' = t
    · obtain ⟨x, hx, rfl⟩ := hsin
      obtain ⟨y, hy, rfl⟩ := htin
      rw [Finset.card_image_of_injective _ h.right.strictMono_left.injective] at hs3 ht3
      exact hpart x hx y hy hs3 ht3 hws hwt hFs
    · -- from a triangle of the part to one outside
      obtain ⟨x, hx, rfl⟩ := hsin
      have htout : ∀ y ∈ KS'.faces, y.image e' ≠ t := fun y hy he => htin ⟨y, hy, he⟩
      rw [Finset.card_image_of_injective _ h.right.strictMono_left.injective] at hs3
      obtain ⟨t₁, ht₁, ht₁out, ht₁q, ht₁c, w₁, hw₁t, hw₁⟩ := h.exists_place ht htout hwt
      obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 hws
      obtain ⟨r, hr, hre⟩ := h.left.common {w₁} (h.left.singleton_mem_left w₁) {tgt y}
        (by
          have := h.right.image_right_mem {y} ((KS'.isRelLowerSet_faces hx).2
            (Finset.singleton_subset_iff.2 hy) (Finset.singleton_nonempty y))
          rwa [Finset.image_singleton] at this)
        (by rw [Finset.image_singleton, Finset.image_singleton, hw₁, ← hye, h.right.comp_eq])
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 (hre.ge (Finset.mem_singleton_self _))
      obtain ⟨d, hd⟩ := h.part_left.dart_at y₁
      obtain ⟨z, -, -, hzf, hz3⟩ := exists_triangle_on h.part_left d
      refine (hout₁ _ ht htout _ ht₁out ht₁q).1 (hK.joined (e y₁) F₁ (hF₁ _ hw₁)
        (({z, d.1.1, d.1.2} : Finset _).image e) t₁ (h.left.image_left_mem _ hzf) ht₁
        (by rw [Finset.card_image_of_injective _ h.left.strictMono_left.injective, hz3])
        (ht₁c.trans ht3) (Finset.mem_image_of_mem e (by simp [hd])) hw₁t ?_)
      simp only [F₁]
      rw [if_pos ⟨_, hzf, rfl⟩]
      exact fun u hu hu3 hwu => hpart x hx u hu hs3 hu3 hws hwu hFs
    · -- from one outside to one of the part
      obtain ⟨x, hx, rfl⟩ := htin
      have hsout : ∀ y ∈ KS'.faces, y.image e' ≠ s := fun y hy he => hsin ⟨y, hy, he⟩
      rw [Finset.card_image_of_injective _ h.right.strictMono_left.injective] at ht3
      obtain ⟨s₁, hs₁, hs₁out, hs₁q, hs₁c, w₁, hw₁s, hw₁⟩ := h.exists_place hs hsout hws
      obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 hwt
      obtain ⟨r, hr, hre⟩ := h.left.common {w₁} (h.left.singleton_mem_left w₁) {tgt y}
        (by
          have := h.right.image_right_mem {y} ((KS'.isRelLowerSet_faces hx).2
            (Finset.singleton_subset_iff.2 hy) (Finset.singleton_nonempty y))
          rwa [Finset.image_singleton] at this)
        (by rw [Finset.image_singleton, Finset.image_singleton, hw₁, ← hye, h.right.comp_eq])
      obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 (hre.ge (Finset.mem_singleton_self _))
      obtain ⟨d, hd⟩ := h.part_left.dart_at y₁
      obtain ⟨z, -, -, hzf, hz3⟩ := exists_triangle_on h.part_left d
      have hinner := hK.joined (e y₁) F₁ (hF₁ _ hw₁) s₁
        (({z, d.1.1, d.1.2} : Finset _).image e) hs₁ (h.left.image_left_mem _ hzf)
        (hs₁c.trans hs3)
        (by rw [Finset.card_image_of_injective _ h.left.strictMono_left.injective, hz3])
        hw₁s (Finset.mem_image_of_mem e (by simp [hd])) ((hout₁ _ hs hsout _ hs₁out hs₁q).2 hFs)
      simp only [F₁] at hinner
      rw [if_pos ⟨_, hzf, rfl⟩] at hinner
      exact hinner x hx ht3 hwt
    · -- both outside
      have hsout : ∀ y ∈ KS'.faces, y.image e' ≠ s := fun y hy he => hsin ⟨y, hy, he⟩
      have htout : ∀ y ∈ KS'.faces, y.image e' ≠ t := fun y hy he => htin ⟨y, hy, he⟩
      obtain ⟨s₁, hs₁, hs₁out, hs₁q, hs₁c, w₁, hw₁s, hw₁⟩ := h.exists_place hs hsout hws
      obtain ⟨t₁, ht₁, ht₁out, ht₁q, ht₁c, w₂, hw₂t, hw₂⟩ := h.exists_place ht htout hwt
      obtain rfl := h.left.strictMono_inl.injective (hw₂.trans hw₁.symm)
      exact (hout₁ _ ht htout _ ht₁out ht₁q).1 (hK.joined w₂ F₁ (hF₁ _ hw₁) s₁ t₁ hs₁ ht₁
        (hs₁c.trans hs3) (ht₁c.trans ht3) hw₁s hw₂t
        ((hout₁ _ hs hsout _ hs₁out hs₁q).2 hFs))

/-- **The second surface closed by discs**, with the same sides of every disc. -/
theorem exists_discClosure {ι : Type} {v₁ : ι → Fin n₁} (T : DiscClosure K₁ P₁ v₁)
    (v₂ : ι → Fin n₂) (hv : ∀ j, q' (v₂ j) = q (v₁ j)) :
    ∃ T' : DiscClosure K₂ P₂ v₂, ∀ j,
      (StringNet.walk T.toMap (T.base.1 (Sum.inr j))).map (fun d => (q d.1.1, q d.1.2)) =
        (StringNet.walk T'.toMap (T'.base.1 (Sum.inr j))).map
          fun d => (q' d.1.1, q' d.1.2) := by
  have hK : IsCoherent K₁ P₁ := isCoherent_of_discClosure h.order_left T
  have hK₂ := h.isCoherent hK
  choose pre hpre hpre₁ hpre₂ using
    fun d : {d : K₂.Dart // IsFree P₂ d} => h.symm.exists_free d.2
  choose L hL using fun d => (isFree_iff h.order_left T (pre d)).1 (hpre d)
  have hlift : ∀ d : K₁.Dart, IsFree P₁ d → ∃ d₂, pre d₂ = d := fun d hd => by
    obtain ⟨d', hd', h1, h2⟩ := h.exists_free hd
    exact ⟨⟨d', hd'⟩, Subtype.ext (Prod.ext
      (h.left.strictMono_inl.injective ((hpre₁ ⟨d', hd'⟩).trans h1))
      (h.left.strictMono_inl.injective ((hpre₂ ⟨d', hd'⟩).trans h2)))⟩
  have hinj : Injective pre := fun d e hde => Subtype.ext (Subtype.ext (Prod.ext
    (h.right.strictMono_inl.injective (by rw [← hpre₁, ← hpre₁, hde]))
    (h.right.strictMono_inl.injective (by rw [← hpre₂, ← hpre₂, hde]))))
  have hnext : ∀ d e : K₁.Dart, IsFree P₁ d → IsFree P₁ e → d.1.2 = e.1.1 →
      (T.rot⁻¹ * Dart.flip K₁) d = e := fun d e hd he hde => by
    obtain ⟨j, hj⟩ := (isFree_iff h.order_left T d).1 hd
    exact hK.freeUnique _ _
      ((isFree_iff h.order_left T _).2 ⟨j, (face_next T d).trans hj⟩) he
      ((fst_next T d).trans hde)
  obtain ⟨T'⟩ := hK₂.nonempty_discClosure (v := v₂) L (fun d e hde => by
      have := hnext _ _ (hpre d) (hpre e)
        (h.left.strictMono_inl.injective (by rw [hpre₂, hpre₁, hde]))
      refine Sum.inr.inj ((hL d).symm.trans ?_)
      rw [← hL e, ← this, face_next])
    (fun d e hde => by
      obtain ⟨k, hk⟩ := ((T.face_eq_iff _ _).1
        ((hL d).trans ((congrArg Sum.inr hde).trans (hL e).symm))).exists_nat_pow_eq
      induction k generalizing d with
      | zero => exact hinj hk ▸ .refl _
      | succ k ih =>
        obtain ⟨d', hd'⟩ := hlift ((T.rot⁻¹ * Dart.flip K₁) (pre d))
          ((isFree_iff h.order_left T _).2 ⟨L d, (face_next T _).trans (hL d)⟩)
        have hL' : L d' = L d :=
          Sum.inr.inj ((hL d').symm.trans (by rw [hd', face_next, hL]))
        refine .trans _ d' _ (.rel _ _ (h.right.strictMono_inl.injective ?_))
          (ih d' (hL'.trans hde) ?_)
        · rw [← hpre₂, ← hpre₁, hd', fst_next]
        · rw [pow_succ, Equiv.Perm.mul_apply] at hk
          rw [hd']
          exact hk)
    (fun j => by
      obtain ⟨d, hd⟩ := hlift (T.discBase j)
        ((isFree_iff h.order_left T _).2 ⟨j, T.face_discBase j⟩)
      refine ⟨d, Sum.inr.inj ((hL d).symm.trans (by rw [hd, T.face_discBase])),
        h.right.strictMono_inl.injective ?_⟩
      rw [hv, ← hpre₁, hd, T.vert_discBase])
  refine ⟨T', fun j => ?_⟩
  have hfree' : ∀ k, IsFree P₂ ((⇑(T'.rot⁻¹ * Dart.flip K₂))^[k] (T'.discBase j)) := fun k => by
    refine (isFree_iff h.order_right T' _).2 ⟨j, ?_⟩
    induction k with
    | zero => exact T'.face_discBase j
    | succ k ih => rw [iterate_succ_apply', face_next, ih]
  have hfree : ∀ k, IsFree P₁ ((⇑(T.rot⁻¹ * Dart.flip K₁))^[k] (T.discBase j)) := fun k => by
    refine (isFree_iff h.order_left T _).2 ⟨j, ?_⟩
    induction k with
    | zero => exact T.face_discBase j
    | succ k ih => rw [iterate_succ_apply', face_next, ih]
  have hit : ∀ k, (fun d : K₁.Dart => (q d.1.1, q d.1.2))
      ((⇑(T.rot⁻¹ * Dart.flip K₁))^[k] (T.discBase j)) = (fun d : K₂.Dart => (q' d.1.1, q' d.1.2))
        ((⇑(T'.rot⁻¹ * Dart.flip K₂))^[k] (T'.discBase j)) := by
    intro k
    obtain ⟨e₁, he₁, h1, h2⟩ := h.symm.exists_free (hfree' k)
    suffices hd : (⇑(T.rot⁻¹ * Dart.flip K₁))^[k] (T.discBase j) = e₁ by
      rw [hd]
      exact Prod.ext h1 h2
    induction k generalizing e₁ with
    | zero =>
      refine hK.freeUnique _ _ (hfree 0) he₁ (h.left.strictMono_inl.injective ?_)
      rw [h1, iterate_zero_apply, iterate_zero_apply, T.vert_discBase, T'.vert_discBase, hv]
    | succ k ih =>
      obtain ⟨e₀, he₀, h3, h4⟩ := h.symm.exists_free (hfree' k)
      refine hK.freeUnique _ _ (hfree (k + 1)) he₁ (h.left.strictMono_inl.injective ?_)
      rw [h1, iterate_succ_apply', iterate_succ_apply', fst_next, fst_next, ih e₀ he₀ h3 h4, h4]
  have hq : Injective fun d : K₁.Dart => (q d.1.1, q d.1.2) := fun a b hab =>
    Subtype.ext (Prod.ext (h.left.strictMono_inl.injective (Prod.ext_iff.1 hab).1)
      (h.left.strictMono_inl.injective (Prod.ext_iff.1 hab).2))
  have hq' : Injective fun d : K₂.Dart => (q' d.1.1, q' d.1.2) := fun a b hab =>
    Subtype.ext (Prod.ext (h.right.strictMono_inl.injective (Prod.ext_iff.1 hab).1)
      (h.right.strictMono_inl.injective (Prod.ext_iff.1 hab).2))
  show (List.iterate _ (T.discBase j) (minimalPeriod _ (T.discBase j))).map _ =
    (List.iterate _ (T'.discBase j) (minimalPeriod _ (T'.discBase j))).map _
  have hper : minimalPeriod (⇑(T.rot⁻¹ * Dart.flip K₁)) (T.discBase j) =
      minimalPeriod (⇑(T'.rot⁻¹ * Dart.flip K₂)) (T'.discBase j) :=
    minimalPeriod_eq_minimalPeriod_iff.2 fun k => by
      rw [IsPeriodicPt, IsPeriodicPt, IsFixedPt, IsFixedPt, ← hq.eq_iff, ← hq'.eq_iff]
      exact (hit k).congr_left.trans (hit 0).congr_right
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map]
  show Option.map _ ((List.iterate (⇑(T.rot⁻¹ * Dart.flip K₁)) (T.discBase j)
      (minimalPeriod (⇑(T.rot⁻¹ * Dart.flip K₁)) (T.discBase j)))[i]?) =
    Option.map _ ((List.iterate (⇑(T'.rot⁻¹ * Dart.flip K₂)) (T'.discBase j)
      (minimalPeriod (⇑(T'.rot⁻¹ * Dart.flip K₂)) (T'.discBase j)))[i]?)
  rw [hper]
  by_cases hi : i < minimalPeriod (⇑(T'.rot⁻¹ * Dart.flip K₂)) (T'.discBase j)
  · rw [List.getElem?_iterate _ _ _ _ hi, List.getElem?_iterate _ _ _ _ hi, Option.map_some,
      Option.map_some]
    exact congrArg some (hit i)
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by simpa using hi)]
    rfl

end IsPartSwap

end TuraevViro.Excision
