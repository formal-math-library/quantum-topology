/-
The spines of a slid surface, read from the surface before the slide.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.ChordSpine

/-!
# The spine after a slide, read from the spine before it

Two triangulated surfaces have their spines along the images of one rim, with the same labels, and
on the second a chord cuts the disc of triangles in two.  Conditions on a path of the spine of the
first are then conditions on the second, and the spine of the second without the path, with the
chord, is a full spine of the sphere.

## Main results

* `exists_labelled_dart`: edges over pairs with the same labels.
* `chordEdges_eq_union`: the rim and the chord read from either end.
* `exists_two_sides`: an edge between two triangles is under two sides of the rim.
* `IsChordedDisc.isSphereSpine_of_labels`: the spine with the chord in the place of the path.
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended

open PreAbstractSimplicialComplex DiscMoves CombinatorialMapB

variable {n n' : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
  {K' : PreAbstractSimplicialComplex (Fin n')} {V : Type*} {ρ : Fin n → V} {ρ' : Fin n' → V}
  {ps : List (Fin n × Fin n)} {ps' : List (Fin n' × Fin n')}

/-- An edge over the pairs has a twin over pairs with the same labels. -/
theorem exists_labelled_dart
    (e : (ps'.map fun p => (ρ' p.1, ρ' p.2)) = ps.map fun p => (ρ p.1, ρ p.2))
    (hps' : ∀ p ∈ ps', p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K'.faces) {d : K.Dart}
    (hd : d.edge ∈ pairEdges K ps) :
    ∃ d' : K'.Dart, d'.edge ∈ pairEdges K' ps' ∧ ρ' d'.1.1 = ρ d.1.1 ∧ ρ' d'.1.2 = ρ d.1.2 := by
  rcases edge_mem_pairEdges.1 hd with hd | hd
  · obtain ⟨q, hq, eq⟩ := List.mem_map.1 (e.symm ▸ List.mem_map.2 ⟨_, hd, rfl⟩ :
      (ρ d.1.1, ρ d.1.2) ∈ ps'.map fun p => (ρ' p.1, ρ' p.2))
    exact ⟨⟨q, hps' q hq⟩, edge_mem_pairEdges.2 (Or.inl hq), congrArg Prod.fst eq,
      congrArg Prod.snd eq⟩
  · obtain ⟨q, hq, eq⟩ := List.mem_map.1 (e.symm ▸ List.mem_map.2 ⟨_, hd, rfl⟩ :
      (ρ d.1.2, ρ d.1.1) ∈ ps'.map fun p => (ρ' p.1, ρ' p.2))
    exact ⟨Dart.swap (K := K') ⟨q, hps' q hq⟩, edge_mem_pairEdges.2 (Or.inr hq),
      congrArg Prod.snd eq, congrArg Prod.fst eq⟩

/-- A dart with the labels of a dart over the pairs is over the pairs with these labels. -/
theorem edge_mem_of_labels (hρ : Function.Injective ρ)
    (e : (ps'.map fun p => (ρ' p.1, ρ' p.2)) = ps.map fun p => (ρ p.1, ρ p.2)) {d : K.Dart}
    {d' : K'.Dart} (h₁ : ρ' d'.1.1 = ρ d.1.1) (h₂ : ρ' d'.1.2 = ρ d.1.2)
    (hd : d'.edge ∈ pairEdges K' ps') : d.edge ∈ pairEdges K ps := by
  have key : ∀ {q : Fin n' × Fin n'} {a b : Fin n}, q ∈ ps' → ρ' q.1 = ρ a → ρ' q.2 = ρ b →
      (a, b) ∈ ps := fun {q a b} hq ha hb => by
    obtain ⟨p, hp, ep⟩ := List.mem_map.1
      (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩ : (ρ' q.1, ρ' q.2) ∈ ps.map fun p => (ρ p.1, ρ p.2))
    obtain rfl : p = (a, b) :=
      Prod.ext (hρ ((congrArg Prod.fst ep).trans ha)) (hρ ((congrArg Prod.snd ep).trans hb))
    exact hp
  rw [edge_mem_pairEdges] at hd ⊢
  exact hd.imp (fun hq => key hq h₁ h₂) fun hq => key hq h₂ h₁

/-- The edges of a walk read backwards. -/
theorem pairEdges_pairs_reverse (L : List (Fin n)) :
    pairEdges K (pairs L.reverse) = pairEdges K (pairs L) := by
  ext e
  simp only [pairEdges, Set.mem_ofPred_eq, mem_pairs_reverse, Prod.swap_swap]
  exact or_comm

/-- The edges of the rim and of the chord, the chord read from either end. -/
theorem chordEdges_eq_union {U : Type*} {π : U → Fin n} {W : List U} {I J : U} {zs : List U}
    {L : List (Fin n)} (hL : L = (I :: zs ++ [J]).map π ∨ L = ((I :: zs ++ [J]).map π).reverse) :
    chordEdges K π W I J zs = pairEdges K (sides (W.map π)) ∪ pairEdges K (pairs L) := by
  rw [chordEdges, pairEdges_append]
  rcases hL with rfl | rfl
  exacts [rfl, by rw [pairEdges_pairs_reverse]]

variable {U : Type*} [DecidableEq U] {π : U → Fin n} {w : List U} {D : Finset (Finset U)}
  {ι : Type} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  (S : _root_.TuraevViro.DiscClosure K P v) (hd : Disc w D) (hπ : IsImmersed π w D)
  (hD : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)

include hd hπ hD

omit S in
/-- The sides of the rim span edges. -/
theorem step_of_sides {p : Fin n × Fin n} (hp : p ∈ sides (w.map π)) :
    p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K.faces := by
  rw [sides_map, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨t, ht, h₁, h₂⟩ := hd.exists_mem_side hq
  refine ⟨hπ.side_ne q hq, (hD _).2 ⟨Finset.insert_nonempty _ _, t, ht, ?_⟩⟩
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨Finset.mem_image_of_mem π h₁, Finset.mem_image_of_mem π h₂⟩

/-- **An edge between two triangles over two rim vertices is under two sides of the rim.** -/
theorem exists_two_sides {d : K.Dart} (h₁ : d.1.1 ∈ w.map π) (h₂ : d.1.2 ∈ w.map π)
    (hf : S.toMap.face d ∈ Set.range Sum.inl)
    (hf' : S.toMap.face (S.toMap.flip d) ∈ Set.range Sum.inl) :
    ∃ p ∈ sides w, ∃ q ∈ sides w, p ≠ q ∧
      (d.1 = (π p.1, π p.2) ∨ d.1 = (π p.2, π p.1)) ∧
      (d.1 = (π q.1, π q.2) ∨ d.1 = (π q.2, π q.1)) := by
  obtain ⟨T₁, hT₁⟩ := hf
  obtain ⟨T₂, hT₂⟩ := hf'
  -- the triangle of a dart
  have key : ∀ {e : K.Dart} {T : K.OrdTriangle}, S.toMap.face e = Sum.inl T →
      ∃ c, ({T.1.1, T.1.2.1, T.1.2.2} : Finset (Fin n)) = {e.1.1, e.1.2, c} := fun {e T} he => by
    refine ⟨S.toMap.vert (S.toMap.flip (S.toMap.rot e)), ?_⟩
    rw [← (corners_eq_of_face S he).1]
    ext z
    simp only [corners, Finset.mem_insert, Finset.mem_singleton]
    rfl
  obtain ⟨c, hc⟩ := key hT₁.symm
  obtain ⟨c', hc'⟩ := key hT₂.symm
  -- the side below a triangle of the disc
  have lift : ∀ {s : Finset (Fin n)}, s ∈ K.faces → s.card = 3 → d.1.1 ∈ s → d.1.2 ∈ s →
      ∃ t ∈ D, t.image π = s ∧ ∃ p ∈ sides w, p.1 ∈ t ∧ p.2 ∈ t ∧
        (d.1 = (π p.1, π p.2) ∨ d.1 = (π p.2, π p.1)) := fun {s} hs hcard ha hb => by
    obtain ⟨-, t, ht, hsub⟩ := (hD s).1 hs
    have hts : t.image π = s := (Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_le.trans (by rw [hd.card_eq ht, hcard]))).symm
    rw [← hts] at ha hb
    obtain ⟨a, ha, ea⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb, eb⟩ := Finset.mem_image.1 hb
    have hrim : ∀ {x}, x ∈ t → π x ∈ w.map π → x ∈ w := fun {x} hx hxW => by
      by_contra hxw
      obtain ⟨x', hx', e⟩ := List.mem_map.1 hxW
      obtain ⟨t', ht', hxt'⟩ := hd.exists_mem hx'
      exact hxw (hπ.injOn_inner t ht x hx t' ht' x' hxt' hxw e.symm ▸ hx')
    refine ⟨t, ht, hts, ?_⟩
    rcases hπ.isSide t ht a ha b hb (hrim ha (ea.symm ▸ h₁)) (hrim hb (eb.symm ▸ h₂))
      (fun e => d.2.1 (by rw [← ea, ← eb, e])) with hs' | hs'
    exacts [⟨_, hs', ha, hb, Or.inl (Prod.ext ea.symm eb.symm)⟩,
      ⟨_, hs', hb, ha, Or.inr (Prod.ext ea.symm eb.symm)⟩]
  have hface : ∀ T : K.OrdTriangle, ({T.1.1, T.1.2.1, T.1.2.2} : Finset (Fin n)) ∈ K.faces ∧
      ({T.1.1, T.1.2.1, T.1.2.2} : Finset (Fin n)).card = 3 := fun T =>
    ⟨T.2.2.2, Finset.card_eq_three.2
      ⟨_, _, _, T.2.1.ne, (T.2.1.trans T.2.2.1).ne, T.2.2.1.ne, rfl⟩⟩
  obtain ⟨t, ht, htim, p, hp, hp₁, hp₂, ep⟩ := lift (hface T₁).1 (hface T₁).2
    (by rw [hc]; simp) (by rw [hc]; simp)
  obtain ⟨t', ht', htim', q, hq, hq₁, hq₂, eq⟩ := lift (hface T₂).1 (hface T₂).2
    (by rw [hc']; simp [show (S.toMap.flip d).1 = (d.1.2, d.1.1) from rfl])
    (by rw [hc']; simp [show (S.toMap.flip d).1 = (d.1.2, d.1.1) from rfl])
  refine ⟨p, hp, q, hq, ?_, ep, eq⟩
  rintro rfl
  obtain ⟨ap, hap⟩ := exists_apex hd hπ
  obtain rfl : t = t' :=
    ((hap p hp).2.2 t ht hp₁ hp₂).trans ((hap p hp).2.2 t' ht' hq₁ hq₂).symm
  have h1 : IsRead S d.1.1 d.1.2 c := ⟨d, T₁, rfl, hT₁.symm, hc⟩
  have h2 : IsRead S d.1.2 d.1.1 c := by
    refine ⟨S.toMap.flip d, T₂, rfl, hT₂.symm, (htim'.symm.trans htim).trans (hc.trans ?_)⟩
    exact Finset.insert_comm _ _ _
  exact h1.not_swap h2.rotate.rotate

omit hd hπ hD

variable {U' : Type*} [DecidableEq U'] {π' : U' → Fin n'} {g : U → U'} {I J : U'}
  {u u' zs : List U'} {D₁ D₂ : Finset (Finset U')} {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  (S' : _root_.TuraevViro.DiscClosure K' P' v')

include hd hπ hD

/-- **The spine with the chord in the place of the path.**  On the first surface the path ends a
run of the spine, its inner points have no other edge, its ends keep two others and its edges are
between triangles; the second surface is a sphere when closed and has the spine of the first, with
the same labels, and the chord. -/
theorem IsChordedDisc.isSphereSpine_of_labels
    (h : IsChordedDisc K' π' (w.map g) I J u u' zs D₁ D₂) (hg : Function.Injective g)
    (hρ : Function.Injective ρ) (hρ' : Function.Injective ρ')
    (hlab : ∀ a ∈ w, ρ' (π' (g a)) = ρ (π a))
    (hs : IsSphereSpine S.toMap (Set.range Sum.inl) (pairEdges K (sides (w.map π))))
    (hconn : ∀ d d', S'.toMap.component d = S'.toMap.component d')
    (hχ : ∀ d, S'.toMap.componentEulerChar (S'.toMap.component d) = 2)
    (hrun : ((I :: u ++ [J]).map π').Nodup) {x y : Fin n} {r : List (Fin n)} {x' y' : Fin n'}
    {r' : List (Fin n')} (hx : ρ' x' = ρ x) (hy : ρ' y' = ρ y) (hr' : r'.map ρ' = r.map ρ)
    (hr : r ≠ [])
    (hsuf : x' :: r' ++ [y'] <:+ (I :: u ++ [J]).map π' ∨
      x' :: r' ++ [y'] <:+ ((I :: u ++ [J]).map π').reverse)
    (hval : ∀ d : K.Dart, d.1.1 ∈ r → d.edge ∈ pairEdges K (sides (w.map π)) →
      d.edge ∈ pairEdges K (pairs (x :: r ++ [y])))
    (hends : ∀ z, z = x ∨ z = y → ∃ d₁ d₂ : K.Dart, d₁ ≠ d₂ ∧ d₁.1.1 = z ∧ d₂.1.1 = z ∧
      (d₁.edge ∈ pairEdges K (sides (w.map π)) ∧
        d₁.edge ∉ pairEdges K (pairs (x :: r ++ [y]))) ∧
      (d₂.edge ∈ pairEdges K (sides (w.map π)) ∧
        d₂.edge ∉ pairEdges K (pairs (x :: r ++ [y]))))
    (hin : ∀ d : K.Dart, d.edge ∈ pairEdges K (pairs (x :: r ++ [y])) →
      S.toMap.face d ∈ Set.range Sum.inl) :
    IsFullSpine S'.toMap (Set.range Sum.inl)
        (chordEdges K' π' (w.map g) I J zs \ pairEdges K' (pairs (x' :: r' ++ [y']))) ∧
      IsSphereSpine S'.toMap (Set.range Sum.inl)
        (chordEdges K' π' (w.map g) I J zs \ pairEdges K' (pairs (x' :: r' ++ [y']))) := by
  have hW : ((w.map g).map π').map ρ' = (w.map π).map ρ := by
    simp only [List.map_map]
    exact List.map_congr_left fun a ha => hlab a ha
  have eW : ((sides ((w.map g).map π')).map fun p => (ρ' p.1, ρ' p.2)) =
      (sides (w.map π)).map fun p => (ρ p.1, ρ p.2) := by
    rw [← sides_map, ← sides_map, hW]
  have eL : ((pairs (x' :: r' ++ [y'])).map fun p => (ρ' p.1, ρ' p.2)) =
      (pairs (x :: r ++ [y])).map fun p => (ρ p.1, ρ p.2) := by
    rw [← pairs_map, ← pairs_map]
    simp [hx, hy, hr']
  have hpsW' : ∀ p ∈ sides ((w.map g).map π'), p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K'.faces :=
    fun p hp => h.step_map (List.mem_append_left _ hp)
  have hpsW : ∀ p ∈ sides (w.map π), p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K.faces :=
    fun p => step_of_sides hd hπ hD
  have hold : ∀ p ∈ pairs (x' :: r' ++ [y']),
      p ∈ sides ((w.map g).map π') ∨ p.swap ∈ sides ((w.map g).map π') := by
    obtain ⟨pre, -, -, -, -, hold, -, -⟩ := h.exists_run hrun hsuf
    exact fun p hp => hold p (by rw [List.cons_append, pairs_append_cons]
                                 exact List.mem_append_right _ hp)
  have hsub : ∀ {d' : K'.Dart}, d'.edge ∈ pairEdges K' (pairs (x' :: r' ++ [y'])) →
      d'.edge ∈ pairEdges K' (sides ((w.map g).map π')) := fun {d'} hd' => by
    rw [edge_mem_pairEdges] at hd' ⊢
    rcases hd' with hd' | hd'
    exacts [hold _ hd', (hold _ hd').symm.imp (fun e => by rwa [Prod.swap_swap] at e) id]
  refine h.isSphereSpine_star S' hrun (fun e => hr ?_) hsuf (fun d' hd'r hd' => ?_)
    (fun z' hz' => ?_) (fun d' hd' => ?_) hconn hχ ?_
  · simpa [e] using hr'.symm
  · obtain ⟨d, hd, e₁, e₂⟩ := exists_labelled_dart eW.symm hpsW hd'
    refine edge_mem_of_labels hρ' eL.symm e₁ e₂ (hval d ?_ hd)
    obtain ⟨z, hz, ez⟩ := List.mem_map.1 (hr' ▸ List.mem_map_of_mem hd'r :
      ρ' d'.1.1 ∈ r.map ρ)
    exact hρ (ez.trans e₁.symm) ▸ hz
  · obtain ⟨z, hz, ez⟩ : ∃ z, (z = x ∨ z = y) ∧ ρ' z' = ρ z := by
      rcases hz' with rfl | rfl
      exacts [⟨x, Or.inl rfl, hx⟩, ⟨y, Or.inr rfl, hy⟩]
    obtain ⟨d₁, d₂, hne, v₁, v₂, ⟨m₁, n₁⟩, m₂, n₂⟩ := hends z hz
    obtain ⟨c₁, hc₁, a₁, b₁⟩ := exists_labelled_dart eW hpsW' m₁
    obtain ⟨c₂, hc₂, a₂, b₂⟩ := exists_labelled_dart eW hpsW' m₂
    refine ⟨c₁, c₂, fun e => hne ?_, hρ' (a₁.trans ((congrArg ρ v₁).trans ez.symm)),
      hρ' (a₂.trans ((congrArg ρ v₂).trans ez.symm)),
      ⟨hc₁, fun e => n₁ (edge_mem_of_labels hρ eL a₁ b₁ e)⟩,
      hc₂, fun e => n₂ (edge_mem_of_labels hρ eL a₂ b₂ e)⟩
    subst e
    exact Subtype.ext (Prod.ext (hρ (a₁.symm.trans a₂)) (hρ (b₁.symm.trans b₂)))
  · obtain ⟨d, hd₀, e₁, e₂⟩ := exists_labelled_dart eW.symm hpsW (hsub hd')
    have hdL : d.edge ∈ pairEdges K (pairs (x :: r ++ [y])) :=
      edge_mem_of_labels hρ eL e₁.symm e₂.symm hd'
    have hends' : d.1.1 ∈ w.map π ∧ d.1.2 ∈ w.map π := (edge_mem_pairEdges.1 hd₀).elim
      mem_of_mem_sides fun e => (mem_of_mem_sides e).symm
    obtain ⟨p, hp, q, hq, hpq, ep, eq⟩ := exists_two_sides S hd hπ hD hends'.1 hends'.2
      (hin d hdL) (hin _ (by rwa [show (S.toMap.flip d).edge = d.edge from
        S.toMap.edge_flip_eq d]))
    have tr : ∀ {s : U × U}, s ∈ sides w → (d.1 = (π s.1, π s.2) ∨ d.1 = (π s.2, π s.1)) →
        (g s.1, g s.2) ∈ sides (w.map g) ∧ (d'.1 = (π' (g s.1), π' (g s.2)) ∨
          d'.1 = (π' (g s.2), π' (g s.1))) := fun {s} hs es => by
      refine ⟨by rw [sides_map]; exact List.mem_map.2 ⟨s, hs, rfl⟩, ?_⟩
      obtain ⟨hs₁, hs₂⟩ := mem_of_mem_sides hs
      refine es.imp (fun e => Prod.ext (hρ' ?_) (hρ' ?_)) fun e => Prod.ext (hρ' ?_) (hρ' ?_)
      all_goals simp only [hlab _ hs₁, hlab _ hs₂, ← e₁, ← e₂, e]
    exact h.face_mem_of_sides S' (tr hp ep).1 (tr hq eq).1
      (fun e => hpq (Prod.ext (hg (congrArg Prod.fst e)) (hg (congrArg Prod.snd e))))
      (tr hp ep).2 (tr hq eq).2
  · have hV : {z | OnSpine S.toMap (pairEdges K (sides (w.map π))) z} = {z | z ∈ w.map π} := by
      ext z
      refine (onSpine_pairEdges S hpsW).trans ⟨?_, fun hz => ?_⟩
      · rintro ⟨p, hp, rfl | rfl⟩
        exacts [(mem_of_mem_sides hp).1, (mem_of_mem_sides hp).2]
      · obtain ⟨⟨b, hb⟩, -⟩ := exists_mem_sides hz
        exact ⟨_, hb, Or.inl rfl⟩
    have hncard : {z | z ∈ (w.map g).map π'}.ncard = {z | z ∈ w.map π}.ncard := by
      rw [← Set.ncard_image_of_injective _ hρ', ← Set.ncard_image_of_injective _ hρ]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, ← List.mem_map, hW]
    have hedge : (pairEdges K' (sides ((w.map g).map π'))).ncard =
        (pairEdges K (sides (w.map π))).ncard := by
      rw [ncard_pairEdges hpsW' hρ', ncard_pairEdges hpsW hρ]
      congr 1
      ext z
      constructor <;> rintro ⟨p, hp, rfl⟩
      · obtain ⟨q, hq, eq⟩ := List.mem_map.1 (eW ▸ List.mem_map.2 ⟨p, hp, rfl⟩ :
          (ρ' p.1, ρ' p.2) ∈ (sides (w.map π)).map fun p => (ρ p.1, ρ p.2))
        exact ⟨q, hq, congrArg (fun z => s(z.1, z.2)) eq⟩
      · obtain ⟨q, hq, eq⟩ := List.mem_map.1 (eW.symm ▸ List.mem_map.2 ⟨p, hp, rfl⟩ :
          (ρ p.1, ρ p.2) ∈ (sides ((w.map g).map π')).map fun p => (ρ' p.1, ρ' p.2))
        exact ⟨q, hq, congrArg (fun z => s(z.1, z.2)) eq⟩
    have := hs.card_eq
    rw [natCard_notMem_range_inl, Nat.card_coe_set_eq] at this
    change {z | OnSpine S.toMap (pairEdges K (sides (w.map π))) z}.ncard + _ = _ at this
    rw [hV] at this
    rw [hncard, hedge]
    exact this

end ShortProofs.TuraevViroExtended
