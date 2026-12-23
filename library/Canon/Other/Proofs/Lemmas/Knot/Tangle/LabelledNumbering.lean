import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedConnected
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal

/-!
# Diagrams labelled by components become numbered diagrams

A diagram whose labels are those of the components of its link, drawn for a framed link, becomes a
numbered diagram of that link when its labels are renamed by a bijection with the numbers of the
components.

## Main results

* `Canon.SlicedTangle.linkDiagram_colourStrands_isIso`
* `Canon.SlicedTangle.IsComponentLabelled.exists_isNumberedDiagram`
-/

noncomputable section

namespace Canon

namespace SlicedTangle

variable {κ : Type} {κ' : Type} {μ : Type}

/-- New colours leave the code of the drawn link alone, up to the numbering of its crossings. -/
theorem linkDiagram_colourStrands_isIso (g : κ → κ') (d : SlicedTangle κ (NoCoupon κ) [] []) :
    d.linkDiagram.IsIso (d.colourStrands g : SlicedTangle κ' (NoCoupon κ') [] []).linkDiagram := by
  obtain ⟨i, hlab, -⟩ := d.exists_colouredValue
  let := i
  rw [colourStrands_eq_redirect]
  obtain ⟨e, -, hfree, hpos, hedge⟩ := linkDiagram_redirect g (fun _ => false) d
    (fun c => d.linkDiagram.colour (c, 1)) (fun c => d.linkDiagram.colour (c, 0)) hlab
  exact ⟨hfree, e, fun c => by simpa using hpos c, fun x => by simpa [Prod.map] using (hedge x).symm⟩

/-- New colours given twice are new colours given once. -/
theorem Slice.colourStrands_colourStrands (f : κ → κ') (g : κ' → μ) (x : Slice κ (NoCoupon κ)) :
    ((x.colourStrands f : Slice κ' (NoCoupon κ')).colourStrands g : Slice μ (NoCoupon μ)) =
      x.colourStrands (g ∘ f) := by
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [Slice.colourStrands, Generator.colourStrands, Prod.map]

/-- Only the colours on the ends of a slice matter. -/
theorem Slice.colourStrands_congr {f g : κ → κ'} {x : Slice κ (NoCoupon κ)}
    (h : ∀ a ∈ x.src ++ x.tgt, f a.1 = g a.1) :
    (x.colourStrands f : Slice κ' (NoCoupon κ')) = x.colourStrands g := by
  have hp : ∀ a ∈ x.src ++ x.tgt, Prod.map f _root_.id a = Prod.map g _root_.id a := fun a ha =>
    Prod.ext (h a ha) rfl
  obtain ⟨l, x, r⟩ := x
  have hl : l.map (Prod.map f _root_.id) = l.map (Prod.map g _root_.id) :=
    List.map_congr_left fun a ha => hp a (by simp [Slice.src, ha])
  have hr : r.map (Prod.map f _root_.id) = r.map (Prod.map g _root_.id) :=
    List.map_congr_left fun a ha => hp a (by simp [Slice.src, ha])
  cases x with
  | coupon box => exact nomatch box
  | crossing a b o =>
    simp only [Slice.colourStrands, Generator.colourStrands, hl, hr,
      hp a (by simp [Slice.src, Generator.src]), hp b (by simp [Slice.src, Generator.src])]
  | cup a =>
    simp only [Slice.colourStrands, Generator.colourStrands, hl, hr,
      hp a (by simp [Slice.tgt, Generator.tgt])]
  | cap a =>
    simp only [Slice.colourStrands, Generator.colourStrands, hl, hr,
      hp a (by simp [Slice.src, Generator.src])]

/-- Two colourings of one line give a line coloured by pairs. -/
theorem exists_pairedEnds : ∀ {l : List (TangleEnd κ)} {l' : List (TangleEnd κ')},
    l.map (Prod.map (fun _ => ()) _root_.id) = l'.map (Prod.map (fun _ => ()) _root_.id) →
      ∃ L : List (TangleEnd (κ × κ')), L.map (Prod.map Prod.fst _root_.id) = l ∧
        L.map (Prod.map Prod.snd _root_.id) = l'
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, d) :: l, (a', d') :: l', h => by
    simp only [List.map_cons, List.cons.injEq, Prod.map, Prod.mk.injEq, id_eq, true_and] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨L, rfl, rfl⟩ := exists_pairedEnds h
    exact ⟨((a, a'), d) :: L, rfl, rfl⟩

/-- Two colourings of one slice give a slice coloured by pairs. -/
theorem exists_pairedSlice {x : Slice κ (NoCoupon κ)} {y : Slice κ' (NoCoupon κ')}
    (h : (x.colourStrands (fun _ => ()) : Slice Unit (NoCoupon Unit)) =
      y.colourStrands fun _ => ()) :
    ∃ z : Slice (κ × κ') (NoCoupon (κ × κ')), z.colourStrands Prod.fst = x ∧
      z.colourStrands Prod.snd = y := by
  obtain ⟨l, g, r⟩ := x
  obtain ⟨l', g', r'⟩ := y
  simp only [Slice.colourStrands, Slice.mk.injEq] at h
  obtain ⟨L, rfl, rfl⟩ := exists_pairedEnds h.1
  obtain ⟨R, rfl, rfl⟩ := exists_pairedEnds h.2.2
  have hg := h.2.1
  cases g with
  | coupon box => exact nomatch box
  | crossing a b o =>
    cases g' with
    | coupon box => exact nomatch box
    | crossing a' b' o' =>
      obtain ⟨u, d⟩ := a
      obtain ⟨v, e⟩ := b
      obtain ⟨u', d'⟩ := a'
      obtain ⟨v', e'⟩ := b'
      simp [Generator.colourStrands] at hg
      obtain ⟨rfl, rfl, rfl⟩ := hg
      exact ⟨⟨L, .crossing ((u, u'), d) ((v, v'), e) o, R⟩, rfl, rfl⟩
    | _ => simp [Generator.colourStrands] at hg
  | cup a =>
    cases g' with
    | coupon box => exact nomatch box
    | cup a' =>
      obtain ⟨u, d⟩ := a
      obtain ⟨u', d'⟩ := a'
      simp [Generator.colourStrands] at hg
      subst hg
      exact ⟨⟨L, .cup ((u, u'), d), R⟩, rfl, rfl⟩
    | _ => simp [Generator.colourStrands] at hg
  | cap a =>
    cases g' with
    | coupon box => exact nomatch box
    | cap a' =>
      obtain ⟨u, d⟩ := a
      obtain ⟨u', d'⟩ := a'
      simp [Generator.colourStrands] at hg
      subst hg
      exact ⟨⟨L, .cap ((u, u'), d), R⟩, rfl, rfl⟩
    | _ => simp [Generator.colourStrands] at hg

/-- Two colourings of one word give a word coloured by pairs. -/
theorem exists_pairedWord : ∀ {w : List (Slice κ (NoCoupon κ))}
    {w' : List (Slice κ' (NoCoupon κ'))},
    recolour (fun _ => ()) w = recolour (fun _ => ()) w' →
      ∃ v : List (Slice (κ × κ') (NoCoupon (κ × κ'))), recolour Prod.fst v = w ∧
        recolour Prod.snd v = w'
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: w, y :: w', h => by
    simp only [recolour, List.map_cons, List.cons.injEq] at h
    obtain ⟨z, rfl, rfl⟩ := exists_pairedSlice h.1
    obtain ⟨v, rfl, rfl⟩ := exists_pairedWord h.2
    exact ⟨z :: v, rfl, rfl⟩

/-- A word coloured by pairs is a path when both of its colourings are. -/
theorem isPath_of_pairs : ∀ {v : List (Slice (κ × κ') (NoCoupon (κ × κ')))}
    {s t : List (TangleEnd (κ × κ'))},
    IsPath (s.map (Prod.map Prod.fst _root_.id)) (recolour Prod.fst v)
        (t.map (Prod.map Prod.fst _root_.id)) →
      IsPath (s.map (Prod.map Prod.snd _root_.id)) (recolour Prod.snd v)
        (t.map (Prod.map Prod.snd _root_.id)) → IsPath s v t := by
  have key : ∀ {s t : List (TangleEnd (κ × κ'))},
      s.map (Prod.map Prod.fst _root_.id) = t.map (Prod.map Prod.fst _root_.id) →
        s.map (Prod.map Prod.snd _root_.id) = t.map (Prod.map Prod.snd _root_.id) → s = t := by
    intro s t h₁ h₂
    have hl : s.length = t.length := by simpa using congrArg List.length h₁
    refine List.ext_getElem hl fun i hi hi' => ?_
    have a := List.getElem_of_eq h₁ (i := i) (by simpa using hi)
    have b := List.getElem_of_eq h₂ (i := i) (by simpa using hi)
    simp only [List.getElem_map, Prod.map, Prod.mk.injEq, id_eq] at a b
    exact Prod.ext (Prod.ext a.1 b.1) a.2
  intro v
  induction v with
  | nil => exact fun h₁ h₂ => key h₁ h₂
  | cons x v ih =>
    intro s t h₁ h₂
    obtain ⟨h₁, h₁'⟩ := h₁
    obtain ⟨h₂, h₂'⟩ := h₂
    rw [Slice.src_colourStrands] at h₁ h₂
    rw [Slice.tgt_colourStrands] at h₁' h₂'
    exact ⟨key h₁ h₂, ih h₁' h₂'⟩

/-- In a path from the empty line every end is one that an earlier event leaves. -/
theorem exists_mem_tgt : ∀ {w : List (Slice κ (NoCoupon κ))} {s t : List (TangleEnd κ)},
    IsPath s w t → ∀ x ∈ w, ∀ a ∈ x.src ++ x.tgt, a ∈ s ∨ ∃ y ∈ w, a ∈ y.tgt
  | [], _, _, _, x, hx, _, _ => absurd hx List.not_mem_nil
  | z :: w, s, t, ⟨hs, hw⟩, x, hx, a, ha => by
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases List.mem_append.1 ha with ha | ha
      · exact Or.inl (hs ▸ ha)
      · exact Or.inr ⟨x, List.mem_cons_self .., ha⟩
    · rcases exists_mem_tgt hw x hx a ha with h | ⟨y, hy, h⟩
      · exact Or.inr ⟨z, List.mem_cons_self .., h⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- A diagram labelled by the components of its link, drawn for a framed link, is a numbered
diagram of it once each label is renamed to the number of its component. -/
theorem IsComponentLabelled.exists_isNumberedDiagram {m : ℕ}
    {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []} (hd : d.IsComponentLabelled)
    {L : SpatialFramedLink} (hL : d.linkDiagram.RepresentsFramed L) :
    ∃ σ : Fin m ≃ Fin L.numComponents,
      (d.colourStrands σ : SlicedTangle _ (NoCoupon (Fin L.numComponents)) [] []).IsNumberedDiagram := by
  obtain ⟨d₁, hd₁, hu⟩ := SlicedTangle.exists_isNumberedDiagram
    (hL.of_isIso (linkDiagram_colourStrands_isIso (fun _ => ()) d))
  have hn : m = L.numComponents := by
    obtain ⟨M, hM, e, -⟩ := hL
    exact (hd.1.symm.trans hM.numComponents_eq).trans (Fin.equiv_iff_eq.1 ⟨e⟩)
  obtain ⟨v, hv₁, hv₂⟩ := exists_pairedWord (w := d.slices) (w' := d₁.slices)
    (congrArg SlicedTangle.slices hu).symm
  have hv : IsPath [] v [] := isPath_of_pairs (s := []) (t := [])
    (hv₁.symm ▸ d.isPath) (hv₂.symm ▸ d₁.isPath)
  have tgt : ∀ x ∈ v, ∀ a ∈ x.src ++ x.tgt, ∃ y ∈ v, a ∈ y.tgt := fun x hx a ha =>
    (exists_mem_tgt hv x hx a ha).resolve_left List.not_mem_nil
  have occ : ∀ i, ∃ x ∈ v, ∃ a ∈ x.src ++ x.tgt, a.1.1 = i := fun i => by
    obtain ⟨x, hx, a, ha, rfl⟩ := hd.2 i
    rw [← hv₁] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    rw [Slice.src_colourStrands, Slice.tgt_colourStrands, ← List.map_append] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨z, hz, b, hb, rfl⟩
  choose xo hxo ao hao hfst using occ
  let σ : Fin m → Fin L.numComponents := fun i => (ao i).1.2
  have hσ : ∀ x ∈ v, ∀ a ∈ x.src ++ x.tgt, σ a.1.1 = a.1.2 := fun x hx a ha => by
    obtain ⟨y, hy, h⟩ := tgt x hx a ha
    obtain ⟨y', hy', h'⟩ := tgt _ (hxo a.1.1) _ (hao a.1.1)
    exact congrArg Prod.snd
      (hd.colourConnected Prod.fst v hv hv₁ y' hy' _ h' y hy a h (hfst a.1.1))
  have heq : (d.colourStrands σ : SlicedTangle _ (NoCoupon (Fin L.numComponents)) [] []) = d₁ := by
    refine SlicedTangle.ext ?_
    show d.slices.map _ = d₁.slices
    rw [← hv₁, ← hv₂, List.map_map]
    exact List.map_congr_left fun x hx =>
      (Slice.colourStrands_colourStrands _ _ x).trans (Slice.colourStrands_congr (hσ x hx))
  have hsurj : Function.Surjective σ := fun j => by
    obtain ⟨-, hocc⟩ := hd₁.isComponentLabelled
    obtain ⟨x, hx, a, ha, rfl⟩ := hocc j
    rw [← hv₂] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    rw [Slice.src_colourStrands, Slice.tgt_colourStrands, ← List.map_append] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨b.1.1, hσ z hz b hb⟩
  refine ⟨Equiv.ofBijective σ ((Fintype.bijective_iff_surjective_and_card σ).2
    ⟨hsurj, by simp [hn]⟩), ?_⟩
  show (d.colourStrands σ : SlicedTangle _ (NoCoupon (Fin L.numComponents)) [] []).IsNumberedDiagram
  rw [heq]
  exact hd₁

end SlicedTangle

end Canon
