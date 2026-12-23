import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SlicedValue
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourLifts
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandReversal
import Canon.Other.Proofs.Knot.Diagram.Components

/-!
# The numbers of a numbered diagram are connected

A finer colouring of a word whose labels are those of the components of its link has one colour on
each component, so there are no more colours than labels, and no two colours over one label.

## Main results

* `Canon.SlicedTangle.IsComponentLabelled.colourConnected`
* `Canon.SlicedTangle.IsNumberedDiagram.colourConnected`
-/

noncomputable section

namespace Canon

namespace LinkDiagram

variable {D : LinkDiagram} {κ : Type} [D.Colouring κ]

/-- Slots on one component have one colour. -/
theorem colour_eq_of_componentOf_eq {x y : Fin D.numCrossings × Fin 4}
    (h : D.componentOf x = D.componentOf y) : D.colour x = D.colour y := by
  have h' := D.componentOf_eq_iff.1 h
  clear h
  induction h' with
  | rel a b hab =>
    rcases hab with rfl | rfl
    · exact (D.colour_edge a).symm
    · exact (Colouring.colour_opposite a).symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The colours of the slots and free circles are the colours of the components. -/
theorem exists_componentColour (D : LinkDiagram) [D.Colouring κ] :
    ∃ φ : D.Component → κ, ∀ k,
      ((∃ y, D.colour y = k) ∨ k ∈ D.circleColours) → ∃ p, φ p = k := by
  have hex : ∀ S : {S // S ∈ Finset.univ.image D.componentSlots},
      ∃ x, D.componentOf x = Sum.inl S := fun ⟨S, hS⟩ => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
    exact ⟨x, rfl⟩
  choose slot hslot using hex
  refine ⟨Sum.elim (fun S => D.colour (slot S)) Colouring.circleColour, ?_⟩
  rintro k (⟨y, rfl⟩ | hk)
  · exact ⟨D.componentOf y, colour_eq_of_componentOf_eq (hslot _)⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hk
    exact ⟨Sum.inr i, rfl⟩

/-- A diagram has as many components as it has sets of slots on one component and free circles. -/
theorem card_component (D : LinkDiagram) :
    Fintype.card D.Component = D.toUnorientedDiagram.numComponents := by
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  rfl

end LinkDiagram

namespace SlicedTangle

variable {κ : Type} {κ' : Type*}

/-- New colours leave the number of components of the drawn link alone. -/
theorem numComponents_linkDiagram_colourStrands (g : κ → κ')
    (d : SlicedTangle κ (NoCoupon κ) [] []) :
    (d.colourStrands g : SlicedTangle κ' (NoCoupon κ') [] []).linkDiagram.numComponents =
      d.linkDiagram.numComponents := by
  obtain ⟨i, hlab, -⟩ := d.exists_colouredValue
  let := i
  rw [colourStrands_eq_redirect]
  obtain ⟨e, -, hfree, -, hedge⟩ := linkDiagram_redirect g (fun _ => false) d
    (fun c => d.linkDiagram.colour (c, 1)) (fun c => d.linkDiagram.colour (c, 0)) hlab
  have hedge' : ∀ x, Equiv.prodCongr e (Equiv.refl (Fin 4)) (d.linkDiagram.edge x) =
      (d.redirect g fun _ => false).linkDiagram.edge (Equiv.prodCongr e (Equiv.refl (Fin 4)) x) :=
    fun x => by simpa [Prod.map] using (hedge x).symm
  refine (congrArg₂ (· + ·) (numClassesUnder_congr _ hedge' fun _ => rfl) hfree).symm

variable {m : ℕ} {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []}

/-- Labels that are those of the components admit no finer colouring with two colours over one
label. -/
theorem IsComponentLabelled.colourConnected (h : d.IsComponentLabelled) :
    ColourConnected d.slices := by
  intro κ₁ f v hv hrec
  let d₁ : SlicedTangle κ₁ (NoCoupon κ₁) [] [] := ⟨v, hv⟩
  have hd : (d₁.colourStrands f : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) = d :=
    SlicedTangle.ext hrec
  have hn : d₁.linkDiagram.numComponents = m := by
    rw [← numComponents_linkDiagram_colourStrands f d₁, hd]
    exact h.1
  obtain ⟨i, -, hocc, -⟩ := d₁.exists_colouredValue
  let := i
  obtain ⟨φ, hφ⟩ := d₁.linkDiagram.exists_componentColour
  have key : ∀ x ∈ v, ∀ a ∈ x.src ++ x.tgt, ∃ p, φ p = a.1 := fun x hx a ha =>
    hφ _ (hocc x hx a ha)
  have hsurj : Function.Surjective (f ∘ φ) := fun j => by
    obtain ⟨x, hx, a, ha, rfl⟩ := h.2 j
    rw [← hd] at hx
    obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.1 hx
    rw [Slice.src_colourStrands, Slice.tgt_colourStrands, ← List.map_append] at ha
    obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.1 ha
    obtain ⟨p, hp⟩ := key x₁ hx₁ a₁ ha₁
    exact ⟨p, congrArg f hp⟩
  have hinj := ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨hsurj, by rw [LinkDiagram.card_component, Fintype.card_fin]; exact hn⟩).injective
  intro x hx a ha y hy b hb hab
  obtain ⟨p, hp⟩ := key x hx a (List.mem_append_right _ ha)
  obtain ⟨q, hq⟩ := key y hy b (List.mem_append_right _ hb)
  rw [← hp, ← hq]
  exact congrArg φ (hinj (show f (φ p) = f (φ q) by rw [hp, hq, hab]))

/-- The numbers of a numbered diagram admit no finer colouring with two colours over one
number. -/
theorem IsNumberedDiagram.colourConnected {F : SpatialFramedLink}
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (h : d.IsNumberedDiagram) : ColourConnected d.slices :=
  h.isComponentLabelled.colourConnected

end SlicedTangle

end Canon
