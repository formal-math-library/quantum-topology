/-
The two erasures of a decomposition with a triangle between two slid trees.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorSpheres
import Canon.Lemmas.StringNet.EdgeErasureLift

/-!
# The two erasures of a slide

From a decomposition with a triangle and three branches, with first sides at the two 2-cells of
`L` and colours that leave them ordinary, the edges of `L` and of `Q` can be erased compatibly,
and the two results are the tree spheres of the two shapes.

## Main results

* `exists_eraseCompatible`: first sides below given first sides.
* `exists_slideErasures`: the two erasures.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory StringNet TreeShape

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- Given first sides that are the two darts of the edge on its 2-cells, there are compatible
first sides after the erasure. -/
theorem exists_eraseCompatible {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} (he : M.IsEdgeErasure M' ι d)
    (o : Orientation M) {base : F → D} (hb : ∀ f, M.face (base f) = f)
    (h₁ : base (M.face d) = d) (h₂ : base (M.face (M.flip d)) = M.flip d) :
    ∃ base' : F' → D', EraseCompatible M M' ι d o (restrictOrientation he o) base base' := by
  have H : ∀ f', ∃ z, M'.face z = f' ∧
      (ι z = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι z)) = ι z) := by
    intro f'
    by_cases hf : f' = he.faceMap (M.face d)
    · exact ⟨_, (face_choose_next he).trans hf.symm, Or.inl (exists_next_eq he).choose_spec⟩
    · obtain ⟨x, rfl⟩ := M'.face_surjective f'
      obtain ⟨h3, h4⟩ := face_ι_ne_of_ne_faceMap he (x := x) hf
      obtain ⟨z, hz⟩ := he.exists_eq (y := base (M.face (ι x)))
        (fun h => h3 (by rw [← hb (M.face (ι x)), h]))
        (fun h => h4 (by rw [← hb (M.face (ι x)), h]))
      refine ⟨z, ?_, Or.inr ?_⟩
      · rw [← he.faceMap_face, hz, hb, he.faceMap_face]
      · rw [hz, hb]
  exact ⟨fun f' => (H f').choose, he, fun _ => rfl, h₁, h₂, fun f' => (H f').choose_spec.1,
    fun f' => (H f').choose_spec.2⟩

/-- Colours that leave the two cells of an edge ordinary pass to its erasure. -/
theorem exists_colour_faceMap {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} (he : M.IsEdgeErasure M' ι d)
    {α : Type*} (Y : F → Option α) (h₁ : Y (M.face d) = none)
    (h₂ : Y (M.face (M.flip d)) = none) :
    ∃ Y' : F' → Option α, ∀ f, Y' (he.faceMap f) = Y f := by
  refine ⟨Y ∘ Function.surjInv he.faceMap_surjective, fun f => ?_⟩
  rcases (he.faceMap_eq_iff _ _).1 (Function.surjInv_eq he.faceMap_surjective (he.faceMap f))
    with h | ⟨hg, hf⟩
  · exact congrArg Y h
  · have key : ∀ g, (g = M.face d ∨ g = M.face (M.flip d)) → Y g = none := fun g hg =>
      hg.elim (fun h => h ▸ h₁) fun h => h ▸ h₂
    exact (key _ hg).trans (key _ hf).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : Orientation M} {base : F → D}
  {a r c : TreeShape} {L P Q : D}

open Classical in
/-- **The two erasures of a slide**, with all the data that the associator on states needs. -/
theorem exists_slideErasures (hΔ : walk M (M.flip L) = [M.flip L, P, Q])
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len (r.len (c.len 0 + 1) + 1) + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) = M.flip P)
    (ha : a.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip ((M.rot⁻¹ * M.flip) L))
    (hr : r.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip ((M.rot⁻¹ * M.flip) (M.flip Q)))
    (hc : c.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip ((M.rot⁻¹ * M.flip) (M.flip P)))
    (hd : ∀ i ∈ branchLeaves M a r c L P Q, walk M (M.flip i) = [M.flip i])
    (hcov : ∀ f, f = M.face L ∨ f = M.face (M.flip L) ∨
      ∃ i ∈ branchLeaves M a r c L P Q, M.face (M.flip i) = f)
    (hnd : (M.vert (M.flip L) :: M.vert (M.flip P) :: branchEnds M a r c L P Q).Nodup)
    (hfar : ∀ p, p ∈ M.vert (M.flip L) :: M.vert (M.flip P) :: branchEnds M a r c L P Q ↔
      p ≠ M.vert L)
    (hne : M.face L ≠ M.face (M.flip L))
    (hb : ∀ f, M.face (base f) = f) (hbL : base (M.face L) = L)
    (hbl : base (M.face (M.flip L)) = M.flip L) (Y : F → Option (Center C))
    (hYL : Y (M.face L) = none) (hYl : Y (M.face (M.flip L)) = none) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁) (ι₁ : D₁ → D)
      (o₁ : Orientation M₁) (base₁ : F₁ → D₁) (Y₁ : F₁ → Option (Center C))
      (hc₁ : EraseCompatible M M₁ ι₁ (M.flip L) o o₁ base base₁)
      (D₂ V₂ E₂ F₂ : Type t) (_ : Finite D₂) (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂) (ι₂ : D₂ → D)
      (o₂ : Orientation M₂) (baseB : F → D) (base₂ base₂' : F₂ → D₂)
      (Y₂ : F₂ → Option (Center C)) (hc₂ : EraseCompatible M M₂ ι₂ Q o o₂ baseB base₂),
      (∀ f, Y₁ (hc₁.1.faceMap f) = Y f) ∧ (∀ f, Y₂ (hc₂.1.faceMap f) = Y f) ∧
      IsTreeSphere M₁ base₁ Y₁ (hc₁.1.faceMap (M.face (M.flip L))) (spike (spike a r) c) ∧
      IsTreeSphere M₂ base₂' Y₂ (hc₂.1.faceMap (M.face Q)) (spike a (spike r c)) ∧
      ι₂ (base₂' (hc₂.1.faceMap (M.face Q))) = L ∧
      (∀ f, Y f ≠ none → base f = baseB f) ∧
      (∀ f, f ≠ M.face Q → f ≠ M.face (M.flip Q) → base f = baseB f) ∧
      ∀ f, Y₂ f ≠ none → base₂ f = base₂' f := by
  set s := ⇑(M.rot⁻¹ * M.flip) with hs
  obtain ⟨hP₁, hQ₁, hQl, -⟩ := steps_triangle hΔ
  obtain ⟨hvP, hvQ⟩ := vert_triangle hΔ
  have hfQ : M.face Q = M.face (M.flip L) :=
    (M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]; exact hQl⟩
  have hfq : M.face (M.flip Q) = M.face L := by
    refine ((M.face_eq_iff _ _).2 ⟨(a.len 0 + 1 : ℕ), ?_⟩).symm
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    exact (Function.iterate_succ_apply s _ L).trans ((a.iterate_len s 0 (s L)).trans hQ)
  have hvL : M.vert (M.flip L) ≠ M.vert L := (hfar _).1 List.mem_cons_self
  have hvQ' : M.vert Q ≠ M.vert (M.flip Q) := by
    rw [hvQ, ← hQ₁, ← vert_flip_eq_vert_next]
    exact fun h => (List.nodup_cons.1 hnd).1 (List.mem_cons.2 (Or.inl h.symm))
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, ι₁, he₁⟩ := M.exists_isEdgeErasure (d := M.flip L)
    (by rwa [M.flip_flip]) (by rw [M.flip_flip]; exact hne.symm)
  obtain ⟨base₁, hc₁⟩ := exists_eraseCompatible he₁ o hb hbl (by rwa [M.flip_flip])
  obtain ⟨Y₁, hY₁⟩ := exists_colour_faceMap he₁ Y hYl (by rwa [M.flip_flip])
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, ι₂, he₂⟩ := M.exists_isEdgeErasure hvQ'
    (by rw [hfQ, hfq]; exact hne.symm)
  set baseB := Function.update (Function.update base (M.face Q) Q) (M.face (M.flip Q)) (M.flip Q)
    with hB
  have hoff : ∀ f, f ≠ M.face Q → f ≠ M.face (M.flip Q) → base f = baseB f := fun f h₁ h₂ => by
    rw [hB, Function.update_of_ne h₂, Function.update_of_ne h₁]
  have hbB : ∀ f, M.face (baseB f) = f := fun f => by
    by_cases h₂ : f = M.face (M.flip Q)
    · rw [hB, h₂, Function.update_self]
    · by_cases h₁ : f = M.face Q
      · rw [hB, Function.update_of_ne h₂, h₁, Function.update_self]
      · rw [← hoff f h₁ h₂, hb]
  obtain ⟨base₂, hc₂⟩ := exists_eraseCompatible he₂ o hbB
    (by rw [hB, Function.update_of_ne he₂.face_ne, Function.update_self])
    (by rw [hB, Function.update_self])
  have hQn : Y (M.face Q) = none := hfQ ▸ hYl
  have hqn : Y (M.face (M.flip Q)) = none := hfq ▸ hYL
  obtain ⟨Y₂, hY₂⟩ := exists_colour_faceMap he₂ Y hQn hqn
  obtain ⟨z, hz⟩ := he₂.exists_eq (y := L) (fun h => hne (by rw [← hfQ, ← h]))
    (fun h => hvL (by rw [← hvQ, ← h]))
  have hzf : M₂.face z = he₂.faceMap (M.face Q) := by
    rw [← he₂.faceMap_face, hz]
    exact (he₂.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr hfq.symm, Or.inl rfl⟩)
  have hn₂ : Y₂ (he₂.faceMap (M.face Q)) = none := (hY₂ _).trans hQn
  refine ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, ι₁, _, base₁, Y₁, hc₁, D₂, V₂, E₂, F₂, ‹_›, M₂, ι₂, _, baseB,
    base₂, Function.update base₂ (he₂.faceMap (M.face Q)) z, Y₂, hc₂, hY₁, hY₂, ?_, ?_, ?_, ?_,
    hoff, ?_⟩
  · exact isTreeSphere_nested hΔ hn hQ hP ha hr hc hd hcov hnd hfar hc₁ ((hY₁ _).trans hYl) rfl
  · refine isTreeSphere_beside hΔ hn hQ hP ha hr hc hd hcov hnd hfar hc₂ (fun f => ?_) hn₂ rfl
      (by rw [Function.update_self, hz])
    by_cases hf : f = he₂.faceMap (M.face Q)
    · rw [hf, Function.update_self, hzf]
    · rw [Function.update_of_ne hf, hc₂.2.2.2.2.1]
  · rw [Function.update_self, hz]
  · exact fun f hf => hoff f (fun h => hf (h ▸ hQn)) fun h => hf (h ▸ hqn)
  · intro f hf
    rw [Function.update_of_ne fun h => hf (by rw [h]; exact hn₂)]

end ShortProofs.TuraevViroExtended
