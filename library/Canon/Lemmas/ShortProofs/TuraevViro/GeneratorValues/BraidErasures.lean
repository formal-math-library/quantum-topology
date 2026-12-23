/-
The two erasures of a decomposition with two edges to a branch on either side of its neighbour.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorErasures
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidSpheres

/-!
# The two erasures of a braiding

From a decomposition with two edges `K` and `L` to one branch on either side of its neighbour,
with first sides at `K` and `K'` and colours that leave their 2-cells ordinary, the edges of `L`
and of `K` can be erased compatibly, and the two results are the tree spheres with the two orders
of the branches.

## Main results

* `exists_braidErasures`: the two erasures.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory StringNet TreeShape

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {C : Type u}
  [Category.{v} C] [MonoidalCategory C] {o : Orientation M} {base : F → D}
  {b c a : TreeShape} {K L U : D}

open Classical in
/-- **The two erasures of a braiding**, with all the data that the braiding on string nets
needs. -/
theorem exists_braidErasures
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) K = b.len (a.len 0 + 1) + 1)
    (hL : b.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) K) = M.flip L)
    (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip K) = c.len 2 + 2)
    (hU : (M.rot⁻¹ * M.flip) (M.flip K) = U)
    (hU' : c.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) U) = M.flip U)
    (hl : (M.rot⁻¹ * M.flip) (M.flip U) = L)
    (hb₀ : b.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip ((M.rot⁻¹ * M.flip) K))
    (hc₀ : c.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip ((M.rot⁻¹ * M.flip) U))
    (ha₀ : a.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip ((M.rot⁻¹ * M.flip) (M.flip L)))
    (hd : ∀ i ∈ crossingLeaves M b c a K L U, walk M (M.flip i) = [M.flip i])
    (hcov : ∀ f, f = M.face K ∨ f = M.face (M.flip K) ∨
      ∃ i ∈ crossingLeaves M b c a K L U, M.face (M.flip i) = f)
    (hnd : (M.vert (M.flip K) :: M.vert (M.flip U) :: crossingEnds M b c a K L U).Nodup)
    (hfar : ∀ p, p ∈ M.vert (M.flip K) :: M.vert (M.flip U) :: crossingEnds M b c a K L U ↔
      p ≠ M.vert K)
    (hne : M.face K ≠ M.face (M.flip K)) (hb : ∀ f, M.face (base f) = f)
    (hbK : base (M.face K) = K) (hbk : base (M.face (M.flip K)) = M.flip K)
    (Y : F → Option (Center C)) (hYK : Y (M.face K) = none) (hYk : Y (M.face (M.flip K)) = none) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁) (ι₁ : D₁ → D)
      (o₁ : Orientation M₁) (baseB : F → D) (base₁ base₁' : F₁ → D₁)
      (Y₁ : F₁ → Option (Center C)) (hc₁ : EraseCompatible M M₁ ι₁ L o o₁ baseB base₁)
      (D₂ V₂ E₂ F₂ : Type t) (_ : Finite D₂) (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂) (ι₂ : D₂ → D)
      (o₂ : Orientation M₂) (base₂ : F₂ → D₂) (Y₂ : F₂ → Option (Center C))
      (hc₂ : EraseCompatible M M₂ ι₂ (M.flip K) o o₂ base base₂),
      (∀ f, Y₁ (hc₁.1.faceMap f) = Y f) ∧ (∀ f, Y₂ (hc₂.1.faceMap f) = Y f) ∧
      IsTreeSphere M₁ base₁' Y₁ (hc₁.1.faceMap (M.face L)) (spike b (spike c a)) ∧
      IsTreeSphere M₂ base₂ Y₂ (hc₂.1.faceMap (M.face (M.flip K))) (spike c (spike b a)) ∧
      ι₁ (base₁' (hc₁.1.faceMap (M.face L))) = K ∧
      (∀ f, Y f ≠ none → base f = baseB f) ∧
      (∀ f, f ≠ M.face L → f ≠ M.face (M.flip L) → base f = baseB f) ∧
      ∀ f, Y₁ f ≠ none → base₁ f = base₁' f := by
  obtain ⟨-, hvL, hvl, hfL, hfl⟩ := vert_crossing hn hL hm hU hU' hl
  have hvK : M.vert (M.flip K) ≠ M.vert K := (hfar _).1 List.mem_cons_self
  have hvL' : M.vert L ≠ M.vert (M.flip L) := by rw [hvL, hvl]; exact hvK.symm
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, ι₂, he₂⟩ := M.exists_isEdgeErasure (d := M.flip K)
    (by rwa [M.flip_flip]) (by rw [M.flip_flip]; exact hne.symm)
  obtain ⟨base₂, hc₂⟩ := exists_eraseCompatible he₂ o hb hbk (by rwa [M.flip_flip])
  obtain ⟨Y₂, hY₂⟩ := exists_colour_faceMap he₂ Y hYk (by rwa [M.flip_flip])
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, ι₁, he₁⟩ := M.exists_isEdgeErasure hvL'
    (by rw [hfL, hfl]; exact hne.symm)
  set baseB := Function.update (Function.update base (M.face L) L) (M.face (M.flip L)) (M.flip L)
    with hB
  have hoff : ∀ f, f ≠ M.face L → f ≠ M.face (M.flip L) → base f = baseB f := fun f h₁ h₂ => by
    rw [hB, Function.update_of_ne h₂, Function.update_of_ne h₁]
  have hbB : ∀ f, M.face (baseB f) = f := fun f => by
    by_cases h₂ : f = M.face (M.flip L)
    · rw [hB, h₂, Function.update_self]
    · by_cases h₁ : f = M.face L
      · rw [hB, Function.update_of_ne h₂, h₁, Function.update_self]
      · rw [← hoff f h₁ h₂, hb]
  obtain ⟨base₁, hc₁⟩ := exists_eraseCompatible he₁ o hbB
    (by rw [hB, Function.update_of_ne he₁.face_ne, Function.update_self])
    (by rw [hB, Function.update_self])
  have hLn : Y (M.face L) = none := hfL ▸ hYk
  have hln : Y (M.face (M.flip L)) = none := hfl ▸ hYK
  obtain ⟨Y₁, hY₁⟩ := exists_colour_faceMap he₁ Y hLn hln
  obtain ⟨z, hz⟩ := he₁.exists_eq (y := K) (fun h => hne (by rw [← hfL, ← h]))
    (fun h => hvK (by rw [← hvl, ← h]))
  have hzf : M₁.face z = he₁.faceMap (M.face L) := by
    rw [← he₁.faceMap_face, hz]
    exact (he₁.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr hfl.symm, Or.inl rfl⟩)
  have hn₁ : Y₁ (he₁.faceMap (M.face L)) = none := (hY₁ _).trans hLn
  refine ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, ι₁, _, baseB, base₁,
    Function.update base₁ (he₁.faceMap (M.face L)) z, Y₁, hc₁, D₂, V₂, E₂, F₂, ‹_›, M₂, ι₂, _,
    base₂, Y₂, hc₂, hY₁, hY₂, ?_, ?_, ?_, ?_, hoff, ?_⟩
  · refine isTreeSphere_uncrossed hn hL hm hU hU' hl hb₀ hc₀ ha₀ hd hcov hnd hfar hc₁
      (fun f => ?_) hn₁ rfl (by rw [Function.update_self, hz])
    by_cases hf : f = he₁.faceMap (M.face L)
    · rw [hf, Function.update_self, hzf]
    · rw [Function.update_of_ne hf, hc₁.2.2.2.2.1]
  · exact isTreeSphere_crossed hn hL hm hU hU' hl hb₀ hc₀ ha₀ hd hcov hnd hfar hc₂
      ((hY₂ _).trans hYk) rfl
  · rw [Function.update_self, hz]
  · exact fun f hf => hoff f (fun h => hf (h ▸ hLn)) fun h => hf (h ▸ hln)
  · intro f hf
    rw [Function.update_of_ne fun h => hf (by rw [h]; exact hn₁)]

end ShortProofs.TuraevViroExtended
