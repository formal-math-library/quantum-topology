import Canon.Lemmas.MicrolocalSheaf.Derived.DirectImage
import Canon.Lemmas.MicrolocalSheaf.Manifold.ConstantSheaf
import Canon.Lemmas.Topology.Sheaves.Frame

/-!
# Inverse images of constant sheaves

## Main results

* `MicrolocalSheaf.isConstant_pullback`: an inverse image of a constant sheaf is constant.
* `MicrolocalSheaf.isConstant_of_subsingleton`: every sheaf on a point is constant.
-/

universe u

open CategoryTheory TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Field k] {X Y Z : TopCat.{u}}

/-- A sheaf isomorphic to a constant sheaf is constant. -/
theorem isConstant_of_iso {F G : TopCat.Sheaf (ModuleCat.{u} k) X}
    (h : F.IsConstant (Opens.grothendieckTopology X)) (e : F ≅ G) :
    G.IsConstant (Opens.grothendieckTopology X) :=
  Sheaf.isConstant_congr _ e

/-- An inverse image of a constant sheaf is constant. -/
theorem isConstant_pullback (f : X ⟶ Y) {F : TopCat.Sheaf (ModuleCat.{u} k) Y}
    (h : F.IsConstant (Opens.grothendieckTopology Y)) :
    ((pullback (ModuleCat.{u} k) f).obj F).IsConstant (Opens.grothendieckTopology X) := by
  obtain ⟨V, ⟨e⟩⟩ := h.mem_essImage
  exact Sheaf.isConstant_of_iso _
    ((pullback (ModuleCat.{u} k) f).mapIso e.symm ≪≫ (pullbackConstantIso k f).app V)

/-- An inverse image along a composite is constant if the first inverse image is. -/
theorem isConstant_pullback_of_comp (f : X ⟶ Y) {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    {F : TopCat.Sheaf (ModuleCat.{u} k) Z}
    (hF : ((pullback (ModuleCat.{u} k) g).obj F).IsConstant (Opens.grothendieckTopology Y)) :
    ((pullback (ModuleCat.{u} k) h).obj F).IsConstant (Opens.grothendieckTopology X) :=
  e ▸ isConstant_of_iso (isConstant_pullback f hF) ((pullbackCompIso k f g).app F)

/-- Every sheaf on a point is constant. -/
theorem isConstant_of_subsingleton [Subsingleton X] (F : TopCat.Sheaf (ModuleCat.{u} k) X) :
    F.IsConstant (Opens.grothendieckTopology X) := by
  refine isConstant_of_frame_top ⟨_, 𝟙 _, fun x hx ↦ ?_⟩
  have htop (U : Opens X) (hU : x ∈ U) : U = ⊤ :=
    top_le_iff.1 fun y _ ↦ Subsingleton.elim x y ▸ hU
  rw [Category.id_comp, ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun s t h ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨W, hW, i, i', e⟩ := F.presheaf.germ_eq x hx hx s t h
    obtain rfl := htop W hW
    simpa [Subsingleton.elim i (𝟙 _), Subsingleton.elim i' (𝟙 _)] using e
  · obtain ⟨U, hU, s, hs⟩ := F.presheaf.exists_germ_eq a
    obtain rfl := htop U hU
    exact ⟨s, hs⟩

end MicrolocalSheaf
