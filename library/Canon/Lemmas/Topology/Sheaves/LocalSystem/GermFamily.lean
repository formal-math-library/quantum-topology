import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.Stalks

/-!
# Sections and maps of sheaves of modules from germs

A family of germs that near each point consists of the germs of one section is a section. So a
family of maps of stalks that takes sections to sections near each point is a map of sheaves.

## Main results

* `TopCat.Sheaf.existsUnique_section_of_germs`: sections from germs.
* `TopCat.Sheaf.existsUnique_hom_of_stalks`: maps from maps of stalks.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

namespace TopCat.Sheaf

variable {R : Type u} [Ring R] {X : TopCat.{u}}

/-- **A family of germs that is locally a section is a section.** -/
theorem existsUnique_section_of_germs (G : X.Sheaf (ModuleCat.{u} R)) {U : Opens X}
    (a : ∀ y ∈ U, G.presheaf.stalk y)
    (h : ∀ y ∈ U, ∃ (V : Opens X) (hV : V ≤ U) (t : G.presheaf.obj (op V)), y ∈ V ∧
      ∀ z (hz : z ∈ V), G.presheaf.germ V z hz t = a z (hV hz)) :
    ∃! t : G.presheaf.obj (op U), ∀ y (hy : y ∈ U), G.presheaf.germ U y hy t = a y hy := by
  choose V hV t hy ht using h
  obtain ⟨s, hs, -⟩ := G.existsUnique_gluing' (fun y : U ↦ V y y.2) U
    (fun y ↦ homOfLE (hV y y.2)) (fun y hyU ↦ Opens.mem_iSup.2 ⟨⟨y, hyU⟩, hy y hyU⟩)
    (fun y ↦ t y y.2) fun y z ↦ Presheaf.section_ext G _ _ _ fun w hw ↦ by
      rw [G.presheaf.germ_res_apply, G.presheaf.germ_res_apply, ht y y.2 w hw.1,
        ht z z.2 w hw.2]
  have key : ∀ y (hyU : y ∈ U), G.presheaf.germ U y hyU s = a y hyU := fun y hyU ↦ by
    rw [← ht y hyU y (hy y hyU), ← hs ⟨y, hyU⟩, G.presheaf.germ_res_apply]
  exact ⟨s, key, fun s' hs' ↦ Presheaf.section_ext G _ _ _ fun y hyU ↦
    (hs' y hyU).trans (key y hyU).symm⟩

/-- **A family of maps of stalks that takes sections to sections near each point is a map of
sheaves.** -/
theorem existsUnique_hom_of_stalks {F G : X.Sheaf (ModuleCat.{u} R)}
    (ψ : ∀ x, F.presheaf.stalk x →ₗ[R] G.presheaf.stalk x)
    (h : ∀ (U : Opens X) (s : F.presheaf.obj (op U)), ∀ y ∈ U, ∃ (V : Opens X) (hV : V ≤ U)
      (t : G.presheaf.obj (op V)), y ∈ V ∧
        ∀ z (hz : z ∈ V), G.presheaf.germ V z hz t = ψ z (F.presheaf.germ U z (hV hz) s)) :
    ∃! f : F ⟶ G, ∀ x s, (Presheaf.stalkFunctor (ModuleCat.{u} R) x).map f.hom s = ψ x s := by
  have H := fun (U : Opens X) (s : F.presheaf.obj (op U)) ↦
    G.existsUnique_section_of_germs (fun y hy ↦ ψ y (F.presheaf.germ U y hy s)) (h U s)
  choose t ht _ using H
  let f : F ⟶ G := ⟨{
    app := fun U ↦ ModuleCat.ofHom
      { toFun := t U.unop
        map_add' := fun s s' ↦ Presheaf.section_ext G _ _ _ fun y hy ↦ by
          rw [map_add, ht, ht, ht, map_add, map_add]
        map_smul' := fun c s ↦ Presheaf.section_ext G _ _ _ fun y hy ↦ by
          rw [RingHom.id_apply, map_smul, ht, ht, map_smul, map_smul] }
    naturality := fun U V i ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
      Presheaf.section_ext G _ _ _ fun y hy ↦
        (ht V.unop (F.presheaf.map i s) y hy).trans
          ((congrArg (ψ y) (F.presheaf.germ_res_apply i.unop y hy s)).trans
            ((ht U.unop s y (i.unop.le hy)).symm.trans
              (G.presheaf.germ_res_apply i.unop y hy (t U.unop s)).symm))) }⟩
  refine ⟨f, fun x s ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨U, hx, s, rfl⟩ := F.presheaf.exists_germ_eq s
    exact (Presheaf.stalkFunctor_map_germ_apply U x hx f.hom s).trans (ht U s x hx)
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ModuleCat.hom_ext
      (LinearMap.ext fun s ↦ Presheaf.section_ext G _ _ _ fun y hy ↦ ?_)))
    exact (Presheaf.stalkFunctor_map_germ_apply U.unop y hy g.hom s).symm.trans
      ((hg y _).trans (ht U.unop s y hy).symm)

end TopCat.Sheaf
