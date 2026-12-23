/-
The monoid of homology cobordisms of a once-bordered surface.
-/
import Canon.FiniteTypeFoundations.Cobordism.Category
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Composite
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Congruence
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Identity
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurgeryCylinder
import Canon.Lemmas.FiniteTypeFoundations.Examples.NoncommutingLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Examples.TurnedOver
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.Descent

/-!
# Homology cobordisms

A homology cobordism of `F_g` is a cobordism from `F_g` to itself whose two ends induce
isomorphisms in first homology.  The isomorphisms may differ: the homology cylinders are the
homology cobordisms for which they agree.  Stacking makes the classes of homology cobordisms a
monoid, and a homology cobordism stacked on itself turned over is a homology cylinder.

Surgeries along connected graph claspers with `k` nodes generate a congruence on this monoid.  The
congruences are nested, and that of degree one is not total: the classes congruent to the product
are homology cylinders.

## Main results

* `Supplements.HomologyCobordism.homologyCobordisms`: the monoid.
* `Supplements.HomologyCobordism.exists_mul_eq_ofCylinder`: inverses up to homology cylinders.
* `Supplements.HomologyCobordism.surgeryCon`, `surgeryCon_antitone`: the congruences.
* `Supplements.HomologyCobordism.surgeryCon_one_ne_top`: that of degree one is not total.
-/

open CategoryTheory FiniteTypeFoundations FiniteTypeFoundations.CylinderLie Function
open SingularHomology

noncomputable section

namespace Supplements.HomologyCobordism

variable {g : ℕ}

/-- Both ends of the cobordism induce isomorphisms in first homology. -/
def IsHomologyCobordism (M : Cobordism g g) : Prop :=
  Bijective (firstHomologyMap M.top) ∧ Bijective (firstHomologyMap M.bottom)

/-- A composite of homology cobordisms is a homology cobordism. -/
theorem isHomologyCobordism_of_isComposite {M N P : Cobordism g g}
    (hP : Cobordism.IsComposite M N P) (hM : IsHomologyCobordism M) (hN : IsHomologyCobordism N) :
    IsHomologyCobordism P := by
  obtain ⟨i, j, hs, ht, hb⟩ := hP.exists_isSeamGluing
  rw [IsHomologyCobordism, ht, hb]
  change Bijective (integralH1.map (i.comp M.top)) ∧ Bijective (integralH1.map (j.comp N.bottom))
  rw [integralH1.map_comp, integralH1.map_comp]
  exact ⟨(hs.bijective_left hN.1).comp hM.1, (hs.bijective_right hM.2).comp hN.2⟩

/-- The **monoid of homology cobordisms** of `F_g`: the classes of cobordisms from `F_g` to itself
with a representative which is a homology cobordism, under stacking. -/
def homologyCobordisms (g : ℕ) : Submonoid (End (CobObj.of g)) where
  carrier := {c | ∃ M : Cobordism g g, CobordismClass.mk M = c ∧ IsHomologyCobordism M}
  mul_mem' := by
    rintro _ _ ⟨M, rfl, hM⟩ ⟨N, rfl, hN⟩
    obtain ⟨P, hP⟩ := Cobordism.exists_isComposite N M
    exact ⟨P, (CobordismClass.comp_mk hP).symm, isHomologyCobordism_of_isComposite hP hN hM⟩
  one_mem' := ⟨Cobordism.identity g, rfl, (Cobordism.firstHomologyMap_identity_ends g).1,
    (Cobordism.firstHomologyMap_identity_ends g).2.1⟩

/-- The inclusion of the homology cylinders. -/
def ofCylinder : Cylinder g →* homologyCobordisms g where
  toFun x := ⟨x.1, x.2.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A homeomorphism is an isomorphism in first homology. -/
theorem bijective_map_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : Bijective (integralH1.map (e : C(X, Y))) :=
  ConcreteCategory.bijective_of_isIso
    (AlgebraicTopology.singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 e).hom

/-- If `N` is `M` turned over, then `M` stacked on `N` is a homology cylinder. -/
theorem isHomologyCylinder_of_turnedOver {M N P : Cobordism g g} (hP : Cobordism.IsComposite M N P)
    (hM : IsHomologyCobordism M) (e : M.carrier ≃ₜ N.carrier)
    (ht : N.top = (e : C(M.carrier, N.carrier)).comp M.bottom)
    (hb : N.bottom = (e : C(M.carrier, N.carrier)).comp M.top) : P.IsHomologyCylinder := by
  obtain ⟨i, j, hs, hPt, hPb⟩ := hP.exists_isSeamGluing
  have hij : integralH1.map i = integralH1.map (j.comp (e : C(M.carrier, N.carrier))) :=
    LinearMap.ext fun a => by
      obtain ⟨b, rfl⟩ : ∃ b, integralH1.map M.bottom b = a := hM.2.2 a
      have h : integralH1.map i (integralH1.map M.bottom b) =
        integralH1.map j (integralH1.map N.top b) := LinearMap.congr_fun hs.map_glue b
      rw [h, ht, integralH1.map_comp_apply, integralH1.map_comp_apply]
  have he : integralH1.map P.top = integralH1.map P.bottom := by
    rw [hPt, hPb, hb, ← ContinuousMap.comp_assoc, integralH1.map_comp, hij, ← integralH1.map_comp]
  have h : Bijective (integralH1.map P.top) := by
    have hN : Bijective (integralH1.map N.top) := by
      rw [ht, integralH1.map_comp]
      exact (bijective_map_homeomorph e).comp hM.2
    rw [hPt, integralH1.map_comp]
    exact (hs.bijective_left hN).comp hM.1
  exact ⟨h, show Bijective (integralH1.map P.bottom) from he ▸ h, he⟩

/-- **Every homology cobordism has an inverse up to homology cylinders**, the same manifold turned
over. -/
theorem exists_mul_eq_ofCylinder (x : homologyCobordisms g) : ∃ (y : homologyCobordisms g)
    (a b : Cylinder g), x * y = ofCylinder a ∧ y * x = ofCylinder b := by
  obtain ⟨_, M, rfl, hM⟩ := x
  obtain ⟨N, e, ht, hb⟩ := exists_turnedOver M
  have ht' : N.top = (e : C(M.carrier, N.carrier)).comp M.bottom := ContinuousMap.ext ht
  have hb' : N.bottom = (e : C(M.carrier, N.carrier)).comp M.top := ContinuousMap.ext hb
  have hN : IsHomologyCobordism N := by
    rw [IsHomologyCobordism, ht', hb']
    change Bijective (integralH1.map _) ∧ Bijective (integralH1.map _)
    rw [integralH1.map_comp, integralH1.map_comp]
    exact ⟨(bijective_map_homeomorph e).comp hM.2, (bijective_map_homeomorph e).comp hM.1⟩
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite N M
  obtain ⟨Q, hQ⟩ := Cobordism.exists_isComposite M N
  have hP' : P.IsHomologyCylinder := isHomologyCylinder_of_turnedOver hP hN e.symm
    (ContinuousMap.ext fun x => (e.symm_apply_apply _).symm.trans (congrArg e.symm (hb x).symm))
    (ContinuousMap.ext fun x => (e.symm_apply_apply _).symm.trans (congrArg e.symm (ht x).symm))
  have hQ' : Q.IsHomologyCylinder := isHomologyCylinder_of_turnedOver hQ hM e ht' hb'
  exact ⟨⟨CobordismClass.mk N, N, rfl, hN⟩, .mk P hP', .mk Q hQ',
    Subtype.ext (CobordismClass.comp_mk hP), Subtype.ext (CobordismClass.comp_mk hQ)⟩

/-- The **congruence of degree `k`** on homology cobordisms: surgeries along connected graph
claspers with `k` nodes join the two classes. -/
def surgeryCon (g : ℕ) (k : ℕ+) : Con (homologyCobordisms g) where
  r x y := YkEquivalent k x.1 y.1
  iseqv := ⟨fun _ => .refl _, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩
  mul' h h' := YkEquivalent.comp h' h

/-- The congruences are nested. -/
theorem surgeryCon_antitone : Antitone (surgeryCon g) := fun k _ hkl _ _ h =>
  FurtherTheory.HomologyCylinders.ykEquivalent_of_le k.pos hkl h

/-- A cobordism whose class is congruent to the product is a homology cylinder. -/
theorem isHomologyCylinder_of_surgeryCon {k : ℕ+} {M : Cobordism g g} (hM : IsHomologyCobordism M)
    (h : surgeryCon g k ⟨CobordismClass.mk M, M, rfl, hM⟩ 1) : M.IsHomologyCylinder :=
  YkEquivalent.isHomologyCylinder (M := Cobordism.identity g) (Relation.EqvGen.symm _ _ h)
    (Cobordism.firstHomologyMap_identity_ends g)

/-- Classes congruent to the product are homology cylinders. -/
theorem exists_ofCylinder {k : ℕ+} {x : homologyCobordisms g} (h : surgeryCon g k x 1) :
    ∃ c : Cylinder g, ofCylinder c = x := by
  obtain ⟨_, M, rfl, hM⟩ := x
  exact ⟨.mk M (isHomologyCylinder_of_surgeryCon hM h), rfl⟩

/-- **The congruence of degree one is not total**: over the surface of genus one, the mapping
cylinder of the twist of the handle is not congruent to the product. -/
theorem surgeryCon_one_ne_top : surgeryCon 1 1 ≠ ⊤ := fun h => by
  have hφ := fixesRim_handleTwist (0 : Fin 1)
  obtain ⟨et, eb⟩ := Cobordism.firstHomologyMap_mappingCylinder hφ
  have hB := (Cobordism.firstHomologyMap_identity_ends 1).1
  have hM : IsHomologyCobordism (Cobordism.mappingCylinder _ hφ) := by
    rw [IsHomologyCobordism, et, eb]
    exact ⟨hB.comp (bijective_map_homeomorph _), hB⟩
  have hc := (isHomologyCylinder_of_surgeryCon (k := 1) hM (h ▸ trivial)).2.2
  rw [et, eb] at hc
  have hβ := (firstHomologyMap_handleTwist_one (zero_mem (surfaceLagrangian 1))).2
  rw [sub_zero, hB.1 (LinearMap.congr_fun hc (parallelClass 0)), sub_self, zero_eq_neg] at hβ
  have hw := Windings.core_meridianClass (0 : Fin 1) 0
  rw [hβ, map_zero, if_pos rfl] at hw
  exact zero_ne_one hw

end Supplements.HomologyCobordism

end
