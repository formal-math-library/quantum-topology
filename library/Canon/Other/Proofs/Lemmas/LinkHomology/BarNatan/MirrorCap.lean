import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Bend

/-!
# Inserting beside the cap of a mirror

In `Cob³/l`, following the cap of a mirrored state with a morphism inserted beside identities is a
bijection from the morphisms out of the state to those from nothing to the filled mirror.

## Main definitions

* `Canon.BarNatan.mirrorCap`: the cap; `Canon.BarNatan.mirrorHom`: morphisms placed in the mirror.

## Main results

* `Canon.BarNatan.bijective_mirrorCap_comp`: bending is a bijection.
-/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Canon.BarNatan

open CategoryTheory Cobordism UnorientedVirtualTangleDiagram ArcCode

variable {b : ℕ} (k : Type*) [CommRing k]

/-- A smoothing for the hole of the tangle beside smoothings outside, as objects of `Cob³/l`. -/
abbrev mirrorObj {N : ℕ} (S : Smoothing b) (E : Fin N → Smoothing 4) :
    ∀ i : Fin (N + 1), UndottedCob k ((Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) i) :=
  fun i => ⟨mirrorFamily S E i⟩

variable {k}

/-- A morphism at the tangle beside morphisms at the crossings outside. -/
def mirrorHom {N : ℕ} {S T : Smoothing b} {E E' : Fin N → Smoothing 4}
    (u : (⟨S⟩ : UndottedCob k b) ⟶ ⟨T⟩)
    (d : ∀ y, (⟨E y⟩ : UndottedCob k 4) ⟶ ⟨E' y⟩) : mirrorObj k S E ⟶ mirrorObj k T E' :=
  Fin.cases u d

variable {N : ℕ} {W : VirtualTangleDiagram b} (hW : W.IsPlanar)
  {e : Fin W.numCrossings ≃ Fin N} {A : ArcCode (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0}
  {B : Finset (Fin W.numCrossings)} {E : Fin N → Smoothing 4}
  (hA : W.IsMirrorAlong e A) (hE : IsMirrorState W e B E)

theorem isUndotted_bendCobordism_id :
    (bendCobordism hW A (stateSmoothing hW B) hA hE (Cobordism.id _)).IsUndotted :=
  (isUndotted_bendCobordism_iff hW A _ hA hE _).2 (isUndotted_id _)

/-- The cap of a mirrored state: from nothing to the state filled into its mirror. -/
def mirrorCap : (⟨Smoothing.empty⟩ : UndottedCob k 0) ⟶
    (A.cobFunctor k).obj (mirrorObj k (stateSmoothing hW B) E) :=
  UndottedCob.ofCobordism (bendCobordism hW A (stateSmoothing hW B) hA hE (Cobordism.id _))
    (isUndotted_bendCobordism_id hW hA hE)

variable (T : Smoothing b)

/-- A class at the tangle beside identities outside. -/
def besideIds (E : Fin N → Smoothing 4) {S U : Smoothing b}
    (x : LocalHom (localRelations k) S U) :
    ∀ i, LocalHom (localRelations k) (mirrorFamily S E i) (mirrorFamily U E i) :=
  Fin.cons (α := fun i => LocalHom (localRelations k) (mirrorFamily S E i) (mirrorFamily U E i)) x
    fun y => localClass _ (Cobordism.id (E y))

variable (A E) in
/-- Insertion beside identities, linearly. -/
def fillBeside {S U : Smoothing b} : LocalHom (localRelations k) S U →ₗ[k]
    LocalHom (localRelations k) (A.fillSmoothing (mirrorFamily S E))
      (A.fillSmoothing (mirrorFamily U E)) :=
  (A.fillLocal (localRelations k)).toLinearMap (besideIds E (0 : LocalHom _ S U)) 0

theorem fillBeside_apply {S U : Smoothing b} (x : LocalHom (localRelations k) S U) :
    fillBeside A E x = A.fillLocal (localRelations k) (besideIds E x) := by
  show A.fillLocal (localRelations k)
    (Function.update (besideIds E (0 : LocalHom _ S U)) 0 x) = _
  exact congrArg (A.fillLocal (localRelations k)) (Fin.update_cons_zero _ _ _)

theorem fillBeside_localClass {S U : Smoothing b} (f : Cobordism S U) :
    fillBeside A E (localClass (localRelations k) f) =
      localClass (localRelations k)
        (A.fillCobordism (mirrorCobordisms f fun y => Cobordism.id (E y))) := by
  rw [← fillLocal_localClass, fillBeside_apply]
  exact congrArg (A.fillLocal (localRelations k))
    (funext fun i => by refine Fin.cases ?_ (fun y => ?_) i <;> rfl)

theorem localComp_fillBeside (x : LocalHom (localRelations k) (stateSmoothing hW B) T) :
    localComp (localClass (localRelations k)
        (bendCobordism hW A (stateSmoothing hW B) hA hE (Cobordism.id _))) (fillBeside A E x) =
      bendLinear hW A T hA hE (localRelations k) x := by
  suffices (localComp (localClass (localRelations k)
      (bendCobordism hW A (stateSmoothing hW B) hA hE (Cobordism.id _)))).comp (fillBeside A E) =
      (bendLinear hW A T hA hE (localRelations k)).toLinearMap from LinearMap.congr_fun this x
  refine localHom_ext fun f => ?_
  rw [LinearMap.comp_apply, fillBeside_localClass, localComp_localClass, ← bendCobordism_eq_comp,
    LinearEquiv.coe_coe, bendLinear_localClass]

theorem map_bendLinear_undottedHom :
    (undottedHom k (stateSmoothing hW B) T).map
        (bendLinear hW A T hA hE (localRelations k)).toLinearMap =
      undottedHom k Smoothing.empty (A.fillSmoothing (mirrorFamily T E)) := by
  rw [undottedHom, Submodule.map_span, undottedHom]
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨_, (isUndotted_bendCobordism_iff hW A T hA hE f).2 hf,
      (bendLinear_localClass hW A T hA hE _ f).symm⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨f, rfl⟩ := (bendCobordism_bijective hW A T hA hE).2 g
    exact ⟨_, ⟨f, (isUndotted_bendCobordism_iff hW A T hA hE f).1 hg, rfl⟩,
      bendLinear_localClass hW A T hA hE _ f⟩

theorem mirrorCap_comp_val (u : (⟨stateSmoothing hW B⟩ : UndottedCob k b) ⟶ ⟨T⟩) :
    (mirrorCap hW hA hE ≫ (A.cobFunctor k).map (mirrorHom u fun _ => 𝟙 _) :
      (⟨Smoothing.empty⟩ : UndottedCob k 0) ⟶ (A.cobFunctor k).obj (mirrorObj k T E)).1 =
      bendLinear hW A T hA hE (localRelations k) u.1 := by
  rw [← localComp_fillBeside hW hA hE T, fillBeside_apply]
  have h : (fun i => (mirrorHom u (fun _ => 𝟙 (⟨E _⟩ : UndottedCob k 4)) i).1) = besideIds E u.1 :=
    funext fun i => by refine Fin.cases ?_ (fun y => ?_) i <;> rfl
  exact congrArg (fun F => localComp (localClass (localRelations k)
    (bendCobordism hW A (stateSmoothing hW B) hA hE (Cobordism.id _)))
    (A.fillLocal (localRelations k) F)) h

/-- Inserting beside the cap is a bijection, for any smoothing in the hole. -/
theorem bijective_mirrorCap_comp :
    Function.Bijective fun u : (⟨stateSmoothing hW B⟩ : UndottedCob k b) ⟶ ⟨T⟩ =>
      (mirrorCap hW hA hE ≫ (A.cobFunctor k).map (mirrorHom u fun _ => 𝟙 _) :
        (⟨Smoothing.empty⟩ : UndottedCob k 0) ⟶ (A.cobFunctor k).obj (mirrorObj k T E)) := by
  refine ⟨fun u v h => Subtype.ext ((bendLinear hW A T hA hE (localRelations k)).injective ?_),
    fun w => ?_⟩
  · rw [← mirrorCap_comp_val, ← mirrorCap_comp_val]
    exact congrArg Subtype.val h
  · obtain ⟨x, hx, hxw⟩ := Submodule.mem_map.1 ((map_bendLinear_undottedHom hW hA hE T).ge w.2)
    exact ⟨⟨x, hx⟩, Subtype.ext ((mirrorCap_comp_val hW hA hE T ⟨x, hx⟩).trans hxw)⟩

end Canon.BarNatan
