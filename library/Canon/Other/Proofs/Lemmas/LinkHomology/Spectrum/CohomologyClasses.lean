import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RelativeCochains
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Relative classes modulo two and their second Steenrod square

The vector spaces of relative cocycles modulo coboundaries, the linear second Steenrod square on
them, and the linear map that a map of pairs induces.
-/

noncomputable section

namespace Canon.ModTwoCochain

open Canon.LinkHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {𝒜 : Set (Set X)}
  {ℬ : Set (Set Y)} {m n : ℕ}

theorem IsRelCocycle.zero : IsRelCocycle 𝒜 (0 : Cochain X n) :=
  ⟨.zero, map_zero _⟩

/-- The relative cocycles. -/
def relCocycles (𝒜 : Set (Set X)) (n : ℕ) : Submodule (ZMod 2) (Cochain X n) :=
  AddSubgroup.toZModSubmodule 2
    { carrier := {f | IsRelCocycle 𝒜 f}
      zero_mem' := .zero
      add_mem' := .add
      neg_mem' := fun {f} hf => by rwa [ZModModule.neg_eq_self f] }

/-- The relative coboundaries. -/
def relCoboundaries (𝒜 : Set (Set X)) (n : ℕ) : Submodule (ZMod 2) (Cochain X n) :=
  AddSubgroup.toZModSubmodule 2
    { carrier := {f | IsRelCoboundary 𝒜 f}
      zero_mem' := .zero
      add_mem' := .add
      neg_mem' := fun {f} hf => by rwa [ZModModule.neg_eq_self f] }

/-- The relative classes: cocycles modulo coboundaries. -/
abbrev Classes (𝒜 : Set (Set X)) (n : ℕ) : Type :=
  relCocycles 𝒜 n ⧸ (relCoboundaries 𝒜 n).comap (relCocycles 𝒜 n).subtype

/-- The class of a cocycle. -/
def classMk {f : Cochain X n} (hf : IsRelCocycle 𝒜 f) : Classes 𝒜 n :=
  Submodule.Quotient.mk ⟨f, hf⟩

theorem classMk_eq_zero {f : Cochain X n} (hf : IsRelCocycle 𝒜 f) :
    classMk hf = 0 ↔ IsRelCoboundary 𝒜 f :=
  Submodule.Quotient.mk_eq_zero _

theorem classMk_add {f g : Cochain X n} (hf : IsRelCocycle 𝒜 f) (hg : IsRelCocycle 𝒜 g) :
    classMk (hf.add hg) = classMk hf + classMk hg :=
  rfl

theorem classMk_eq {f g : Cochain X n} (hf : IsRelCocycle 𝒜 f) (hg : IsRelCocycle 𝒜 g)
    (h : IsRelCoboundary 𝒜 (f + g)) : classMk hf = classMk hg := by
  rw [← sub_eq_zero, ZModModule.sub_eq_add]
  exact (classMk_eq_zero (hf.add hg)).2 h

theorem classMk_surjective (x : Classes 𝒜 n) :
    ∃ (f : Cochain X n) (hf : IsRelCocycle 𝒜 f), classMk hf = x := by
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨f, hf, rfl⟩

/-- No classes is the same as every cocycle being a coboundary. -/
theorem subsingleton_classes_iff : Subsingleton (Classes 𝒜 n) ↔ IsAcyclic 𝒜 n := by
  refine ⟨fun h f hf => (classMk_eq_zero hf).1 (Subsingleton.elim _ _),
    fun h => ⟨fun x y => ?_⟩⟩
  obtain ⟨f, hf, rfl⟩ := classMk_surjective x
  obtain ⟨g, hg, rfl⟩ := classMk_surjective y
  exact classMk_eq hf hg (h _ (hf.add hg))

/-- The additive map taking a cocycle to the class of its square. -/
def squareHom (𝒜 : Set (Set X)) (m : ℕ) : relCocycles 𝒜 m →+ Classes 𝒜 (m + 2) :=
  AddMonoidHom.mk' (fun f => classMk (𝒜 := 𝒜) (IsRelCocycle.square (𝒜 := 𝒜) f.2))
    fun f g => by
      rw [← classMk_add]
      refine classMk_eq _ _ ?_
      have := ModTwoCochain.square_add (𝒜 := 𝒜) f.2 g.2
      rwa [add_assoc] at this

/-- The second Steenrod square on relative classes. -/
def squareClass (𝒜 : Set (Set X)) {a b : ℕ} (h : b = a + 2) :
    Classes 𝒜 a →ₗ[ZMod 2] Classes 𝒜 b := by
  subst h
  refine Submodule.liftQ _ ((squareHom 𝒜 a).toZModLinearMap 2) fun f hf => ?_
  refine (classMk_eq_zero _).2 ?_
  have h1 := (show IsRelCoboundary 𝒜 f.1 from hf).square_add (f := (0 : Cochain X a))
    IsRelCocycle.zero
  rwa [zero_add, show ModTwoCochain.square (0 : Cochain X a) = 0 from
    cupOmitting_zero_left _ _, add_zero] at h1

theorem squareClass_classMk {f : Cochain X m} (hf : IsRelCocycle 𝒜 f) :
    squareClass 𝒜 rfl (classMk hf) = classMk hf.square :=
  rfl

/-- A non-zero square of some class is a non-zero linear map. -/
theorem hasSquare_iff_squareClass :
    HasSquare 𝒜 m ↔ ∃ x : Classes 𝒜 m, squareClass 𝒜 rfl x ≠ 0 := by
  refine ⟨fun ⟨f, hf, hne⟩ => ⟨classMk hf, fun h => hne ((classMk_eq_zero hf.square).1 h)⟩, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨f, hf, rfl⟩ := classMk_surjective x
  exact ⟨f, hf, fun h => hx ((classMk_eq_zero hf.square).2 h)⟩

/-- The linear map on classes induced by a map of pairs. -/
def pullbackClass (φ : C(X, Y)) (h : MapsFamily φ 𝒜 ℬ) (n : ℕ) :
    Classes ℬ n →ₗ[ZMod 2] Classes 𝒜 n :=
  Submodule.liftQ _ ((AddMonoidHom.mk'
    (fun g : relCocycles ℬ n => classMk (𝒜 := 𝒜) (IsRelCocycle.pullback h g.2))
    fun _ _ => rfl).toZModLinearMap 2) fun g hg =>
      (classMk_eq_zero _).2 ((show IsRelCoboundary ℬ g.1 from hg).pullback h)

theorem IsClassIso.bijective_pullbackClass {φ : C(X, Y)} (h : IsClassIso φ 𝒜 ℬ) (n : ℕ) :
    Function.Bijective (pullbackClass φ h.mapsFamily n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := classMk_surjective x
    exact (classMk_eq_zero hg).2 (h.injective g hg ((classMk_eq_zero _).1 hx))
  · obtain ⟨f, hf, rfl⟩ := classMk_surjective y
    obtain ⟨g, hg, hgf⟩ := h.surjective f hf
    exact ⟨classMk hg, classMk_eq _ hf hgf⟩

/-- Pullback commutes with the square. -/
theorem pullbackClass_squareClass (φ : C(X, Y)) (h : MapsFamily φ 𝒜 ℬ) {a b : ℕ} (hb : b = a + 2)
    (x : Classes ℬ a) :
    pullbackClass φ h b (squareClass ℬ hb x) = squareClass 𝒜 hb (pullbackClass φ h a x) := by
  subst hb
  obtain ⟨g, hg, rfl⟩ := classMk_surjective x
  rfl

end Canon.ModTwoCochain

end
