/-
1-cells of the Morita bicategory with a marked element, and 2-cells that preserve it.
-/
import Canon.Lemmas.Morita.Ext
import Canon.Lemmas.Morita.Monoidal
import Canon.Morita.CompanionCells
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Marked elements of bimodules

`Based f` marks an element of the bimodule `f`; it is built along composition, identities and the
tensor product over `k`. `Cyclic f` says that the marked element generates `f` as a left module,
so that a map of bimodules out of `f` is determined by its value there. `Preserves η` says that
the 2-cell `η` carries marked element to marked element; it holds for the constraints of the
bicategory and is closed under composition and whiskering. Two parallel 2-cells out of a cyclic
1-cell that preserve the marked elements are therefore equal: this gives coherence.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct

namespace Morita

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k]

/-- A marked element of the bimodule `f`. -/
class Based {A B : Alg2.{u} k} (f : A ⟶ B) where
  /-- The marked element. -/
  base : f.carrier

/-- The marked element generates the bimodule as a left module. -/
class Cyclic {A B : Alg2.{u} k} (f : A ⟶ B) [Based f] : Prop where
  exists_lsmul : ∀ y : f.carrier, ∃ a : A.carrier, f.str.lsmul a (Based.base (f := f)) = y

/-- The 2-cell `η` carries marked element to marked element. -/
class Preserves {A B : Alg2.{u} k} {f g : A ⟶ B} [Based f] [Based g] (η : f ⟶ g) : Prop where
  map_base : η (Based.base (f := f)) = Based.base (f := g)

open Based (base)

variable {A B C D A' B' C' : Alg2.{u} k}

/-- Parallel 2-cells out of a cyclic 1-cell that preserve the marked elements are equal. -/
theorem eq_of_preserves {f g : A ⟶ B} [Based f] [Based g] [Cyclic f] (η θ : f ⟶ g) [Preserves η]
    [Preserves θ] : η = θ := by
  refine hom₂_ext_apply fun y => ?_
  obtain ⟨a, rfl⟩ := Cyclic.exists_lsmul (f := f) y
  rw [map_lsmul, map_lsmul, Preserves.map_base (η := η), Preserves.map_base (η := θ)]

/-- A 1-cell isomorphic to a cyclic one is cyclic, marked by the element corresponding to the
marked element. -/
theorem Cyclic.of_iso {f g : A ⟶ B} [Based g] [Cyclic g] (e : f ≅ g) :
    letI : Based f := ⟨e.inv base⟩
    Cyclic f := by
  let : Based f := ⟨e.inv base⟩
  refine ⟨fun y => ?_⟩
  obtain ⟨a, ha⟩ := Cyclic.exists_lsmul (f := g) (e.hom y)
  exact ⟨a, (map_lsmul e.inv a base).symm.trans ((congrArg e.inv ha).trans (hom_inv_apply e y))⟩

namespace Based

instance id (A : Alg2.{u} k) : Based (𝟙 A) :=
  ⟨(1 : A.carrier)⟩

instance comp (f : A ⟶ B) (g : B ⟶ C) [Based f] [Based g] : Based (f ≫ g) :=
  ⟨tmul f.str g.str base base⟩

instance tensorHom (f : A ⟶ B) (g : A' ⟶ B') [Based f] [Based g] :
    Based (Alg2.tensorHom f g) :=
  ⟨(base : f.carrier) ⊗ₜ[k] (base : g.carrier)⟩

instance companion (e : A.carrier ≃ₐ[k] B.carrier) : Based (Alg2.companion e) :=
  ⟨(1 : A.carrier)⟩

instance cyclic_id (A : Alg2.{u} k) : Cyclic (𝟙 A) :=
  ⟨fun (y : A.carrier) => ⟨y, mul_one y⟩⟩

instance cyclic_companion (e : A.carrier ≃ₐ[k] B.carrier) :
    Cyclic (Alg2.companion e) :=
  ⟨fun (y : A.carrier) => ⟨y, mul_one y⟩⟩

theorem exists_lsmul_tensorHom (f : A ⟶ B) (g : A' ⟶ B') [Based f] [Based g] [Cyclic f]
    [Cyclic g] (z : f.carrier ⊗[k] g.carrier) :
    ∃ a : A.carrier ⊗[k] A'.carrier,
      (Alg2.tensorHom f g).str.lsmul a ((base : f.carrier) ⊗ₜ[k] (base : g.carrier)) = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero]; rfl⟩
  | tmul x y =>
    obtain ⟨a, rfl⟩ := Cyclic.exists_lsmul (f := f) x
    obtain ⟨a', rfl⟩ := Cyclic.exists_lsmul (f := g) y
    exact ⟨a ⊗ₜ[k] a', rfl⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨a', rfl⟩ := hy
    exact ⟨a + a', by rw [map_add]; rfl⟩

instance cyclic_tensorHom (f : A ⟶ B) (g : A' ⟶ B') [Based f] [Based g] [Cyclic f]
    [Cyclic g] : Cyclic (Alg2.tensorHom f g) :=
  ⟨exists_lsmul_tensorHom f g⟩

instance cyclic_comp (f : A ⟶ B) (g : B ⟶ C) [Based f] [Based g] [Cyclic f] [Cyclic g] :
    Cyclic (f ≫ g) := by
  refine ⟨fun y => ?_⟩
  show ∃ a : A.carrier, (f.str.tensor g.str).lsmul a (tmul f.str g.str base base) = y
  induction y using Tensor.induction_on with
  | zero => exact ⟨0, by rw [map_zero]; rfl⟩
  | tmul x z =>
    obtain ⟨b, rfl⟩ := Cyclic.exists_lsmul (f := g) z
    obtain ⟨a, ha⟩ := Cyclic.exists_lsmul (f := f) (f.str.rsmul (op b) x)
    exact ⟨a, (congrArg (fun m => tmul f.str g.str m base) ha).trans (tmul_rsmul b x base)⟩
  | add x z hx hz =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨a', rfl⟩ := hz
    exact ⟨a + a', by rw [map_add]; rfl⟩

end Based


namespace Preserves

variable {f g h : A ⟶ B}

instance id₂ [Based f] : Preserves (𝟙 f) :=
  ⟨rfl⟩

instance comp₂ [Based f] [Based g] [Based h] (η : f ⟶ g) (θ : g ⟶ h) [Preserves η]
    [Preserves θ] : Preserves (η ≫ θ) :=
  ⟨(congrArg θ (map_base (η := η))).trans map_base⟩

instance inv [Based f] [Based g] (e : f ≅ g) [Preserves e.hom] : Preserves e.inv :=
  ⟨(congrArg e.inv (map_base (η := e.hom)).symm).trans (hom_inv_apply e _)⟩

instance refl [Based f] : Preserves (Iso.refl f).hom :=
  ⟨rfl⟩

instance symm [Based f] [Based g] (e : f ≅ g) [Preserves e.hom] : Preserves e.symm.hom :=
  inv e

instance trans [Based f] [Based g] [Based h] (e : f ≅ g) (e' : g ≅ h) [Preserves e.hom]
    [Preserves e'.hom] : Preserves (e ≪≫ e').hom :=
  comp₂ e.hom e'.hom

instance whiskerLeft (l : A ⟶ B) {m n : B ⟶ C} [Based l] [Based m] [Based n] (η : m ⟶ n)
    [Preserves η] : Preserves (l ◁ η) :=
  ⟨congrArg (tmul l.str n.str base) (map_base (η := η))⟩

instance whiskerRight {m n : A ⟶ B} (η : m ⟶ n) (l : B ⟶ C) [Based l] [Based m] [Based n]
    [Preserves η] : Preserves (η ▷ l) :=
  ⟨congrArg (fun x => tmul n.str l.str x base) (map_base (η := η))⟩

instance whiskerLeftIso (l : A ⟶ B) {m n : B ⟶ C} [Based l] [Based m] [Based n]
    (e : m ≅ n) [Preserves e.hom] : Preserves (Bicategory.whiskerLeftIso l e).hom :=
  whiskerLeft l e.hom

instance whiskerRightIso {m n : A ⟶ B} (e : m ≅ n) (l : B ⟶ C) [Based l] [Based m]
    [Based n] [Preserves e.hom] : Preserves (Bicategory.whiskerRightIso e l).hom :=
  whiskerRight e.hom l

instance associator (l : A ⟶ B) (m : B ⟶ C) (n : C ⟶ D) [Based l] [Based m] [Based n] :
    Preserves (α_ l m n).hom :=
  ⟨rfl⟩

instance leftUnitor (l : A ⟶ B) [Based l] : Preserves (λ_ l).hom :=
  ⟨(leftUnitor_hom_tmul l 1 base).trans (by rw [map_one]; rfl)⟩

instance rightUnitor (l : A ⟶ B) [Based l] : Preserves (ρ_ l).hom :=
  ⟨(rightUnitor_hom_tmul l base 1).trans (by rw [op_one, map_one]; rfl)⟩

instance tensorHom₂ {m n : A ⟶ B} {m' n' : A' ⟶ B'} [Based m] [Based n] [Based m']
    [Based n'] (η : m ⟶ n) (θ : m' ⟶ n') [Preserves η] [Preserves θ] :
    Preserves (Alg2.tensorHom₂ η θ) :=
  ⟨congrArg₂ (fun x y => x ⊗ₜ[k] y) (map_base (η := η)) (map_base (η := θ))⟩

instance map₂ {m n : A ⟶ B} {m' n' : A' ⟶ B'} [Based m] [Based n] [Based m'] [Based n']
    (η : m ⟶ n) (θ : m' ⟶ n') [Preserves η] [Preserves θ] :
    Preserves (f := Alg2.tensorHom m m') (g := Alg2.tensorHom n n')
      ((Alg2.tensor k).map₂ (a := (A, A')) (b := (B, B')) (f := (m, m')) (g := (n, n'))
        (η, θ)) :=
  tensorHom₂ η θ

instance tensorId (A A' : Alg2.{u} k) : Preserves (Alg2.tensorId A A').hom :=
  ⟨rfl⟩

instance tensorComp (l : A ⟶ B) (m : B ⟶ C) (l' : A' ⟶ B') (m' : B' ⟶ C') [Based l]
    [Based m] [Based l'] [Based m'] : Preserves (Alg2.tensorComp l m l' m').hom :=
  ⟨rfl⟩

instance companionCongr {e e' : A.carrier ≃ₐ[k] B.carrier}
    (he : e.toLinearMap = e'.toLinearMap) : Preserves (Alg2.companionCongr he).hom :=
  ⟨rfl⟩

instance companionComp (e : A.carrier ≃ₐ[k] B.carrier) (e' : B.carrier ≃ₐ[k] C.carrier) :
    Preserves (Alg2.companionComp e e').hom :=
  ⟨show (1 : A.carrier) * e.symm (1 : B.carrier) = 1 by rw [map_one, mul_one]⟩

instance markingId (A : Alg2.{u} k) : Preserves (Marking.id A).hom :=
  ⟨rfl⟩

instance markingComp {l : A ⟶ B} {m : B ⟶ C} [Based l] [Based m]
    {e : A.carrier ≃ₐ[k] B.carrier} {e' : B.carrier ≃ₐ[k] C.carrier} (φ : Marking l e)
    (ψ : Marking m e') [Preserves φ.hom] [Preserves ψ.hom] : Preserves (φ.comp ψ).hom := by
  unfold Marking.comp
  infer_instance

instance markingRefl (e : A.carrier ≃ₐ[k] B.carrier) : Preserves (Marking.refl e).hom :=
  ⟨rfl⟩

instance markingCell {l m : A ⟶ B} [Based l] [Based m]
    {e e' : A.carrier ≃ₐ[k] B.carrier} (φ : Marking l e) (ψ : Marking m e')
    (he : e.toLinearMap = e'.toLinearMap) [Preserves φ.hom] [Preserves ψ.hom] :
    Preserves (φ.cell ψ he).hom := by
  unfold Marking.cell
  infer_instance

/-- A square of a semilinear bijection preserves the marked elements when the bijection does. -/
theorem squareIso {l : A ⟶ B} {m : A' ⟶ B'} [Based l] [Based m]
    {eA : A.carrier ≃ₐ[k] A'.carrier} {eB : B.carrier ≃ₐ[k] B'.carrier}
    {φ : l.carrier ≃ₗ[k] m.carrier}
    (h : IsHom l.str (m.str.restrict eA.toAlgHom (AlgHom.op eB.toAlgHom)) φ.toLinearMap)
    (hb : φ base = base) : Preserves (Alg2.squareIso h).hom := by
  refine ⟨?_⟩
  show tmul (Alg2.companion eA).str m.str (1 : A.carrier)
      (m.str.rsmul (op (eB 1)) (φ (base : l.carrier))) = _
  rw [map_one, op_one, map_one, hb]
  rfl

/-! ### Composition up to the constraints of the bicategory -/

instance coherence_refl [Based f] :
    Preserves (BicategoricalCoherence.iso (f := f) (g := f)).hom :=
  ⟨rfl⟩

instance coherence_whiskerLeft (l : A ⟶ B) (m n : B ⟶ C) [Based l] [Based m] [Based n]
    [BicategoricalCoherence m n] [Preserves (BicategoricalCoherence.iso (f := m) (g := n)).hom] :
    Preserves (BicategoricalCoherence.whiskerLeft l m n).iso.hom :=
  whiskerLeftIso l _

instance coherence_whiskerRight (l m : A ⟶ B) (n : B ⟶ C) [Based l] [Based m] [Based n]
    [BicategoricalCoherence l m] [Preserves (BicategoricalCoherence.iso (f := l) (g := m)).hom] :
    Preserves (BicategoricalCoherence.whiskerRight l m n).iso.hom :=
  whiskerRightIso _ n

instance coherence_tensorRight (l : A ⟶ B) (m : B ⟶ B) [Based l] [Based m]
    [BicategoricalCoherence (𝟙 B) m]
    [Preserves (BicategoricalCoherence.iso (f := 𝟙 B) (g := m)).hom] :
    Preserves (BicategoricalCoherence.tensorRight l m).iso.hom :=
  trans (ρ_ l).symm (Bicategory.whiskerLeftIso l _)

instance coherence_tensorRight' (l : A ⟶ B) (m : B ⟶ B) [Based l] [Based m]
    [BicategoricalCoherence m (𝟙 B)]
    [Preserves (BicategoricalCoherence.iso (f := m) (g := 𝟙 B)).hom] :
    Preserves (BicategoricalCoherence.tensorRight' l m).iso.hom :=
  trans (Bicategory.whiskerLeftIso l _) (ρ_ l)

instance coherence_left (l m : A ⟶ B) [Based l] [Based m] [BicategoricalCoherence l m]
    [Preserves (BicategoricalCoherence.iso (f := l) (g := m)).hom] :
    Preserves (BicategoricalCoherence.left l m).iso.hom :=
  trans (λ_ l) _

instance coherence_left' (l m : A ⟶ B) [Based l] [Based m] [BicategoricalCoherence l m]
    [Preserves (BicategoricalCoherence.iso (f := l) (g := m)).hom] :
    Preserves (BicategoricalCoherence.left' l m).iso.hom :=
  trans _ (λ_ m).symm

instance coherence_right (l m : A ⟶ B) [Based l] [Based m] [BicategoricalCoherence l m]
    [Preserves (BicategoricalCoherence.iso (f := l) (g := m)).hom] :
    Preserves (BicategoricalCoherence.right l m).iso.hom :=
  trans (ρ_ l) _

instance coherence_right' (l m : A ⟶ B) [Based l] [Based m] [BicategoricalCoherence l m]
    [Preserves (BicategoricalCoherence.iso (f := l) (g := m)).hom] :
    Preserves (BicategoricalCoherence.right' l m).iso.hom :=
  trans _ (ρ_ m).symm

instance coherence_assoc (l : A ⟶ B) (m : B ⟶ C) (n : C ⟶ D) (i : A ⟶ D) [Based l]
    [Based m] [Based n] [Based i] [BicategoricalCoherence (l ≫ m ≫ n) i]
    [Preserves (BicategoricalCoherence.iso (f := l ≫ m ≫ n) (g := i)).hom] :
    Preserves (BicategoricalCoherence.assoc l m n i).iso.hom :=
  trans (α_ l m n) _

instance coherence_assoc' (l : A ⟶ B) (m : B ⟶ C) (n : C ⟶ D) (i : A ⟶ D) [Based l]
    [Based m] [Based n] [Based i] [BicategoricalCoherence i (l ≫ m ≫ n)]
    [Preserves (BicategoricalCoherence.iso (f := i) (g := l ≫ m ≫ n)).hom] :
    Preserves (BicategoricalCoherence.assoc' l m n i).iso.hom :=
  trans _ (α_ l m n).symm

instance bicategoricalComp {m : A ⟶ B} [Based f] [Based g] [Based h] [Based m]
    (η : f ⟶ g) (θ : h ⟶ m) [BicategoricalCoherence g h]
    [Preserves (BicategoricalCoherence.iso (f := g) (g := h)).hom] [Preserves η] [Preserves θ] :
    Preserves (η ⊗≫ θ) :=
  comp₂ η (_ ≫ θ)

instance bicategoricalIsoComp {m : A ⟶ B} [Based f] [Based g] [Based h] [Based m]
    (η : f ≅ g) (θ : h ≅ m) [BicategoricalCoherence g h]
    [Preserves (BicategoricalCoherence.iso (f := g) (g := h)).hom] [Preserves η.hom]
    [Preserves θ.hom] : Preserves (η ≪⊗≫ θ).hom :=
  trans η (_ ≪≫ θ)

end Preserves

end Alg2

end Morita
