import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.ColocalArrows
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Couniversal arrows in products of categories

Let a functor between products of categories be a product of functors.  An arrow out of one of its
values through which all such factor uniquely has components with the same property.  If one of the
functors is an equivalence, then the component there is invertible.

## Main results

* `SatakeTheory.bijective_component`: components of couniversal arrows.
* `SatakeTheory.IsColocal.isIso`: colocal arrows for an equivalence.
-/

open CategoryTheory Functor

namespace SatakeTheory

/-- A factor of a bijective product of maps is bijective if the other sources are not empty. -/
theorem bijective_of_bijective_piMap {ι : Type*} {S T : ι → Type*} {f : ∀ i, S i → T i}
    (h : Function.Bijective (Pi.map f)) {i : ι} (hne : ∀ j ≠ i, Nonempty (S j)) :
    Function.Bijective (f i) := by
  classical
  refine ⟨fun x y e => ?_, fun t => ?_⟩
  · have : ∀ j, Nonempty (S j) := fun j =>
      if hj : j = i then hj ▸ ⟨x⟩ else hne j hj
    exact Pi.map_injective.1 h.1 i e
  · obtain ⟨s, hs⟩ := h.2 fun j => if hj : j = i then hj ▸ t else f j (hne j hj).some
    exact ⟨s i, (congrFun hs i).trans (dif_pos rfl)⟩

section

variable {C D : Type*} [Category* C] [Category* D] {Φ : C ⥤ D} [Φ.IsEquivalence]

/-- Colocal arrows for an equivalence are invertible. -/
theorem IsColocal.isIso {w w' : D} {e : w ⟶ w'} (h : IsColocal Φ e) : IsIso e :=
  have := (isColocal_iff_isIso Φ.asEquivalence.toAdjunction).1 h
  isIso_of_reflects_iso e Φ.asEquivalence.inverse

end

variable {ι : Type*} {A B : Type*} [Category* A] [Category* B] {A' B' : ι → Type*}
  [∀ i, Category* (A' i)] [∀ i, Category* (B' i)] {E : ∀ i, A ⥤ A' i} {E' : ∀ i, B ⥤ B' i}
  [(Functor.pi' E).IsEquivalence] [(Functor.pi' E').IsEquivalence] {Φ : A ⥤ B}
  {Ψ : ∀ i, A' i ⥤ B' i} (α : ∀ i, Φ ⋙ E' i ≅ E i ⋙ Ψ i)

/-- **Components of couniversal arrows** of a product of functors are couniversal. -/
theorem bijective_component {a : A} {y : B} {c : Φ.obj a ⟶ y}
    (h : ∀ b, Function.Bijective fun ψ : b ⟶ a => Φ.map ψ ≫ c) (i : ι) (N : A' i) :
    Function.Bijective fun ψ : N ⟶ (E i).obj a =>
      (Ψ i).map ψ ≫ (α i).inv.app a ≫ (E' i).map c := by
  classical
  let P := Functor.pi' E
  let P' := Functor.pi' E'
  let b : A := P.objPreimage (Function.update (fun j => (E j).obj a) i N)
  let e : ∀ j, (E j).obj b ≅ Function.update (fun j => (E j).obj a) i N j := fun j =>
    Pi.isoApp (P.objObjPreimageIso _) j
  let e₀ : N ≅ (E i).obj b := eqToIso (Function.update_self i N _).symm ≪≫ (e i).symm
  have hne : ∀ j ≠ i, Nonempty ((E j).obj b ⟶ (E j).obj a) := fun j hj =>
    ⟨(e j).hom ≫ eqToHom (Function.update_of_ne hj N _)⟩
  let f : ∀ j, ((E j).obj b ⟶ (E j).obj a) → ((Ψ j).obj ((E j).obj b) ⟶ (E' j).obj y) :=
    fun j ψ => (Ψ j).map ψ ≫ (α j).inv.app a ≫ (E' j).map c
  have hK : Function.Bijective fun (d : Φ.obj b ⟶ y) j => (α j).inv.app b ≫ (E' j).map d :=
    (Function.Bijective.piMap fun j => ((α j).app b).homFromEquiv.bijective).comp
      (FullyFaithful.ofFullyFaithful P').homEquiv.bijective
  have hf : Function.Bijective (Pi.map f) := by
    refine (Function.Bijective.of_comp_iff _
      (FullyFaithful.ofFullyFaithful P).homEquiv.bijective).1 ?_
    refine (congrArg Function.Bijective (funext fun ψ => funext fun j => ?_)).mp (hK.comp (h b))
    change (α j).inv.app b ≫ (E' j).map (Φ.map ψ ≫ c) = f j ((E j).map ψ)
    rw [Functor.map_comp]
    exact ((α j).inv.naturality_assoc ψ _).symm
  refine (congrArg Function.Bijective (funext fun ψ => ?_)).mp
    (((Ψ i).mapIso e₀).symm.homFromEquiv.bijective.comp ((bijective_of_bijective_piMap hf hne).comp
      e₀.homFromEquiv.bijective))
  simp [f]

end SatakeTheory
