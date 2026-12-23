/-
The Segal condition on the nerve of a tricategory.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.CellExtension
import Canon.Lemmas.StatementNotions.SegalNerve.Existence
import Canon.Lemmas.StatementNotions.SegalNerve.MapExtension
import Canon.Lemmas.StatementNotions.SegalNerve.Tautological

/-!
# The Segal condition on the nerve of a tricategory

* `StatementNotions.SegalTricategory.CoherentString.isSegalNerve`: the coherent strings of
  endomorphisms of an object of a tricategory satisfy the Segal condition.
* `StatementNotions.SegalTricategory.CoherentString.isMonoidalPseudofunctor_arrow`: the monoidal
  pseudofunctor from the Segal form of a tricategory with one object.
* `StatementNotions.SegalTricategory.CoherentString.isBiequivalence_arrow`: it is a biequivalence.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory Opposite CobordismLurie
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod Simplicial

namespace StatementNotions.SegalTricategory

/-- Objects with equivalent images under a local equivalence are equivalent. -/
theorem equivalent_of_obj {A B : Type*} [Bicategory A] [Bicategory B] (E : A ⥤ᵖ B)
    (hE : ∀ x y, (E.mapFunctor x y).IsEquivalence) {x y : A}
    (h : Equivalent B (E.obj x) (E.obj y)) : Equivalent A x y := by
  obtain ⟨f', g', ⟨η⟩, ⟨ε⟩⟩ := h
  let f := (E.mapFunctor x y).objPreimage f'
  let g := (E.mapFunctor y x).objPreimage g'
  let ef : E.map f ≅ f' := (E.mapFunctor x y).objObjPreimageIso f'
  let eg : E.map g ≅ g' := (E.mapFunctor y x).objObjPreimageIso g'
  exact ⟨f, g, ⟨(E.mapFunctor x x).preimageIso (E.mapId x ≪≫ η ≪≫ whiskerRightIso ef.symm g' ≪≫
      whiskerLeftIso (E.map f) eg.symm ≪≫ (E.mapComp f g).symm)⟩,
    ⟨(E.mapFunctor y y).preimageIso (E.mapComp g f ≪≫ whiskerRightIso eg (E.map f) ≪≫
      whiskerLeftIso g' ef ≪≫ ε ≪≫ (E.mapId y).symm)⟩⟩

/-- Functors that are together an equivalence after equivalences are together an equivalence. -/
theorem isEquivalence_pi'_of_comp {ι : Type*} {A : Type*} [Category A] {B C : ι → Type*}
    [∀ i, Category (B i)] [∀ i, Category (C i)] (F : ∀ i, A ⥤ B i) (G : ∀ i, B i ⥤ C i)
    (hG : ∀ i, (G i).IsEquivalence) (h : (Functor.pi' fun i => F i ⋙ G i).IsEquivalence) :
    (Functor.pi' F).IsEquivalence := by
  have : (Functor.pi' F ⋙ Functor.pi G).IsEquivalence := h
  exact Functor.isEquivalence_of_comp_right _ (Functor.pi G)

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {n : ℕ} {v : Fin (n + 1) → 𝒯.Obj}

namespace CoherentString

/-- There are coherent strings with given arrows, up to equivalence. -/
theorem exists_string (x : ∀ i : Fin n, 𝒯.Hom (v i.castSucc) (v i.succ)) :
    ∃ S : CoherentString v, ∀ i : Fin n,
      ∃ f : S.arr i.castSucc i.succ i.castSucc_le_succ ⟶ x i, Bicategory.IsEquivalence f :=
  have ⟨S, hS, h⟩ := ArrowString.exists_coherent x
  ⟨⟨S, hS⟩, h⟩

/-- Maps of strings are given by their values at the arrows between successive vertices. -/
theorem isEquivalence_spine (S S' : CoherentString v) : (Functor.pi' fun i : Fin n =>
    (arrow (v := v) i.castSucc_le_succ).mapFunctor S S').IsEquivalence where
  faithful := ⟨fun {M N} φ ψ h => (ArrowString.Over.existsUnique_cell M N fun i =>
    φ.app i.castSucc_le_succ).unique (fun _ => rfl) fun i => (congrFun h i).symm⟩
  full := ⟨fun {M N} φ => by
    obtain ⟨ψ, h, -⟩ := ArrowString.Over.existsUnique_cell M N φ
    exact ⟨ψ, funext h⟩⟩
  essSurj := ⟨fun f => by
    obtain ⟨M, h⟩ := ArrowString.exists_over S.coherent S'.coherent f
    exact ⟨M, ⟨Pi.isoMk fun i => (h i).some⟩⟩⟩

/-- Maps of strings of one arrow are given by their values at this arrow. -/
theorem isEquivalence_arrow {v : Fin 2 → 𝒯.Obj} (S S' : CoherentString v) :
    ((arrow (v := v) (Fin.zero_le 1)).mapFunctor S S').IsEquivalence where
  faithful := ⟨fun {M N} φ ψ h => (ArrowString.Over.existsUnique_cell M N fun i =>
    φ.app i.castSucc_le_succ).unique (fun _ => rfl) fun i => match i with
      | 0 => h.symm⟩
  full := ⟨fun {M N} φ => by
    obtain ⟨ψ, h, -⟩ := ArrowString.Over.existsUnique_cell M N fun i => match i with
      | 0 => φ
    exact ⟨ψ, h 0⟩⟩
  essSurj := ⟨fun f => by
    obtain ⟨M, h⟩ := ArrowString.exists_over S.coherent S'.coherent fun i => match i with
      | 0 => f
    exact ⟨M, h 0⟩⟩

/-- The nerve satisfies the Segal condition. -/
theorem isSegalNerve (a : 𝒯.Obj) : IsSegalNerve a := by
  intro m
  refine ⟨fun S S' => ?_, fun b => ?_⟩
  · exact isEquivalence_pi'_of_comp _ (fun i => (arrow (v := fun _ : Fin 2 => a)
      (Fin.zero_le 1)).mapFunctor (comap (SimplexCategory.mkOfSucc i).toOrderHom S)
        (comap (SimplexCategory.mkOfSucc i).toOrderHom S'))
      (fun i => isEquivalence_arrow _ _) (isEquivalence_spine S S')
  · obtain ⟨S, hS⟩ := exists_string (v := fun _ : Fin (m + 1) => a) fun i =>
      (toArrowString (b i)).arr 0 1 (Fin.zero_le 1)
    exact ⟨S, fun i => equivalent_of_obj (arrow (v := fun _ : Fin 2 => a)
      (Fin.zero_le 1)) isEquivalence_arrow (hS i)⟩

/-- The tautological trifunctor as a monoidal pseudofunctor. -/
def isMonoidalPseudofunctor_arrow (𝒯 : AlgebraicTricategory.{w, v, u, u₀}) [Unique 𝒯.Obj] :
    IsMonoidalPseudofunctor (segalForm (isSegalNerve (default : 𝒯.Obj))) 𝒯
      (arrow (v := fun _ : Fin 2 => default) (Fin.zero_le 1)) where
  toTrifunctor := tautological (isSegalNerve default)
  hom_heq := .rfl

/-- The coherent strings of one arrow are the arrows, up to biequivalence. -/
theorem isBiequivalence_arrow (v : Fin 2 → 𝒯.Obj) :
    (arrow (v := v) (Fin.zero_le 1)).IsBiequivalence := by
  refine ⟨fun x => ?_, isEquivalence_arrow⟩
  obtain ⟨S, hS⟩ := exists_string (v := v) fun i => match i with
    | 0 => x
  obtain ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ := hS 0
  exact ⟨S, ⟨.mkOfAdjointifyCounit η ε⟩⟩

end CoherentString

end StatementNotions.SegalTricategory
