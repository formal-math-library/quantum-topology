import Canon.Lemmas.MainEquivalence.Covectors.ModuleRules
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Crystals

/-!
# Rules for the covectors of crystals on which an algebra acts

## Main results

* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.of_distTriang`: distinguished triangles.
* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.of_retract`: direct summands.
* `SatakeTheory.CoarseFunctor.Joint.isCharacteristic_shift_iff`: translates.
* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.exists_of_cofan`: coproducts.
* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.restrict`: actions of two algebras.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open Pretriangulated
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  {F G : StableHomotopy (isStableCategory_qcoh X.deRham)} {α : A →ₐ[k] End F} {β : A →ₐ[k] End G}

/-- Maps that commute with the actions on crystals do so on the modules at a chart. -/
theorem chartAction_comp_map {f : F ⟶ G} (hf : ∀ a, α a ≫ f = f ≫ β a) (w : X.obj)
    [Algebra.Smooth k (X.p.obj w)] (i : ℤ) (a : A) :
    chartAction α w i a ≫ (chartModule w).map (f⟦i⟧' ) =
      (chartModule w).map (f⟦i⟧' ) ≫ chartAction β w i a := by
  have h := (shiftFunctor (StableHomotopy (isStableCategory_qcoh X.deRham)) i).congr_map (hf a)
  rw [Functor.map_comp, Functor.map_comp] at h
  have h' := (chartModule w).congr_map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  exact h'

variable {x : X.obj} [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x}

/-- **Direct summands** have fewer covectors. -/
theorem IsCharacteristic.of_retract (h : IsCharacteristic α χ ξ) {f : F ⟶ G} {g : G ⟶ F}
    (hg : ∀ a, β a ≫ g = g ≫ α a) (hfg : f ≫ g = 𝟙 F) : IsCharacteristic β χ ξ := by
  obtain ⟨w, hw, n, c, p, i, hwl, h⟩ := h
  have hi : (chartModule w).map (f⟦i⟧' ) ≫ (chartModule w).map (g⟦i⟧' ) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, hfg, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  exact ⟨w, hw, n, c, p, i, hwl, h.of_surjective (chartAction_comp_map hg w i)
    (Function.RightInverse.surjective fun y => congrArg (fun e => e.hom y) hi)⟩

/-- **Isomorphic crystals** have the same covectors. -/
theorem isCharacteristic_iff_of_iso (e : F ≅ G) (he : ∀ a, α a ≫ e.hom = e.hom ≫ β a) :
    IsCharacteristic α χ ξ ↔ IsCharacteristic β χ ξ :=
  ⟨fun h => h.of_retract (f := e.hom) (g := e.inv) (fun a => by
    rw [Iso.comp_inv_eq, Category.assoc, he, e.inv_hom_id_assoc]) e.hom_inv_id,
    fun h => h.of_retract he e.inv_hom_id⟩

/-- **Triangles**: a covector of the middle term is one of an outer term. -/
theorem IsCharacteristic.of_distTriang [IsNoetherianRing A]
    {T : Triangle (StableHomotopy (isStableCategory_qcoh X.deRham))} (hT : T ∈ distTriang _)
    {α₁ : A →ₐ[k] End T.obj₁} {α₂ : A →ₐ[k] End T.obj₂} {α₃ : A →ₐ[k] End T.obj₃}
    (h₁ : ∀ a, α₁ a ≫ T.mor₁ = T.mor₁ ≫ α₂ a) (h₂ : ∀ a, α₂ a ≫ T.mor₂ = T.mor₂ ≫ α₃ a)
    (h : IsCharacteristic α₂ χ ξ) : IsCharacteristic α₁ χ ξ ∨ IsCharacteristic α₃ χ ξ := by
  obtain ⟨w, hw, n, c, p, i, hwl, h⟩ := h
  have := Algebra.FiniteType.isNoetherianRing A (A ⊗[k] X.p.obj w)
  let := Functor.ShiftSequence.tautological (chartModule w) ℤ
  have hex := ((chartModule w).homologySequence_exact₂ T hT i)
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hex
  exact (h.of_exact (chartAction_comp_map h₁ w i) (chartAction_comp_map h₂ w i) hex).imp
    (fun h => ⟨w, hw, n, c, p, i, hwl, h⟩) (fun h => ⟨w, hw, n, c, p, i, hwl, h⟩)

/-- The modules of a translate on a chart, with the action. -/
theorem isCharacteristic_chartAction_shift_iff {w : X.obj} [Algebra.Smooth k (X.p.obj w)] {n : ℕ}
    {c : CoordinateSystem k (X.p.obj w) (Fin n)} {K : Type*} [CommRing K] [IsDomain K]
    {q : A ⊗[k] X.p.obj w →+* K} {η : Fin n → K} {j i i' : ℤ} (h : j + i = i') :
    c.IsCharacteristic (chartAction (((shiftFunctor (StableHomotopy
      (isStableCategory_qcoh X.deRham)) j).mapEndAlgHom F).comp α) w i) q η ↔
        c.IsCharacteristic (chartAction α w i') q η := by
  let e := (chartModule w).mapIso ((shiftFunctorAdd' (StableHomotopy
    (isStableCategory_qcoh X.deRham)) j i i' h).app F)
  have he (a : A) : chartAction α w i' a ≫ e.hom = e.hom ≫ chartAction (((shiftFunctor
      (StableHomotopy (isStableCategory_qcoh X.deRham)) j).mapEndAlgHom F).comp α) w i a := by
    have h' := (chartModule w).congr_map ((shiftFunctorAdd' (StableHomotopy
      (isStableCategory_qcoh X.deRham)) j i i' h).hom.naturality (α a))
    rw [Functor.map_comp, Functor.map_comp] at h'
    exact h'
  exact (CoordinateSystem.isCharacteristic_iff_of_iso e he).symm

/-- **Translates** have the same covectors. -/
theorem isCharacteristic_shift_iff (j : ℤ) : IsCharacteristic (((shiftFunctor (StableHomotopy
    (isStableCategory_qcoh X.deRham)) j).mapEndAlgHom F).comp α) χ ξ ↔ IsCharacteristic α χ ξ :=
  ⟨fun ⟨w, hw, n, c, p, i, hwl, h⟩ =>
    ⟨w, hw, n, c, p, j + i, hwl, (isCharacteristic_chartAction_shift_iff rfl).1 h⟩,
    fun ⟨w, hw, n, c, p, i, hwl, h⟩ =>
      ⟨w, hw, n, c, p, i - j, hwl, (isCharacteristic_chartAction_shift_iff (by abel)).2 h⟩⟩

/-- **Coproducts**: a covector of a coproduct is one of a term. -/
theorem IsCharacteristic.exists_of_cofan [IsNoetherianRing A] (h : IsCharacteristic α χ ξ)
    {J : Type u} {P : J → StableHomotopy (isStableCategory_qcoh X.deRham)}
    {γ : ∀ j, A →ₐ[k] End (P j)} {f : ∀ j, P j ⟶ F} (hf : ∀ j a, γ j a ≫ f j = f j ≫ α a)
    (hF : IsColimit (Cofan.mk F f)) : ∃ j, IsCharacteristic (γ j) χ ξ := by
  obtain ⟨w, hw, n, c, p, i, hwl, h⟩ := h
  have := Algebra.FiniteType.isNoetherianRing A (A ⊗[k] X.p.obj w)
  have hc : IsColimit (Cofan.mk ((chartModule w).obj (F⟦i⟧))
      fun j => (chartModule w).map ((f j)⟦i⟧' )) :=
    isColimitCofanMkObjOfIsColimit (chartModule w) _ _ (isColimitCofanMkObjOfIsColimit
      (shiftFunctor (StableHomotopy (isStableCategory_qcoh X.deRham)) i) _ _ hF)
  obtain ⟨j, h⟩ := h.exists_of_iSup_range (fun j => chartAction_comp_map (hf j) w i)
    (ModuleCat.iSup_range_eq_top_of_isColimit hc)
  exact ⟨j, w, hw, n, c, p, i, hwl, h⟩

/-- **Actions of two algebras**: covectors over one restrict to covectors over the other. -/
theorem IsCharacteristic.restrict (h : IsCharacteristic α χ ξ) (φ : B →ₐ[k] A) :
    IsCharacteristic (α.comp φ) (χ.comp φ) ξ := by
  obtain ⟨w, hw, n, c, p, i, hwl, h⟩ := h
  have hφ : Algebra.TensorProduct.productMap (χ.comp φ) (X.p.map p).hom =
      (Algebra.TensorProduct.productMap χ (X.p.map p).hom).comp
        (Algebra.TensorProduct.map φ (AlgHom.id k _)) := by
    ext <;> simp
  refine ⟨w, hw, n, c, p, i, hwl, ?_⟩
  rw [hφ]
  exact h.restrict φ (α := chartAction (α.comp φ) w i) fun _ => rfl

end SatakeTheory.CoarseFunctor.Joint

end
