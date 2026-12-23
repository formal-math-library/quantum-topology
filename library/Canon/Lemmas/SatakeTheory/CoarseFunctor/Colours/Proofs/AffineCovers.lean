import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses

/-!
# Connective covers along affine maps

Let `j : U ⟶ T` be an affine map.  A connective sheaf `W` on `U` receives an arrow from the pullback
of its pushforward, whose fibre is connective again.  So maps from `W` to sheaves without higher
homology are determined after this arrow.

## Main results

* `SatakeTheory.CoarseFunctor.exists_connective_cover`.
-/

universe u

open CategoryTheory Category Limits Pretriangulated Opposite Simplicial SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Counit

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {P : C ⥤ D} [P.CommShift ℤ] [P.PreservesZeroMorphisms] {R : D ⥤ C}

/-- The right adjoint takes the fibre of the counit to a subobject. -/
theorem mono_map_of_counit (A : P ⊣ R) {W F : D} {i : F ⟶ P.obj (R.obj W)} {δ : W ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i (A.counit.app W) δ ∈ distTriang D) : Mono (R.map i) := by
  have h0 (X : C) (Y : D) : A.homEquiv X Y 0 = 0 := (A.homEquiv X Y).symm.injective (by
    rw [Equiv.symm_apply_apply, A.homEquiv_counit, Functor.map_zero, zero_comp])
  refine (Preadditive.mono_iff_cancel_zero _).2 fun X x hx => ?_
  obtain ⟨y, rfl⟩ := (A.homEquiv X F).surjective x
  have hy : y ≫ i = 0 := (A.homEquiv _ _).injective (by rw [A.homEquiv_naturality_right, hx, h0])
  obtain ⟨g, hg⟩ : ∃ g : (P.obj X)⟦(1 : ℤ)⟧ ⟶ W, y⟦(1 : ℤ)⟧' = g ≫ δ :=
    Triangle.coyoneda_exact₁ _ hT ((shiftFunctor D (1 : ℤ)).map y) (by
      change y⟦(1 : ℤ)⟧' ≫ i⟦(1 : ℤ)⟧' = 0
      rw [← Functor.map_comp, hy, Functor.map_zero])
  have hg' := (A.homEquiv _ _).symm_apply_apply ((P.commShiftIso (1 : ℤ)).hom.app X ≫ g)
  rw [A.homEquiv_counit] at hg'
  have hε : A.counit.app W ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
  rw [(shiftFunctor D (1 : ℤ)).map_injective (a₁ := y) (a₂ := 0) (by
    rw [hg, Functor.map_zero, ← cancel_epi ((P.commShiftIso (1 : ℤ)).hom.app X), ← assoc, ← hg',
      assoc, hε, comp_zero, comp_zero]), h0]

omit [Preadditive C] [HasShift C ℤ] in
/-- Arrows that agree after an arrow whose suspended fibre has no maps to the target. -/
theorem eq_of_comp_eq_of_fibre {W M E F : D} {i : F ⟶ E} {ε : E ⟶ W} {δ : W ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i ε δ ∈ distTriang D) (h : Subsingleton (F⟦(1 : ℤ)⟧ ⟶ M)) {f f' : W ⟶ M}
    (hf : ε ≫ f = ε ≫ f') : f = f' := by
  obtain ⟨g, hg⟩ : ∃ g : F⟦(1 : ℤ)⟧ ⟶ M, f - f' = δ ≫ g :=
    Triangle.yoneda_exact₃ _ hT (f - f') (by
      change ε ≫ (f - f') = 0
      rw [Preadditive.comp_sub, hf, sub_self])
  rw [← sub_eq_zero, hg, h.elim g 0, comp_zero]

end Counit

variable {k : Type u} [Field k] [CharZero k] {U T : Prestack k} {j : U ⟶ T}

/-- Pushforward along an affine map detects connective sheaves. -/
theorem exists_pushforward_detects_connective (hj : leftFibrations (dgPointsMap j))
    (haff : IsAffineMorphism (dgPointsMap j)) :
    ∃ (R : qcohHo.obj (op U) ⥤ qcohHo.obj (op T)) (_ : sheafPullback j ⊣ R),
      ∀ M, connectiveHo T (R.obj M) → connectiveHo U M := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints T
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  obtain ⟨G, adj, -, -, -, hval⟩ := exists_affinePushforward j hj haff
    (isStableCategory_qcoh T).quasicategory (isStableCategory_qcoh U).quasicategory
  refine ⟨_, adj.homotopyCategoryAdjunction, fun M h p => ?_⟩
  obtain ⟨w, hw⟩ := (exists_isStronglyInitial_pointFibreProduct_iff (dgPointsMap j)
    ((dgPointsMap j).app _ p)).1 (haff _)
  obtain ⟨s, -, hs⟩ := exists_slice_vertex ((dgPointsMap j).app _ p)
  obtain ⟨v, hv, -⟩ := InfinityCat.exists_app_of_isPullback (IsPullback.of_hasPullback
    (dgPointsMap j) (altSlice.forget (SSet.const _ : Δ[0] ⟶ _))) p s hs.symm
  obtain ⟨e⟩ := hw.nonempty_edge v
  exact connective_valueTuple_of_edge M.as.as (isCoCartesianFibration_moduleFamilyProj k)
    ((e.map (Limits.pullback.fst (dgPointsMap j) (altSlice.forget _))).ofEq rfl hv)
    fun a n hn => (forall_homologyVanishes_affinePushforward_iff hq (hval hq _ w hw)
      M.as.as n).1 (fun a => h _ a n hn) a

/-- **Connective covers from the target of an affine map**: a connective sheaf receives an arrow
from the pullback of a connective sheaf that is seen by the maps to sheaves without higher homology.
-/
theorem exists_connective_cover [∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
    [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
    [∀ T : Prestack k, Limits.HasZeroObject (qcohHo.obj (op T))]
    [∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
    [∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
    [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
    [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
    (hj : leftFibrations (dgPointsMap j)) (haff : IsAffineMorphism (dgPointsMap j))
    {W : qcohHo.obj (op U)} (hW : connectiveHo U W) :
    ∃ (B : qcohHo.obj (op T)) (ε : (sheafPullback j).obj B ⟶ W), connectiveHo T B ∧
      ∀ M : qcohHo.obj (op U), (∀ D, connectiveHo U D → Subsingleton (D⟦(1 : ℤ)⟧ ⟶ M)) →
        ∀ f f' : W ⟶ M, ε ≫ f = ε ≫ f' → f = f' := by
  obtain ⟨R, A, hR⟩ := exists_pushforward_detects_connective hj haff
  have hR' {M} (hM : connectiveHo U M) : connectiveHo T (R.obj M) :=
    connectiveHo_of_couniversal hj haff (a := A.counit.app M) (fun N => (congrArg Function.Bijective
      (funext fun f => A.homEquiv_counit _ _ f)).mp (A.homEquiv N M).symm.bijective) hM
  refine ⟨R.obj W, A.counit.app W, hR' hW, fun M hM f f' hf => ?_⟩
  obtain ⟨D, i, δ, hT⟩ := distinguished_cocone_triangle₁ (A.counit.app W)
  have hi : Mono (R.map i) := mono_map_of_counit A hT
  have := SplitMonoCategory.isSplitMono_of_mono (R.map i)
  exact eq_of_comp_eq_of_fibre hT (hM D (hR D ((connectiveHo T).prop_of_retract
    ⟨R.map i, retraction (R.map i), IsSplitMono.id _⟩
      (hR' (connectiveHo_pullback j (hR' hW)))))) hf

end SatakeTheory.CoarseFunctor

end
