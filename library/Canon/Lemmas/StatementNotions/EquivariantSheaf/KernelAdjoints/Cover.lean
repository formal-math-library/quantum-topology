/-
Transformations invertible at coherent sheaves that cover all others.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherentEndomorphisms

/-!
# Transformations invertible at a covering class of coherent sheaves

Let an exact functor raise the degrees of coherent sheaves by a bounded amount.  An endomorphism of
it on bounded coherent objects is invertible as soon as every coherent sheaf is a quotient of one at
all of whose shifts it is invertible: going down from high degrees, the four lemma for the
cohomology of the values gives it in every degree.

## Main results

* `FurtherTheory.EquivariantSheaf.isIso_app_of_cover`
-/

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram

open DerivedCategory (homologyFunctor singleFunctor)

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} [IsNoetherianFlat X]

/-- The four lemma for the values of a transformation of functors at composable morphisms. -/
theorem epi_app_of_exact {C A : Type*} [Category C] [Category A] [Abelian A] {F : C ⥤ A}
    (t : F ⟶ F) {K L M N : C} (f : K ⟶ L) (g : L ⟶ M) (h : M ⟶ N)
    (w : F.map f ≫ F.map g = 0) (w' : F.map g ≫ F.map h = 0)
    (e : (ShortComplex.mk _ _ w).Exact) (e' : (ShortComplex.mk _ _ w').Exact)
    [Epi (t.app K)] [Epi (t.app M)] [Mono (t.app N)] : Epi (t.app L) := by
  rw [epi_iff_surjective_up_to_refinements]
  intro B b
  obtain ⟨B₁, π₁, _, m, hm⟩ := surjective_up_to_refinements_of_epi (t.app M) (b ≫ F.map g)
  have hm' : m ≫ F.map h = 0 := by
    rw [← cancel_mono (t.app N), Category.assoc, t.naturality, ← reassoc_of% hm, w', zero_comp,
      comp_zero, comp_zero]
  obtain ⟨B₂, π₂, _, l, hl⟩ := e'.exact_up_to_refinements m hm'
  have hk : (π₂ ≫ π₁ ≫ b - l ≫ t.app L) ≫ F.map g = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc, ← t.naturality,
      hm, sub_eq_zero, reassoc_of% hl]
  obtain ⟨B₃, π₃, _, k, hk'⟩ := e.exact_up_to_refinements _ hk
  obtain ⟨B₄, π₄, _, k', hk''⟩ := surjective_up_to_refinements_of_epi (t.app K) k
  refine ⟨B₄, π₄ ≫ π₃ ≫ π₂ ≫ π₁, inferInstance, π₄ ≫ π₃ ≫ l + k' ≫ F.map f, ?_⟩
  have h₁ : π₄ ≫ π₃ ≫ (π₂ ≫ π₁ ≫ b - l ≫ t.app L) = k' ≫ F.map f ≫ t.app L := by
    rw [t.naturality, ← reassoc_of% hk'', hk']
  rw [Preadditive.comp_sub, Preadditive.comp_sub, sub_eq_iff_eq_add] at h₁
  simp only [Category.assoc, Preadditive.add_comp]
  rw [h₁, add_comm]

/-- **A transformation is invertible if it is so at the shifts of coherent sheaves that cover all
coherent ones.** -/
theorem isIso_app_of_cover {F : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules}
    [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ A, isBoundedCoherent X A → isBoundedCoherent Y (F.obj A))
    (t : (isBoundedCoherent X).ι ⋙ F ⟶ (isBoundedCoherent X).ι ⋙ F) (b : ℤ)
    (hb : ∀ M, IsCoherent M → ∀ n j : ℤ, n + b < j →
      IsZero ((homologyFunctor Y.Modules j).obj (F.obj ((singleFunctor X.Modules n).obj M))))
    (h : ∀ M : X.Modules, IsCoherent M → ∃ (L : X.Modules) (hL : IsCoherent L) (f : L ⟶ M),
      Epi f ∧ ∀ n : ℤ, IsIso (t.app ⟨_, isBoundedCoherent_singleFunctor hL n⟩))
    (A : BoundedCoherentDerived X) : IsIso (t.app A) := by
  refine isIso_app_of_isIso_single t
    (fun M hM n => (DerivedCategory.isIso_iff (C := Y.Modules) _).2 fun j => ?_) A
  suffices key : ∀ (k : ℕ) (M : X.Modules), IsCoherent M → ∀ (n j : ℤ)
      (A : BoundedCoherentDerived X), Nonempty (A.obj ≅ (singleFunctor X.Modules n).obj M) →
        n + b < j + k → IsIso ((homologyFunctor Y.Modules j).map (t.app A)) from
    key (n + b + 1 - j).toNat M hM n j _ ⟨Iso.refl _⟩ (by omega)
  intro k
  induction k with
  | zero =>
    rintro M hM n j A ⟨e⟩ hj
    have hz : IsZero ((homologyFunctor Y.Modules j).obj (F.obj A.obj)) :=
      (hb M hM n j (by omega)).of_iso ((homologyFunctor Y.Modules j).mapIso (F.mapIso e))
    exact ⟨0, hz.eq_of_src _ _, hz.eq_of_src _ _⟩
  | succ k ih =>
    rintro M hM n j A ⟨e⟩ hj
    obtain ⟨L, hL, f, hf, hLt⟩ := h M hM
    have hK : IsCoherent (kernel f) := IsCoherent.kernel
      (S := ShortComplex.mk (kernel.ι f) f (kernel.condition f))
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f)) hL hM
    let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f) }
    let hS' := hS.map_of_exact (HomologicalComplex.single X.Modules (ComplexShape.up ℤ) n)
    let T := DerivedCategory.triangleOfSES hS'
    have hT : T ∈ distTriang _ := DerivedCategory.triangleOfSES_distinguished hS'
    let i := DerivedCategory.singleFunctorIsoCompQ X.Modules n
    have hQ {M : X.Modules} (hM : IsCoherent M) : isBoundedCoherent X (DerivedCategory.Q.obj
        ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) n).obj M)) :=
      (isBoundedCoherent X).prop_of_iso (i.app M) (isBoundedCoherent_singleFunctor hM n)
    let i' (M : X.Modules) : (DerivedCategory.Q.obj ((HomologicalComplex.single X.Modules
        (ComplexShape.up ℤ) n).obj M))⟦(1 : ℤ)⟧ ≅ (singleFunctor X.Modules (n - 1)).obj M :=
      (shiftFunctor _ (1 : ℤ)).mapIso (i.app M).symm ≪≫
        ((DerivedCategory.singleFunctors X.Modules).shiftIso 1 (n - 1) n (by omega)).app M
    let H := homologyFunctor Y.Modules j
    let τ := Functor.whiskerRight t H
    let A₁ : BoundedCoherentDerived X := ⟨T.obj₁⟦(1 : ℤ)⟧, isBoundedCoherent_shift (hQ hK) 1⟩
    let A₂ : BoundedCoherentDerived X := ⟨T.obj₂, hQ hL⟩
    let A₂' : BoundedCoherentDerived X := ⟨T.obj₂⟦(1 : ℤ)⟧, isBoundedCoherent_shift (hQ hL) 1⟩
    let A₃ : BoundedCoherentDerived X := ⟨T.obj₃, hQ hM⟩
    have h₁ : IsIso (τ.app A₁) := ih _ hK (n - 1) j A₁ ⟨i' _⟩ (by push_cast at hj ⊢; omega)
    have h₂ : IsIso (t.app A₂) := (NatTrans.isIso_app_iff_of_iso t
      ((isBoundedCoherent X).isoMk (i.app L))).1 (hLt n)
    have h₂' : IsIso (t.app A₂') := (NatTrans.isIso_app_iff_of_iso t
      ((isBoundedCoherent X).isoMk (i' L).symm)).1 (hLt (n - 1))
    have h₂τ : IsIso (τ.app A₂) := inferInstanceAs (IsIso (H.map (t.app A₂)))
    have h₂τ' : IsIso (τ.app A₂') := inferInstanceAs (IsIso (H.map (t.app A₂')))
    have h₃ : Epi (τ.app A₃) := epi_app_of_exact τ (K := A₂) (M := A₁) (N := A₂')
      (ObjectProperty.homMk T.mor₂) (ObjectProperty.homMk T.mor₃)
      (ObjectProperty.homMk (-(shiftFunctor _ (1 : ℤ)).map T.mor₁)) _ _
      (H.map_distinguished_exact _ (F.map_distinguished _ (rot_of_distTriang _ hT)))
      (H.map_distinguished_exact _
        (F.map_distinguished _ (rot_of_distTriang _ (rot_of_distTriang _ hT))))
    have h₄ : IsIso (τ.app A₃) := ((hF _ A₃.property).2 j).isIso_of_epi _
    exact (NatTrans.isIso_app_iff_of_iso τ
      ((isBoundedCoherent X).isoMk (e ≪≫ i.app M))).2 h₄

end FurtherTheory.EquivariantSheaf
