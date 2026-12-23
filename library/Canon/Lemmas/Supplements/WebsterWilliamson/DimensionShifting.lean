import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.ClassicalLanglands.RightDerivedDegreeZero
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedTriangulated
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LocalisedSheaves

/-!
# Dimension shifting

Let `Z 0 ⟶ T 0 ⟶ T 1 ⟶ ⋯` be a resolution by objects on which the higher derived functors of a left
exact functor `G` vanish. The derived functors at `Z 0` are the cohomology of the complex of the
objects `G (T n)`.

## Main definition

* `Supplements.WebsterWilliamson.derivedFunctor G i`: the derived functor in degree `i`.

## Main results

* `Supplements.WebsterWilliamson.isIso_toRightDerivedPlusSingle`: the objects without higher
  derived functors.
* `Supplements.WebsterWilliamson.nonempty_derivedFunctor_succ_iso`: the derived functors in
  positive degrees.
* `Supplements.WebsterWilliamson.prop_derivedFunctor`: the classes that contain them.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated WebsterWilliamson

noncomputable section

namespace Supplements.WebsterWilliamson

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] [EnoughInjectives A] (G : A ⥤ B) [G.Additive]

/-- The right derived functor of `G` in degree `i`. -/
abbrev derivedFunctor (i : ℤ) : A ⥤ B :=
  Plus.singleFunctor A 0 ⋙ G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B i

variable {G} in
/-- A short exact sequence gives a long exact sequence. -/
theorem exists_derivedFunctor_exact {X : ShortComplex A} (hX : X.ShortExact) (i j : ℤ)
    (h : i + 1 = j) :
    ∃ (δ : (derivedFunctor G i).obj X.X₃ ⟶ (derivedFunctor G j).obj X.X₁)
      (w : (derivedFunctor G i).map X.g ≫ δ = 0) (w' : δ ≫ (derivedFunctor G j).map X.f = 0),
      (ShortComplex.mk _ _ w).Exact ∧ (ShortComplex.mk _ _ w').Exact := by
  let := G.rightDerivedPlusCommShift
  have := G.isTriangulated_rightDerivedFunctorPlus
  obtain ⟨_, h'⟩ := exists_singleFunctor_distinguished hX
  have h' := Plus.ι.map_distinguished _ (G.rightDerivedFunctorPlus.map_distinguished _ h')
  exact ⟨_, _, _, HomologySequence.exact₃ _ h' i j h, HomologySequence.exact₁ _ h' i j h⟩

variable [PreservesFiniteLimits G]

/-- A left exact functor is its derived functor in degree zero. -/
def derivedFunctorZeroIso : G ≅ derivedFunctor G 0 :=
  let τ := Functor.whiskerRight G.toRightDerivedPlusSingle (Plus.homologyFunctor B 0)
  have (X : A) : IsIso (τ.app X) := G.isIso_homology_map_toRightDerivedPlusSingle X
  have := NatIso.isIso_of_isIso_app τ
  let e := asIso τ
  Functor.isoWhiskerLeft G (singleFunctorCompHomologyFunctorIso B 0).symm ≪≫ e

variable {G}

/-- The complex of an object in an adapted class. -/
theorem isIso_toRightDerivedPlusSingle {P : ObjectProperty A} (hP : G.IsAcyclicClass P) {X : A}
    (hX : P X) : IsIso (G.toRightDerivedPlusSingle.app X) := by
  have := hP.isIso_rightDerivedFunctorPlusUnit_app
    ⟨(CochainComplex.singleFunctor A 0).obj X, 0, inferInstance⟩ fun n ↦ by
      obtain rfl | hn := eq_or_ne n 0
      · exact hP.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).symm hX
      · exact hP.of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
  exact IsIso.comp_isIso' (inferInstanceAs
    (IsIso (Plus.Qh.map (G.mapHomotopyCategoryPlusSingleFunctorIso.inv.app X)))) this

omit [PreservesFiniteLimits G] in
/-- An object without higher derived functors. -/
theorem isZero_derivedFunctor {X : A} (h : IsIso (G.toRightDerivedPlusSingle.app X)) {i : ℤ}
    (hi : i ≠ 0) : IsZero ((derivedFunctor G i).obj X) :=
  (show IsZero ((homologyFunctor B i).obj ((singleFunctor B 0).obj (G.obj X))) from
    hi.lt_or_gt.elim (fun hi ↦ isZero_of_isGE _ 0 i hi) fun hi ↦ isZero_of_isLE _ 0 i hi).of_iso
      ((Plus.homologyFunctor B i).mapIso (asIso (G.toRightDerivedPlusSingle.app X)).symm)

variable {Z T : ℕ → A} {i : ∀ n, Z n ⟶ T n} {p : ∀ n, T n ⟶ Z (n + 1)} {w : ∀ n, i n ≫ p n = 0}
  (hS : ∀ n, (ShortComplex.mk _ _ (w n)).ShortExact)
  (hT : ∀ n (j : ℕ), IsZero ((derivedFunctor G (j + 1)).obj (T n)))

section

include hS

omit [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] in
/-- The kernels of the complex of the objects `G (T n)`. -/
theorem exact_map_comp (n : ℕ) :
    ∃ w, (ShortComplex.mk (G.map (i n)) (G.map (p n ≫ i (n + 1))) w).Exact := by
  have := (hS n).mono_f
  let φ : ShortComplex.mk _ _ (w n) ⟶
      .mk (i n) (p n ≫ i (n + 1)) (by rw [reassoc_of% w, zero_comp]) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := i (n + 1) }
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := (hS (n + 1)).mono_f
  exact ⟨_, ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
    (hS n).exact).map_of_mono_of_preservesKernel G (hS n).mono_f inferInstance⟩

omit [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] in
/-- The complex of the objects `G (T n)` is exact where the cokernels vanish. -/
theorem exact_map_comp_of_isZero {n : ℕ} (h : IsZero (cokernel (G.map (p n)))) : ∃ w,
    (ShortComplex.mk (G.map (p n ≫ i (n + 1))) (G.map (p (n + 1) ≫ i (n + 1 + 1))) w).Exact := by
  obtain ⟨w', h'⟩ := exact_map_comp (G := G) hS (n + 1)
  have h₀ : G.map (p n ≫ i (n + 1)) ≫ G.map (p (n + 1) ≫ i (n + 1 + 1)) = 0 := by
    rw [G.map_comp (p n), Category.assoc, w', comp_zero]
  let φ : ShortComplex.mk _ _ h₀ ⟶ .mk _ _ w' :=
    { τ₁ := G.map (p n), τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
  have : Epi φ.τ₁ := Preadditive.epi_of_isZero_cokernel _ h
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact ⟨h₀, (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 h'⟩

end

include hS hT

/-- **Dimension shifting**: the derived functors of `G` in positive degrees, computed with a
resolution by objects without higher derived functors. -/
theorem nonempty_derivedFunctor_succ_iso (m n : ℕ) :
    Nonempty ((derivedFunctor G (m + 1)).obj (Z n) ≅ cokernel (G.map (p (n + m)))) := by
  induction m generalizing n with
  | zero =>
    obtain ⟨δ, w, w', h₁, h₂⟩ := exists_derivedFunctor_exact (G := G) (hS n) 0 (0 + 1) rfl
    have : Epi (ShortComplex.mk _ _ w).g :=
      (ShortComplex.exact_iff_epi _ ((hT n 0).eq_of_tgt _ _)).1 h₂
    let e := derivedFunctorZeroIso G
    exact ⟨(h₁.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel _)).trans
      (cokernel.mapIso _ _ (e.symm.app _) (e.symm.app _) (e.inv.naturality (p n)))⟩
  | succ m ih =>
    obtain ⟨e⟩ := ih (n + 1)
    obtain ⟨δ, w, w', h₁, h₂⟩ := exists_derivedFunctor_exact (G := G) (hS n) (m + 1)
      ((m + 1 : ℕ) + 1) (by simp)
    have : Epi δ := (ShortComplex.exact_iff_epi _ ((hT n (m + 1)).eq_of_tgt _ _)).1 h₂
    have : Mono δ := (ShortComplex.exact_iff_mono _ ((hT n m).eq_of_src _ _)).1 h₁
    have := isIso_of_mono_of_epi δ
    exact ⟨(asIso δ).symm ≪≫ e ≪≫
      eqToIso (congrArg (fun a ↦ cokernel (G.map (p a))) (by lia))⟩

/-- The classes that contain the derived functors of `G` at `Z n`. -/
theorem prop_derivedFunctor {Q : ObjectProperty B} [Q.IsClosedUnderIsomorphisms] [Q.ContainsZero]
    {n : ℕ} {j : ℤ} (h₀ : j = 0 → Q (G.obj (Z n)))
    (h : ∀ m : ℕ, j = m + 1 → Q (cokernel (G.map (p (n + m))))) :
    Q ((derivedFunctor G j).obj (Z n)) := by
  obtain hj | rfl | hj := lt_trichotomy j 0
  · exact Q.prop_of_isZero (G.isZero_homology_rightDerivedFunctorPlus_single _ _ hj)
  · exact Q.prop_of_iso ((derivedFunctorZeroIso G).app _) (h₀ rfl)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨(j - 1).toNat, by lia⟩
    obtain ⟨e⟩ := nonempty_derivedFunctor_succ_iso hS hT m n
    exact Q.prop_of_iso e.symm (h m rfl)

end Supplements.WebsterWilliamson
