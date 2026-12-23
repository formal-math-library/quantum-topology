/-
The dot of a circle at the point, with short kernel checks.
-/
import Canon.Lemmas.CategoryTheory.Triangulated.LinkedEnds
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.PointVariety
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PointLikeHom
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.CapFaithful

/-!
# The dot of a circle at the point

At a shift `X` of the structure sheaf of the point the composite of the cap and the transform of
`U[-1]{1}` is an extension of `X{2}[-2]` by `X`, and both map to nothing of bidegree twice that of
a dot.  So such maps vanish at the cap of `X`, and a dot that is not zero there sends the lower end
invertibly to the upper one.  Hence the dot of the circle, pushed through the cup, links the two
ends of the bubble.

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.hom_capTransform_dotShift_dotShift_eq_zero`
* `KernelCalculus.KhovanovStudies.KernelModels.linksEnds_circlePoint`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram CautisKamnitzer KernelCalculus.CautisKamnitzer

open DerivedCategory (homologyFunctor singleFunctor)

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

attribute [local instance] wordOrder

section General

variable {P : Type} [Preorder P] [Nonempty P] {Z : GradedRingDiagram P} [IsPointLike Z]

omit [Nonempty P] [IsPointLike Z] in
/-- The middle of a triangle has cohomology only where the ends have. -/
theorem isZero_homology_middle {A Y B : DerivedCategory Z.Modules} {f : A ⟶ Y} {g : Y ⟶ B}
    {δ : B ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g δ ∈ distTriang _) (j : ℤ)
    (hA : IsZero ((homologyFunctor Z.Modules j).obj A))
    (hB : IsZero ((homologyFunctor Z.Modules j).obj B)) :
    IsZero ((homologyFunctor Z.Modules j).obj Y) :=
  ShortComplex.Exact.isZero_of_both_zeros (DerivedCategory.HomologySequence.exact₂ _ hT j)
    (hA.eq_of_src _ _) (hB.eq_of_tgt _ _)

omit [Nonempty P] [IsPointLike Z] in
/-- An extension of a shift of the point, two degrees up, by it has cohomology in two degrees
only. -/
theorem isZero_homology_extension {s t : ℤ} {X : DerivedCategory Z.Modules}
    (hX : X = (Z.shiftTwist s t).obj (unitObject Z)) {Y : DerivedCategory Z.Modules}
    {f : X ⟶ Y}
    {g : Y ⟶ (Z.shiftTwist (-2) 2).obj X}
    {δ : (Z.shiftTwist (-2) 2).obj X ⟶
      X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang _) (j : ℤ) (h₁ : s + j ≠ 0) (h₂ : s + (-2 + j) ≠ 0) :
    IsZero ((homologyFunctor Z.Modules j).obj Y) := by
  subst hX
  exact isZero_homology_middle hT j (isZero_homology_shiftTwist_unit h₁)
    (isZero_homology_shiftTwist rfl (isZero_homology_shiftTwist_unit h₂))

/-- A map out of an extension of a shift of the point, two degrees up, by it is zero if its target
has no cohomology in the two degrees. -/
theorem hom_extension_eq_zero {s t : ℤ} {X : DerivedCategory Z.Modules}
    (hX : X = (Z.shiftTwist s t).obj (unitObject Z)) {Y B : DerivedCategory Z.Modules}
    {f : X ⟶ Y}
    {g : Y ⟶ (Z.shiftTwist (-2) 2).obj X}
    {δ : (Z.shiftTwist (-2) 2).obj X ⟶
      X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang _) {j : ℤ} (hj : s + j = 0)
    (h₁ : IsZero ((homologyFunctor Z.Modules j).obj B))
    (h₂ : IsZero ((homologyFunctor Z.Modules (2 + j)).obj B)) (u : Y ⟶ B) : u = 0 := by
  subst hX
  let X := (Z.shiftTwist s t).obj (unitObject Z)
  have hf : f ≫ u = 0 := hom_shiftTwist_unit_eq_zero
    (show IsZero ((homologyFunctor Z.Modules (-s)).obj B) by
      rwa [show -s = j by omega]) _
  obtain ⟨v, rfl⟩ : ∃ v : (Z.shiftTwist (-2) 2).obj X ⟶ B,
      u = g ≫ v := Triangle.yoneda_exact₂ _ hT u hf
  let e₀ : (Z.shiftTwist (-2) 2).obj X ≅
      (Z.shiftTwist (s - 2) (t + 2)).obj (unitObject Z) :=
    (Z.shiftTwistAddIso (show s + -2 = s - 2 by omega) rfl).app (unitObject Z)
  have hv : e₀.inv ≫ v = 0 := hom_shiftTwist_unit_eq_zero
    (show IsZero ((homologyFunctor Z.Modules (-(s - 2))).obj B) by
      rwa [show -(s - 2) = 2 + j by omega]) _
  rw [show v = 0 from (cancel_epi e₀.inv).1 (hv.trans comp_zero.symm)]
  exact comp_zero

/-- **A map of the bidegree of a dot on such an extension either vanishes or sends the lower end
invertibly to the upper one.**  The functors come with equations, so that the kernel compares the
spellings of the arguments only. -/
theorem isIso_or_eq_zero_of_extension {s t : ℤ} {X : DerivedCategory Z.Modules}
    (hX : X = (Z.shiftTwist s t).obj (unitObject Z)) {Y : DerivedCategory Z.Modules}
    {f : X ⟶ Y}
    {g : Y ⟶ (Z.shiftTwist (-2) 2).obj X}
    {δ : (Z.shiftTwist (-2) 2).obj X ⟶
      X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang _)
    (S : DerivedCategory Z.Modules ⥤ DerivedCategory Z.Modules) [S.IsEquivalence]
    (hS : S = Z.derivedTwist (-2) ⋙ shiftFunctor (DerivedCategory Z.Modules) (2 : ℤ))
    (u : Y ⟶ S.obj Y) : IsIso (f ≫ u ≫ S.map g) ∨ u = 0 := by
  subst hX hS
  let X := (Z.shiftTwist s t).obj (unitObject Z)
  let S := Z.derivedTwist (-2) ⋙ shiftFunctor (DerivedCategory Z.Modules) (2 : ℤ)
  let back : S.obj ((Z.shiftTwist (-2) 2).obj X) ≅ X :=
    (((Z.derivedTwist (-2)).commShiftIso (2 : ℤ)).symm.app _) ≪≫
      (Z.shiftTwistAddIso (show (-2 : ℤ) + 2 = 0 by omega) (show (2 : ℤ) + -2 = 0 by omega)).app
        X ≪≫ Z.shiftTwistZeroIso.app X
  by_cases h : (f ≫ u ≫ S.map g) ≫ back.hom = 0
  · right
    have hfug : (f ≫ u) ≫ S.map g = 0 := by
      rw [← cancel_mono back.hom, zero_comp, Category.assoc f u]
      exact h
    have h0 : ∀ v : X ⟶ S.obj X, v = 0 := fun v =>
      hom_shiftTwist_unit_eq_zero (isZero_homology_twist_shift (-2) 2 (-s) (2 + -s) rfl
        (isZero_homology_shiftTwist_unit (by omega))) v
    have hfu : f ≫ u = 0 := by
      let e := S.objObjPreimageIso X
      obtain ⟨m, hm⟩ := S.map_surjective (e.hom ≫ f ≫ u)
      have hg : m ≫ g = 0 := S.map_injective <| by
        rw [S.map_comp, hm, Category.assoc, hfug, comp_zero, S.map_zero]
      obtain ⟨k, rfl⟩ : ∃ k, m = k ≫ f := Triangle.coyoneda_exact₂ _ hT m hg
      have hek : e.inv ≫ S.map k = 0 := h0 _
      have hk : S.map k = 0 := (cancel_epi e.inv).1 (hek.trans comp_zero.symm)
      rw [← cancel_epi e.hom, comp_zero, ← hm, S.map_comp, hk, zero_comp]
    obtain ⟨v, rfl⟩ : ∃ v : (Z.shiftTwist (-2) 2).obj X ⟶ S.obj Y, u = g ≫ v :=
      Triangle.yoneda_exact₂ _ hT u hfu
    let e₀ : (Z.shiftTwist (-2) 2).obj X ≅ (Z.shiftTwist (s - 2) (t + 2)).obj (unitObject Z) :=
      (Z.shiftTwistAddIso (show s + -2 = s - 2 by omega) rfl).app (unitObject Z)
    have hv : e₀.inv ≫ v = 0 := hom_shiftTwist_unit_eq_zero
      (isZero_homology_twist_shift (-2) 2 (-(s - 2))
          (2 + -(s - 2)) rfl (isZero_homology_extension rfl hT _ (by omega) (by omega))) _
    rw [show v = 0 from (cancel_epi e₀.inv).1 (hv.trans comp_zero.symm)]
    exact comp_zero
  · left
    have := isIso_end_shiftTwist (Iso.refl X) isIso_end_unitObject _ h
    exact (isIso_comp_right_iff (f ≫ u ≫ S.map g) back.hom).1 this

/-- A dot that a functor does not kill at an object whose image is such an extension links the two
ends there.  All functors are variables. -/
theorem linksEnds_map_app_of_extension {C : Type*} [Category C] {S : C ⥤ C} (θ : 𝟭 C ⟶ S) (A : C)
    (R : C ⥤ DerivedCategory Z.Modules) {s t : ℤ} {X : DerivedCategory Z.Modules}
    (hX : X = (Z.shiftTwist s t).obj (unitObject Z))
    {f : X ⟶ R.obj A}
    {g : R.obj A ⟶ (Z.shiftTwist (-2) 2).obj X}
    {δ : (Z.shiftTwist (-2) 2).obj X ⟶
      X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang _)
    (S' : DerivedCategory Z.Modules ⥤ DerivedCategory Z.Modules) [S'.IsEquivalence]
    (hS : S' = Z.derivedTwist (-2) ⋙ shiftFunctor (DerivedCategory Z.Modules) (2 : ℤ))
    (γ : S ⋙ R ≅ R ⋙ S') (hne : ∀ u : A ⟶ S.obj A, u = θ.app A → R.map u ≠ 0) :
    LinksEnds S' (R.mapArrow.obj (Arrow.mk (θ.app A)))
      X ((Z.shiftTwist (-2) 2).obj X) := by
  let e : R.obj (S.obj A) ≅ S'.obj (R.obj A) := γ.app A
  rcases isIso_or_eq_zero_of_extension hX hT S' hS (R.map (θ.app A) ≫ e.hom) with h | h
  · exact ⟨f, g, δ, e, hT, show IsIso (f ≫ R.map (θ.app A) ≫ e.hom ≫ S'.map g) by
      rwa [Category.assoc] at h⟩
  · exact absurd ((cancel_mono e.hom).1 (h.trans zero_comp.symm)) (hne _ rfl)

end General

variable (w : Fin 2 → ℤ) {N : ℕ} (h₂ : 0 + 2 ≤ N) (s t : ℤ)

/-- Shifts and twists of the point have cohomology in one degree. -/
theorem isInOneDegree_pointObject : IsInOneDegree (pointObject w N s t) :=
  (isInOneDegree_single _ 0).shiftTwist s t

/-- The transform of `U[-1]{1}` commutes with the shifts of dots. -/
def rightAdjointDotShiftIso {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    dotTwistShift w hn₂ ⋙ rightAdjointTransform w hn hn₂ i ≅
      rightAdjointTransform w hn hn₂ i ⋙ dotTwistShift w hn :=
  (fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram hn₂ 2 w) (chartDiagram hn 2 w)).app
    (rightAdjointKernel w hn₂ hn i)

/-- **There are no maps of bidegree twice that of a dot at the cap of a shift of the point.** -/
theorem hom_capTransform_dotShift_dotShift_eq_zero
    (f : (capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t) ⟶
      (dotTwistShift w h₂).obj ((dotTwistShift w h₂).obj
        ((capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t)))) : f = 0 := by
  have hX : isBoundedCoherent _ (pointObject w N s t) := isBoundedCoherent_shiftTwist_unit w s t
  have hA := isBoundedCoherent_capTransform w (Nat.zero_le N) h₂ 0 hX
  refine eq_zero_of_rightAdjointTransform_map_eq_zero (isInOneDegree_pointObject w s t) hX
    (isBoundedCoherent_dotTwistShift w h₂ (isBoundedCoherent_dotTwistShift w h₂ hA)) f ?_
  obtain ⟨η, g, δ, hT⟩ := exists_distTriang_rightAdjointTransform h₂ 0 hX
  let R := rightAdjointTransform w (Nat.zero_le N) h₂ 0
  let γ := rightAdjointDotShiftIso w (Nat.zero_le N) h₂ 0
  let e := γ.app ((dotTwistShift w h₂).obj
      ((capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t))) ≪≫
    (dotTwistShift w (Nat.zero_le N)).mapIso
      (γ.app ((capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t)))
  have hz (j : ℤ) (h₁ : s + (4 + j) ≠ 0) (h₂' : s + (-2 + (4 + j)) ≠ 0) :=
    (isZero_homology_twist_shift (-2) 2 j (2 + j) rfl (isZero_homology_twist_shift (-2) 2 (2 + j)
      (4 + j) (by omega) (isZero_homology_extension rfl hT (4 + j) h₁ h₂'))).of_iso
        ((homologyFunctor _ j).mapIso e)
  exact hom_extension_eq_zero rfl hT (add_neg_cancel s) (hz _ (by omega) (by omega))
    (hz _ (by omega) (by omega)) _

/-- A nonzero dot sends the lower end invertibly to the upper one. -/
theorem linksEnds_adjoint_dot
    {θ : 𝟭 (DerivedCategory (chartDiagram h₂ 2 w).Modules) ⟶ dotTwistShift w h₂}
    (hθ : θ.app ((capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t)) ≠ 0) :
    LinksEnds (dotTwistShift w (Nat.zero_le N))
      ((rightAdjointTransform w (Nat.zero_le N) h₂ 0).mapArrow.obj
        (Arrow.mk (θ.app ((capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t)))))
      (pointObject w N s t)
      ((shiftTwist _ (-2) 2).obj (pointObject w N s t)) := by
  have hX : isBoundedCoherent _ (pointObject w N s t) := isBoundedCoherent_shiftTwist_unit w s t
  have hA := isBoundedCoherent_capTransform w (Nat.zero_le N) h₂ 0 hX
  obtain ⟨η, g, δ, hT⟩ := exists_distTriang_rightAdjointTransform h₂ 0 hX
  exact linksEnds_map_app_of_extension (P := ChartSet 0) θ _
    (rightAdjointTransform w (Nat.zero_le N) h₂ 0) (Z := chartDiagram (Nat.zero_le N) 2 w)
    (X := pointObject w N s t) rfl hT (dotTwistShift w (Nat.zero_le N)) rfl
    (rightAdjointDotShiftIso w (Nat.zero_le N) h₂ 0) fun u hu h => hθ (hu.symm.trans
      (eq_zero_of_rightAdjointTransform_map_eq_zero (isInOneDegree_pointObject w s t) hX
        (isBoundedCoherent_dotTwistShift w h₂ hA) u h))

/-- **The dot of a circle at the point links the ends of the bubble.** -/
theorem linksEnds_circlePoint
    {θ : 𝟭 (DerivedCategory (chartDiagram h₂ 2 w).Modules) ⟶ dotTwistShift w h₂}
    (hθ : θ.app ((capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t)) ≠ 0) :
    LinksEnds (dotTwistShift w (Nat.zero_le N))
      ((cupTransform w h₂ (Nat.zero_le N) 0).mapArrow.obj
        (Arrow.mk (θ.app ((capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t)))))
      ((shiftTwist _ 1 (-1)).obj (pointObject w N s t))
      ((shiftTwist _ (-1) 1).obj (pointObject w N s t)) := by
  let Δ := (singleFunctor ((chartDiagram (Nat.zero_le N) 2 w).prod
    (chartDiagram (Nat.zero_le N) 2 w)).Modules 0).obj (diagonalSheaf (Nat.zero_le N) 2 w)
  let K := (shiftTwist _ 1 (-1)).obj Δ
  have hX : isBoundedCoherent _ (pointObject w N s t) := isBoundedCoherent_shiftTwist_unit w s t
  obtain ⟨l⟩ := nonempty_kernelComp_diagonalSheaf_left (Nat.zero_le N) 2 w
    (rightAdjointKernel w h₂ (Nat.zero_le N) 0)
    (isBoundedCoherent_rightAdjointKernel w h₂ (Nat.zero_le N) 0)
  obtain ⟨U⟩ := nonempty_transform_iso_of_comp w (M := cupKernel w h₂ (Nat.zero_le N) 0)
    (kernelShiftTwistLeftIso h₂ (Nat.zero_le N) (Nat.zero_le N) 2 w 1 (-1) Δ
        (rightAdjointKernel w h₂ (Nat.zero_le N) 0) ≪≫
      (shiftTwist _ 1 (-1)).mapIso l ≪≫
      (shiftTwistAddIso _ (show (-1 : ℤ) + 1 = 0 by omega)
        (show (1 : ℤ) + -1 = 0 by omega)).app _ ≪≫
      (shiftTwistZeroIso _).app _)
  let γ : dotTwistShift w (Nat.zero_le N) ⋙ kernelTransform w K ≅
      kernelTransform w K ⋙ dotTwistShift w (Nat.zero_le N) :=
    (fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram (Nat.zero_le N) 2 w)
      (chartDiagram (Nat.zero_le N) 2 w)).app K
  have hG (Y) (hY : isBoundedCoherent _ Y) :
      Nonempty ((kernelTransform w K).obj Y ≅ (shiftTwist _ 1 (-1)).obj Y) :=
    ⟨fourierMukaiShiftTwistAppIso _ _ _ 1 (-1) Y ≪≫
      (shiftTwist _ 1 (-1)).mapIso
        ((fourierMukaiDiagonalSheafIso (Nat.zero_le N) 2 w).app ⟨Y, hY⟩)⟩
  obtain ⟨a⟩ := hG _ hX
  obtain ⟨b⟩ := hG ((shiftTwist _ (-2) 2).obj (pointObject w N s t))
    (isBoundedCoherent_derivedTwist (isBoundedCoherent_shift hX _) _)
  exact (((linksEnds_adjoint_dot w h₂ s t hθ).map (kernelTransform w K) γ).of_iso
    (((Functor.mapArrowFunctor _ _).mapIso U.symm).app
      (Arrow.mk (θ.app ((capTransform w (Nat.zero_le N) h₂ 0).obj
        (pointObject w N s t)))))).of_ends a
    (b ≪≫ (shiftTwistAddIso _ (show (-2 : ℤ) + 1 = -1 by omega)
      (show (2 : ℤ) + -1 = 1 by omega)).app _)

end KernelCalculus.KhovanovStudies.KernelModels

end
