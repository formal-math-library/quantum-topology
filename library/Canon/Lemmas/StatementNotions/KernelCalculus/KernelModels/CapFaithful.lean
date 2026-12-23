/-
The transform of a cap at objects with cohomology in one degree, with short kernel checks.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.AdjointTransforms
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CurlKink
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.AdjointKernels
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.BubbleBasics
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.TurnBack

/-!
# The transform of a cap at objects with cohomology in one degree

The transform of a cap keeps such bounded coherent objects.  The composite of the transform of
`U[-1]{1}` with that of the cap maps to the identity with the transform of the twisted sheaf of the
crossing as third object, which at the cap of such an object is one degree up.  So the map splits
there, and a map out of such a cap is zero as soon as its transform by `U[-1]{1}` is.

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.IsInOneDegree.capTransform`
* `KernelCalculus.KhovanovStudies.KernelModels.exists_distTriang_rightAdjointTransform`
* `KernelCalculus.KhovanovStudies.KernelModels.eq_zero_of_rightAdjointTransform_map_eq_zero`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram CautisKamnitzer KernelCalculus.CautisKamnitzer

open DerivedCategory (homologyFunctor singleFunctor)

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

attribute [local instance] wordOrder

section General

/-- A map is zero if a triangle onto its source has zero second map and a functor kills the
composite.  The functors are variables. -/
theorem map_eq_zero_of_distTriang {C D : Type*} [Category C] [Category D] [HasZeroObject D]
    [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {G₀ G₁ : C ⥤ D} (β : G₀ ⟶ G₁) {A B : C} (f : A ⟶ B) (h₀ : G₀.map f = 0) {Z : D}
    {g : G₁.obj A ⟶ Z} {δ : Z ⟶ (G₀.obj A)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (β.app A) g δ ∈ distTriang D) (hg : g = 0) : G₁.map f = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : G₁.obj A ⟶ G₀.obj A, 𝟙 (G₁.obj A) = u ≫ β.app A :=
    Triangle.coyoneda_exact₂ _ hT (𝟙 (G₁.obj A))
      (show 𝟙 (G₁.obj A) ≫ g = 0 by rw [hg, comp_zero])
  rw [← Category.id_comp (G₁.map f), hu, Category.assoc, ← β.naturality f, h₀, zero_comp,
    comp_zero]

/-- Isomorphic functors kill the same maps. -/
theorem map_eq_zero_iff_of_iso {C D : Type*} [Category C] [Category D] [HasZeroMorphisms D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (f : A ⟶ B) : F.map f = 0 ↔ G.map f = 0 := by
  rw [← cancel_mono (e.hom.app B), e.hom.naturality, zero_comp,
    ← cancel_epi (e.hom.app A) (g := G.map f), comp_zero]

/-- A rotated triangle with its first object moved by isomorphisms.  Functors and objects come
with equations, so that the kernel compares the spellings of the arguments only. -/
theorem exists_distTriang_shifted {P : Type} [Preorder P] (D : GradedRingDiagram P)
    {A K Z T Mo No : DerivedCategory D.Modules} {M M' : D.Modules} {t : ℤ}
    (hM : M' = (D.twist t).obj M) (hMo : Mo = (singleFunctor D.Modules 0).obj M)
    (hNo : No = (singleFunctor D.Modules 0).obj M')
    {ι : Z ⟶ T} {π : T ⟶ No} {δ : No ⟶ Z⟦(1 : ℤ)⟧} (hT : Triangle.mk ι π δ ∈ distTriang _)
    (Sh₀ Sh : DerivedCategory D.Modules ⥤ DerivedCategory D.Modules)
    (hSh₀ : Sh₀ = D.shiftTwist 0 0) (hSh : Sh = D.shiftTwist (-1) t)
    (q : K ≅ Sh₀.obj Mo) (e : A ≅ Sh.obj K) :
    ∃ (β : A ⟶ Z) (γ : Z ⟶ T) (h : T ⟶ A⟦(1 : ℤ)⟧), Triangle.mk β γ h ∈ distTriang _ := by
  subst hM hMo hNo hSh₀ hSh
  exact exists_distTriang_of_isos (inv_rot_of_distTriang _ hT)
    (e ≪≫ (D.shiftTwist (-1) t).mapIso (q ≪≫ D.shiftTwistZeroIso.app _) ≪≫
      ((D.derivedTwist t).commShiftIso (-1 : ℤ)).app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso ((derivedTwistSingleIso D t 0).app M))
    (Iso.refl _) (Iso.refl _)

/-- The middle object of a triangle replaced by an equal one. -/
theorem exists_distTriang_move {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {A Z Z' T : C}
    (h : ∃ (f : A ⟶ Z) (g : Z ⟶ T) (k : T ⟶ A⟦(1 : ℤ)⟧), Triangle.mk f g k ∈ distTriang C)
    (hZ : Z = Z') :
    ∃ (f : A ⟶ Z') (g : Z' ⟶ T) (k : T ⟶ A⟦(1 : ℤ)⟧), Triangle.mk f g k ∈ distTriang C :=
  hZ ▸ h

/-- A map from a copy of an object in one degree to a copy of one of its shifts down is zero. -/
theorem eq_zero_of_copies {P : Type} [Preorder P] {D : GradedRingDiagram P}
    {A K Z : DerivedCategory D.Modules} (h : IsInOneDegree A) {s t : ℤ} (hs : s < 0) (e : K ≅ A)
    (Sh : DerivedCategory D.Modules ⥤ DerivedCategory D.Modules) (hSh : Sh = D.shiftTwist s t)
    (e' : Z ≅ Sh.obj A) (g : K ⟶ Z) : g = 0 := by
  subst hSh
  have h₀ := h.eq_zero hs ((D.shiftTwistZeroIso.app A).hom ≫ e.inv ≫ g ≫ e'.hom)
  simpa using h₀

/-- A morphism of kernels gives a morphism of transforms that fits in a triangle at each object
with the transform of a cone. -/
theorem exists_distTriang_transform_app {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} (A : DerivedCategory X.Modules)
    {K₁ K₂ K₃ : DerivedCategory (X.prod X).Modules} {f : K₁ ⟶ K₂} {g : K₂ ⟶ K₃}
    {h : K₃ ⟶ K₁⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang _) :
    ∃ (g' : ((fourierMukai X X).obj K₂).obj A ⟶ ((fourierMukai X X).obj K₃).obj A)
      (δ : ((fourierMukai X X).obj K₃).obj A ⟶ (((fourierMukai X X).obj K₁).obj A)⟦(1 : ℤ)⟧),
      Triangle.mk (((fourierMukai X X).map f).app A) g' δ ∈ distTriang _ :=
  let ⟨δ, hδ⟩ := exists_distTriang_fourierMukai_app A hT
  ⟨_, δ, hδ⟩

/-- A sheaf that is a bounded coherent object in one degree is coherent. -/
theorem isCoherent_of_single {P : Type} [Preorder P] {D : GradedRingDiagram P} {M : D.Modules}
    {d : ℤ} (h : isBoundedCoherent D ((singleFunctor D.Modules d).obj M)) : IsCoherent M :=
  (h.2 d).of_iso ((DerivedCategory.nonempty_homology_singleFunctor_iso M d d).some ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ d M)

/-- A functor that sends coherent sheaves in a degree to sheaves in that degree keeps bounded
coherent objects with cohomology in one degree. -/
theorem isInOneDegree_obj {P Q : Type} [Preorder P] [Preorder Q] {D : GradedRingDiagram P}
    {E : GradedRingDiagram Q} {F : DerivedCategory D.Modules ⥤ DerivedCategory E.Modules}
    (hF : ∀ M : D.Modules, IsCoherent M → ∀ k j : ℤ, j ≠ k →
      IsZero ((homologyFunctor E.Modules j).obj (F.obj ((singleFunctor D.Modules k).obj M))))
    {X : DerivedCategory D.Modules} (h : IsInOneDegree X) (hX : isBoundedCoherent D X)
    (F' : DerivedCategory D.Modules ⥤ DerivedCategory E.Modules) (hF' : F' = F) :
    IsInOneDegree (F'.obj X) := by
  subst hF'
  obtain ⟨d, hle, hge⟩ := h
  obtain ⟨M, ⟨e⟩⟩ := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE d
  have hz : ∀ j : ℤ, j ≠ d → IsZero ((homologyFunctor E.Modules j).obj (F'.obj X)) := fun j hj =>
    (hF M (isCoherent_of_single (ObjectProperty.prop_of_iso _ e hX)) d j hj).of_iso
      ((homologyFunctor E.Modules j).mapIso (F'.mapIso e))
  exact ⟨d, (DerivedCategory.isLE_iff _ _).2 fun j hj => hz j hj.ne',
    (DerivedCategory.isGE_iff _ _).2 fun j hj => hz j hj.ne⟩

end General

variable (w : Fin 2 → ℤ) {N n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1))

/-- The transform of the kernel `U[-1]{1}`. -/
@[reducible] def rightAdjointTransform :
    DerivedCategory (chartDiagram hn₂ 2 w).Modules ⥤
      DerivedCategory (chartDiagram hn 2 w).Modules :=
  kernelTransform w (rightAdjointKernel w hn₂ hn i)

variable {w hn} in
/-- **The transform of a cap keeps bounded coherent objects with cohomology in one degree.** -/
theorem IsInOneDegree.capTransform {X : DerivedCategory (chartDiagram hn 2 w).Modules}
    (h : IsInOneDegree X) (hX : isBoundedCoherent _ X) :
    IsInOneDegree ((CautisKamnitzer.capTransform w hn hn₂ i).obj X) := by
  exact isInOneDegree_obj (P := {s : Finset (Fin n → Fin 2) // s.Nonempty})
    (D := chartDiagram hn 2 w) (isZero_homology_fourierMukai_capKernel w hn₂ hn i) h hX
    (CautisKamnitzer.capTransform w hn hn₂ i) rfl

/-- The diagonal of the product, read on the product of the two chart diagrams.  The functors
are compared before they are evaluated, which is cheap for the kernel. -/
theorem diagonalObject_eq : diagonalObject hn₂ 2 w =
    (singleFunctor ((chartDiagram hn₂ 2 w).prod (chartDiagram hn₂ 2 w)).Modules 0).obj
      (diagonalSheaf hn₂ 2 w) :=
  Functor.congr_obj (show singleFunctor (crossingProduct hn₂ 2 w).Modules 0 =
    singleFunctor ((chartDiagram hn₂ 2 w).prod (chartDiagram hn₂ 2 w)).Modules 0 from rfl)
    (diagonalSheaf hn₂ 2 w)

/-- The triangle `C * U[-1]{1} ⟶ O_Δ ⟶ T`. -/
theorem exists_distTriang_capRightAdjoint :
    ∃ (β : kernelComp (capKernel w hn hn₂ i) (rightAdjointKernel w hn₂ hn i) ⟶
        (singleFunctor ((chartDiagram hn₂ 2 w).prod (chartDiagram hn₂ 2 w)).Modules 0).obj
          (diagonalSheaf hn₂ 2 w))
      (γ : (singleFunctor ((chartDiagram hn₂ 2 w).prod (chartDiagram hn₂ 2 w)).Modules 0).obj
          (diagonalSheaf hn₂ 2 w) ⟶ twistedObject hn₂ 2 w i)
      (h : twistedObject hn₂ 2 w i ⟶
        (kernelComp (capKernel w hn hn₂ i) (rightAdjointKernel w hn₂ hn i))⟦(1 : ℤ)⟧),
      Triangle.mk β γ h ∈ distTriang _ := by
  obtain ⟨ι, π, δ, hT⟩ := exists_distTriang_twistedCrossing hn₂ 2 w i
  obtain ⟨q⟩ := nonempty_capObject_conv_cupObject hn₂ hn 2 w i
  refine exists_distTriang_move ?_ (diagonalObject_eq w hn₂)
  exact exists_distTriang_shifted (crossingProduct hn₂ 2 w) (t := 2)
    (A := kernelComp (capKernel w hn hn₂ i) (rightAdjointKernel w hn₂ hn i))
    (Z := diagonalObject hn₂ 2 w) (T := twistedObject hn₂ 2 w i)
    (Mo := inDegreeZero hn₂ 2 w (capComponentSheaf hn₂ 2 w i))
    (No := inDegreeZero hn₂ 2 w (normalisedCapComponent hn₂ 2 w i))
    (M' := normalisedCapComponent hn₂ 2 w i) (M := capComponentSheaf hn₂ 2 w i) rfl rfl rfl hT
    (shiftTwist ((chartDiagram hn₂ 2 w).prod (chartDiagram hn₂ 2 w)) 0 0)
    (shiftTwist ((chartDiagram hn₂ 2 w).prod (chartDiagram hn₂ 2 w)) (-1) 2) rfl rfl q
    (kernelCompCapCupIso w hn₂ hn i (show (1 : ℤ) + 1 = 2 by omega))

/-- The twisted sheaf of the crossing moves the kernel of the cap one degree up. -/
theorem nonempty_twistedObject_conv_capKernel :
    Nonempty (kernelComp (twistedObject hn₂ 2 w i) (capKernel w hn hn₂ i) ≅
      (shiftTwist _ (-1) 2).obj (capKernel w hn hn₂ i)) := by
  obtain ⟨t⟩ := nonempty_twistedCrossing_conv_capObject_iso hn₂ hn 2 w i
  exact ⟨((kernelConvolution hn hn₂ hn₂ 2 w).obj _).mapIso (capKernelIso w hn₂ hn i) ≪≫
    kernelShiftTwistRightIso hn hn₂ hn₂ 2 w 0 _ _ _ ≪≫ (shiftTwist _ 0 _).mapIso t ≪≫
    (shiftTwistAddIso _ (add_zero (-1)) rfl).app _ ≪≫
    ((shiftTwistAddIso _ (zero_add (-1))
      (show -(i.val : ℤ) + 2 = 2 + -(i.val : ℤ) by omega)).app _).symm ≪≫
    (shiftTwist _ (-1) 2).mapIso (capKernelIso w hn₂ hn i).symm⟩

variable {w hn} in
/-- The twisted sheaf of the crossing moves the cap of an object one degree up. -/
theorem nonempty_twistedTransform_capTransform (X : DerivedCategory (chartDiagram hn 2 w).Modules) :
    Nonempty ((kernelTransform w (twistedObject hn₂ 2 w i)).obj
        ((CautisKamnitzer.capTransform w hn hn₂ i).obj X) ≅
      ((chartDiagram hn₂ 2 w).shiftTwist (-1) 2).obj
        ((CautisKamnitzer.capTransform w hn hn₂ i).obj X)) := by
  obtain ⟨t⟩ := nonempty_twistedObject_conv_capKernel w hn hn₂ i
  obtain ⟨c⟩ := nonempty_transform_iso_of_comp w t
  exact ⟨(c.app X).symm ≪≫ fourierMukaiShiftTwistAppIso _ _ _ (-1) 2 X⟩

variable {w hn hn₂ i} in
/-- **A map out of the cap of an object with cohomology in one degree is zero if its transform by
`U[-1]{1}` is.** -/
theorem eq_zero_of_rightAdjointTransform_map_eq_zero
    {X : DerivedCategory (chartDiagram hn 2 w).Modules} (h : IsInOneDegree X)
    (hX : isBoundedCoherent _ X) {B : DerivedCategory (chartDiagram hn₂ 2 w).Modules}
    (hB : isBoundedCoherent _ B) (f : (CautisKamnitzer.capTransform w hn hn₂ i).obj X ⟶ B)
    (hf : (rightAdjointTransform w hn hn₂ i).map f = 0) : f = 0 := by
  obtain ⟨β, γ, δ, hC⟩ := exists_distTriang_capRightAdjoint w hn hn₂ i
  let A := (CautisKamnitzer.capTransform w hn hn₂ i).obj X
  have hA : isBoundedCoherent _ A := isBoundedCoherent_capTransform w hn hn₂ i hX
  obtain ⟨g, δ', hT⟩ := exists_distTriang_transform_app A hC
  obtain ⟨t⟩ := nonempty_twistedTransform_capTransform hn₂ i X
  let u := (fourierMukaiDiagonalSheafIso hn₂ 2 w).app ⟨A, hA⟩
  have hg : g = 0 := eq_zero_of_copies (s := -1) (t := 2) (h.capTransform hn₂ i hX) (by omega) u
    ((chartDiagram hn₂ 2 w).shiftTwist (-1) 2) rfl t g
  let f' : (⟨A, hA⟩ : BoundedCoherentDerived (chartDiagram hn₂ 2 w)) ⟶ ⟨B, hB⟩ :=
    ObjectProperty.homMk f
  have hcomp := (map_eq_zero_iff_of_iso (kernelTransformCompIso w (capKernel w hn hn₂ i)
    (rightAdjointKernel w hn₂ hn i)) f').2
    ((congrArg _ hf).trans (Functor.map_zero (CautisKamnitzer.capTransform w hn hn₂ i) _ _))
  exact (map_eq_zero_iff_of_iso (fourierMukaiDiagonalSheafIso hn₂ 2 w) f').1
    (map_eq_zero_of_distTriang ((fourierMukai _ _).map β) f hcomp hT hg)

variable {w hn} in
/-- **The triangle `A ⟶ R C A ⟶ A{2}[-2]`** of the cap and the transform of `U[-1]{1}`. -/
theorem exists_distTriang_rightAdjointTransform
    {A : DerivedCategory (chartDiagram hn 2 w).Modules} (hA : isBoundedCoherent _ A) :
    ∃ (η : A ⟶ (rightAdjointTransform w hn hn₂ i).obj
        ((CautisKamnitzer.capTransform w hn hn₂ i).obj A))
      (g : (rightAdjointTransform w hn hn₂ i).obj
          ((CautisKamnitzer.capTransform w hn hn₂ i).obj A) ⟶
        ((chartDiagram hn 2 w).shiftTwist (-2) 2).obj A)
      (δ : ((chartDiagram hn 2 w).shiftTwist (-2) 2).obj A ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk η g δ ∈ distTriang _ := by
  obtain ⟨η, g, δ, hT⟩ := exists_distTriang_rightAdjointKernel w hn₂ hn i
  obtain ⟨g', δ', hδ⟩ := exists_distTriang_transform_app A hT
  let u := (fourierMukaiDiagonalSheafIso hn 2 w).app ⟨A, hA⟩
  exact exists_distTriang_of_isos hδ u.symm
    ((kernelTransformCompIso w (rightAdjointKernel w hn₂ hn i) (capKernel w hn hn₂ i)).app
      ⟨A, hA⟩).symm
    ((shiftTwist _ (-2) 2).mapIso u.symm ≪≫ (fourierMukaiShiftTwistAppIso _ _ _ (-2) 2 A).symm)

end KernelCalculus.KhovanovStudies.KernelModels

end
