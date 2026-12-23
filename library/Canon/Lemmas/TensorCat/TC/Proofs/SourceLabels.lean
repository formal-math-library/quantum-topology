import Canon.Lemmas.Supplements.TCPresentation.Proofs.Presentation
import Canon.Lemmas.TensorCat.TC.Labels
import Canon.Lemmas.TensorCat.TC.Proofs.CellLabels
import Canon.Lemmas.TensorCat.TC.Proofs.OfCompletion

/-!
# The labels of the 3-category of finite tensor categories

The 3-category of finite tensor categories is a part of the Morita category of finitely cocomplete
linear categories.  It has a presentation: the object labelled by a finite tensor category is the
one that this category is in the Morita category, and the 1-morphism labelled by a finite bimodule
category is the one that this category is there.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.IsObjectOf`, `ComparisonTheorems.TCPresentation.IsMorphismOf`: the objects
  that are a given finite tensor category, and the 1-morphisms that are a given finite bimodule
  category.
* `ComparisonTheorems.TCPresentation.exists_presentation_isMorphismOf`: the presentation.
* `ComparisonTheorems.TCPresentation.IsTC.exists_isLabelledTC`,
  `Supplements.nonempty_presentation_of_isTC`: the 3-category of finite tensor categories has one.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge TensorCat
open HigherCat.NUpleSimplicialSpace (objMap)
open BraidedDualizability.BrTensModel.Small (UTrans UHom)
open TensorCat.TCPresentation (homSpaceArrow)

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {Y C : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1)
  (j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ C)
  (a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ C)

/-- The object `x` of `A` *is the finite tensor category* `D`: it has the algebra of `D`. -/
abbrev IsObjectOf (D : FinTensorCat.{w, w, w + 1} k) (x : (A.obj (1 : ℕ)).Obj) : Prop :=
  HasAlgebra ι j a x (tensorAlgebra D)

/-- The 1-morphism `g` of `A` *is the finite bimodule category* `M`: it has the algebra of `M`. -/
abbrev IsMorphismOf {D D' : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k D D')
    (g : ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj) : Prop :=
  HasAlgebra ι j a g (bimoduleAlgebra M)

variable {ι j a}

/-- Points of a space lie in one component exactly when their images under a weak equivalence out of
its lift do. -/
theorem π₀_mk_up_iff {X : SSet.{w}} {Z : SSet.{w + 2}} {f : SSet.uliftFunctor.{w + 2}.obj X ⟶ Z}
    (hf : IsWeakEquivalence f) (x y : X _⦋0⦌) :
    SSet.π₀.mk (f.app (op ⦋0⦌) (ULift.up x)) = SSet.π₀.mk (f.app (op ⦋0⦌) (ULift.up y)) ↔
      SSet.π₀.mk x = SSet.π₀.mk y := by
  let down : UHom (SSet.uliftFunctor.{w + 2}.obj X) X :=
    { app _ x := x.down, naturality _ _ := rfl }
  let up : UHom X (SSet.uliftFunctor.{w + 2}.obj X) := { app _ x := ⟨x⟩, naturality _ _ := rfl }
  exact ⟨fun h ↦ down.π₀_mk_eq rfl rfl (hf.bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ _).trans (h.trans (SSet.mapπ₀_mk _ _).symm))),
    fun h ↦ (SSet.mapπ₀_mk f _).symm.trans
      ((congrArg _ (up.π₀_mk_eq rfl rfl h)).trans (SSet.mapπ₀_mk _ _))⟩

/-- The points of `A` in the component of a point with the label of a string `s` are those that have
the algebra `α` of this string. -/
theorem π₀_mk_eq_iff_of_label (hι : IsAlgRowsEmbedding (rexProj k) ι)
    {U : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace Y)} (hU : WritesLevels ι U)
    {Z : Canon.GammaSpace.{w + 2} 3} {V : UTrans (normalMorita k).stringSpace.anchored Z}
    (ha : ∀ m K, IsWeakEquivalence ((a.app m).app K)) {r : C ⟶ ofGammaSpace Z}
    (hr : ∀ m K, IsWeakEquivalence ((r.app m).app K)) {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    (hK : IsStringLevel K)
    (s : ((normalMorita k).stringSpace.anchored.obj (Canon.SegalGamma.mk 1, K)) _⦋0⦌)
    (hrV : KeepsLabels (n := 1 + 1 + 1) (T := tensorPart ι) j r IsStringLevel
      (fun K ↦ ((tensorPartTrans hι hU).app (Canon.SegalGamma.mk 1, K)).app (op ⦋0⦌))
        fun K ↦ (V.app (Canon.SegalGamma.mk 1, K)).app (op ⦋0⦌))
    {J : Fin 1 → SimplexCategory} {α : RexAlgebra.{w} k J}
    (hs : ∀ y : ((Y.obj (1 : ℕ)).obj K) _⦋0⦌, IsEquivalentToAlgebra ι y α ↔
      SSet.π₀.mk y = SSet.π₀.mk ((U.app (Canon.SegalGamma.mk 1, K)).app (op ⦋0⦌) s))
    {p : ((A.obj (1 : ℕ)).obj K) _⦋0⦌}
    (hp : SSet.π₀.mk ((((a ≫ r).app (1 : ℕ)).app K).app (op ⦋0⦌) (ULift.up p)) =
      SSet.π₀.mk (X := ((ofGammaSpace Z).obj (1 : ℕ)).obj K)
        ((V.app (Canon.SegalGamma.mk 1, K)).app (op ⦋0⦌) s)) (x : ((A.obj (1 : ℕ)).obj K) _⦋0⦌) :
    SSet.π₀.mk p = SSet.π₀.mk x ↔ HasAlgebra ι j a x α := by
  have hz (z : (((underlyingSegal (1 + 1 + 1)).obj ((tensorPart ι).obj (1 : ℕ))).obj K) _⦋0⦌)
      (h : SSet.π₀.mk ((((underlyingSegalCounit (1 + 1 + 1)).app
          ((tensorPart ι).obj (1 : ℕ))).app K).app (op ⦋0⦌) z) =
        SSet.π₀.mk (X := ((tensorPart ι).obj (1 : ℕ)).obj K)
          (((tensorPartTrans hι hU).app (Canon.SegalGamma.mk 1, K)).app _ s)) :
      SSet.π₀.mk (((a.app (1 : ℕ)).app K).app (op ⦋0⦌) (ULift.up p)) =
        SSet.π₀.mk (((j.app (1 : ℕ)).app K).app (op ⦋0⦌) z) := by
    refine (hr (1 : ℕ) K).bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    exact hp.trans (hrV K hK s z h).symm
  refine ⟨fun h ↦ ?_, fun ⟨z, h, hx⟩ ↦ (π₀_mk_up_iff (ha _ K) _ _).1 ((hz z ?_).trans hx.symm)⟩
  · obtain ⟨c, hc⟩ := (isWeakEquivalence_underlyingSegalCounit_app_strings _
      (kanComplex_tensorPart hι (1 : ℕ)) K hK).bijective_mapπ₀.2 (SSet.π₀.mk
        (((tensorPartTrans hι hU).app (Canon.SegalGamma.mk 1, K)).app (op ⦋0⦌) s))
    obtain ⟨z, rfl⟩ := c.mk_surjective
    have hc' := (SSet.mapπ₀_mk _ _).symm.trans hc
    exact ⟨z, (hs _).2 ((SSet.mapπ₀_mk (((tensorPart.inclusion ι).app (1 : ℕ)).app K) _).symm.trans
      ((congrArg _ hc').trans (SSet.mapπ₀_mk _ _))),
        ((π₀_mk_up_iff (ha _ K) _ _).2 h).symm.trans (hz z hc')⟩
  · exact π₀_mk_eq_of_tensorPart hι ((hs _).1 h)

variable [PerfectField k]

attribute [local instance] preadditiveCollageHom linearCollageHom in
/-- The 1-morphisms whose algebra is equivalent to that of a finite bimodule category form the
component of the image of this category. -/
theorem isEquivalentToAlgebra_bimoduleAlgebra_iff (hι : IsAlgRowsEmbedding (rexProj k) ι)
    {U : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace Y)} (hU : WritesLevels ι U)
    {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D)
    (y : ((Y.obj (1 : ℕ)).obj edgeLevel) _⦋0⦌) :
    IsEquivalentToAlgebra ι y (bimoduleAlgebra M) ↔ SSet.π₀.mk y = SSet.π₀.mk
      ((U.app (Canon.SegalGamma.mk 1, edgeLevel)).app (op ⦋0⦌)
        (bimoduleVertex (normalMoritaCellData k) M)) :=
  isEquivalentToAlgebra_iff_of_reading hι hU
    (x := bimoduleVertex (normalMoritaCellData k) M) rfl rfl (bimoduleReading M) y

open Supplements in
/-- A functor from `Γ` that is the completion of the part of the composite algebras on the finite
tensor categories, up to weak equivalence, has a presentation in which the object labelled by a
finite tensor category is this category and the 1-morphism labelled by a finite bimodule category is
this category, up to equivalence. -/
theorem exists_presentation_isMorphismOf (hι : IsAlgRowsEmbedding (rexProj k) ι)
    (hj : ∀ m, IsCompletion (j.app m)) (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (ha : ∀ m K, IsWeakEquivalence ((a.app m).app K)) :
    ∃ P : TensorCat.TCPresentation k A,
      (∀ (D : FinTensorCat.{w, w, w + 1} k) (x : (A.obj (1 : ℕ)).Obj),
        IsEquivalentObj (A.obj (1 : ℕ)) (P.obj D) x ↔ IsObjectOf ι j a D x) ∧
      ∀ {D D' : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k D D')
        (g : ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj),
        IsEquivalentObj ((A.obj (1 : ℕ)).curry _⦋1⦌)
          (objMap (homSpaceArrow _ (P.obj D) (P.obj D')) (P.one M)) g ↔ IsMorphismOf ι j a M g := by
  obtain ⟨U, hU⟩ := exists_writesStrings hι
  have hC : IsSymmetricMonoidalComplete C :=
    isSymmetricMonoidalComplete_tensorPart hι (hU.isLabelling hι)
      (fun C D M y hy ↦ mem_range_of_bimoduleAlgebra hι hU.writesLevels hy)
      (fun C y hy ↦ mem_range_of_tensorAlgebra hι hU.writesLevels hy) j hj
  have key : ∀ (n : ℕ) (_ : n = 3) (T C : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} n)
      (j : T ⋙ underlyingSegal n ⟶ C) (_ : ∀ m, IsCompletion (j.app m))
      (T' C' : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} 3) (j' : T' ⋙ underlyingSegal 3 ⟶ C'),
      HEq T' T → HEq C' C → HEq j' j → ∀ m, IsCompletion (j'.app m) := by
    rintro _ rfl T C j hj _ _ _ ⟨⟩ ⟨⟩ ⟨⟩
    exact hj
  obtain ⟨Z, V, r, hZ, hsym, hV, hr, hrV⟩ :=
    (hU.isLabelling hι).exists_keepsLabels (C := C) (kanComplex_tensorPart hι) j
      (key (1 + 1 + 1) rfl (tensorPart ι) C j hj (tensorPart ι) C j HEq.rfl HEq.rfl HEq.rfl) hC
  have hrV' : KeepsLabels (n := 1 + 1 + 1) (T := tensorPart ι) j r IsStringLevel _ _ := hrV
  have hO (D : FinTensorCat.{w, w, w + 1} k) {p : (A.obj (1 : ℕ)).Obj} :=
    π₀_mk_eq_iff_of_label (K := op (zeroIndex 3)) (p := p) hι hU.writesLevels ha hr rfl
      ((normalMoritaCellData k).cells.anchor.obj D.toOther) hrV'
      (isEquivalentToAlgebra_tensorAlgebra_iff hι hU.writesLevels D)
  have hM {D D' : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k D D')
      {p : ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj} :=
    π₀_mk_eq_iff_of_label (K := edgeLevel) (p := p) hι hU.writesLevels ha hr rfl
      (bimoduleVertex (normalMoritaCellData k) M) hrV'
      (isEquivalentToAlgebra_bimoduleAlgebra_iff hι hU.writesLevels M)
  obtain ⟨P, hP, hP'⟩ := hV.exists_cellPresentation.{w, w + 2} hZ hsym normalMorita.isStringDiagram
    normalMorita.restrGamma_exchange_objProd (isTC_of_isCompletion hι hj kA ha) (a ≫ r)
    fun m K ↦ (ha m K).comp (hr m K)
  exact ⟨P, fun D x ↦
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (P.monoidal.2 (1 : ℕ)) _ _).trans
      (hO D (hP D) x), fun M g ↦ (isEquivalentObj_iff_of_isCompleteNFoldSegal
        (BraidedDualizability.BrTensModel.isCompleteNFoldSegal_arrows (P.monoidal.2 (1 : ℕ)) _)
          _ _).trans (hM M (hP' M) g)⟩

/-- **The 3-category of finite tensor categories is presented by its own cells**: it has a
presentation in which the object labelled by a finite tensor category is this category, and the
1-morphism labelled by a finite bimodule category is this bimodule category. -/
theorem IsTC.exists_isLabelledTC (hA : IsTC k A) :
    ∃ P : TensorCat.TCPresentation k A,
      IsLabelledTC A P.obj fun M ↦ objMap (homSpaceArrow _ (P.obj _) (P.obj _)) (P.one M) := by
  obtain ⟨kA, Y, B, C, ι, i, j, f, a, hι, hj, hf, ha⟩ := hA
  obtain ⟨P, hP, hP'⟩ := exists_presentation_isMorphismOf hι.1 hj kA ha
  exact ⟨P, kA, Y, B, C, ι, i, j, f, a, ⟨hι, hj, hf, ha⟩, fun D ↦ (hP D _).1 (.refl _ _),
    fun M ↦ (hP' M _).1 (.refl _ _)⟩

/-- The 3-category of finite tensor categories over a perfect field has a presentation. -/
theorem _root_.Supplements.nonempty_presentation_of_isTC (hA : IsTC k A) :
    Nonempty (TensorCat.TCPresentation k A) :=
  let ⟨P, _⟩ := hA.exists_isLabelledTC
  ⟨P⟩

end ComparisonTheorems.TCPresentation
