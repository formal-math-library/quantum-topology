import Canon.Lemmas.CategoryTheory.LeftAdjointGenerators
import Canon.Lemmas.CategoryTheory.Triangulated.CorepresentedCompact
import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.MainEquivalence.Action.GeneratorReduction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.ArrowLocus
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Left adjoints on exterior products

Let `c₀ : D₀ ⥤ C₀` be an exact functor with a left adjoint `e₀`, and let `c₁ : D₁ ⥤ C₁` be an exact
functor that agrees with `c₀` on the exterior products with the objects of a category `T`.  If the
exterior products satisfy a Künneth formula and generate, then `c₁` has a left adjoint, which agrees
with `e₀` on exterior products.

## Main definitions and results

* `CategoryTheory.ExteriorProduct.comparison`: the comparison of left adjoints.
* `CategoryTheory.ExteriorProduct.sumMap`: sums of exterior products of arrows.
* `CategoryTheory.ExteriorProduct.isRightAdjoint_of_products`: the left adjoint exists.
* `CategoryTheory.ExteriorProduct.isIso_comparison`: it keeps exterior products.
-/

universe w

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick SatakeTheory.CoarseFunctor

noncomputable section

namespace CategoryTheory.ExteriorProduct

variable {T D₀ D₁ C₀ C₁ : Type*} [Category* T] [Category* D₀] [Category* D₁] [Category* C₀]
  [Category* C₁]

section Arrow

variable {p : T ⥤ D₀ ⥤ D₁} {q : T ⥤ C₀ ⥤ C₁} {c₀ : D₀ ⥤ C₀} {c₁ : D₁ ⥤ C₁}
  (κ : p ⋙ (Functor.whiskeringRight _ _ _).obj c₁ ≅ q ⋙ (Functor.whiskeringLeft _ _ _).obj c₀)
  {X : C₀} {L : D₀} (η : X ⟶ c₀.obj L)

/-- The exterior product of an arrow to a value of `c₀` with an object. -/
def arrow (N : T) : (q.obj N).obj X ⟶ c₁.obj ((p.obj N).obj L) :=
  (q.obj N).map η ≫ (κ.inv.app N).app L

theorem arrow_comp_map_app {N M : T} (f : N ⟶ M) :
    arrow κ η N ≫ c₁.map ((p.map f).app L) = (q.map f).app X ≫ arrow κ η M := by
  have h := congrArg (fun t => t.app L) (κ.inv.naturality f)
  simp only [Functor.comp_map, NatTrans.comp_app, Functor.whiskeringRight_obj_map,
    Functor.whiskerRight_app, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app] at h
  rw [arrow, arrow, Category.assoc, ← h, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) ((q.map f).naturality η)

theorem arrow_comp_map_map {M : T} {G : D₀} (x : L ⟶ G) :
    arrow κ η M ≫ c₁.map ((p.obj M).map x) = arrow κ (η ≫ c₀.map x) M := by
  have h := (κ.inv.app M).naturality x
  rw [arrow, arrow, Category.assoc, Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) h.symm

theorem arrow_comp {X' : C₀} (g : X' ⟶ X) (N : T) :
    arrow κ (g ≫ η) N = (q.obj N).map g ≫ arrow κ η N := by
  rw [arrow, arrow, Functor.map_comp, Category.assoc]

variable {e₀ : C₀ ⥤ D₀} (adj₀ : e₀ ⊣ c₀) {e₁ : C₁ ⥤ D₁} (adj₁ : e₁ ⊣ c₁)

/-- **Left adjoints and exterior products**: the value of the left adjoint at an exterior product
maps to the exterior product with a value. -/
def comparison : q ⋙ (Functor.whiskeringRight C₀ C₁ D₁).obj e₁ ⟶
    p ⋙ (Functor.whiskeringLeft C₀ D₀ D₁).obj e₀ where
  app N :=
    { app X := (adj₁.homEquiv _ _).symm (arrow κ (adj₀.unit.app X) N)
      naturality X Y g := by
        refine (adj₁.homEquiv_naturality_left_symm _ _).symm.trans (Eq.trans (congrArg _ ?_)
          (adj₁.homEquiv_naturality_right_symm _ ((p.obj N).map (e₀.map g))))
        rw [← arrow_comp, arrow_comp_map_map]
        exact congrArg (arrow κ · N) (adj₀.unit.naturality g) }
  naturality N M f := by
    ext X
    exact (adj₁.homEquiv_naturality_left_symm _ _).symm.trans (Eq.trans
      (congrArg _ (arrow_comp_map_app κ _ f).symm) (adj₁.homEquiv_naturality_right_symm _ _))

theorem isIso_comparison_iff (X : C₀) (N : T) : IsIso (((comparison κ adj₀ adj₁).app N).app X) ↔
    c₁.IsUniversalArrowTo (arrow κ (adj₀.unit.app X) N) :=
  (adj₁.isUniversalArrowTo_iff _).symm

end Arrow

variable [Preadditive D₀] [Preadditive D₁] [Preadditive C₀] [Preadditive C₁]

section Sum

variable (p : T ⥤ D₀ ⥤ D₁) [∀ M, (p.obj M).Additive] {N M : T} {ι : Type*} (f : ι → (N ⟶ M))
  (A G : D₀)

/-- The sums of the exterior products of arrows `A ⟶ G` with the arrows of a family. -/
def sumMap : (ι →₀ (A ⟶ G)) →+ ((p.obj N).obj A ⟶ (p.obj M).obj G) :=
  Finsupp.liftAddHom fun i => AddMonoidHom.mk' (fun x => (p.map (f i)).app A ≫ (p.obj M).map x)
    fun x y => by rw [Functor.map_add, Preadditive.comp_add]

theorem sumMap_single (i : ι) (x : A ⟶ G) :
    sumMap p f A G (Finsupp.single i x) = (p.map (f i)).app A ≫ (p.obj M).map x :=
  Finsupp.liftAddHom_apply_single _ _ _

end Sum

variable {p : T ⥤ D₀ ⥤ D₁} {q : T ⥤ C₀ ⥤ C₁} {c₀ : D₀ ⥤ C₀} {c₁ : D₁ ⥤ C₁}
  (κ : p ⋙ (Functor.whiskeringRight _ _ _).obj c₁ ≅ q ⋙ (Functor.whiskeringLeft _ _ _).obj c₀)
  [∀ M, (p.obj M).Additive] [∀ M, (q.obj M).Additive] [c₀.Additive] [c₁.Additive]

section Universal

variable {X : C₀} {L : D₀}

theorem arrow_comp_map_sumMap (η : X ⟶ c₀.obj L) {N M : T} {ι : Type*} (f : ι → (N ⟶ M)) {G : D₀}
    (x : ι →₀ (L ⟶ G)) : arrow κ η N ≫ c₁.map (sumMap p f L G x) =
      sumMap q f X (c₀.obj G) (x.mapRange (fun φ => η ≫ c₀.map φ) (by simp)) ≫
        (κ.inv.app M).app G := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Functor.map_add, Preadditive.comp_add, hx, hy,
      Finsupp.mapRange_add (by simp), map_add, Preadditive.add_comp]
  | single i φ =>
    rw [Finsupp.mapRange_single, sumMap_single, sumMap_single, Functor.map_comp, ← Category.assoc,
      arrow_comp_map_app, Category.assoc, arrow_comp_map_map, Category.assoc, arrow]

variable {η : X ⟶ c₀.obj L} (hη : c₀.IsUniversalArrowTo η)

include hη

/-- **Arrows to values of `c₁` at an exterior product** factor through the exterior product of a
universal arrow if arrows of exterior products are sums of exterior products of arrows. -/
theorem bijective_arrow_comp_map {N M : T} {ι : Type*} {f : ι → (N ⟶ M)} {G : D₀}
    (hD : Function.Bijective (sumMap p f L G))
    (hC : Function.Bijective (sumMap q f X (c₀.obj G))) :
    Function.Bijective fun φ : (p.obj N).obj L ⟶ (p.obj M).obj G => arrow κ η N ≫ c₁.map φ := by
  let e : (L ⟶ G) ≃+ (X ⟶ c₀.obj G) := AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun φ => η ≫ c₀.map φ) fun x y => by rw [Functor.map_add,
      Preadditive.comp_add]) (hη G)
  have h : (fun φ : (p.obj N).obj L ⟶ (p.obj M).obj G => arrow κ η N ≫ c₁.map φ) ∘
      sumMap p f L G = (fun ψ => ψ ≫ (κ.inv.app M).app G) ∘ sumMap q f X (c₀.obj G) ∘
        Finsupp.mapRange.addEquiv e := funext fun x => arrow_comp_map_sumMap κ η f x
  refine (Function.Bijective.of_comp_iff _ hD).1 (h ▸ ?_)
  exact (((κ.symm.app M).app G).homToEquiv).bijective.comp (hC.comp (AddEquiv.bijective _))

end Universal

variable [HasShift D₀ ℤ] [HasZeroObject D₁] [HasShift D₁ ℤ]
  [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [Pretriangulated D₁] [HasZeroObject C₁] [HasShift C₁ ℤ]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁] [∀ M, (p.obj M).CommShift ℤ]
  [c₁.CommShift ℤ] [c₁.IsTriangulated] [HasCoproducts.{w} D₁] [HasCoproducts.{w} C₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) c₁]

variable (p) in
/-- The exterior products with some objects. -/
def products (ℳ : ObjectProperty T) : ObjectProperty D₁ :=
  fun Y => ∃ M G, ℳ M ∧ (p.obj M).obj G = Y

/-- **The exterior product of a universal arrow** with an object is universal. -/
theorem isUniversalArrowTo_arrow {X : C₀} {L : D₀} {η : X ⟶ c₀.obj L}
    (hη : c₀.IsUniversalArrowTo η) {N : T} (hL : factorsFiniteSums.{w} D₁ ((p.obj N).obj L))
    (hX : factorsFiniteSums.{w} C₁ ((q.obj N).obj X)) {ℳ : ObjectProperty T}
    (hgen : ∀ Y, (products p ℳ).localizingClosure.{w} Y) {ι : T → Type*}
    (f : ∀ M, ι M → (N ⟶ M)) (hD : ∀ M, ℳ M → ∀ G, Function.Bijective (sumMap p (f M) L G))
    (hC : ∀ M, ℳ M → ∀ G, Function.Bijective (sumMap q (f M) X G)) :
    c₁.IsUniversalArrowTo (arrow κ η N) := by
  let t (Y : D₁) : ((p.obj N).obj L ⟶ (𝟭 D₁).obj Y) →+ ((q.obj N).obj X ⟶ c₁.obj Y) :=
    AddMonoidHom.mk' (fun φ => arrow κ η N ≫ c₁.map φ) fun x y => by
      rw [← Preadditive.comp_add, ← Functor.map_add]
  have ht {Y Y' : D₁} (g : Y ⟶ Y') (x : (p.obj N).obj L ⟶ (𝟭 D₁).obj Y) :
      t Y' (x ≫ (𝟭 D₁).map g) = t Y x ≫ c₁.map g := by
    simp [t]
  have hl : (bijectiveLocus fun Y => t Y).IsLocalizing.{w} :=
    { __ := isTriangulated_bijectiveLocus ht
      of_iso e h n := bijective_of_iso ht ((shiftFunctor D₁ n).mapIso e) (h n)
      isClosedUnderCoproducts J := isClosedUnderColimitsOfShape_bijectiveLocus ht hL hX J }
  intro Y
  refine bijective_of_iso ht ((shiftFunctorZero D₁ ℤ).app Y) (hgen Y _ hl ?_ 0)
  rintro _ ⟨M, G, hM, rfl⟩ n
  exact bijective_of_iso ht (((p.obj M).commShiftIso n).app G)
    (bijective_arrow_comp_map κ hη (hD M hM _) (hC M hM _))

variable [HasShift C₀ ℤ] [HasCoproducts.{w} C₀] [c₀.CommShift ℤ]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) c₀]
  {𝒩 : ObjectProperty T} {ℳ : T → ObjectProperty T} {e₀ : C₀ ⥤ D₀} (adj₀ : e₀ ⊣ c₀)
  {ι : T → T → Type*}
  (f : ∀ N M, ι N M → (N ⟶ M))
  (hp : ∀ N, 𝒩 N → ∀ A, factorsFiniteSums.{w} D₀ A →
    factorsFiniteSums.{w} D₁ ((p.obj N).obj A) ∧
      ∀ M, ℳ N M → ∀ G, Function.Bijective (sumMap p (f N M) A G))
  (hq : ∀ N, 𝒩 N → ∀ A, factorsFiniteSums.{w} C₀ A →
    factorsFiniteSums.{w} C₁ ((q.obj N).obj A) ∧
      ∀ M, ℳ N M → ∀ G, Function.Bijective (sumMap q (f N M) A G))
  (hD₁ : ∀ N, 𝒩 N → ∀ Y, (products p (ℳ N)).localizingClosure.{w} Y)

include hp hq hD₁

/-- The exterior products of units at compact objects are universal. -/
theorem isUniversalArrowTo_arrow_unit {N : T} (hN : 𝒩 N) {X : C₀}
    (hX : factorsFiniteSums.{w} C₀ X) :
    c₁.IsUniversalArrowTo (arrow κ (adj₀.unit.app X) N) := by
  have hη := adj₀.isUniversalArrowTo_unit X
  have hL : factorsFiniteSums.{w} D₀ (e₀.obj X) :=
    (factorsFiniteSums.{w} D₀).prop_of_iso ((shiftFunctorZero D₀ ℤ).app _)
      (Triangulated.factorsFiniteSums_shift_of_universal c₀ _ hη (n := 0)
        ((factorsFiniteSums.{w} C₀).prop_of_iso ((shiftFunctorZero C₀ ℤ).app _).symm hX))
  exact isUniversalArrowTo_arrow κ hη (hp N hN _ hL).1 (hq N hN X hX).1 (hD₁ N hN) (f N)
    (fun M hM => (hp N hN _ hL).2 M hM) fun M hM => (hq N hN X hX).2 M hM

variable [HasZeroObject C₀] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [∀ M, (q.obj M).CommShift ℤ] [∀ M, (q.obj M).IsTriangulated]
  [∀ M (J : Type w), PreservesColimitsOfShape (Discrete J) (q.obj M)]
  (hC₀ : ∀ X, (factorsFiniteSums.{w} C₀).localizingClosure.{w} X)

include hC₀

include κ adj₀ in
/-- **The functor on exterior products has a left adjoint.** -/
theorem isRightAdjoint_of_products (hC₁ : ∀ Y, (products q 𝒩).localizingClosure.{w} Y) :
    c₁.IsRightAdjoint := by
  have hl : c₁.leftAdjointObjIsDefined.IsLocalizing.{w} :=
    { isClosedUnderCoproducts := fun J =>
        c₁.isClosedUnderColimitsOfShape_leftAdjointObjIsDefined (Discrete J) }
  refine c₁.isRightAdjoint_of_generates (products q 𝒩) ?_ fun Q _ _ hQ h Y => hC₁ Y Q
    { isClosedUnderCoproducts := hQ } h
  rintro _ ⟨N, X, hN, rfl⟩
  exact hC₀ X _ (c₁.leftAdjointObjIsDefined.isLocalizing_inverseImage (q.obj N)) fun X hX =>
    (c₁.leftAdjointObjIsDefined_iff_exists_universal _).2
      ⟨_, _, isUniversalArrowTo_arrow_unit κ adj₀ f hp hq hD₁ hN hX⟩

variable {e₁ : C₁ ⥤ D₁} (adj₁ : e₁ ⊣ c₁) [HasZeroObject D₀]
  [∀ n : ℤ, (shiftFunctor D₀ n).Additive] [Pretriangulated D₀] [c₀.IsTriangulated]
  [∀ M, (p.obj M).IsTriangulated]
  [∀ M (J : Type w), PreservesColimitsOfShape (Discrete J) (p.obj M)]
  [HasZeroObject T] [Preadditive T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [∀ X, (p.flip.obj X).CommShift ℤ] [∀ X, (p.flip.obj X).IsTriangulated]
  [∀ X (J : Type w), PreservesColimitsOfShape (Discrete J) (p.flip.obj X)]
  [∀ X, (q.flip.obj X).CommShift ℤ] [∀ X, (q.flip.obj X).IsTriangulated]
  [∀ X (J : Type w), PreservesColimitsOfShape (Discrete J) (q.flip.obj X)]

/-- **The left adjoint keeps exterior products.** -/
theorem isIso_comparison [𝒩.IsStableUnderShift ℤ] (hT : ∀ N, 𝒩.localizingClosure.{w} N) :
    IsIso (comparison κ adj₀ adj₁) := by
  let := adj₁.leftAdjointCommShift ℤ
  have := adj₁.commShift_of_rightAdjoint ℤ
  have := adj₁.isTriangulated_leftAdjoint
  let := adj₀.leftAdjointCommShift ℤ
  have := adj₀.commShift_of_rightAdjoint ℤ
  have := adj₀.isTriangulated_leftAdjoint
  have := adj₁.leftAdjoint_preservesColimits
  have := adj₀.leftAdjoint_preservesColimits
  have h {N : T} (hN : 𝒩 N) (X : C₀) : IsIso (((comparison κ adj₀ adj₁).app N).app X) := by
    let τ : q.obj N ⋙ e₁ ⟶ e₀ ⋙ p.obj N := (comparison κ adj₀ adj₁).app N
    have hl : τ.shiftInvertible.IsLocalizing.{w} :=
      { isClosedUnderCoproducts := fun J =>
          τ.isClosedUnderColimitsOfShape_shiftInvertible (Discrete J) }
    refine (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero C₀ ℤ).app X)).1
      (hC₀ X _ hl (fun Y hY n => ?_) 0)
    exact (isIso_comparison_iff κ adj₀ adj₁ _ _).2 (isUniversalArrowTo_arrow_unit κ adj₀ f hp hq
      hD₁ hN ((factorsFiniteSums.{w} C₀).le_shift n _ hY))
  have (N : T) (X : C₀) : IsIso (((comparison κ adj₀ adj₁).app N).app X) := by
    let τ : q.flip.obj X ⋙ e₁ ⟶ p.flip.obj (e₀.obj X) :=
      { app N := ((comparison κ adj₀ adj₁).app N).app X
        naturality N M g := congrArg (fun t => t.app X) ((comparison κ adj₀ adj₁).naturality g) }
    have hl : τ.shiftInvertible.IsLocalizing.{w} :=
      { isClosedUnderCoproducts := fun J =>
          τ.isClosedUnderColimitsOfShape_shiftInvertible (Discrete J) }
    exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero T ℤ).app N)).1
      (hT N _ hl (fun M hM n => h (𝒩.le_shift n _ hM) X) 0)
  have (N : T) : IsIso ((comparison κ adj₀ adj₁).app N) := NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end CategoryTheory.ExteriorProduct

end
