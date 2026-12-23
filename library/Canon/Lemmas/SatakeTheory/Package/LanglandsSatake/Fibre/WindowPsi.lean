import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ConvolutionWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairingFamilies
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothSystemInstances

/-!
# The even part of a pairing in the system of external products

The composition of graphs is a multiplication of the windows in the system of external products,
and the even part of a pairing is, up to the spelling of the products of windows, a family of
classes for it. The laws of the pairing pass to any family spelling it.

## Main definitions

* `LanglandsSatake.systemMult`

## Main results

* `LanglandsSatake.exists_psiFamily_heq`
* `LanglandsSatake.isEvenFamily_of_heq`, `LanglandsSatake.isNaturalFamily_of_heq`
-/

noncomputable section

universe w v v' u u₁ u₂

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
  AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Spellings

variable {C C' : Type u₁} {iC : Category.{v} C} {aC : Abelian C} {hC : HasExt.{w} C}
  {iC' : Category.{v} C'} {aC' : Abelian C'} {hC' : HasExt.{w} C'}

/-- Classes between equal modules in two spellings of a category have equal types. -/
theorem pi_ext_congr (e : C = C') (hc : HEq iC iC') (ha : HEq aC aC') {X Y : C} {X' Y' : C'}
    (hX : HEq X X') (hY : HEq Y Y') :
    (∀ n, Ext.{w} X Y n) = ∀ n, Ext.{w} X' Y' n := by
  subst e; subst hc; subst ha; subst hX; subst hY; rfl

/-- Evenness does not depend on the spelling. -/
theorem isEven_of_heq (e : C = C') (hc : HEq iC iC') (ha : HEq aC aC') {X Y : C} {X' Y' : C'}
    (hX : HEq X X') (hY : HEq Y Y') {x : ∀ n, Ext.{w} X Y n} {x' : ∀ n, Ext.{w} X' Y' n}
    (hx : HEq x x') (h : IsEven x') : IsEven x := by
  subst e; subst hc; subst ha; subst hX; subst hY; subst hx; exact h

variable {A B : Type u₂} {iA : Category.{v'} A} {iB : Category.{v'} B}

/-- Values of equal bifunctors agree. -/
theorem obj_obj_heq (e : C = C') (hc : HEq iC iC') {G : A ⥤ B ⥤ C} {G' : A ⥤ B ⥤ C'}
    (h : HEq G G') (M : A) (K : B) : HEq ((G.obj M).obj K) ((G'.obj M).obj K) := by
  subst e; subst hc; subst h; rfl

variable {k : Type u₁} [CommRing k] {Y : Over (Spec (CommRingCat.of k))}

attribute [local instance] SheafOfModules.hasExt in
/-- A square of classes of `D`-modules does not depend on the spelling, nor on that of its objects
and maps. -/
private theorem square_of_heq {C : Type (u₁ + 1)} {iC : Category.{u₁} C}
    {aC : Abelian C} {hC : HasExt.{u₁} C} {A B D : Type (u₁ + 1)} {iA : Category.{u₁} A}
    {iB : Category.{u₁} B} {iD : Category.{u₁} D}
    {F' : D ⥤ SheafOfModules.{u₁} (differentialOperatorSheaf Y)}
    {G' : A ⥤ B ⥤ SheafOfModules.{u₁} (differentialOperatorSheaf Y)}
    (e : C = SheafOfModules.{u₁} (differentialOperatorSheaf Y))
    (hc : HEq iC (inferInstance : Category.{u₁}
        (SheafOfModules.{u₁} (differentialOperatorSheaf Y))))
    (ha : HEq aC (inferInstance : Abelian (SheafOfModules.{u₁} (differentialOperatorSheaf Y))))
    {F : D ⥤ C} (hF : HEq F F') {G : A ⥤ B ⥤ C} (hG : HEq G G')
    {Z Z' Z₁ Z₁' : D} {M M' M₁ M₁' : A} {K K' K₁ K₁' : B}
    {a : Z ⟶ Z'} {f : M ⟶ M'} {g : K ⟶ K'} {a₁ : Z₁ ⟶ Z₁'} {f₁ : M₁ ⟶ M₁'} {g₁ : K₁ ⟶ K₁'}
    {x : ∀ n, Ext.{u₁} (F.obj Z) ((G.obj M).obj K) n}
    {x' : ∀ n, Ext.{u₁} (F.obj Z') ((G.obj M').obj K') n}
    {y : ∀ n, Ext.{u₁} (F'.obj Z₁) ((G'.obj M₁).obj K₁) n}
    {y' : ∀ n, Ext.{u₁} (F'.obj Z₁') ((G'.obj M₁').obj K₁') n} (hy : HEq x y) (hy' : HEq x' y')
    (h : gradedPre (F'.map a₁) y' = gradedPost y ((G'.map f₁).app K₁ ≫ (G'.obj M₁').map g₁))
    (hZ : Z = Z₁) (hZ' : Z' = Z₁') (hM : M = M₁) (hM' : M' = M₁') (hK : K = K₁) (hK' : K' = K₁')
    (h₁ : HEq a a₁) (h₂ : HEq f f₁) (h₃ : HEq g g₁) :
    gradedPre (F.map a) x' = gradedPost x ((G.map f).app K ≫ (G.obj M').map g) := by
  subst e; subst hc; subst ha; subst hF; subst hG; subst hZ; subst hZ'; subst hM; subst hM'
  subst hK; subst hK'; subst h₁; subst h₂; subst h₃; subst hy; subst hy'; exact h

end Spellings

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H]

/-- The composition of graphs as a multiplication in the system of external products. -/
def systemMult (ρ : MatrixRealisation k H) :
    PairingWindows.MultFamily (smoothExternalSystem k) (windowSpace ρ) :=
  windowMult ρ

omit [IsAlgClosed k] in
/-- The modules on a product of two windows. -/
theorem modules_tensor_windowSpace (ρ : MatrixRealisation k H) (a b c : ℕ) :
    (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj (windowSpace ρ a b)).Modules =
      SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ a b)) :=
  rfl

omit [IsAlgClosed k] in
theorem smoothExternalSystem_ext (P Q : SmoothSpace k) :
    (smoothExternalSystem k).ext P Q = LanglandsSatake.externalProduct P.toOver Q.toOver :=
  rfl

/-- The external product of two windows in the system. -/
theorem ext_windowSpace_heq (ρ : MatrixRealisation k H) (a b c : ℕ) :
    HEq ((smoothExternalSystem k).ext (windowSpace ρ b c) (windowSpace ρ a b))
      (LanglandsSatake.externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)) :=
  heq_of_eq (smoothExternalSystem_ext (windowSpace ρ b c) (windowSpace ρ a b))

variable {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X] [_root_.Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H}

/-- The classes of a pair on windows have the same type in the two spellings. -/
theorem pi_ext_windowPair (A B D : ρ.SatakeCategory P) (a b c : ℕ) :
    (∀ n, Ext.{u} (((smoothPullbackSystem k).pull (systemMult ρ a b c)).obj (windowObj ρ P D a c))
      ((((smoothExternalSystem k).ext (windowSpace ρ b c) (windowSpace ρ a b)).obj
        (windowObj ρ P A b c)).obj (windowObj ρ P B a b)) n) =
    ∀ n, Ext.{u} ((modulePullback (graphComp ρ a b c)).obj (windowObj ρ P D a c))
      (((LanglandsSatake.externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
        (windowObj ρ P A b c)).obj (windowObj ρ P B a b)) n := by
  refine pi_ext_congr (modules_tensor_windowSpace ρ a b c) ?_ ?_ ?_ ?_
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl
  · exact obj_obj_heq (modules_tensor_windowSpace ρ a b c) HEq.rfl (ext_windowSpace_heq ρ a b c) _ _

variable [MonoidalCategory (ρ.SatakeCategory P)]
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}

variable (ψ) in
/-- **The even part of a pairing is a family of classes in the system.** -/
theorem exists_psiFamily_heq : ∃ psi : PairingWindows.PsiFamily (systemMult ρ) (windowObj ρ P),
    ∀ A B a b c, HEq (psi A B a b c) (evenPairing ψ A B a b c) :=
  ⟨fun A B a b c => cast (pi_ext_windowPair A B _ a b c).symm (evenPairing ψ A B a b c),
    fun _ _ _ _ _ => cast_heq _ _⟩

variable {psi : PairingWindows.PsiFamily (systemMult ρ) (windowObj ρ P)}
  (hpsi : ∀ A B a b c, HEq (psi A B a b c) (evenPairing ψ A B a b c))

include hpsi in
/-- A family spelling the even part of a pairing is even. -/
theorem isEvenFamily_of_heq : PairingWindows.IsEvenFamily psi := by
  intro A B a b c
  refine isEven_of_heq (modules_tensor_windowSpace ρ a b c) ?_ ?_ ?_ ?_ (hpsi A B a b c)
    (isEven_evenPairing ψ A B a b c)
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl
  · exact obj_obj_heq (modules_tensor_windowSpace ρ a b c) HEq.rfl (ext_windowSpace_heq ρ a b c) _ _

include hpsi in
/-- A family spelling the even part of a convolution pairing is natural. -/
theorem isNaturalFamily_of_heq (hψ : IsConvolutionPairing ρ P ψ) :
    PairingWindows.IsNaturalFamily (windowHom ρ P) psi := by
  intro A A' B B' f g
  refine (IsNaturalPairing.evenPairing hψ.1 hψ.2.1 f g).imp fun n h a b c hb hc => ?_
  refine square_of_heq (Y := graphAmbient ρ b c ⨯ graphAmbient ρ a b)
    (modules_tensor_windowSpace ρ a b c) ?_ ?_ ?_
    (ext_windowSpace_heq ρ a b c) (Z₁ := windowObj ρ P (A ⊗ B) a c)
    (Z₁' := windowObj ρ P (A' ⊗ B') a c) (M₁ := windowObj ρ P A b c)
    (M₁' := windowObj ρ P A' b c) (K₁ := (graphLift ρ a b).obj (StableSystem.obj B.obj b))
    (K₁' := windowObj ρ P B' a b) (hpsi A B a b c) (hpsi A' B' a b c) (h a b c hb hc)
    rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl
  · exact HEq.rfl

end SatakePackage.LanglandsSatake

end
