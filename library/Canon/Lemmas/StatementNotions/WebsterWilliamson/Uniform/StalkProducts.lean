import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Equivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkSystems
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Stalks with coefficients in the algebraic closure

The stalk of a Weil sheaf at a point over a finite field is a projective system with an
endomorphism, the Frobenius map. The product of its members is a module with two commuting
operators: the endomorphism and the transition maps. This functor is exact and extends to the
coefficients in the algebraic closure of the `ℓ`-adic numbers, without any condition on the sheaf.

## Main definitions

* `WebsterWilliamson.productRep O`: the product of the members of a projective system.
* `WebsterWilliamson.LargeSheaf S F E`, `WebsterWilliamson.LargeComplex S F E`: all Weil sheaves and
  their complexes, with coefficients in the algebraic closure.
* `WebsterWilliamson.largeHomology E j`, `WebsterWilliamson.largeStalk E f`: the cohomology sheaves
  and the stalks.
-/

open CategoryTheory Limits Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson

section

variable {O : Type} [CommRing O] (A : Endofunctor.Algebra (𝟭 (ℕᵒᵖ ⥤ ModuleCat.{0} O)))

/-- The endomorphism on the product of the members of a projective system. -/
def productEnd : Module.End O (∀ m : ULift.{1} ℕ, A.a.obj (op m.down)) :=
  LinearMap.pi fun m ↦ (A.str.app (op m.down)).hom ∘ₗ LinearMap.proj m

/-- The maps of a projective system on the product of its members. -/
def productShift : Module.End O (∀ m : ULift.{1} ℕ, A.a.obj (op m.down)) :=
  LinearMap.pi fun m ↦
    (A.a.map (homOfLE m.down.le_succ).op).hom ∘ₗ LinearMap.proj (ULift.up (m.down + 1))

theorem commute_productEnd : Commute (productEnd A) (productShift A) :=
  LinearMap.ext fun x ↦ funext fun m ↦
    (congr($(A.str.naturality (homOfLE m.down.le_succ).op) (x (ULift.up (m.down + 1)))))

/-- The map of the products of the members that a map of projective systems induces. -/
def productMap {A B : ℕᵒᵖ ⥤ ModuleCat.{0} O} (f : A ⟶ B) :
    (∀ m : ULift.{1} ℕ, A.obj (op m.down)) →ₗ[O] ∀ m : ULift.{1} ℕ, B.obj (op m.down) :=
  LinearMap.pi fun m ↦ (f.app (op m.down)).hom ∘ₗ LinearMap.proj m

variable (O) in
/-- The product of the members of a projective system with an endomorphism, as a representation of
the monoid of pairs of numbers. -/
def productRep : Endofunctor.Algebra (𝟭 (ℕᵒᵖ ⥤ ModuleCat.{0} O)) ⥤
    Rep.{1} O (Multiplicative ℕ × Multiplicative ℕ) where
  obj A := .of ((powersHom _ (productEnd A)).noncommCoprod (powersHom _ (productShift A))
    fun _ _ ↦ (commute_productEnd A).pow_pow _ _)
  map {A B} f := Rep.ofHom ⟨productMap f.f, fun g ↦ by
    have h₁ : productEnd B ∘ₗ productMap f.f = productMap f.f ∘ₗ productEnd A :=
      LinearMap.ext fun x ↦ funext fun m ↦ congr(($(f.h).app (op m.down)) (x m))
    have h₂ : productShift B ∘ₗ productMap f.f = productMap f.f ∘ₗ productShift A :=
      LinearMap.ext fun x ↦ funext fun m ↦
        (congr($(f.f.naturality (homOfLE m.down.le_succ).op) (x (ULift.up (m.down + 1))))).symm
    exact (congrArg ((productEnd B ^ g.1.toAdd) ∘ₗ ·)
      (Module.End.commute_pow_left_of_commute h₂ g.2.toAdd)).trans
        (congrArg (· ∘ₗ (productShift A ^ g.2.toAdd))
          (Module.End.commute_pow_left_of_commute h₁ g.1.toAdd)) |>.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

section

variable {O : Type} [CommRing O] {P : (lisseEtaleTopology S F).Point}

instance (m : ℕᵒᵖ) : (memberStalk (R := O) P m).Linear O where
  map_smul {V W} g r := by
    ext x
    obtain ⟨p, y, s, rfl⟩ := P.toPresheafFiber_jointly_surjective (P := (V.obj.a.obj m).obj) x
    have h (g : V ⟶ W) := P.toPresheafFiber_naturality_apply (g.hom.f.app m).hom p y s
    exact (h (r • g)).trans ((map_smul (P.toPresheafFiber p y (W.obj.a.obj m).obj).hom r _).trans
      (congrArg (r • ·) (h g).symm))

variable {n : ℕ} (f : frobeniusPoint^[n] P ≅ P)

instance : ((systemStalk f ⋙ productRep O : WeilSystem S F O ⥤ _)).Additive where
  map_add {_ _ g h} := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦
    funext fun m ↦ congr($((memberStalk P (op m.down)).map_add (f := g) (g := h)) (x m))))

instance : ((systemStalk f ⋙ productRep O : WeilSystem S F O ⥤ _)).Linear O where
  map_smul g r := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦
    funext fun m ↦ congr($((memberStalk P (op m.down)).map_smul r g) (x m))))

theorem exact_map_productRep (X : ShortComplex (WeilSystem S F O)) (hX : X.Exact) :
    (X.map (systemStalk f ⋙ productRep O)).Exact := by
  refine ((X.map _).exact_map_iff_of_faithful (forget₂ (Rep.{1} O _) (ModuleCat.{1} O))).1
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun x ↦ ?_)
  have h (m : ULift.{1} ℕ) := exact_app (hX.map (stalkSystem P)) (op m.down) (x m)
  refine ⟨fun hx ↦ ?_, ?_⟩
  · choose y hy using fun m ↦ (h m).1 (congrFun hx m)
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩
    exact funext fun m ↦ (h m).2 ⟨y m, rfl⟩

end

variable {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E]

variable (S F) in
/-- The Weil sheaves with coefficients in the algebraic closure. -/
abbrev LargeSheaf : Type _ :=
  Idempotents.Karoubi (ScalarExtension (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    (WeilSystem S F (IntegerRing E)))

variable (S F) in
/-- The complexes of Weil sheaves with coefficients in the algebraic closure. -/
abbrev LargeComplex : Type _ :=
  Idempotents.Karoubi (ScalarExtension (IntegerRing E) (AlgebraicClosure ℚ_[ℓ])
    (DerivedCategory.Plus (WeilSystem S F (IntegerRing E))))

/-- The cohomology sheaves of complexes. -/
abbrev largeHomology (j : ℤ) : LargeComplex S F E ⥤ LargeSheaf S F E :=
  ScalarExtension.mapKaroubi _ _ (DerivedCategory.Plus.homologyFunctor _ j)

variable {P : (lisseEtaleTopology S F).Point} {n : ℕ} (f : frobeniusPoint^[n] P ≅ P)

/-- The stalks of Weil sheaves: the products of the stalks of the members, with coefficients in the
algebraic closure. -/
def largeStalk : LargeSheaf S F E ⥤
    Rep.{1} (AlgebraicClosure ℚ_[ℓ]) (Multiplicative ℕ × Multiplicative ℕ) :=
  (Idempotents.functorExtension _ _).obj <|
    ScalarExtension.lift ((systemStalk f ⋙ productRep _) ⋙ extendRep _ _ _) (extendRep_map_smul _)

instance : (largeStalk E f).Additive :=
  inferInstanceAs ((Idempotents.functorExtension _ _).obj _).Additive

instance : (largeStalk E f).Linear (AlgebraicClosure ℚ_[ℓ]) :=
  inferInstanceAs (((Idempotents.functorExtension _ _).obj _).Linear _)

def largeStalkIso : (ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _) ⋙ largeStalk E f ≅
    (systemStalk f ⋙ productRep _) ⋙ extendRep _ _ _ :=
  ScalarExtension.extensionIso _ _

/-- The stalks of the cohomology of a complex that has coefficients in a finite extension. -/
def homologyStalkIso (j : ℤ) : (ScalarExtension.of _ _ _ ⋙ Idempotents.toKaroubi _) ⋙
      largeHomology E j ⋙ largeStalk E f ≅
    (DerivedCategory.Plus.homologyFunctor _ j ⋙ systemStalk f ⋙ productRep _) ⋙
      extendRep _ _ _ :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (ScalarExtension.ofKaroubiIso _ _) (largeStalk E f) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (largeStalkIso E f) ≪≫
        (Functor.associator _ _ _).symm

instance (j : ℤ) : (largeHomology E j ⋙ largeStalk E f).IsHomological := by
  have := flat_algebraicClosure (E := E)
  let H := DerivedCategory.Plus.homologyFunctor (WeilSystem S F (IntegerRing E)) j
  have := isHomological_comp H (systemStalk f ⋙ productRep _) (exact_map_productRep f)
  have := isHomological_comp (H ⋙ systemStalk f ⋙ productRep _)
    (extendRep _ (AlgebraicClosure ℚ_[ℓ]) _) exact_map_extendRep
  have := Functor.IsHomological.of_iso (homologyStalkIso E f j).symm
  exact ScalarExtension.isHomological_of_comp _

end WebsterWilliamson
