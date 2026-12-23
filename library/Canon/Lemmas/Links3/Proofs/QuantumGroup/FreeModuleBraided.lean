import Canon.Lemmas.Links3.Proofs.QuantumGroup.FreeModuleHom
import Canon.Published3.Hadic.ModuleBraiding

/-!
# The braided category of topologically free modules of the quantum group

Over a field the modules of `Canon.FormalQuantumGroup` are the official topologically free modules
over the quantum group.  A braided structure on their category is the standard one for a universal
R-matrix exactly when the functor to the official modules takes it to the official standard one.

## Main definitions and results

* `IsStrictBraided`: a functor takes one braided structure to another.
* `hadicFunctor`: the functor to the official modules.
* `isBraidedBy_iff`: the standard braided structures on both sides correspond.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open CategoryTheory MonoidalCategory PowerSeries Canon Canon.FormalQuantumGroup
  Canon.FormalQuantumGroup.TopologicallyFreeModule

open scoped TensorProduct

universe u

section Strict

variable {C D : Type*} [Category* C] [Category* D]

/-- A functor between braided categories takes the tensor products, the unit, the constraints and
the braiding of the one to those of the other. -/
structure IsStrictBraided (F : C ⥤ D) (M : MonoidalCategory C) (B : BraidedCategory C)
    (M' : MonoidalCategory D) (B' : BraidedCategory D) : Prop where
  /-- The tensor product of two objects. -/
  tensorObj : ∀ X Y : C, F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y
  /-- The unit. -/
  tensorUnit : F.obj (𝟙_ C) = 𝟙_ D
  /-- The tensor product of an object and a morphism. -/
  whiskerLeft : ∀ (X : C) {Y Z : C} (f : Y ⟶ Z), HEq (F.map (X ◁ f)) (F.obj X ◁ F.map f)
  /-- The tensor product of a morphism and an object. -/
  whiskerRight : ∀ {X Y : C} (f : X ⟶ Y) (Z : C), HEq (F.map (f ▷ Z)) (F.map f ▷ F.obj Z)
  /-- The associativity constraint. -/
  associator : ∀ X Y Z : C, HEq (F.map (α_ X Y Z).hom) (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom
  /-- The left unit constraint. -/
  leftUnitor : ∀ X : C, HEq (F.map (λ_ X).hom) (λ_ (F.obj X)).hom
  /-- The right unit constraint. -/
  rightUnitor : ∀ X : C, HEq (F.map (ρ_ X).hom) (ρ_ (F.obj X)).hom
  /-- The braiding. -/
  braiding : ∀ X Y : C, HEq (F.map (β_ X Y).hom) (β_ (F.obj X) (F.obj Y)).hom

/-- Tensor products and constraints which a functor injective on objects and on morphisms does not
distinguish are equal. -/
theorem monoidalStruct_eq_of_map {F : C ⥤ D} [F.Faithful] (hF : Function.Injective F.obj)
    {M N : MonoidalCategoryStruct C}
    (hM : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      M.tensorHom f g = M.whiskerRight f X₂ ≫ M.whiskerLeft Y₁ g)
    (hN : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      N.tensorHom f g = N.whiskerRight f X₂ ≫ N.whiskerLeft Y₁ g)
    (hO : ∀ X Y, F.obj (M.tensorObj X Y) = F.obj (N.tensorObj X Y))
    (hU : F.obj M.tensorUnit = F.obj N.tensorUnit)
    (hL : ∀ (X : C) {Y Z : C} (f : Y ⟶ Z),
      HEq (F.map (M.whiskerLeft X f)) (F.map (N.whiskerLeft X f)))
    (hR : ∀ {X Y : C} (f : X ⟶ Y) (Z : C),
      HEq (F.map (M.whiskerRight f Z)) (F.map (N.whiskerRight f Z)))
    (hα : ∀ X Y Z : C, HEq (F.map (M.associator X Y Z).hom) (F.map (N.associator X Y Z).hom))
    (hl : ∀ X : C, HEq (F.map (M.leftUnitor X).hom) (F.map (N.leftUnitor X).hom))
    (hr : ∀ X : C, HEq (F.map (M.rightUnitor X).hom) (F.map (N.rightUnitor X).hom)) : M = N := by
  obtain ⟨tO, wL, wR, tH, u, α, l, r⟩ := M
  obtain ⟨tO', wL', wR', tH', u', α', l', r'⟩ := N
  obtain rfl : tO = tO' := funext₂ fun X Y => hF (hO X Y)
  obtain rfl : u = u' := hF hU
  obtain rfl : @wL = @wL' := by
    funext X Y Z f
    exact F.map_injective (eq_of_heq (hL X f))
  obtain rfl : @wR = @wR' := by
    funext X Y f Z
    exact F.map_injective (eq_of_heq (hR f Z))
  obtain rfl : α = α' := by
    funext X Y Z
    exact Iso.ext (F.map_injective (eq_of_heq (hα X Y Z)))
  obtain rfl : l = l' := funext fun X => Iso.ext (F.map_injective (eq_of_heq (hl X)))
  obtain rfl : r = r' := funext fun X => Iso.ext (F.map_injective (eq_of_heq (hr X)))
  obtain rfl : @tH = @tH' := by
    funext X Y X' Y' f g
    exact (hM f g).trans (hN f g).symm
  rfl

/-- A functor injective on objects and on morphisms takes at most one braided structure to a given
one. -/
theorem IsStrictBraided.unique {F : C ⥤ D} [F.Faithful] (hF : Function.Injective F.obj)
    {M N : MonoidalCategory C} {B : @BraidedCategory C _ M} {B' : @BraidedCategory C _ N}
    {M' : MonoidalCategory D} {B'' : BraidedCategory D} (h : IsStrictBraided F M B M' B'')
    (h' : IsStrictBraided F N B' M' B'') : M = N ∧ HEq B B' := by
  have e := monoidalStruct_eq_of_map hF M.tensorHom_def N.tensorHom_def
    (fun X Y => (h.tensorObj X Y).trans (h'.tensorObj X Y).symm)
    (h.tensorUnit.trans h'.tensorUnit.symm)
    (fun X _ _ f => (h.whiskerLeft X f).trans (h'.whiskerLeft X f).symm)
    (fun f Z => (h.whiskerRight f Z).trans (h'.whiskerRight f Z).symm)
    (fun X Y Z => (h.associator X Y Z).trans (h'.associator X Y Z).symm)
    (fun X => (h.leftUnitor X).trans (h'.leftUnitor X).symm)
    (fun X => (h.rightUnitor X).trans (h'.rightUnitor X).symm)
  obtain rfl : M = N := by
    cases M
    cases N
    subst e
    rfl
  refine ⟨rfl, heq_of_eq ?_⟩
  have e : B.braiding = B'.braiding := funext₂ fun X Y =>
    Iso.ext (F.map_injective (eq_of_heq ((h.braiding X Y).trans (h'.braiding X Y).symm)))
  cases B
  cases B'
  subst e
  rfl

end Strict

/-- Morphisms between equal official modules agree when their series do. -/
theorem heq_of_series {k : Type u} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    {M N M' N' : Hadic.TopologicallyFreeModule k A} (hM : M = M') (hN : N = N') {f : M ⟶ N}
    {g : M' ⟶ N'} (h : HEq f.1 g.1) : HEq f g := by
  subst hM hN
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

variable {I : Type} {k : Type u} [Field k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

variable (a d) in
/-- The functor from the modules of the proofs to the official modules. -/
def hadicFunctor : TopologicallyFreeModule a d ⥤
    Hadic.TopologicallyFreeModule k (Canon.FormalQuantumGroup a d) where
  obj V := toHadic V
  map := toHadicHom

instance faithful_hadicFunctor : (hadicFunctor a d).Faithful :=
  ⟨fun h => (homEquiv _ _).injective h⟩

/-- The functor is injective on modules. -/
theorem hadicFunctor_obj_injective : Function.Injective (hadicFunctor a d).obj := fun _ _ h =>
  congrArg Subtype.val (toHadic_bijective.injective (a₁ := ⟨_, inferInstance⟩)
    (a₂ := ⟨_, inferInstance⟩) h)

variable (h : IsCompatible a d) {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
  {M : MonoidalCategory (TopologicallyFreeModule a d)}
  {B : BraidedCategory (TopologicallyFreeModule a d)}
  {M' : MonoidalCategory (Hadic.TopologicallyFreeModule k (Canon.FormalQuantumGroup a d))}
  {B' : BraidedCategory (Hadic.TopologicallyFreeModule k (Canon.FormalQuantumGroup a d))}
  (h' : IsRMatrixBraiding (isBialgebra h) ((square a d).symm (tensorMk a d R)) M' B')

include h'

/-- The standard braided structure is taken to the official one. -/
theorem isStrictBraided_of_isBraidedBy (hB : IsBraidedBy R M B) :
    IsStrictBraided (hadicFunctor a d) M B M' B' := by
  obtain ⟨_, α, l, r, c, hα, hl, hr, hR, hc, hM, hB⟩ := hB
  obtain ⟨-, hM', hB'⟩ := h'
  cases M
  cases M'
  subst hM hM'
  have e := fun V W => (tensorObj_toHadic (square_comulHom_mk h) V W h).symm
  have e1 := (tensorUnit_toHadic h).symm
  have eL := fun (V : TopologicallyFreeModule a d) {S T} => congrArg (a₁ := S) (a₂ := T)
    (Hadic.TopologicallyFreeModule.tensorObj (comulHom h) (toHadic V))
  have eR := fun (V : TopologicallyFreeModule a d) {S T} => congrArg (a₁ := S) (a₂ := T)
    (Hadic.TopologicallyFreeModule.tensorObj (comulHom h) · (toHadic V))
  refine ⟨e, e1, fun _ _ _ _ => heq_of_series (e _ _) (e _ _) HEq.rfl,
    fun _ _ => heq_of_series (e _ _) (e _ _) HEq.rfl,
    fun V W Z => heq_of_series ((e _ _).trans (eR Z (e _ _))) ((e _ _).trans (eL V (e _ _)))
      (heq_of_eq (hα V W Z)),
    fun V => heq_of_series ((e _ _).trans (eR V e1)) rfl (heq_of_eq (hl V)),
    fun V => heq_of_series ((e _ _).trans (eL V e1)) rfl (heq_of_eq (hr V)),
    fun V W => (heq_of_series (e _ _) (e _ _) (heq_of_eq ?_)).trans (hB' _ _).symm⟩
  refine Eq.trans ?_ (braidHom_toHadic (square_comulHom_mk h) V W hR.flip_comul_mul).symm
  exact (congrArg (fun i : tensor h V W ≅ tensor h W V => i.hom.series)
    (eq_of_heq (hB V W))).trans (hc V W)

/-- **The standard braided category.**  A braided structure on the modules of the proofs is the one
given by `R` exactly when `R` is a universal R-matrix and the functor to the official modules takes
the structure to the standard one for the class of `R`. -/
theorem isBraidedBy_iff :
    IsBraidedBy R M B ↔ HAdic.IsUniversalRMatrix (relationIdeal d a) (comul d) R ∧
      IsStrictBraided (hadicFunctor a d) M B M' B' := by
  refine ⟨fun hB => ⟨?_, isStrictBraided_of_isBraidedBy h h' hB⟩, fun ⟨hR, hF⟩ => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hR, _⟩ := hB
    exact hR
  · obtain ⟨N, B'', hN⟩ := exists_isBraidedBy h hR
    obtain ⟨rfl, e⟩ := hF.unique hadicFunctor_obj_injective
      (isStrictBraided_of_isBraidedBy h h' hN)
    obtain rfl := eq_of_heq e
    exact hN

end Published3.Links.FormalQuantumGroup
