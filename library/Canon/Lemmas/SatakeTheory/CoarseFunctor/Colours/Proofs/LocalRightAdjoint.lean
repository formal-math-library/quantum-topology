import Canon.Lemmas.CategoryTheory.Triangulated.LocallySmallConservative
import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.TensorArrow

/-!
# Compact generators and right adjoints along conservative functors

Let exact functors `R a : C ⥤ B a` that preserve coproducts and have left adjoints `L a` jointly
detect zero objects.  Then compact generators of the categories `B a` give compact generators of
`C`.  So an exact functor `Φ` out of `C` that preserves coproducts has a right adjoint that does so
as well, if this holds for all `L a ⋙ Φ`.

See more: Neeman, *The Grothendieck duality theorem via Bousfield's techniques and Brown
representability*, Theorems 4.1 and 5.1.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.HasCompactGenerators`, with
  `SatakeTheory.CoarseFunctor.HasCompactGenerators.of_conservative`;
* `SatakeTheory.CoarseFunctor.exists_rightAdjoint_of_conservative`: the right adjoint.
-/

universe w

open CategoryTheory Limits Pretriangulated
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace SatakeTheory.CoarseFunctor

/-- A locally small category has *compact generators* if a small family of compact objects detects
zero objects. -/
def HasCompactGenerators (C : Type*) [Category* C] [Preadditive C] [HasShift C ℤ] : Prop :=
  LocallySmall.{w} C ∧ ∃ (ι : Type w) (G : ι → C), (∀ i, factorsFiniteSums.{w} C (G i)) ∧
    ∀ Z : C, (∀ i (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z

variable {C D : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] {A : Type w} {B : A → Type*}
  [∀ a, Category (B a)] [∀ a, Preadditive (B a)] [∀ a, HasShift (B a) ℤ] {L : ∀ a, B a ⥤ C}
  {R : ∀ a, C ⥤ B a} (adj : ∀ a, L a ⊣ R a) [∀ a, (R a).CommShift ℤ]
  (hR : ∀ X : C, (∀ a, IsZero ((R a).obj X)) → IsZero X)

include adj hR in
/-- Images of objects that detect zero objects do so jointly. -/
theorem isZero_of_conservative [∀ a, (R a).PreservesZeroMorphisms] {ι : A → Type*}
    {G : ∀ a, ι a → B a}
    (hG : ∀ a (Z : B a), (∀ i (n : ℤ) (f : (G a i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z) {Z : C}
    (hZ : ∀ a i (n : ℤ) (f : ((L a).obj (G a i))⟦n⟧ ⟶ Z), f = 0) : IsZero Z := by
  let _ (a) := (adj a).leftAdjointCommShift ℤ
  refine hR Z fun a => hG a _ fun i n f => ?_
  obtain ⟨g, rfl⟩ := ((adj a).homEquiv _ _).surjective f
  have hg : g = 0 := (cancel_epi (((L a).commShiftIso n).app (G a i)).inv).1
    ((hZ a i n _).trans comp_zero.symm)
  rw [hg, (adj a).homEquiv_unit, (R a).map_zero, comp_zero]

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] [HasCoproducts.{w} C] [∀ a, HasZeroObject (B a)]
  [∀ a (n : ℤ), (shiftFunctor (B a) n).Additive] [∀ a, Pretriangulated (B a)]
  [∀ a, HasCoproducts.{w} (B a)] [∀ a, (R a).IsTriangulated]
  [∀ a (J : Type w), PreservesColimitsOfShape (Discrete J) (R a)]
  (hB : ∀ a, HasCompactGenerators.{w} (B a))

include adj hR hB

/-- **Compact generators along conservative functors.** -/
theorem HasCompactGenerators.of_conservative : HasCompactGenerators.{w} C := by
  have h (a) := (hB a).1
  choose ι G hG hdet using fun a => (hB a).2
  exact ⟨CompactLocalizing.locallySmall_of_conservative R adj hR, Σ a, ι a,
    fun i => (L i.1).obj (G i.1 i.2), fun i => factorsFiniteSums_obj (adj i.1) (hG i.1 i.2),
    fun Z hZ => isZero_of_conservative adj hR hdet fun a i n => hZ ⟨a, i⟩ n⟩

variable [Category* D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D]
  {Φ : C ⥤ D} [Φ.CommShift ℤ] [Φ.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Φ]

/-- **Right adjoints along conservative functors.** -/
theorem exists_rightAdjoint_of_conservative {T : ∀ a, D ⥤ B a} (adj' : ∀ a, L a ⋙ Φ ⊣ T a)
    [∀ a (J : Type w), PreservesColimitsOfShape (Discrete J) (T a)] :
    ∃ S : D ⥤ C, Nonempty (Φ ⊣ S) ∧ ∀ J : Type w, PreservesColimitsOfShape (Discrete J) S := by
  have := (HasCompactGenerators.of_conservative adj hR hB).1
  have h (a) := (hB a).1
  choose ι G hG hdet using fun a => (hB a).2
  let _ (a) := (adj a).leftAdjointCommShift ℤ
  have hL (a) : (L a).Additive := (adj a).left_adjoint_additive
  have hT (a) : (T a).Additive := (adj' a).right_adjoint_additive
  let G' (i : Σ a, ι a) : C := (L i.1).obj (G i.1 i.2)
  let e (i : Σ a, ι a) (n : ℤ) : (L i.1).obj ((G i.1 i.2)⟦n⟧) ≅ (G' i)⟦n⟧ :=
    ((L i.1).commShiftIso n).app (G i.1 i.2)
  have hc (i) : factorsFiniteSums.{w} C (G' i) := factorsFiniteSums_obj (adj i.1) (hG i.1 i.2)
  have hdet' (Z : C) (hZ : ∀ i (n : ℤ) (f : (G' i)⟦n⟧ ⟶ Z), f = 0) : IsZero Z :=
    isZero_of_conservative adj hR hdet fun a i n => hZ ⟨a, i⟩ n
  have (i : Σ a, ι a) (n : ℤ) (Y : D) : Small.{w} (Φ.obj ((G' i)⟦n⟧) ⟶ Y) :=
    small_map ((Φ.mapIso (e i n)).symm.homFromEquiv.trans ((adj' i.1).homEquiv _ _))
  have : Φ.IsLeftAdjoint := isLeftAdjoint_of_compact_generators G' hc hdet'
  let a := Adjunction.ofIsLeftAdjoint Φ
  have : Φ.rightAdjoint.Additive := a.right_adjoint_additive
  refine ⟨Φ.rightAdjoint, ⟨a⟩, preservesCoproducts_of_compact a
    (fun i : (Σ a, ι a) × ℤ => (G' i.1)⟦i.2⟧)
    (fun i n => ⟨⟨i.1, i.2 + n⟩, ⟨(shiftFunctorAdd C i.2 n).app _⟩⟩)
    (fun Z hZ => hdet' Z fun i n => hZ ⟨i, n⟩)
    (fun i => ObjectProperty.le_shift _ i.2 _ (hc i.1)) fun i => ?_⟩
  exact (factorsFiniteSums _).prop_of_iso (Φ.mapIso (e i.1 i.2)) (factorsFiniteSums_obj (adj' i.1.1)
    (ObjectProperty.le_shift _ i.2 _ (hG i.1.1 i.1.2)))

end SatakeTheory.CoarseFunctor
