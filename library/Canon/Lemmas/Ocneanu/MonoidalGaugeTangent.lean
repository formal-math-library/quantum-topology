/-
Tangent vectors to the tensor structures on the identity functor are tangent to the orbit of
the rescalings.
-/
import Canon.Lemmas.Ocneanu.AveragingTwo

/-!
# Infinitesimal rigidity of the tensor structures on the identity functor

Let `x` be a unit of the algebra of gauges of a multifusion category `C` over an algebraically
closed field of characteristic zero that is a tensor structure on the identity functor.  A
gauge `δ` that satisfies the associativity and left unit axioms linearised at `x`, at the
representatives of the classes of simple objects, is the derivative of the rescaling action at
`x` in the direction of a natural endomorphism `η` of the identity functor
(`TensorCat.Ocneanu.exists_end_of_linearised`): the second Davydov-Yetter cohomology of the
identity functor, with units, vanishes.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- **Tangent vectors are tangent to the orbit.**  Let the unit `x` of the algebra of gauges be
a tensor structure on the identity functor of a multifusion category.  A gauge `δ` that
satisfies the linearised associativity axiom and the linearised left unit axiom at the
representatives of the classes of simple objects is the first-order rescaling of `x` by a
natural endomorphism `η` of the identity functor. -/
theorem exists_end_of_linearised (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    [Linear k C] [MonoidalPreadditive C] [IsMultifusion k C] (x : (Gauge C)ˣ)
    (hx : (x : Gauge C).IsMonoidal) (δ : Gauge C)
    (hassoc : ∀ a b c : SimpleClass C,
      δ.m a.out b.out ▷ c.out ≫ (x : Gauge C).m (a.out ⊗ b.out) c.out ≫
            (α_ a.out b.out c.out).hom +
          (x : Gauge C).m a.out b.out ▷ c.out ≫ δ.m (a.out ⊗ b.out) c.out ≫
            (α_ a.out b.out c.out).hom =
        (α_ a.out b.out c.out).hom ≫ a.out ◁ δ.m b.out c.out ≫
            (x : Gauge C).m a.out (b.out ⊗ c.out) +
          (α_ a.out b.out c.out).hom ≫ a.out ◁ (x : Gauge C).m b.out c.out ≫
            δ.m a.out (b.out ⊗ c.out))
    (hunit : ∀ a : SimpleClass C,
      δ.e ▷ a.out ≫ (x : Gauge C).m (𝟙_ C) a.out ≫ (λ_ a.out).hom +
        (x : Gauge C).e ▷ a.out ≫ δ.m (𝟙_ C) a.out ≫ (λ_ a.out).hom = 0) :
    ∃ η : End (𝟭 C),
      (∀ X Y : C, δ.m X Y = (x : Gauge C).m X Y ≫ idApp η (X ⊗ Y) -
        idApp η X ▷ Y ≫ (x : Gauge C).m X Y - X ◁ idApp η Y ≫ (x : Gauge C).m X Y) ∧
      δ.e = (x : Gauge C).e ≫ idApp η (𝟙_ C) := by
  have hss : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  -- the gauge `n` with `δ = x * n`
  set n : Gauge C := ((x⁻¹ : (Gauge C)ˣ) : Gauge C) * δ with hn
  have hδ : δ = (x : Gauge C) * n := by
    rw [hn, ← mul_assoc, Units.mul_inv, one_mul]
  have hδm : ∀ X Y : C, δ.m X Y = (x : Gauge C).m X Y ≫ n.m X Y := fun X Y => by
    rw [hδ, Gauge.mul_m]
  have hδe : δ.e = (x : Gauge C).e ≫ n.e := by rw [hδ, Gauge.mul_e]
  -- `n` is a cocycle at the representatives of the classes of simple objects
  have hcoc : ∀ a b c : SimpleClass C,
      n.m a.out b.out ▷ c.out ≫ (α_ a.out b.out c.out).hom +
          n.m (a.out ⊗ b.out) c.out ≫ (α_ a.out b.out c.out).hom =
        (α_ a.out b.out c.out).hom ≫ a.out ◁ n.m b.out c.out +
          (α_ a.out b.out c.out).hom ≫ n.m a.out (b.out ⊗ c.out) := by
    intro a b c
    have h := hassoc a b c
    have hA := hx.associativity a.out b.out c.out
    simp only [hδm, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc] at h
    rw [Gauge.whiskerRight_comp_m_assoc (x : Gauge C) (n.m a.out b.out) c.out,
      Gauge.whiskerLeft_comp_m (x : Gauge C) a.out (n.m b.out c.out),
      ← reassoc_of% hA, ← reassoc_of% hA] at h
    have hiso : IsIso ((x : Gauge C).m a.out b.out ▷ c.out ≫
        (x : Gauge C).m (a.out ⊗ b.out) c.out) :=
      (whiskerRightIso (Gauge.unitsMIso x a.out b.out) c.out ≪≫
        Gauge.unitsMIso x (a.out ⊗ b.out) c.out).isIso_hom
    refine (cancel_epi ((x : Gauge C).m a.out b.out ▷ c.out ≫
      (x : Gauge C).m (a.out ⊗ b.out) c.out)).1 ?_
    simp only [Preadditive.comp_add, Category.assoc]
    exact h
  obtain ⟨η, hη⟩ := exists_end_of_twoCocycle k n hcoc
  refine ⟨η, fun X Y => ?_, ?_⟩
  · rw [hδm, hη, Preadditive.comp_sub, Preadditive.comp_sub,
      Gauge.whiskerRight_comp_m (x : Gauge C) (idApp η X) Y,
      Gauge.whiskerLeft_comp_m (x : Gauge C) X (idApp η Y)]
  · -- the unit part: the linearised left unit axiom
    have key : ∀ a : SimpleClass C, n.e ▷ a.out = idApp η (𝟙_ C) ▷ a.out := by
      intro a
      have h := hunit a
      have hQ : (x : Gauge C).e ▷ a.out ≫ (x : Gauge C).m (𝟙_ C) a.out = 𝟙 _ :=
        (cancel_mono (λ_ a.out).hom).1 (by
          rw [Category.assoc, hx.left_unitality, Category.id_comp])
      rw [hδe, hδm, comp_whiskerRight, Category.assoc,
        Gauge.whiskerRight_comp_m_assoc (x : Gauge C) n.e a.out, reassoc_of% hQ, Category.assoc,
        reassoc_of% hQ, hη, Preadditive.sub_comp, Preadditive.sub_comp,
        ← idApp_naturality η (λ_ a.out).hom, leftUnitor_naturality] at h
      refine (cancel_mono (λ_ a.out).hom).1 ?_
      rw [← sub_eq_zero, ← h]
      abel
    have key' : ∀ X : C, n.e ▷ X = idApp η (𝟙_ C) ▷ X :=
      eq_of_forall_out k (tensorLeft (𝟙_ C)) (tensorLeft (𝟙_ C)) (fun X => n.e ▷ X)
        (fun X => idApp η (𝟙_ C) ▷ X) (fun f => whisker_exchange _ _)
        (fun f => whisker_exchange _ _) key
    have h1 : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = (ρ_ (𝟙_ C)).inv ≫ g ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := fun g => by
      rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
    rw [hδe, h1 n.e, key' (𝟙_ C), ← h1]

end TensorCat.Ocneanu
