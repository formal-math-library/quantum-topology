import Canon.Lemmas.InfinityCat.TensorExchange
import Canon.Lemmas.Supplements.InvertibleObjects.MonoidalFunctors

/-!
# Products of multiples of a symmetric monoidal functor

Let `f : D ⟶ C` be a symmetric monoidal functor.  The functors `a ↦ f a ⊗ x` from `D` to `C`
multiply as the objects `x` of `C` do.

## Main results

* `Supplements.InvertibleObjects.areNaturallyEquivalent_exchange`
* `Supplements.InvertibleObjects.areNaturallyEquivalent_product_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open FoundationalLemmas FoundationalLemmas.MonoidalTensor FurtherTheory.ModuleObjects

namespace Supplements.InvertibleObjects

variable {C D : SymmetricMonoidalInfinityCategory.{u}}
  {μ : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}
  {μ₀ : (underlying D.proj : SSet.{u}) ⊗ (underlying D.proj : SSet.{u}) ⟶ underlying D.proj}

/-- The two inner factors of a tensor product of four can be exchanged. -/
theorem areNaturallyEquivalent_exchange (hμ : C.IsTensorProduct μ) {K : SSet.{u}}
    (a b c d : K ⟶ underlying C.proj) :
    AreNaturallyEquivalent (lift (lift a b ≫ μ) (lift c d ≫ μ) ≫ μ)
      (lift (lift a c ≫ μ) (lift b d ≫ μ) ≫ μ) := by
  have := quasicategory_underlying C
  have assoc (x y z : K ⟶ underlying C.proj) := areNaturallyEquivalent_tensor_assoc hμ x y z
  have comm : AreNaturallyEquivalent (lift b c ≫ μ) (lift c b ≫ μ) := by
    have h := (areNaturallyEquivalent_braiding_tensor hμ).comp_left (lift c b)
    rwa [comp_lift_assoc, lift_snd, lift_fst] at h
  have inner : AreNaturallyEquivalent (lift b (lift c d ≫ μ) ≫ μ) (lift c (lift b d ≫ μ) ≫ μ) :=
    (assoc _ _ _).symm.trans
      (((comm.prod_lift (areNaturallyEquivalent_refl d)).comp_right μ).trans (assoc _ _ _))
  exact (assoc _ _ _).trans
    ((((areNaturallyEquivalent_refl a).prod_lift inner).comp_right μ).trans (assoc _ _ _).symm)

variable {f : D.total ⟶ C.total} (hf : IsSymMonFunctor D.proj C.proj f)
  (hμ₀ : D.IsTensorProduct μ₀) (hμ : C.IsTensorProduct μ)

include hμ₀ hμ

/-- The product of `f a ⊗ x` and `f b ⊗ y` is `f (a ⊗ b) ⊗ (x ⊗ y)`. -/
theorem areNaturallyEquivalent_multiples (x y : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    AreNaturallyEquivalent
      (((lift (fibreMap f hf.1 (NFin.pt 1)) (SSet.const x) ≫ μ) ⊗ₘ
        (lift (fibreMap f hf.1 (NFin.pt 1)) (SSet.const y) ≫ μ)) ≫ μ)
      (μ₀ ≫ lift (fibreMap f hf.1 (NFin.pt 1)) (SSet.const (μ.app _ (x, y))) ≫ μ) := by
  have := quasicategory_underlying C
  let A : SSet.{u} := underlying D.proj
  let X : SSet.{u} := underlying C.proj
  let g : A ⟶ X := fibreMap f hf.1 (NFin.pt 1)
  have h := areNaturallyEquivalent_exchange hμ (fst A A ≫ g) (SSet.const x) (snd A A ≫ g)
    (SSet.const y)
  have hg : AreNaturallyEquivalent (μ₀ ≫ g) ((g ⊗ₘ g) ≫ μ) :=
    areNaturallyEquivalent_tensor_fibreMap hf hμ₀ hμ
  have h' := (hg.prod_lift (areNaturallyEquivalent_refl
    (SSet.const (μ.app _ (x, y)) : A ⊗ A ⟶ X))).comp_right μ
  have e : lift (SSet.const x) (SSet.const y) ≫ μ = (SSet.const (μ.app _ (x, y)) : A ⊗ A ⟶ X) :=
    const_comp (X := A ⊗ A) (Y := X ⊗ X) (x, y) μ
  rw [e, lift_fst_comp_snd_comp] at h
  rw [← lift_fst_comp_snd_comp, comp_lift_assoc, comp_const]
  simp only [comp_lift_assoc, comp_const]
  exact h.trans h'.symm

/-- **The product of multiples of `f`.**  Let `φ`, `ψ` and `χ` send `a` to `f a ⊗ x`, `f a ⊗ y` and
`f a ⊗ z`.  Then `φ a ⊗ ψ b` is `χ (a ⊗ b)`, naturally, exactly when `x ⊗ y` is `z`. -/
theorem areNaturallyEquivalent_product_iff
    {φ ψ χ : (underlying D.proj : SSet.{u}) ⟶ underlying C.proj}
    {x y z : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hφ : AreNaturallyEquivalent φ (lift (fibreMap f hf.1 (NFin.pt 1)) (SSet.const x) ≫ μ))
    (hψ : AreNaturallyEquivalent ψ (lift (fibreMap f hf.1 (NFin.pt 1)) (SSet.const y) ≫ μ))
    (hχ : AreNaturallyEquivalent χ (lift (fibreMap f hf.1 (NFin.pt 1)) (SSet.const z) ≫ μ)) :
    AreNaturallyEquivalent ((φ ⊗ₘ ψ) ≫ μ) (μ₀ ≫ χ) ↔
      (underlying C.proj : SSet.{u}).VertexIso (μ.app _ (x, y)) z := by
  have := quasicategory_underlying C
  have := quasicategory_underlying D
  let g : (underlying D.proj : SSet.{u}) ⟶ underlying C.proj := fibreMap f hf.1 (NFin.pt 1)
  have h := ((hφ.tensorHom hψ).comp_right μ).trans (areNaturallyEquivalent_multiples hf hμ₀ hμ x y)
  refine ⟨fun e => ?_, fun ⟨i⟩ => h.trans ((AreNaturallyEquivalent.trans ?_ hχ.symm).comp_left μ₀)⟩
  · have := quasicategory_tensorObj (underlying D.proj : SSet.{u}) (underlying D.proj)
    obtain ⟨a, ha⟩ := D.exists_unit_object
    obtain ⟨i⟩ := vertexIso_app (areNaturallyEquivalent_const_tensor hμ₀ ha) a
    let b := μ₀.app _ (a, a)
    have hb : C.IsUnitObject (g.app _ b) := by
      obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
      have h : (lift (SSet.const a) (𝟙 _) ≫ μ₀).app _ a = b :=
        congrArg (fun v => μ₀.app _ (v, a)) (SSet.const_app_vertex a a)
      exact isUnitObject_fibreMap hf (h ▸ isUnitObject_of_isInvertibleEdge ha he)
    have hv (w : (underlying C.proj : SSet.{u}) _⦋0⦌) : (underlying C.proj : SSet.{u}).VertexIso
        ((μ₀ ≫ lift g (SSet.const w) ≫ μ).app _ (a, a)) w := by
      have h := vertexIso_app (areNaturallyEquivalent_const_tensor hμ hb) w
      have e₁ : (lift (SSet.const (g.app _ b)) (𝟙 _) ≫ μ).app _ w = μ.app _ (g.app _ b, w) :=
        congrArg (fun v => μ.app _ (v, w)) (SSet.const_app_vertex (g.app _ b) w)
      have e₂ : (μ₀ ≫ lift g (SSet.const w) ≫ μ).app _ (a, a) = μ.app _ (g.app _ b, w) :=
        congrArg (fun v => μ.app _ (g.app _ b, v)) (SSet.const_app_vertex w b)
      rw [e₂, ← e₁]
      exact h
    obtain ⟨i⟩ := hv (μ.app _ (x, y))
    obtain ⟨j⟩ := hv z
    obtain ⟨k⟩ := vertexIso_app ((h.symm.trans e).trans (hχ.comp_left μ₀)) (a, a)
    exact ⟨i.symm ≪≫ k ≪≫ j⟩
  · obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    exact ((areNaturallyEquivalent_refl g).prod_lift
      (areNaturallyEquivalent_const_of_isInvertibleEdge he)).comp_right μ

end Supplements.InvertibleObjects
