/-
The components of an extension are invertible and multiply associatively.
-/
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.GradedExtension.TensorUniversal
import Canon.Lemmas.TensorCat.Picard.UnitAutomorphisms
import Canon.TensorCat.BimoduleAssociator
import Canon.TensorCat.Picard.BrauerPicard

/-!
# Invertibility of the components

* `TensorCat.GradedExtension.isAssociator_id`: the identity is the associator of the composites
  given by the tensor product.
* `TensorCat.GradedExtension.ιBimod`: `C` is the trivial component as a bimodule category.
* `TensorCat.GradedExtension.isInvertible_component`: the components are invertible.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : GradedExtension C G)

/-- The associator of the extension is the associativity equivalence of the composites. -/
theorem isAssociator_id {g h l a b m : G} (ha : g * h = a) (hb : h * l = b) (hl : a * l = m)
    (hr : g * b = m) :
    FinBimodCat.Composite.IsAssociator (E.tensorComposite ha) (E.tensorComposite hl)
      (E.tensorComposite hb) (E.tensorComposite hr) (𝟙 (E.component m)) := by
  refine ⟨(E.tensorComposite ha).isBimoduleBalanced, (E.tensorComposite hl).isBimoduleBalanced,
    (E.tensorComposite hb).isBimoduleBalanced, (E.tensorComposite hr).isBimoduleBalanced,
    fun u v x => ObjectProperty.isoMk _ (α_ u.obj v.obj x.obj), ?_, ?_, ?_, ?_, ?_⟩
  · intro u u' v v' x x' f f' f''
    apply ObjectProperty.hom_ext
    change ((f.hom ▷ v.obj ≫ u'.obj ◁ f'.hom) ▷ x.obj ≫ (u'.obj ⊗ v'.obj) ◁ f''.hom) ≫
        (α_ u'.obj v'.obj x'.obj).hom =
      (α_ u.obj v.obj x.obj).hom ≫ f.hom ▷ (v.obj ⊗ x.obj) ≫
        u'.obj ◁ (f'.hom ▷ x.obj ≫ v'.obj ◁ f''.hom)
    simp
  · intro u β v x
    apply ObjectProperty.hom_ext
    change (α_ u.obj (E.incl.obj β) v.obj).hom ▷ x.obj ≫
        (α_ u.obj (E.incl.obj β ⊗ v.obj) x.obj).hom ≫
          u.obj ◁ (α_ (E.incl.obj β) v.obj x.obj).hom =
      (α_ (u.obj ⊗ E.incl.obj β) v.obj x.obj).hom ≫
        (α_ u.obj (E.incl.obj β) (v.obj ⊗ x.obj)).hom
    monoidal
  · intro u v γ x
    apply ObjectProperty.hom_ext
    change ((α_ u.obj v.obj (E.incl.obj γ)).inv ▷ x.obj ≫
        (α_ (u.obj ⊗ v.obj) (E.incl.obj γ) x.obj).hom) ≫
          (α_ u.obj v.obj (E.incl.obj γ ⊗ x.obj)).hom =
      (α_ u.obj (v.obj ⊗ E.incl.obj γ) x.obj).hom ≫
        u.obj ◁ (α_ v.obj (E.incl.obj γ) x.obj).hom
    monoidal
  · intro c u v x
    apply ObjectProperty.hom_ext
    change ((α_ (E.incl.obj c) u.obj v.obj).hom ▷ x.obj ≫
        (α_ (E.incl.obj c) (u.obj ⊗ v.obj) x.obj).hom) ≫ 𝟙 _ ≫
          E.incl.obj c ◁ (α_ u.obj v.obj x.obj).hom =
      (α_ (E.incl.obj c ⊗ u.obj) v.obj x.obj).hom ≫
        (α_ (E.incl.obj c) u.obj (v.obj ⊗ x.obj)).hom
    monoidal
  · intro u v x d
    apply ObjectProperty.hom_ext
    change (α_ (u.obj ⊗ v.obj) x.obj (E.incl.obj d)).inv ≫ 𝟙 _ ≫
          (α_ u.obj v.obj x.obj).hom ▷ E.incl.obj d =
      (α_ u.obj v.obj (x.obj ⊗ E.incl.obj d)).hom ≫
        u.obj ◁ (α_ v.obj x.obj (E.incl.obj d)).inv ≫
          (α_ u.obj (v.obj ⊗ x.obj) (E.incl.obj d)).inv
    monoidal

/-- The identification of `C` with the trivial component commutes with the left actions. -/
@[instance_reducible]
def ιLeftLinear :
    letI := E.componentLeftAction 1
    E.ι.LeftLinear C.carrier :=
  letI := E.componentLeftAction 1
  leftLinearOfLineator E.ι
    (fun c a => ObjectProperty.isoMk _ (Functor.Monoidal.μIso E.incl c a).symm)
    (fun {c c'} f a => ObjectProperty.hom_ext _ ((δ_natural_left E.incl f a).symm))
    (fun c {a a'} f => ObjectProperty.hom_ext _ ((δ_natural_right E.incl c f).symm))
    (fun c c' a => ObjectProperty.hom_ext _ (by
      change δ E.incl (c ⊗ c') a ≫ δ E.incl c c' ▷ E.incl.obj a ≫
          (α_ (E.incl.obj c) (E.incl.obj c') (E.incl.obj a)).hom =
        E.incl.map (α_ c c' a).hom ≫ δ E.incl c (c' ⊗ a) ≫ E.incl.obj c ◁ δ E.incl c' a
      exact Functor.OplaxMonoidal.associativity E.incl c c' a))
    (fun a => ObjectProperty.hom_ext _ (by
      change δ E.incl (𝟙_ C.carrier) a ≫ η E.incl ▷ E.incl.obj a ≫ (λ_ (E.incl.obj a)).hom =
        E.incl.map (λ_ a).hom
      exact Functor.OplaxMonoidal.left_unitality_hom E.incl a))

/-- The identification of `C` with the trivial component commutes with the right actions. -/
@[instance_reducible]
def ιRightLinear :
    letI := E.componentRightAction 1
    E.ι.RightLinear C.carrier :=
  letI := E.componentRightAction 1
  rightLinearOfLineator E.ι
    (fun a c => ObjectProperty.isoMk _ (Functor.Monoidal.μIso E.incl a c).symm)
    (fun a {c c'} f => ObjectProperty.hom_ext _ ((δ_natural_right E.incl a f).symm))
    (fun {a a'} f c => ObjectProperty.hom_ext _ ((δ_natural_left E.incl f c).symm))
    (fun a c c' => ObjectProperty.hom_ext _ (by
      change δ E.incl a (c ⊗ c') ≫ E.incl.obj a ◁ δ E.incl c c' ≫
          (α_ (E.incl.obj a) (E.incl.obj c) (E.incl.obj c')).inv =
        E.incl.map (α_ a c c').inv ≫ δ E.incl (a ⊗ c) c' ≫ δ E.incl a c ▷ E.incl.obj c'
      exact Functor.OplaxMonoidal.associativity_inv E.incl a c c'))
    (fun a => ObjectProperty.hom_ext _ (by
      change δ E.incl a (𝟙_ C.carrier) ≫ E.incl.obj a ◁ η E.incl ≫ (ρ_ (E.incl.obj a)).hom =
        E.incl.map (ρ_ a).hom
      exact Functor.OplaxMonoidal.right_unitality_hom E.incl a))

/-- The identification of `C` with the trivial component, as a bimodule equivalence. -/
def ιBimod : FinBimodCat.regular C ⟶ E.component 1 where
  toFunctor := E.ι
  leftLinear := E.ιLeftLinear
  rightLinear := E.ιRightLinear
  isRightExactLinear := by
    obtain ⟨hadd, hlin, -, -, hcol⟩ := E.ι_isTensorFunctor
    exact ⟨hadd, hlin, hcol⟩
  middle c a d := by
    apply ObjectProperty.hom_ext
    change E.incl.map (α_ c a d).hom ≫ δ E.incl c (a ⊗ d) ≫ E.incl.obj c ◁ δ E.incl a d =
      δ E.incl (c ⊗ a) d ≫ δ E.incl c a ▷ E.incl.obj d ≫
        (α_ (E.incl.obj c) (E.incl.obj a) (E.incl.obj d)).hom
    exact (Functor.OplaxMonoidal.associativity E.incl c a d).symm

/-- Every component is invertible, the inverse being the component of the inverse degree. -/
theorem isInvertible_component (g : G) : (E.component g).IsInvertible := by
  obtain ⟨J, ⟨η₁⟩, ⟨η₂⟩⟩ :=
    FinBimodCat.exists_inverse_of_isEquivalence E.ιBimod E.ι_isEquivalence
  have hJ : J.toFunctor.IsEquivalence := Functor.IsEquivalence.mk' E.ι
    (FinBimodCat.toFunctorIso η₂).symm (FinBimodCat.toFunctorIso η₁)
  exact ⟨E.component g⁻¹, ⟨(E.tensorComposite (mul_inv_cancel g)).postcomp J hJ⟩,
    ⟨(E.tensorComposite (inv_mul_cancel g)).postcomp J hJ⟩⟩

end GradedExtension

end TensorCat

end
