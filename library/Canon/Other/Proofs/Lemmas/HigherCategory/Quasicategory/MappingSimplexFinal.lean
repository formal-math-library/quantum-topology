import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexMap

/-!
# Finality of mapping simplices over a base

Let `p : K ⟶ S` be a right fibration over a quasicategory and `F` a monotone family of subcomplexes
of `K` which are right fibrations over `S`. The projection of the mapping simplex of `F` is final
as soon as it is a weak equivalence on the fibres over the vertices of `S`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

open Canon

variable {T K S : SSet.{u}}

/-- The mapping simplex of a base changed family is the base change of the mapping simplex. -/
noncomputable def mappingSimplex.baseChangeIso (F : T _⦋0⦌ → K.Subcomplex) {W : SSet.{u}}
    (ω : W ⟶ S) (p : K ⟶ S) :
    (baseChange.complex ω ((mappingSimplex F).ι ≫ snd T K ≫ p) : SSet.{u}) ≅
      (mappingSimplex (fun t ↦ (F t).preimage ((baseChange.complex ω p).ι ≫ fst K W)) :
        SSet.{u}) where
  hom :=
    { app := fun _ ↦ ↾fun z ↦ ⟨(z.1.1.1.1, ⟨(z.1.1.1.2, z.1.2), z.2⟩), z.1.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun z ↦ ⟨(⟨(z.1.1, z.1.2.1.1), z.2⟩, z.1.2.1.2), z.1.2.2⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The fibres of a right fibration on a subcomplex are weakly equivalent to its base change along
the slice under a vertex. -/
theorem isWeakEquivalence_fibreInclusion_subcomplex {p : K ⟶ S} (A : K.Subcomplex)
    (hA : IsRightFibration_o (A.ι ≫ p)) (s : (Δ[0] : SSet.{u}) ⟶ S)
    (g : (A.preimage (vertexFibre p s).ι : SSet.{u}) ⟶
      (A.preimage ((baseChange.complex (coconeSpace_o.apex s) p).ι ≫ fst K _) : SSet.{u}))
    (hg : g ≫ (A.preimage ((baseChange.complex (coconeSpace_o.apex s) p).ι ≫ fst K _)).ι =
      (A.preimage (vertexFibre p s).ι).ι ≫
        baseChange.fibreInclusion (coconeSpace_o.apex s) (coconeSpace_o.constantCocone_apex s) p) :
    IsWeakEquivalence g := by
  let ω := coconeSpace_o.apex s
  let a : (A.preimage (vertexFibre p s).ι : SSet.{u}) ⟶ (vertexFibre (A.ι ≫ p) s : SSet.{u}) :=
    { app := fun _ ↦ ↾fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  let b : (baseChange.complex ω (A.ι ≫ p) : SSet.{u}) ⟶
      (A.preimage ((baseChange.complex ω p).ι ≫ fst K _) : SSet.{u}) :=
    { app := fun _ ↦ ↾fun z ↦ ⟨⟨(z.1.1.1, z.1.2), z.2⟩, z.1.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso a := ⟨
    { app := fun _ ↦ ↾fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩
  have : IsIso b := ⟨
    { app := fun _ ↦ ↾fun z ↦ ⟨(⟨z.1.1.1, z.2⟩, z.1.1.2), z.1.2⟩
      naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩
  have e : g = a ≫ baseChange.fibreInclusion ω (coconeSpace_o.constantCocone_apex s) (A.ι ≫ p) ≫
      b := by
    rw [← cancel_mono (A.preimage ((baseChange.complex ω p).ι ≫ fst K _)).ι, hg]
    rfl
  rw [e]
  exact (IsWeakEquivalence.of_isIso a).comp
    ((coconeSpace_o.isWeakEquivalence_fibreInclusion s hA).comp (.of_isIso b))

/-- The projection of a mapping simplex of right fibrations over a quasicategory is final if it is
a weak equivalence on fibres. -/
theorem IsColimitCylinder.precomp_iff_mappingSimplex [Quasicategory S] {p : K ⟶ S}
    (hp : IsRightFibration_o p) (F : T _⦋0⦌ → K.Subcomplex)
    (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e))
    (hFp : ∀ t, IsRightFibration_o ((F t).ι ≫ p))
    (hfib : ∀ s : (Δ[0] : SSet.{u}) ⟶ S, IsWeakEquivalence
      ((mappingSimplex fun t ↦ (F t).preimage (vertexFibre p s).ι).ι ≫ snd T _))
    {X : SSet.{u}} [Quasicategory X] {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : ι₁ ≫ k = const z) :
    IsColimitCylinder (((mappingSimplex F).ι ≫ snd T K) ▷ Δ[1] ≫ k) z ↔
      IsColimitCylinder k z := by
  refine IsColimitCylinder.precomp_iff_over hp _ (fun s ↦ ?_) hk
  let ω := coconeSpace_o.apex s
  let F₁ := fun t ↦ (F t).preimage ((baseChange.complex ω p).ι ≫ fst K _)
  let F₀ := fun t ↦ (F t).preimage (vertexFibre p s).ι
  let j := baseChange.fibreInclusion ω (coconeSpace_o.constantCocone_apex s) p
  have hle : ∀ t, F₀ t ≤ (F₁ t).preimage j := fun _ _ _ h ↦ h
  have hmap := mappingSimplex.isWeakEquivalence_map hle
    (fun e _ _ h ↦ hF e _ h) (fun e _ _ h ↦ hF e _ h)
    fun t ↦ isWeakEquivalence_fibreInclusion_subcomplex (F t) (hFp t) s _ rfl
  have hsq : ((mappingSimplex F₀).ι ≫ snd T _) ≫ j =
      mappingSimplex.map hle ≫ ((mappingSimplex F₁).ι ≫ snd T _) := rfl
  have h₁ : IsWeakEquivalence ((mappingSimplex F₁).ι ≫ snd T _) := by
    refine hmap.comp_iff_right.1 ?_
    rw [← hsq]
    exact (hfib s).comp (coconeSpace_o.isWeakEquivalence_fibreInclusion s hp)
  have e : baseChange.map ω (π := ((mappingSimplex F).ι ≫ snd T K) ≫ p)
      ((mappingSimplex F).ι ≫ snd T K) rfl =
      (mappingSimplex.baseChangeIso F ω p).hom ≫ (mappingSimplex F₁).ι ≫ snd T _ := rfl
  rw [e]
  have : IsIso (mappingSimplex.baseChangeIso F ω p).hom :=
      (mappingSimplex.baseChangeIso F ω p).isIso_hom
  exact (IsWeakEquivalence.of_isIso (mappingSimplex.baseChangeIso F ω p).hom).comp h₁

end SSet
