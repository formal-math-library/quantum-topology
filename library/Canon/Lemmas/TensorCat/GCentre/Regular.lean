import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.GCentre.Averaging
import Canon.Lemmas.TensorCat.GCentre.Setup
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# The `G`-centre of a spherical fusion graded category has regular morphisms

* `Grading.IsGFusion.finite_hom`, `Grading.IsGFusion.exists_simples_iso_unit`: morphism spaces of
  a fusion graded category are finite dimensional and the unit is one of the chosen simple
  objects.
* `Grading.GCentre.finite_hom`, `Grading.GCentre.algebraMap_end_unit_bijective`: the same
  properties for the centre.
* `Grading.IsGFusion.exists_dims`: the dimensions of the simple objects of degree `1`.
* `Grading.IsGFusion.centre_exists_regular`: morphisms of the centre are von Neumann regular when
  the dimension of the neutral component is not zero.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {γ : Grading G C}

namespace IsGFusion

variable [RightRigidCategory C] [PivotalCategoryB C] (hγ : γ.IsGFusion k)

include hγ in
/-- The morphism spaces of a fusion graded category are finite dimensional. -/
theorem finite_hom (X Y : C) : Module.Finite k (X ⟶ Y) := by
  refine SemisimpleAbelian.finite_hom_of_schur k hγ.IsChosenSimple (fun S T hS hT => ?_)
    hγ.exists_cover X Y
  by_cases h : ∀ t : S ⟶ T, t = 0
  · have : Subsingleton (S ⟶ T) := ⟨fun a b => (h a).trans (h b).symm⟩
    exact Module.Finite.of_finite
  · push Not at h
    obtain ⟨t, ht⟩ := h
    have := hγ.schur hS hT t ht
    obtain ⟨g, i, rfl⟩ := hS
    have hEnd : Module.Finite k (hγ.simples g i ⟶ hγ.simples g i) := by
      refine Module.Finite.of_surjective
        (LinearMap.toSpanSingleton k _ (𝟙 (hγ.simples g i))) fun f => ?_
      obtain ⟨c, rfl⟩ := hγ.end_eq_smul g i f
      exact ⟨c, rfl⟩
    exact Module.Finite.equiv (Linear.homCongr k (Iso.refl _) (asIso t))

include hγ in
/-- The unit is isomorphic to a chosen simple object of degree `1`. -/
theorem exists_simples_iso_unit : ∃ u, Nonempty (hγ.simples 1 u ≅ 𝟙_ C) :=
  ((hγ.isRepresentativeSimples 1).unit_mem rfl).imp fun _ h => ⟨eqToIso h⟩

end IsGFusion

namespace GCentre

variable [MonoidalPreadditive C] [MonoidalLinear k C]


/-- The morphism spaces of the centre are finite dimensional when those of the category are. -/
theorem finite_hom (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) (A B : γ.GCentre) :
    Module.Finite k (A ⟶ B) := by
  have := hfin A.1 B.1
  let φ : (A ⟶ B) →ₗ[k] (A.1 ⟶ B.1) :=
    { toFun := fun f => f.f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective φ fun f f' h => hom_ext h

/-- The endomorphisms of the unit of the centre are the scalars. -/
theorem algebraMap_end_unit_bijective
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    Function.Bijective (algebraMap k (End (𝟙_ γ.GCentre))) := by
  have key : ∀ c : k,
      (algebraMap k (End (𝟙_ γ.GCentre)) c).f = algebraMap k (End (𝟙_ C)) c := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl
  constructor
  · intro c c' h
    exact hunit.1 ((key c).symm.trans ((congrArg (fun f => f.f) h).trans (key c')))
  · intro f
    obtain ⟨c, hc⟩ := hunit.2 f.f
    exact ⟨c, hom_ext ((key c).trans hc)⟩

omit [MonoidalPreadditive C] in
/-- The centre of an idempotent complete category is idempotent complete. -/
theorem isIdempotentComplete [IsIdempotentComplete C] : IsIdempotentComplete γ.GCentre :=
  ⟨fun A p hp => by
    obtain ⟨B, i, r, hir, hri⟩ := exists_idem_splitting A p.f (congrArg (fun f => f.f) hp) p.comm
    exact ⟨B, i, r, hir, hom_ext hri⟩⟩

end GCentre

namespace IsGFusion

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] (hγ : γ.IsGFusion k)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The scalar dimensions of the chosen simple objects of degree `1`, and that the sum of their
squares is not zero. -/
theorem exists_dims (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, (PivotalCategoryB.dim (I i) ≫ PivotalCategoryB.dim (I i)) ≠ 0) :
    letI : ∀ i, ExactPairing ((hγ.simples 1 i)ᘁ : C) (hγ.simples 1 i) :=
      fun i => PivotalCategoryB.leftDualPairing (hγ.simples 1 i)
    ∃ d : Fin (hγ.rank 1) → k,
      (∀ i, Pivotal.leftTrace (hγ.simples 1 i) ((hγ.simples 1 i)ᘁ : C) (𝟙 _) = d i • 𝟙 _) ∧
      (∀ i, Pivotal.rightTrace (hγ.simples 1 i) ((hγ.simples 1 i)ᘁ : C) (𝟙 _) = d i • 𝟙 _) ∧
      ∑ i, d i * d i ≠ 0 := by
  let _ : ∀ i, ExactPairing ((hγ.simples 1 i)ᘁ : C) (hγ.simples 1 i) :=
    fun i => PivotalCategoryB.leftDualPairing (hγ.simples 1 i)
  have hsc : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 _ := fun f => by
    obtain ⟨c, hc⟩ := hγ.unit_end.2 f
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  choose d hd using fun i =>
    hsc (Pivotal.leftTrace (hγ.simples 1 i) ((hγ.simples 1 i)ᘁ : C) (𝟙 _))
  refine ⟨d, hd, fun i => ?_, fun h0 => ?_⟩
  · rw [← hd i, ← PivotalCategoryB.leftTrace_eq, ← PivotalCategoryB.rightTrace_eq,
      IsSpherical.leftTrace_eq_rightTrace]
  · refine hdim _ _ (hγ.isRepresentativeSimples 1) ?_
    rw [Finset.sum_congr rfl fun i _ => show PivotalCategoryB.dim (hγ.simples 1 i) ≫
        PivotalCategoryB.dim (hγ.simples 1 i) = (d i * d i) • 𝟙 (𝟙_ C) by
      rw [PivotalCategoryB.dim, PivotalCategoryB.leftTrace_eq, hd i]
      simp [smul_smul], ← Finset.sum_smul, h0, zero_smul]

include hγ in
/-- The morphisms of the centre of a spherical fusion graded category are regular when the
dimension of the neutral component is not zero. -/
theorem centre_exists_regular
    (hdim : ∀ (n : ℕ) (I : Fin n → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, (PivotalCategoryB.dim (I i) ≫ PivotalCategoryB.dim (I i)) ≠ 0)
    {A B : γ.GCentre} (φ : A ⟶ B) : ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  let s := hγ.simples 1
  let _ : ∀ i, ExactPairing ((s i)ᘁ : C) (s i) := fun i => PivotalCategoryB.leftDualPairing (s i)
  obtain ⟨d, hd, hd', hne⟩ := hγ.exists_dims hdim
  exact GCentre.exists_comp_comp_eq s (fun i => ((s i)ᘁ : C)) d
    (hγ.isRepresentativeSimples 1) hd d hd' hγ.exists_simples_iso_unit hne hγ.exists_regular φ

end IsGFusion

end TensorCat.Grading
