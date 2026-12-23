import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Canon.Models.GroupSchemeOrder

/-- The coordinate scheme `Spec Γ(S, O_S)[ℤ/n]` of `μ_n`, before base change to `S`. -/
noncomputable abbrev muCoord (S : Scheme.{u}) (n : ℕ) : Scheme.{u} :=
  Spec (.of (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))))

/-- The group algebra `Γ(S, O_S)[ℤ/n]` is a free `Γ(S, O_S)`-module. -/
theorem free_muAlg (S : Scheme.{u}) (n : ℕ) :
    Module.Free Γ(S, ⊤) (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))) :=
  .of_equiv (MonoidAlgebra.coeffLinearEquiv _).symm

/-- For `n ≠ 0`, the group algebra `Γ(S, O_S)[ℤ/n]` is a finitely presented `Γ(S, O_S)`-module. -/
theorem finitePresentation_muAlg (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    Module.FinitePresentation Γ(S, ⊤) (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))) :=
  have := free_muAlg S n
  Module.finitePresentation_of_projective _ _

/-- `Spec Γ(S, O_S)[ℤ/n] ⟶ Spec Γ(S, O_S)` is finite, for `n ≠ 0`. -/
theorem isFinite_muCoord (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    IsFinite (muCoord S n ↘ Spec Γ(S, ⊤)) := by
  have := finitePresentation_muAlg S n
  rw [specOverSpec_over, IsFinite.SpecMap_iff]; exact RingHom.finite_algebraMap.2 inferInstance

/-- `Spec Γ(S, O_S)[ℤ/n] ⟶ Spec Γ(S, O_S)` is flat. -/
theorem flat_muCoord (S : Scheme.{u}) (n : ℕ) : Flat (muCoord S n ↘ Spec Γ(S, ⊤)) := by
  have := free_muAlg S n
  rw [specOverSpec_over, Flat.SpecMap_iff]; exact RingHom.flat_algebraMap_iff.2 inferInstance

/-- `Spec Γ(S, O_S)[ℤ/n] ⟶ Spec Γ(S, O_S)` is locally of finite presentation, for `n ≠ 0`. -/
theorem locallyOfFinitePresentation_muCoord (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    LocallyOfFinitePresentation (muCoord S n ↘ Spec Γ(S, ⊤)) := by
  have := finitePresentation_muAlg S n
  rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  exact RingHom.finitePresentation_algebraMap.2 inferInstance

/-- The structure morphism `μ_n ⟶ S` is finite, for `n ≠ 0`. -/
theorem isFinite_mu (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    IsFinite (GroupScheme.mu S n).X.hom := by
  have := isFinite_muCoord S n
  change IsFinite (pullback.snd (muCoord S n ↘ Spec Γ(S, ⊤)) S.toSpecΓ); infer_instance

/-- The structure morphism `μ_n ⟶ S` is flat. -/
theorem flat_mu (S : Scheme.{u}) (n : ℕ) : Flat (GroupScheme.mu S n).X.hom := by
  have := flat_muCoord S n
  change Flat (pullback.snd (muCoord S n ↘ Spec Γ(S, ⊤)) S.toSpecΓ); infer_instance

/-- The structure morphism `μ_n ⟶ S` is locally of finite presentation, for `n ≠ 0`. -/
theorem locallyOfFinitePresentation_mu (S : Scheme.{u}) (n : ℕ) [NeZero n] :
    LocallyOfFinitePresentation (GroupScheme.mu S n).X.hom := by
  have := locallyOfFinitePresentation_muCoord S n
  change LocallyOfFinitePresentation (pullback.snd (muCoord S n ↘ Spec Γ(S, ⊤)) S.toSpecΓ)
  infer_instance

/-- At every point `s` of `S`, the fibre rank of `μ_n ⟶ S` is `n`, for `n ≠ 0`. -/
theorem finrank_mu (S : Scheme.{u}) (n : ℕ) [NeZero n] (s : S) :
    Scheme.Hom.finrank (GroupScheme.mu S n).X.hom s = n := by
  have := free_muAlg S n
  have := finitePresentation_muAlg S n
  have := isFinite_muCoord S n
  have := flat_muCoord S n
  have := locallyOfFinitePresentation_muCoord S n
  change Scheme.Hom.finrank (pullback.snd (muCoord S n ↘ Spec Γ(S, ⊤)) S.toSpecΓ) s = n
  rw [Scheme.Hom.finrank_pullback_snd, specOverSpec_over]
  have := PrimeSpectrum.nontrivial (S.toSpecΓ s)
  refine (Scheme.Hom.finrank_SpecMap_algebraMap Γ(S, ⊤)
    (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))) (S.toSpecΓ s)).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  change Module.finrank Γ(S, ⊤) (MonoidAlgebra Γ(S, ⊤) (Multiplicative (ZMod n))) = n
  rw [(MonoidAlgebra.coeffLinearEquiv Γ(S, ⊤)).finrank_eq, Module.finrank_finsupp_self]
  simp

/-- The structure morphism `∐_{σ ∈ G} Spec R ⟶ Spec R` of the constant group scheme factors as the
isomorphism `∐_{σ ∈ G} Spec R ≅ Spec (G → R)` followed by `Spec` of the diagonal `R → (G → R)`. -/
theorem sigmaDesc_id_eq (R : CommRingCat.{u}) (G : Type u) :
    Sigma.desc (fun _ : G => 𝟙 (Spec R)) =
      sigmaSpec (fun _ : G => R) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (G → R))) := by
  refine Sigma.hom_ext _ _ fun σ => ?_
  rw [Sigma.ι_desc, ι_sigmaSpec_assoc, ← Spec.map_comp, ← Spec.map_id]
  rfl

/-- `Spec (G → R) ⟶ Spec R` is finite, flat and locally of finite presentation, for finite `G`. -/
theorem props_SpecMap_pi (R : CommRingCat.{u}) (G : Type u) [Finite G] :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (G → R)))) ∧
    Flat (Spec.map (CommRingCat.ofHom (algebraMap R (G → R)))) ∧
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R (G → R)))) := by
  have : Module.FinitePresentation R (G → R) := Module.finitePresentation_of_projective _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [IsFinite.SpecMap_iff]; exact RingHom.finite_algebraMap.2 inferInstance
  · rw [Flat.SpecMap_iff]; exact RingHom.flat_algebraMap_iff.2 inferInstance
  · rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.2 inferInstance

/-- The structure morphism `∐_{σ ∈ G} Spec R ⟶ Spec R` is finite, for finite `G`. -/
theorem isFinite_sigmaDesc_id (R : CommRingCat.{u}) (G : Type u) [Finite G] :
    IsFinite (Sigma.desc (fun _ : G => 𝟙 (Spec R))) := by
  have := (props_SpecMap_pi R G).1
  rw [sigmaDesc_id_eq]; infer_instance

/-- The structure morphism `∐_{σ ∈ G} Spec R ⟶ Spec R` is flat, for finite `G`. -/
theorem flat_sigmaDesc_id (R : CommRingCat.{u}) (G : Type u) [Finite G] :
    Flat (Sigma.desc (fun _ : G => 𝟙 (Spec R))) := by
  have := (props_SpecMap_pi R G).2.1
  rw [sigmaDesc_id_eq]; infer_instance

/-- The structure morphism `∐_{σ ∈ G} Spec R ⟶ Spec R` is locally of finite presentation, for
finite `G`. -/
theorem locallyOfFinitePresentation_sigmaDesc_id (R : CommRingCat.{u}) (G : Type u) [Finite G] :
    LocallyOfFinitePresentation (Sigma.desc (fun _ : G => 𝟙 (Spec R))) := by
  have := (props_SpecMap_pi R G).2.2
  rw [sigmaDesc_id_eq]; infer_instance

/-- At every point of `Spec R`, the fibre rank of `∐_{σ ∈ G} Spec R ⟶ Spec R` is `#G`. -/
theorem finrank_sigmaDesc_id (R : CommRingCat.{u}) (G : Type u) [Fintype G] (s : Spec R) :
    Scheme.Hom.finrank (Sigma.desc (fun _ : G => 𝟙 (Spec R))) s = Fintype.card G := by
  have := (props_SpecMap_pi R G).1
  have := (props_SpecMap_pi R G).2.1
  have := PrimeSpectrum.nontrivial s
  rw [sigmaDesc_id_eq, Scheme.Hom.finrank_comp_left_of_isIso]
  refine (Scheme.Hom.finrank_SpecMap_algebraMap R (G → R) s).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_pi]
  rfl

end Canon.Models.GroupSchemeOrder
