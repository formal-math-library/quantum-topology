import Canon.AlgebraicGeometry.Group.PDivisible.AbelianScheme
import Canon.AlgebraicGeometry.Group.PDivisible.AbelianScheme.Sanity
import Mathlib.NumberTheory.Padics.PadicIntegers

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.GroupScheme

namespace NT.Witnesses.AlgebraicGeometry.Group.PDivisible.AbelianScheme

section Constant

variable (S : Scheme.{u}) (A : Type u) [CommGroup A] [Finite A]

/-- `∐_A f` preserves the index of a point. -/
theorem sigmaIndex_sigmaMap' {X Y : Scheme.{u}} (f : X ⟶ Y) (A : Type u)
    (y : (∐ fun _ : A => X : Scheme.{u})) :
    sigmaIndex Y A ((Limits.Sigma.map fun _ : A => f) y) = sigmaIndex X A y := by
  obtain ⟨⟨a, x⟩, rfl⟩ := (sigmaMk fun _ : A => X).surjective y
  have h1 : (Limits.Sigma.map fun _ : A => f) (sigmaMk _ ⟨a, x⟩) =
      sigmaMk (fun _ : A => Y) ⟨a, f x⟩ := by
    rw [sigmaMk_mk, sigmaMk_mk, ← Scheme.Hom.comp_apply, Sigma.ι_map, Scheme.Hom.comp_apply]
  change ((sigmaMk _).symm _).1 = ((sigmaMk _).symm _).1
  rw [h1, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

omit [Finite A] in
/-- `∐_A S ⟶ S` is the base change of `∐_A Spec Γ(S) ⟶ Spec Γ(S)` along `S ⟶ Spec Γ(S)`. -/
theorem isPullback_sigmaDesc' :
    IsPullback (Limits.Sigma.map fun _ : A => S.toSpecΓ) (Sigma.desc fun _ : A => 𝟙 S)
      (Sigma.desc fun _ : A => 𝟙 (Spec Γ(S, ⊤))) S.toSpecΓ := by
  have w : Limits.Sigma.map (fun _ : A => S.toSpecΓ) ≫ Sigma.desc (fun _ : A => 𝟙 (Spec Γ(S, ⊤))) =
      Sigma.desc (fun _ : A => 𝟙 S) ≫ S.toSpecΓ := by
    ext a; simp
  let eS {T : Scheme.{u}} (t : T ⟶ S) := (constantRepresentableBy S A).homEquiv (X := Over.mk t)
  let eR {T : Scheme.{u}} (t : T ⟶ Spec Γ(S, ⊤)) :=
    (constantRepresentableBy (Spec Γ(S, ⊤)) A).homEquiv (X := Over.mk t)
  have key {T : Scheme.{u}} (t : T ⟶ S) (g : Over.mk t ⟶ Over.mk (Sigma.desc fun _ : A => 𝟙 S)) :
      eR (t ≫ S.toSpecΓ) (Over.homMk (g.left ≫ Limits.Sigma.map fun _ : A => S.toSpecΓ) (by
        change (g.left ≫ _) ≫ Sigma.desc _ = t ≫ S.toSpecΓ
        rw [Category.assoc, w, ← Category.assoc]
        exact congrArg (· ≫ S.toSpecΓ) (Over.w g))) = eS t g :=
    LocallyConstant.ext fun y => sigmaIndex_sigmaMap' _ _ _
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s => ((eS s.snd).symm (eR (s.snd ≫ S.toSpecΓ)
      (Over.homMk s.fst s.condition))).left) (fun s => ?_) (fun s => ?_) (fun s m h1 h2 => ?_))
  · have h := key s.snd ((eS s.snd).symm (eR (s.snd ≫ S.toSpecΓ) (Over.homMk s.fst s.condition)))
    exact congrArg CommaMorphism.left ((eR _).injective (h.trans ((eS s.snd).apply_symm_apply _)))
  · exact Over.w ((eS s.snd).symm _)
  · have h := key s.snd (Over.homMk m h2)
    refine congrArg CommaMorphism.left ((eS s.snd).eq_symm_apply.2 (h.symm.trans ?_))
    congr 1
    ext
    exact h1

/-- The constant group scheme `A_S` is finite flat of order `|A|` (`f_* O = ∏_A O_S`). -/
theorem constant_isFiniteFlatOfOrder' :
    GroupScheme.IsFiniteFlatOfOrder (GroupScheme.constant S A).X (Nat.card A) := by
  have := Fintype.ofFinite A
  have hdesc : (Sigma.desc fun _ : A => 𝟙 (Spec Γ(S, ⊤))) = sigmaSpec (fun _ : A => Γ(S, ⊤)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (A → Γ(S, ⊤)))) := by
    ext a
    rw [ι_sigmaSpec_assoc, Sigma.ι_desc, ← Spec.map_comp, ← Spec.map_id]
    rfl
  have : Module.FinitePresentation Γ(S, ⊤) (A → Γ(S, ⊤)) :=
    Module.finitePresentation_of_projective _ _
  have hF : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (A → Γ(S, ⊤))))) := by
    rw [IsFinite.SpecMap_iff]; exact RingHom.finite_algebraMap.2 inferInstance
  have hFl : Flat (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (A → Γ(S, ⊤))))) := by
    rw [Flat.SpecMap_iff]; exact RingHom.flat_algebraMap_iff.2 inferInstance
  have hP : LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, ⊤) (A → Γ(S, ⊤))))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.2 inferInstance
  have hF' : IsFinite (Sigma.desc fun _ : A => 𝟙 (Spec Γ(S, ⊤))) := by
    rw [hdesc]; infer_instance
  have hP' : LocallyOfFinitePresentation (Sigma.desc fun _ : A => 𝟙 (Spec Γ(S, ⊤))) := by
    rw [hdesc]; infer_instance
  have hpb := isPullback_sigmaDesc' S A
  refine ⟨inferInstance, ?_, ?_, ?_, Nat.card_pos, fun s => ?_⟩
  · change IsFinite (Sigma.desc fun _ : A => 𝟙 S)
    exact MorphismProperty.of_isPullback (P := @IsFinite) hpb hF'
  · change Flat (Sigma.desc fun _ : A => 𝟙 S)
    infer_instance
  · change LocallyOfFinitePresentation (Sigma.desc fun _ : A => 𝟙 S)
    exact MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpb hP'
  · change Scheme.Hom.finrank (Sigma.desc fun _ : A => 𝟙 S) s = Nat.card A
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb, hdesc,
      Scheme.Hom.finrank_comp_left_of_isIso]
    have := PrimeSpectrum.nontrivial (S.toSpecΓ s)
    refine (Scheme.Hom.finrank_SpecMap_algebraMap Γ(S, ⊤) (A → Γ(S, ⊤)) (S.toSpecΓ s)).trans ?_
    rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_fintype_fun_eq_card,
      Nat.card_eq_fintype_card]
    rfl

/-- The `T`-points of `A_S` are the group of locally constant maps `T → A`. -/
noncomputable def constantPointsMulEquiv (T : Over S) :
    (T ⟶ (GroupScheme.constant S A).X) ≃* LocallyConstant T.left A where
  toEquiv := (constantRepresentableBy S A).homEquiv
  map_mul' x y := ((yonedaGrpObjIsoOfRepresentableBy _
    (constantFunctor S A ⋙ forget₂ CommGrpCat GrpCat)
    (constantRepresentableBy S A)).hom.app (Opposite.op T)).hom.map_mul x y

/-- The constant group scheme `∐_A S ⟶ S` is étale. -/
instance etale_constant_hom : Etale (GroupScheme.constant S A).X.hom :=
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale)
  IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun _ => inferInstance

end Constant

section IntegralModel

variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]

noncomputable instance : Unique (geometricGenericPoint R K).left :=
  inferInstanceAs (Unique (PrimeSpectrum (AlgebraicClosure K)))

/-- The `K̄`-points of `A_R` are `A`: a locally constant map on the point `Spec K̄` is its value. -/
noncomputable def geometricPointsMulEquiv (A : Type u) [CommGroup A] [Finite A] :
    (geometricGenericPoint R K ⟶ (GroupScheme.constant (Spec (.of R)) A).X) ≃* A :=
  (constantPointsMulEquiv _ A _).trans
    { toFun := fun f => f default
      invFun := fun a => LocallyConstant.const _ a
      left_inv := fun f => LocallyConstant.ext fun x => by
        rw [Subsingleton.elim x default]; rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

/-- `G_K` fixes every `K̄`-point of the constant group scheme `A_R`. -/
theorem galoisPointMap_comp_constant (A : Type u) [CommGroup A] [Finite A]
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (g : geometricGenericPoint R K ⟶ (GroupScheme.constant (Spec (.of R)) A).X) :
    galoisPointMap σ ≫ g = g := by
  apply (constantRepresentableBy (Spec (.of R)) A).homEquiv.injective
  exact LocallyConstant.ext fun y =>
    congrArg (fun z => GroupScheme.sigmaIndex (Spec (.of R)) A (g.left z))
      (Subsingleton.elim ((galoisPointMap σ).left y) y)

/-- The integral model of a finite `G_K`-module `M` with trivial action: the constant group scheme
`(Multiplicative M)_R = ∐_M Spec R`, whose `K̄`-points are `M`. -/
noncomputable def constantIntegralModel (M : Type u) [AddCommGroup M] [Finite M]
    [DistribMulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) M]
    (htriv : ∀ (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (m : M), σ • m = m) :
    GroupScheme.IntegralModel R K M where
  model := (GroupScheme.constant (Spec (.of R)) (Multiplicative M)).X
  isFiniteFlat := ⟨_, constant_isFiniteFlatOfOrder' _ _⟩
  etale_genericFiber := inferInstance
  pointsEquiv := MulEquiv.toAdditiveRight (geometricPointsMulEquiv R K (Multiplicative M)).symm
  pointsEquiv_smul σ m := by
    rw [htriv]
    exact (galoisPointMap_comp_constant R K _ σ _).symm

end IntegralModel

section Concrete

/-- `ℤ/2` as a `G_{ℚ₃}`-module with the trivial action. -/
def TrivialZModTwo : Type := ZMod 2

instance : AddCommGroup TrivialZModTwo := inferInstanceAs (AddCommGroup (ZMod 2))

instance : Finite TrivialZModTwo := inferInstanceAs (Finite (ZMod 2))

instance : Nontrivial TrivialZModTwo := inferInstanceAs (Nontrivial (ZMod 2))

instance : DistribMulAction (AlgebraicClosure ℚ_[3] ≃ₐ[ℚ_[3]] AlgebraicClosure ℚ_[3])
    TrivialZModTwo where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- The constant group scheme `(ℤ/2)_{ℤ₃} = Spec ℤ₃ ⊔ Spec ℤ₃` over `ℤ₃`, an integral model of the
trivial `G_{ℚ₃}`-module `ℤ/2`: finite flat of order `2`, with étale generic fibre `(ℤ/2)_{ℚ₃}` and
`K̄`-points `ℤ/2` (an unramified module of order prime to `3`, the case of Brinon–Conrad
Proposition 7.1.11).
See more: brinon-conrad-cmi, p. 89, prose, unnumbered; Proposition 7.1.11. -/
noncomputable def integralModelConstantZModTwo :
    GroupScheme.IntegralModel ℤ_[3] ℚ_[3] TrivialZModTwo :=
  constantIntegralModel ℤ_[3] ℚ_[3] TrivialZModTwo fun _ _ => rfl

/-- The model is non-degenerate: its `K̄`-points form a group of order `2`. -/
theorem nontrivial_points_integralModelConstantZModTwo :
    Nontrivial (Additive (geometricGenericPoint ℤ_[3] ℚ_[3] ⟶
      integralModelConstantZModTwo.model)) :=
  integralModelConstantZModTwo.pointsEquiv.injective.nontrivial

end Concrete

end NT.Witnesses.AlgebraicGeometry.Group.PDivisible.AbelianScheme
