import Canon.Algebra.PDG.Induction
import Canon.Lemmas.CategoryTheory.Localization.LeftDerivedAdjoint
import Canon.Lemmas.CategoryTheory.QuotientAdjunction
import Canon.Lemmas.PDG.Derived.GroundField
import Canon.Lemmas.PDG.Morita.K0

/-!
# Induction and restriction

Tensoring with `A` over `B` is left adjoint to restriction, on modules
(`PDG.AlgHom.inductionAdjunction`) and on homotopy categories
(`PDG.AlgHom.inductionHomotopyAdjunction`).  So a left adjoint of the restriction of derived
categories is the induction as soon as every module is resolved, functorially, by modules out of
which the homotopy and the derived category have the same morphisms
(`PDG.isInduction_of_adjunction`): in particular over the ground field
(`PDG.isInduction_of_adjunction_of_bijective`) and over an algebra with a unital generator
(`PDG.MatrixFrame.Generator.isInduction_of_adjunction`), where inductions also exist along every
morphism (`PDG.MatrixFrame.Generator.exists_isInduction`), and when the derived category of `A` is
zero every functor is (`PDG.isInduction_of_isZero`).
-/

noncomputable section

open CategoryTheory TensorProduct

namespace PDG

universe u

section Adjunction

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  (φ : AlgHom B A)

namespace AlgHom

/-- The class of `a ⊗ n`. -/
def indTmul (N : Mod B) (a : A.carrier) (n : N.carrier) : (N.induce φ).carrier :=
  N.inductionMk φ (a ⊗ₜ[k] n)

omit [Fact p.Prime] [CharP k p] in
/-- Elements of the algebra move across the tensor sign. -/
theorem mk_mul_tmul (N : Mod B) (a : A.carrier) (b : B.carrier) (n : N.carrier) :
    N.inductionMk φ ((a * φ.toNonUnitalAlgHom b) ⊗ₜ[k] n) = N.inductionMk φ (a ⊗ₜ[k] (b • n)) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨a, b, n, rfl⟩)

/-- The action on the class of a pure tensor. -/
theorem smul_indTmul (N : Mod B) (a c : A.carrier) (n : N.carrier) :
    a • indTmul φ N c n = indTmul φ N (a * c) n :=
  ((N.inductionRel φ).mkQ.map_smul a (c ⊗ₜ[k] n)).symm

/-- The transpose `n ↦ f (1 ⊗ n)`. -/
def indCurry {N : Mod B} {M : Mod A} (f : N.induce φ ⟶ M) : N ⟶ M.restrict φ where
  toLinearMap :=
    { toFun := fun n => ⟨f.toLinearMap (indTmul φ N 1 n), by
        rw [Mod.mem_cut, ← map_smul, smul_indTmul, mul_one]
        refine congrArg f.toLinearMap ?_
        refine Eq.trans ?_ (congrArg (fun m => N.inductionMk φ ((1 : A.carrier) ⊗ₜ[k] m))
          (one_smul B.carrier n))
        refine Eq.trans ?_ (mk_mul_tmul φ N 1 1 n)
        rw [one_mul]
        rfl⟩
      map_add' := fun m n => Subtype.ext <| by
        show f.toLinearMap (indTmul φ N 1 (m + n)) = _
        rw [indTmul, tmul_add, map_add]
        exact map_add f.toLinearMap _ _
      map_smul' := fun b n => Subtype.ext <| by
        show f.toLinearMap (indTmul φ N 1 (b • n)) =
          φ.toNonUnitalAlgHom b • f.toLinearMap (indTmul φ N 1 n)
        rw [← map_smul, smul_indTmul, mul_one]
        refine congrArg f.toLinearMap ((mk_mul_tmul φ N 1 b n).symm.trans ?_)
        rw [one_mul]
        rfl }
  map_mem i n hn := by
    have h := f.map_mem (0 + i) (indTmul φ N 1 n)
      ⟨_, Submodule.tmul_mem_tensorGrading A.isPDGAlgebra.graded.one_mem hn, rfl⟩
    rw [zero_add] at h
    exact h
  map_d n := Subtype.ext <| by
    show f.toLinearMap (indTmul φ N 1 (N.d n)) = M.d (f.toLinearMap (indTmul φ N 1 n))
    rw [← f.map_d]
    refine congrArg f.toLinearMap ?_
    have h1 : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
    refine Eq.trans ?_ (N.induceD_mk φ _).symm
    rw [Mod.inductionD_tmul, h1, zero_tmul, zero_add]
    rfl

/-- The map `a ⊗ n ↦ a • g n`. -/
def indExtend {N : Mod B} {M : Mod A} (g : N.carrier →ₗ[k] M.carrier) :
    A.carrier ⊗[k] N.carrier →ₗ[A.carrier] M.carrier :=
  AlgebraTensorModule.lift
    { toFun := fun a => a • g
      map_add' := fun a b => add_smul a b g
      map_smul' := fun a b => mul_smul a b g }

/-- The morphism out of `A ⊗_B N` with a given transpose. -/
def indUncurry {N : Mod B} {M : Mod A} (g : N ⟶ M.restrict φ) : N.induce φ ⟶ M where
  toLinearMap := (N.inductionRel φ).liftQ
    (indExtend (N := N) (M := M) ((M.cut φ).subtype.comp (Mod.Hom.base g))) (by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, b, n, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      show (a * φ.toNonUnitalAlgHom b) • (g.toLinearMap n).1 = a • (g.toLinearMap (b • n)).1
      rw [map_smul]
      exact mul_smul a (φ.toNonUnitalAlgHom b) _)
  map_mem i m hm := by
    obtain ⟨x, hx, rfl⟩ := hm
    let e := indExtend (N := N) (M := M) ((M.cut φ).subtype.comp (Mod.Hom.base g))
    show e x ∈ M.grading i
    refine Submodule.tensorGrading_induction (p := fun x => e x ∈ M.grading i) (by simp)
      (fun s t hst a ha n hn => ?_)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun c x hx => by rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c hx) hx
    rw [← hst]
    exact M.smul_mem ha (g.map_mem t n hn)
  map_d m := by
    obtain ⟨x, rfl⟩ := (N.inductionRel φ).mkQ_surjective m
    let e := indExtend (N := N) (M := M) ((M.cut φ).subtype.comp (Mod.Hom.base g))
    show e (N.inductionD x) = M.d (e x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a n =>
      rw [Mod.inductionD_tmul, map_add]
      show A.d a • (g.toLinearMap n).1 + a • (g.toLinearMap (N.d n)).1 =
        M.d (a • (g.toLinearMap n).1)
      rw [M.leibniz, g.map_d]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Morphisms out of `A ⊗_B N` are morphisms into the restriction. -/
def indHomEquiv (N : Mod B) (M : Mod A) : (N.induce φ ⟶ M) ≃ (N ⟶ M.restrict φ) where
  toFun := indCurry φ
  invFun := indUncurry φ
  left_inv f := Mod.Hom.ext <| LinearMap.ext fun m => by
    obtain ⟨x, rfl⟩ := (N.inductionRel φ).mkQ_surjective m
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero]
      exact (map_zero _).trans (map_zero f.toLinearMap).symm
    | tmul a n =>
      show a • f.toLinearMap (indTmul φ N 1 n) = f.toLinearMap (indTmul φ N a n)
      rw [← map_smul, smul_indTmul, mul_one]
    | add x y hx hy =>
      rw [map_add]
      exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add f.toLinearMap _ _).symm)
  right_inv g := Mod.Hom.ext <| LinearMap.ext fun n => Subtype.ext <|
    one_smul A.carrier (g.toLinearMap n).1

/-- Tensoring with `A` over `B` is left adjoint to restriction, on modules. -/
def inductionAdjunction : inductionTensor φ ⊣ restrictMod φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := indHomEquiv φ
      homEquiv_naturality_left_symm := fun {N' N M} f g => Mod.Hom.ext <| LinearMap.ext fun m => by
        obtain ⟨x, rfl⟩ := (N'.inductionRel φ).mkQ_surjective m
        induction x using TensorProduct.induction_on with
        | zero =>
          rw [map_zero]
          exact (map_zero _).trans (map_zero _).symm
        | tmul a n => rfl
        | add x y hx hy =>
          rw [map_add]
          exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
      homEquiv_naturality_right := fun _ _ => rfl }

/-- Tensoring with `A` over `B` is left adjoint to restriction, on homotopy categories. -/
def inductionHomotopyAdjunction : inductionTensorHomotopy φ ⊣ restrictHomotopy φ :=
  (inductionAdjunction φ).quotient (homotopic B) (homotopic A)
    (fun _ _ _ _ h => (inductionTensorHomotopy φ).congr_map (CategoryTheory.Quotient.sound _ h))
    (fun _ _ _ _ h => (restrictHomotopy φ).congr_map (CategoryTheory.Quotient.sound _ h))

end AlgHom

/-- A left adjoint of the restriction of derived categories is the induction if every module is
resolved, functorially, by orthogonal ones. -/
theorem isInduction_of_adjunction {F : DerivedCategory B ⥤ DerivedCategory A}
    (adj : F ⊣ restrictDerived φ) {R : HomotopyCategory B ⥤ HomotopyCategory B}
    (ε : R ⟶ 𝟭 (HomotopyCategory B)) (hε : ∀ X, quasiIso B (ε.app X))
    (hR : ∀ X, (quasiIso B).LeftOrthogonal (R.obj X)) : IsInduction φ F :=
  (AlgHom.inductionHomotopyAdjunction φ).exists_isLeftDerivedFunctor (W₂ := quasiIso A)
    (quasiIso B).Q (quasiIso A).Q adj (fun _ _ => quasiIso_restrict φ)
    (eqToIso (Localization.Construction.fac _ _)).symm ε hε hR

/-- When every object of the derived category of `A` is zero every functor is the induction. -/
theorem isInduction_of_isZero (hA : ∀ X : DerivedCategory A, Limits.IsZero X)
    (F : DerivedCategory B ⥤ DerivedCategory A) : IsInduction φ F := by
  let θ : (quasiIso B).Q ⋙ F ⟶ inductionTensorHomotopy φ ⋙ (quasiIso A).Q :=
    { app := fun X => (hA _).to_ _
      naturality := fun _ _ _ => (hA _).eq_of_src _ _ }
  exact ⟨θ, Functor.isLeftDerivedFunctor_of_isIso_app (quasiIso B).Q (quasiIso B)
    (𝟙 (𝟭 (HomotopyCategory B))) (fun X => MorphismProperty.id_mem (quasiIso B) X) F θ
    fun X => ⟨(hA _).to_ _, (hA _).eq_of_src _ _, (hA _).eq_of_src _ _⟩⟩

end Adjunction

section Field

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  {φ : AlgHom B A}

omit [Fact p.Prime] [CharP k p] in
/-- Over the ground field every module is orthogonal to the quasi-isomorphisms. -/
theorem leftOrthogonal_of_bijective (hB : Function.Bijective (algebraMap k B.carrier))
    (X : HomotopyCategory B) : (quasiIso B).LeftOrthogonal X := fun M N f hf => by
  have : IsIso f := Ground.quasiIso_le_isomorphisms hB _ hf
  exact ⟨fun a b h => (cancel_mono f).1 h, fun b => ⟨b ≫ inv f, by simp⟩⟩

/-- Over the ground field a left adjoint of restriction is the induction. -/
theorem isInduction_of_adjunction_of_bijective (hB : Function.Bijective (algebraMap k B.carrier))
    {F : DerivedCategory B ⥤ DerivedCategory A} (adj : F ⊣ restrictDerived φ) :
    IsInduction φ F :=
  isInduction_of_adjunction φ adj (𝟙 (𝟭 (HomotopyCategory B)))
    (fun X => MorphismProperty.id_mem (quasiIso B) X) fun X => leftOrthogonal_of_bijective hB X

namespace MatrixFrame.Generator

variable {K : Alg k p δ} {D : MatrixFrame B} (G : MatrixFrame.Generator D)
  (hK : Function.Bijective (algebraMap k K.carrier))

/-- The generator's tensor product is left adjoint to the equivariant maps, on homotopy
categories. -/
def homotopyAdjunction : G.P.homotopyTensor ⊣ D.homotopyMaps hK :=
  (G.adjunction hK).quotient (homotopic K) (homotopic B)
    (fun _ _ _ _ h => (functor_map_eq_iff _ _).2 (G.P.homotopic_tensorFunctor h))
    (fun _ _ _ _ h => (functor_map_eq_iff _ _).2 (D.homotopic_mapsFunctor hK h))

include hK in
/-- Tensor products with the generator are orthogonal to the quasi-isomorphisms. -/
theorem leftOrthogonal_tensor (hcard : (Fintype.card D.ι : k) ≠ 0) (V : HomotopyCategory K) :
    (quasiIso B).LeftOrthogonal (G.P.homotopyTensor.obj V) := by
  refine (G.homotopyAdjunction hK).leftOrthogonal_obj (W₁ := quasiIso K) (fun M N f hf => ?_)
    (leftOrthogonal_of_bijective hK _)
  obtain ⟨f, hf, rfl⟩ := hf
  exact ⟨(D.mapsFunctor hK).map f, D.isQuasiIso_mapsFunctor hK hcard hf, rfl⟩

include hK in
/-- Over an algebra with a unital generator of invertible rank a left adjoint of restriction is
the induction. -/
theorem isInduction_of_adjunction (hG : G.IsUnital) (hcard : (Fintype.card D.ι : k) ≠ 0)
    {F : DerivedCategory B ⥤ DerivedCategory A} (adj : F ⊣ restrictDerived φ) :
    IsInduction φ F :=
  PDG.isInduction_of_adjunction φ adj (G.homotopyAdjunction hK).counit
    (fun X => ⟨_, G.isQuasiIso_counit hK hG X.as, rfl⟩) fun _ => G.leftOrthogonal_tensor hK hcard _

include hK in
/-- Over an algebra with a unital generator of invertible rank there is an induction along every
morphism, and it does not change orthogonal modules beyond `A ⊗_B -`. -/
theorem exists_isInduction (hG : G.IsUnital) (hcard : (Fintype.card D.ι : k) ≠ 0)
    (φ : AlgHom B A) :
    ∃ F : DerivedCategory B ⥤ DerivedCategory A, IsInduction φ F ∧
      ∀ Y : HomotopyCategory B, (quasiIso B).LeftOrthogonal Y →
        Nonempty (F.obj ((quasiIso B).Q.obj Y) ≅
          (quasiIso A).Q.obj ((inductionTensorHomotopy φ).obj Y)) := by
  obtain ⟨F, θ, hθ, hY⟩ := MorphismProperty.exists_isLeftDerivedFunctor_of_leftOrthogonal
    (quasiIso B).Q (inductionTensorHomotopy φ ⋙ (quasiIso A).Q) (G.homotopyAdjunction hK).counit
    (fun X => ⟨_, G.isQuasiIso_counit hK hG X.as, rfl⟩) fun _ => G.leftOrthogonal_tensor hK hcard _
  refine ⟨F, ⟨θ, hθ⟩, fun Y h => ?_⟩
  have := hY Y h
  exact ⟨@asIso _ _ _ _ _ this⟩

end MatrixFrame.Generator

end Field

end PDG

end
