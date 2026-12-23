import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule.Bicategory
import Canon.Lemmas.Subfactor.EvenPartPowers
import Canon.Lemmas.Subfactor.HilbertGraph.Simple
import Canon.Lemmas.VonNeumann.Modular.BlockSum
import Canon.TensorCat.Unitary
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Bimodules of von Neumann algebras as a linear category with adjoints

The bimodules over two von Neumann algebras form a complex linear category with finite direct sums,
in which every morphism has an adjoint. The adjoint is a dagger. Over one algebra, the relative
tensor product is additive in both variables.

## Main definitions

* `VonNeumannAlgebra.Bimodule.directSum X Y`: the orthogonal direct sum of two bimodules.
* the instances `Preadditive`, `Linear ℂ`, `TensorCat.DaggerCategory` and `HasFiniteBiproducts` of
  the category of bimodules.
-/

universe u

open CategoryTheory CategoryTheory.Limits Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

instance : Preadditive (Bimodule M N) where
  homGroup X Y := (homsEquiv X Y).addCommGroup
  add_comp _ _ _ F G F' := Hom.ext (ContinuousLinearMap.comp_add F'.toCLM F.toCLM G.toCLM)
  comp_add _ _ _ F F' G := Hom.ext (ContinuousLinearMap.add_comp F'.toCLM G.toCLM F.toCLM)

instance : Linear ℂ (Bimodule M N) where
  homModule X Y := (homsEquiv X Y).module ℂ
  smul_comp _ _ _ c F G := Hom.ext (ContinuousLinearMap.comp_smul G.toCLM c F.toCLM)
  comp_smul _ _ _ F c G := Hom.ext (ContinuousLinearMap.smul_comp c G.toCLM F.toCLM)

variable {X Y Z : Bimodule M N}

/-- The operator of a sum. -/
theorem toCLM_add (F G : X ⟶ Y) : (F + G).toCLM = F.toCLM + G.toCLM := rfl

/-- The operator of a multiple. -/
theorem toCLM_smul (c : ℂ) (F : X ⟶ Y) : (c • F).toCLM = c • F.toCLM := rfl

/-- The operator of zero. -/
theorem toCLM_zero : (0 : X ⟶ Y).toCLM = 0 := rfl

/-- The operator of a finite sum. -/
theorem toCLM_sum {ι : Type*} (s : Finset ι) (F : ι → (X ⟶ Y)) :
    (∑ i ∈ s, F i).toCLM = ∑ i ∈ s, (F i).toCLM :=
  map_sum (AddMonoidHom.mk' (fun F : X ⟶ Y => F.toCLM) toCLM_add) F s

instance : TensorCat.DaggerCategory (Bimodule M N) where
  dagger :=
    { toFun := Hom.adjoint
      map_add' := fun F G => Hom.ext (map_add ContinuousLinearMap.adjoint F.toCLM G.toCLM)
      map_smul' := fun c F => Hom.ext (map_smulₛₗ ContinuousLinearMap.adjoint c F.toCLM) }
  dagger_comp F G := Hom.ext (ContinuousLinearMap.adjoint_comp G.toCLM F.toCLM)
  dagger_dagger F := Hom.ext (ContinuousLinearMap.adjoint_adjoint F.toCLM)

section DirectSum

open TomitaTakesaki.BlockSum

/-- The sum of two normal maps is normal. -/
theorem isNormalMap_diag {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {f : M.toStarSubalgebra → (E →L[ℂ] E)} {g : M.toStarSubalgebra → (F →L[ℂ] F)}
    (hf : IsNormalMap f) (hg : IsNormalMap g) : IsNormalMap fun x => diag (f x) (g x) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, mul_add, ← mul_pow, ← mul_pow]
    refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    · refine (congrArg norm (fst_diag (f x) (g x) v)).trans_le ?_
      exact ContinuousLinearMap.le_of_opNorm_le _ (hf.1 x) _
    · refine (congrArg norm (snd_diag (f x) (g x) v)).trans_le ?_
      exact ContinuousLinearMap.le_of_opNorm_le _ (hg.1 x) _
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  intro v w
  have h₁ := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    (hf.2 x hx) (fst E F v) (fst E F w)
  have h₂ := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    (hg.2 x hx) (snd E F v) (snd E F w)
  have e : ∀ y, ⟪w, diag (f y) (g y) v⟫_ℂ =
      ⟪fst E F w, f y (fst E F v)⟫_ℂ + ⟪snd E F w, g y (snd E F v)⟫_ℂ := fun y => by
    rw [WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) (congrArg _ (fst_diag _ _ v)) (congrArg _ (snd_diag _ _ v))
  show Tendsto (fun y => ⟪w, diag (f y) (g y) v⟫_ℂ) _ (𝓝 ⟪w, diag (f x) (g x) v⟫_ℂ)
  simp only [e]
  exact h₁.add h₂

variable (X Y)

/-- The orthogonal direct sum of two bimodules. -/
def directSum : Bimodule M N where
  space := Column X.space Y.space
  left := diagHom.comp (X.left.prod Y.left)
  right :=
    { toFun := fun y => MulOpposite.op (diag (X.right y).unop (Y.right y).unop)
      map_one' := MulOpposite.unop_injective <| ContinuousLinearMap.ext fun v =>
        column_ext (by simp) (by simp)
      map_mul' := fun x y => MulOpposite.unop_injective <| ContinuousLinearMap.ext fun v =>
        column_ext (by simp) (by simp)
      map_zero' := MulOpposite.unop_injective <| ContinuousLinearMap.ext fun v =>
        column_ext (by simp) (by simp)
      map_add' := fun x y => MulOpposite.unop_injective <| ContinuousLinearMap.ext fun v =>
        column_ext (by simp) (by simp)
      commutes' := fun c => MulOpposite.unop_injective <| ContinuousLinearMap.ext fun v =>
        column_ext (by simp [Algebra.algebraMap_eq_smul_one])
          (by simp [Algebra.algebraMap_eq_smul_one])
      map_star' := fun x => MulOpposite.unop_injective <| by
        rw [map_star, map_star]
        exact map_star diagHom ((X.right x).unop, (Y.right x).unop) }
  left_normal := isNormalMap_diag X.left_normal Y.left_normal
  right_normal := isNormalMap_diag X.right_normal Y.right_normal
  left_right_comm x y := by
    show diagHom (X.left x, Y.left x) * diagHom ((X.right y).unop, (Y.right y).unop) =
      diagHom ((X.right y).unop, (Y.right y).unop) * diagHom (X.left x, Y.left x)
    rw [← map_mul, ← map_mul]
    exact congrArg diagHom (Prod.ext (X.left_right_comm x y) (Y.left_right_comm x y))

variable {X Y} in
/-- The first inclusion and the operators of a direct sum. -/
theorem diag_comp_inl (a : X.space →L[ℂ] X.space) (b : Y.space →L[ℂ] Y.space) :
    diag a b ∘L inl X.space Y.space = inl X.space Y.space ∘L a :=
  ContinuousLinearMap.ext fun v => column_ext (by simp) (by simp)

variable {X Y} in
/-- The second inclusion and the operators of a direct sum. -/
theorem diag_comp_inr (a : X.space →L[ℂ] X.space) (b : Y.space →L[ℂ] Y.space) :
    diag a b ∘L inr X.space Y.space = inr X.space Y.space ∘L b :=
  ContinuousLinearMap.ext fun v => column_ext (by simp) (by simp)

/-- The direct sum as a biproduct. -/
def directSumBicone : BinaryBicone X Y where
  pt := directSum X Y
  fst := ⟨fst X.space Y.space, fun x => ContinuousLinearMap.ext fun v => fst_diag _ _ v,
    fun y => ContinuousLinearMap.ext fun v => fst_diag _ _ v⟩
  snd := ⟨snd X.space Y.space, fun x => ContinuousLinearMap.ext fun v => snd_diag _ _ v,
    fun y => ContinuousLinearMap.ext fun v => snd_diag _ _ v⟩
  inl := ⟨inl X.space Y.space, fun x => (diag_comp_inl _ _).symm,
    fun y => (diag_comp_inl _ _).symm⟩
  inr := ⟨inr X.space Y.space, fun x => (diag_comp_inr _ _).symm,
    fun y => (diag_comp_inr _ _).symm⟩
  inl_snd := Hom.ext (ContinuousLinearMap.ext fun v => snd_inl v)
  inr_fst := Hom.ext (ContinuousLinearMap.ext fun v => fst_inr v)

instance : HasBinaryBiproducts (Bimodule M N) where
  has_binary_biproduct X Y := hasBinaryBiproduct_of_total (directSumBicone X Y) <| Hom.ext <|
    ContinuousLinearMap.ext fun v => column_ext
      (show fst X.space Y.space (inl X.space Y.space (fst X.space Y.space v) +
        inr X.space Y.space (snd X.space Y.space v)) = fst X.space Y.space v by simp)
      (show snd X.space Y.space (inl X.space Y.space (fst X.space Y.space v) +
        inr X.space Y.space (snd X.space Y.space v)) = snd X.space Y.space v by simp)

end DirectSum

/-- The zero bimodule. -/
def zero (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) : Bimodule M N where
  space := PUnit
  left :=
    { toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _
      commutes' := fun _ => Subsingleton.elim _ _
      map_star' := fun _ => Subsingleton.elim _ _ }
  right :=
    { toFun := fun _ => 0
      map_one' := MulOpposite.unop_injective (Subsingleton.elim _ _)
      map_mul' := fun _ _ => MulOpposite.unop_injective (Subsingleton.elim _ _)
      map_zero' := rfl
      map_add' := fun _ _ => MulOpposite.unop_injective (Subsingleton.elim _ _)
      commutes' := fun _ => MulOpposite.unop_injective (Subsingleton.elim _ _)
      map_star' := fun _ => MulOpposite.unop_injective (Subsingleton.elim _ _) }
  left_normal := ⟨fun _ => norm_zero.trans_le (norm_nonneg _), fun _ _ => tendsto_const_nhds⟩
  right_normal := ⟨fun _ => norm_zero.trans_le (norm_nonneg _), fun _ _ => tendsto_const_nhds⟩
  left_right_comm _ _ := Subsingleton.elim _ _

instance : HasZeroObject (Bimodule M N) :=
  ⟨zero M N, (IsZero.iff_id_eq_zero _).2 (Hom.ext (Subsingleton.elim (α := PUnit →L[ℂ] PUnit) _ _))⟩

instance : HasFiniteBiproducts (Bimodule M N) :=
  have := hasFiniteProducts_of_has_binary_and_terminal (C := Bimodule M N)
  HasFiniteBiproducts.of_hasFiniteProducts

instance : IsIdempotentComplete (Bimodule M N) where
  idempotents_split _ e he := exists_splitting e he

end VonNeumannAlgebra.Bimodule

namespace BimoduleBicategory

open VonNeumannAlgebra

variable (P Q : Obj.{u})

instance : Preadditive (P ⟶ Q) := inferInstanceAs (Preadditive (Bimodule P.alg Q.alg))

instance : Linear ℂ (P ⟶ Q) := inferInstanceAs (Linear ℂ (Bimodule P.alg Q.alg))

instance : TensorCat.DaggerCategory (P ⟶ Q) :=
  inferInstanceAs (TensorCat.DaggerCategory (Bimodule P.alg Q.alg))

instance : HasFiniteBiproducts (P ⟶ Q) :=
  inferInstanceAs (HasFiniteBiproducts (Bimodule P.alg Q.alg))

instance : IsIdempotentComplete (P ⟶ Q) :=
  inferInstanceAs (IsIdempotentComplete (Bimodule P.alg Q.alg))

instance : MonoidalPreadditive (P ⟶ P) where
  whiskerLeft_zero := fun {X Y Z} => hom_ext fun ξ η =>
    (whiskerLeft_tmul X (0 : Y ⟶ Z) ξ η).trans (map_zero ((fusion X Z).tmulₗ ξ))
  zero_whiskerRight := fun {X Y Z} => hom_ext fun ξ η => by
    refine (whiskerRight_tmul (0 : Y ⟶ Z) X ξ η).trans ?_
    refine (congrArg (fun t => (fusion Z X).tmul t η) (Subtype.ext ?_)).trans
      (LinearMap.map_zero₂ (fusion Z X).tmulₗ η)
    exact ContinuousLinearMap.zero_comp ξ.1
  whiskerLeft_add := fun {X Y Z} F G => hom_ext fun ξ η => by
    refine (whiskerLeft_tmul X (F + G) ξ η).trans (((fusion X Z).tmul_add ξ _ _).trans ?_)
    exact (congrArg₂ (· + ·) (whiskerLeft_tmul X F ξ η) (whiskerLeft_tmul X G ξ η)).symm
  add_whiskerRight := fun {X Y Z} F G => hom_ext fun ξ η => by
    refine (whiskerRight_tmul (F + G) X ξ η).trans ?_
    refine (congrArg (fun t => (fusion Z X).tmul t η) (Subtype.ext ?_)).trans
      (((fusion Z X).add_tmul _ _ η).trans
        (congrArg₂ (· + ·) (whiskerRight_tmul F X ξ η) (whiskerRight_tmul G X ξ η)).symm)
    exact ContinuousLinearMap.add_comp F.toCLM G.toCLM ξ.1

instance (X : P ⟶ P) : (Subfactor.SummandOfPowers X).IsMonoidal :=
  Subfactor.summandOfPowers_isMonoidal X

end BimoduleBicategory
