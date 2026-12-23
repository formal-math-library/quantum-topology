import Canon.AlgebraicTopology.SingularHomology.Cochain
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualCycleList

/-!
# The cap product with a cochain of degree zero: two versions that agree

A proof in the library caps singular chains with a function `φ` on the points of a space: the
operation `Canon.capZero φ` multiplies a simplex by the value of `φ` at its first vertex. It is the
case `p = 0`, with integer coefficients, of the official cap product `TopCat.singularCapProduct`,
which is defined on normalized chains, where degenerate simplices are zero.

## Main definitions

* `Published3.Links.CapZero.normalization`: the class of a chain in the normalized chains.

## Main results

In the namespace `Published3.Links.CapZero`:

* `existsUnique_cochain`: functions on points are the official cochains of degree zero.
* `singularCapProduct_eq`: the cap products agree.
-/

open CategoryTheory Limits Simplicial TopCat
open scoped TensorProduct

noncomputable section

namespace Published3.Links.CapZero

section General

variable {R : Type} [CommRing R] {X : TopCat.{0}}

/-- A linear map out of the normalized chains, given on the simplices that are not degenerate. -/
private def descChain {n : ℕ} {A : ModuleCat.{0} R} (F : (toSSet.obj X).nonDegenerate n → A) :
    (normalizedSingularChains R X).X n →ₗ[R] A :=
  (Cofan.IsColimit.desc
      ((toSSet.obj X).isColimitCofanNormalizedChainComplex (ModuleCat.of R R) n)
      fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R A (F σ))).hom ∘ₗ
    (((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).extendXIso
      ComplexShape.embeddingDownNatToInt (i := n) rfl).hom.hom

/-- The value of `descChain` on a simplex. -/
private theorem descChain_simplex {n : ℕ} {A : ModuleCat.{0} R}
    (F : (toSSet.obj X).nonDegenerate n → A) (σ : (toSSet.obj X) _⦋n⦌)
    (hσ : σ ∈ (toSSet.obj X).nonDegenerate n) :
    descChain F (normalizedSimplexChain R X σ) = F ⟨σ, hσ⟩ := by
  have e : (((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).extendXIso
      ComplexShape.embeddingDownNatToInt (i := n) rfl).hom.hom (normalizedSimplexChain R X σ) =
      ((toSSet.obj X).ιNormalizedChainComplex (R := ModuleCat.of R R) σ).hom 1 :=
    congrArg (fun φ => ModuleCat.Hom.hom φ
      (((toSSet.obj X).ιNormalizedChainComplex (R := ModuleCat.of R R) σ).hom 1))
      (Iso.inv_hom_id (((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).extendXIso
        ComplexShape.embeddingDownNatToInt (i := n) rfl))
  refine (congrArg _ e).trans ?_
  have := congrArg (fun g => g.hom (1 : R)) (Cofan.IsColimit.fac
    ((toSSet.obj X).isColimitCofanNormalizedChainComplex (ModuleCat.of R R) n)
    (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R A (F σ))) ⟨σ, hσ⟩)
  exact this.trans (one_smul R _)

/-- The class of a degenerate simplex is zero. -/
private theorem normalizedSimplexChain_of_degenerate {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌)
    (hσ : σ ∉ (toSSet.obj X).nonDegenerate n) : normalizedSimplexChain R X σ = 0 := by
  rw [normalizedSimplexChain, SSet.ιNormalizedChainComplex_eq_zero (R := ModuleCat.of R R) _ σ
    ((SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).2 hσ), ModuleCat.hom_zero,
    LinearMap.zero_apply]
  exact map_zero _

/-- Linear maps that agree on the classes of simplices are equal. -/
private theorem chain_hom_ext {n : ℕ} {A : ModuleCat.{0} R}
    {f g : (normalizedSingularChains R X).X n →ₗ[R] A}
    (h : ∀ σ, f (normalizedSimplexChain R X σ) = g (normalizedSimplexChain R X σ)) : f = g := by
  let e := ((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).extendXIso
    ComplexShape.embeddingDownNatToInt (i := n) rfl
  have : e.inv ≫ ModuleCat.ofHom f = e.inv ≫ ModuleCat.ofHom g :=
    SSet.normalizedChainComplex_hom_ext _ fun σ _ => by
      ext
      exact h σ
  exact congrArg ModuleCat.Hom.hom ((cancel_epi e.inv).1 this)

/-- The back face of full dimension is the simplex, moved to an equal degree. -/
private theorem chain_back {n q : ℕ} (hn : n = q) (hle : 0 + q ≤ n) (σ : (toSSet.obj X) _⦋n⦌) :
    normalizedSimplexChain R X ((toSSet.obj X).map (SimplexCategory.subinterval 0 q hle).op σ) =
      ((normalizedSingularChains R X).XIsoOfEq (congrArg Nat.cast hn)).hom.hom
        (normalizedSimplexChain R X σ) := by
  subst hn
  have h : SimplexCategory.subinterval (n := n) 0 n hle = 𝟙 _ := by
    ext i
    simp [SimplexCategory.subinterval, SimplexCategory.mkHom]
  rw [h, op_id, Functor.map_id_apply]
  simp

/-- The class of a simplex, moved to an equal degree. -/
private theorem chain_cast {n m : ℕ} (h : n = m) (σ : (toSSet.obj X) _⦋n⦌) :
    ((normalizedSingularChains R X).XIsoOfEq (congrArg Nat.cast h)).hom.hom
        (normalizedSimplexChain R X σ) =
      normalizedSimplexChain R X
        ((toSSet.obj X).map (eqToHom (congrArg SimplexCategory.mk h.symm)).op σ) := by
  subst h
  simp

/-- The cap product of a cochain of degree zero with a simplex. -/
private theorem cap_simplex (n : ℕ)
    (f : (normalizedSingularChains R X).X (0 : ℕ) →ₗ[R] ModuleCat.of R R)
    (σ : (toSSet.obj X) _⦋0 + n⦌) :
    singularCapProduct R X (ModuleCat.of R R) 0 n f (normalizedSimplexChain R X σ) =
      normalizedSimplexChain R X
          ((toSSet.obj X).map (SimplexCategory.subinterval (n := 0 + n) 0 n le_rfl).op σ) ⊗ₜ[R]
        f (normalizedSimplexChain R X
          ((toSSet.obj X).map (SimplexCategory.subinterval (n := 0 + n) 0 0 (by omega)).op σ)) := by
  by_cases hσ : σ ∈ (toSSet.obj X).nonDegenerate (0 + n)
  · have h := descChain_simplex (R := R) (A := ModuleCat.of R
      (((normalizedSingularChains R X).X (0 : ℕ) →ₗ[R] ModuleCat.of R R) →ₗ[R]
        ((normalizedSingularChains R X).X n ⊗[R] ModuleCat.of R R)))
      (fun τ => TensorProduct.mk R _ (ModuleCat.of R R) (normalizedSimplexChain R X
            ((toSSet.obj X).map (SimplexCategory.subinterval (n := 0 + n) 0 n le_rfl).op τ.1)) ∘ₗ
          LinearMap.applyₗ (normalizedSimplexChain R X
            ((toSSet.obj X).map (SimplexCategory.subinterval (n := 0 + n) 0 0 (by omega)).op τ.1)))
      σ hσ
    exact congrArg (fun φ : ((normalizedSingularChains R X).X (0 : ℕ) →ₗ[R] ModuleCat.of R R) →ₗ[R]
      ((normalizedSingularChains R X).X n ⊗[R] ModuleCat.of R R) => φ f) h
  · rw [chain_back (Nat.zero_add n), normalizedSimplexChain_of_degenerate σ hσ]
    simp

end General

variable {X : Type} [TopologicalSpace X]

/-- An integer moves from the second factor of a tensor to the first. -/
private theorem tmul_int {M : Type} [AddCommGroup M] [Module ℤ M] (x : M) (a : ℤ) :
    x ⊗ₜ[ℤ] a = (a • x) ⊗ₜ[ℤ] (1 : ℤ) := by
  have h1 := map_zsmul (⟨⟨fun y : M => y ⊗ₜ[ℤ] (1 : ℤ), by simp⟩,
    fun y z => by simp [TensorProduct.add_tmul]⟩ : M →+ M ⊗[ℤ] ℤ) a x
  have h2 := map_zsmul (⟨⟨fun b : ℤ => x ⊗ₜ[ℤ] b, by simp⟩,
    fun y z => by simp [TensorProduct.tmul_add]⟩ : ℤ →+ M ⊗[ℤ] ℤ) a 1
  rw [smul_eq_mul, mul_one] at h2
  exact h2.trans h1.symm

/-- The class of a singular chain in the normalized chains, in which degenerate simplices are
zero. -/
def normalization (n : ℕ) :
    Canon.singularChains X n →+ (normalizedSingularChains ℤ (TopCat.of X)).X n :=
  Canon.evalChain fun σ =>
    normalizedSimplexChain ℤ (TopCat.of X) (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm σ)

/-- Every function on the points is the values of exactly one official cochain of degree zero. -/
theorem existsUnique_cochain (φ : X → ℤ) :
    ∃! f : (normalizedSingularChains ℤ (TopCat.of X)).X (0 : ℕ) →ₗ[ℤ] ModuleCat.of ℤ ℤ,
      ∀ τ : Canon.SingularSimplex X 0,
        f (normalization 0 τ.toChain) = φ (τ (stdSimplex.vertex 0)) := by
  refine ⟨descChain (A := ModuleCat.of ℤ ℤ) fun σ =>
    φ ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌) σ.1 (stdSimplex.vertex 0)), fun τ => ?_,
    fun g hg => chain_hom_ext fun σ => ?_⟩
  · rw [normalization, Canon.evalChain_toChain]
    refine (descChain_simplex _ _ (by rw [SSet.nondegenerate_zero]; trivial)).trans ?_
    rw [Equiv.apply_symm_apply]
  · refine Eq.trans ?_ (descChain_simplex _ _ (by rw [SSet.nondegenerate_zero]; trivial)).symm
    have := hg ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌) σ)
    rwa [normalization, Canon.evalChain_toChain, Equiv.symm_apply_apply] at this

/-- **Cap products in degree zero.** Let `f` be the official cochain of degree zero with the values
of the function `φ`. The official cap product of `f` with the class of a chain `c` is the class of
`capZero φ c`, for every chain `c`; the factor `1` belongs to the coefficients. -/
theorem singularCapProduct_eq (φ : X → ℤ)
    (f : (normalizedSingularChains ℤ (TopCat.of X)).X (0 : ℕ) →ₗ[ℤ] ModuleCat.of ℤ ℤ)
    (hf : ∀ τ : Canon.SingularSimplex X 0,
        f (normalization 0 τ.toChain) = φ (τ (stdSimplex.vertex 0)))
    (n : ℕ) (c : Canon.singularChains X n) :
    singularCapProduct ℤ (TopCat.of X) (ModuleCat.of ℤ ℤ) 0 n f
        (((normalizedSingularChains ℤ (TopCat.of X)).XIsoOfEq
          (congrArg Nat.cast (Nat.zero_add n).symm)).hom.hom (normalization n c)) =
      normalization n (Canon.capZero φ n c) ⊗ₜ[ℤ] (1 : ℤ) := by
  let e := ((normalizedSingularChains ℤ (TopCat.of X)).XIsoOfEq
    (congrArg Nat.cast (Nat.zero_add n).symm)).hom.hom
  refine DFunLike.congr_fun (Canon.singularChains_addHom_ext
    (f := ⟨⟨fun c => singularCapProduct ℤ (TopCat.of X) (ModuleCat.of ℤ ℤ) 0 n f
      (e (normalization n c)), by simp⟩, fun a b => by simp⟩)
    (g := ⟨⟨fun c => normalization n (Canon.capZero φ n c) ⊗ₜ[ℤ] (1 : ℤ), by simp⟩,
      fun a b => by simp [TensorProduct.add_tmul]⟩) fun σ => ?_) c
  set s := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm σ with hs
  have h1 : normalization n σ.toChain = normalizedSimplexChain ℤ (TopCat.of X) s := by
    rw [normalization, Canon.evalChain_toChain]
  have h2 : Canon.capZero φ n σ.toChain = φ (σ (stdSimplex.vertex 0)) • σ.toChain := by
    rw [Canon.capZero, Canon.evalChain_toChain]
  change singularCapProduct ℤ (TopCat.of X) (ModuleCat.of ℤ ℤ) 0 n f (e (normalization n σ.toChain))
    = normalization n (Canon.capZero φ n σ.toChain) ⊗ₜ[ℤ] (1 : ℤ)
  rw [h2, map_zsmul, h1]
  have h3 : e (normalizedSimplexChain ℤ (TopCat.of X) s) = normalizedSimplexChain ℤ (TopCat.of X)
      ((toSSet.obj (TopCat.of X)).map
        (eqToHom (congrArg SimplexCategory.mk (Nat.zero_add n))).op s) :=
    chain_cast (Nat.zero_add n).symm s
  have hval : ∀ (i : Fin (0 + n + 1)), (((eqToHom (congrArg SimplexCategory.mk (Nat.zero_add n)) :
      ⦋0 + n⦌ ⟶ ⦋n⦌).toOrderHom i : Fin (n + 1)) : ℕ) = i := by
    have : ∀ (m : ℕ) (h : m = n) (i : Fin (m + 1)),
        (((eqToHom (congrArg SimplexCategory.mk h) : ⦋m⦌ ⟶ ⦋n⦌).toOrderHom i : Fin (n + 1)) : ℕ) =
          i := by
      rintro m rfl i
      rfl
    exact this _ (Nat.zero_add n)
  rw [h3, cap_simplex, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  have h4 : SimplexCategory.subinterval (n := 0 + n) 0 n le_rfl ≫
      eqToHom (congrArg SimplexCategory.mk (Nat.zero_add n)) = 𝟙 ⦋n⦌ := by
    ext i
    exact (hval _).trans (Nat.add_zero _)
  rw [h4, op_id, Functor.map_id_apply]
  set δ := SimplexCategory.subinterval (n := 0 + n) 0 0 (by omega) ≫
    eqToHom (congrArg SimplexCategory.mk (Nat.zero_add n)) with hδ
  have h5 : δ.toOrderHom 0 = 0 := Fin.ext (hval _)
  have h6 : f (normalizedSimplexChain ℤ (TopCat.of X) ((toSSet.obj (TopCat.of X)).map δ.op s)) =
      φ (σ (stdSimplex.vertex 0)) := by
    have h := hf (σ.comp ⟨stdSimplex.map δ.toOrderHom, by fun_prop⟩)
    rw [normalization, Canon.evalChain_toChain] at h
    rw [hs, toSSetObjEquiv_symm_naturality]
    refine h.trans (congrArg φ (congrArg σ ?_))
    exact (stdSimplex.map_vertex _ _).trans (congrArg _ h5)
  rw [h6]
  exact tmul_int _ _

end Published3.Links.CapZero
