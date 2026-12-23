import Canon.AlgebraicGeometry.Group.Reductive.AdjointQuotient
import Canon.AlgebraicGeometry.Group.Reductive.AdjointQuotient.Sanity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

open LieSubalgebra Representation CategoryTheory AdjointQuotientSanity Opposite

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Group.Reductive.AdjointQuotient

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `k[𝔤𝔩₂] = Sym(𝔤𝔩₂^∨)`. -/
abbrev Sym2 := SymmetricAlgebra ℚ (Module.Dual ℚ M2)

/-- Evaluation of a polynomial function at `x ∈ 𝔤𝔩₂(ℚ)`. -/
abbrev ev (x : M2) : Sym2 →ₐ[ℚ] ℚ := SymmetricAlgebra.lift (Module.Dual.eval ℚ M2 x)

/-- The coordinate `x ↦ x i j`. -/
def coord (i j : Fin 2) : Module.Dual ℚ M2 where
  toFun x := x i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The standard basis of `𝔤𝔩₂(ℚ)`. -/
abbrev stdB : Module.Basis (Fin 2 × Fin 2) ℚ M2 := Matrix.stdBasis ℚ (Fin 2) (Fin 2)

theorem mvEval_equiv (v : Fin 2 × Fin 2 → ℚ) (f : Sym2) :
    MvPolynomial.eval v (SymmetricAlgebra.equivMvPolynomial stdB.dualBasis f) =
      ev (stdB.equivFun.symm v) f := by
  have h : (MvPolynomial.aeval v).comp
      (SymmetricAlgebra.equivMvPolynomial stdB.dualBasis).toAlgHom = ev (stdB.equivFun.symm v) := by
    apply SymmetricAlgebra.algHom_ext
    refine stdB.dualBasis.ext fun i => ?_
    show MvPolynomial.aeval v (SymmetricAlgebra.equivMvPolynomial stdB.dualBasis
        (SymmetricAlgebra.ι ℚ _ (stdB.dualBasis i))) =
      ev (stdB.equivFun.symm v) (SymmetricAlgebra.ι ℚ _ (stdB.dualBasis i))
    rw [SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.aeval_X,
      SymmetricAlgebra.lift_ι_apply, Module.Dual.eval_apply, Module.Basis.dualBasis_apply]
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun h f

/-- Over the infinite field `ℚ`, a polynomial function vanishing at every point is zero. -/
theorem eq_zero_of_ev (f : Sym2) (h : ∀ x, ev x f = 0) : f = 0 := by
  have h0 : SymmetricAlgebra.equivMvPolynomial stdB.dualBasis f = 0 :=
    MvPolynomial.funext fun v => by rw [mvEval_equiv, h, map_zero]
  exact (SymmetricAlgebra.equivMvPolynomial stdB.dualBasis).injective (h0.trans (map_zero _).symm)

theorem eq_of_ev (f g : Sym2) (h : ∀ x, ev x f = ev x g) : f = g :=
  sub_eq_zero.mp (eq_zero_of_ev _ fun x => by rw [map_sub, h, sub_self])

/-- A polynomial function vanishing wherever `x₁₀ ≠ 0` vanishes everywhere (restrict to the line
`x + tF`). -/
theorem ev_eq_zero_of_ne (f : Sym2) (h : ∀ y : M2, y 1 0 ≠ 0 → ev y f = 0) (x : M2) :
    ev x f = 0 := by
  let ψ : Sym2 →ₐ[ℚ] Polynomial ℚ := SymmetricAlgebra.lift
    ((Module.Dual.eval ℚ M2 x).smulRight (1 : Polynomial ℚ) +
      (Module.Dual.eval ℚ M2 F).smulRight (Polynomial.X : Polynomial ℚ))
  have heval : ∀ t : ℚ, (Polynomial.aeval t).comp ψ = ev (x + t • F) := fun t => by
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun φ => ?_
    simp [ψ, mul_comm]
  have hpoly : ψ f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.finite_singleton (-x 1 0)).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    show Polynomial.eval t (ψ f) = 0
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, heval]
    refine h _ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, F, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_one]
    intro h'
    exact ht (by linarith)
  have h0 := DFunLike.congr_fun (heval 0) f
  rw [AlgHom.comp_apply, hpoly, map_zero, zero_smul, add_zero] at h0
  exact h0.symm

/-- `tr ∈ k[𝔤𝔩₂]`. -/
def trP : Sym2 := SymmetricAlgebra.ι ℚ _ trace2

/-- `det ∈ k[𝔤𝔩₂]`. -/
def detP : Sym2 :=
  SymmetricAlgebra.ι ℚ _ (coord 0 0) * SymmetricAlgebra.ι ℚ _ (coord 1 1) -
    SymmetricAlgebra.ι ℚ _ (coord 0 1) * SymmetricAlgebra.ι ℚ _ (coord 1 0)

@[simp] theorem ev_trP (x : M2) : ev x trP = Matrix.trace x := by
  simp [trP, trace2]

@[simp] theorem ev_detP (x : M2) : ev x detP = Matrix.det x := by
  simp [detP, Matrix.det_fin_two]
  rfl

theorem detP_mem : detP ∈ invariantPolynomials conj := by
  intro g
  refine eq_of_ev _ _ fun x => ?_
  rw [← AlgHom.comp_apply, lift_eval_comp_dual, ev_detP, ev_detP]
  show Matrix.det ((↑g⁻¹ : M2) * x * (↑(g⁻¹)⁻¹ : M2)) = Matrix.det x
  rw [inv_inv, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul,
    Units.mul_inv, Matrix.det_one, one_mul]

/-- `tr` as an element of `k[c] = k[𝔤𝔩₂]^{GL₂}`. -/
def trI : invariantPolynomials conj := ⟨trP, iota_trace_mem⟩

/-- `det` as an element of `k[c]`. -/
def detI : invariantPolynomials conj := ⟨detP, detP_mem⟩

/-- The slice point `κ(χ(x)) = (tr x/2)·1 + (tr x²/4 - det x)·E + F`, with the characteristic
polynomial of `x`. -/
def slice (x : M2) : M2 :=
  (Matrix.trace x / 2) • (1 : M2) + (Matrix.trace x ^ 2 / 4 - Matrix.det x) • E + F

/-- `κ^*` on linear forms: `φ ↦ φ(1)·tr/2 + φ(E)·(tr²/4 - det) + φ(F)`. -/
def kostantLin : Module.Dual ℚ M2 →ₗ[ℚ] invariantPolynomials conj :=
  (Module.Dual.eval ℚ M2 1).smulRight ((1 / 2 : ℚ) • trI) +
    (Module.Dual.eval ℚ M2 E).smulRight ((1 / 4 : ℚ) • trI ^ 2 - detI) +
    (Module.Dual.eval ℚ M2 F).smulRight 1

/-- `κ^* : k[𝔤𝔩₂] → k[c]`. -/
def kostantHom : Sym2 →ₐ[ℚ] invariantPolynomials conj := SymmetricAlgebra.lift kostantLin

theorem ev_kostantHom (x : M2) :
    (ev x).comp ((invariantPolynomials conj).val.comp kostantHom) = ev (slice x) := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ => ?_
  simp only [kostantHom, LinearMap.coe_comp, Function.comp_apply, kostantLin, slice]
  simp [trI, detI, smul_eq_mul]
  ring

/-- An element `g ∈ GL₂(ℚ)` with `g x g⁻¹ = κ(χ(x))`, for `x₁₀ ≠ 0`. -/
def sliceConj (x : M2) (hx : x 1 0 ≠ 0) : GL (Fin 2) ℚ :=
  ⟨!![x 1 0, (x 1 1 - x 0 0) / 2; 0, 1], !![(x 1 0)⁻¹, -(x 1 1 - x 0 0) / (2 * x 1 0); 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hx]; field_simp; ring,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hx]; field_simp; ring⟩

theorem conj_sliceConj (x : M2) (hx : x 1 0 ≠ 0) : conj (sliceConj x hx) x = slice x := by
  show (!![x 1 0, (x 1 1 - x 0 0) / 2; 0, 1] : M2) * x *
    !![(x 1 0)⁻¹, -(x 1 1 - x 0 0) / (2 * x 1 0); 0, 1] = slice x
  rw [Matrix.eta_fin_two x]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slice, E, F, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two] <;> field_simp <;> ring

/-- An invariant polynomial takes the same value at `x` and at `κ(χ(x))` when `x₁₀ ≠ 0`. -/
theorem ev_slice_of_mem {f : Sym2} (hf : f ∈ invariantPolynomials conj) (x : M2)
    (hx : x 1 0 ≠ 0) : ev (slice x) f = ev x f := by
  have h := DFunLike.congr_fun (chevalleyPoint_apply_smul conj (sliceConj x hx) x) ⟨f, hf⟩
  rw [conj_sliceConj] at h
  exact h

/-- The section law: `κ^*` is the identity on invariants, i.e. `k[𝔤𝔩₂]^{GL₂} = ℚ[tr, det]`. -/
theorem kostantHom_val (f : invariantPolynomials conj) : kostantHom f.1 = f := by
  refine Subtype.ext (sub_eq_zero.mp (eq_zero_of_ev _ (ev_eq_zero_of_ne _ fun y hy => ?_)))
  have h := DFunLike.congr_fun (ev_kostantHom y) f.1
  simp only [AlgHom.comp_apply, Subalgebra.coe_val] at h
  rw [map_sub, h, ev_slice_of_mem f.2 y hy, sub_self]

/-- -/
def kostantSectionGL2 : KostantSection conj triple_gl2 where
  toAlgHom := kostantHom
  comp_val := AlgHom.ext kostantHom_val
  mem_slice φ hφ := by
    rw [Submodule.mem_dualAnnihilator] at hφ
    have h1 : φ 1 = 0 := hφ 1 (by show ⁅E, (1 : M2)⁆ = 0; rw [Ring.lie_def]; simp)
    have hE : φ E = 0 := hφ E (lie_self E)
    simp [kostantHom, kostantLin, h1, hE, Algebra.algebraMap_eq_smul_one]

/-- `κ` sends `χ(x)` to a point conjugate to `x` when `x₁₀ ≠ 0`; on `!![1, 2; 3, 4]`
(`tr = 5`, `det = -2`) the slice point is `!![5/2, 33/4; 1, 5/2]`. -/
theorem slice_value : slice !![1, 2; 3, 4] = !![5 / 2, 33 / 4; 1, 5 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slice, E, F, Matrix.trace_fin_two, Matrix.det_fin_two] <;> norm_num

section Twisted

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme MonoidalCategory
  CartesianMonoidalCategory MonObj

/-- The base `S = Spec ℚ`. -/
abbrev baseQ : Scheme.{0} := Spec (CommRingCat.of ℚ)

/-- The affine `ℚ`-scheme `Spec A` over `Spec ℚ`. -/
abbrev affOver (A : Type) [CommRing A] [Algebra ℚ A] : Over baseQ :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ A)))

/-- The morphism `Spec B ⟶ Spec A` over `Spec ℚ` of a `ℚ`-algebra map `A → B`. -/
abbrev specHom {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) : affOver B ⟶ affOver A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact f.comp_algebraMap)

/-- `𝔰𝔩₂ = Spec ℚ[a, b, c]`, `x = !![a, b; c, -a]`. -/
abbrev sl2 : Over baseQ := affOver (MvPolynomial (Fin 3) ℚ)
/-- `c = 𝔱/W = Spec ℚ[Y]`. -/
abbrev charSpace : Over baseQ := affOver (Polynomial ℚ)
/-- `𝔱 = Spec ℚ[T]`, `T ↦ diag(T, -T)`. -/
abbrev cartanSl2 : Over baseQ := affOver (Polynomial ℚ)

/-- `χ^* Y = a² + bc`, i.e. `-det`. -/
def chiStar : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
  Polynomial.aeval (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2)

/-- `κ^* : (a, b, c) ↦ (0, Y, 1)`: `κ(s) = !![0, s; 1, 0] ∈ F + 𝔤^E`. -/
def kappaStar : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval ![0, Polynomial.X, 1]

/-- `π^* Y = T²`: `-det diag(T, -T) = T²`. -/
def piStar : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := Polynomial.aeval (Polynomial.X ^ 2)

/-- `κ^* ∘ χ^* = id`: `κ` is a section of `χ`. -/
theorem kappaStar_comp_chiStar : kappaStar.comp chiStar = AlgHom.id ℚ _ := by
  apply Polynomial.algHom_ext
  simp [kappaStar, chiStar]

/-- The Chevalley morphism `χ : 𝔰𝔩₂ → c`. -/
def chiSl2 : sl2 ⟶ charSpace := specHom chiStar
/-- The Kostant section `κ : c → 𝔰𝔩₂`. -/
def kappaSl2 : charSpace ⟶ sl2 := specHom kappaStar
/-- `π : 𝔱 → c = 𝔱/W`. -/
def piSl2 : cartanSl2 ⟶ charSpace := specHom piStar

/-- `Out(SL₂) = 1`, the trivial group scheme over `Spec ℚ`. -/
abbrev outSl2 : Over baseQ := 𝟙_ (Over baseQ)

/-- The action of `Out(SL₂) = 1` (trivial, as every action of the trivial group). -/
@[instance_reducible]
def outModObj (X : Over baseQ) : ModObj outSl2 X where
  smul := snd _ _
  one_smul := by
    change η ▷ X ≫ snd _ _ = (λ_ X).hom
    rw [whiskerRight_snd, leftUnitor_hom]
  mul_smul := by
    change μ ▷ X ≫ snd _ _ = (α_ outSl2 outSl2 X).hom ≫ outSl2 ◁ snd _ _ ≫ snd _ _
    rw [whiskerRight_snd, whiskerLeft_snd, associator_hom_snd_snd]

attribute [local instance] RightActObj.regular outModObj

theorem isTorsor_regular (G : Over baseQ) [GrpObj G] : IsTorsor G G where
  isIso_shear := by
    refine ⟨⟨lift (fst G G) ((fst G G)⁻¹ * snd G G), ?_, ?_⟩⟩
    · change lift (fst G G) μ ≫ _ = _
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [MonObj.comp_mul, GrpObj.comp_inv, MonObj.mul_eq_mul]
    · change _ ≫ lift (fst G G) μ = _
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [MonObj.comp_mul, MonObj.mul_eq_mul]
  generate_mem_fpqcTopology := by
    have : IsSplitEpi G.hom := IsSplitEpi.mk' ⟨η[G].left, Over.w η[G]⟩
    rw [Sieve.generate_of_singleton_isSplitEpi]
    exact fpqcTopology.top_mem baseQ

attribute [local instance] isTorsor_regular

/-- `[s, x] ↦ x`: the contracted product `ρ ×^{Out} X` for the trivial torsor of the trivial
group. -/
def outPi (X : Over baseQ) : contractedProductPresheaf outSl2 outSl2 X ⟶ yoneda.obj X where
  app U := TypeCat.ofHom (Quot.lift (fun p => p.2) (by
    rintro p q ⟨g, -, h₂⟩
    rw [Hom.smul_def] at h₂
    exact h₂.trans (lift_snd _ _)))
  naturality U V f := by
    ext ⟨x⟩
    rfl

theorem outPi_injective (X : Over baseQ) (U : (Over baseQ)ᵒᵖ) :
    Function.Injective ((outPi X).app U) := by
  rintro ⟨s, x⟩ ⟨s', x'⟩ h
  change x = x' at h
  subst h
  refine Quot.sound ⟨toUnit _, toUnit_unique _ _, ?_⟩
  change x = toUnit _ • x
  rw [Hom.smul_def]
  exact (lift_snd _ _).symm

theorem outPi_surjective (X : Over baseQ) (U : (Over baseQ)ᵒᵖ) :
    Function.Surjective ((outPi X).app U) :=
  fun y => ⟨Quot.mk _ (toUnit _, y), rfl⟩

/-- The contracted product `ρ ∧^{Out} X = X` for the trivial `Out(SL₂)`-torsor. -/
def outContracted (X : Over baseQ) : ContractedProduct outSl2 outSl2 X where
  obj := X
  π := outPi X
  isLocallyInjective := Presheaf.isLocallyInjective_of_injective _ _ (outPi_injective X)
  isLocallySurjective := Presheaf.isLocallySurjective_of_surjective _ _ (outPi_surjective X)

/-- The twisted characteristic-polynomial space, Chevalley morphism, Kostant section and Weyl
quotient of `SL₂` over `ℚ` for its `Out(SL₂)`-torsor `ρ_G`: `SL₂` is split of type `A₁`, `Out = 1`,
`ρ_G` is trivial and `c̄ = ρ_G ∧^{Out} c = c = Spec ℚ[Y]`, `χ̄ = χ` (`Y ↦ a² + bc`), `ε̄ = κ`
(`s ↦ !![0, s; 1, 0]`), `π̄ = π` (`Y ↦ T²`). Standard model: for split `G` (trivial `ρ_G`) the
twisted objects are the untwisted ones (ngo-lemme-fondamental §1.3.3, pdf p. 11). -/
def twistedChevalleySl2 :
    TwistedChevalley outSl2 outSl2 (𝔤 := sl2) (c := charSpace) (𝔱 := cartanSl2)
      chiSl2 kappaSl2 piSl2 where
  lie := outContracted sl2
  char := outContracted charSpace
  cartan := outContracted cartanSl2
  chevalley := chiSl2
  kostant := kappaSl2
  weylQuotient := piSl2
  mk_chevalley _ _ := rfl
  mk_kostant _ _ := rfl
  mk_weylQuotient _ _ := rfl

/-- `κ` is a section of `χ` (`χ(κ(s)) = -det !![0, s; 1, 0] = s`), so the twisted `ε̄` is
a section of the twisted `χ̄`. -/
theorem kappaSl2_comp_chiSl2 : kappaSl2 ≫ chiSl2 = 𝟙 charSpace := by
  ext1
  rw [Over.comp_left, Over.id_left]
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show kappaStar.toRingHom.comp chiStar.toRingHom = RingHom.id _ from
      congrArg AlgHom.toRingHom kappaStar_comp_chiStar]
  exact Spec.map_id _

end Twisted

end NT.Witnesses.AlgebraicGeometry.Group.Reductive.AdjointQuotient
