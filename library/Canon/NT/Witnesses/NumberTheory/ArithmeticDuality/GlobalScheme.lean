import Canon.NumberTheory.ArithmeticDuality.GlobalScheme
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

universe u

open CategoryTheory Limits ZeroObject

noncomputable section

namespace NT.Witnesses.NumberTheory.ArithmeticDuality.GlobalScheme

section Lattice

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- `ℤ_ℓ^×` acting on `ℚ_ℓ` by multiplication (the shape of the cyclotomic character). -/
def unitsRep : Representation ℚ_[ℓ] ℤ_[ℓ]ˣ ℚ_[ℓ] where
  toFun g := LinearMap.lsmul ℚ_[ℓ] ℚ_[ℓ] ((g : ℤ_[ℓ]) : ℚ_[ℓ])
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

/-- `ℤ_ℓ ⊂ ℚ_ℓ` is a lattice stable under `ℤ_ℓ^×`: the integral model `ℤ_ℓ(χ)` of the
one-dimensional representation `ℚ_ℓ(χ)`. -/
def padicIntStableLattice : (unitsRep ℓ).StableLattice where
  carrier := Submodule.span ℤ_[ℓ] {1}
  isLattice := ⟨Submodule.fg_span_singleton _, by
    rw [Submodule.span_span_of_tower, Submodule.span_singleton_eq_top_iff]
    exact fun v => ⟨v, by simp⟩⟩
  mapsTo g x hx := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    refine Submodule.mem_span_singleton.2 ⟨(g : ℤ_[ℓ]) * a, ?_⟩
    simp [unitsRep, Algebra.smul_def, mul_comm]

/-- The model at `ℓ = 2`: `ℤ₂ ⊂ ℚ₂` under `ℤ₂^×`. -/
def padicIntStableLatticeTwo : (unitsRep 2).StableLattice :=
  padicIntStableLattice 2

end Lattice

/-- `𝔽_p[[t]]` is a complete discrete valuation ring of characteristic `p` with finite residue
field `𝔽_p` (Milne's §III.7 setting; every such ring is `k[[t]]` by Cohen). -/
theorem completeOfCharP_powerSeries (p : ℕ) [Fact p.Prime] :
    IsDiscreteValuationRing.CompleteOfCharP (PowerSeries (ZMod p)) p where
  charP := charP_of_injective_algebraMap (algebraMap (ZMod p) (PowerSeries (ZMod p))).injective p
  ne_zero := (Fact.out : p.Prime).ne_zero
  finite_residueField := Finite.of_equiv _ PowerSeries.residueFieldOfPowerSeries.symm.toEquiv
  complete := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance

/-- `𝔽_2[[t]]`. -/
theorem completeOfCharP_powerSeries_two :
    IsDiscreteValuationRing.CompleteOfCharP (PowerSeries (ZMod 2)) 2 :=
  completeOfCharP_powerSeries 2

section SpectralSequence

variable {C : Type*} [Category C] [Abelian C]

/-- The page with objects `X` and all differentials zero. -/
def collapsedPage (X : ℤ × ℤ → C) (r : ℤ) :
    HomologicalComplex C (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) where
  X := X
  d _ _ := 0

/-- The spectral sequence with page `X` for every `r ≥ 2` and all differentials zero. -/
def collapsed (X : ℤ × ℤ → C) : CohomologicalSpectralSequence C 2 where
  page r _ := collapsedPage X r
  iso r _ pq _ _ := ((collapsedPage X r).isoHomologyπ _ pq rfl rfl).symm ≪≫
    (collapsedPage X r).iCyclesIso pq _ rfl rfl

/-- A spectral sequence on the row `q = 0` abuts to its row: `F^p L^n = L^n` for `p ≤ n`, `0`
otherwise, and `L^n ≅ E₂^{n,0}`. -/
def rowAbutment (X : ℤ × ℤ → C) (hX : ∀ pq : ℤ × ℤ, (pq.1 < 0 ∨ pq.2 < 0) → IsZero (X pq))
    (hrow : ∀ p q : ℕ, 0 < q → IsZero (X (p, q))) (L : ℕ → C) (e : ∀ n : ℕ, L n ≅ X (n, 0)) :
    (collapsed X).Abutment L where
  isFirstQuadrant _ _ pq h := hX pq h
  filtration n p := if p ≤ n then ⊤ else ⊥
  filtration_zero n := if_pos (Nat.zero_le n)
  filtration_antitone n p p' h := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  filtration_succ n := if_neg (by omega)
  iso p q := match q with
    | 0 => by
      have h0 : (if p ≤ p + 0 then ⊤ else ⊥ : Subobject (L (p + 0))) = ⊤ := if_pos (by omega)
      have hz : IsZero ((if p + 1 ≤ p + 0 then ⊤ else ⊥ : Subobject (L (p + 0))) : C) := by
        rw [if_neg (by omega)]
        exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
      exact cokernelIsoOfEq (hz.eq_of_src _ 0) ≪≫ cokernelZeroIsoTarget ≪≫
        Subobject.isoOfEq _ _ h0 ≪≫ Subobject.isoOfEqMk ⊤ (𝟙 _) (Subobject.top_eq_id _) ≪≫ e p
    | q + 1 => by
      have h1 : (if p + 1 ≤ p + (q + 1) then ⊤ else ⊥ : Subobject (L (p + (q + 1)))) =
          (if p ≤ p + (q + 1) then ⊤ else ⊥ : Subobject (L (p + (q + 1)))) := by
        rw [if_pos (by omega), if_pos (by omega)]
      have : IsSplitEpi (Subobject.ofLE _ _ h1.le) := IsSplitEpi.mk'
        ⟨Subobject.ofLE _ _ h1.ge, by rw [Subobject.ofLE_comp_ofLE, Subobject.ofLE_refl]⟩
      exact (isZero_cokernel_of_epi _).iso (hrow p (q + 1) q.succ_pos)

end SpectralSequence

/-- `E₂^{p,q} = H^p(C₂, H^q(1, 𝔽₂))`: `𝔽₂` on the row `q = 0`, `p ≥ 0`, and `0` elsewhere. -/
def hochschildSerrePage (pq : ℤ × ℤ) : AddCommGrpCat.{0} :=
  if pq.2 = 0 ∧ 0 ≤ pq.1 then AddCommGrpCat.of (ZMod 2) else 0

lemma isZero_hochschildSerrePage (pq : ℤ × ℤ) (h : ¬ (pq.2 = 0 ∧ 0 ≤ pq.1)) :
    IsZero (hochschildSerrePage pq) := by
  rw [hochschildSerrePage, if_neg h]
  exact isZero_zero _

/-- The Hochschild–Serre spectral sequence `H^p(C₂, H^q(1, 𝔽₂)) ⇒ H^{p+q}(C₂, 𝔽₂)`: the row
`q = 0` is `𝔽₂`, it collapses at `E₂`, and `L^n = 𝔽₂` for every `n`. -/
def hochschildSerreAbutment :
    (collapsed hochschildSerrePage).Abutment fun _ => AddCommGrpCat.of (ZMod 2) :=
  rowAbutment hochschildSerrePage
    (fun pq h => isZero_hochschildSerrePage pq (by omega))
    (fun p q hq => isZero_hochschildSerrePage _ (by simp; omega))
    _ (fun n => eqToIso (by simp [hochschildSerrePage]))

section PoincareDuality

variable (p : ℕ) [Fact p.Prime]

/-- `H̃_k` of a contractible space of complex dimension `1` (the upper half plane) over the
Iwasawa algebra `Λ = ℤ_p` of the trivial group: `H̃_0 = Λ`, `H̃_k = 0` for `k > 0`. -/
def contractibleHomology : ℕ → ModuleCat.{0} ℤ_[p]
  | 0 => ModuleCat.of ℤ_[p] ℤ_[p]
  | _ + 1 => ModuleCat.of ℤ_[p] PUnit

/-- `H̃^BM_n` of the same space: `Λ` in degree `2 = 2d`, `0` elsewhere. -/
def contractibleBorelMoore (n : ℤ) : AddCommGrpCat.{0} :=
  if n = 2 then AddCommGrpCat.of ℤ_[p] else AddCommGrpCat.of PUnit

/-- `E₂^{j,k} = Ext^j_Λ(H̃_k, Λ)` on the first quadrant, `0` off it. -/
def poincarePage (jk : ℤ × ℤ) : AddCommGrpCat.{0} :=
  if 0 ≤ jk.1 ∧ 0 ≤ jk.2 then
    AddCommGrpCat.of (Abelian.Ext (contractibleHomology p jk.2.toNat)
      (ModuleCat.of ℤ_[p] ℤ_[p]) jk.1.toNat)
  else AddCommGrpCat.of PUnit

lemma poincarePage_natCast (j k : ℕ) : poincarePage p (j, k) =
    AddCommGrpCat.of (Abelian.Ext (contractibleHomology p k) (ModuleCat.of ℤ_[p] ℤ_[p]) j) := by
  simp [poincarePage]

lemma poincarePage_row (j : ℕ) : poincarePage p (j, 0) =
    AddCommGrpCat.of (Abelian.Ext (contractibleHomology p 0) (ModuleCat.of ℤ_[p] ℤ_[p]) j) :=
  poincarePage_natCast p j 0

lemma isZero_ext_contractibleHomology (j k : ℕ) (hjk : 0 < j ∨ 0 < k) :
    IsZero (AddCommGrpCat.of
      (Abelian.Ext (contractibleHomology p k) (ModuleCat.of ℤ_[p] ℤ_[p]) j)) := by
  have : Subsingleton (Abelian.Ext (contractibleHomology p k) (ModuleCat.of ℤ_[p] ℤ_[p]) j) := by
    rcases k with _ | k
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have : Projective (ModuleCat.of ℤ_[p] ℤ_[p]) :=
        ModuleCat.projective_of_categoryTheory_projective _
      exact Abelian.Ext.subsingleton_of_projective (ModuleCat.of ℤ_[p] ℤ_[p]) _ j
    · have hz : IsZero (contractibleHomology p (k + 1)) :=
        ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ_[p] PUnit)
      rcases j with _ | j
      · exact Abelian.Ext.homEquiv₀.subsingleton_congr.2 ⟨fun f g => hz.eq_of_src f g⟩
      · have : Projective (contractibleHomology p (k + 1)) := hz.projective
        exact Abelian.Ext.subsingleton_of_projective _ _ j
  exact @AddCommGrpCat.isZero_of_subsingleton _ this

/-- `Ext⁰_Λ(Λ, Λ) = Hom_Λ(Λ, Λ) ≅ Λ`. -/
def extZeroSelf : Abelian.Ext (ModuleCat.of ℤ_[p] ℤ_[p]) (ModuleCat.of ℤ_[p] ℤ_[p]) 0 ≃+ ℤ_[p] :=
  Abelian.Ext.addEquiv₀.trans (ModuleCat.homAddEquiv.trans
    (LinearMap.ringLmapEquivSelf ℤ_[p] ℤ_[p] ℤ_[p]).toAddEquiv)

lemma contractibleBorelMoore_two :
    contractibleBorelMoore p (2 * ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = AddCommGrpCat.of ℤ_[p] := by
  simp [contractibleBorelMoore]

/-- `H̃^BM_{2-n} ≅ Ext^n_Λ(H̃_0, Λ)`: both are `Λ` for `n = 0` and `0` otherwise. -/
def borelMooreIso : ∀ n : ℕ,
    contractibleBorelMoore p (2 * (1 : ℕ) - n) ≅ poincarePage p (n, 0)
  | 0 => eqToIso (contractibleBorelMoore_two p) ≪≫ (extZeroSelf p).toAddCommGrpIso.symm ≪≫
      eqToIso (poincarePage_row p 0).symm
  | n + 1 => IsZero.iso (by
        rw [contractibleBorelMoore, if_neg (by omega)]
        exact AddCommGrpCat.isZero_of_subsingleton _)
      (by rw [poincarePage_row]; exact isZero_ext_contractibleHomology p _ _ (by omega))

/-- The Poincaré duality spectral sequence `E₂^{j,k} = Ext^j_Λ(H̃_k, Λ) ⇒ H̃^BM_{2d-j-k}` of a
contractible space of complex dimension `d = 1` (the upper half plane, the symmetric space of
`SL₂(ℝ)`), over the Iwasawa algebra `Λ = ℤ_p` of the trivial group: `E₂ = Λ` at `(0, 0)`,
abutting to `H̃^BM_2 = Λ`. -/
def contractiblePoincareDuality :
    PoincareDualitySpectralSequence ℤ_[p] 1 (contractibleHomology p)
      (contractibleBorelMoore p) where
  E := collapsed (poincarePage p)
  e₂Iso j k := eqToIso (poincarePage_natCast p j k)
  abutment := rowAbutment (poincarePage p)
    (fun jk h => by
      rw [poincarePage, if_neg (by omega)]
      exact AddCommGrpCat.isZero_of_subsingleton _)
    (fun j k hk => by
      rw [poincarePage_natCast]
      exact isZero_ext_contractibleHomology p j k (Or.inr hk))
    _ (borelMooreIso p)

/-- The model at `p = 2`. -/
def contractiblePoincareDualityTwo :
    PoincareDualitySpectralSequence ℤ_[2] 1 (contractibleHomology 2)
      (contractibleBorelMoore 2) :=
  contractiblePoincareDuality 2

end PoincareDuality

namespace ProjectiveLine

open AlgebraicGeometry MvPolynomial HomogeneousLocalization

variable (F : Type u) [Field F]

/-- `F[t]` presented over `F` by one variable and no relations. -/
def polynomialSubmersivePresentation :
    Algebra.SubmersivePresentation F (MvPolynomial Unit F) Unit PEmpty.{1} where
  toGenerators := Algebra.Generators.mvPolynomial F Unit
  relation := PEmpty.elim
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_mvPolynomial, Set.range_eq_empty, Ideal.span_empty]
  map := PEmpty.elim
  map_inj a := a.elim
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
      map_one]
    exact isUnit_one

/-- `F → F[t]` is standard smooth of relative dimension one. -/
theorem isStandardSmoothOfRelativeDimension_polynomial :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap F (MvPolynomial Unit F)) := by
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact (polynomialSubmersivePresentation F).isStandardSmoothOfRelativeDimension
    (by simp [Algebra.Presentation.dimension])

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of `F[X₀, X₁]` by total degree. -/
abbrev grading : ℕ → Submodule F (MvPolynomial (Fin 2) F) := homogeneousSubmodule (Fin 2) F

lemma X_mem (i : Fin 2) : (X i : MvPolynomial (Fin 2) F) ∈ grading F 1 :=
  isHomogeneous_X F i

lemma algebraMap_gradeZero_bijective :
    Function.Bijective (algebraMap F (grading F 0)) := by
  refine ⟨fun a b h => C_injective (Fin 2) F (congrArg Subtype.val h), fun p => ?_⟩
  have hp : (p : MvPolynomial (Fin 2) F) ∈ (1 : Submodule F (MvPolynomial (Fin 2) F)) := by
    rw [← homogeneousSubmodule_zero]; exact p.2
  obtain ⟨c, hc⟩ := Submodule.mem_one.1 hp
  exact ⟨c, Subtype.ext hc⟩

lemma adjoin_X : Algebra.adjoin (grading F 0)
    (Set.range (X : Fin 2 → MvPolynomial (Fin 2) F)) = ⊤ := by
  refine eq_top_iff.2 fun p hp' => ?_
  clear hp'
  have hp : p ∈ Algebra.adjoin F (Set.range (X : Fin 2 → MvPolynomial (Fin 2) F)) := by
    rw [adjoin_range_X]; trivial
  induction hp using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap c => exact Subalgebra.algebraMap_mem _ (algebraMap F (grading F 0) c)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- `F ≅ 𝒜₀`, the constants of `F[X₀, X₁]`. -/
def gradeZeroEquiv : F ≃+* grading F 0 :=
  RingEquiv.ofBijective _ (algebraMap_gradeZero_bijective F)

variable {F}

/-- The coordinate `X_{i+1}/X_i` on the chart `D₊(X_i)` of `ℙ¹`. -/
def chartCoord (i : Fin 2) : Away (grading F) (X i) :=
  Away.mk (grading F) (X_mem F i) 1 (X (i + 1)) (by simpa using X_mem F (i + 1))

/-- The constants `F → (F[X₀, X₁]_{X_i})₀`. -/
def chartConst (i : Fin 2) : F →+* Away (grading F) (X i) :=
  (fromZeroRingHom (grading F) _).comp (algebraMap F (grading F 0))

/-- `F[t] → (F[X₀, X₁]_{X_i})₀`, `t ↦ X_{i+1}/X_i`. -/
def chartInv (i : Fin 2) : MvPolynomial Unit F →+* Away (grading F) (X i) :=
  eval₂Hom (chartConst i) fun _ => chartCoord i

/-- Dehomogenisation `F[X₀, X₁] → F[t]`, `X_i ↦ 1`, `X_{i+1} ↦ t`. -/
def dehom (i : Fin 2) : MvPolynomial (Fin 2) F →+* MvPolynomial Unit F :=
  (aeval (R := F) fun k : Fin 2 => if k = i then 1 else X ()).toRingHom

/-- `(F[X₀, X₁]_{X_i})₀ → F[t]`, induced by dehomogenisation. -/
def chartFwd (i : Fin 2) : Away (grading F) (X i) →+* MvPolynomial Unit F :=
  (IsLocalization.Away.lift (S := Localization.Away (X i : MvPolynomial (Fin 2) F)) (X i)
    (g := dehom i) (by simp [dehom])).comp
    (algebraMap (Away (grading F) (X i)) (Localization.Away (X i)))

lemma chartFwd_chartInv (i : Fin 2) (p : MvPolynomial Unit F) : chartFwd i (chartInv i p) = p := by
  suffices h : (chartFwd i).comp (chartInv i) = RingHom.id _ from RingHom.congr_fun h p
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun _ => ?_)
  · simp only [chartFwd, chartInv, chartConst, RingHom.comp_apply, eval₂Hom_C]
    change IsLocalization.Away.lift _ _ (Localization.mk _ 1) = _
    rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift, IsLocalization.lift_eq]
    simp [dehom]
  · simp only [chartFwd, chartInv, chartCoord, RingHom.comp_apply, eval₂Hom_X']
    change IsLocalization.Away.lift _ _ (Localization.mk _ _) = _
    rw [Localization.mk_eq_mk'_apply, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    fin_cases i <;> simp [dehom]

lemma chartInv_surjective (i : Fin 2) : Function.Surjective (chartInv (F := F) i) := by
  let S : Subalgebra (grading F 0) (Away (grading F) (X i)) :=
    { (chartInv i).range with
      algebraMap_mem' := fun r => by
        obtain ⟨c, rfl⟩ := (algebraMap_gradeZero_bijective F).2 r
        exact ⟨C c, by simp [chartInv, chartConst]; rfl⟩ }
  have htop := Away.adjoin_mk_prod_pow_eq_top (X_mem F i) (Fin 2) X (adjoin_X F) (fun _ => 1)
    (fun k => X_mem F k)
  have hle : (⊤ : Subalgebra (grading F 0) (Away (grading F) (X i))) ≤ S := by
    rw [← htop, Algebra.adjoin_le_iff]
    rintro _ ⟨a, ai, hai, -, rfl⟩
    refine ⟨X () ^ ai (i + 1), ?_⟩
    ext
    simp only [smul_eq_mul, mul_one, Fin.sum_univ_two] at hai
    subst hai
    simp [chartInv, chartCoord, Localization.mk_pow]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    fin_cases i <;> simp <;> ring
  intro x
  exact hle (Algebra.mem_top (x := x))

lemma chartInv_bijective (i : Fin 2) : Function.Bijective (chartInv (F := F) i) :=
  ⟨Function.LeftInverse.injective (chartFwd_chartInv i), chartInv_surjective i⟩

/-- The chart `F[t] ≅ (F[X₀, X₁]_{X_i})₀`. -/
def chartEquiv (i : Fin 2) : MvPolynomial Unit F ≃+* Away (grading F) (X i) :=
  RingEquiv.ofBijective _ (chartInv_bijective i)

lemma isStandardSmoothOfRelativeDimension_chartConst (i : Fin 2) :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (chartConst (F := F) i) := by
  have h : chartConst (F := F) i = (chartEquiv (F := F) i).toRingHom.comp (algebraMap F _) := by
    ext c
    simp [chartEquiv, chartInv]
  have := (RingHom.IsStandardSmoothOfRelativeDimension.equiv (chartEquiv (F := F) i)).comp
    (isStandardSmoothOfRelativeDimension_polynomial F)
  rw [zero_add] at this
  rwa [h]

variable (F)

/-- The projective line `ℙ¹_F = Proj F[X₀, X₁]`. -/
abbrev projectiveLine : Scheme.{u} := Proj (grading F)

/-- The structure morphism `ℙ¹_F → Spec F`. -/
def projectiveLineHom : projectiveLine F ⟶ Spec (CommRingCat.of F) :=
  Proj.toSpecZero (grading F) ≫ Spec.map (gradeZeroEquiv F).toCommRingCatIso.hom

instance : Algebra.FiniteType (grading F 0) (MvPolynomial (Fin 2) F) :=
  by classical exact ⟨⟨Finset.univ.image X, by simp [adjoin_X]⟩⟩

instance : IsProper (projectiveLineHom F) := by
  unfold projectiveLineHom
  infer_instance

lemma basicOpen_ι (i : Fin 2) : (Proj.basicOpen (grading F) (X i)).ι =
    (Proj.basicOpenIsoSpec _ _ (X_mem F i) one_pos).hom ≫
      Proj.awayι _ _ (X_mem F i) one_pos := by
  rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]

lemma iSup_basicOpen : ⨆ i : Fin 2, Proj.basicOpen (grading F) (X i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, X_mem F i⟩) (adjoin_X F)

instance : SmoothOfRelativeDimension 1 (projectiveLineHom F) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) _
    (iSup_basicOpen F) fun i => ?_
  rw [basicOpen_ι, Category.assoc, projectiveLineHom, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{u} 1) ?_ _
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (isStandardSmoothOfRelativeDimension_chartConst i)

/-- The generic point of `ℙ¹_F`: the zero ideal of `F[X₀, X₁]`. -/
def genericPt : ProjectiveSpectrum (grading F) where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le h := by
    have hX : (X 0 : MvPolynomial (Fin 2) F) ∈ HomogeneousIdeal.irrelevant (grading F) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (X_mem F 0) one_ne_zero]
    have := h hX
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at this
    exact X_ne_zero _ this

instance (i : Fin 2) : IsDomain (Away (grading F) (X i)) :=
  Function.Injective.isDomain (chartEquiv (F := F) i).symm (chartEquiv i).symm.injective

lemma genericPt_mem (i : Fin 2) :
    (genericPt F : projectiveLine F) ∈ Proj.basicOpen (grading F) (X i) := by
  show X i ∉ (genericPt F).asHomogeneousIdeal
  intro h
  change X i ∈ (⊥ : HomogeneousIdeal (grading F)).toIdeal at h
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h
  exact X_ne_zero _ h

instance : IrreducibleSpace (projectiveLine F) := by
  have h : closure ({genericPt F} : Set (projectiveLine F)) = Set.univ :=
    Set.eq_univ_of_forall fun y => (ProjectiveSpectrum.le_iff_mem_closure (grading F) (genericPt F)
      (show ProjectiveSpectrum (grading F) from y)).1
        (show (⊥ : HomogeneousIdeal (grading F)) ≤ _ from bot_le)
  exact { isPreirreducible_univ := h ▸ isIrreducible_singleton.closure.isPreirreducible
          toNonempty := ⟨genericPt F⟩ }

instance : IsReduced (projectiveLine F) := by
  let 𝒰 := (projectiveLine F).openCoverOfIsOpenCover _ (iSup_basicOpen F)
  have h : ∀ i : 𝒰.I₀, IsReduced (𝒰.X i) := fun (i : Fin 2) =>
    let e := Proj.basicOpenIsoSpec (grading F) (X i) (X_mem F i) one_pos
    @isReduced_of_isOpenImmersion _ _ e.hom (IsOpenImmersion.of_isIso e.hom) _
  exact @IsReduced.of_openCover _ 𝒰 h

instance : IsIntegral (projectiveLine F) := isIntegral_of_irreducibleSpace_of_isReduced _

/-- The chart `D₊(X₀) ≅ 𝔸¹`. -/
abbrev chart : (projectiveLine F).Opens := Proj.basicOpen (grading F) (X 0)

lemma isAffineOpen_chart : IsAffineOpen (chart F) :=
  Proj.isAffineOpen_basicOpen _ _ (X_mem F 0) one_pos

instance : Nonempty (chart F) := ⟨⟨genericPt F, genericPt_mem F 0⟩⟩

lemma genericPoint_mem_chart : genericPoint (projectiveLine F) ∈ chart F :=
  ((genericPoint_spec _).mem_open_set_iff (chart F).isOpen).2
    ⟨genericPt F, trivial, genericPt_mem F 0⟩

lemma fromSpec_projectiveLineHom : (isAffineOpen_chart F).fromSpec ≫ projectiveLineHom F =
    Spec.map (CommRingCat.ofHom (chartConst 0) ≫ Proj.awayToSection (grading F) (X 0)) := by
  rw [← IsAffineOpen.isoSpec_inv_ι, basicOpen_ι, Category.assoc, Category.assoc,
    projectiveLineHom, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, Proj.basicOpenIsoSpec_hom,
    Proj.basicOpenToSpec, ← IsAffineOpen.isoSpec_hom (isAffineOpen_chart F), Category.assoc,
    Iso.inv_hom_id_assoc, ← Spec.map_comp]
  rfl

/-- The constants `F → k(ℙ¹)`: `F → Γ(D₊(X₀)) → k(ℙ¹)`. -/
def functionFieldHom : F →+* (projectiveLine F).functionField :=
  ((projectiveLine F).germToFunctionField (chart F)).hom.comp
    ((Proj.awayToSection (grading F) (X 0)).hom.comp (chartConst 0))

instance : Algebra F (projectiveLine F).functionField := (functionFieldHom F).toAlgebra

lemma over_k_eq : Spec.map (Iso.refl (projectiveLine F).functionField).hom ≫
    (projectiveLine F).fromSpecStalk (genericPoint (projectiveLine F)) ≫ projectiveLineHom F =
    Spec.map (CommRingCat.ofHom (algebraMap F (projectiveLine F).functionField)) := by
  rw [Iso.refl_hom, Spec.map_id, Category.id_comp,
    ← (isAffineOpen_chart F).fromSpecStalk_eq_fromSpecStalk (genericPoint_mem_chart F),
    IsAffineOpen.fromSpecStalk, Category.assoc, fromSpec_projectiveLineHom, ← Spec.map_comp]
  rfl

/-- `F[t] ≅ Γ(D₊(X₀), 𝒪)`. -/
def chartRingEquiv : Polynomial F ≃+* Γ(projectiveLine F, chart F) :=
  ((MvPolynomial.uniqueAlgEquiv F Unit).symm.toRingEquiv.trans (chartEquiv 0)).trans
    (Proj.basicOpenIsoAway (grading F) (X 0) (X_mem F 0) one_pos).commRingCatIsoToRingEquiv

lemma chartRingEquiv_C (c : F) : chartRingEquiv F (Polynomial.C c) =
    (Proj.awayToSection (grading F) (X 0)).hom (chartConst 0 c) := by
  have h1 : (MvPolynomial.uniqueAlgEquiv F Unit).symm (Polynomial.C c) = MvPolynomial.C c := by
    rw [Polynomial.C_eq_algebraMap, AlgEquiv.commutes]
    rfl
  show (Proj.basicOpenIsoAway _ _ (X_mem F 0) one_pos).hom.hom
    (chartInv 0 ((MvPolynomial.uniqueAlgEquiv F Unit).symm (Polynomial.C c))) = _
  rw [h1, chartInv, eval₂Hom_C, Proj.basicOpenIsoAway_hom]

lemma algebraMap_eq : algebraMap F (projectiveLine F).functionField =
    ((algebraMap Γ(projectiveLine F, chart F) (projectiveLine F).functionField).comp
      (chartRingEquiv F).toRingHom).comp Polynomial.C := by
  ext c
  show ((projectiveLine F).germToFunctionField (chart F)).hom
      ((Proj.awayToSection (grading F) (X 0)).hom (chartConst 0 c)) =
    ((projectiveLine F).germToFunctionField (chart F)).hom (chartRingEquiv F (Polynomial.C c))
  rw [chartRingEquiv_C]

/-- `F` is algebraically closed in `k(ℙ¹) = F(t)`. -/
theorem constants (x : (projectiveLine F).functionField) (hx : _root_.IsIntegral F x) :
    x ∈ Set.range (algebraMap F (projectiveLine F).functionField) := by
  let Γ₀ := Γ(projectiveLine F, chart F)
  let τ := chartRingEquiv F
  have : UniqueFactorizationMonoid Γ₀ := τ.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have : IsFractionRing Γ₀ (projectiveLine F).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ _ (isAffineOpen_chart F)
  obtain ⟨g, hg, hgx⟩ := hx
  have hxΓ : _root_.IsIntegral Γ₀ x := by
    refine ⟨g.map (τ.toRingHom.comp Polynomial.C), hg.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, ← algebraMap_eq]
    exact hgx
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hxΓ
  obtain ⟨f, rfl⟩ := τ.surjective a
  have h0 : g.comp f = 0 := by
    apply τ.injective
    apply IsFractionRing.injective Γ₀ (projectiveLine F).functionField
    rw [map_zero, map_zero, ← hgx, algebraMap_eq]
    exact (Polynomial.hom_eval₂ g Polynomial.C
      ((algebraMap Γ₀ (projectiveLine F).functionField).comp τ.toRingHom) f)
  have hf : f.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_zero] at h
    rcases mul_eq_zero.1 h with h | h
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hg h, Polynomial.one_comp] at h0
      exact absurd h0 one_ne_zero
    · exact h
  refine ⟨f.coeff 0, ?_⟩
  rw [algebraMap_eq, RingHom.comp_apply, RingHom.comp_apply,
    ← Polynomial.eq_C_of_natDegree_eq_zero hf]
  rfl

/-- `ℙ¹_F` is the smooth complete model of its function field `F(t)`. -/
def smoothCompleteModel : SmoothCompleteModel F (projectiveLine F).functionField where
  X := projectiveLine F
  toSpec := projectiveLineHom F
  isProper := inferInstance
  smooth := inferInstance
  functionFieldIso := Iso.refl _
  over_k := over_k_eq F
  constants := constants F

end ProjectiveLine

/-- The smooth complete model of the rational function field `𝔽₂(t)` (the function field of
`ℙ¹_{𝔽₂}`) with field of constants `𝔽₂`: the projective line `ℙ¹_{𝔽₂} = Proj 𝔽₂[X₀, X₁]`. -/
def projectiveLineModelTwo :
    AlgebraicGeometry.SmoothCompleteModel (ZMod 2)
      (ProjectiveLine.projectiveLine (ZMod 2)).functionField :=
  ProjectiveLine.smoothCompleteModel (ZMod 2)

end NT.Witnesses.NumberTheory.ArithmeticDuality.GlobalScheme
