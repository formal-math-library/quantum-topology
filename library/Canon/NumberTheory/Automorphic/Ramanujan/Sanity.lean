import Canon.NumberTheory.Automorphic.Ramanujan

noncomputable section

open scoped InnerProductSpace
open MvPolynomial HilbertUnitaryRep Matrix.GeneralLinearGroup

namespace Ramanujan.Sanity

/-- `ℂˣ` acting on `ℂ` by multiplication. -/
def scalarRep : Representation ℂ ℂˣ ℂ where
  toFun t := (t : ℂ) • 1
  map_one' := by simp
  map_mul' a b := by ext; simp [mul_comm]

/-- The trivial unitary representation of `G` on the Hilbert space `E`. -/
abbrev trivialRep (G E : Type) [Group G] [TopologicalSpace G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : HilbertUnitaryRep G where
  H := E
  ρ := 1
  continuous_apply x := by simpa using (continuous_const : Continuous fun _ : G => x)

/-- `U(1)`, the unitary operators of `ℂ`. -/
abbrev U1 : Type := unitary (ℂ →L[ℂ] ℂ)

/-- The tautological representation of `U(1)` on `ℂ`. -/
abbrev tautRep : HilbertUnitaryRep U1 where
  H := ℂ
  ρ := MonoidHom.id _
  continuous_apply x := by
    show Continuous fun g : U1 => (g : ℂ →L[ℂ] ℂ) x
    exact continuous_subtype_val.clm_apply continuous_const

/-- The Hilbert space `ℂ² = EuclideanSpace ℂ (Fin 2)`. -/
abbrev E2 : Type := EuclideanSpace ℂ (Fin 2)

/-- `U(2)`, the unitary operators of `ℂ²`. -/
abbrev U2 : Type := unitary (E2 →L[ℂ] E2)

/-- The tautological representation of `U(2)` on `ℂ²`. -/
abbrev tautRepU2 : HilbertUnitaryRep U2 where
  H := E2
  ρ := MonoidHom.id _
  continuous_apply x := by
    show Continuous fun g : U2 => (g : E2 →L[ℂ] E2) x
    exact continuous_subtype_val.clm_apply continuous_const

/-- The unitary `diag(1, -1)` of `ℂ²`. -/
def diagPM : U2 :=
  Unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.piLpCongrRight 2
    fun i : Fin 2 => if i = 0 then LinearIsometryEquiv.refl ℂ ℂ else LinearIsometryEquiv.neg ℂ)

/-- The unitary of `ℂ²` swapping the two coordinates. -/
def swap2 : U2 :=
  Unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap 0 1))

/-- `diag(a, b)` in `GL₂(ℂ)`. -/
def diag2 (a b : ℂˣ) : GL (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![(a : ℂ), b], Matrix.diagonal ![((a⁻¹ : ℂˣ) : ℂ), ((b⁻¹ : ℂˣ) : ℂ)],
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; fin_cases i <;> simp,
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; fin_cases i <;> simp⟩

/-- `X₀, X₁` as elements of the degree-one homogeneous polynomials. -/
def linX (i : Fin 2) : homogeneousSubmodule (Fin 2) ℂ 1 :=
  ⟨X i, (mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X ℂ i)⟩

theorem finrank_homogeneousSubmodule_zero :
    Module.finrank ℂ (homogeneousSubmodule (Fin 2) ℂ 0) = 1 := by
  rw [homogeneousSubmodule_zero, Submodule.one_eq_span, finrank_span_singleton one_ne_zero]

theorem mem_closure_singleton_generateFrom {α : Type*} {g : Set (Set α)} {a b : α}
    (h : ∀ s ∈ g, a ∈ s → b ∈ s) : a ∈ @closure α (TopologicalSpace.generateFrom g) {b} := by
  refine (@mem_closure_iff α (TopologicalSpace.generateFrom g) _ _).2 fun o ho ha => ⟨b, ?_, rfl⟩
  induction ho with
  | basic s hs => exact h s hs ha
  | univ => trivial
  | inter s t _ _ ihs iht => exact ⟨ihs ha.1, iht ha.2⟩
  | sUnion S _ ih => obtain ⟨s, hs, has⟩ := ha; exact ⟨s, hs, ih s hs has⟩

theorem aeval_smul_X_of_isHomogeneous {k : ℕ} {p : MvPolynomial (Fin 2) ℂ}
    (hp : p.IsHomogeneous k) (c : ℂ) :
    aeval (fun i => c • (X i : MvPolynomial (Fin 2) ℂ)) p = c ^ k • p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m 0 + m 1 = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hp (mem_support_iff.1 hm)
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, map_mul,
    map_mul, aeval_C, map_pow, map_pow, aeval_X, aeval_X, smul_pow, smul_pow, ← hdeg, pow_add]
  simp only [smul_eq_C_mul, map_pow, map_mul, MvPolynomial.algebraMap_eq]
  ring

theorem eq_of_isHomogeneous_one {p : MvPolynomial (Fin 2) ℂ} (hp : p.IsHomogeneous 1) :
    p = coeff (Finsupp.single 0 1) p • X 0 + coeff (Finsupp.single 1 1) p • X 1 := by
  ext m
  simp only [coeff_add, coeff_smul, coeff_X, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h0 : Finsupp.single 0 1 = m
  · subst h0; simp [Finsupp.single_eq_single_iff]
  by_cases h1 : Finsupp.single 1 1 = m
  · subst h1; simp [Finsupp.single_eq_single_iff]
  rw [if_neg h0, if_neg h1, add_zero]
  by_contra hne
  have h : m 0 + m 1 = 1 := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hp hne
  rcases Nat.add_eq_one_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact h1 (Finsupp.ext fun i => by fin_cases i <;> simp [ha, hb])
  · exact h0 (Finsupp.ext fun i => by fin_cases i <;> simp [ha, hb])

theorem diagPM_apply (x : E2) :
    (diagPM : E2 →L[ℂ] E2) x =
      x 0 • EuclideanSpace.single 0 1 - x 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [diagPM, LinearIsometryEquiv.piLpCongrRight_apply]

theorem swap2_single (i : Fin 2) :
    (swap2 : E2 →L[ℂ] E2) (EuclideanSpace.single i 1) =
      EuclideanSpace.single (Equiv.swap 0 1 i) 1 := by
  simp [swap2]

theorem eq_single_add_single (x : E2) :
    x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- The basis `X₀, X₁` of the degree-one homogeneous polynomials. -/
def linBasis : Module.Basis (Fin 2) ℂ (homogeneousSubmodule (Fin 2) ℂ 1) :=
  Module.Basis.mk (v := linX)
    (LinearIndependent.of_comp (homogeneousSubmodule (Fin 2) ℂ 1).subtype
      (linearIndependent_X (R := ℂ) (σ := Fin 2)))
    (fun p _ => by
      have e : p = coeff (Finsupp.single 0 1) p.1 • linX 0 +
          coeff (Finsupp.single 1 1) p.1 • linX 1 :=
        Subtype.ext (eq_of_isHomogeneous_one ((mem_homogeneousSubmodule 1 _).1 p.2))
      rw [e]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))

theorem satakeLFactor_mk {Ĝ V : Type*} [Group Ĝ] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Ĝ V) (q : ℕ) (t : Ĝ) (s : ℂ) :
    ConjClasses.satakeLFactor ρ q (ConjClasses.mk t) s =
      (LinearMap.det (1 - (q : ℂ) ^ (-s) • ρ t))⁻¹ := rfl

theorem satakeLFactor_of_smul_one {Ĝ V : Type*} [Group Ĝ] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Ĝ V) (q : ℕ) (t : Ĝ) (a s : ℂ) (h : ρ t = a • 1) :
    ConjClasses.satakeLFactor ρ q (ConjClasses.mk t) s =
      ((1 - a * (q : ℂ) ^ (-s)) ^ Module.finrank ℂ V)⁻¹ := by
  rw [satakeLFactor_mk, h, smul_smul, show (1 : Module.End ℂ V) - ((q : ℂ) ^ (-s) * a) • 1 =
    (1 - a * (q : ℂ) ^ (-s)) • 1 by rw [sub_smul, one_smul, mul_comm], LinearMap.det_smul,
    map_one LinearMap.det, mul_one]

theorem satakeLFactor_trivial_test :
    ConjClasses.satakeLFactor (1 : Representation ℂ ℂˣ ℂ) 2 (ConjClasses.mk 1) 1 = 2 := by
  rw [satakeLFactor_of_smul_one _ _ _ 1 _ (by simp), Module.finrank_self]
  norm_num [Complex.cpow_neg_one]

theorem satakeLFactor_scalar_test :
    ConjClasses.satakeLFactor scalarRep 4 (ConjClasses.mk (Units.mk0 2 two_ne_zero)) 1 = 2 := by
  rw [satakeLFactor_of_smul_one _ _ _ 2 _ rfl, Module.finrank_self]
  norm_num [Complex.cpow_neg_one]

theorem archimedeanLFactor_of_isReal {K : Type*} [Field K] {w : NumberField.InfinitePlace K}
    (hw : w.IsReal) (μ : Multiset ℂ) (s : ℂ) :
    w.archimedeanLFactor μ s = Multiset.prod (μ.map fun m => Complex.Gammaℝ (s - m)) := by
  simp only [NumberField.InfinitePlace.archimedeanLFactor, if_pos hw]

theorem archimedeanLFactor_real_test {K : Type*} [Field K] {w : NumberField.InfinitePlace K}
    (hw : w.IsReal) : w.archimedeanLFactor {-1} 1 = ((Real.pi : ℂ))⁻¹ := by
  rw [archimedeanLFactor_of_isReal hw, Multiset.map_singleton, Multiset.prod_singleton,
    Complex.Gammaℝ_def]
  norm_num [Complex.Gamma_one, Complex.cpow_neg_one]

theorem archimedeanLFactor_complex_test {K : Type*} [Field K] {w : NumberField.InfinitePlace K}
    (hw : ¬w.IsReal) : w.archimedeanLFactor {0} 1 = 1 / (2 * (Real.pi : ℂ)) := by
  simp only [NumberField.InfinitePlace.archimedeanLFactor, if_neg hw, Multiset.map_singleton,
    Multiset.prod_singleton, sub_zero, Complex.Gammaℂ_one]
  ring

theorem symPowRep_one_X_zero (g : GL (Fin 2) ℂ) :
    ((symPowRep 1 g ⟨X 0, (mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X ℂ 0)⟩ :
      homogeneousSubmodule (Fin 2) ℂ 1) : MvPolynomial (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • X 0 + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 • X 1 := by
  show aeval _ (X 0) = _
  simp [Fin.sum_univ_two]

theorem symPowEulerProduct_zero_test :
    symPowEulerProduct 0 (fun _ : Unit => 2) (fun _ => ConjClasses.mk 1) 1 = 2 := by
  rw [symPowEulerProduct, tprod_fintype, Fintype.prod_unique,
    satakeLFactor_of_smul_one _ _ _ 1 _ (by rw [map_one, one_smul]),
    finrank_homogeneousSubmodule_zero]
  norm_num [Complex.cpow_neg_one]

theorem symPowEulerProduct_bool (k : ℕ) (q : Bool → ℕ) (c : Bool → ConjClasses (GL (Fin 2) ℂ))
    (s : ℂ) : symPowEulerProduct k q c s =
      ConjClasses.satakeLFactor (symPowRep k) (q false) (c false) s *
        ConjClasses.satakeLFactor (symPowRep k) (q true) (c true) s := by
  rw [symPowEulerProduct, tprod_bool]

theorem symPowRep_diag_eigen (a b : ℂˣ) (i j : ℕ) :
    ((symPowRep (i + j) (diag2 a b)
        ⟨X 0 ^ i * X 1 ^ j, (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)⟩ :
        homogeneousSubmodule (Fin 2) ℂ (i + j)) : MvPolynomial (Fin 2) ℂ) =
      ((a : ℂ) ^ i * (b : ℂ) ^ j) • (X 0 ^ i * X 1 ^ j) := by
  simp [symPowRep, diag2]
  rw [smul_pow, smul_pow, smul_mul_smul_comm]

theorem symPowRep_scalar (k : ℕ) (c : ℂˣ) : symPowRep k (diag2 c c) = ((c : ℂ) ^ k) • 1 := by
  refine LinearMap.ext fun ⟨p, hp⟩ => Subtype.ext ?_
  show aeval _ p = (c : ℂ) ^ k • p
  have h : (fun i => ∑ j, ((diag2 c c : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) j i •
      (X j : MvPolynomial (Fin 2) ℂ)) = fun i => (c : ℂ) • X i := by
    funext i
    fin_cases i <;> simp [diag2, Fin.sum_univ_two]
  rw [h]
  exact aeval_smul_X_of_isHomogeneous ((mem_homogeneousSubmodule k p).1 hp) _

theorem symPowRep_one_diag_linX (a b : ℂˣ) (i : Fin 2) :
    symPowRep 1 (diag2 a b) (linX i) = (![(a : ℂ), b] i) • linX i := by
  apply Subtype.ext
  show aeval _ (X i) = _
  fin_cases i <;> simp [diag2, Fin.sum_univ_two, linX]

theorem satakeLFactor_symPowRep_one_diag (a b : ℂˣ) (q : ℕ) (s : ℂ) :
    ConjClasses.satakeLFactor (symPowRep 1) q (ConjClasses.mk (diag2 a b)) s =
      ((1 - a * (q : ℂ) ^ (-s)) * (1 - b * (q : ℂ) ^ (-s)))⁻¹ := by
  show (LinearMap.det (1 - (q : ℂ) ^ (-s) • symPowRep 1 (diag2 a b)))⁻¹ = _
  rw [← LinearMap.det_toMatrix linBasis]
  have hm : LinearMap.toMatrix linBasis linBasis (1 - (q : ℂ) ^ (-s) • symPowRep 1 (diag2 a b)) =
      Matrix.diagonal fun i => 1 - ![(a : ℂ), b] i * (q : ℂ) ^ (-s) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hv : linBasis j = linX j := Module.Basis.mk_apply _ _ j
    simp only [hv, LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
      symPowRep_one_diag_linX, smul_smul]
    rw [← hv, ← one_smul ℂ (linBasis j), smul_smul, ← sub_smul, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]
  rw [hm, Matrix.det_diagonal, Fin.prod_univ_two]
  rfl

theorem satakeLFactor_symPowRep_one_test :
    ConjClasses.satakeLFactor (symPowRep 1) 6
      (ConjClasses.mk (diag2 (Units.mk0 2 two_ne_zero) (Units.mk0 3 three_ne_zero))) 1 = 3 := by
  rw [satakeLFactor_symPowRep_one_diag]
  norm_num [Complex.cpow_neg_one]

theorem symPowEulerProduct_one_test :
    symPowEulerProduct 1 (fun _ : Unit => 6)
      (fun _ => ConjClasses.mk (diag2 (Units.mk0 2 two_ne_zero) (Units.mk0 3 three_ne_zero))) 1 =
        3 := by
  rw [symPowEulerProduct, tprod_fintype, Fintype.prod_unique, satakeLFactor_symPowRep_one_test]

theorem trivialRep_complex_isIrreducible (G : Type) [Group G] [TopologicalSpace G] :
    (trivialRep G ℂ).IsIrreducible :=
  ⟨inferInstanceAs (Nontrivial ℂ), fun W _ _ => Ideal.eq_bot_or_top W⟩

theorem trivialRep_zero_not_isIrreducible (G : Type) [Group G] [TopologicalSpace G] :
    ¬(trivialRep G (EuclideanSpace ℂ (Fin 0))).IsIrreducible :=
  fun h => not_nontrivial (EuclideanSpace ℂ (Fin 0)) h.1

theorem tautRep_isIrreducible : tautRep.IsIrreducible :=
  ⟨inferInstanceAs (Nontrivial ℂ), fun W _ _ => Ideal.eq_bot_or_top W⟩

theorem trivialRep_euclidean_two_not_isIrreducible (G : Type) [Group G] [TopologicalSpace G] :
    ¬(trivialRep G E2).IsIrreducible := by
  rintro ⟨-, h⟩
  have hW := h (ℂ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    (Submodule.closed_of_finiteDimensional _) (fun g x hx => by simpa using hx)
  rcases hW with hW | hW
  · have : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ (⊥ : Submodule ℂ E2) :=
      hW ▸ Submodule.mem_span_singleton_self _
    simpa using congrArg (fun v : E2 => v 0) ((Submodule.mem_bot ℂ).1 this)
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      (hW ▸ Submodule.mem_top : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ _)
    simpa using congrArg (fun v : E2 => v 1) ha

theorem tautRepU2_isIrreducible : tautRepU2.IsIrreducible := by
  refine ⟨inferInstanceAs (Nontrivial E2), fun W _ hinv => ?_⟩
  rcases eq_or_ne W ⊥ with h | h
  · exact Or.inl h
  right
  have hU : ∀ (u : U2) {x : E2}, x ∈ W → (u : E2 →L[ℂ] E2) x ∈ W := fun u x hx => hinv u x hx
  have hall : ∀ i : Fin 2, EuclideanSpace.single i (1 : ℂ) ∈ W → W = ⊤ := by
    intro i hi
    have hj := hU swap2 hi
    rw [swap2_single] at hj
    refine eq_top_iff.2 fun x _ => ?_
    rw [eq_single_add_single x]
    fin_cases i
    · exact W.add_mem (W.smul_mem _ hi) (W.smul_mem _ hj)
    · exact W.add_mem (W.smul_mem _ hj) (W.smul_mem _ hi)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hD := hU diagPM hv
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv0 (by rw [eq_single_add_single v, h0, h1]; simp)
    refine hall 1 ?_
    have e : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) =
        (2 * v 1)⁻¹ • (v - (diagPM : E2 →L[ℂ] E2) v) := by
      rw [diagPM_apply]; ext i; fin_cases i <;> simp; field_simp; norm_num
    rw [e]; exact W.smul_mem _ (W.sub_mem hv hD)
  · refine hall 0 ?_
    have e : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) =
        (2 * v 0)⁻¹ • (v + (diagPM : E2 →L[ℂ] E2) v) := by
      rw [diagPM_apply]; ext i; fin_cases i <;> simp; field_simp; norm_num
    rw [e]; exact W.smul_mem _ (W.add_mem hv hD)

section Fell

variable {G : Type} [Group G] [TopologicalSpace G]

theorem isOpen_fellBasic (π : HilbertUnitaryRep G) {n : ℕ} (x : Fin n → π.H)
    (Q : TopologicalSpace.Compacts G) (ε : ℝ) : IsOpen (fellBasic π x Q ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨π, n, x, Q, ε, rfl⟩

theorem self_mem_fellBasic (π : HilbertUnitaryRep G) {n : ℕ} (x : Fin n → π.H)
    (Q : TopologicalSpace.Compacts G) {ε : ℝ} (hε : 0 < ε) : π ∈ fellBasic π x Q ε :=
  ⟨x, fun _ _ _ _ => by simpa using hε⟩

theorem exists_fellBasic_subset {σ₀ π : HilbertUnitaryRep G} {n : ℕ} {x : Fin n → σ₀.H}
    {Q : TopologicalSpace.Compacts G} {ε : ℝ} (h : π ∈ fellBasic σ₀ x Q ε) :
    ∃ (y : Fin n → π.H) (δ : ℝ), 0 < δ ∧ fellBasic π y Q δ ⊆ fellBasic σ₀ x Q ε := by
  obtain ⟨y, hy⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨y, 1, one_pos, fun σ _ => ⟨Fin.elim0, fun _ _ i => Fin.elim0 i⟩⟩
  rcases (Q : Set G).eq_empty_or_nonempty with hQ | hQ
  · refine ⟨y, 1, one_pos, fun σ _ => ⟨fun _ => 0, fun g hg => ?_⟩⟩
    exact absurd (show g ∈ (Q : Set G) from hg) (hQ ▸ Set.notMem_empty g)
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := Finset.univ_nonempty_iff.2
    ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  set F : G → ℝ := fun g => Finset.univ.sup' hne fun ij : Fin n × Fin n =>
    ‖⟪(π.ρ g : π.H →L[ℂ] π.H) (y ij.1), y ij.2⟫_ℂ -
      ⟪(σ₀.ρ g : σ₀.H →L[ℂ] σ₀.H) (x ij.1), x ij.2⟫_ℂ‖ with hFdef
  have hF : Continuous F := Continuous.finset_sup'_apply hne fun ij _ =>
    ((((π.continuous_apply (y ij.1)).inner continuous_const).sub
      ((σ₀.continuous_apply (x ij.1)).inner continuous_const)).norm)
  obtain ⟨g₀, hg₀, hmax⟩ := Q.isCompact.exists_isMaxOn hQ hF.continuousOn
  have hlt : F g₀ < ε := (Finset.sup'_lt_iff hne).2 fun ij _ => hy g₀ hg₀ ij.1 ij.2
  refine ⟨y, ε - F g₀, sub_pos.2 hlt, ?_⟩
  rintro σ ⟨z, hz⟩
  refine ⟨z, fun g hg i j => ?_⟩
  have h2 : ‖⟪(π.ρ g : π.H →L[ℂ] π.H) (y i), y j⟫_ℂ -
      ⟪(σ₀.ρ g : σ₀.H →L[ℂ] σ₀.H) (x i), x j⟫_ℂ‖ ≤ F g₀ :=
    (Finset.le_sup' (fun ij : Fin n × Fin n => ‖⟪(π.ρ g : π.H →L[ℂ] π.H) (y ij.1), y ij.2⟫_ℂ -
      ⟪(σ₀.ρ g : σ₀.H →L[ℂ] σ₀.H) (x ij.1), x ij.2⟫_ℂ‖) (Finset.mem_univ (i, j))).trans
      (hmax hg)
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _
        ⟪(π.ρ g : π.H →L[ℂ] π.H) (y i), y j⟫_ℂ _
    _ < (ε - F g₀) + F g₀ := add_lt_add_of_lt_of_le (hz g hg i j) h2
    _ = ε := sub_add_cancel ε _

theorem exists_fellBasic_subset_of_isOpen {U : Set (HilbertUnitaryRep G)} (hU : IsOpen U)
    {π : HilbertUnitaryRep G} (hπ : π ∈ U) :
    ∃ (n : ℕ) (y : Fin n → π.H) (Q : TopologicalSpace.Compacts G) (δ : ℝ),
      0 < δ ∧ fellBasic π y Q δ ⊆ U := by
  induction hU generalizing π with
  | basic s hs =>
    obtain ⟨σ₀, n, x, Q, ε, rfl⟩ := hs
    obtain ⟨y, δ, hδ, hsub⟩ := exists_fellBasic_subset hπ
    exact ⟨n, y, Q, δ, hδ, hsub⟩
  | univ => exact ⟨0, Fin.elim0, ⊥, 1, one_pos, Set.subset_univ _⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨n₁, y₁, Q₁, δ₁, hδ₁, h₁⟩ := ihs hπ.1
    obtain ⟨n₂, y₂, Q₂, δ₂, hδ₂, h₂⟩ := iht hπ.2
    refine ⟨n₁ + n₂, Fin.append y₁ y₂, Q₁ ⊔ Q₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rintro σ ⟨z, hz⟩
    have hQ₁ : ∀ g ∈ Q₁, g ∈ Q₁ ⊔ Q₂ := fun g hg => by
      show g ∈ ((Q₁ ⊔ Q₂ : TopologicalSpace.Compacts G) : Set G)
      rw [TopologicalSpace.Compacts.coe_sup]; exact Or.inl hg
    have hQ₂ : ∀ g ∈ Q₂, g ∈ Q₁ ⊔ Q₂ := fun g hg => by
      show g ∈ ((Q₁ ⊔ Q₂ : TopologicalSpace.Compacts G) : Set G)
      rw [TopologicalSpace.Compacts.coe_sup]; exact Or.inr hg
    refine ⟨h₁ ⟨fun i => z (Fin.castAdd n₂ i), fun g hg i j => ?_⟩,
      h₂ ⟨fun i => z (Fin.natAdd n₁ i), fun g hg i j => ?_⟩⟩
    · have := hz g (hQ₁ g hg) (Fin.castAdd n₂ i) (Fin.castAdd n₂ j)
      rw [Fin.append_left, Fin.append_left] at this
      exact this.trans_le (min_le_left _ _)
    · have := hz g (hQ₂ g hg) (Fin.natAdd n₁ i) (Fin.natAdd n₁ j)
      rw [Fin.append_right, Fin.append_right] at this
      exact this.trans_le (min_le_right _ _)
  | sUnion S _ ih =>
    obtain ⟨s, hs, hπs⟩ := hπ
    obtain ⟨n, y, Q, δ, hδ, hsub⟩ := ih s hs hπs
    exact ⟨n, y, Q, δ, hδ, hsub.trans (Set.subset_sUnion_of_mem hs)⟩

theorem nhds_hasBasis_fellBasic (π : HilbertUnitaryRep G) :
    (nhds π).HasBasis
      (fun p : Σ n : ℕ, (Fin n → π.H) × TopologicalSpace.Compacts G × ℝ => 0 < p.2.2.2)
      (fun p => fellBasic π p.2.1 p.2.2.1 p.2.2.2) := by
  refine Filter.hasBasis_iff.2 fun t => ⟨fun ht => ?_, ?_⟩
  · obtain ⟨U, hUt, hU, hπU⟩ := mem_nhds_iff.1 ht
    obtain ⟨n, y, Q, δ, hδ, hsub⟩ := exists_fellBasic_subset_of_isOpen hU hπU
    exact ⟨⟨n, y, Q, δ⟩, hδ, hsub.trans hUt⟩
  · rintro ⟨⟨n, y, Q, δ⟩, hδ, hsub⟩
    exact Filter.mem_of_superset
      ((isOpen_fellBasic π y Q δ).mem_nhds (self_mem_fellBasic π y Q hδ)) hsub

theorem fellBasic_test :
    trivialRep G (EuclideanSpace ℂ (Fin 0)) ∉
      fellBasic (trivialRep G ℂ) (fun _ : Fin 1 => 1) ⟨{1}, isCompact_singleton⟩ 1 := by
  rintro ⟨y, hy⟩
  have h0 : y 0 = 0 := Subsingleton.elim _ _
  have := hy 1 rfl 0 0
  norm_num [h0, RCLike.inner_apply] at this

end Fell

theorem trivialRep_mem_closure_euclidean (G : Type) [Group G] [TopologicalSpace G] :
    trivialRep G ℂ ∈ closure {trivialRep G (EuclideanSpace ℂ (Fin 2))} := by
  refine mem_closure_singleton_generateFrom ?_
  rintro _ ⟨π, n, x, Q, ε, rfl⟩ ⟨y, hy⟩
  refine ⟨fun i => EuclideanSpace.single 0 (y i), fun g hg i j => ?_⟩
  convert hy g hg i j using 3
  simp [EuclideanSpace.inner_single_left, RCLike.inner_apply, mul_comm]

theorem trivialRep_not_mem_closure_zero (G : Type) [Group G] [TopologicalSpace G] :
    trivialRep G ℂ ∉ closure {trivialRep G (EuclideanSpace ℂ (Fin 0))} := by
  intro h
  obtain ⟨σ, hσW, hσ⟩ := mem_closure_iff.1 h _
    (isOpen_fellBasic (trivialRep G ℂ) (fun _ : Fin 1 => 1) ⟨{1}, isCompact_singleton⟩ 1)
    (self_mem_fellBasic _ _ _ one_pos)
  rw [Set.mem_singleton_iff] at hσ
  subst hσ
  exact fellBasic_test hσW

theorem contParametersSL3_sum {μ : Fin 3 → ℂ}
    (hμ : μ ∈ Matrix.SpecialLinearGroup.contParametersSL3) : μ 0 + μ 1 + μ 2 = 0 := by
  obtain ⟨t, rfl⟩ := hμ
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem contParametersSL3_test :
    ![1 / 2, 0, -1 / 2] ∈ Matrix.SpecialLinearGroup.contParametersSL3 :=
  ⟨0, by simp⟩

theorem zero_not_mem_contParametersSL3 :
    (0 : Fin 3 → ℂ) ∉ Matrix.SpecialLinearGroup.contParametersSL3 := by
  rintro ⟨t, ht⟩
  have := congrArg Complex.re (congrFun ht 0)
  norm_num at this

end Ramanujan.Sanity
