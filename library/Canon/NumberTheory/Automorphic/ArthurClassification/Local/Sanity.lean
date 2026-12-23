import Canon.Lemmas.ComplementaryLemmas.GLTwo.Speh
import Canon.Lemmas.ComplementaryLemmas.SmoothFunction.RealCharacter
import Canon.Lemmas.ComplementaryLemmas.SmoothFunction.RealGroup
import Canon.NumberTheory.Automorphic.ArthurClassification.Local
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Irreducible

namespace ArthurClassificationLocalSanity

noncomputable section

open Matrix Matrix.GeneralLinearGroup ComplementaryLemmas ValuativeRel
open scoped NNReal ContDiff

/-- The submodule on which a representation of a submodule lives. -/
def repSubmodule {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W] {S : Submodule ℂ W}
    (_ : Representation ℂ G S) : Submodule ℂ W := S

/-- One self-dual block of rank one. -/
abbrev unitData : ArthurGLData.{0} :=
  ⟨Unit, fun _ => 1, fun _ => one_pos, id, fun _ => rfl, fun _ => rfl⟩

/-- Two rank-one blocks exchanged by the contragredient. -/
abbrev boolData : ArthurGLData.{0} :=
  ⟨Bool, fun _ => 1, fun _ => one_pos, not, Bool.not_not, fun _ => rfl⟩

/-- `diag(1, -1)`. -/
def sDiag : GL (Fin 2) ℂ :=
  ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- The antidiagonal `w = [[0, 1], [1, 0]]`. -/
def wAnti : GL (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- The `θ`-pair `(μ ⊗ |det|^x) ⊞ (μ^∨ ⊗ |det|^{-x})` in `Ψ⁺(GL(2))` (`μ ≠ μ^∨` of `GL(1)`). -/
def plusPair (x : ℝ) : boolData.PlusParam 2 := ⟨{((true, x), 1), ((false, -x), 1)}, rfl⟩

/-- `f̃ ↦ Σ_j y_j²` at the tempered parameter with imaginary exponents `y_j` (a test character). -/
def sqCharacter {N : ℕ} (_ : Unit) (φ : boolData.plusSelfDualParams N) : ℂ :=
  (φ.1.1.map fun e => (e.1.2 : ℂ) ^ 2).sum

/-- `H_M : ℤ → ℝ`, `n ↦ n`, as a homomorphism `Multiplicative ℤ →* Multiplicative ℝ`. -/
def intHM : Multiplicative ℤ →* Multiplicative ℝ := (Int.castAddHom ℝ).toMultiplicative

theorem ioi_zero_two : Finset.Ioi (0 : Fin 2) = {1} := by decide
theorem iio_zero_two : Finset.Iio (0 : Fin 2) = ∅ := by decide
theorem ioi_one_two : Finset.Ioi (1 : Fin 2) = ∅ := by decide
theorem iio_one_two : Finset.Iio (1 : Fin 2) = {0} := by decide
theorem ioi_zero_one : Finset.Ioi (0 : Fin 1) = ∅ := by decide
theorem iio_zero_one : Finset.Iio (0 : Fin 1) = ∅ := by decide

/-- Identity theorem: entire functions that agree on `iℝ` are equal. -/
theorem entire_eq_of_eq_on_imaginary {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (h : ∀ t : ℝ, F (t * Complex.I) = G (t * Complex.I)) : F = G := by
  have ht : Filter.Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
      Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · have h0 := ((Complex.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat).mul_const Complex.I
      rwa [Complex.ofReal_zero, zero_mul] at h0
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, mul_eq_zero, Complex.I_ne_zero,
        or_false, Complex.ofReal_eq_zero, one_div, inv_eq_zero]
      exact (Nat.cast_add_one_pos n).ne'
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, F z = G z :=
    ht.frequently (Filter.Frequently.of_forall fun n => h _)
  funext z
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (fun z _ => hF.analyticAt z)
    (fun z _ => hG.analyticAt z) isPreconnected_univ (Set.mem_univ 0) hfreq (Set.mem_univ z)

/-- The radical of an irreducible representation on a Hausdorff space is `0`. -/
theorem radical_eq_bot_of_isIrreducible {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [T1Space V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    ρ.radical = ⊥ :=
  le_bot_iff.1 (iInf₂_le (⊥ : Subrepresentation ρ) ⟨⟨bot_ne_top, isClosed_singleton (x := (0 : V))⟩,
    fun W hW _ => ((eq_bot_or_eq_top W).resolve_right hW.1).le⟩)

/-- On a discrete space, `rad ρ` is Mathlib's `Module.jacobson`, and it is the meet of the maximal
subrepresentations. -/
theorem radical_eq_iInf_isCoatom {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [DiscreteTopology V] (ρ : Representation ℂ G V) :
    ρ.radical = (Subrepresentation.ofSubmodule'
      (Module.jacobson (MonoidAlgebra ℂ G) ρ.asModule)).toSubmodule ∧
    ρ.radical = ⨅ (W : Subrepresentation ρ) (_ : IsCoatom W), W.toSubmodule := by
  refine ⟨Submodule.ext fun v => mem_radical_iff.trans ?_, Submodule.ext fun v =>
    mem_radical_iff.trans ?_⟩
  · change _ ↔ ρ.asModuleEquiv.symm v ∈
      sInf {m : Submodule (MonoidAlgebra ℂ G) ρ.asModule | IsCoatom m}
    rw [Submodule.mem_sInf]
    constructor
    · intro h m hm
      exact h (Subrepresentation.ofSubmodule' m)
        ((Subrepresentation.subrepresentationSubmoduleOrderIso.isCoatom_iff _).1 hm)
    · intro h W hW
      exact h _ ((Subrepresentation.subrepresentationSubmoduleOrderIso.isCoatom_iff W).2 hW)
  · simp only [Submodule.mem_iInf]
    rfl

/-- Only closed subrepresentations count: where `0` and `V` are not separated by the topology, the
radical of the line `V` is `V`. -/
theorem radical_of_indiscrete {G : Type*} [Group G] (ρ : Representation ℂ G ℂ) :
    @Representation.radical G ℂ _ _ _ ⊤ ρ = ⊤ := by
  refine top_le_iff.1 (le_iInf₂ fun W hW => (hW.1.1 ?_).elim)
  refine Subrepresentation.toSubmodule_injective (SetLike.coe_injective ?_)
  refine ((TopologicalSpace.isOpen_top_iff _).1 hW.1.2.1).elim (fun h => ?_) fun h => ?_
  · exact Set.compl_empty_iff.1 h
  · exact (Set.compl_univ_iff.1 h ▸ W.toSubmodule.zero_mem : (0 : ℂ) ∈ (∅ : Set ℂ)).elim

/-- The top quotient is Mathlib's quotient representation by the radical. -/
theorem topQuotient_eq_quotient {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] (ρ : Representation ℂ G V) (h : ∀ g, ρ.radical ≤ ρ.radical.comap (ρ g)) :
    ρ.topQuotient = Representation.quotient ρ ρ.radical h := rfl

/-- `(⊗ σ_i)(g)(⊗ v_i) = ⊗ σ_i(g_i) v_i`. -/
theorem piTensor_tprod {G W : Fin 2 → Type*} [∀ i, Group (G i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Module ℂ (W i)] (σ : ∀ i, Representation ℂ (G i) (W i)) (g : ∀ i, G i)
    (v : ∀ i, W i) : Representation.piTensor σ g (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ fun i => σ i (g i) (v i) :=
  PiTensorProduct.map_tprod _ _

/-- On `GL(n, ℝ)` the smooth functions `f` are the `C^∞` functions `F` of the matrix entries. -/
theorem isSmoothFunction_real (n : ℕ) (f : GL (Fin n) ℝ → ℂ) (F : (Fin n → Fin n → ℝ) → ℂ)
    (hF : ∀ g : GL (Fin n) ℝ, F (fun i j => g i j) = f g) :
    IsSmoothFunction f ↔ ContDiffOn ℝ ∞ F {M | (Matrix.of M).det ≠ 0} :=
  isSmoothFunction_iff_contDiffOn hF

/-- On `GL(n)` over a non-archimedean local field the smooth functions are those that are invariant
under an open subgroup. -/
theorem isSmoothFunction_nonarchimedean {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (f : GL (Fin n) F → ℂ) :
    IsSmoothFunction f ↔ ∃ K : Subgroup (GL (Fin n) F), IsOpen (K : Set (GL (Fin n) F)) ∧
      ∀ g, ∀ k ∈ K, f (g * k) = f g :=
  GLTwo.isSmoothFunction_iff

/-- With twist `χ = 2`, the constant `1` is not induced (`f(1) = 2 f(1)`). -/
theorem const_not_mem_inducedSpace :
    ContinuousMap.const Unit (1 : ℂ) ∉ Representation.inducedSpace (MonoidHom.id Unit) {1}
      (fun _ => 2) (1 : Representation ℂ Unit ℂ) := by
  rintro ⟨h, -⟩
  have := h () 1 rfl ()
  norm_num at this

/-- With twist `χ = 1`, the constant `1` is induced. -/
theorem const_mem_inducedSpace :
    ContinuousMap.const Unit (1 : ℂ) ∈ Representation.inducedSpace (MonoidHom.id Unit) {1}
      (fun _ => 1) (1 : Representation ℂ Unit ℂ) :=
  ⟨fun _ _ _ _ => by simp, .of_isOpen (K := ⊤) isOpen_univ fun _ _ _ => rfl⟩

/-- The smooth function `|x|^{iy}` on `ℝˣ` lies in the space induced from this character and the
whole group. -/
theorem absPow_mem_inducedSpace (y : ℝ) :
    (⟨absPow y, continuous_absPow y⟩ : C(ℝˣ, ℂ)) ∈ Representation.inducedSpace (MonoidHom.id ℝˣ) {1}
      (fun _ => 1) (charRep (absPow y)) := by
  refine ⟨fun m u hu g => ?_, isSmoothFunction_absPow y⟩
  rw [Set.mem_singleton_iff.1 hu, mul_one, one_smul]
  exact map_mul (absPow y) m g

/-- `I_P^G` acts by right translation: `(h · f)(g) = f(g h)`. -/
theorem induced_apply {G M V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousConstSMul ℂ V] (i : M →* G) (U : Set G) (χ : M → ℂ) (σ : Representation ℂ M V)
    (h g : G) (f : Representation.inducedSpace i U χ σ) :
    (Representation.induced i U χ σ h f : C(G, V)) g = f.1 (g * h) := rfl

/-- On a discrete `G`, with `U = {1}` and no twist, the induced space is Mathlib's
`Representation.coindV` (every function is smooth). -/
theorem mem_inducedSpace_iff_mem_coindV {G M V : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Group M] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousConstSMul ℂ V] (i : M →* G) (σ : Representation ℂ M V)
    (f : C(G, V)) :
    f ∈ Representation.inducedSpace i {1} (fun _ => 1) σ ↔ ⇑f ∈ Representation.coindV i σ := by
  rw [Representation.mem_coindV]
  constructor
  · rintro ⟨h, -⟩ m g
    simpa only [mul_one, one_smul] using h m 1 rfl g
  · intro h
    refine ⟨fun m u hu g => ?_, .of_isOpen (K := ⊥) (isOpen_discrete _) fun g x hx => ?_⟩
    · rw [Set.mem_singleton_iff.1 hu, mul_one, one_smul, h]
    · rw [Subgroup.mem_bot.1 hx, mul_one]

/-- On a discrete `G` (`U = {1}`, no twist), `I_P^G` acts as Mathlib's `Representation.coind`. -/
theorem induced_eq_coind {G M V : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [Group M] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousConstSMul ℂ V] (i : M →* G)
    (σ : Representation ℂ M V) (h : G) (f : Representation.inducedSpace i {1} (fun _ => 1) σ) :
    ⇑(Representation.induced i {1} (fun _ => 1) σ h f : C(G, V)) =
      (Representation.coind i σ h ⟨f.1, (mem_inducedSpace_iff_mem_coindV i σ f.1).1 f.2⟩ : G → V) :=
  rfl

variable {R : Type*} [CommRing R]

/-- The Levi embedding is Mathlib's block diagonal on units. -/
theorem blockDiagonalHom_eq_units_map {r : ℕ} {κ : Fin r → Type*} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (m : ∀ i, GL (κ i) R) :
    blockDiagonalHom R m =
      Units.map (blockDiagonal'RingHom κ R).toMonoidHom (MulEquiv.piUnits.symm m) := rfl

/-- The diagonal blocks of `diag(m_1, …, m_r)` are the `m_i`. -/
theorem blockDiagonalHom_apply {r : ℕ} {κ : Fin r → Type*} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (m : ∀ i, GL (κ i) R) (i : Fin r) (a b : κ i) :
    (blockDiagonalHom R m : Matrix (Σ i, κ i) (Σ i, κ i) R) ⟨i, a⟩ ⟨i, b⟩ =
      (m i : Matrix (κ i) (κ i) R) a b :=
  blockDiagonal'_apply_eq (fun i => ((m i : GL (κ i) R) : Matrix (κ i) (κ i) R)) i a b

/-- `1 ∈ N_P`. -/
theorem one_mem_blockUnipotent {r : ℕ} {κ : Fin r → Type*} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] : (1 : GL (Σ i, κ i) R) ∈ sigmaBlockUnipotent R :=
  ⟨Matrix.blockTriangular_one, fun _ _ _ => rfl⟩

/-- `N_P` is upper: the `(2, 1)` entry of any `u ∈ N_P ≤ GL(2)` (Borel case) vanishes. -/
theorem blockUnipotent_lower_entry (u : GL (Σ _ : Fin 2, Fin 1) R)
    (hu : u ∈ sigmaBlockUnipotent R) : (u : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) R)
      ⟨1, 0⟩ ⟨0, 0⟩ = 0 :=
  hu.1 (show (0 : Fin 2) < 1 by decide)

/-- `δ_B^{1/2}(diag(a, b)) = |a|^{1/2} |b|^{-1/2}` for the Borel of `GL(2)`. -/
theorem blockTwist_borel (abs : Rˣ →* ℝ≥0) (m : Fin 2 → GL (Fin 1) R) :
    blockTwist abs 0 m = (((abs (det (m 0)) ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ) : ℂ) *
      (((abs (det (m 1)) ^ (-1 / 2 : ℝ) : ℝ≥0) : ℝ) : ℂ) := by
  simp only [blockTwist, Fin.prod_univ_two, ioi_zero_two, iio_zero_two, ioi_one_two, iio_one_two,
    Finset.sum_singleton, Finset.sum_empty, Fintype.card_fin, Pi.zero_apply]
  norm_num

/-- The Speh twist on `GL(2) × GL(2) ≤ GL(4)` (`μ` of `GL(2)`, `n = 2`) is `|det|^{±3/2}`, not
the literal `δ_P^{1/2} · δ_P^{1/2} = |det|^{±2}`. -/
theorem blockTwist_speh_two_two (abs : Rˣ →* ℝ≥0) (m : Fin 2 → GL (Fin 2) R) :
    blockTwist abs (spehExponent 2) m = (((abs (det (m 0)) ^ (3 / 2 : ℝ) : ℝ≥0) : ℝ) : ℂ) *
      (((abs (det (m 1)) ^ (-3 / 2 : ℝ) : ℝ≥0) : ℝ) : ℂ) := by
  simp only [blockTwist, spehExponent, Fin.prod_univ_two, ioi_zero_two, iio_zero_two,
    ioi_one_two, iio_one_two, Finset.sum_singleton, Finset.sum_empty, Fintype.card_fin]
  norm_num

/-- `ν^{1} ⊗ ν^{0} ⊗ ν^{-1}`: the Speh exponents for `n = 3` are `(1, 0, -1)`. -/
theorem spehExponent_three : spehExponent 3 = ![1, 0, -1] := by
  funext i; fin_cases i <;> norm_num [spehExponent]

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- `ψ = 1 ⊠ ν_2` (trivial `μ` of `GL(1)`): no nonzero constant lies in (30.5) as soon as `|·|`
is nontrivial (the trivial character is its quotient, not a subrepresentation). -/
theorem spehInduced_const (abs : Rˣ →* ℝ≥0) (m0 : GL (Fin 1) R) (h : abs (det m0) ≠ 1)
    (v : TensorSpace fun _ : Fin ((2 : ℕ+) : ℕ) => ℂ)
    (hv : ContinuousMap.const _ v ∈
      repSubmodule (unitData.spehInduced abs (V := fun _ => ℂ) (fun _ => 1) ((), 2))) :
    v = 0 := by
  have h1 := hv.1 (Pi.mulSingle (0 : Fin ((2 : ℕ+) : ℕ)) m0) 1 one_mem_blockUnipotent 1
  change v = blockTwist (κ := fun _ : Fin 2 => Fin 1) abs (spehExponent 2)
    (Pi.mulSingle (0 : Fin 2) m0) • Representation.piTensor
      (fun _ : Fin 2 => (1 : Representation ℂ (GL (Fin 1) R) ℂ)) (Pi.mulSingle (0 : Fin 2) m0) v
    at h1
  have hχ : blockTwist (κ := fun _ : Fin 2 => Fin 1) abs (spehExponent 2)
      (Pi.mulSingle (0 : Fin 2) m0) = ((abs (det m0) : ℝ) : ℂ) := by
    simp only [blockTwist, spehExponent, Fin.prod_univ_two, ioi_zero_two, iio_zero_two,
      ioi_one_two, iio_one_two, Finset.sum_singleton, Finset.sum_empty, Fintype.card_fin,
      Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), map_one,
      NNReal.one_rpow, NNReal.coe_one, Complex.ofReal_one, mul_one]
    norm_num
  have hτ : Representation.piTensor (fun _ : Fin 2 => (1 : Representation ℂ (GL (Fin 1) R) ℂ))
      (Pi.mulSingle (0 : Fin 2) m0) = 1 := by
    simp only [Representation.piTensor, MonoidHom.coe_mk, MonoidHom.one_apply]
    exact PiTensorProduct.map_one
  rw [hτ, hχ] at h1
  replace h1 : v = ((abs (det m0) : ℝ) : ℂ) • v := h1
  have h2 : (((abs (det m0) : ℝ) : ℂ) - 1) • v = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
  refine (smul_eq_zero.1 h2).resolve_left fun h3 => h ?_
  exact_mod_cast sub_eq_zero.1 h3

/-- `π_ψ` acts on the top of (30.5) through the induced action. -/
theorem discreteRep_apply_mk (D : ArthurGLData.{0}) (abs : Rˣ →* ℝ≥0) {V : D.Block → Type}
    [∀ μ, AddCommGroup (V μ)] [∀ μ, Module ℂ (V μ)] [∀ μ, TopologicalSpace (V μ)]
    (σ : ∀ μ, Representation ℂ (GL (Fin (D.rank μ)) R) (V μ)) (x : D.Block × ℕ+) (g) (f) :
    D.discreteRep abs σ x g (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (D.spehInduced abs σ x g f) := rfl

/-- (30.7) is unitarily induced: for one block the Levi acts without twist. -/
theorem paramRep_single (D : ArthurGLData.{0}) (abs : Rˣ →* ℝ≥0) {V : D.Block → Type}
    [∀ μ, AddCommGroup (V μ)] [∀ μ, Module ℂ (V μ)] [∀ μ, TopologicalSpace (V μ)]
    (σ : ∀ μ, Representation ℂ (GL (Fin (D.rank μ)) R) (V μ)) (xs : Fin 1 → D.Block × ℕ+) (f)
    (hf : f ∈ repSubmodule (D.paramRep abs σ xs)) (m) (g) :
    f (blockDiagonalHom R m * g) =
      Representation.piTensor (fun j => D.discreteRep abs σ (xs j)) m (f g) := by
  have h := hf.1 m 1 one_mem_blockUnipotent g
  rw [mul_one] at h
  refine (h.trans (congrArg (· • Representation.piTensor (fun j => D.discreteRep abs σ (xs j)) m
    (f g)) (blockTwist_eq_one abs rfl m))).trans (one_smul ℂ _)

/-- The empty tensor product is `ℂ`. -/
def tensorEmpty {W : Fin 0 → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] :
    TensorSpace W ≃ₗ[ℂ] ℂ := PiTensorProduct.isEmptyEquiv (Fin 0)

/-- `Ψ(GL(0)) = {0}`: for the empty parameter (`r = 0`), `π_ψ` is one-dimensional (the trivial
representation of `GL(0)`). -/
theorem paramRep_empty_finrank (D : ArthurGLData.{0}) (abs : Rˣ →* ℝ≥0) {V : D.Block → Type}
    [∀ μ, AddCommGroup (V μ)] [∀ μ, Module ℂ (V μ)] [∀ μ, TopologicalSpace (V μ)]
    (σ : ∀ μ, Representation ℂ (GL (Fin (D.rank μ)) R) (V μ)) (xs : Fin 0 → D.Block × ℕ+) :
    Module.finrank ℂ (repSubmodule (D.paramRep abs σ xs)) = 1 := by
  have hsub : ∀ a b : GL (Σ j : Fin 0, Σ _ : Fin (xs j).2, Fin (D.rank (xs j).1)) R, a = b :=
    fun a b => Units.ext <| Matrix.ext fun i _ => Fin.elim0 i.1
  have hmem : ∀ f, f ∈ repSubmodule (D.paramRep abs σ xs) := fun f =>
    ⟨fun m u _ g => by
      rw [hsub (blockDiagonalHom R m * u * g) g, show m = 1 from Subsingleton.elim _ _, map_one]
      simp only [blockTwist, Finset.univ_eq_empty, Finset.prod_empty, one_smul,
        Module.End.one_apply], .of_isOpen (K := ⊤) isOpen_univ fun g x _ => by rw [hsub (g * x) g]⟩
  let e : repSubmodule (D.paramRep abs σ xs) ≃ₗ[ℂ] ℂ :=
    { toFun := fun f => tensorEmpty (f.1 1)
      map_add' := fun f g => map_add tensorEmpty (f.1 1) (g.1 1)
      map_smul' := fun c f => map_smul tensorEmpty c (f.1 1)
      invFun := fun c => ⟨.const _ (tensorEmpty.symm c), hmem _⟩
      left_inv := fun f => Subtype.ext <| ContinuousMap.ext fun g =>
        (tensorEmpty.symm_apply_apply _).trans (congrArg f.1 (hsub 1 g))
      right_inv := tensorEmpty.apply_symm_apply }
  rw [e.finrank_eq, Module.finrank_self]

/-- Over `ℝ`: `π_ψ` for `ψ = |x|^{iy} ⊠ ν_1` is the character `|x|^{iy}` of `GL(1, ℝ)`. -/
theorem discreteRep_real (abs : ℝˣ →* ℝ≥0) (y : ℝ) :
    Nonempty ((absData.discreteRep abs (V := fun _ => ℂ) absBlock (y, 1)).Equiv
      (charRep ((absPow y).comp det))) :=
  nonempty_discreteRep_equiv_absPow abs y

/-- Over `ℝ`: `π_ψ` for the parameter `ψ` that consists of `|x|^{iy}` alone is this character. -/
theorem paramRep_real (abs : ℝˣ →* ℝ≥0) (y : ℝ) :
    Nonempty ((absData.paramRep abs (V := fun _ => ℂ) absBlock fun _ : Fin 1 => (y, 1)).Equiv
      (charRep ((absPow y).comp det))) :=
  nonempty_paramRep_equiv_absPow abs y

/-- Over a non-archimedean local field: `π_ψ` for `ψ = 1 ⊠ ν_2` is the trivial representation of
`GL(2)`, where `1` is the trivial representation of `GL(1)` on a discrete line `V`. -/
theorem discreteRep_nonarchimedean (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [DiscreteTopology V] (e : V ≃ₗ[ℂ] ℂ) :
    Nonempty ((GLTwo.trivialBlock.discreteRep (GLTwo.absUnits F) (V := fun _ => V) (fun _ => 1)
      ((), 2)).Equiv (1 : Representation ℂ (GL (Σ _ : Fin 2, Fin 1) F) ℂ)) :=
  GLTwo.nonempty_discreteRep_equiv F e

/-- For `ψ = 1 ⊠ ν_2` (`c_v(1) = {1}`, `q_v = 4`), `c_v(ψ)` is the class of `diag(2, 1/2)`
(`= diag(q^{1/2}, q^{-1/2})`). -/
theorem satakeFamily_speh (v : {v : Unit // v ∉ (∅ : Set Unit)}) :
    unitData.satakeFamily (fun _ _ => ⟨{1}, rfl⟩) (fun _ => 4) ∅
      (⟨{((), 2)}, rfl⟩ : unitData.Param 2) v =
      Matrix.GeneralLinearGroup.semisimpleClass 2
        {Units.mk0 (2 : ℂ) two_ne_zero, (Units.mk0 (2 : ℂ) two_ne_zero)⁻¹} := by
  have h2 : Real.sqrt (((4 : ℕ+) : ℕ) : ℝ) = 2 := by
    rw [show (((4 : ℕ+) : ℕ) : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold ArthurGLData.satakeFamily
  congr 1
  rw [Multiset.singleton_bind, ArthurGLData.satakeEigenvalues, Multiset.singleton_bind,
    show Multiset.range ((2 : ℕ+) : ℕ) = {0, 1} from rfl]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, one_mul]
  congr 2 <;> apply Units.ext <;>
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_inv_eq_inv_val, h2] <;>
    norm_num

/-- The θ-stable pair `μ ⊞ μ^∨` lies in `Ψ̃` (local `Ψ(GL(2))`) but not in `Ψ̃_2` (`J ≠ ∅`). -/
theorem selfDualParams_pair :
    (⟨{(true, 1), (false, 1)}, rfl⟩ : boolData.Param 2) ∈ boolData.selfDualParams 2 ∧
      (⟨{(true, 1), (false, 1)}, rfl⟩ : boolData.Param 2) ∉ boolData.squareIntegrableParams 2 :=
  ⟨show ((false, (1 : ℕ+)) ::ₘ (true, 1) ::ₘ 0) = (true, 1) ::ₘ (false, 1) ::ₘ 0 from
    Multiset.cons_swap _ _ _,
    by rintro ⟨-, h⟩
       exact absurd (h (true, 1) (show (true, (1 : ℕ+)) ∈ (true, (1 : ℕ+)) ::ₘ (false, 1) ::ₘ 0 from
         Multiset.mem_cons_self _ _)) (Bool.not_ne_self true)⟩

/-- `Ψ̃_prim ⊊ Ψ̃_2`: `μ ⊠ ν_2` (`μ` self-dual of `GL(1)`) is in `Ψ̃_2` but is not primitive. -/
theorem squareIntegrableParams_speh :
    (⟨{((), 2)}, rfl⟩ : unitData.Param 2) ∈ unitData.squareIntegrableParams 2 ∧
      (⟨{((), 2)}, rfl⟩ : unitData.Param 2) ∉ unitData.primitiveParams 2 := by
  refine ⟨⟨Multiset.nodup_singleton _, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨μ, h, -⟩
  have := congrArg Prod.snd (Multiset.singleton_inj.1 h)
  dsimp only at this
  exact absurd this (by decide)

/-- `μ ⊠ ν_2` (`μ` of `GL(1)`) has rank `2`: it is not in `Ψ⁺(GL(1))`. -/
theorem plusParam_speh_rank : ¬ ∃ ψ : unitData.PlusParam 1, ψ.1 = {(((), 0), 2)} := by
  rintro ⟨ψ, h⟩
  have h2 := ψ.2
  rw [h, Multiset.map_singleton, Multiset.sum_singleton] at h2
  exact absurd h2 (by decide)

/-- `μ ⊗ |det|^{1/2}` alone is not θ-stable; `μ ⊗ |det|^0` is. -/
theorem plusSelfDualParams_half :
    (⟨{(((), 1 / 2), 1)}, rfl⟩ : unitData.PlusParam 1) ∉ unitData.plusSelfDualParams 1 ∧
      (⟨{(((), 0), 1)}, rfl⟩ : unitData.PlusParam 1) ∈ unitData.plusSelfDualParams 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · change Multiset.map _ {(((), (1 / 2 : ℝ)), (1 : ℕ+))} = {(((), 1 / 2), 1)} at h
    erw [Multiset.map_singleton, Multiset.singleton_inj] at h
    have := congrArg (fun x : (Unit × ℝ) × ℕ+ => x.1.2) h
    norm_num at this
  · change Multiset.map _ {(((), (0 : ℝ)), (1 : ℕ+))} = {(((), 0), 1)}
    erw [Multiset.map_singleton]
    simp only [neg_zero]

/-- For every `x`, the θ-pair `(μ ⊗ |det|^x) ⊞ (μ^∨ ⊗ |det|^{-x})` lies in `Ψ̃⁺`. -/
theorem plusSelfDualParams_pair (x : ℝ) : plusPair x ∈ boolData.plusSelfDualParams 2 := by
  change Multiset.map _ (((true, x), (1 : ℕ+)) ::ₘ {((false, -x), 1)}) =
    ((true, x), 1) ::ₘ {((false, -x), 1)}
  rw [Multiset.map_cons, Multiset.map_singleton, neg_neg]
  exact Multiset.cons_swap _ _ _

/-- The pair with `x = 1`, as an element of `Ψ̃⁺`. -/
def pairParam : boolData.plusSelfDualParams 2 := ⟨plusPair 1, plusSelfDualParams_pair 1⟩

/-- `ψ_t` scales the exponents: the pair `(±1)` goes to `(±t)`. -/
theorem scaleExponents_pair (t : ℝ) :
    (boolData.scaleExponents t pairParam).1.1 = {((true, t), 1), ((false, -t), 1)} := by
  change Multiset.map _ (((true, (1 : ℝ)), (1 : ℕ+)) ::ₘ {((false, -1), 1)}) = _
  rw [Multiset.map_cons, Multiset.map_singleton, mul_one, mul_neg, mul_one]
  rfl

/-- The test character at the unitary twists of the pair: `Σ y_j² = 2 t²`. -/
theorem sqCharacter_scale (t : ℝ) :
    sqCharacter () (boolData.scaleExponents t pairParam) = 2 * (t : ℂ) ^ 2 := by
  rw [sqCharacter, scaleExponents_pair, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Complex.ofReal_neg,
    neg_sq, two_mul]

/-- The entire continuation `z ↦ -2 z²` of the test character along the pair. -/
theorem sqCharacter_continuation : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
    ∀ t : ℝ, F (t * Complex.I) = sqCharacter () (boolData.scaleExponents t pairParam) :=
  ⟨fun z => -2 * z ^ 2, by fun_prop, fun t => by
    dsimp only
    rw [sqCharacter_scale, mul_pow, Complex.I_sq]
    ring⟩

/-- Existence and uniqueness of the continuation `continuedCharacter` chooses, and its value is
that of any continuation. -/
theorem continuedCharacter_existsUnique (D : ArthurGLData.{0}) {N : ℕ} {Hf : Type}
    (χ : Hf → D.plusSelfDualParams N → ℂ) (f : Hf) (ψ : D.plusSelfDualParams N)
    (h : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ t : ℝ, F (t * Complex.I) = χ f (D.scaleExponents t ψ)) :
    (∃! F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ t : ℝ, F (t * Complex.I) = χ f (D.scaleExponents t ψ)) ∧
    ∀ F : ℂ → ℂ, Differentiable ℂ F →
      (∀ t : ℝ, F (t * Complex.I) = χ f (D.scaleExponents t ψ)) →
        ArthurParameter.continuedCharacter D χ f ψ h = F 1 := by
  have huniq : ∀ F G : ℂ → ℂ, Differentiable ℂ F →
      (∀ t : ℝ, F (t * Complex.I) = χ f (D.scaleExponents t ψ)) → Differentiable ℂ G →
      (∀ t : ℝ, G (t * Complex.I) = χ f (D.scaleExponents t ψ)) → F = G :=
    fun F G hF hFt hG hGt =>
      entire_eq_of_eq_on_imaginary hF hG fun t => (hFt t).trans (hGt t).symm
  refine ⟨?_, fun F hF hFt => ?_⟩
  · obtain ⟨F, hF, hFt⟩ := h
    exact ⟨F, ⟨hF, hFt⟩, fun G ⟨hG, hGt⟩ => huniq G F hG hGt hF hFt⟩
  · exact congrFun (huniq _ F h.choose_spec.1 h.choose_spec.2 hF hFt) 1

/-- At a parameter with all exponents `x = 0`, the continued character is the tempered one. -/
theorem continuedCharacter_of_exponent_zero (D : ArthurGLData.{0}) {N : ℕ} {Hf : Type}
    (χ : Hf → D.plusSelfDualParams N → ℂ) (f : Hf) (ψ : D.plusSelfDualParams N)
    (h0 : ∀ e ∈ ψ.1.1, e.1.2 = 0)
    (h : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ t : ℝ, F (t * Complex.I) = χ f (D.scaleExponents t ψ)) :
    ArthurParameter.continuedCharacter D χ f ψ h = χ f ψ := by
  have hψ : ∀ t : ℝ, D.scaleExponents t ψ = ψ := by
    intro t
    apply Subtype.ext; apply Subtype.ext
    change Multiset.map (fun x => ((x.1.1, t * x.1.2), x.2)) ψ.1.1 = ψ.1.1
    conv_rhs => rw [← Multiset.map_id ψ.1.1]
    exact Multiset.map_congr rfl fun e he =>
      Prod.ext (Prod.ext rfl (by simp only [h0 e he, mul_zero, id])) rfl
  exact (continuedCharacter_existsUnique D χ f ψ h).2 (fun _ => χ f ψ) (differentiable_const _)
    fun t => by rw [hψ]

/-- For the θ-pair with `x = ±1` and `f̃_{G̃}(ψ_{it}) = 2 t²`, the continued value is `-2`, not
the tempered formula `2 x² = 2` read at the real exponents. -/
theorem continuedCharacter_pair :
    ArthurParameter.continuedCharacter boolData sqCharacter () pairParam
      sqCharacter_continuation = -2 := by
  rw [(continuedCharacter_existsUnique boolData sqCharacter () pairParam
    sqCharacter_continuation).2 (fun z => -2 * z ^ 2) (by fun_prop) fun t => by
      rw [sqCharacter_scale, mul_pow, Complex.I_sq]; ring]
  norm_num

/-- `w ∉ ᴸG'` for `s = diag(1, -1)`: `Ĝ' ⊆ Cent(s)` excludes the antidiagonal. -/
theorem wAnti_not_mem_descentLGroup :
    (wAnti, ()) ∉ ArthurParameter.descentLGroup (⊤ : Subgroup (GL (Fin 2) ℂ × Unit))
      (1 : Unit →* (⊤ : Subgroup (GL (Fin 2) ℂ × Unit))) sDiag := by
  intro h
  rw [ArthurParameter.descentLGroup, MonoidHom.range_one, Subgroup.map_bot, sup_bot_eq] at h
  obtain ⟨y, hy, hyw⟩ := Subgroup.mem_map.1 h
  obtain ⟨z, -, rfl⟩ := Subgroup.mem_map.1 hy
  have hc := Subgroup.mem_centralizer_singleton_iff.1 z.2.1
  have hz : (z : GL (Fin 2) ℂ) = wAnti := congrArg Prod.fst hyw
  rw [hz] at hc
  have := congrArg (fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hc
  norm_num [wAnti, sDiag, Matrix.mul_fin_two] at this

/-- `ψ_G'`'s component `Ĝ'` lies in `ᴸG'`. -/
theorem component_mem_descentLGroup {N : ℕ} {Γ H : Type*} [Group Γ] [Group H]
    (L : Subgroup (GL (Fin N) ℂ × Γ)) (ψG : H →* L) (s : GL (Fin N) ℂ)
    (x : Subgroup.connectedComponentOfOne
      ↥(Subgroup.centralizer {s} ⊓ L.comap (MonoidHom.inl _ Γ))) :
    ((x.1.1 : GL (Fin N) ℂ), (1 : Γ)) ∈ ArthurParameter.descentLGroup L ψG s :=
  Subgroup.mem_sup_left (Subgroup.mem_map_of_mem _ (Subgroup.mem_map_of_mem _ x.2))

/-- Degenerate `s' = 1`: `Cent(1, Ĝ) = Ĝ`, so `ᴸG'` contains all of `Ĝ° × 1`. -/
theorem descentLGroup_one {N : ℕ} {Γ H : Type*} [Group Γ] [Group H]
    (L : Subgroup (GL (Fin N) ℂ × Γ)) (ψG : H →* L)
    (x : Subgroup.connectedComponentOfOne ↥(L.comap (MonoidHom.inl _ Γ))) :
    ((x.1.1 : GL (Fin N) ℂ), (1 : Γ)) ∈ ArthurParameter.descentLGroup L ψG 1 := by
  let f : ↥(L.comap (MonoidHom.inl _ Γ)) →*
      ↥(Subgroup.centralizer {(1 : GL (Fin N) ℂ)} ⊓ L.comap (MonoidHom.inl _ Γ)) :=
    Subgroup.inclusion (le_inf (fun g _ => Subgroup.mem_centralizer_singleton_iff.2
      (by rw [one_mul, mul_one])) le_rfl)
  have hf : Continuous f := continuous_induced_rng.2 continuous_subtype_val
  have hx : f x.1 ∈ connectedComponent (f 1) :=
    hf.image_connectedComponent_subset 1 ⟨x.1, x.2, rfl⟩
  rw [map_one] at hx
  exact component_mem_descentLGroup L ψG 1 ⟨f x.1, hx⟩

/-- `ψ'` is `ψ_G` with codomain restricted to `ᴸG'` (Mathlib's `codRestrict`). -/
theorem descentParameter_eq_codRestrict {N : ℕ} {Γ H : Type*} [Group Γ] [Group H]
    (L : Subgroup (GL (Fin N) ℂ × Γ)) (ψG : H →* L) (s : GL (Fin N) ℂ)
    (h : ∀ x, L.subtype (ψG x) ∈ ArthurParameter.descentLGroup L ψG s) :
    ArthurParameter.descentParameter L ψG s = MonoidHom.codRestrict (L.subtype.comp ψG) _ h :=
  rfl

/-- `ξ' ∘ ψ_{G'} = ψ_G`. -/
theorem subtype_comp_descentParameter {N : ℕ} {Γ H : Type*} [Group Γ] [Group H]
    (L : Subgroup (GL (Fin N) ℂ × Γ)) (ψG : H →* L) (s : GL (Fin N) ℂ) :
    (ArthurParameter.descentLGroup L ψG s).subtype.comp (ArthurParameter.descentParameter L ψG s)
      = L.subtype.comp ψG := rfl

variable {O P : Type*} [Group O] [MulAction O P]

/-- The orbit of a unitary `π` is in `Π̃_unit` (Mathlib's `Quotient.mk` of the orbit relation). -/
theorem mk_mem_unitaryOrbits (U : Set P) (p : P) (hp : p ∈ U) :
    (Quotient.mk _ p : MulAction.orbitRel.Quotient O P) ∈ ArthurParameter.unitaryOrbits U :=
  Set.mem_image_of_mem _ hp

/-- `Π̃_{fin,unit}` is Mathlib's `Finsupp.supported` on `Π̃_unit`. -/
theorem unitaryCombinations_eq_supported (U : Set P) :
    ArthurParameter.unitaryCombinations (O := O) U =
      Finsupp.supported ℕ ℕ (ArthurParameter.unitaryOrbits (O := O) U) := rfl

/-- With no unitary representations, `Π̃_{fin,unit}` contains no orbit `p` (only `0`). -/
theorem single_not_mem_unitaryCombinations_empty (p : MulAction.orbitRel.Quotient O P) :
    Finsupp.single p 1 ∉ ArthurParameter.unitaryCombinations (O := O) (∅ : Set P) := by
  simp only [ArthurParameter.unitaryCombinations, ArthurParameter.unitaryOrbits, Set.image_empty,
    Finsupp.supported_empty, Submodule.mem_bot, Finsupp.single_eq_zero, one_ne_zero,
    not_false_eq_true]

/-- `f_G(2 p) = 2 f_G(p)`. -/
theorem characterPairing_single {Hf : Type*} [AddCommGroup Hf] [Module ℂ Hf]
    (t : Hf →ₗ[ℂ] MulAction.orbitRel.Quotient O P → ℂ) (p : MulAction.orbitRel.Quotient O P)
    (f : Hf) : ArthurParameter.characterPairing t (Finsupp.single p 2) f = 2 * t f p := by
  rw [ArthurParameter.characterPairing, Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_smul])]
  simp only [Nat.cast_ofNat, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_proj, Function.eval, smul_eq_mul]

/-- The pairing is Mathlib's `Finsupp.sum` of the coefficients against `f_G`. -/
theorem characterPairing_eq_sum {Hf : Type*} [AddCommGroup Hf] [Module ℂ Hf]
    (t : Hf →ₗ[ℂ] MulAction.orbitRel.Quotient O P → ℂ)
    (π : MulAction.orbitRel.Quotient O P →₀ ℕ) :
    ArthurParameter.characterPairing t π =
      Finsupp.sum π fun p n => (n : ℂ) • (LinearMap.proj p ∘ₗ t) := rfl

/-- `I_P^G(σ_λ)` uses `e^{⟨λ + ρ_P, H_M⟩}`: for `M = G = ℤ`, `H_M(n) = n`, `ρ_P = id`, `λ = 0`,
the constant `1` is not in the packet member (`1 = e · 1` fails). -/
theorem inducedPacket_rhoP :
    ContinuousMap.const _ (1 : ℂ) ∉ repSubmodule (ArthurParameter.inducedPacket
      (MonoidHom.id (Multiplicative ℤ)) {1} intHM LinearMap.id 0
      (fun _ : Unit => (1 : Representation ℂ (Multiplicative ℤ) ℂ)) ()) := by
  rintro ⟨h, -⟩
  have h1 := h (Multiplicative.ofAdd 1) 1 rfl 1
  simp only [intHM, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, Int.coe_castAddHom,
    Int.cast_one, zero_add, LinearMap.id_apply, MonoidHom.one_apply, Module.End.one_apply,
    smul_eq_mul, mul_one, ContinuousMap.const_apply] at h1
  have he : Real.exp 1 = 1 := by exact_mod_cast h1.symm
  exact one_ne_zero (Real.exp_eq_one_iff 1 |>.1 he)

/-- Degenerate `λ = -ρ_P`: the twist is trivial and the constant `1` is in the packet member. -/
theorem inducedPacket_neg_rhoP :
    ContinuousMap.const _ (1 : ℂ) ∈ repSubmodule (ArthurParameter.inducedPacket
      (MonoidHom.id (Multiplicative ℤ)) {1} intHM LinearMap.id (-LinearMap.id)
      (fun _ : Unit => (1 : Representation ℂ (Multiplicative ℤ) ℂ)) ()) :=
  ⟨fun _ _ _ _ => by
    simp only [neg_add_cancel, LinearMap.zero_apply, Real.exp_zero, Complex.ofReal_one,
      one_smul, MonoidHom.one_apply, Module.End.one_apply, ContinuousMap.const_apply],
    .of_isOpen (K := ⊤) isOpen_univ fun _ _ _ => rfl⟩

end

end ArthurClassificationLocalSanity
