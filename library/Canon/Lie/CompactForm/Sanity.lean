/-
Tests for simply connected compact forms and their highest weight representations.
-/
import Canon.Lie.CompactForm
import Canon.Lemmas.AdditionalLemmas.CompactFormMap
import Canon.Lemmas.FurtherTheory.CompactFormModules
import Canon.Lemmas.FurtherTheory.CompactFormWeights
import Canon.Lemmas.Lie.HighestWeightMatrix
import Canon.Lemmas.Lie.Sl2Irrep
import Canon.Lemmas.Lie.Sl2Roots
import Canon.Lemmas.Lie.SU2Standard
import Canon.Lemmas.Gauge.Serre
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.Gauge.RotationGroup
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Gauge.ScalarMonoids
import Canon.Lemmas.Lie.HighestWeightCharacter.MatrixForm
import Canon.Lemmas.Lie.MatrixGroup.ExpChart
import Canon.Lemmas.Lie.MatrixGroup.CompactForm
import Canon.Lemmas.Lie.MatrixGroup.CompactFormExists
import Canon.Lemmas.Lie.MatrixGroup.ConnectedGenerated
import Canon.Lemmas.Gauge.SpecialLinearTwo
import Canon.Lemmas.Gauge.SpecialUnitaryConnected
import Canon.Lemmas.FurtherNotions.CompactFormUnique
import Canon.Lemmas.FurtherNotions.SemisimpleClosed
import Canon.Lemmas.Lie.StandardParabolic
import Canon.Lemmas.LieAlgebra.Classification.ClassicalA
import Canon.Lemmas.LieSuper.SlTrace.Simple
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Tests for `Canon.Lie.CompactForm`

* `SU(2)` with the inclusion of `sl₂` is a simply connected compact form of `sl₂`; the trivial
  group is not, and `SO(3)`, which is not simply connected, is one of no Lie algebra; neither is
  the monoid `[0, 1]`, whose `0` is not invertible, nor the group of positive reals, which is not
  compact.  `SU(2)` is not one of the zero Lie algebra, nor one of `sl₂` through minus the
  inclusion.
* Every complex semisimple Lie algebra has a simply connected compact form, and any two of its
  forms are isomorphic topological groups.
* The matrices of a compact form need not be unitary.
* Every compact form is closed under inverses.
* In every compact form the Lie algebra of the group is a real form of `g`: it meets `i` times
  itself in zero, every element of `g` is `y + i z` for one pair in it, and its real dimension is
  the complex dimension of `g`.
* A finite-dimensional highest weight representation of `g` is irreducible.
* For a simply connected compact form a highest weight representation is the same as an
  irreducible continuous representation of the group with a highest weight vector.
* For every semisimple `g` a representation has one differential and one highest weight `μ`: its
  other weights are strictly lower, and the vectors of weight `μ` are multiples of one.
* The group is a connected group and the differential complex linear: there is none for the
  determinant on the unitary matrices of determinant `±1`, none for the inclusion of the cone
  over `SU(2)`, which contains `0`, and none for `A ↦ Ā` on `SL(2, ℂ)`.
* The weights are integral on the group, so on the rotation group `SO(3)`, whose complexified Lie
  algebra is `sl₂`, no representation has an odd highest weight: spin does not integrate.
* The identification and continuity are part of a highest weight representation: there is none
  for `SU(2)` through minus the inclusion of `sl₂`, none for the trivial group through the
  inclusion or through zero, and none that is a
  discontinuous sign on the rational similitudes, a group that is not connected.
* For a group with a complex Lie algebra the span adds nothing: with `e` positive the inclusion of
  `SL(2, ℂ)`, a holomorphic representation, has the highest weight `ϖ`.
* For `sl₂` with `e` positive the standard representation of `SU(2)` is irreducible with the
  highest weight `ϖ` and no other weight is its highest weight; the trivial representation has
  the highest weight `0` on the line and none on `ℂ²`; the zero space carries no such
  representation.
* The highest weights on a simply connected compact form are exactly the dominant integral
  weights, every irreducible continuous representation of it has exactly one, and two
  representations with the same one are isomorphic; continuity and irreducibility of the group's
  action follow from the highest weight of the differential.
* On a space of any dimension, as in Definition 9.4, the irreducible highest weight modules with
  dominant highest weight are exactly the differentials of the representations of the group.
* For each `m` the representations of `SU(2)` with highest weight `m ϖ` have dimension `m + 1`
  and one exists; `ℂ³` is a representation of `SO(3)` with highest weight `2` on `h`.
* In every rank the standard representation of `SU(n)` has the first fundamental weight as its
  highest weight, and the complex conjugate one the last.
-/

noncomputable section

open LieModule Module Matrix
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.IsKilling

namespace CompactFormSanity

open Sl2Chevalley SpecialLinear

/-- The inclusion of `sl₂` in the `2 × 2` matrices. -/
def incl : sl (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  (sl (Fin 2) ℂ).toSubmodule.subtype

/-- The inclusion sends an element to its matrix. -/
theorem incl_apply (x : sl (Fin 2) ℂ) : incl x = x.val :=
  rfl

/-- `SU(2)` is a simply connected compact form of `sl₂`. -/
theorem isSimplyConnectedCompactForm_specialUnitaryGroup_two :
    IsSimplyConnectedCompactForm (specialUnitaryGroup (Fin 2) ℂ) incl where
  isUnit := fun _ hg => Gauge.isUnit_of_mem_specialUnitaryGroup hg
  isCompact := Gauge.isCompact_specialUnitaryGroup
  simplyConnectedSpace := Gauge.simplyConnectedSpace_specialUnitaryGroup_two
  map_lie := fun x y => by simp [incl_apply, Ring.lie_def]
  injective := Subtype.val_injective
  range_eq := by
    ext M
    rw [Gauge.mem_span_lieAlgebra_specialUnitaryGroup_two, incl, Submodule.range_subtype]
    rfl

/-- The matrices of a compact form need not be unitary: an invertible matrix that is not unitary
conjugates `SU(2)` to another simply connected compact form of `sl₂`. -/
theorem exists_isSimplyConnectedCompactForm_not_unitary :
    ∃ (G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) (φ : sl (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      IsSimplyConnectedCompactForm G φ ∧ ∃ g ∈ G, g ∉ unitaryGroup (Fin 2) ℂ := by
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨!![2, 0; 0, 1], !![2⁻¹, 0; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
  refine ⟨_, _, AdditionalLemmas.CompactForm.isSimplyConnectedCompactForm_map
    isSimplyConnectedCompactForm_specialUnitaryGroup_two
    (MulSemiringAction.toAlgEquiv ℂ _ (ConjAct.toConjAct u)),
    _, ⟨!![0, 1; -1, 0], ?_, rfl⟩, fun h => ?_⟩
  · rw [SetLike.mem_coe, mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, by simp [det_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [star_eq_conjTranspose, mul_apply, Fin.sum_univ_two]
  · have h1 := congrFun (congrFun ((mem_unitaryGroup_iff).1 h) 0) 0
    simp [ConjAct.units_smul_def, u, star_eq_conjTranspose, mul_apply, Fin.sum_univ_two] at h1
    norm_num [map_ofNat] at h1

/-- The trivial group is not a compact form of `sl₂`. -/
theorem not_isSimplyConnectedCompactForm_bot
    (φ : sl (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ IsSimplyConnectedCompactForm (⊥ : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) φ := by
  intro hG
  have h1 : φ (h ℂ) ∈ LinearMap.range φ := ⟨_, rfl⟩
  rw [hG.range_eq, Gauge.lieAlgebra_bot, Submodule.span_singleton_eq_bot.2 rfl,
    Submodule.mem_bot, map_eq_zero_iff φ hG.injective] at h1
  have h2 := congrArg (fun x : sl (Fin 2) ℂ => x.val 0 0) h1
  rw [← coe_hCartan, hCartan_val] at h2
  simp at h2

/-- `SO(3)`, which is not simply connected, is a simply connected compact form of no Lie
algebra. -/
theorem not_isSimplyConnectedCompactForm_specialOrthogonalGroup_three {L : Type*} [LieRing L]
    [LieAlgebra ℂ L] (φ : L →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ) :
    ¬ IsSimplyConnectedCompactForm ((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) φ :=
  fun hG => Gauge.not_simplyConnectedSpace_map_specialOrthogonalGroup_three hG.simplyConnectedSpace

/-- The monoid of the reals in `[0, 1]` is compact, simply connected and has the Lie algebra zero,
but it is no compact form of the zero Lie algebra: its element `0` is not invertible. -/
theorem not_isSimplyConnectedCompactForm_unitInterval
    (φ : Matrix (Fin 0) (Fin 0) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ) :
    ¬ IsSimplyConnectedCompactForm Gauge.unitIntervalMonoid φ := fun hG =>
  not_isUnit_zero (hG.isUnit 0 ⟨by simp, by simp, by simp⟩)

/-- The group of positive reals is simply connected and its complexified Lie algebra is that of
all scalars, but it is no compact form of it: it is not compact. -/
theorem not_isSimplyConnectedCompactForm_positiveReal :
    ¬ IsSimplyConnectedCompactForm Gauge.positiveRealMonoid
      (LinearMap.id : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ) := fun hG =>
  Gauge.not_isCompact_positiveRealMonoid hG.isCompact

/-- `SU(2)` is not a compact form of `sl₂` through minus the inclusion, which does not take
brackets to commutators. -/
theorem not_isSimplyConnectedCompactForm_neg :
    ¬ IsSimplyConnectedCompactForm (specialUnitaryGroup (Fin 2) ℂ) (-incl) := by
  intro hG
  have h1 := congrFun (congrFun (hG.map_lie (e ℂ) (f ℂ)) 0) 0
  simp [incl_apply, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, e_val, f_val] at h1
  norm_num at h1

/-- `SU(2)` is not a compact form of the zero Lie algebra. -/
theorem not_isSimplyConnectedCompactForm_specialUnitaryGroup_two_zero
    (φ : Matrix (Fin 0) (Fin 0) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ IsSimplyConnectedCompactForm (specialUnitaryGroup (Fin 2) ℂ) φ := by
  intro hG
  have h1 : (h ℂ).val ∈ LinearMap.range φ := by
    rw [hG.range_eq, ← isSimplyConnectedCompactForm_specialUnitaryGroup_two.range_eq]
    exact ⟨h ℂ, rfl⟩
  obtain ⟨x, hx⟩ := h1
  rw [Subsingleton.elim x 0, map_zero] at hx
  exact one_ne_zero ((h_val ℂ).1.symm.trans (congrFun (congrFun hx.symm 0) 0))

/-- Every complex semisimple Lie algebra has a simply connected compact form. -/
theorem exists_isSimplyConnectedCompactForm (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [IsKilling ℂ L] [FiniteDimensional ℂ L] :
    ∃ (k : ℕ) (G : Submonoid (Matrix (Fin k) (Fin k) ℂ)) (φ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ),
      IsSimplyConnectedCompactForm G φ :=
  LieAlgebra.IsKilling.exists_isSimplyConnectedCompactForm L

/-- The simply connected compact form of a complex semisimple Lie algebra is unique: any two of
them are isomorphic topological groups. -/
theorem nonempty_continuousMulEquiv {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
    [FiniteDimensional ℂ L] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {G' : Submonoid (Matrix m m ℂ)}
    {ψ : L →ₗ[ℂ] Matrix m m ℂ} (hG : IsSimplyConnectedCompactForm G φ)
    (hG' : IsSimplyConnectedCompactForm G' ψ) : Nonempty (G ≃ₜ* G') :=
  let ⟨_, e, _⟩ := FurtherNotions.CompactForm.exists_continuousMulEquiv hG hG'
  ⟨e⟩

/-- The differential is unique: two matrices with the same one-parameter group are equal. -/
theorem eq_of_exp_smul_eq {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hAB : ∀ t : ℝ, NormedSpace.exp (t • A) = NormedSpace.exp (t • B)) : A = B := by
  have hA := hasDerivAt_exp_smul_const A (0 : ℝ)
  have hB := hasDerivAt_exp_smul_const B (0 : ℝ)
  rw [funext hAB] at hA
  simpa using hA.unique hB

section General

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- The monoid of a compact form is a group: every element has a two-sided inverse in it. -/
theorem exists_inv_mem (hG : IsSimplyConnectedCompactForm G φ) {g : Matrix n n ℂ} (hg : g ∈ G) :
    ∃ h ∈ G, h * g = 1 ∧ g * h = 1 :=
  Gauge.exists_inv_mem_of_isCompact hG.isUnit hG.isCompact hg

/-- In a compact form no `X ≠ 0` has both `X` and `i X` in the Lie algebra of the group: the
bounded entire function `exp (z X)` is constant. -/
theorem eq_zero_of_mem_of_I_smul_mem (hG : IsSimplyConnectedCompactForm G φ) {X : Matrix n n ℂ}
    (hX : X ∈ Gauge.lieAlgebra G) (hIX : Complex.I • X ∈ Gauge.lieAlgebra G) : X = 0 := by
  have hd : Differentiable ℂ fun z : ℂ => NormedSpace.exp (z • X) :=
    fun z => (hasDerivAt_exp_smul_const X z).differentiableAt
  have hb : Bornology.IsBounded (Set.range fun z : ℂ => NormedSpace.exp (z • X)) := by
    refine hG.isCompact.isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    have hz : z • X = (z.re : ℝ) • X + (z.im : ℝ) • (Complex.I • X) := by
      conv_lhs => rw [← Complex.re_add_im z, add_smul, mul_smul]
      simp [Complex.coe_smul]
    show NormedSpace.exp (z • X) ∈ (G : Set (Matrix n n ℂ))
    rw [hz, Matrix.exp_add_of_commute _ _
      ((((Commute.refl X).smul_right Complex.I).smul_right z.im).smul_left z.re)]
    exact mul_mem (hX _) (hIX _)
  have hc : ∀ z : ℂ, NormedSpace.exp (z • X) = 1 := fun z => by
    rw [hd.apply_eq_apply_of_bounded hb z 0, zero_smul, NormedSpace.exp_zero]
  refine eq_of_exp_smul_eq fun t => ?_
  rw [smul_zero, NormedSpace.exp_zero, ← hc (t : ℂ), Complex.coe_smul]

/-- In a compact form the elements mapped into the Lie algebra of the group form a real subspace
whose complex span is all of `g`. -/
theorem exists_real_subspace (hG : IsSimplyConnectedCompactForm G φ) :
    ∃ K : Submodule ℝ L, (∀ x, x ∈ K ↔ φ x ∈ Gauge.lieAlgebra G) ∧
      Submodule.span ℂ (K : Set L) = ⊤ := by
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hG.isCompact.isClosed
  refine ⟨𝔤.comap (φ.restrictScalars ℝ), fun x => h𝔤 _, ?_⟩
  refine Submodule.map_injective_of_injective hG.injective ?_
  rw [Submodule.map_span, Submodule.map_top, hG.range_eq]
  congr 1
  ext X
  refine ⟨?_, fun hX => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (h𝔤 _).1 hx
  · obtain ⟨x, rfl⟩ := (hG.range_eq ▸ Submodule.subset_span hX : X ∈ LinearMap.range φ)
    exact ⟨x, (h𝔤 _).2 hX, rfl⟩

/-- A compact form complexifies to all of `g`: every element is `y + i z` for exactly one pair
`y`, `z` mapped into the Lie algebra of the group. -/
theorem existsUnique_add_I_smul (hG : IsSimplyConnectedCompactForm G φ) (x : L) :
    ∃! p : L × L, (φ p.1 ∈ Gauge.lieAlgebra G ∧ φ p.2 ∈ Gauge.lieAlgebra G) ∧
      x = p.1 + Complex.I • p.2 := by
  obtain ⟨K, hK, hspan⟩ := exists_real_subspace hG
  let S : Submodule ℂ L :=
    { carrier := {x | ∃ y ∈ K, ∃ z ∈ K, x = y + Complex.I • z}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
      add_mem' := by
        rintro _ _ ⟨y, hy, z, hz, rfl⟩ ⟨y', hy', z', hz', rfl⟩
        exact ⟨y + y', add_mem hy hy', z + z', add_mem hz hz', by rw [smul_add]; abel⟩
      smul_mem' := by
        rintro c _ ⟨y, hy, z, hz, rfl⟩
        refine ⟨c.re • y - c.im • z, sub_mem (K.smul_mem _ hy) (K.smul_mem _ hz),
          c.re • z + c.im • y, add_mem (K.smul_mem _ hz) (K.smul_mem _ hy), ?_⟩
        simp only [← Complex.coe_smul]
        match_scalars <;> simp [Complex.ext_iff] }
  have hx : x ∈ S := by
    have : Submodule.span ℂ (K : Set L) ≤ S := Submodule.span_le.2
      fun y hy => ⟨y, hy, 0, zero_mem _, by simp⟩
    exact this (hspan ▸ Submodule.mem_top)
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  refine ⟨(y, z), ⟨⟨(hK y).1 hy, (hK z).1 hz⟩, rfl⟩, ?_⟩
  rintro ⟨y', z'⟩ ⟨⟨hy', hz'⟩, he⟩
  rw [← hK] at hy' hz'
  have hw : y - y' = Complex.I • (z' - z) := by
    rw [smul_sub]
    linear_combination (norm := abel) he
  have h0 : φ (z' - z) = 0 := by
    refine eq_zero_of_mem_of_I_smul_mem hG ((hK _).1 (sub_mem hz' hz)) ?_
    rw [← map_smul, ← hw]
    exact (hK _).1 (sub_mem hy hy')
  have hzz : z' - z = 0 := (map_eq_zero_iff φ hG.injective).1 h0
  rw [hzz, smul_zero, sub_eq_zero] at hw
  exact Prod.ext hw.symm (sub_eq_zero.1 hzz)

/-- The real dimension of the Lie algebra of a compact form is the complex dimension of `g`. -/
theorem finrank_realForm [FiniteDimensional ℂ L] (hG : IsSimplyConnectedCompactForm G φ)
    (K : Submodule ℝ L) (hK : ∀ x, x ∈ K ↔ φ x ∈ Gauge.lieAlgebra G) :
    finrank ℝ K = finrank ℂ L := by
  let e : K × K →ₗ[ℝ] L :=
    { toFun := fun p => (p.1 : L) + Complex.I • (p.2 : L)
      map_add' := fun p q => by simp [smul_add]; abel
      map_smul' := fun r p => by simp [smul_add, smul_comm r Complex.I] }
  have he : Function.Bijective e := by
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · obtain ⟨u, -, hu⟩ := existsUnique_add_I_smul hG (e p)
      have h1 := hu (p.1.1, p.2.1) ⟨⟨(hK _).1 p.1.2, (hK _).1 p.2.2⟩, rfl⟩
      have h2 := hu (q.1.1, q.2.1) ⟨⟨(hK _).1 q.1.2, (hK _).1 q.2.2⟩, h⟩
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (h1.trans h2.symm)
      exact Prod.ext (Subtype.ext h3) (Subtype.ext h4)
    · obtain ⟨⟨y, z⟩, ⟨⟨hy, hz⟩, rfl⟩, -⟩ := existsUnique_add_I_smul hG x
      exact ⟨(⟨y, (hK y).2 hy⟩, ⟨z, (hK z).2 hz⟩), rfl⟩
  have : Module.Finite ℝ L := Module.Finite.trans ℂ L
  have h := (LinearEquiv.ofBijective e he).finrank_eq
  rw [finrank_prod, finrank_real_of_complex] at h
  omega

end General

section Highest

open UniversalEnvelopingAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {k : ℕ}
  {π : G →* Matrix (Fin k) (Fin k) ℂ} {μ : Dual ℂ H}

/-- The differential of a representation is unique. -/
theorem differential_unique (hπ : IsHighestWeightRepresentation H b φ π μ)
    {ρ ρ' : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ}
    (hρ : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
      π ⟨NormedSpace.exp (t • φ x), hx t⟩ = NormedSpace.exp (t • ρ x))
    (hρ' : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
      π ⟨NormedSpace.exp (t • φ x), hx t⟩ = NormedSpace.exp (t • ρ' x)) : ρ = ρ' := by
  refine LinearMap.ext fun x => ?_
  have hle : Submodule.span ℂ (Gauge.lieAlgebra G) ≤ (LinearMap.eqLocus ρ ρ').map φ := by
    refine Submodule.span_le.2 fun X hX => ?_
    obtain ⟨y, rfl⟩ := (hπ.range_eq ▸ Submodule.subset_span hX : X ∈ LinearMap.range φ)
    exact ⟨y, eq_of_exp_smul_eq fun t => (hρ y hX t).symm.trans (hρ' y hX t), rfl⟩
  obtain ⟨y, hy, hyx⟩ := hle (by rw [← hπ.range_eq]; exact ⟨x, rfl⟩)
  exact hπ.injective hyx ▸ hy

/-- The weights of the differential are the highest weight, of multiplicity one, and weights
strictly lower in the sum of the positive coroots. -/
theorem weights (hπ : IsHighestWeightRepresentation H b φ π μ) :
    ∃ (ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (v : Fin k → ℂ),
      (∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
        π ⟨NormedSpace.exp (t • φ x), hx t⟩ = NormedSpace.exp (t • ρ x)) ∧
      v ≠ 0 ∧ (∀ h : H, (ρ (h : L)).mulVec v = μ h • v) ∧
      ∀ (ν : Dual ℂ H) (w : Fin k → ℂ), w ≠ 0 → (∀ h : H, (ρ (h : L)).mulVec w = ν h • w) →
        (ν = μ ∧ ∃ c : ℂ, c • v = w) ∨
          ∃ d : ℕ, 0 < d ∧ ν (sumPosCoroot H b) = μ (sumPosCoroot H b) - 2 * d := by
  obtain ⟨ρ, hexp, hm⟩ := hπ.exists_highest
  obtain ⟨hρ, v, hv, hpos, hwt⟩ := hm.exists_matrix
  have hirr : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) →
      W = ⊥ ∨ W = ⊤ := fun W hW => hm.eq_bot_or_eq_top hW
  let ψ : L →ₗ⁅ℂ⁆ Module.End ℂ (Fin k → ℂ) :=
    { Matrix.toLinAlgEquiv'.toLinearMap ∘ₗ ρ with
      map_lie' := fun {x y} => by
        change Matrix.toLinAlgEquiv' (ρ ⁅x, y⁆) = _
        rw [hρ, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul]
        rfl }
  let _ : Module (UniversalEnvelopingAlgebra ℂ L) (Fin k → ℂ) :=
    Module.compHom _ (UniversalEnvelopingAlgebra.lift ℂ ψ).toRingHom
  have : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ L) (Fin k → ℂ) :=
    ⟨fun c u w => LinearMap.congr_fun (map_smul (UniversalEnvelopingAlgebra.lift ℂ ψ) c u) w⟩
  have hact : ∀ (x : L) (w : Fin k → ℂ), ι ℂ x • w = (ρ x).mulVec w := fun x w =>
    LinearMap.congr_fun (lift_ι_apply ℂ ψ x) w
  have : Nontrivial (Fin k → ℂ) := ⟨⟨v, 0, hv⟩⟩
  have := isSimpleModule_of_forall_stable hact hirr
  have hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → ℂ), ι ℂ x • v = 0 :=
    fun α hα x hx => (hact x v).trans (hpos α hα x hx)
  have hh : ∀ h : H, ι ℂ (h : L) • v = μ h • v := fun h => (hact _ v).trans (hwt h)
  have hgen : ∀ w, ∃ u : UniversalEnvelopingAlgebra ℂ L, u • v = w := fun w =>
    IsSimpleModule.toSpanSingleton_surjective (UniversalEnvelopingAlgebra ℂ L) hv w
  refine ⟨ρ, v, hexp, hv, hwt, fun ν w hw0 hw => ?_⟩
  have hmem : w ∈ formalCharacter.weightSpace H (Fin k → ℂ) ν :=
    formalCharacter.mem_weightSpace_iff.2 fun h => (hact _ w).trans (hw h)
  rcases eq_or_exists_pos_of_weightSpace_ne_bot hn hh hgen
    (fun hbot => hw0 ((Submodule.eq_bot_iff _).1 hbot w hmem)) with rfl | h
  · exact Or.inl ⟨rfl, Submodule.mem_span_singleton.1 (by
      rwa [← Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2
        (formalCharacter.mem_weightSpace_iff.2 hh)) ((finrank_span_singleton hv).trans
          (finrank_weightSpace_highest hn hh hgen hv).symm)] at hmem)⟩
  · exact Or.inr h

/-- A representation has only one highest weight. -/
theorem highest_unique {μ' : Dual ℂ H} (hπ : IsHighestWeightRepresentation H b φ π μ)
    (hπ' : IsHighestWeightRepresentation H b φ π μ') : μ = μ' := by
  obtain ⟨ρ, v, hexp, hv, hwt, h⟩ := weights hπ
  obtain ⟨ρ', v', hexp', hv', hwt', h'⟩ := weights hπ'
  obtain rfl := differential_unique hπ hexp hexp'
  rcases h μ' v' hv' hwt' with ⟨e, -⟩ | ⟨d, hd, he⟩
  · exact e.symm
  rcases h' μ v hv hwt with ⟨e, -⟩ | ⟨d', hd', he'⟩
  · exact e
  have : ((d + d' : ℕ) : ℂ) = 0 := by
    push_cast
    linear_combination ((1 : ℂ) / 2) * (he + he')
  exact absurd (Nat.cast_eq_zero.1 this) (by omega)

/-- Every finite-dimensional highest weight representation of `g` is irreducible, so for the
differential irreducibility and the highest weight representation agree. -/
theorem irreducible_of_isHighestWeightModule {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ}
    (h : IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) μ) (W : Submodule ℂ (Fin k → ℂ))
    (hW : ∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) : W = ⊥ ∨ W = ⊤ :=
  h.eq_bot_or_eq_top hW

end Highest

section Irreducible

open NormedSpace
open scoped Topology

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {k : ℕ}
  {π : G →* Matrix (Fin k) (Fin k) ℂ} {μ : Dual ℂ H}

/-- A subspace stable under a matrix is stable under its exponential. -/
theorem exp_mulVec_mem (W : Submodule ℂ (Fin k → ℂ)) {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : ∀ w ∈ W, A.mulVec w ∈ W) {w : Fin k → ℂ} (hw : w ∈ W) : (exp A).mulVec w ∈ W := by
  let T : Matrix (Fin k) (Fin k) ℂ →L[ℂ] (Fin k → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℂ ℂ).flip w)
  have hpow : ∀ i : ℕ, (A ^ i).mulVec w ∈ W := fun i => by
    induction i with
    | zero => simpa using hw
    | succ i ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hA _ ih
  have h := T.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) A)
  refine W.closed_of_finiteDimensional.mem_of_tendsto h.tendsto_sum_nat ?_
  refine Filter.Eventually.of_forall fun N => sum_mem fun i _ => ?_
  show T ((i.factorial⁻¹ : ℂ) • A ^ i) ∈ W
  rw [map_smul]
  exact W.smul_mem _ (hpow i)

/-- For a simply connected compact form a highest weight representation is an irreducible
continuous representation of the group with a highest weight vector for its differential. -/
theorem isHighestWeightRepresentation_iff (hG : IsSimplyConnectedCompactForm G φ) :
    IsHighestWeightRepresentation H b φ π μ ↔ Continuous π ∧ 0 < k ∧
      (∀ W : Submodule ℂ (Fin k → ℂ), (∀ g : G, ∀ w ∈ W, (π g).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ∃ ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ,
        (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧
        (∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
          π ⟨exp (t • φ x), hx t⟩ = exp (t • ρ x)) ∧
        ∃ v : Fin k → ℂ, v ≠ 0 ∧
          (∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → ℂ), (ρ x).mulVec v = 0) ∧
          ∀ h : H, (ρ (h : L)).mulVec v = μ h • v := by
  obtain ⟨K, hK, hspan⟩ := exists_real_subspace hG
  have hcl := hG.isCompact.isClosed
  constructor
  · intro hπ
    obtain ⟨ρ, hexp, hm⟩ := hπ.exists_highest
    obtain ⟨hρ, hv⟩ := hm.exists_matrix
    exact ⟨hπ.continuous, hπ.pos, hπ.irreducible, ρ, hρ, hexp, hv⟩
  · rintro ⟨hc, hk, hirr, ρ, hρ, hexp, hv⟩
    have := hG.simplyConnectedSpace
    have : ConnectedSpace G := inferInstance
    suffices hW' : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) →
        W = ⊥ ∨ W = ⊤ by
      obtain ⟨v, hv0, hpos, hwt⟩ := hv
      exact ⟨hG.map_lie, hG.injective, hG.range_eq,
        Gauge.closure_exp_lieAlgebra_eq hcl hG.exists_inv, hc, hk, hirr, ρ, hexp,
        isHighestWeightModule_toLin' ρ hρ hW' hv0 hpos hwt⟩
    intro W hW
    refine hirr W ?_
    obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hcl
    let S : Set G := {g | ∀ w ∈ W, (π g).mulVec w ∈ W}
    have hSc : IsClosed S := by
      have hS : S = ⋂ w ∈ W, (fun g => (π g).mulVec w) ⁻¹' (W : Set (Fin k → ℂ)) := by
        ext; simp [S]
      rw [hS]
      exact isClosed_biInter fun w _ => W.closed_of_finiteDimensional.preimage
        (hc.matrix_mulVec continuous_const)
    have hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1 := fun _ hg => by
      obtain ⟨h, hh, -, h2⟩ := Gauge.exists_inv_mem_of_isCompact hG.isUnit hG.isCompact hg
      exact ⟨h, hh, h2⟩
    have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun g hg => by
      filter_upwards [Gauge.image_mul_exp_mem_nhds hcl hinv h𝔤 g Filter.univ_mem]
        with y hy
      obtain ⟨X, -, rfl⟩ := hy
      obtain ⟨x, hx⟩ := (hG.range_eq ▸ Submodule.subset_span ((h𝔤 _).1 X.2) :
        (X : Matrix n n ℂ) ∈ LinearMap.range φ)
      have hxg : φ x ∈ Gauge.lieAlgebra G := hx ▸ (h𝔤 _).1 X.2
      intro w hw
      have h1 := hexp x hxg 1
      simp only [one_smul, hx] at h1
      rw [map_mul, ← Matrix.mulVec_mulVec, h1]
      exact hg _ (exp_mulVec_mem W (hW x) hw)
    have h1 : (1 : G) ∈ S := fun w hw => by simpa using hw
    exact fun g => (IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨1, h1⟩).ge (Set.mem_univ g)

/-- On a simply connected compact form the notion gives back the highest weight representations
of `g` of finite dimension: `ρ` is one, with highest weight `μ`, exactly when it is the
differential of a representation of the group with highest weight `μ`. -/
theorem isHighestWeightModule_iff_differential (hG : IsSimplyConnectedCompactForm G φ)
    (ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (μ : Dual ℂ H) :
    IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) μ ↔
      ∃ π : G →* Matrix (Fin k) (Fin k) ℂ, IsHighestWeightRepresentation H b φ π μ ∧
        ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
          π ⟨exp (t • φ x), hx t⟩ = exp (t • ρ x) := by
  constructor
  · intro hm
    obtain ⟨hρ, v, hv, -⟩ := hm.exists_matrix
    have hk : 0 < k := Nat.pos_of_ne_zero fun h => hv (by subst h; exact Subsingleton.elim _ _)
    have := hG.simplyConnectedSpace
    obtain ⟨ψ, hψ⟩ := hG.exists_clm ρ
    obtain ⟨π, hπ, hexp⟩ := Gauge.exists_monoidHom_forall_exp hG.isCompact.isClosed hG.exists_inv ψ
      fun X hX Y hY => by
        obtain ⟨x, rfl⟩ : X ∈ LinearMap.range φ := hG.range_eq ▸ Submodule.subset_span hX
        obtain ⟨y, rfl⟩ : Y ∈ LinearMap.range φ := hG.range_eq ▸ Submodule.subset_span hY
        rw [← hG.map_lie, hψ, hψ, hψ, hρ]
    have hd : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
        π ⟨exp (t • φ x), hx t⟩ = exp (t • ρ x) := fun x hx t => by rw [hexp _ hx t, hψ]
    exact ⟨π, ⟨hG.map_lie, hG.injective, hG.range_eq,
      Gauge.closure_exp_lieAlgebra_eq hG.isCompact.isClosed hG.exists_inv, hπ, hk,
      eq_bot_or_eq_top_of_differential hG.injective hG.range_eq hd
        (fun _ hW => hm.eq_bot_or_eq_top hW), ρ, hd, hm⟩, hd⟩
  · rintro ⟨π, hπ, hd⟩
    obtain ⟨ρ', hd', hm⟩ := hπ.exists_highest
    exact differential_unique hπ hd' hd ▸ hm

end Irreducible

/-- An intertwiner of two matrices intertwines their exponentials. -/
theorem exp_mul_of_intertwine {k k' : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (B : Matrix (Fin k') (Fin k') ℂ) (M : Matrix (Fin k) (Fin k') ℂ) (h : A * M = M * B) :
    NormedSpace.exp A * M = M * NormedSpace.exp B := by
  refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  let S : Matrix (Fin k) (Fin k) ℂ →L[ℂ] (Fin k → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℂ ℂ).flip (M.mulVec w))
  let T : Matrix (Fin k') (Fin k') ℂ →L[ℂ] (Fin k → ℂ) :=
    LinearMap.toContinuousLinearMap (M.mulVecLin ∘ₗ (Matrix.mulVecBilin ℂ ℂ).flip w)
  have hpow : ∀ i : ℕ, (A ^ i).mulVec (M.mulVec w) = M.mulVec ((B ^ i).mulVec w) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_mulVec, h,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec w B]
  have h1 := S.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)
  have h2 := T.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B)
  refine h1.unique (h2.congr_fun fun i => ?_)
  rw [map_smul, map_smul]
  exact congrArg _ (hpow i)

section Classification

open NormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {k : ℕ}
  {π : G →* Matrix (Fin k) (Fin k) ℂ} {μ : Dual ℂ H}

/-- Continuity and the irreducibility of the group's action follow from the highest weight of the
differential: a connected semisimple group of matrices is closed. -/
theorem isHighestWeightRepresentation_of_exists_highest (hinj : Function.Injective φ)
    (hrange : LinearMap.range φ = Submodule.span ℂ (Gauge.lieAlgebra G))
    (hgen : Submonoid.closure (exp '' Gauge.lieAlgebra G) = G)
    (hlie : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ}
    (hd : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
      π ⟨exp (t • φ x), hx t⟩ = exp (t • ρ x))
    (hm : IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) μ) :
    IsHighestWeightRepresentation H b φ π μ := by
  obtain ⟨-, v, hv, -⟩ := hm.exists_matrix
  exact ⟨hlie, hinj, hrange, hgen,
    FurtherNotions.SemisimpleClosed.continuous_of_differential hlie hinj hrange hgen hd,
    Nat.pos_of_ne_zero fun h => hv (by subst h; exact Subsingleton.elim _ _),
    eq_bot_or_eq_top_of_differential hinj hrange hd fun _ hW => hm.eq_bot_or_eq_top hW, ρ, hd, hm⟩

/-- The highest weight of a representation of the group is dominant integral. -/
theorem isDominantWeight (hπ : IsHighestWeightRepresentation H b φ π μ) :
    IsDominantWeight H b μ :=
  FurtherTheory.isDominantWeight_of_highestWeight hπ

/-- For a simply connected compact form the highest weights of the representations of the group
are exactly the dominant integral weights. -/
theorem exists_iff_isDominantWeight (hG : IsSimplyConnectedCompactForm G φ) (μ : Dual ℂ H) :
    (∃ (k : ℕ) (π : G →* Matrix (Fin k) (Fin k) ℂ),
      IsHighestWeightRepresentation H b φ π μ) ↔ IsDominantWeight H b μ := by
  refine ⟨fun ⟨_, _, hπ⟩ => isDominantWeight hπ, fun hμ => ?_⟩
  obtain ⟨k, ρ, hk, hρ, hirr, v, hv, hpos, hwt⟩ := exists_irreducible_highest_matrix H hμ
  exact ⟨k, hG.exists_isHighestWeightRepresentation hk ρ hρ hirr hv hpos hwt⟩

/-- Every irreducible continuous representation of a simply connected compact form has exactly
one highest weight, whatever the system of positive roots. -/
theorem existsUnique_highest_of_irreducible (hG : IsSimplyConnectedCompactForm G φ) (hk : 0 < k)
    (hc : Continuous π)
    (hirr : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ g : G, ∀ w ∈ W, (π g).mulVec w ∈ W) →
      W = ⊥ ∨ W = ⊤) (b : (rootSystem H).Base) :
    ∃! μ, IsHighestWeightRepresentation H b φ π μ := by
  obtain ⟨ψ, hψ, hbr⟩ :=
    FurtherTheory.exists_differential hG.isCompact.isClosed hG.exists_inv π hc
  obtain ⟨K, hK, hspan⟩ := exists_real_subspace hG
  choose P hP hPu using existsUnique_add_I_smul hG
  have hPmem : ∀ x, (P x).1 ∈ K ∧ (P x).2 ∈ K := fun x => ⟨(hK _).2 (hP x).1.1, (hK _).2 (hP x).1.2⟩
  have huniq : ∀ x y z, y ∈ K → z ∈ K → x = y + Complex.I • z → P x = (y, z) :=
    fun x y z hy hz he => (hPu x (y, z) ⟨⟨(hK y).1 hy, (hK z).1 hz⟩, he⟩).symm
  let f : L →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ :=
    ψ ∘ₗ φ.restrictScalars ℝ
  have hPadd : ∀ x y, P (x + y) = P x + P y := fun x y =>
    huniq _ _ _ (add_mem (hPmem x).1 (hPmem y).1) (add_mem (hPmem x).2 (hPmem y).2) (by
      conv_lhs => rw [(hP x).2, (hP y).2]
      rw [smul_add]; abel)
  have hPsmul : ∀ (c : ℂ) x, P (c • x) =
      (c.re • (P x).1 - c.im • (P x).2, c.re • (P x).2 + c.im • (P x).1) := fun c x =>
    huniq _ _ _ (sub_mem (K.smul_mem _ (hPmem x).1) (K.smul_mem _ (hPmem x).2))
      (add_mem (K.smul_mem _ (hPmem x).2) (K.smul_mem _ (hPmem x).1)) (by
        conv_lhs => rw [(hP x).2]
        simp only [← Complex.coe_smul]
        match_scalars <;> simp [Complex.ext_iff])
  let ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
    { toFun := fun x => f (P x).1 + Complex.I • f (P x).2
      map_add' := fun x y => by
        simp only [hPadd, Prod.fst_add, Prod.snd_add, map_add, smul_add]; abel
      map_smul' := fun c x => by
        simp only [hPsmul, map_sub, map_add, map_smul, RingHom.id_apply]
        simp only [← Complex.coe_smul]
        match_scalars <;> simp [Complex.ext_iff] }
  have hρK : ∀ x ∈ K, ρ x = f x := fun x hx => by
    show f (P x).1 + Complex.I • f (P x).2 = f x
    rw [huniq x x 0 hx (zero_mem _) (by simp)]
    simp
  have hd : ∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
      π ⟨exp (t • φ x), hx t⟩ = exp (t • ρ x) := fun x hx t => by
    rw [hψ _ hx t, hρK x ((hK x).2 hx)]
    rfl
  have hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x := by
    intro x y
    have hx : x ∈ Submodule.span ℂ (K : Set L) := hspan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction generalizing y with
    | zero => simp
    | add x₁ x₂ _ _ h₁ h₂ => rw [add_lie, map_add, h₁, h₂, map_add]; noncomm_ring
    | smul c x _ hx =>
      rw [smul_lie, map_smul, hx, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub]
    | mem x hx =>
      have hy : y ∈ Submodule.span ℂ (K : Set L) := hspan ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | zero => simp
      | add y₁ y₂ _ _ h₁ h₂ => rw [lie_add, map_add, h₁, h₂, map_add]; noncomm_ring
      | smul c y _ hy =>
        rw [lie_smul, map_smul, hy, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub]
      | mem y hy =>
        have hxy : ⁅x, y⁆ ∈ K := (hK _).2 (by
          rw [hG.map_lie]
          exact JonesRep.lieSet_bracket_mem hG.isCompact.isClosed
            (fun _ ha _ hc => mul_mem ha hc) ((hK x).1 hx) ((hK y).1 hy))
        rw [hρK _ hxy, hρK _ hx, hρK _ hy]
        show ψ (φ ⁅x, y⁆) = _
        rw [hG.map_lie]
        exact hbr _ ((hK x).1 hx) _ ((hK y).1 hy)
  have := hG.simplyConnectedSpace
  have hgen := Gauge.closure_exp_lieAlgebra_eq hG.isCompact.isClosed hG.exists_inv
  have hirr' : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) →
      W = ⊥ ∨ W = ⊤ := fun W hW => hirr W fun g =>
    FurtherTheory.forall_of_generated hgen hG.range_eq (P := fun g => ∀ w ∈ W, (π g).mulVec w ∈ W)
      (fun w hw => by simpa using hw)
      (fun g h hg hh w hw => by rw [map_mul, ← Matrix.mulVec_mulVec]; exact hg _ (hh _ hw))
      (fun x hx w hw => by
        rw [hd x hx 1, one_smul]
        exact exp_mulVec_mem W (hW x) hw) g
  obtain ⟨μ, v, hv, hpos, hwt⟩ := FurtherTheory.exists_highest_vector b hk hρ
  have hμ : IsHighestWeightRepresentation H b φ π μ :=
    ⟨hG.map_lie, hG.injective, hG.range_eq, hgen, hc, hk, hirr, ρ, hd,
      isHighestWeightModule_toLin' ρ hρ hirr' hv hpos hwt⟩
  exact ⟨μ, hμ, fun _ h => highest_unique h hμ⟩

/-- Two representations of the group with the same highest weight are isomorphic. -/
theorem exists_intertwiner {k' : ℕ} {π' : G →* Matrix (Fin k') (Fin k') ℂ}
    (hπ : IsHighestWeightRepresentation H b φ π μ)
    (hπ' : IsHighestWeightRepresentation H b φ π' μ) :
    ∃ M : Matrix (Fin k) (Fin k') ℂ, Function.Bijective M.mulVec ∧ ∀ g, π g * M = M * π' g := by
  obtain ⟨e, he⟩ := FurtherTheory.exists_equiv_of_highestWeight hπ' hπ
  refine ⟨LinearMap.toMatrix' e.toLinearMap, ?_, fun g => ?_⟩
  · convert e.bijective using 1
    exact funext fun w => LinearMap.toMatrix'_mulVec _ w
  · refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    simp [Matrix.toLin'_mul, he]

/-- Two representations of the group with the same highest weight have the same dimension. -/
theorem dim_eq {k' : ℕ} {π' : G →* Matrix (Fin k') (Fin k') ℂ}
    (hπ : IsHighestWeightRepresentation H b φ π μ)
    (hπ' : IsHighestWeightRepresentation H b φ π' μ) : k' = k := by
  obtain ⟨M, hM, -⟩ := exists_intertwiner hπ hπ'
  simpa using (LinearEquiv.ofBijective M.mulVecLin hM).finrank_eq

/-- Definition 9.4 with its arbitrary space given back: a module of `g`, of any dimension, is an
irreducible highest weight module with dominant highest weight `μ` exactly when it is isomorphic
to the differential of a representation of the group with highest weight `μ`. -/
theorem irreducible_dominant_iff {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : L →ₗ[ℂ] Module.End ℂ M} (hG : IsSimplyConnectedCompactForm G φ) (μ : Dual ℂ H) :
    (IsHighestWeightModule H b ρ μ ∧
      (∀ W : Submodule ℂ M, (∀ x, ∀ w ∈ W, ρ x w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      IsDominantWeight H b μ) ↔
      ∃ (k : ℕ) (π : G →* Matrix (Fin k) (Fin k) ℂ) (ρ' : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ)
        (e : M ≃ₗ[ℂ] (Fin k → ℂ)), IsHighestWeightRepresentation H b φ π μ ∧
        (∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
          π ⟨exp (t • φ x), hx t⟩ = exp (t • ρ' x)) ∧
        ∀ x w, e (ρ x w) = (ρ' x).mulVec (e w) :=
  FurtherTheory.irreducible_dominant_iff_exists_representation hG

end Classification

variable (b : (rootSystem (cartan ℂ)).Base)
  (hb : ∀ α : (cartan ℂ).root, b.IsPos α ↔ α.1 (hCartan ℂ) = 2)

/-- For `sl₂` with `e` positive the standard representation of `SU(2)` is irreducible with the
highest weight `ϖ`. -/
theorem isHighestWeightRepresentation_standard
    (hb : ∀ α : (cartan ℂ).root, b.IsPos α ↔ α.1 (hCartan ℂ) = 2) (μ : Dual ℂ (cartan ℂ))
    (hμ : μ (hCartan ℂ) = 1) :
    IsHighestWeightRepresentation (cartan ℂ) b incl (specialUnitaryGroup (Fin 2) ℂ).subtype μ where
  continuous := continuous_subtype_val
  map_lie := isSimplyConnectedCompactForm_specialUnitaryGroup_two.map_lie
  injective := isSimplyConnectedCompactForm_specialUnitaryGroup_two.injective
  range_eq := isSimplyConnectedCompactForm_specialUnitaryGroup_two.range_eq
  pos := two_pos
  generated :=
    have := isSimplyConnectedCompactForm_specialUnitaryGroup_two.simplyConnectedSpace
    Gauge.closure_exp_lieAlgebra_eq
      isSimplyConnectedCompactForm_specialUnitaryGroup_two.isCompact.isClosed
      isSimplyConnectedCompactForm_specialUnitaryGroup_two.exists_inv
  irreducible := eq_bot_or_eq_top_of_differential (ρ := incl)
    isSimplyConnectedCompactForm_specialUnitaryGroup_two.injective
    isSimplyConnectedCompactForm_specialUnitaryGroup_two.range_eq (fun _ _ _ => rfl)
    fun W hW => eq_bot_or_eq_top_standard W fun A hA => hW ⟨A, hA⟩
  exists_highest := by
    refine ⟨incl, fun x hx t => rfl,
      isHighestWeightModule_toLin' incl (fun x y => by simp [incl_apply, Ring.lie_def])
        (fun W hW => eq_bot_or_eq_top_standard W fun A hA => hW ⟨A, hA⟩) (v := ![1, 0])
        (fun h0 => by simpa using congrFun h0 0) (fun α hα x hx => ?_) fun x => ?_⟩
    · obtain ⟨h00, -, h10⟩ := val_eq_zero_of_mem_rootSpace ℂ hx
      have h2 := (hb α).1 hα
      funext i
      fin_cases i
      · simpa [incl_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h00 (by norm_num [h2])
      · simpa [incl_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h10 (by norm_num [h2])
    · have hx : μ x = x.1.val 0 0 := by
        conv_lhs => rw [eq_smul_hCartan ℂ x]
        rw [map_smul, hμ, smul_eq_mul, mul_one]
      funext i
      fin_cases i <;>
        simp [incl_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx,
          ((mem_cartan_iff ℂ _).1 x.2).2]

/-- For `sl₂` with `e` positive no weight other than `ϖ` is the highest weight of the standard
representation. -/
theorem eq_of_isHighestWeightRepresentation_standard
    (hb : ∀ α : (cartan ℂ).root, b.IsPos α ↔ α.1 (hCartan ℂ) = 2) (μ : Dual ℂ (cartan ℂ))
    (hπ : IsHighestWeightRepresentation (cartan ℂ) b incl
      (specialUnitaryGroup (Fin 2) ℂ).subtype μ) : μ (hCartan ℂ) = 1 := by
  obtain ⟨ρ, hρ, hm⟩ := hπ.exists_highest
  obtain ⟨-, v, hv, hpos, hwt⟩ := hm.exists_matrix
  have hρ' : ρ = incl := by
    refine LinearMap.ext fun x => ?_
    have hle : Submodule.span ℂ (Gauge.lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) ≤
        (LinearMap.eqLocus ρ incl).map incl := by
      refine Submodule.span_le.2 fun X hX => ?_
      have hX' : X ∈ LinearMap.range incl := by
        rw [isSimplyConnectedCompactForm_specialUnitaryGroup_two.range_eq]
        exact Submodule.subset_span hX
      obtain ⟨y, rfl⟩ := hX'
      exact ⟨y, (eq_of_exp_smul_eq fun t => hρ y hX t).symm, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle (by
      rw [← isSimplyConnectedCompactForm_specialUnitaryGroup_two.range_eq]; exact ⟨x, rfl⟩)
    exact Subtype.val_injective hyx ▸ hy
  subst hρ'
  obtain ⟨α, hα⟩ := exists_root_apply_two ℂ
  have he := hpos α ((hb α).2 hα) (e ℂ) (e_mem_rootSpace ℂ fun x => by
    conv_lhs => rw [eq_smul_hCartan ℂ x]
    rw [map_smul, hα, smul_eq_mul, mul_comm])
  have h1 : v 1 = 0 := by
    simpa [incl_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e,
      val_single] using congrFun he 0
  have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
  have hh := congrFun (hwt (hCartan ℂ)) 0
  simp [incl_apply, coe_hCartan, h, val_singleSubSingle, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at hh
  exact mul_right_cancel₀ h0 ((one_mul (v 0)).trans hh).symm

/-- **What the Cartan subalgebra is**: `cartan ℂ` consists of the diagonal matrices of `sl₂` and
`hCartan ℂ` is the matrix with the diagonal `1`, `-1`.  With the root that is `2` there positive,
the inclusion of `SU(2)` in the matrices has the highest weight `μ` exactly when `μ` reads the
first diagonal entry. -/
theorem isHighestWeightRepresentation_subtype_iff
    (hb : ∀ α : (cartan ℂ).root, b.IsPos α ↔ α.1 (hCartan ℂ) = 2) (μ : Dual ℂ (cartan ℂ)) :
    (∀ x : sl (Fin 2) ℂ, x ∈ cartan ℂ ↔ x.val 0 1 = 0 ∧ x.val 1 0 = 0) ∧
      (hCartan ℂ).1.val = !![1, 0; 0, -1] ∧
      (IsHighestWeightRepresentation (cartan ℂ) b incl (specialUnitaryGroup (Fin 2) ℂ).subtype μ ↔
        ∀ x : cartan ℂ, μ x = x.1.val 0 0) := by
  refine ⟨mem_cartan_iff ℂ, ?_, fun hπ x => ?_, fun hμ => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_hCartan, h, val_singleSubSingle]
  · conv_lhs => rw [eq_smul_hCartan ℂ x]
    rw [map_smul, eq_of_isHighestWeightRepresentation_standard b hb μ hπ, smul_eq_mul, mul_one]
  · exact isHighestWeightRepresentation_standard b hb μ ((hμ _).trans (hCartan_val ℂ))

/-- Only zero and the whole line are subspaces of the line. -/
theorem eq_bot_or_eq_top_line (W : Submodule ℂ (Fin 1 → ℂ)) : W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have hw1 : w 0 ≠ 0 := fun h => hw0 (funext fun i => by fin_cases i; exact h)
  convert W.smul_mem (v 0 / w 0) hw using 1
  funext i
  fin_cases i
  simp
  field_simp

/-- The trivial representation of `SU(2)` has the highest weight `0`. -/
theorem isHighestWeightRepresentation_trivial :
    IsHighestWeightRepresentation (cartan ℂ) b (sl (Fin 2) ℂ).toSubmodule.subtype
      (1 : specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin 1) (Fin 1) ℂ) 0 where
  continuous := continuous_const
  map_lie := isSimplyConnectedCompactForm_specialUnitaryGroup_two.map_lie
  injective := Subtype.val_injective
  range_eq := isSimplyConnectedCompactForm_specialUnitaryGroup_two.range_eq
  pos := one_pos
  generated :=
    have := isSimplyConnectedCompactForm_specialUnitaryGroup_two.simplyConnectedSpace
    Gauge.closure_exp_lieAlgebra_eq
      isSimplyConnectedCompactForm_specialUnitaryGroup_two.isCompact.isClosed
      isSimplyConnectedCompactForm_specialUnitaryGroup_two.exists_inv
  irreducible := fun W _ => eq_bot_or_eq_top_line W
  exists_highest :=
    ⟨0, fun x hx t => by simp [NormedSpace.exp_zero],
      isHighestWeightModule_toLin' 0 (fun _ _ => by simp) (fun W _ => eq_bot_or_eq_top_line W)
        (v := fun _ => 1) (fun h0 => one_ne_zero (congrFun h0 0)) (fun _ _ _ _ => by simp)
        fun _ => by simp⟩

/-- The trivial representation on `ℂ²` is not irreducible. -/
theorem not_isHighestWeightRepresentation_trivial_two (μ : Dual ℂ (cartan ℂ)) :
    ¬ IsHighestWeightRepresentation (cartan ℂ) b incl
      (1 : specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin 2) (Fin 2) ℂ) μ := by
  intro hπ
  rcases hπ.irreducible (Submodule.span ℂ {![1, 0]}) (fun g w hw => by simpa using hw) with h | h
  · have := congrFun (Submodule.span_singleton_eq_bot.1 h) 0
    simp at this
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (h ▸ Submodule.mem_top : (![0, 1] : Fin 2 → ℂ) ∈ Submodule.span ℂ {![1, 0]})
    simpa using congrFun hc 1

/-- The submonoid generated by the exponentials of the matrices of trace zero, that is
`SL(2, ℂ)`. -/
def tracelessExps : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) :=
  Submonoid.closure (NormedSpace.exp '' {X : Matrix (Fin 2) (Fin 2) ℂ | X.trace = 0})

/-- Conjugating the entries, on this group. -/
def conjStandard : tracelessExps →* Matrix (Fin 2) (Fin 2) ℂ :=
  ((starRingEnd ℂ).mapMatrix : Matrix (Fin 2) (Fin 2) ℂ →+* _).toMonoidHom.comp
    tracelessExps.subtype

/-- For `SL(2, ℂ)` the complex span of the Lie algebra is that algebra itself: the inclusion, a
holomorphic representation, has the highest weight `ϖ`. -/
theorem isHighestWeightRepresentation_tracelessExps
    (hb : ∀ α : (cartan ℂ).root, b.IsPos α ↔ α.1 (hCartan ℂ) = 2) (μ : Dual ℂ (cartan ℂ))
    (hμ : μ (hCartan ℂ) = 1) :
    IsHighestWeightRepresentation (cartan ℂ) b incl tracelessExps.subtype μ := by
  have hle : tracelessExps ≤
      MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ) := by
    refine Submonoid.closure_le.2 ?_
    rintro _ ⟨X, hX, rfl⟩
    show (NormedSpace.exp X).det = 1
    rw [Gauge.det_exp_fin_two, hX, Complex.exp_zero]
  have halg : Gauge.lieAlgebra tracelessExps = {X : Matrix (Fin 2) (Fin 2) ℂ | X.trace = 0} := by
    refine Set.ext fun X => ⟨fun hX => ?_, fun hX t => Submonoid.subset_closure ⟨t • X, ?_, rfl⟩⟩
    · exact (Gauge.mem_lieAlgebra_mker_det_fin_two_iff X).1 fun t => hle (hX t)
    · show (t • X).trace = 0
      rw [Matrix.trace_smul, hX, smul_zero]
  have hspan : LinearMap.range incl = Submodule.span ℂ (Gauge.lieAlgebra tracelessExps) := by
    have h : (LinearMap.range incl : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
        {X : Matrix (Fin 2) (Fin 2) ℂ | X.trace = 0} := by
      rw [incl, Submodule.range_subtype]
      rfl
    rw [halg, ← h, Submodule.span_eq]
  obtain ⟨ρ, hρ, hm⟩ := (isHighestWeightRepresentation_standard b hb μ hμ).exists_highest
  obtain rfl := differential_unique (isHighestWeightRepresentation_standard b hb μ hμ) hρ
    (ρ' := incl) fun x hx t => rfl
  exact isHighestWeightRepresentation_of_exists_highest
    isSimplyConnectedCompactForm_specialUnitaryGroup_two.injective hspan (by rw [halg]; rfl)
    isSimplyConnectedCompactForm_specialUnitaryGroup_two.map_lie (fun x hx t => rfl) hm

/-- The differential is complex linear and belongs to the representation: `A ↦ Ā` is a continuous
irreducible representation of `SL(2, ℂ)`, and it has no highest weight. -/
theorem not_isHighestWeightRepresentation_conjStandard (μ : Dual ℂ (cartan ℂ)) :
    ¬ IsHighestWeightRepresentation (cartan ℂ) b incl conjStandard μ := by
  intro hπ
  obtain ⟨ρ, hρ, -⟩ := hπ.exists_highest
  have hmem : ∀ x, incl x ∈ Gauge.lieAlgebra tracelessExps := fun x t =>
    Submonoid.subset_closure ⟨t • incl x, by
      show Matrix.trace (t • incl x) = 0
      rw [Matrix.trace_smul, show (incl x).trace = 0 from x.2, smul_zero], rfl⟩
  have hc : Continuous ((starRingEnd ℂ).mapMatrix : Matrix (Fin 2) (Fin 2) ℂ →+* _) :=
    Continuous.matrix_map continuous_id Complex.continuous_conj
  have hρ' : ∀ x, ρ x = (starRingEnd ℂ).mapMatrix (incl x) := fun x =>
    (eq_of_exp_smul_eq fun t => by
      rw [← hρ x (hmem x) t]
      show _ = (starRingEnd ℂ).mapMatrix (NormedSpace.exp (t • incl x))
      rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) _ hc _
        ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix (Fin 2) (Fin 2) ℂ)).symm ▸
          edist_lt_top _ _)]
      congr 1
      ext i j
      simp [Complex.conj_ofReal]).symm
  have h1 := congrFun (congrFun ((hρ' (Complex.I • e ℂ)).symm.trans
    ((map_smul ρ Complex.I (e ℂ)).trans (congrArg (Complex.I • ·) (hρ' (e ℂ))))) 0) 1
  simp [incl_apply, e_val] at h1
  norm_num [Complex.ext_iff] at h1

/-- The unitary matrices of determinant `±1`. -/
def signedUnitary : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {g | gᴴ * g = 1 ∧ g.det * g.det = 1}
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
    refine ⟨?_, by rw [det_mul, mul_mul_mul_comm, hda, hdb, one_mul]⟩
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a b, ha, Matrix.one_mul, hb]

/-- The determinant on this group, on the line. -/
def detSign : signedUnitary →* Matrix (Fin 1) (Fin 1) ℂ :=
  (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ)).toMonoidHom.comp
    (Matrix.detMonoidHom.comp signedUnitary.subtype)

/-- The group is to be connected: the determinant of the unitary matrices of determinant `±1` is
irreducible with differential zero, and it has no highest weight. -/
theorem not_isHighestWeightRepresentation_detSign (μ : Dual ℂ (cartan ℂ)) :
    ¬ IsHighestWeightRepresentation (cartan ℂ) b incl detSign μ := by
  intro hπ
  have := Gauge.connectedSpace_of_closure_exp_eq hπ.generated
  have hcont : Continuous fun g : signedUnitary => (g : Matrix (Fin 2) (Fin 2) ℂ).det.re :=
    Complex.continuous_re.comp (Continuous.matrix_det continuous_subtype_val)
  have hs : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ signedUnitary := by
    refine ⟨?_, by simp [Matrix.det_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨g, hg⟩ := intermediate_value_univ ⟨_, hs⟩ 1 hcont
    (show (0 : ℝ) ∈ Set.Icc _ _ by simp [Matrix.det_fin_two])
  rcases mul_self_eq_one_iff.1 g.2.2 with h | h <;> simp [h] at hg

/-- The group is to be a group: the inclusion of the cone over `SU(2)`, a connected compact monoid
with the Lie algebra of `SU(2)`, is continuous and irreducible with the differential `incl`, and
it has no highest weight. -/
theorem not_isHighestWeightRepresentation_cone (μ : Dual ℂ (cartan ℂ)) :
    ¬ IsHighestWeightRepresentation (cartan ℂ) b incl Gauge.specialUnitaryCone.subtype μ := by
  intro hπ
  obtain ⟨k, -, hk, -⟩ :=
    Gauge.exists_inv_mem_of_closure_exp_eq hπ.generated Gauge.zero_mem_specialUnitaryCone
  exact zero_ne_one ((mul_zero k).symm.trans hk)

/-- The zero space carries no irreducible representation. -/
theorem not_isHighestWeightRepresentation_zero
    (π : specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin 0) (Fin 0) ℂ) (μ : Dual ℂ (cartan ℂ)) :
    ¬ IsHighestWeightRepresentation (cartan ℂ) b incl π μ :=
  fun hπ => lt_irrefl 0 hπ.pos

/-- Through the inclusion `sl₂` is not the complexified Lie algebra of the trivial group, so the
trivial representation of that group on `ℂ²` has no highest weight. -/
theorem not_isHighestWeightRepresentation_bot (μ : Dual ℂ (cartan ℂ)) :
    ¬ IsHighestWeightRepresentation (cartan ℂ) b incl
      (1 : (⊥ : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) →* Matrix (Fin 2) (Fin 2) ℂ) μ := by
  intro hπ
  have h0 : Submodule.span ℂ (Gauge.lieAlgebra (⊥ : Submonoid (Matrix (Fin 2) (Fin 2) ℂ))) = ⊥ :=
    Submodule.span_eq_bot.2 fun X hX => eq_of_exp_smul_eq (A := X) (B := 0) fun t => by
      rw [smul_zero, NormedSpace.exp_zero]
      exact Submonoid.mem_bot.1 (hX t)
  have he : incl (e ℂ) ∈ (⊥ : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :=
    h0 ▸ hπ.range_eq ▸ LinearMap.mem_range_self incl (e ℂ)
  have h1 : incl (e ℂ) = 0 := (Submodule.mem_bot ℂ).1 he
  have h2 : incl (e ℂ) 0 1 = (0 : ℂ) := by rw [h1]; rfl
  simp [incl_apply, e, val_single] at h2

/-- The zero map does not identify `sl₂` with the Lie algebra of the trivial group, so the trivial
representation of that group on the line has no highest weight through it. -/
theorem not_isHighestWeightRepresentation_zeroMap (μ : Dual ℂ (cartan ℂ)) :
    ¬ IsHighestWeightRepresentation (cartan ℂ) b (0 : sl (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (1 : (⊥ : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)) →* Matrix (Fin 1) (Fin 1) ℂ) μ := by
  intro hπ
  have he : e ℂ = 0 := hπ.injective (by simp)
  simpa [e, val_single] using congrFun (congrFun (congrArg Subtype.val he) 0) 1

/-- Minus the inclusion is injective onto the complexified Lie algebra of `SU(2)`, but it does not
take brackets to commutators, so no representation of `SU(2)` has a highest weight through it. -/
theorem not_isHighestWeightRepresentation_negIncl {k : ℕ}
    (π : specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin k) (Fin k) ℂ) (μ : Dual ℂ (cartan ℂ)) :
    ¬ IsHighestWeightRepresentation (cartan ℂ) b (-incl) π μ := by
  intro hπ
  have h1 := congrFun (congrFun (hπ.map_lie (e ℂ) (f ℂ)) 0) 0
  simp [incl_apply, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, e_val, f_val] at h1
  norm_num at h1

/-- The group of the matrices `√c A` with `c` a positive rational number and `A` in `SU(2)`. -/
def rationalSimilitudes : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {g | ∃ c : ℚ, 0 < c ∧ gᴴ * g = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    g.det = (c : ℂ)}
  one_mem' := ⟨1, one_pos, by simp, by simp⟩
  mul_mem' := by
    rintro a b ⟨c, hc, ha, hda⟩ ⟨d, hd, hb, hdb⟩
    refine ⟨c * d, mul_pos hc hd, ?_, by rw [det_mul, hda, hdb]; push_cast; rfl⟩
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ a b, ha, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, hb, smul_smul]
    push_cast
    rfl

/-- The sign `(-1) ^ v₂(det g)` on this group. -/
def parityCharacter : rationalSimilitudes →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun g := (-1 : ℂ) ^ padicValRat 2 g.2.choose • 1
  map_one' := by
    have h : ((1 : rationalSimilitudes).2.choose : ℂ) = 1 :=
      (1 : rationalSimilitudes).2.choose_spec.2.2.symm.trans det_one
    rw [show (1 : rationalSimilitudes).2.choose = 1 by exact_mod_cast h]
    simp
  map_mul' a b := by
    have := Fact.mk Nat.prime_two
    have h : ((a * b).2.choose : ℂ) = a.2.choose * b.2.choose :=
      (a * b).2.choose_spec.2.2.symm.trans
        ((det_mul _ _).trans (congrArg₂ (· * ·) a.2.choose_spec.2.2 b.2.choose_spec.2.2))
    rw [show (a * b).2.choose = a.2.choose * b.2.choose by exact_mod_cast h,
      padicValRat.mul a.2.choose_spec.1.ne' b.2.choose_spec.1.ne', zpow_add₀ (by norm_num)]
    simp [smul_smul, mul_comm]

/-- The sign of the parity of `v₂(det g)` on the rational similitudes, a discontinuous character
of a group that is not connected, whose differential vanishes, has no highest weight. -/
theorem not_isHighestWeightRepresentation_discontinuous (μ : Dual ℂ (cartan ℂ)) :
    ¬ IsHighestWeightRepresentation (cartan ℂ) b incl parityCharacter μ := by
  intro hπ
  have := Fact.mk Nat.prime_two
  let q : ℕ → ℚ := fun j => 1 + 1 / 2 ^ (2 * j + 1)
  have hq : ∀ j, 0 < q j := fun j => by positivity
  let g : ℕ → rationalSimilitudes := fun j =>
    ⟨((Real.sqrt (q j) : ℝ) : ℂ) • 1, q j, hq j, by
      have h : ((Real.sqrt (q j) : ℝ) : ℂ) * (Real.sqrt (q j) : ℝ) = (q j : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by exact_mod_cast (hq j).le),
          Complex.ofReal_ratCast]
      refine ⟨?_, by simp [sq, h]⟩
      rw [conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, h]⟩
  have hg : Filter.Tendsto g Filter.atTop (nhds 1) := by
    refine tendsto_subtype_rng.2 ?_
    have h2 : Filter.Tendsto (fun j : ℕ => ((q j : ℚ) : ℝ)) Filter.atTop (nhds 1) := by
      have h := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).comp
        (Filter.tendsto_atTop_mono (fun j => by omega : ∀ j : ℕ, j ≤ 2 * j + 1)
          Filter.tendsto_id)).inv_tendsto_atTop
      simpa [q, Function.comp_def] using h.const_add (1 : ℝ)
    simpa [g] using ((Complex.continuous_ofReal.comp Real.continuous_sqrt).tendsto 1 |>.comp h2
      ).smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hv : ∀ j, parityCharacter (g j) = -1 := fun j => by
    have hc : (g j).2.choose = q j := by
      exact_mod_cast (g j).2.choose_spec.2.2.symm.trans (show (g j).1.det = (q j : ℂ) by
        simp [g, sq, Real.mul_self_sqrt, (hq j).le])
    have hval : padicValRat 2 (q j) = -((2 * j + 1 : ℕ) : ℤ) := by
      have e : q j = ((2 ^ (2 * j + 1) + 1 : ℕ) : ℚ) / ((2 ^ (2 * j + 1) : ℕ) : ℚ) := by
        simp [q]
        field_simp
      rw [e, padicValRat.div (by positivity) (by positivity), padicValRat.of_nat,
        padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (by simp [Nat.pow_succ, Nat.dvd_add_right]),
        padicValNat.prime_pow]
      simp
    have e1 : ((-1 : ℂ) ^ (-((2 * j + 1 : ℕ) : ℤ))) = -1 := by
      rw [_root_.zpow_neg, zpow_natCast, Odd.neg_one_pow ⟨j, rfl⟩, inv_neg, inv_one]
    show (-1 : ℂ) ^ padicValRat 2 (g j).2.choose • (1 : Matrix (Fin 1) (Fin 1) ℂ) = -1
    rw [hc, hval, e1, neg_one_smul]
  have h := tendsto_nhds_unique ((hπ.continuous.tendsto 1).comp hg)
    (tendsto_const_nhds.congr fun j => (hv j).symm)
  rw [map_one] at h
  have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
  norm_num at h0

/-- The group of a highest weight representation is a connected group. -/
theorem group_and_connected {k : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} {φ : sl (Fin 2) ℂ →ₗ[ℂ] Matrix n n ℂ}
    {π : G →* Matrix (Fin k) (Fin k) ℂ} {μ : Dual ℂ (cartan ℂ)}
    (hπ : IsHighestWeightRepresentation (cartan ℂ) b φ π μ) :
    ConnectedSpace G ∧ ∀ g ∈ G, ∃ h ∈ G, h * g = 1 ∧ g * h = 1 :=
  ⟨Gauge.connectedSpace_of_closure_exp_eq hπ.generated,
    fun _ hg => Gauge.exists_inv_mem_of_closure_exp_eq hπ.generated hg⟩

/-- A matrix acts on an eigenvector of `A` as the exponential of the eigenvalue when it is the
exponential of `A`. -/
theorem exp_mulVec_eigen {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} {v : Fin k → ℂ} {c : ℂ}
    (h : A.mulVec v = c • v) : (NormedSpace.exp A).mulVec v = Complex.exp c • v := by
  let T : Matrix (Fin k) (Fin k) ℂ →L[ℂ] (Fin k → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℂ ℂ).flip v)
  have hpow : ∀ i : ℕ, (A ^ i).mulVec v = c ^ i • v := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have h1 := T.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const v
  have e : (fun i : ℕ => T ((i.factorial⁻¹ : ℂ) • A ^ i)) =
      fun i : ℕ => ((i.factorial⁻¹ : ℂ) • c ^ i) • v := funext fun i => by
    rw [map_smul]
    show _ • (A ^ i).mulVec v = _
    rw [hpow, smul_assoc]
  rw [e] at h1
  rw [← Complex.exp_eq_exp_ℂ] at h2
  exact h1.unique h2

/-- The highest weight is integral on the group: it takes a value in `2πiℤ` on every element of
the Cartan subalgebra that lies in the Lie algebra of the group and has the exponential `1`. -/
theorem exp_weight_eq_one {k : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} {φ : sl (Fin 2) ℂ →ₗ[ℂ] Matrix n n ℂ}
    {π : G →* Matrix (Fin k) (Fin k) ℂ} {μ : Dual ℂ (cartan ℂ)}
    (hπ : IsHighestWeightRepresentation (cartan ℂ) b φ π μ) (x : cartan ℂ)
    (hx : φ (x : sl (Fin 2) ℂ) ∈ Gauge.lieAlgebra G)
    (he : NormedSpace.exp (φ (x : sl (Fin 2) ℂ)) = 1) : Complex.exp (μ x) = 1 := by
  obtain ⟨ρ, hρ, hm⟩ := hπ.exists_highest
  obtain ⟨-, v, hv, -, hwt⟩ := hm.exists_matrix
  have h1 := hρ _ hx 1
  simp only [one_smul] at h1
  rw [show (⟨NormedSpace.exp (φ (x : sl (Fin 2) ℂ)), by simpa using hx 1⟩ : G) = 1 from
    Subtype.ext he, map_one] at h1
  have h2 := exp_mulVec_eigen (hwt x)
  rw [← h1, Matrix.one_mulVec] at h2
  by_contra hne
  refine hv ((smul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hne))
  rw [sub_smul, one_smul, ← h2, sub_self]

/-- The identification of `sl₂` with the complexified Lie algebra of `SO(3)`: `h`, `e`, `f` go to
`2i L₃`, `i L₁ - L₂`, `i L₁ + L₂`, with `Lⱼ` the infinitesimal rotations about the axes. -/
def rotation : sl (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun A := (2 * Complex.I * A.val 0 0) • Gauge.so3Mat 0 0 1 +
    (A.val 0 1) • (Complex.I • Gauge.so3Mat 1 0 0 - Gauge.so3Mat 0 1 0) +
    (A.val 1 0) • (Complex.I • Gauge.so3Mat 1 0 0 + Gauge.so3Mat 0 1 0)
  map_add' A B := by
    simp [mul_add, add_smul]
    abel
  map_smul' c A := by
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
      smul_smul]
    ring_nf

/-- The group generated by the exponentials of the Lie algebra of `SO(3)`. -/
def rotationGroup : Submonoid (Matrix (Fin 3) (Fin 3) ℂ) :=
  Submonoid.closure (NormedSpace.exp '' Gauge.lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
    (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)))

/-- The value of the identification. -/
theorem rotation_apply (A : sl (Fin 2) ℂ) : rotation A =
    (2 * Complex.I * A.val 0 0) • Gauge.so3Mat 0 0 1 +
      (A.val 0 1) • (Complex.I • Gauge.so3Mat 1 0 0 - Gauge.so3Mat 0 1 0) +
      (A.val 1 0) • (Complex.I • Gauge.so3Mat 1 0 0 + Gauge.so3Mat 0 1 0) :=
  rfl

/-- An element of `sl₂` has opposite diagonal entries. -/
theorem val_one_one (A : sl (Fin 2) ℂ) : A.val 1 1 = -A.val 0 0 := by
  have h : A.val.trace = 0 := A.2
  rw [Matrix.trace_fin_two] at h
  linear_combination h

/-- The identification with the Lie algebra of `SO(3)` takes brackets to commutators. -/
theorem rotation_lie (A B : sl (Fin 2) ℂ) :
    rotation ⁅A, B⁆ = rotation A * rotation B - rotation B * rotation A := by
  simp only [rotation_apply]
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [Gauge.so3Mat, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, val_one_one] <;>
    ring_nf <;> simp <;> ring

/-- The identification with the Lie algebra of `SO(3)` is injective. -/
theorem rotation_injective : Function.Injective rotation := by
  refine (injective_iff_map_eq_zero _).2 fun A hA => ?_
  rw [rotation_apply] at hA
  have h1 := congrFun (congrFun hA 1) 0
  have h2 := congrFun (congrFun hA 2) 1
  have h3 := congrFun (congrFun hA 0) 2
  simp [Gauge.so3Mat] at h1 h2 h3
  have h4 : A.val 0 1 + A.val 1 0 = 0 :=
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h2)
  refine Subtype.ext (Matrix.ext fun i l => ?_)
  fin_cases i <;> fin_cases l
  · simpa using h1
  · show A.val 0 1 = 0
    linear_combination (h4 - h3) / 2
  · show A.val 1 0 = 0
    linear_combination (h4 + h3) / 2
  · show A.val 1 1 = 0
    rw [val_one_one, h1, neg_zero]

/-- The Lie algebra of the group generated by the exponentials is that of `SO(3)`. -/
theorem lieAlgebra_rotationGroup : Gauge.lieAlgebra rotationGroup =
    Gauge.lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map (Complex.ofRealHom.mapMatrix :
      Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) := by
  refine Set.Subset.antisymm
    (fun X hX t => Gauge.closure_exp_lieAlgebra_le _ (hX t)) fun X hX t => ?_
  refine Submonoid.subset_closure ⟨t • X, fun u => ?_, rfl⟩
  rw [smul_smul]
  exact hX _

/-- The infinitesimal rotations lie in the Lie algebra of the group. -/
theorem so3Mat_mem_lieAlgebra (x y z : ℝ) :
    Gauge.so3Mat x y z ∈ Gauge.lieAlgebra rotationGroup :=
  lieAlgebra_rotationGroup ▸
    (Gauge.mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).2 ⟨x, y, z, rfl⟩

/-- `sl₂` is the complexified Lie algebra of `SO(3)`. -/
theorem range_rotation :
    LinearMap.range rotation = Submodule.span ℂ (Gauge.lieAlgebra rotationGroup) := by
  refine le_antisymm ?_ (Submodule.span_le.2 fun X hX => ?_)
  · rintro _ ⟨A, rfl⟩
    have hm : ∀ x y z : ℝ, Gauge.so3Mat x y z ∈
        Submodule.span ℂ (Gauge.lieAlgebra rotationGroup) := fun x y z =>
      Submodule.subset_span (so3Mat_mem_lieAlgebra x y z)
    rw [rotation_apply]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (hm 0 0 1))
      (Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (hm 1 0 0)) (hm 0 1 0))))
      (Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (hm 1 0 0)) (hm 0 1 0)))
  · rw [lieAlgebra_rotationGroup] at hX
    obtain ⟨x, y, z, rfl⟩ :=
      (Gauge.mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists X).1 hX
    refine ⟨⟨(!![-(Complex.I / 2) * z, -(Complex.I / 2) * x - y / 2;
      -(Complex.I / 2) * x + y / 2, (Complex.I / 2) * z] : Matrix (Fin 2) (Fin 2) ℂ), ?_⟩, ?_⟩
    · show Matrix.trace (n := Fin 2) (R := ℂ) _ = 0
      simp [Matrix.trace_fin_two]
    · rw [rotation_apply]
      ext i l
      fin_cases i <;> fin_cases l <;> simp [Gauge.so3Mat] <;> ring_nf <;> simp

/-- A full turn about the third axis is the identity. -/
theorem exp_full_turn : NormedSpace.exp (Gauge.so3Mat 0 0 (-(2 * Real.pi))) = 1 := by
  let d : Fin 3 → ℂ := ![2 * Real.pi * Complex.I, -(2 * Real.pi * Complex.I), 0]
  let P : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 0; Complex.I, -Complex.I, 0; 0, 0, 1]
  let Q : Matrix (Fin 3) (Fin 3) ℂ :=
    !![1 / 2, -Complex.I / 2, 0; 1 / 2, Complex.I / 2, 0; 0, 0, 1]
  have hPQ : P * Q = 1 := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring_nf
    simp
  let U : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := ⟨P, Q, hPQ, mul_eq_one_comm.1 hPQ⟩
  have hd : Gauge.so3Mat 0 0 (-(2 * Real.pi)) = (U : Matrix (Fin 3) (Fin 3) ℂ) *
      Matrix.diagonal d * ((U⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [Units.eq_mul_inv_iff_mul_eq]
    show _ * P = P * _
    ext i l
    rw [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases l <;>
      simp [P, d, Gauge.so3Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> simp
  have he : NormedSpace.exp d = 1 := by
    ext i
    rw [Pi.coe_exp, Pi.one_apply, ← Complex.exp_eq_exp_ℂ]
    fin_cases i <;> simp [d, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  rw [hd, Matrix.exp_units_conj, Matrix.exp_diagonal, he, Pi.one_def, Matrix.diagonal_one,
    mul_one, Units.mul_inv]

/-- Spin does not integrate: `sl₂` is the complexified Lie algebra of the connected rotation group
`SO(3)`, and no representation of that group has a highest weight that is odd on `h`. -/
theorem spin_not_integrable :
    ((∀ x y, rotation ⁅x, y⁆ = rotation x * rotation y - rotation y * rotation x) ∧
      Function.Injective rotation ∧
      LinearMap.range rotation = Submodule.span ℂ (Gauge.lieAlgebra rotationGroup) ∧
      Submonoid.closure (NormedSpace.exp '' Gauge.lieAlgebra rotationGroup) = rotationGroup) ∧
      ∀ (k : ℕ) (π : rotationGroup →* Matrix (Fin k) (Fin k) ℂ) (μ : Dual ℂ (cartan ℂ)) (j : ℤ),
        μ (hCartan ℂ) = 2 * j + 1 →
          ¬ IsHighestWeightRepresentation (cartan ℂ) b rotation π μ := by
  refine ⟨⟨rotation_lie, rotation_injective, range_rotation, ?_⟩, ?_⟩
  · rw [lieAlgebra_rotationGroup]
    rfl
  intro k π μ j hμ hπ
  let x : cartan ℂ := ((Real.pi : ℂ) * Complex.I) • hCartan ℂ
  have hx : rotation (x : sl (Fin 2) ℂ) = Gauge.so3Mat 0 0 (-(2 * Real.pi)) := by
    rw [rotation_apply]
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [x, Gauge.so3Mat, coe_hCartan, h, val_singleSubSingle] <;> ring_nf <;> simp
  have h1 := exp_weight_eq_one b hπ x (hx ▸ so3Mat_mem_lieAlgebra 0 0 _)
    (by rw [hx]; exact exp_full_turn)
  rw [map_smul, hμ, smul_eq_mul, show (Real.pi : ℂ) * Complex.I * (2 * (j : ℂ) + 1) =
      (j : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul] at h1
  norm_num at h1

/-- Integer spin integrates: the rotation group `SO(3)`, which is not simply connected, acts on
`ℂ³` with the highest weight that takes the value `2` on `h`. -/
theorem isHighestWeightRepresentation_rotation
    (hb : ∀ α : (cartan ℂ).root, b.IsPos α ↔ α.1 (hCartan ℂ) = 2) (μ : Dual ℂ (cartan ℂ))
    (hμ : μ (hCartan ℂ) = 2) :
    IsHighestWeightRepresentation (cartan ℂ) b rotation rotationGroup.subtype μ := by
  have hgen : Submonoid.closure (NormedSpace.exp '' Gauge.lieAlgebra rotationGroup) =
      rotationGroup := by
    rw [lieAlgebra_rotationGroup]
    rfl
  refine isHighestWeightRepresentation_of_exists_highest rotation_injective range_rotation hgen
    rotation_lie (fun x hx t => rfl) ?_
  have hirr : ∀ W : Submodule ℂ (Fin 3 → ℂ), (∀ x, ∀ w ∈ W, (rotation x).mulVec w ∈ W) →
      W = ⊥ ∨ W = ⊤ := by
    intro W hW
    refine or_iff_not_imp_left.2 fun hne => ?_
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hso : ∀ x y z : ℝ, ∀ u ∈ W, (Gauge.so3Mat x y z).mulVec u ∈ W := by
      intro x y z u hu
      obtain ⟨A, hA⟩ := (range_rotation ▸ Submodule.subset_span (so3Mat_mem_lieAlgebra x y z) :
        Gauge.so3Mat x y z ∈ LinearMap.range rotation)
      exact hA ▸ hW A u hu
    have h1 := hso 1 0 0
    have h2 := hso 0 1 0
    have h3 := hso 0 0 1
    -- squares of the generators cut out the coordinates
    have hm : ∀ u ∈ W, (![u 0, 0, 0] : Fin 3 → ℂ) ∈ W ∧ (![0, u 1, 0] : Fin 3 → ℂ) ∈ W ∧
        (![0, 0, u 2] : Fin 3 → ℂ) ∈ W := fun u hu => by
      refine ⟨?_, ?_, ?_⟩
      · convert W.add_mem hu (h1 _ (h1 _ hu)) using 1
        funext i
        fin_cases i <;> simp [Gauge.so3Mat, dotProduct, Fin.sum_univ_three]
      · convert W.add_mem hu (h2 _ (h2 _ hu)) using 1
        funext i
        fin_cases i <;> simp [Gauge.so3Mat, dotProduct, Fin.sum_univ_three]
      · convert W.add_mem hu (h3 _ (h3 _ hu)) using 1
        funext i
        fin_cases i <;> simp [Gauge.so3Mat, dotProduct, Fin.sum_univ_three]
    have hall : ∀ a : ℂ, a ≠ 0 → (![a, 0, 0] : Fin 3 → ℂ) ∈ W → W = ⊤ := fun a ha h0 => by
      have e1 : (![0, a, 0] : Fin 3 → ℂ) ∈ W := by
        convert h3 _ h0 using 1
        funext i
        fin_cases i <;> simp [Gauge.so3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have e2 : (![0, 0, -a] : Fin 3 → ℂ) ∈ W := by
        convert h2 _ h0 using 1
        funext i
        fin_cases i <;> simp [Gauge.so3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      refine Submodule.eq_top_iff'.2 fun v => ?_
      convert W.add_mem (W.add_mem (W.smul_mem (v 0 / a) h0) (W.smul_mem (v 1 / a) e1))
        (W.smul_mem (-(v 2 / a)) e2) using 1
      funext i
      fin_cases i <;> simp [ha]
    by_cases h0 : w 0 = 0
    · by_cases h1' : w 1 = 0
      · have h2' : w 2 ≠ 0 := fun h => hw0 (funext fun i => by fin_cases i <;> assumption)
        refine hall (w 2) h2' ?_
        convert h2 _ (hm w hw).2.2 using 1
        funext i
        fin_cases i <;> simp [Gauge.so3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · refine hall (-(w 1)) (neg_ne_zero.2 h1') ?_
        convert h3 _ (hm w hw).2.1 using 1
        funext i
        fin_cases i <;> simp [Gauge.so3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · exact hall _ h0 (hm w hw).1
  refine isHighestWeightModule_toLin' rotation rotation_lie hirr (v := ![1, Complex.I, 0])
    (fun h0 => by simpa using congrFun h0 0) (fun α hα x hx => ?_) fun x => ?_
  · obtain ⟨h00, -, h10⟩ := val_eq_zero_of_mem_rootSpace ℂ hx
    have h2 := (hb α).1 hα
    have h00' : x.val 0 0 = 0 := h00 (by norm_num [h2])
    have h10' : x.val 1 0 = 0 := h10 (by norm_num [h2])
    rw [rotation_apply, h00', h10']
    funext i
    fin_cases i <;> simp [Gauge.so3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring_nf
    simp
  · have hx : μ x = 2 * x.1.val 0 0 := by
      conv_lhs => rw [eq_smul_hCartan ℂ x]
      rw [map_smul, hμ, smul_eq_mul, mul_comm]
    obtain ⟨h01, h10⟩ := (mem_cartan_iff ℂ _).1 x.2
    rw [rotation_apply, h01, h10, hx]
    funext i
    fin_cases i <;> simp [Gauge.so3Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    all_goals
      ring_nf
      try simp

/-- The value on `sl₂`: for each `m`, `SU(2)` has a representation of dimension `m + 1` with
highest weight `m ϖ`, and every one with that highest weight has that dimension. -/
theorem dim_of_highest (hb : ∀ α : (cartan ℂ).root, b.IsPos α ↔ α.1 (hCartan ℂ) = 2) (m : ℕ)
    (μ : Dual ℂ (cartan ℂ)) (hμ : μ (hCartan ℂ) = m) :
    (∃ π : specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      IsHighestWeightRepresentation (cartan ℂ) b incl π μ) ∧
      ∀ (k : ℕ) (π : specialUnitaryGroup (Fin 2) ℂ →* Matrix (Fin k) (Fin k) ℂ),
        IsHighestWeightRepresentation (cartan ℂ) b incl π μ → k = m + 1 := by
  let ρ : sl (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    LinearMap.toMatrix'.toLinearMap ∘ₗ (irrepHom ℂ m).toLinearMap
  have happ : ∀ (A : sl (Fin 2) ℂ) (w : Fin (m + 1) → ℂ),
      (ρ A).mulVec w = irrepHom ℂ m A w := fun A w => LinearMap.toMatrix'_mulVec _ w
  have hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x := fun x y => by
    show LinearMap.toMatrix' (irrepHom ℂ m ⁅x, y⁆) = _
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, LinearMap.toMatrix'_mul,
      LinearMap.toMatrix'_mul]
    rfl
  have hh : ∀ (A : sl (Fin 2) ℂ) (w : Fin (m + 1) → ℂ) (i : Fin (m + 1)),
      irrepHom ℂ m A w i = A.val 0 0 * (((m : ℂ) - 2 * (i : ℕ)) * w i) +
        A.val 0 1 * (if hi : (i : ℕ) + 1 < m + 1 then
          ((m : ℂ) - (i : ℕ)) * w ⟨i + 1, hi⟩ else 0) +
        A.val 1 0 * (if hi : 0 < (i : ℕ) then ((i : ℕ) : ℂ) * w ⟨i - 1, by omega⟩ else 0) :=
    fun A w i => rfl
  let v : Fin (m + 1) → ℂ := Pi.single 0 1
  have hv : ∀ (i : Fin (m + 1)), (i : ℕ) ≠ 0 → v i = 0 := fun i hi =>
    Pi.single_eq_of_ne (fun h => hi (by simp [h])) _
  have hm : IsHighestWeightModule (cartan ℂ) b (Matrix.toLin'.toLinearMap ∘ₗ ρ) μ := by
    refine ⟨fun x y => ?_, v, fun h0 => by simpa [v] using congrFun h0 0, fun α hα x hx => ?_,
      fun x => ?_, fun W hW hvW => ?_⟩
    · show Matrix.toLin' (ρ ⁅x, y⁆) = _
      rw [hρ, map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]
      rfl
    · obtain ⟨h00, -, h10⟩ := val_eq_zero_of_mem_rootSpace ℂ hx
      have h2 := (hb α).1 hα
      show (ρ x).mulVec v = 0
      funext i
      rw [happ, hh, h00 (by norm_num [h2]), h10 (by norm_num [h2])]
      simp [hv]
    · obtain ⟨h01, h10⟩ := (mem_cartan_iff ℂ _).1 x.2
      have hx : μ x = x.1.val 0 0 * m := by
        conv_lhs => rw [eq_smul_hCartan ℂ x]
        rw [map_smul, hμ, smul_eq_mul]
      show (ρ x.1).mulVec v = _
      funext i
      rw [happ, hh, h01, h10, Pi.smul_apply, smul_eq_mul, hx]
      rcases eq_or_ne (i : ℕ) 0 with h | h
      · simp [h]
        ring
      · simp [hv i h]
    · have hstep : ∀ i : ℕ, ∀ hi : i < m + 1, (Pi.single ⟨i, hi⟩ 1 : Fin (m + 1) → ℂ) ∈ W := by
        intro i
        induction i with
        | zero => exact fun _ => hvW
        | succ i ih =>
          intro hi
          have hf := W.smul_mem ((i + 1 : ℂ))⁻¹ (hW (f ℂ) _ (ih (by omega)))
          convert hf using 1
          funext j
          rw [Pi.smul_apply, smul_eq_mul]
          show _ = _ * ((ρ (f ℂ)).mulVec _ j)
          rw [happ, hh, (f_val ℂ).1, (f_val ℂ).2.1, (f_val ℂ).2.2]
          rcases eq_or_ne (j : ℕ) (i + 1) with h | h
          · have hji : j = ⟨i + 1, hi⟩ := Fin.ext h
            subst hji
            simp [Nat.cast_add_one_ne_zero i]
          · rw [Pi.single_eq_of_ne (fun e => h (by simp [e]))]
            rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
            · simp [h0]
            · rw [dif_pos h0]
              simp
              refine Or.inr (Or.inr (Pi.single_eq_of_ne (fun e => h ?_) _))
              simp [Fin.ext_iff] at e
              omega
      refine Submodule.eq_top_iff'.2 fun w => ?_
      rw [pi_eq_sum_univ' w]
      exact W.sum_mem fun i _ => W.smul_mem _ (hstep i i.2)
  obtain ⟨hρ', w, hw, hpos, hwt⟩ := hm.exists_matrix
  obtain ⟨π, hπ⟩ := isSimplyConnectedCompactForm_specialUnitaryGroup_two
    |>.exists_isHighestWeightRepresentation (Nat.succ_pos m) ρ hρ
      (fun _ hW => hm.eq_bot_or_eq_top hW) hw hpos hwt
  exact ⟨⟨π, hπ⟩, fun _ _ hπ' => dim_eq hπ hπ'⟩

section Rank

variable {ι : Type*} [Fintype ι] {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} (bas : LieAlgebra.Basis ι H)

/-- A vector that the generators `e` of a Chevalley basis kill is killed by all root vectors of
positive roots, and the generators `h` determine its weight. -/
theorem highest_of_basis [H.IsCartanSubalgebra] {k : ℕ} {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ}
    (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) {v : Fin k → ℂ}
    (he : ∀ i, (ρ (bas.e i)).mulVec v = 0) {μ : Dual ℂ H}
    (hh : ∀ i, (ρ (bas.h i)).mulVec v = μ (bas.h' i) • v) :
    (∀ α : H.root, bas.base.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → ℂ), (ρ x).mulVec v = 0) ∧
      ∀ h : H, (ρ (h : L)).mulVec v = μ h • v := by
  constructor
  · let p : LieSubalgebra ℂ L :=
      { carrier := {x | (ρ x).mulVec v = 0}
        add_mem' := fun {x y} hx hy => by
          change (ρ (x + y)).mulVec v = 0
          rw [map_add, Matrix.add_mulVec, hx, hy, add_zero]
        zero_mem' := by
          change (ρ 0).mulVec v = 0
          rw [map_zero, Matrix.zero_mulVec]
        smul_mem' := fun c x hx => by
          change (ρ (c • x)).mulVec v = 0
          rw [map_smul, Matrix.smul_mulVec, hx, smul_zero]
        lie_mem' := fun {x y} hx hy => by
          change (ρ ⁅x, y⁆).mulVec v = 0
          rw [hρ, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, hy,
            Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero] }
    have hs : ∀ α ∈ bas.base.support, ∀ x ∈ rootSpace H (α.1 : H → ℂ), x ∈ p := by
      intro α hα x hx
      obtain ⟨i, hi⟩ := bas.baseSupportEquiv.surjective ⟨α, hα⟩
      have hαi : (α.1 : H → ℂ) = bas.baseSupp i := by
        have := bas.coe_baseSupportEquiv_apply i
        rw [hi] at this
        exact congrArg (fun f : Dual ℂ H => (f : H → ℂ)) this
      have hei : bas.e i ∈ rootSpace H (α.1 : H → ℂ) := by
        rw [hαi]
        exact (mem_genWeightSpace _ _ _).mpr fun z => ⟨1, by simp⟩
      obtain ⟨c, rfl⟩ : ∃ c : ℂ, c • bas.e i = x := by
        simpa using (finrank_eq_one_iff_of_nonzero' ⟨bas.e i, hei⟩
          (by simpa using (bas.sl2 i).e_ne_zero)).mp
          (finrank_rootSpace_eq_one α.1 ((Finset.mem_filter.1 α.2).2)) ⟨x, hx⟩
      exact p.smul_mem c (he i)
    intro α hα x hx
    refine hα.induction_on_add (p := fun α => ∀ x ∈ rootSpace H (α.1 : H → ℂ), x ∈ p) hs ?_ x hx
    intro i j l hl hi hj x hx
    refine mem_of_mem_rootSpace_add (α := i.1) (β := j.1) (γ := l.1) (Finset.mem_filter.1 i.2).2
      (Finset.mem_filter.1 l.2).2 ?_ p hi (hs j hj) hx
    exact congrArg (fun f : Dual ℂ H => (f : H → ℂ)) hl
  · intro h
    have hmem : h ∈ Submodule.span ℂ (Set.range bas.h') := by
      have h1 : (h : L) ∈ Submodule.span ℂ (Set.range bas.h) :=
        (SetLike.ext_iff.1 bas.coe_cartan_eq_span (h : L)).1 h.2
      have h2 : Set.range bas.h = H.toSubmodule.subtype '' Set.range bas.h' := by
        rw [← Set.range_comp]
        rfl
      rw [h2, Submodule.span_image] at h1
      obtain ⟨y, hy, hyh⟩ := h1
      exact (Subtype.ext hyh : y = h) ▸ hy
    induction hmem using Submodule.span_induction with
    | mem h hh' => obtain ⟨i, rfl⟩ := hh'; exact hh i
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Submodule.coe_add, map_add, Matrix.add_mulVec, hx, hy, map_add, add_smul]
    | smul c x _ hx =>
      rw [Submodule.coe_smul, map_smul, Matrix.smul_mulVec, hx, map_smul, smul_assoc]

end Rank

/-- The inclusion of `slₙ` in the matrices. -/
def inclOf (n : ℕ) : sl (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (sl (Fin n) ℂ).toSubmodule.subtype

/-- The inclusion sends an element to its matrix. -/
theorem inclOf_apply (n : ℕ) (x : sl (Fin n) ℂ) : inclOf n x = x.val :=
  rfl

/-- `SU(n)` is a simply connected compact form of `slₙ`. -/
theorem isSimplyConnectedCompactForm_specialUnitaryGroup (n : ℕ) :
    IsSimplyConnectedCompactForm (specialUnitaryGroup (Fin n) ℂ) (inclOf n) where
  isUnit := fun _ hg => Gauge.isUnit_of_mem_specialUnitaryGroup hg
  isCompact := Gauge.isCompact_specialUnitaryGroup
  simplyConnectedSpace := Gauge.simplyConnectedSpace_specialUnitaryGroup n
  map_lie := fun x y => by simp [inclOf_apply, Ring.lie_def]
  injective := Subtype.val_injective
  range_eq := by
    ext M
    rw [Gauge.mem_span_lieAlgebra_specialUnitaryGroup_iff, inclOf, Submodule.range_subtype]
    rfl

/-- A subspace that all matrices of trace zero keep is trivial. -/
theorem eq_bot_or_eq_top_of_trace_eq_zero {k : ℕ} (W : Submodule ℂ (Fin (k + 2) → ℂ))
    (hW : ∀ A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ, A.trace = 0 → ∀ w ∈ W, A.mulVec w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := Function.ne_iff.1 hw0
  have hoff : ∀ i, i ≠ j → (Pi.single i 1 : Fin (k + 2) → ℂ) ∈ W := fun i hi => by
    have h1 := hW (Matrix.single i j (w j)⁻¹) (Matrix.trace_single_eq_of_ne _ _ _ hi) w hw
    rwa [Matrix.single_mulVec, inv_mul_cancel₀ hj] at h1
  obtain ⟨i, hi⟩ : ∃ i : Fin (k + 2), i ≠ j := exists_ne j
  have hjj : (Pi.single j 1 : Fin (k + 2) → ℂ) ∈ W := by
    have h1 := hW (Matrix.single j i 1) (Matrix.trace_single_eq_of_ne _ _ _ hi.symm) _ (hoff i hi)
    rwa [Matrix.single_mulVec, Pi.single_eq_same, one_mul] at h1
  refine (Submodule.eq_top_iff').2 fun x => ?_
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun l _ => ?_
  rw [show (Pi.single l (x l) : Fin (k + 2) → ℂ) = x l • Pi.single l 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]]
  refine W.smul_mem _ ?_
  by_cases hl : l = j
  · exact hl ▸ hjj
  · exact hoff l hl

/-- The complex conjugate representation of `SU(n)`, which is the dual of the standard one. -/
def conjOf (n : ℕ) : specialUnitaryGroup (Fin n) ℂ →* Matrix (Fin n) (Fin n) ℂ :=
  (starRingEnd ℂ).mapMatrix.toMonoidHom.comp (specialUnitaryGroup (Fin n) ℂ).subtype

/-- In every rank: for the base of `sl_(k+2)` whose simple root vectors stand next to the diagonal,
above it, the standard representation of `SU(k + 2)` has the first fundamental weight as its
highest weight, and the complex conjugate representation the last one. -/
theorem exists_isHighestWeightRepresentation_specialUnitaryGroup (k : ℕ) :
    ∃ (H : LieSubalgebra ℂ (sl (Fin (k + 2)) ℂ)) (bas : LieAlgebra.Basis (Fin (k + 1)) H)
      (_ : H.IsCartanSubalgebra) (_ : IsKilling ℂ (sl (Fin (k + 2)) ℂ)),
      (∀ i, (bas.h i).val = Matrix.single i.castSucc i.castSucc (1 : ℂ) -
          Matrix.single i.succ i.succ 1 ∧
        (bas.e i).val = Matrix.single i.castSucc i.succ (1 : ℂ)) ∧
      (∀ μ : Dual ℂ H, (∀ i, μ (bas.h' i) = if i = 0 then 1 else 0) →
        IsHighestWeightRepresentation H bas.base (inclOf (k + 2))
          (specialUnitaryGroup (Fin (k + 2)) ℂ).subtype μ) ∧
      ∀ μ : Dual ℂ H, (∀ i, μ (bas.h' i) = if i = Fin.last k then 1 else 0) →
        IsHighestWeightRepresentation H bas.base (inclOf (k + 2)) (conjOf (k + 2)) μ := by
  obtain ⟨H, bas, -, hval⟩ := exists_basis_cartanMatrix_A_coe ℂ (k + 1)
  have hC := bas.isCartanSubalgebra
  have hK : IsKilling ℂ (sl (Fin (k + 2)) ℂ) := by
    have := SlTrace.isSimple_sl k
    infer_instance
  have hG := isSimplyConnectedCompactForm_specialUnitaryGroup (k + 2)
  refine ⟨H, bas, hC, hK, fun i => ⟨(hval i).1, (hval i).2.1⟩, fun μ hμ => ?_, fun μ hμ => ?_⟩
  · have hv := highest_of_basis bas (ρ := inclOf (k + 2)) hG.map_lie
      (v := Pi.single 0 1) (fun i => ?_) (μ := μ) fun i => ?_
    · refine (isHighestWeightRepresentation_iff hG).2 ⟨continuous_subtype_val, Nat.succ_pos _,
        eq_bot_or_eq_top_of_differential (ρ := inclOf (k + 2)) hG.injective
          hG.range_eq (fun _ _ _ => rfl) fun W hW =>
            eq_bot_or_eq_top_of_trace_eq_zero W fun A hA => hW ⟨A, hA⟩,
        _, hG.map_lie, fun _ _ _ => rfl, Pi.single 0 1, ?_, hv⟩
      exact fun h => one_ne_zero (α := ℂ) (by simpa using congrFun h 0)
    · change (bas.e i).val.mulVec _ = 0
      rw [(hval i).2.1, Matrix.single_mulVec]
      simp
    · change (bas.h i).val.mulVec _ = _
      rw [(hval i).1, hμ, Matrix.sub_mulVec, Matrix.single_mulVec, Matrix.single_mulVec]
      by_cases hi : i = 0
      · subst hi
        simp [Pi.single]
      · simp [hi]
  · let ρ : sl (Fin (k + 2)) ℂ →ₗ[ℂ] Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
      -((Matrix.transposeLinearEquiv _ _ ℂ ℂ).toLinearMap ∘ₗ inclOf (k + 2))
    have hρ : ∀ x, ρ x = -x.valᵀ := fun x => rfl
    have hlie : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x := fun x y => by
      simp only [hρ, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.transpose_sub,
        Matrix.transpose_mul, neg_mul_neg]
      abel
    have hexp : ∀ (x : sl (Fin (k + 2)) ℂ)
        (hx : inclOf (k + 2) x ∈ Gauge.lieAlgebra (specialUnitaryGroup (Fin (k + 2)) ℂ)) (t : ℝ),
        conjOf (k + 2) ⟨NormedSpace.exp (t • inclOf (k + 2) x), hx t⟩ =
          NormedSpace.exp (t • ρ x) := fun x hx t => by
      have h1 : x.valᴴ = -x.val := ((Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).1 hx).1
      have h2 : t • ρ x = ((t • x.val)ᴴ)ᵀ := by
        rw [hρ, Matrix.conjTranspose_smul, h1, star_trivial, Matrix.transpose_smul,
          Matrix.transpose_neg]
      rw [h2, Matrix.exp_transpose, Matrix.exp_conjTranspose]
      rfl
    have hv := highest_of_basis bas (ρ := ρ) hlie
      (v := Pi.single (Fin.last (k + 1)) 1) (fun i => ?_) (μ := μ) fun i => ?_
    · refine (isHighestWeightRepresentation_iff hG).2 ⟨?_, Nat.succ_pos _,
        eq_bot_or_eq_top_of_differential (ρ := ρ) hG.injective hG.range_eq hexp fun W hW =>
            eq_bot_or_eq_top_of_trace_eq_zero W fun A hA w hw => ?_,
        ρ, hlie, hexp, Pi.single (Fin.last (k + 1)) 1, ?_, hv⟩
      · exact continuous_subtype_val.matrix_map Complex.continuous_conj
      · have h1 := W.neg_mem (hW ⟨Aᵀ, by
          change Matrix.trace Aᵀ = 0
          rw [Matrix.trace_transpose, hA]⟩ w hw)
        rwa [hρ, Matrix.transpose_transpose, Matrix.neg_mulVec, neg_neg] at h1
      · exact fun h => one_ne_zero (α := ℂ) (by simpa using congrFun h (Fin.last (k + 1)))
    · rw [hρ, (hval i).2.1, Matrix.transpose_single, Matrix.neg_mulVec, Matrix.single_mulVec]
      simp [Fin.ext_iff, i.2.ne']
    · rw [hρ, (hval i).1, hμ, Matrix.transpose_sub, Matrix.transpose_single,
        Matrix.transpose_single, neg_sub, Matrix.sub_mulVec, Matrix.single_mulVec,
        Matrix.single_mulVec]
      by_cases hi : i = Fin.last k
      · subst hi
        simp [Pi.single]
      · simp [hi]

end CompactFormSanity

end LieAlgebra.IsKilling

end
