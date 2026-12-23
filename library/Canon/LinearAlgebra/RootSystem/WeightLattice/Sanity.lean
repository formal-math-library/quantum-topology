import Canon.LinearAlgebra.RootSystem.WeightLattice
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Semisimple.Defs

noncomputable section

namespace WeightLatticeSanity

open LieModule

lemma mul_bijective : Function.Bijective (LinearMap.mul ℚ ℚ) := by
  refine ⟨fun x y h => by simpa using LinearMap.congr_fun h 1, fun f => ⟨f 1, ?_⟩⟩
  ext; simp

/-- The roots `±2` of `A₁`. -/
def sl2RootEmb : Bool ↪ ℚ := ⟨fun b => bif b then 2 else -2, by
  intro a b h; cases a <;> cases b <;> first | rfl | (norm_num at h)⟩

/-- The coroots `±1` of `A₁`. -/
def sl2CorootEmb : Bool ↪ ℚ := ⟨fun b => bif b then 1 else -1, by
  intro a b h; cases a <;> cases b <;> first | rfl | (norm_num at h)⟩

@[simp] lemma sl2RootEmb_apply (b : Bool) : sl2RootEmb b = bif b then 2 else -2 := rfl
@[simp] lemma sl2CorootEmb_apply (b : Bool) : sl2CorootEmb b = bif b then 1 else -1 := rfl

/-- The root pairing `A₁` of `𝔰𝔩₂` over `ℚ`: `α = 2ϖ`, `α^∨ = 1`. -/
def sl2 : RootPairing Bool ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _ mul_bijective
  root := sl2RootEmb
  coroot := sl2CorootEmb
  root_coroot_two i := by cases i <;> norm_num
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> norm_num [Equiv.swap_apply_left, Equiv.swap_apply_right]
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> norm_num [Equiv.swap_apply_left, Equiv.swap_apply_right]

@[simp] lemma sl2_pairing (x y : ℚ) : sl2.toLinearMap x y = x * y := rfl
@[simp] lemma sl2_root (b : Bool) : sl2.root b = bif b then 2 else -2 := rfl
@[simp] lemma sl2_coroot (b : Bool) : sl2.coroot b = bif b then 1 else -1 := rfl
@[simp] lemma sl2_flip_pairing (y x : ℚ) : sl2.flip.toLinearMap y x = x * y := rfl
@[simp] lemma sl2_flip_coroot (b : Bool) : sl2.flip.coroot b = bif b then 2 else -2 := rfl

/-- The base `{α}` of `A₁`. -/
def sl2Base : sl2.Base where
  support := {true}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (sl2.ne_zero true)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (sl2.ne_zero' true)
  root_mem_or_neg_mem i := by
    cases i
    · right
      have h : -sl2.root false = sl2.root true := by simp
      rw [h]; exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
    · left; exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
  coroot_mem_or_neg_mem i := by
    cases i
    · right
      have h : -sl2.coroot false = sl2.coroot true := by simp
      rw [h]; exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩
    · left; exact AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩

@[simp] lemma sl2Base_support : sl2Base.support = {true} := rfl

/-- A one-dimensional torus over `ℚ`: no roots. -/
def torus : RootPairing Empty ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _ mul_bijective
  root := ⟨Empty.elim, fun a => a.elim⟩
  coroot := ⟨Empty.elim, fun a => a.elim⟩
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of the torus. -/
def torusBase : torus.Base where
  support := ∅
  linearIndepOn_root := by rw [Finset.coe_empty]; exact linearIndepOn_empty _ _
  linearIndepOn_coroot := by rw [Finset.coe_empty]; exact linearIndepOn_empty _ _
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- For `𝔰𝔩₂` the coweight lattice is `½ℤ`: `y ∈ P̌ ↔ ⟨α, y⟩ = 2y ∈ ℤ`. -/
theorem mem_coweightLattice_sl2 (y : ℚ) :
    y ∈ sl2.coweightLattice ↔ ∃ n : ℤ, 2 * y = n := by
  have hspan : y ∈ sl2.flip.rootSpan ℚ := by
    have h1 : (1 : ℚ) ∈ sl2.flip.rootSpan ℚ := Submodule.subset_span ⟨true, rfl⟩
    simpa using Submodule.smul_mem _ y h1
  have key : ∀ i : Bool, sl2.flip.coroot' i y = (bif i then 2 else -2) * y := fun i => rfl
  simp only [RootPairing.coweightLattice, RootPairing.weightLattice, Submodule.mem_inf,
    Submodule.restrictScalars_mem, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_range,
    LinearMap.coe_restrictScalars, key, Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast,
    Bool.forall_bool, cond_false, cond_true]
  refine ⟨fun ⟨_, _, n, hn⟩ => ⟨n, hn.symm⟩, fun ⟨n, hn⟩ => ⟨hspan, ⟨-n, ?_⟩, n, hn.symm⟩⟩
  push_cast; linarith

/-- For `𝔰𝔩₂` the fundamental coweight `½ = ϖ^∨` lies in the coweight lattice but not in the coroot
lattice `ℤ`: `P̌ ≠ Q̌`. -/
theorem half_mem_coweightLattice_not_mem_corootSpan :
    (1 / 2 : ℚ) ∈ sl2.coweightLattice ∧ (1 / 2 : ℚ) ∉ sl2.corootSpan ℤ := by
  refine ⟨(mem_coweightLattice_sl2 _).2 ⟨1, by norm_num⟩, fun h => ?_⟩
  have hle : sl2.corootSpan ℤ ≤ LinearMap.range (Algebra.linearMap ℤ ℚ) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    cases i
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩
  obtain ⟨n, hn⟩ := hle h
  simp only [Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast] at hn
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [hn]; norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- For a torus (no roots) the coweight lattice is `⊥`: it lies in the span of the coroots. -/
theorem coweightLattice_torus : torus.coweightLattice = ⊥ := by
  refine eq_bot_iff.2 fun y hy => ?_
  rw [RootPairing.coweightLattice, RootPairing.weightLattice] at hy
  have h : y ∈ torus.flip.rootSpan ℚ := (Submodule.mem_inf.1 hy).1
  have h0 : torus.flip.rootSpan ℚ = ⊥ := by
    rw [RootPairing.rootSpan, Set.range_eq_empty, Submodule.span_empty]
  rw [h0] at h
  exact (Submodule.mem_bot ℤ).2 ((Submodule.mem_bot ℚ).1 h)

/-- For `𝔰𝔩₂` the dominant weights are the non-negative integers: `P^{++} = ℕ ϖ`. -/
theorem mem_dominantWeights_sl2 (l : ℚ) : l ∈ sl2Base.dominantWeightMonoid ↔ ∃ n : ℕ, l = n := by
  show (∀ i ∈ sl2Base.support, ∃ n : ℕ, sl2.toLinearMap l (sl2.coroot i) = n) ↔ _
  rw [sl2Base_support]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h true (Finset.mem_singleton_self _)
    exact ⟨n, by simpa using hn⟩
  · rintro ⟨n, rfl⟩ i hi
    rw [Finset.mem_singleton.1 hi]
    exact ⟨n, by simp⟩

/-- For a torus every weight is dominant. -/
theorem dominantWeights_torus : torusBase.dominantWeightMonoid = ⊤ :=
  eq_top_iff.2 fun l _ =>
    show ∀ i ∈ torusBase.support, ∃ n : ℕ, torus.toLinearMap l (torus.coroot i) = n from
      fun i => i.elim

/-- For `𝔰𝔩₂` the dominant coweights are `½ℕ`: `⟨α, y⟩ = 2y ∈ ℕ`; in particular the fundamental
coweight `½` is dominant though it is not a sum of simple coroots. -/
theorem mem_dominantCoweights_sl2 (y : ℚ) :
    y ∈ sl2Base.dominantCoweights ↔ ∃ n : ℕ, 2 * y = n := by
  show (∀ i ∈ sl2Base.support, ∃ n : ℕ, sl2.flip.toLinearMap y (sl2.flip.coroot i) = n) ↔ _
  rw [sl2Base_support]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h true (Finset.mem_singleton_self _)
    exact ⟨n, by simpa [mul_comm] using hn⟩
  · rintro ⟨n, hn⟩ i hi
    rw [Finset.mem_singleton.1 hi]
    exact ⟨n, by simpa [mul_comm] using hn⟩

/-- For a torus every coweight is dominant. -/
theorem dominantCoweights_torus : torusBase.dominantCoweights = ⊤ :=
  eq_top_iff.2 fun y _ =>
    show ∀ i ∈ torusBase.support, ∃ n : ℕ, torus.flip.toLinearMap y (torus.flip.coroot i) = n from
      fun i => i.elim

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The plane `ℚ²` as a module over the abelian Lie algebra `ℚ`: `x` acts by
`x · [[1, 1], [0, 1]]`. -/
instance : LieRingModule ℚ (ℚ × ℚ) where
  bracket x v := (x * (v.1 + v.2), x * v.2)
  add_lie x y v := by ext <;> dsimp only <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  lie_add x v w := by ext <;> dsimp only <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  leibniz_lie x y v := by
    ext <;> dsimp only <;>
      simp only [Prod.fst_add, Prod.snd_add, LieRing.of_associative_ring_bracket] <;> ring

lemma plane_lie (x : ℚ) (v : ℚ × ℚ) : ⁅x, v⁆ = (x * (v.1 + v.2), x * v.2) := rfl

instance : LieModule ℚ ℚ (ℚ × ℚ) where
  smul_lie t x v := by
    simp only [plane_lie, Prod.smul_mk, smul_eq_mul]; ext <;> ring
  lie_smul t x v := by
    simp only [plane_lie, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]; ext <;> ring

/-- The line `k_λ` (`λ = id`) as a module over the abelian Lie algebra `ℚ`: `x` acts by `x`. -/
instance : LieRingModule ℚ (Fin 1 → ℚ) where
  bracket x v := x • v
  add_lie x y v := add_smul x y v
  lie_add x v w := smul_add x v w
  leibniz_lie x y v := by
    show x • y • v = ⁅x, y⁆ • v + y • x • v
    rw [LieRing.of_associative_ring_bracket, smul_smul, smul_smul, sub_smul, mul_comm x y]; abel

instance : LieModule ℚ ℚ (Fin 1 → ℚ) where
  smul_lie t x v := smul_assoc t x v
  lie_smul t x v := smul_comm x t v

/-- Example: `d_λ(L_λ) = 1`, for the abelian Lie algebra `ℚ` and `L_λ = k_λ`, `λ = id`. -/
theorem weightMultiplicity_line :
    weightMultiplicity ℚ ℚ (Fin 1 → ℚ) (LinearMap.id : Module.Dual ℚ ℚ) = 1 := by
  have h : weightSpace (Fin 1 → ℚ) ⇑(LinearMap.id : Module.Dual ℚ ℚ) = ⊤ :=
    eq_top_iff.2 fun v _ => (mem_weightSpace _ v).2 fun _ => rfl
  rw [weightMultiplicity, h]
  show Module.finrank ℚ ((⊤ : LieSubmodule ℚ ℚ (Fin 1 → ℚ)) : Submodule ℚ (Fin 1 → ℚ)) = 1
  rw [LieSubmodule.top_toSubmodule, finrank_top, Module.finrank_fin_fun]

/-- On the Jordan plane the weight `id` has multiplicity `1` (the eigenline `ℚ e₁`), although its
generalized weight space is all of `ℚ²`. -/
theorem weightMultiplicity_plane_id :
    weightMultiplicity ℚ ℚ (ℚ × ℚ) (LinearMap.id : Module.Dual ℚ ℚ) = 1 := by
  have h : (weightSpace (ℚ × ℚ) ⇑(LinearMap.id : Module.Dual ℚ ℚ) : Submodule ℚ (ℚ × ℚ)) =
      ℚ ∙ ((1 : ℚ), (0 : ℚ)) := by
    ext v
    rw [LieSubmodule.mem_toSubmodule, mem_weightSpace, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have e := congrArg Prod.fst (hv 1)
      simp only [plane_lie, LinearMap.id_apply, Prod.smul_fst, smul_eq_mul] at e
      refine ⟨v.1, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_mk, smul_eq_mul, mul_one]
      · simp only [Prod.smul_mk, smul_eq_mul, mul_zero]; linarith
    · rintro ⟨a, rfl⟩ x
      simp only [plane_lie, LinearMap.id_apply, Prod.smul_mk, smul_eq_mul]
      ext <;> ring
  show Module.finrank ℚ
    (weightSpace (ℚ × ℚ) ⇑(LinearMap.id : Module.Dual ℚ ℚ) : Submodule ℚ (ℚ × ℚ)) = 1
  rw [h]
  exact finrank_span_singleton (by simp)

/-- On the Jordan plane the weight `-id` has multiplicity `0`. -/
theorem weightMultiplicity_plane_neg :
    weightMultiplicity ℚ ℚ (ℚ × ℚ) (-LinearMap.id : Module.Dual ℚ ℚ) = 0 := by
  have hz : ∀ v ∈ weightSpace (ℚ × ℚ) ⇑(-LinearMap.id : Module.Dual ℚ ℚ), v = 0 := by
    intro v hv
    have h1 := (mem_weightSpace _ v).1 hv 1
    have e1 := congrArg Prod.fst h1
    have e2 := congrArg Prod.snd h1
    simp only [plane_lie, LinearMap.neg_apply, LinearMap.id_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at e1 e2
    exact Prod.ext (by rw [Prod.fst_zero]; linarith) (by rw [Prod.snd_zero]; linarith)
  have : Subsingleton (weightSpace (ℚ × ℚ) ⇑(-LinearMap.id : Module.Dual ℚ ℚ)) :=
    ⟨fun a b => Subtype.ext ((hz a a.2).trans (hz b b.2).symm)⟩
  exact Module.finrank_zero_of_subsingleton

/-- For any root pairing on `ℚ` with pairing `x y` and coroots `±1` (that is `A₁`), the fundamental
coweight `½` lies in the coweight lattice. Catches a coweight lattice taken to be the coroot
lattice `ℤ`. Catalogue: rt-def-weight-lattice-root-lattice-coweight-lattice-coroot-lattice. -/
theorem half_mem_coweightLattice_of_pairing (P : RootPairing Bool ℚ ℚ ℚ)
    (hp : ∀ x y : ℚ, P.toLinearMap x y = x * y)
    (hc : ∀ i, P.coroot i = bif i then 1 else -1) : (1 / 2 : ℚ) ∈ P.coweightLattice := by
  have hr : ∀ i, P.root i = bif i then 2 else -2 := by
    intro i; have h := P.root_coroot_two i; rw [hp, hc] at h
    cases i <;> simp at h ⊢ <;> linarith
  have h1 : (1 : ℚ) ∈ P.flip.rootSpan ℚ := Submodule.subset_span ⟨true, by simp [hc]⟩
  refine Submodule.mem_inf.2 ⟨by simpa using Submodule.smul_mem _ (1 / 2 : ℚ) h1, ?_⟩
  refine Submodule.mem_iInf _ |>.2 fun i => ⟨bif i then 1 else -1, ?_⟩
  show _ = P.toLinearMap (P.root i) (1 / 2)
  rw [hp, hr]; cases i <;> norm_num

/-- With no roots the coweight lattice is `⊥`, for every root pairing on `ℚ` indexed by `Empty`.
Catches a coweight lattice that drops the intersection with the span of the coroots.
Catalogue: rt-def-weight-lattice-root-lattice-coweight-lattice-coroot-lattice. -/
theorem coweightLattice_eq_bot_of_empty (P : RootPairing Empty ℚ ℚ ℚ) :
    P.coweightLattice = ⊥ := by
  refine eq_bot_iff.2 fun y hy => ?_
  have h : y ∈ P.flip.rootSpan ℚ := (Submodule.mem_inf.1 hy).1
  rw [RootPairing.rootSpan, Set.range_eq_empty, Submodule.span_empty] at h
  exact (Submodule.mem_bot ℤ).2 ((Submodule.mem_bot ℚ).1 h)

/-- For `A₁` (pairing `x y`, coroots `±1`, base `{α}`) the weight `ϖ = 1` is dominant and `-ϖ` is
not. Catches integrality without positivity and the anti-dominant sign.
Catalogue: rt-def-dominant-weight. -/
theorem one_mem_neg_one_not_mem_dominantWeightMonoid (P : RootPairing Bool ℚ ℚ ℚ) (b : P.Base)
    (hp : ∀ x y : ℚ, P.toLinearMap x y = x * y)
    (hc : ∀ i, P.coroot i = bif i then 1 else -1) (hb : b.support = {true}) :
    (1 : ℚ) ∈ b.dominantWeightMonoid ∧ (-1 : ℚ) ∉ b.dominantWeightMonoid := by
  refine ⟨fun i hi => ⟨1, ?_⟩, fun h => ?_⟩
  · rw [hb, Finset.coe_singleton, Set.mem_singleton_iff] at hi; subst hi; rw [hp, hc]; norm_num
  · obtain ⟨n, hn⟩ := h true (by rw [hb]; exact Finset.mem_singleton_self _)
    rw [hp, hc] at hn; norm_num at hn
    have : (0 : ℚ) ≤ n := n.cast_nonneg
    linarith

/-- With no roots every weight and every coweight is dominant, for every root pairing on `ℚ`
indexed by `Empty` and each of its bases. Catches a dominance that also asks for the root
lattice and dominant coweights taken to be the cone of the simple coroots.
Catalogue: rt-def-dominant-weight. -/
theorem dominant_eq_top_of_empty (P : RootPairing Empty ℚ ℚ ℚ) (b : P.Base) :
    b.dominantWeightMonoid = ⊤ ∧ b.dominantCoweights = ⊤ :=
  ⟨eq_top_iff.2 fun _ _ i => i.elim, eq_top_iff.2 fun _ _ i => i.elim⟩

/-- A nonzero vector of weight `μ` in a finite-dimensional Lie module makes the multiplicity of `μ`
positive. Catches the multiplicity of `-μ` counted instead.
Catalogue: rt-def-weight-multiplicity. -/
theorem weightMultiplicity_pos_of_weight_vector {L V : Type} [LieRing L] [LieAlgebra ℚ L]
    [AddCommGroup V] [Module ℚ V] [LieRingModule L V] [LieModule ℚ L V] [Module.Finite ℚ V]
    (μ : Module.Dual ℚ L) (v : V) (hv : v ≠ 0) (h : ∀ x : L, ⁅x, v⁆ = μ x • v) :
    0 < weightMultiplicity ℚ L V μ := by
  have hmem : v ∈ (weightSpace V μ : Submodule ℚ V) := (mem_weightSpace (⇑μ) v).2 h
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, hmem⟩, by simpa using hv⟩

section StandardRepresentation

open LieAlgebra.SpecialLinear Matrix

/-- The Cartan subalgebra of `𝔰𝔩₂(ℚ)`: its diagonal matrices `diag(a, -a)`. -/
def sl2Cartan : LieSubalgebra ℚ (sl (Fin 2) ℚ) where
  carrier := {A | A.1 0 1 = 0 ∧ A.1 1 0 = 0}
  add_mem' := by
    rintro A B ⟨a1, a2⟩ ⟨b1, b2⟩
    exact ⟨by show A.1 0 1 + B.1 0 1 = 0; rw [a1, b1, add_zero],
      by show A.1 1 0 + B.1 1 0 = 0; rw [a2, b2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c A ⟨a1, a2⟩
    exact ⟨by show c * A.1 0 1 = 0; rw [a1, mul_zero], by show c * A.1 1 0 = 0; rw [a2, mul_zero]⟩
  lie_mem' := by
    rintro A B ⟨a1, a2⟩ ⟨b1, b2⟩
    constructor
    · show (A.1 * B.1 - B.1 * A.1) 0 1 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, a1, b1]
    · show (A.1 * B.1 - B.1 * A.1) 1 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, a2, b2]

/-- The fundamental weight `ϖ` of `𝔰𝔩₂`: `diag(a, -a) ↦ a`. -/
def sl2Fund : Module.Dual ℚ sl2Cartan where
  toFun A := A.1.1 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sl2Fund_apply (A : sl2Cartan) : sl2Fund A = A.1.1 0 0 := rfl

/-- The action of the Cartan subalgebra on the standard representation `ℚ²`. -/
lemma sl2Cartan_lie (A : sl2Cartan) (v : Fin 2 → ℚ) :
    ⁅A, v⁆ = ![sl2Fund A * v 0, -sl2Fund A * v 1] := by
  have h01 : A.1.1 0 1 = 0 := A.2.1
  have h10 : A.1.1 1 0 = 0 := A.2.2
  have htr : A.1.1 0 0 + A.1.1 1 1 = 0 := by
    have h : Matrix.trace A.1.1 = 0 := A.1.2
    rwa [Matrix.trace_fin_two] at h
  show A.1.1 *ᵥ v = _
  ext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_two, h01, sl2Fund_apply]
  · simp [mulVec, dotProduct, Fin.sum_univ_two, h10, sl2Fund_apply]
    linear_combination v 1 * htr

/-- The coroot `h = diag(1, -1)`, which spans the Cartan subalgebra. -/
def sl2H : sl2Cartan :=
  ⟨⟨!![1, 0; 0, -1], show Matrix.trace !![(1 : ℚ), 0; 0, -1] = 0 by simp [Matrix.trace_fin_two]⟩,
    rfl, rfl⟩

lemma sl2Fund_sl2H : sl2Fund sl2H = 1 := rfl

/-- Every element of the Cartan subalgebra is a multiple of `h`. -/
lemma eq_smul_sl2H (A : sl2Cartan) : A = sl2Fund A • sl2H := by
  have h01 : A.1.1 0 1 = 0 := A.2.1
  have h10 : A.1.1 1 0 = 0 := A.2.2
  have htr : A.1.1 0 0 + A.1.1 1 1 = 0 := by
    have h : Matrix.trace A.1.1 = 0 := A.1.2
    rwa [Matrix.trace_fin_two] at h
  refine Subtype.ext (Subtype.ext ?_)
  show A.1.1 = sl2Fund A • !![1, 0; 0, -1]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [sl2Fund_apply]
  · simp [h01]
  · simp [h10]
  · simp [sl2Fund_apply]; linarith

/-- A weight of the Cartan subalgebra is determined by its value on `h`. -/
lemma dual_ext_sl2H {μ ν : Module.Dual ℚ sl2Cartan} (h : μ sl2H = ν sl2H) : μ = ν := by
  ext A
  rw [eq_smul_sl2H A, map_smul, map_smul, h]

/-- The weight space of `μ` in the standard representation of `𝔰𝔩₂`, in coordinates. -/
lemma mem_weightSpace_sl2 (μ : Module.Dual ℚ sl2Cartan) (v : Fin 2 → ℚ) :
    v ∈ weightSpace (Fin 2 → ℚ) μ ↔ (1 - μ sl2H) * v 0 = 0 ∧ (1 + μ sl2H) * v 1 = 0 := by
  rw [mem_weightSpace]
  constructor
  · intro h
    have e := h sl2H
    rw [sl2Cartan_lie, sl2Fund_sl2H] at e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp at e0 e1
    constructor <;> linarith
  · rintro ⟨h0, h1⟩ A
    rw [sl2Cartan_lie]
    have hA : μ A = sl2Fund A * μ sl2H := by
      conv_lhs => rw [eq_smul_sl2H A, map_smul, smul_eq_mul]
    ext i
    fin_cases i
    · show sl2Fund A * v 0 = μ A * v 0
      rw [hA]; linear_combination sl2Fund A * h0
    · show -sl2Fund A * v 1 = μ A * v 1
      rw [hA]; linear_combination -sl2Fund A * h1

/-- `d_ϖ(L_ϖ) = 1`: in the standard representation `L_ϖ = ℚ²` of `𝔰𝔩₂`, with `𝔥` the
diagonal matrices, the highest weight `ϖ` has multiplicity one. -/
theorem weightMultiplicity_sl2_fund :
    weightMultiplicity ℚ sl2Cartan (Fin 2 → ℚ) sl2Fund = 1 := by
  have h : (weightSpace (Fin 2 → ℚ) ⇑sl2Fund : Submodule ℚ (Fin 2 → ℚ)) = ℚ ∙ ![1, 0] := by
    ext v
    rw [LieSubmodule.mem_toSubmodule, mem_weightSpace_sl2, sl2Fund_sl2H,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨-, h1⟩
      refine ⟨v 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp; linarith
    · rintro ⟨a, rfl⟩
      simp
  show Module.finrank ℚ (weightSpace (Fin 2 → ℚ) ⇑sl2Fund : Submodule ℚ (Fin 2 → ℚ)) = 1
  rw [h]
  exact finrank_span_singleton (by simp)

/-- `d_{-ϖ}(L_ϖ) = 1`: the lowest weight `-ϖ = ϖ - α` of the standard representation of
`𝔰𝔩₂` has multiplicity one. -/
theorem weightMultiplicity_sl2_neg_fund :
    weightMultiplicity ℚ sl2Cartan (Fin 2 → ℚ) (-sl2Fund) = 1 := by
  have h : (weightSpace (Fin 2 → ℚ) ⇑(-sl2Fund) : Submodule ℚ (Fin 2 → ℚ)) = ℚ ∙ ![0, 1] := by
    ext v
    rw [LieSubmodule.mem_toSubmodule, mem_weightSpace_sl2, LinearMap.neg_apply, sl2Fund_sl2H,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨h0, -⟩
      refine ⟨v 1, ?_⟩
      ext i
      fin_cases i
      · simp; linarith
      · simp
    · rintro ⟨a, rfl⟩
      simp
  show Module.finrank ℚ (weightSpace (Fin 2 → ℚ) ⇑(-sl2Fund) : Submodule ℚ (Fin 2 → ℚ)) = 1
  rw [h]
  exact finrank_span_singleton (by simp)

/-- In the standard representation `L_ϖ` of `𝔰𝔩₂` every weight other than `±ϖ` has multiplicity
zero; in particular `d_μ(L_ϖ) = 0` whenever `μ ≤ ϖ` fails. -/
theorem weightMultiplicity_sl2_eq_zero (μ : Module.Dual ℚ sl2Cartan) (h1 : μ ≠ sl2Fund)
    (h2 : μ ≠ -sl2Fund) : weightMultiplicity ℚ sl2Cartan (Fin 2 → ℚ) μ = 0 := by
  have c1 : μ sl2H ≠ 1 := fun h => h1 (dual_ext_sl2H (by rw [h, sl2Fund_sl2H]))
  have c2 : μ sl2H ≠ -1 := fun h =>
    h2 (dual_ext_sl2H (by rw [h, LinearMap.neg_apply, sl2Fund_sl2H]))
  have hz : ∀ v ∈ weightSpace (Fin 2 → ℚ) ⇑μ, v = 0 := by
    intro v hv
    obtain ⟨e0, e1⟩ := (mem_weightSpace_sl2 μ v).1 hv
    have z0 : v 0 = 0 := (mul_eq_zero.1 e0).resolve_left (fun h => c1 (by linarith))
    have z1 : v 1 = 0 := (mul_eq_zero.1 e1).resolve_left (fun h => c2 (by linarith))
    ext i
    fin_cases i
    · exact z0
    · exact z1
  have : Subsingleton (weightSpace (Fin 2 → ℚ) ⇑μ) :=
    ⟨fun a b => Subtype.ext ((hz a a.2).trans (hz b b.2).symm)⟩
  exact Module.finrank_zero_of_subsingleton

/-- The weight `3ϖ = ϖ + α` lies above `ϖ`, so its multiplicity in `L_ϖ` is zero. -/
theorem weightMultiplicity_sl2_three_fund :
    weightMultiplicity ℚ sl2Cartan (Fin 2 → ℚ) ((3 : ℚ) • sl2Fund) = 0 := by
  refine weightMultiplicity_sl2_eq_zero _ (fun h => ?_) (fun h => ?_)
  · have := congrArg (fun f => f sl2H) h
    simp [sl2Fund_sl2H] at this
  · have := congrArg (fun f => f sl2H) h
    simp [sl2Fund_sl2H] at this
    norm_num at this

/-- The raising operator `e` of `𝔰𝔩₂` on the standard representation: `e · v = (v₁, 0)`. -/
lemma sl2E_lie (v : Fin 2 → ℚ) :
    ⁅(single 0 1 (by decide) 1 : sl (Fin 2) ℚ), v⁆ = ![v 1, 0] := by
  show Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) *ᵥ v = _
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Matrix.single_apply]

/-- The lowering operator `f` of `𝔰𝔩₂` on the standard representation: `f · v = (0, v₀)`. -/
lemma sl2F_lie (v : Fin 2 → ℚ) :
    ⁅(single 1 0 (by decide) 1 : sl (Fin 2) ℚ), v⁆ = ![0, v 0] := by
  show Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ) *ᵥ v = _
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Matrix.single_apply]

/-- The vector `e₀ = (1, 0)` is a highest weight vector of weight `ϖ` in the standard
representation of `𝔰𝔩₂`: it is killed by `e` and `𝔥` acts on it through `ϖ`. -/
theorem sl2_highest_weight_vector :
    ⁅(single 0 1 (by decide) 1 : sl (Fin 2) ℚ), (![1, 0] : Fin 2 → ℚ)⁆ = 0 ∧
      ∀ A : sl2Cartan, ⁅A, (![1, 0] : Fin 2 → ℚ)⁆ = sl2Fund A • ![1, 0] := by
  refine ⟨?_, fun A => ?_⟩
  · rw [sl2E_lie]; ext i; fin_cases i <;> rfl
  · rw [sl2Cartan_lie]; ext i; fin_cases i <;> simp

/-- The standard representation `ℚ²` of `𝔰𝔩₂(ℚ)` is irreducible, so that it is the module `L_ϖ`
of the source. -/
theorem isIrreducible_sl2_std : LieModule.IsIrreducible ℚ (sl (Fin 2) ℚ) (Fin 2 → ℚ) := by
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ N, v ≠ 0 := by
    by_contra h
    push Not at h
    exact hN ((LieSubmodule.eq_bot_iff N).2 h)
  have h0 : (![1, 0] : Fin 2 → ℚ) ∈ N := by
    by_cases h1 : v 1 = 0
    · have hv00 : v 0 ≠ 0 := fun h => hv0 (by ext i; fin_cases i <;> assumption)
      have e : (![1, 0] : Fin 2 → ℚ) = (v 0)⁻¹ • v := by
        ext i
        fin_cases i
        · simp [hv00]
        · simp [h1]
      rw [e]
      exact N.smul_mem _ hv
    · have h := N.smul_mem (v 1)⁻¹ (N.lie_mem (x := single 0 1 (by decide) 1) hv)
      rw [sl2E_lie] at h
      have e : (![1, 0] : Fin 2 → ℚ) = (v 1)⁻¹ • ![v 1, 0] := by
        ext i
        fin_cases i <;> simp [h1]
      rw [e]
      exact h
  have h1 : (![0, 1] : Fin 2 → ℚ) ∈ N := by
    have h := N.lie_mem (x := single 1 0 (by decide) 1) h0
    rwa [sl2F_lie] at h
  refine eq_top_iff.2 fun w _ => ?_
  have hw : w = w 0 • ![1, 0] + w 1 • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [hw]
  exact N.add_mem (N.smul_mem _ h0) (N.smul_mem _ h1)

/-- The diagonal matrices form a Cartan subalgebra of `𝔰𝔩₂(ℚ)`: abelian and self-normalizing. -/
theorem isCartanSubalgebra_sl2Cartan : sl2Cartan.IsCartanSubalgebra := by
  have hab : IsLieAbelian sl2Cartan := ⟨fun A B => by
    rw [eq_smul_sl2H A, eq_smul_sl2H B, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]⟩
  refine ⟨inferInstance, le_antisymm (fun X hX => ?_) sl2Cartan.le_normalizer⟩
  have h : ⁅X, (sl2H : sl (Fin 2) ℚ)⁆ ∈ sl2Cartan :=
    (sl2Cartan.mem_normalizer_iff X).1 hX _ sl2H.2
  obtain ⟨h01, h10⟩ := h
  rw [sl_bracket] at h01 h10
  have hH : (sl2H : sl (Fin 2) ℚ).1 = !![1, 0; 0, -1] := rfl
  rw [hH] at h01 h10
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at h01 h10
  exact ⟨by linarith, by linarith⟩

end StandardRepresentation

end WeightLatticeSanity
