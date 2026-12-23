import Canon.Lemmas.ComplementaryLemmas.Automorphic.CyclotomicGaloisRep
import Canon.Lemmas.ComplementaryLemmas.Automorphic.UnipotentGaloisRep
import Canon.Lemmas.ComplementaryLemmas.FrobeniusDensity.GaloisRepresentation
import Canon.Lemmas.ComplementaryLemmas.FrobeniusDensity.Quadratic
import Canon.Lemmas.ComplementaryLemmas.Hecke.CharacterAction
import Canon.Lemmas.ComplementaryLemmas.Hecke.LocalDegree
import Canon.NumberTheory.Automorphic.Generic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Topology.Instances.ZMod
import Mathlib.Algebra.Lie.EngelSubalgebra

open Polynomial IsDedekindDomain NumberField Module

/-- The one-dimensional representation `g ↦ χ(g)` of a character `χ : G →* Ωˣ`. -/
def Representation.ofCharacter {G : Type*} [Group G] {Ω : Type*} [Field Ω] (χ : G →* Ωˣ) :
    Representation Ω G Ω where
  toFun g := (χ g : Ω) • LinearMap.id
  map_one' := by
    rw [map_one, Units.val_one, one_smul]
    rfl
  map_mul' g h := by
    ext
    simp [mul_comm]

/-- Test (variant notion nt-def-generic-representation-whittaker-generic): no one-dimensional
character is generic for a Whittaker datum with a simple root — `χ` is trivial on
`U_α ≤ [G, G]`, while `ψ` is not, so every Whittaker function vanishes.
Catalogue: nt-def-generic-representation. -/
theorem Representation.ofCharacter_not_isGeneric {G : Type*} [Group G] [TopologicalSpace G]
    {Ω : Type*} [Field Ω] (W : WhittakerDatum G Ω) [Nonempty W.ι] (χ : G →* Ωˣ) :
    ¬ (Representation.ofCharacter χ).IsGeneric W := by
  rintro ⟨Φ, hinj, htr, hψ⟩
  obtain ⟨α⟩ := ‹Nonempty W.ι›
  obtain ⟨u, huα, hu⟩ := W.nondegenerate α
  have hχ : χ (u : G) = 1 :=
    Abelianization.commutator_subset_ker χ (W.rootSubgroup_le_commutator α huα)
  have hc : ∀ x, Φ 1 x = (χ x : Ω) * Φ 1 1 := fun x => by
    have h := htr x 1 1
    rw [one_mul] at h
    rw [← h]
    change Φ ((χ x : Ω) • (1 : Ω)) 1 = _
    rw [map_smul]
    rfl
  have hu' : (W.ψ u : Ω) ≠ 1 := fun h => hu (Units.ext h)
  have h1 : Φ 1 1 = 0 := by
    have h := hψ u 1 1
    rw [mul_one, hc (u : G), hχ, Units.val_one, one_mul] at h
    have h' : ((W.ψ u : Ω) - 1) * Φ 1 1 = 0 := by rw [sub_mul, ← h]; ring
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hu')
  have h0 : Φ 1 = Φ 0 := by
    rw [map_zero]
    funext x
    rw [hc x, h1, mul_zero]
    rfl
  exact one_ne_zero (hinj h0)

/-- Degenerate case decided (literal reading): the zero representation is generic for every
datum; the source's `ρ` is irreducible, hence nonzero.
Catalogue: nt-def-generic-representation. -/
theorem Representation.isGeneric_of_subsingleton {G : Type*} [Group G] [TopologicalSpace G]
    {Ω : Type*} [Field Ω] {V : Type*} [AddCommGroup V] [Module Ω V] [Subsingleton V]
    (W : WhittakerDatum G Ω) (ρ : Representation Ω G V) : ρ.IsGeneric W :=
  ⟨0, fun a b _ => Subsingleton.elim a b, fun _ _ _ => rfl, fun _ _ _ => (mul_zero _).symm⟩

/-- The Gelfand–Graev space `{f : G → Ω | f(ux) = ψ(u) f(x)}` of a Whittaker datum. -/
def WhittakerDatum.gelfandGraevSpace {G : Type*} [Group G] [TopologicalSpace G] {Ω : Type*}
    [Field Ω] (W : WhittakerDatum G Ω) : Submodule Ω (G → Ω) where
  carrier := {f | ∀ (u : W.N) x, f (u * x) = (W.ψ u : Ω) * f x}
  add_mem' {f g} (hf : ∀ (u : W.N) x, f (u * x) = (W.ψ u : Ω) * f x)
      (hg : ∀ (u : W.N) x, g (u * x) = (W.ψ u : Ω) * g x) u x := by
    simp only [Pi.add_apply]
    rw [hf u x, hg u x, mul_add]
  zero_mem' u x := by simp only [Pi.zero_apply, mul_zero]
  smul_mem' c f (hf : ∀ (u : W.N) x, f (u * x) = (W.ψ u : Ω) * f x) u x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hf u x, mul_left_comm]

theorem WhittakerDatum.mem_gelfandGraevSpace {G : Type*} [Group G] [TopologicalSpace G]
    {Ω : Type*} [Field Ω] (W : WhittakerDatum G Ω) (f : G → Ω) :
    f ∈ W.gelfandGraevSpace ↔ ∀ (u : W.N) x, f (u * x) = (W.ψ u : Ω) * f x :=
  Iff.rfl

/-- The Gelfand–Graev representation `Ind_N^G ψ`: `G` acting on the Gelfand–Graev space by right
translation. -/
def WhittakerDatum.gelfandGraev {G : Type*} [Group G] [TopologicalSpace G] {Ω : Type*}
    [Field Ω] (W : WhittakerDatum G Ω) : Representation Ω G W.gelfandGraevSpace where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (x * g), (W.mem_gelfandGraevSpace _).mpr fun u x => by
        simp only [mul_assoc]
        exact (W.mem_gelfandGraevSpace _).mp f.2 u (x * g)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => by simp)
  map_mul' g h := LinearMap.ext fun f => Subtype.ext (funext fun x => by simp [mul_assoc])

/-- Positive instance: the Gelfand–Graev representation is nonzero and generic (its Whittaker
model is the inclusion into functions on `G`).
Catalogue: nt-def-generic-representation. -/
theorem WhittakerDatum.gelfandGraev_isGeneric {G : Type*} [Group G] [TopologicalSpace G]
    {Ω : Type*} [Field Ω] (W : WhittakerDatum G Ω) :
    Nontrivial W.gelfandGraevSpace ∧ W.gelfandGraev.IsGeneric W := by
  refine ⟨?_, W.gelfandGraevSpace.subtype, Subtype.val_injective, fun _ _ _ => rfl,
    fun u f x => (W.mem_gelfandGraevSpace _).mp f.2 u x⟩
  classical
  let f₀ : G → Ω := fun x => if h : x ∈ W.N then (W.ψ ⟨x, h⟩ : Ω) else 0
  have hf₀ : f₀ ∈ W.gelfandGraevSpace := (W.mem_gelfandGraevSpace _).mpr fun u x => by
    by_cases hx : x ∈ W.N
    · have hux : (u : G) * x ∈ W.N := W.N.mul_mem u.2 hx
      simp only [f₀, dif_pos hx, dif_pos hux]
      rw [← Units.val_mul, ← map_mul]
      rfl
    · have hux : (u : G) * x ∉ W.N := fun h =>
        hx (by simpa using W.N.mul_mem (W.N.inv_mem u.2) h)
      simp only [f₀, dif_neg hx, dif_neg hux, mul_zero]
  refine ⟨⟨⟨f₀, hf₀⟩, 0, fun h => ?_⟩⟩
  have h1 := congrFun (congrArg Subtype.val h) 1
  have hψ1 : (W.ψ ⟨1, W.N.one_mem⟩ : Ω) = 1 := by
    rw [show (⟨1, W.N.one_mem⟩ : W.N) = 1 from rfl, map_one, Units.val_one]
  simp only [f₀, dif_pos W.N.one_mem, hψ1] at h1
  exact one_ne_zero h1

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The additive character `x ↦ 2^x` of `𝔽_3` in `𝔽_7` (`2` has order `3` mod `7`). -/
def psiF3 : AddChar (ZMod 3) (ZMod 7) :=
  AddChar.zmodChar 3 (ζ := (2 : ZMod 7)) (by decide)

open Matrix.GeneralLinearGroup in
/-- The standard (Gelfand–Graev) Whittaker datum of `GL_2(𝔽_3)` (discrete) over `Ω = 𝔽_7`:
`N` upper unitriangular, one simple root with `U = {1 + tE₁₂} = N`, `ψ(u) = 2^{u₁₂}`. -/
noncomputable def gl2F3Datum : WhittakerDatum (GL (Fin 2) (ZMod 3)) (ZMod 7) :=
  WhittakerDatum.glStandard (ZMod 3) 1 psiF3
    (fun h => by
      have h1 := DFunLike.congr_fun h 1
      simp only [psiF3, AddChar.zmodChar_apply, AddChar.one_apply] at h1
      exact absurd h1 (by decide))
    ⟨2, by decide, by decide⟩
    ⟨⊥, by rw [Subgroup.coe_bot]; exact isOpen_discrete _, fun g hg _ => by
      rw [Subgroup.mem_bot] at hg
      subst hg
      rw [superdiagSum, Fin.sum_univ_one, Units.val_one, Matrix.one_apply_ne (by decide),
        AddChar.map_zero_eq_one]⟩

/-- Positive instance at a group with a genuine Borel pair: the Gelfand–Graev representation of
`GL_2(𝔽_3)` is nonzero and generic for its standard Whittaker datum.
Catalogue: nt-def-generic-representation. -/
theorem gelfandGraev_isGeneric_gl2F3 :
    Nontrivial gl2F3Datum.gelfandGraevSpace ∧ gl2F3Datum.gelfandGraev.IsGeneric gl2F3Datum :=
  gl2F3Datum.gelfandGraev_isGeneric

/-- No character of `GL_2(𝔽_3)` is generic for its standard Whittaker datum.
Catalogue: nt-def-generic-representation. -/
theorem ofCharacter_not_isGeneric_gl2F3 (χ : GL (Fin 2) (ZMod 3) →* (ZMod 7)ˣ) :
    ¬ (Representation.ofCharacter χ).IsGeneric gl2F3Datum :=
  haveI : Nonempty gl2F3Datum.ι := ⟨(0 : Fin 1)⟩
  Representation.ofCharacter_not_isGeneric gl2F3Datum χ

open Matrix.GeneralLinearGroup in
/-- The standard Whittaker datum of `GL_{n+1}(F)`: `ψ(1 + tE_{i,i+1}) = ψ₀(t)`.
Catalogue: nt-def-generic-representation. -/
theorem WhittakerDatum.gl_ψ_rootHom (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    (n : ℕ) {Ω : Type*} [Field Ω] (ψ₀ : AddChar F Ω) (hψ₀ : ψ₀ ≠ 1)
    (hsm : ∃ r > 0, ∀ x : F, ‖x‖ < r → ψ₀ x = 1) (i : Fin n) (t : F)
    (u : (WhittakerDatum.gl F n ψ₀ hψ₀ hsm).N)
    (hu : (u : GL (Fin (n + 1)) F) = rootHom i (Multiplicative.ofAdd t)) :
    ((WhittakerDatum.gl F n ψ₀ hψ₀ hsm).ψ u : Ω) = ψ₀ t := by
  change ψ₀ (superdiagSum (u : GL (Fin (n + 1)) F)) = ψ₀ t
  rw [hu, superdiagSum_rootHom, toAdd_ofAdd]

/-- The torus Whittaker datum: no simple roots, `N = 1`, `ψ = 1`. -/
def torusDatum (G : Type*) [Group G] [TopologicalSpace G] (Ω : Type*) [Field Ω] :
    WhittakerDatum G Ω where
  N := ⊥
  ψ := 1
  ι := Empty
  rootSubgroup := Empty.elim
  rootSubgroup_le α := α.elim
  rootSubgroup_le_commutator α := α.elim
  nondegenerate α := α.elim
  smooth := ⟨⊤, isOpen_univ, fun _ _ => rfl⟩

/-- For a torus (no simple roots) every character is generic; here the trivial one.
Catalogue: nt-def-generic-representation. -/
theorem Representation.trivial_isGeneric_torusDatum (G : Type*) [Group G] [TopologicalSpace G]
    (Ω : Type*) [Field Ω] : (Representation.trivial Ω G Ω).IsGeneric (torusDatum G Ω) := by
  refine ⟨LinearMap.smulRight LinearMap.id (fun _ => 1), ?_, ?_, ?_⟩
  · intro c d h
    simpa using congrFun h 1
  · intro g c x
    simp
  · intro u c x
    show c • (1 : Ω) = ((1 : Ωˣ) : Ω) * (c • (1 : Ω))
    simp

/-- In a compact group the only maximal compact subgroup is the whole group.
Catalogue: nt-con-symmetric-domain. -/
theorem MaximalCompactSubgroup.eq_top_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (K : MaximalCompactSubgroup G) : K.toSubgroup = ⊤ :=
  top_unique (K.maximal ⊤ (by rw [Subgroup.coe_top]; exact isCompact_univ) le_top)

/-- The symmetric space of a compact group is a point (at most one point).
Catalogue: nt-con-symmetric-domain. -/
theorem MaximalCompactSubgroup.subsingleton_symmetricSpace {G : Type*} [Group G]
    [TopologicalSpace G] [CompactSpace G] (K : MaximalCompactSubgroup G) :
    Subsingleton K.SymmetricSpace := by
  constructor
  intro a b
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  rw [QuotientGroup.eq, K.eq_top_of_compactSpace]
  exact Subgroup.mem_top _

/-- `ℤ` (discrete, infinite) is not its own maximal compact subgroup.
Catalogue: nt-con-symmetric-domain. -/
theorem MaximalCompactSubgroup.toSubgroup_ne_top_int
    (K : MaximalCompactSubgroup (Multiplicative ℤ)) : K.toSubgroup ≠ ⊤ := by
  intro h
  have hK := K.isCompact
  rw [h, Subgroup.coe_top, isCompact_iff_finite] at hK
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  exact Set.infinite_univ hK

/-- `O(1) = {±1} = {u ∈ ℝˣ | |u| = 1}`. -/
def realSignSubgroup : Subgroup ℝˣ where
  carrier := {u | |(u : ℝ)| = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, abs_mul] at *
    rw [ha, hb, one_mul]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, abs_inv] at *
    rw [ha, inv_one]

/-- An element of a compact subgroup of `ℝˣ` has absolute value at most `1`. -/
theorem realUnits_abs_le_one_of_isCompact {K : Subgroup ℝˣ} (hK : IsCompact (K : Set ℝˣ)) {x : ℝˣ}
    (hx : x ∈ K) : |(x : ℝ)| ≤ 1 := by
  obtain ⟨M, hM⟩ := (hK.image (continuous_abs.comp Units.continuous_val)).bddAbove
  by_contra h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (not_le.mp h)
  have := hM ⟨x ^ n, K.pow_mem hx n, rfl⟩
  simp only [Function.comp_apply, Units.val_pow_eq_pow_val, abs_pow] at this
  linarith

/-- `{±1}` is the maximal compact subgroup `O(1)` of `GL_1(ℝ) = ℝˣ`; its symmetric space is
`ℝˣ/{±1} ≅ ℝ_{>0}`.
Catalogue: nt-con-symmetric-domain. -/
def gl1RealMaximalCompact : MaximalCompactSubgroup ℝˣ where
  toSubgroup := realSignSubgroup
  isCompact := by
    apply Set.Finite.isCompact
    change (Units.val ⁻¹' {x : ℝ | |x| = 1}).Finite
    refine Set.Finite.preimage Units.val_injective.injOn ((Set.toFinite {1, -1}).subset ?_)
    intro x hx
    rcases abs_eq (zero_le_one' ℝ) |>.mp hx with h | h <;> simp [h]
  maximal K hK _ x hx := by
    have h1 := realUnits_abs_le_one_of_isCompact hK hx
    have h2 := realUnits_abs_le_one_of_isCompact hK (K.inv_mem hx)
    rw [Units.val_inv_eq_inv_val, abs_inv] at h2
    have hpos : 0 < |(x : ℝ)| := abs_pos.mpr x.ne_zero
    show |(x : ℝ)| = 1
    have : 1 ≤ |(x : ℝ)| := by
      by_contra h
      have := one_lt_inv_iff₀.mpr ⟨hpos, not_le.mp h⟩
      linarith
    linarith

attribute [local instance] LieRing.ofAssociativeRing

/-- An abelian finite-dimensional real Lie algebra has rank equal to its dimension. -/
theorem rank_eq_finrank_of_lie_eq_zero (L : Type*) [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (h : ∀ x y : L, ⁅x, y⁆ = 0) : LieAlgebra.rank ℝ L = finrank ℝ L := by
  obtain ⟨x, hx⟩ := LinearMap.exists_isNilRegular (LieModule.toEnd ℝ L L).toLinearMap
  have h0 : (LieModule.toEnd ℝ L L).toLinearMap x = 0 := by
    ext y
    simp [h]
  rw [LinearMap.isNilRegular_def, h0, LinearMap.charpoly_zero, coeff_X_pow] at hx
  by_cases hr : LinearMap.nilRank (LieModule.toEnd ℝ L L).toLinearMap = finrank ℝ L
  · exact hr
  · exact absurd (if_neg hr) hx

/-- `ℝ` with the commutator bracket is abelian. -/
theorem real_lie_eq_zero (x y : ℝ) : ⁅x, y⁆ = 0 := by
  rw [Ring.lie_def, mul_comm, sub_self]

/-- The zero Lie subalgebra of `ℝ` has dimension `0`. -/
theorem finrank_bot_real : finrank ℝ (⊥ : LieSubalgebra ℝ ℝ) = 0 := by
  have : Subsingleton (⊥ : LieSubalgebra ℝ ℝ) :=
    ⟨fun a b => Subtype.ext (((LieSubalgebra.mem_bot _).mp a.2).trans
      ((LieSubalgebra.mem_bot _).mp b.2).symm)⟩
  exact Module.finrank_zero_of_subsingleton

/-- The Lie subalgebra `⊤` of `ℝ` has dimension `1`. -/
theorem finrank_top_real : finrank ℝ (⊤ : LieSubalgebra ℝ ℝ) = 1 := by
  change finrank ℝ ((⊤ : LieSubalgebra ℝ ℝ) : Submodule ℝ ℝ) = 1
  rw [LieSubalgebra.top_toSubmodule, finrank_top, Module.finrank_self]

/-- Every Lie subalgebra of `ℝ` is abelian, so its rank is its dimension. -/
theorem rank_sub_real (𝔨 : LieSubalgebra ℝ ℝ) : LieAlgebra.rank ℝ 𝔨 = finrank ℝ 𝔨 :=
  rank_eq_finrank_of_lie_eq_zero 𝔨 fun x y => Subtype.ext (real_lie_eq_zero x y)

/-- Split torus `ℝ_{>0}` (`𝔤 = ℝ`, `𝔨 = 0`): `l₀ = 1`.
Catalogue: nt-not-the-defect-l0-and-the-middle-degree-q0. -/
theorem LieSubalgebra.defect_bot_real : (⊥ : LieSubalgebra ℝ ℝ).defect = 1 := by
  rw [defect, rank_eq_finrank_of_lie_eq_zero ℝ real_lie_eq_zero, rank_sub_real, finrank_bot_real,
    Module.finrank_self]
  rfl

/-- Split torus `ℝ_{>0}` (`X = ℝ`): `q₀ = 0`, so tempered cohomology lives in degrees `0, 1`.
Catalogue: nt-not-the-defect-l0-and-the-middle-degree-q0. -/
theorem LieSubalgebra.middleDegree_bot_real : (⊥ : LieSubalgebra ℝ ℝ).middleDegree = 0 := by
  rw [middleDegree, defect_bot_real, finrank_bot_real, Module.finrank_self]
  norm_num

/-- Compact case (`𝔨 = 𝔤`): `l₀ = 0`.
Catalogue: nt-not-the-defect-l0-and-the-middle-degree-q0. -/
theorem LieSubalgebra.defect_top_real : (⊤ : LieSubalgebra ℝ ℝ).defect = 0 := by
  rw [defect, rank_eq_finrank_of_lie_eq_zero ℝ real_lie_eq_zero, rank_sub_real, finrank_top_real,
    Module.finrank_self]
  rfl

/-- Compact case (`X` a point): `q₀ = 0`.
Catalogue: nt-not-the-defect-l0-and-the-middle-degree-q0. -/
theorem LieSubalgebra.middleDegree_top_real : (⊤ : LieSubalgebra ℝ ℝ).middleDegree = 0 := by
  rw [middleDegree, defect_top_real, finrank_top_real, Module.finrank_self]
  norm_num

/-- Non-abelian case `𝔤 = 𝔤𝔩₂(ℝ)`, `𝔨 = 0`: `l₀ = rk 𝔤 < dim 𝔤 = 4`, since the Engel subalgebra
of `E₁₁` misses `E₁₂` (`[E₁₁, E₁₂] = E₁₂`). Distinguishes `LieAlgebra.rank` from `finrank`.
Catalogue: nt-not-the-defect-l0-and-the-middle-degree-q0. -/
theorem LieSubalgebra.defect_bot_lt_finrank_gl2 :
    (⊥ : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ)).defect <
      (finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) : ℤ) := by
  set x : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  set y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
  have hxy : ⁅x, y⁆ = y := by
    simp [x, y, Ring.lie_def]
  have hpow : ∀ k : ℕ, ((LieAlgebra.ad ℝ _ x) ^ k) y = y := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply, hxy]
  have hy : y ∉ LieSubalgebra.engel ℝ x := by
    rw [LieSubalgebra.mem_engel_iff]
    rintro ⟨k, hk⟩
    rw [hpow] at hk
    have h01 := congrFun (congrFun hk 0) 1
    simp [y] at h01
  have hlt : finrank ℝ (LieSubalgebra.engel ℝ x) < finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
    change finrank ℝ (LieSubalgebra.engel ℝ x).toSubmodule < _
    refine Submodule.finrank_lt fun h => hy ?_
    have hm : y ∈ (LieSubalgebra.engel ℝ x).toSubmodule := h ▸ Submodule.mem_top
    exact hm
  have hr := LieAlgebra.rank_le_finrank_engel ℝ x
  rw [LieSubalgebra.defect]
  omega

/-- `𝔤𝔩₂(ℝ)` has dimension `4`. -/
theorem finrank_gl2 : finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) = 4 := by
  simp [Module.finrank_matrix]

/-- The zero Lie subalgebra of `𝔤𝔩₂(ℝ)` has dimension `0`. -/
theorem finrank_bot_gl2 : finrank ℝ (⊥ : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  have : Subsingleton (⊥ : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ)) :=
    ⟨fun a b => Subtype.ext (((LieSubalgebra.mem_bot _).mp a.2).trans
      ((LieSubalgebra.mem_bot _).mp b.2).symm)⟩
  exact Module.finrank_zero_of_subsingleton

/-- Non-abelian case `𝔤 = 𝔤𝔩₂(ℝ)`, `𝔨 = 0` (`dim X = 4`): `0 < q₀ < dim X − l₀`. The first
conjunct rules out `q₀ = 0`, the second the unhalved `dim X − l₀`; both follow from `l₀ < 4`.
Catalogue: nt-not-the-defect-l0-and-the-middle-degree-q0. -/
theorem LieSubalgebra.middleDegree_bot_gl2 :
    0 < (⊥ : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ)).middleDegree ∧
      (⊥ : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ)).middleDegree <
        4 - ((⊥ : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ)).defect : ℚ) := by
  have h := LieSubalgebra.defect_bot_lt_finrank_gl2
  rw [finrank_gl2] at h
  have h' : ((⊥ : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ)).defect : ℚ) < 4 := by
    exact_mod_cast h
  rw [LieSubalgebra.middleDegree, finrank_gl2, finrank_bot_gl2]
  push_cast
  constructor <;> linarith

/-- `heckePolynomial 1 q T = X − T₁`.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem NumberField.heckePolynomial_one {K : Type*} [CommRing K] (q : ℕ) (T : ℕ → K) :
    heckePolynomial 1 q T = X - C (T 1) := by
  simp [heckePolynomial]
  ring

/-- `heckePolynomial 2 q T = X² − T₁X + qT₂`.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem NumberField.heckePolynomial_two {K : Type*} [CommRing K] (q : ℕ) (T : ℕ → K) :
    heckePolynomial 2 q T = X ^ 2 - C (T 1) * X + C ((q : K) * T 2) := by
  simp [heckePolynomial, Finset.sum_range_succ]
  ring

namespace ComplementaryLemmas

section Eigensystem

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {P : Set (HeightOneSpectrum (𝓞 F))}
  {k : Type*} [CommRing k]

theorem heckeDiagonal_mul {R : Type*} [CommRing R] (n i : ℕ) (x y : Rˣ) :
    heckeDiagonal n i (x * y) = heckeDiagonal n i x * heckeDiagonal n i y := by
  refine Units.ext ((congrArg Matrix.diagonal (funext fun j => ?_)).trans
    (Matrix.diagonal_mul_diagonal _ _).symm)
  split_ifs
  exacts [rfl, (mul_one _).symm]

/-- If `x` is a unit of `𝒪_v`, then `diag(x, …, x, 1, …, 1)` is in `GL_n(𝒪_v)`. -/
theorem heckeDiagonal_mem {v : HeightOneSpectrum (𝓞 F)} {x : (v.adicCompletion F)ˣ}
    (hx : Valued.v x.1 = 1) (n i : ℕ) : heckeDiagonal n i x ∈ glIntegral F n v := by
  have hint {x : v.adicCompletion F} (hx : Valued.v x = 1) (a b : Fin n) :
      Matrix.diagonal (fun j : Fin n => if j.1 < i then x else 1) a b ∈
        v.adicCompletionIntegers F := by
    rw [Matrix.diagonal_apply]
    split_ifs
    exacts [hx.le, one_mem _, zero_mem _]
  exact Hecke.mem_glIntegral_iff.2 ⟨hint hx, hint (by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one])⟩

/-- The eigenvalue of `T_{i,v}` does not depend on the uniformiser.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem HeckeEigensystem.eigenvalue_eq (m : HeckeEigensystem F n P k) (v : P)
    {ϖ ϖ' : (v.1.adicCompletion F)ˣ} (h : Valued.v ϖ.1 = Valued.v ϖ'.1) (i : ℕ) :
    m.eigenvalue v ϖ i = m.eigenvalue v ϖ' i := by
  have h1 : Valued.v (ϖ⁻¹ * ϖ').1 = 1 := by
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, h, inv_mul_cancel₀ (by simp)]
  have h2 := (m v).op_mul_mem (heckeDiagonal n i ϖ) 1 (one_mem _) _ (heckeDiagonal_mem h1 n i)
  rw [one_mul, ← heckeDiagonal_mul, mul_inv_cancel_left] at h2
  exact congrArg (fun T : Module.End k k => T 1) h2.symm

/-- In the system of the trivial representation of `GL_2` the eigenvalue of `T_{1,v}` is `q_v + 1`,
the number of cosets in its double coset.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem eigenvalue_trivial_one (v : P) (ϖ : (v.1.adicCompletion F)ˣ)
    (hϖ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) : HeckeEigensystem.eigenvalue (n := 2) (k := k)
      (fun _ => Hecke.characterAction 1 fun _ _ => rfl) v ϖ 1 =
        Nat.card (𝓞 F ⧸ v.1.asIdeal) + 1 := by
  refine (Hecke.characterAction_op_apply_one _ _ _).trans ?_
  rw [Hecke.ncard_leftCosets_diagonal_one hϖ rfl]
  simp

/-- In the system of the trivial representation of `GL_2` the eigenvalue of `T_{2,v}` is `1`.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem eigenvalue_trivial_two (v : P) (ϖ : (v.1.adicCompletion F)ˣ) :
    HeckeEigensystem.eigenvalue (n := 2) (k := k)
      (fun _ => Hecke.characterAction 1 fun _ _ => rfl) v ϖ 2 = 1 := by
  refine (Hecke.characterAction_op_apply_one _ _ _).trans ?_
  rw [Hecke.ncard_leftCosets_diagonal_two rfl]
  simp

open TensorProduct in
/-- The eigenvalues of a common eigenvector of the Hecke operators on a module over `𝔽_ℓ` give a
system of Hecke eigenvalues.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem exists_eigensystem_of_mem_eigensystems {ℓ : ℕ} [Fact ℓ.Prime] {M : P → Type*}
    [∀ v, AddCommGroup (M v)] [∀ v, Module (ZMod ℓ) (M v)]
    (T : ∀ v : P, HeckeAction (glIntegral F n v.1) (ZMod ℓ) (M v))
    (χ : ∀ v : P, ↥(Set.univ : Set (GL (Fin n) (v.1.adicCompletion F))) → AlgebraicClosure (ZMod ℓ))
    (hχ : ∀ v, χ v ∈ (T v).eigensystems Set.univ) :
    ∃ m : HeckeEigensystem F n P (AlgebraicClosure (ZMod ℓ)),
      ∀ v ϖ i, m.eigenvalue v ϖ i = χ v ⟨heckeDiagonal n i ϖ, trivial⟩ := by
  choose x hx h using hχ
  choose m hm using fun v => Hecke.exists_action_of_eigenvector (T v)
    (Module.End.baseChangeHom (ZMod ℓ) (AlgebraicClosure (ZMod ℓ)) (M v)).toRingHom (hx v)
    (χ := fun g => χ v ⟨g, trivial⟩) fun g => h v ⟨g, trivial⟩
  exact ⟨m, fun v ϖ i => hm v _⟩

end Eigensystem

/-- The sum of the trivial and the cyclotomic character modulo `ℓ` is attached to the Hecke
eigenvalues `T_{1,v} = q_v + 1` and `T_{2,v} = 1` of the trivial representation of `GL_2`. They are
also those of Ramanujan's form `Δ` modulo `3`, for `F = ℚ`.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem nonempty_heckeGaloisRep_trivial (F : Type) [Field F] [NumberField F] (ℓ : ℕ)
    [Fact ℓ.Prime] : Nonempty (HeckeGaloisRep (F := F) (n := 2) (ℓ := ℓ) (P := Set.univ)
      (fun _ => Hecke.characterAction 1 fun _ _ => rfl) (CyclotomicGaloisRep.placesAbove F ℓ)) :=
  ⟨{ toMonoidHom := CyclotomicGaloisRep.rep F ℓ _
     isOpen_ker := CyclotomicGaloisRep.isOpen_ker_rep F ℓ _
     isSemisimple := CyclotomicGaloisRep.isSemisimple_rep F ℓ _
     unramified := fun v hv Q _ hQ σ hσ => CyclotomicGaloisRep.rep_eq_one_of_mem_inertia _
       (CyclotomicGaloisRep.natCast_notMem hv hQ) hσ
     charpoly_frobenius := fun v hv Q _ hQ σ hσ ϖ hϖ => by
       refine (CyclotomicGaloisRep.charpoly_rep _
         (CyclotomicGaloisRep.natCast_notMem hv hQ) hσ).trans ?_
       rw [heckePolynomial_two, eigenvalue_trivial_one v ϖ hϖ, eigenvalue_trivial_two, ← hQ.over]
       simp
       ring }⟩

/-- For `GL_0` every system has an attached (trivial) representation.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem nonempty_heckeGaloisRep_zero {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime]
    {P : Set (HeightOneSpectrum (𝓞 F))} (m : HeckeEigensystem F 0 P (AlgebraicClosure (ZMod ℓ)))
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Nonempty (HeckeGaloisRep m S) :=
  ⟨{ toMonoidHom := 1
     isOpen_ker := by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ
     isSemisimple := isSemisimpleRepresentation_of_diagonal _ fun _ i => i.elim0
     unramified := fun _ _ _ _ _ _ _ => rfl
     charpoly_frobenius := fun _ _ _ _ _ _ _ _ _ => by
       rw [Matrix.charpoly, Matrix.det_fin_zero]
       simp [heckePolynomial] }⟩

/-- For `GL_1` the representation is a character with the value `T_{1,v}` at a Frobenius element.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem heckeGaloisRep_one_frobenius {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime]
    {P : Set (HeightOneSpectrum (𝓞 F))} {m : HeckeEigensystem F 1 P (AlgebraicClosure (ZMod ℓ))}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (ρ : HeckeGaloisRep m S) (v : P) (hv : v.1 ∉ S)
    (Q : Ideal (𝓞 (AlgebraicClosure F))) (hQ : Q.IsPrime) (hQv : Q.LiesOver v.1.asIdeal)
    (σ : Gal(AlgebraicClosure F/F)) (hσ : (RingOfIntegers.mapAlgHom σ :
      𝓞 (AlgebraicClosure F) →ₐ[𝓞 F] 𝓞 (AlgebraicClosure F)).IsArithFrobAt Q)
    (ϖ : (v.1.adicCompletion F)ˣ) (hϖ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) :
    (ρ.toMonoidHom σ).1 0 0 = m.eigenvalue v ϖ 1 := by
  have h := ρ.charpoly_frobenius v hv Q hQ hQv σ hσ ϖ hϖ
  rw [heckePolynomial_one, Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq] at h
  exact C_injective (sub_right_inj.1 h)

/-- A system of Hecke eigenvalues has at most one attached representation up to conjugation, if the
sum of `1 / q_v` over the places `v ∉ P` converges.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem heckeGaloisRep_exists_conj {F : Type} [Field F] [NumberField F] {n ℓ : ℕ} [Fact ℓ.Prime]
    {P : Set (HeightOneSpectrum (𝓞 F))}
    (hP : Summable fun v : ↥Pᶜ => (Ideal.absNorm v.1.asIdeal : ℝ)⁻¹)
    {m : HeckeEigensystem F n P (AlgebraicClosure (ZMod ℓ))} {S : Finset (HeightOneSpectrum (𝓞 F))}
    (ρ σ : HeckeGaloisRep m S) : ∃ A : GL (Fin n) (AlgebraicClosure (ZMod ℓ)),
      ∀ g, σ.toMonoidHom g = A * ρ.toMonoidHom g * A⁻¹ := by
  refine FrobeniusDensity.exists_conj_of_charpoly_frobenius_eq_of_summable ℓ ρ.isOpen_ker
    σ.isOpen_ker ρ.isSemisimple σ.isSemisimple
    (FrobeniusDensity.summable_inv_absNorm_union hP S)
    fun v hv (Q : Ideal (𝓞 (AlgebraicClosure F))) hQ hQv τ hτ => ?_
  have hQ' : Q.LiesOver v.asIdeal := ⟨Ideal.ext fun a => (hQv a _ rfl).symm⟩
  have hτ' : (RingOfIntegers.mapAlgHom τ :
      𝓞 (AlgebraicClosure F) →ₐ[𝓞 F] 𝓞 (AlgebraicClosure F)).IsArithFrobAt Q := fun x => by
    rw [← hQ'.over]
    exact hτ x _ rfl
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hπ' : Valued.v (algebraMap F (v.adicCompletion F) π) = WithZero.exp (-1 : ℤ) :=
    (v.valuedAdicCompletion_eq_valuation' π).trans hπ
  let ϖ : (v.adicCompletion F)ˣ := Units.mk0 (algebraMap F (v.adicCompletion F) π) fun h => by
    rw [h, map_zero] at hπ'
    exact WithZero.exp_ne_zero hπ'.symm
  have hvP : v ∈ P := by_contra fun h => hv (Or.inl h)
  exact (ρ.charpoly_frobenius ⟨v, hvP⟩ (fun h => hv (Or.inr h)) Q hQ hQ' τ hτ' ϖ hπ').trans
    (σ.charpoly_frobenius ⟨v, hvP⟩ (fun h => hv (Or.inr h)) Q hQ hQ' τ hτ' ϖ hπ').symm

/-- The representation of the source is unique up to conjugation. Here `K` is a quadratic subfield of
`F`, and the system is given at the places outside `S` over the prime numbers that split in `K`.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem heckeGaloisRep_exists_conj_of_quadratic {F : Type} [Field F] [NumberField F] {n ℓ : ℕ}
    [Fact ℓ.Prime] (K : IntermediateField ℚ F) (hK : Module.finrank ℚ K = 2)
    {P : Set (HeightOneSpectrum (𝓞 F))} {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hP : ∀ v ∉ S, ((v.asIdeal.under ℤ).primesOver (𝓞 K)).ncard = 2 → v ∈ P)
    {m : HeckeEigensystem F n P (AlgebraicClosure (ZMod ℓ))} (ρ σ : HeckeGaloisRep m S) :
    ∃ A : GL (Fin n) (AlgebraicClosure (ZMod ℓ)),
      ∀ g, σ.toMonoidHom g = A * ρ.toMonoidHom g * A⁻¹ := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  let s : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | ((v.asIdeal.under ℤ).primesOver (𝓞 K)).ncard ≠ 2}
  have hs : Pᶜ ⊆ s ∪ S := fun v hv => or_iff_not_imp_right.2 fun hvS hc => hv (hP v hvS hc)
  have h := (FrobeniusDensity.summable_inv_absNorm_union
    (FrobeniusDensity.summable_inv_absNorm_of_quadratic K (s := s) fun _ h => h) S).comp_injective
      (Set.inclusion_injective hs)
  exact heckeGaloisRep_exists_conj h ρ σ

/-- An attached representation has finite image.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem finite_range_heckeGaloisRep {F : Type} [Field F] [NumberField F] {n ℓ : ℕ} [Fact ℓ.Prime]
    {P : Set (HeightOneSpectrum (𝓞 F))} {m : HeckeEigensystem F n P (AlgebraicClosure (ZMod ℓ))}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (ρ : HeckeGaloisRep m S) :
    Finite ρ.toMonoidHom.range := by
  have h := Subgroup.quotient_finite_of_isOpen (G := Gal(AlgebraicClosure F/F)) _ ρ.isOpen_ker
  exact @Finite.of_equiv _ _ h (QuotientGroup.quotientKerEquivRange ρ.toMonoidHom).toEquiv

/-- An attached representation whose values are upper unitriangular is trivial: a semisimple
unipotent representation is.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem heckeGaloisRep_eq_one_of_unitriangular {F : Type} [Field F] [NumberField F] {n ℓ : ℕ}
    [Fact ℓ.Prime] {P : Set (HeightOneSpectrum (𝓞 F))}
    {m : HeckeEigensystem F n P (AlgebraicClosure (ZMod ℓ))} {S : Finset (HeightOneSpectrum (𝓞 F))}
    (ρ : HeckeGaloisRep m S)
    (h : ∀ σ, ρ.toMonoidHom σ ∈ Matrix.GeneralLinearGroup.upperUnitriangular n _) :
    ρ.toMonoidHom = 1 :=
  eq_one_of_isSemisimple_of_unitriangular ρ.toMonoidHom ρ.isSemisimple (fun σ => (h σ).1)
    fun σ => (h σ).2

/-- A non-split extension of the trivial character by itself is attached to no system, although
its Frobenius elements have the characteristic polynomial `(X - 1)²` outside `2`, as for the
trivial representation.
Catalogue: nt-def-galois-representation-attached-to-a-system-of-hecke-eigenval. -/
theorem heckeGaloisRep_ne_unipotent {P : Set (HeightOneSpectrum (𝓞 ℚ))}
    {m : HeckeEigensystem ℚ 2 P (AlgebraicClosure (ZMod 2))} {S : Finset (HeightOneSpectrum (𝓞 ℚ))}
    (ρ : HeckeGaloisRep m S) :
    ρ.toMonoidHom ≠ UnipotentGaloisRep.rep ℚ (AlgebraicClosure (ZMod 2)) := by
  intro h
  obtain ⟨σ, hσ⟩ := UnipotentGaloisRep.exists_rep_eq_shear (F := ℚ) (AlgebraicClosure (ZMod 2))
    fun h => by linarith [h.nonneg]
  refine UnipotentGaloisRep.shear_ne_one (AlgebraicClosure (ZMod 2)) ?_
  rw [← hσ, ← h, heckeGaloisRep_eq_one_of_unitriangular ρ]
  · rfl
  · intro τ
    rw [h]
    obtain ⟨a, ha⟩ := UnipotentGaloisRep.rep_apply_eq (σ := τ) (AlgebraicClosure (ZMod 2))
    refine ⟨fun i j hij => (congrFun (congrFun ha i) j).trans ?_,
      fun i => (congrFun (congrFun ha i) i).trans ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · fin_cases i <;> rfl

end ComplementaryLemmas
