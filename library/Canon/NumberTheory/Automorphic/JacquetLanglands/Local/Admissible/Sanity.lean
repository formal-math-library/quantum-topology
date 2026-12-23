import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible
import Canon.RepresentationTheory.Smooth.Admissible
import Canon.RepresentationTheory.Smooth.Contragredient
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.Basic

open MeasureTheory ValuativeRel Matrix IsNonarchimedeanLocalField.GLTwo
open scoped Pointwise

noncomputable section

namespace JacquetLanglandsAdmissibleSanity

/-- `ℤˣ = {±1}`; a set is open iff it contains `1` only when it is everything. -/
def SierpinskiSign : Type := ℤˣ

instance : CommGroup SierpinskiSign := inferInstanceAs (CommGroup ℤˣ)

instance : TopologicalSpace SierpinskiSign where
  IsOpen s := (1 : ℤˣ) ∈ s → s = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht h := by rw [hs h.1, ht h.2, Set.univ_inter]
  isOpen_sUnion S hS := fun ⟨t, ht, h1⟩ =>
    Set.eq_univ_of_univ_subset (hS t ht h1 ▸ Set.subset_sUnion_of_mem ht)

/-- The element `-1` of `SierpinskiSign`. -/
def s : SierpinskiSign := (-1 : ℤˣ)

/-- The sign representation: `u ∈ {±1}` acts on `V` by the scalar `u`. -/
def signRep (V : Type) [AddCommGroup V] [Module ℂ V] : Representation ℂ SierpinskiSign V :=
  (algebraMap ℂ (Module.End ℂ V)).toMonoidHom.comp
    ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ : SierpinskiSign →* ℤ))

lemma signRep_s (V : Type) [AddCommGroup V] [Module ℂ V] (v : V) : signRep V s v = -v := by
  show (((((-1 : ℤˣ) : ℤ)) : ℂ)) • v = -v
  simp only [Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_smul,
      one_smul]

lemma s_inv : s⁻¹ = s := Int.units_inv_eq_self _

lemma mem_of_isOpen (K : Subgroup SierpinskiSign) (hK : IsOpen (K : Set SierpinskiSign))
    (g : SierpinskiSign) : g ∈ K := by
  have h : (K : Set SierpinskiSign) = Set.univ := hK K.one_mem
  exact (h ▸ Set.mem_univ g : g ∈ (K : Set SierpinskiSign))

/-- `⊥ = {1}` is closed (not open): an open-stabiliser definition read as closed-stabiliser makes
every representation of `SierpinskiSign` smooth. -/
lemma isClosed_bot : IsClosed ((⊥ : Subgroup SierpinskiSign) : Set SierpinskiSign) :=
  ⟨fun h => (h (one_mem (⊥ : Subgroup SierpinskiSign))).elim⟩

lemma finsupp_not_finite : ¬ Module.Finite ℂ (ℕ →₀ ℂ) := fun _ =>
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
  not_finite ℕ

/-- Non-instance: the constant `1` on the discrete non-compact `ℤ` is not in `S(ℤ, ℂ)`. Catches a
carrier that drops compact support (plain locally constant functions).
Catalogue: nt-def-the-space-s-f-x-of-locally-constant-compactly-supported-x-va. -/
theorem one_not_mem_compactlySupportedLocallyConstant :
    (1 : ℤ → ℂ) ∉ compactlySupportedLocallyConstant ℤ ℂ := fun ⟨_, h⟩ => by
  have : IsCompact (Set.univ : Set ℤ) := by simpa [tsupport] using h.isCompact
  exact Set.infinite_univ this.finite_of_discrete

/-- Reuse: `S(X, ℂ)` is Canon's `smoothCompactSupport X`, definitionally. Catches a drift between
the module's `S(X, E)` and `H_F`.
Catalogue: nt-def-the-space-s-f-x-of-locally-constant-compactly-supported-x-va. -/
theorem compactlySupportedLocallyConstant_eq_smoothCompactSupport (X : Type*)
    [TopologicalSpace X] : compactlySupportedLocallyConstant X ℂ = smoothCompactSupport X := rfl

/-- Reuse: `S(X, E)` is Canon's vector-valued `smoothCompactSupportVec ℂ X E`, definitionally (the
module's declaration is an alias of it). Catches a carrier redefined apart from the reused one
(e.g. compact support dropped). Catalogue:
nt-def-the-space-s-f-x-of-locally-constant-compactly-supported-x-va. -/
theorem compactlySupportedLocallyConstant_eq_smoothCompactSupportVec (X E : Type*)
    [TopologicalSpace X] [AddCommGroup E] [Module ℂ E] :
    compactlySupportedLocallyConstant X E = smoothCompactSupportVec ℂ X E := rfl

/-- Degenerate case: on a finite discrete `X` every function `X → ℂ` lies in `S(X, ℂ)`. Catches a
carrier cut down too far (e.g. `⊥`), or conditions stronger than local constancy and compact
support. Catalogue: nt-def-the-space-s-f-x-of-locally-constant-compactly-supported-x-va. -/
theorem compactlySupportedLocallyConstant_finite_discrete (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] [Finite X] : compactlySupportedLocallyConstant X ℂ = ⊤ :=
  eq_top_iff.2 fun f _ => ⟨IsLocallyConstant.of_discrete f, (Set.toFinite _).isCompact⟩

/-- `Bool` with the indiscrete topology. -/
def IndiscreteBool : Type := Bool

instance : TopologicalSpace IndiscreteBool := ⊤

/-- Non-instance: the indicator of one point of the indiscrete two-point space is compactly
supported but not locally constant, so it is not in `S(X, ℂ)`. Catches a carrier that drops local
constancy. Catalogue: nt-def-the-space-s-f-x-of-locally-constant-compactly-supported-x-va. -/
theorem indicator_not_mem_compactlySupportedLocallyConstant :
    ({(true : Bool)} : Set IndiscreteBool).indicator (1 : IndiscreteBool → ℂ) ∉
      compactlySupportedLocallyConstant IndiscreteBool ℂ := fun ⟨h, _⟩ => by
  set f := ({(true : Bool)} : Set IndiscreteBool).indicator (1 : IndiscreteBool → ℂ)
  have h1 : f (true : IndiscreteBool) = 1 :=
    Set.indicator_of_mem (Set.mem_singleton (true : IndiscreteBool)) _
  have h0 : f (false : IndiscreteBool) = 0 := Set.indicator_of_notMem
    (fun hf => Bool.false_ne_true (Set.mem_singleton_iff.1 hf)) _
  rcases (TopologicalSpace.isOpen_top_iff _).1 (h {1}) with e | e
  · have ht : (true : IndiscreteBool) ∈ f ⁻¹' {1} := h1
    rw [e] at ht
    exact ht
  · have hf : (false : IndiscreteBool) ∈ f ⁻¹' {1} := by rw [e]; trivial
    have hf' : f (false : IndiscreteBool) = 1 := hf
    rw [h0] at hf'
    exact zero_ne_one hf'

/-- Degenerate case: the trivial representation of any topological group is smooth. Catches a
smoothness condition that asks for a proper, or a non-open, fixing subgroup.
Catalogue: nt-def-smooth-representation-2. -/
theorem trivial_isSmooth {G : Type*} [Group G] [TopologicalSpace G] (V : Type*) [AddCommGroup V]
    [Module ℂ V] : (Representation.trivial ℂ G V).IsSmooth :=
  fun _ => ⟨⊤, by simp only [Subgroup.coe_top, isOpen_univ], fun _ _ => rfl⟩

/-- Non-instance: the sign representation of `SierpinskiSign` is not smooth: no open subgroup fixes
`1 ∈ ℂ`, though the closed subgroup `⊥` does. This rules out a definition of smoothness that
asks only for a closed stabiliser instead of an open one.
Catalogue: nt-def-smooth-representation-2. -/
theorem signRep_not_isSmooth : ¬ (signRep ℂ).IsSmooth := fun h => by
  obtain ⟨K, hK, hfix⟩ := h 1
  have := hfix s (mem_of_isOpen K hK s)
  rw [signRep_s] at this
  norm_num at this

/-- Reuse: Canon's `Representation.IsSmooth` (the smoothness used here) says exactly that every
vector lies in `smoothVectors`. Catches a `smoothVectors` drifting from the reused predicate.
Catalogue: nt-def-smooth-representation-2. -/
theorem isSmooth_iff_forall_mem_smoothVectors {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    ρ.IsSmooth ↔ ∀ v, v ∈ ρ.smoothVectors := Iff.rfl

/-- (2.2) over `K = ⊤` for the sign representation on the infinite-dimensional `ℕ →₀ ℂ`: the only
open subgroup is `⊤`, whose fixed space is `0`. Catches (2.2) quantified over all (not only
open) subgroups `K' ≤ K`, which would include `⊥` with `V^⊥ = V`.
Catalogue: nt-def-condition-2-2-finiteness-under-open-compact-subgroups. -/
theorem signRep_finiteDimensionalInvariantsBelow :
    (signRep (ℕ →₀ ℂ)).FiniteDimensionalInvariantsBelow ⊤ := by
  intro K' _ hK'
  have : Representation.invariants ((signRep (ℕ →₀ ℂ)).comp K'.subtype) = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    have h : signRep (ℕ →₀ ℂ) s v = v :=
      (Representation.mem_invariants _ v).1 hv ⟨s, mem_of_isOpen K' hK' s⟩
    rw [signRep_s] at h
    have h2 : (2 : ℂ) • v = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel v
    exact (Submodule.mem_bot ℂ).2 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  rw [this]
  infer_instance

/-- Non-instance: (2.2) fails for the trivial representation on `ℕ →₀ ℂ` relative to any open
subgroup. Catches a (2.2) that is vacuous (e.g. asks nothing of `K` itself).
Catalogue: nt-def-condition-2-2-finiteness-under-open-compact-subgroups. -/
theorem trivial_not_finiteDimensionalInvariantsBelow {G : Type*} [Group G] [TopologicalSpace G]
    (K : Subgroup G) (hK : IsOpen (K : Set G)) :
    ¬ (Representation.trivial ℂ G (ℕ →₀ ℂ)).FiniteDimensionalInvariantsBelow K := fun h => by
  have h1 := h K le_rfl hK
  have : Representation.invariants ((Representation.trivial ℂ G (ℕ →₀ ℂ)).comp K.subtype) = ⊤ :=
    eq_top_iff.2 fun v _ => (Representation.mem_invariants _ v).2 fun _ => rfl
  rw [this] at h1
  exact finsupp_not_finite (Module.Finite.equiv Submodule.topEquiv)

/-- For a finite-dimensional smooth `π`, every linear form is smooth, so `π̃` lives on all
of `V*` (the usual dual). Catches a carrier `Ṽ` cut down too far, or smooth vectors with a
wrong subgroup condition. Catalogue: nt-def-contragredient-representation-3. -/
theorem dual_smoothVectors_eq_top {k G V : Type*} [Field k] [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)
    (hρ : ∀ v, v ∈ ρ.smoothVectors) : ρ.dual.smoothVectors = ⊤ := by
  choose K hK hfix using fun i => (ρ.mem_smoothVectors).1 (hρ (Module.finBasis k V i))
  refine eq_top_iff.2 fun f _ => ⟨⨅ i, K i, ?_, fun g hg => ?_⟩
  · rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hK
  · have h1 : ρ g⁻¹ = LinearMap.id := (Module.finBasis k V).ext fun i =>
      hfix i _ (Subgroup.mem_iInf.1 (inv_mem hg) i)
    ext v
    simp only [Representation.dual_apply, h1, Module.Dual.transpose_apply, LinearMap.comp_id]

/-- Non-instance: the identity form on `ℂ` is not a smooth vector of the dual of the (non-smooth)
sign representation, so `Ṽ ≠ V*` there. Catches `Ṽ := V*` and closed-stabiliser smoothness.
Catalogue: nt-def-contragredient-representation-3. -/
theorem id_not_mem_dual_smoothVectors :
    (LinearMap.id : Module.Dual ℂ ℂ) ∉ (signRep ℂ).dual.smoothVectors := fun ⟨K, hK, hfix⟩ => by
  have h := LinearMap.congr_fun (hfix s (mem_of_isOpen K hK s)) 1
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, s_inv,
    signRep_s] at h
  norm_num at h

/-- Reuse: the carrier `Ṽ` of the contragredient is Canon's `Representation.smoothDual`,
definitionally. Catches a carrier drifting from the reused smooth dual.
Catalogue: nt-def-contragredient-representation-3. -/
theorem dual_smoothVectors_eq_smoothDual {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    ρ.dual.smoothVectors = ρ.smoothDual := rfl

/-- Characterisation: the contragredient acts by `π̃(g)λ = λ ∘ π(g⁻¹)`. Catches the trivial action,
`λ ∘ π(g)` (not a representation) and a wrong carrier coercion.
Catalogue: nt-def-contragredient-representation-3. -/
theorem contragredient_apply {k G V : Type*} [Field k] [Group G] [TopologicalSpace G]
    [ContinuousMul G] [AddCommGroup V] [Module k V] (ρ : Representation k G V) (g : G)
    (f : ρ.dual.smoothVectors) (v : V) :
    (ρ.contragredient g f : Module.Dual k V) v = (f : Module.Dual k V) (ρ g⁻¹ v) := by
  simp only [Representation.contragredient, Representation.subrepresentation_apply,
      Representation.dual_apply, LinearMap.coe_restrict_apply, Module.Dual.transpose_apply,
      LinearMap.coe_comp, Function.comp_apply]

section Local

variable (F : Type*) [Field F] [ValuativeRel F]

/-- The matrices with entries in `𝒪_F`. -/
def intMatrices : Set (Matrix (Fin 2) (Fin 2) F) := {M | ∀ i j, M i j ∈ 𝒪[F]}

/-- `g ∈ GL(2, 𝒪_F)` iff `g` and `g⁻¹` have entries in `𝒪_F`. Catches `integers` taken to be all of
`GL(2, F)`, or matrices with integral entries but non-unit determinant.
Catalogue: nt-def-admissible-representation-6. -/
lemma mem_integers_iff (g : GL (Fin 2) F) : g ∈ integers F ↔
    (∀ i j, (g : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F]) ∧
      ∀ i j, ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j ∈ 𝒪[F] := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun i j => ((u : Matrix (Fin 2) (Fin 2) 𝒪[F]) i j).2, fun i j => ?_⟩
    rw [← map_inv]
    exact ((u⁻¹ : GL (Fin 2) 𝒪[F]) : Matrix (Fin 2) (Fin 2) 𝒪[F]) i j |>.2
  · rintro ⟨h1, h2⟩
    let A : Matrix (Fin 2) (Fin 2) 𝒪[F] := fun i j => ⟨_, h1 i j⟩
    let B : Matrix (Fin 2) (Fin 2) 𝒪[F] := fun i j => ⟨_, h2 i j⟩
    have hA : A.map (𝒪[F]).subtype = (g : Matrix (Fin 2) (Fin 2) F) := rfl
    have hB : B.map (𝒪[F]).subtype = ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := rfl
    have hinj : Function.Injective fun M : Matrix (Fin 2) (Fin 2) 𝒪[F] => M.map (𝒪[F]).subtype :=
      Matrix.map_injective Subtype.val_injective
    have hAB : A * B = 1 := hinj (by
      simp only [Matrix.map_mul, hA, hB, Units.mul_inv]
      exact (Matrix.map_one _ (map_zero _) (map_one _)).symm)
    have hBA : B * A = 1 := hinj (by
      simp only [Matrix.map_mul, hA, hB, Units.inv_mul]
      exact (Matrix.map_one _ (map_zero _) (map_one _)).symm)
    exact ⟨⟨A, B, hAB, hBA⟩, Units.ext hA⟩

lemma coe_integers : (integers F : Set (GL (Fin 2) F)) =
    Units.embedProduct _ ⁻¹' (intMatrices F ×ˢ (MulOpposite.unop ⁻¹' intMatrices F)) :=
  Set.ext fun g => mem_integers_iff F g

/-- The indicator `1_K` of `K = GL(2, 𝒪_F)`. -/
def indK : GL (Fin 2) F → ℂ := (integers F : Set (GL (Fin 2) F)).indicator 1

/-- `ξ_σ(1) = dim(σ)²`: the factor `dim σ` and the trace at `g⁻¹ = 1` together. Catches a dropped
factor `dim σ` (giving `dim σ`) or a squared normalisation.
Catalogue: nt-def-elementary-idempotents-of-h-f. -/
theorem characterIdempotent_one {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ (integers F) W) :
    characterIdempotent F σ 1 = (Module.finrank ℂ W : ℂ) ^ 2 := by
  have h1 : ∀ hg : (1 : GL (Fin 2) F) ∈ integers F, (⟨1, hg⟩ : integers F)⁻¹ = 1 :=
    fun _ => by ext; simp only [InvMemClass.coe_inv, inv_one, Units.val_one, OneMemClass.coe_one]
  simp only [characterIdempotent, dif_pos (one_mem (integers F)), h1, map_one,
    LinearMap.trace_one, sq]

/-- For the trivial representation of `GL(2, 𝒪_F)` on `ℂ`, `ξ = 1_{GL(2, 𝒪_F)}`. Catches
`ξ_σ` not extended by `0` off `GL(2, 𝒪_F)`. Catalogue: nt-def-elementary-idempotents-of-h-f. -/
theorem characterIdempotent_trivial :
    characterIdempotent F (Representation.trivial ℂ (integers F) ℂ) = indK F := by
  funext g
  by_cases hg : g ∈ integers F
  · simp only [characterIdempotent, hg, ↓reduceDIte, Module.finrank_self, Nat.cast_one,
      Representation.isTrivial_def, LinearMap.trace_id, mul_one, indK, Set.indicator,
      SetLike.mem_coe, ↓reduceIte, Pi.one_apply]
  · simp only [characterIdempotent, hg, ↓reduceDIte, indK, Set.indicator, SetLike.mem_coe,
      ↓reduceIte]

variable [TopologicalSpace F]

/-- Degenerate case: the empty family gives the elementary idempotent `0`. Catches a definition
requiring a nonempty family. Catalogue: nt-def-elementary-idempotents-of-h-f. -/
theorem isElementaryIdempotent_zero : IsElementaryIdempotent F 0 :=
  ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, by simp only [Finset.univ_eq_empty, Finset.sum_empty]⟩

/-- The trivial representation of any group on `ℂ` is irreducible (`ℂ` has no proper nonzero
subspace). -/
lemma trivial_complex_isIrreducible {G : Type*} [Group G] :
    (Representation.trivial ℂ G ℂ).IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => one_ne_zero ((SetLike.ext_iff.1 h 1).2 trivial)⟩
  eq_bot_or_eq_top W := (Ideal.eq_bot_or_top W.toSubmodule).imp
    (fun h => Subrepresentation.toSubmodule_injective h)
    (fun h => Subrepresentation.toSubmodule_injective h)

/-- Positive instance: `1_{GL(2, 𝒪_F)}` is an elementary idempotent, from the one-member family of
the trivial representation of `GL(2, 𝒪_F)` on `ℂ`. Catches `IsElementaryIdempotent ξ := ξ = 0`,
which would make (2.4) vacuous. Catalogue: nt-def-elementary-idempotents-of-h-f. -/
theorem isElementaryIdempotent_indK : IsElementaryIdempotent F (indK F) :=
  ⟨1, fun _ => ℂ, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => Representation.trivial ℂ (integers F) ℂ,
    fun _ => ⟨inferInstance, trivial_isSmooth ℂ, trivial_complex_isIrreducible⟩,
    fun i j h => (h (Subsingleton.elim i j)).elim,
    by rw [Fin.sum_univ_one, characterIdempotent_trivial]⟩

/-- The trivial representation on `ℂ` is admissible. Catches an admissibility condition
that no finite-dimensional representation meets (e.g. (2.2) over all subgroups).
Catalogue: nt-def-admissible-representation-6. -/
theorem trivial_isAdmissible : IsAdmissible F (Representation.trivial ℂ (GL (Fin 2) F) ℂ) :=
  ⟨trivial_isSmooth ℂ, fun _ _ _ => inferInstance⟩

/-- Degenerate case: the trivial representation on the zero space is admissible but not
irreducible. Catches ⸢irreducible⸣ dropped from the convention, or `V ≠ 0` not required.
Catalogue: nt-not-standing-convention-irreducible-means-admissible-and-irreduc. -/
theorem trivial_punit_not_isIrreducibleAdmissible :
    IsAdmissible F (Representation.trivial ℂ (GL (Fin 2) F) PUnit) ∧
      ¬ IsIrreducibleAdmissible F (Representation.trivial ℂ (GL (Fin 2) F) PUnit) := by
  refine ⟨⟨trivial_isSmooth PUnit, fun _ _ _ => inferInstance⟩, fun ⟨_, h⟩ => ?_⟩
  obtain ⟨a, b, hab⟩ := h.toNontrivial.exists_pair_ne
  exact hab (SetLike.ext fun x => by
    rw [Subsingleton.elim x 0]; exact iff_of_true a.toSubmodule.zero_mem b.toSubmodule.zero_mem)

/-- The standard form `B(v, w) = v̄ w` on `ℂ`. -/
def stdForm : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w => starRingEnd ℂ v * w)
    (by intros; simp only [map_add]; ring) (by intros; simp only [smul_eq_mul, map_mul]; ring)
    (by intros; ring) (by intros; simp only [smul_eq_mul, RingHom.id_apply]; ring)

/-- The trivial one-dimensional representation is unitary (`|1|² = 1`). Catches a unitary
condition no representation meets (e.g. a form bilinear in both variables on `ℂ`).
Catalogue: nt-def-unitary-representation-2. -/
theorem trivial_isUnitary : IsUnitary F (Representation.trivial ℂ (GL (Fin 2) F) ℂ) := by
  refine ⟨trivial_isAdmissible F, stdForm, ⟨fun v w => ?_⟩, fun v hv => ?_, fun _ _ _ => rfl⟩
  · simp only [stdForm, mul_comm, LinearMap.mk₂'ₛₗ_apply, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  · simp only [stdForm, LinearMap.mk₂'ₛₗ_apply]
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.2 hv

/-- Non-instance: `χ ∘ det` with `|χ(det g)| ≠ 1` for some `g` has no invariant positive definite
hermitian form, so it is not unitary. Catches positive semidefinite in place of definite, and
`detCharacter` forgetting `χ`. Catalogue: nt-def-unitary-representation-2. -/
theorem detCharacter_not_isUnitary (χ : Fˣ →* ℂˣ) (g : GL (Fin 2) F)
    (hg : ‖((χ (GeneralLinearGroup.det g) : ℂˣ) : ℂ)‖ ≠ 1) : ¬ IsUnitary F (detCharacter χ) := by
  rintro ⟨-, B, -, hpos, hinv⟩
  set c : ℂ := ((χ (GeneralLinearGroup.det g) : ℂˣ) : ℂ) with hc
  have h1 : B (c • 1) (c • 1) = B 1 1 := hinv g 1 1
  rw [LinearMap.map_smulₛₗ₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul] at h1
  have hc1 : starRingEnd ℂ c * c ≠ 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    intro h
    exact hg ((pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 (by exact_mod_cast h))
  have hB : B 1 1 = 0 := by
    have : (starRingEnd ℂ c * c - 1) * B 1 1 = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc1)
  have := hpos 1 one_ne_zero
  rw [hB] at this
  simp only [Complex.zero_re, lt_self_iff_false] at this

/-- A hermitian form takes real values on the diagonal. -/
theorem im_apply_self_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.IsSymm) (v : V) : (B v v).im = 0 :=
  Complex.conj_eq_iff_im.1 (hB.eq v v)

/-- An anisotropic hermitian form over `ℂ` positive at one vector is positive definite: were
`Re B(w, w) < 0`, the real quadratic `t ↦ B(u + t w, u + t w)` would have a root `t`, and
anisotropy would give `u = -t w`, so `B(u, u) = t² B(w, w) ≤ 0`. -/
theorem re_apply_self_pos_of_anisotropic {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.IsSymm) (ha : ∀ v, B v v = 0 → v = 0) {u w : V}
    (hu : 0 < (B u u).re) (hw : w ≠ 0) : 0 < (B w w).re := by
  by_contra hle
  have hw0 : (B w w).re ≠ 0 := fun h => hw (ha w (Complex.ext h (im_apply_self_eq_zero B hB w)))
  have hneg : (B w w).re < 0 := lt_of_le_of_ne (not_lt.1 hle) hw0
  have hexp : ∀ t : ℝ, (B (u + (t : ℂ) • w) (u + (t : ℂ) • w)).re =
      (B w w).re * (t * t) + (B u w + B w u).re * t + (B u u).re := by
    intro t
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ₂, LinearMap.map_smul, smul_eq_mul,
      Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  obtain ⟨t, ht⟩ := exists_quadratic_eq_zero hneg.ne
    ⟨Real.sqrt (discrim (B w w).re (B u w + B w u).re (B u u).re), (Real.mul_self_sqrt (by
      unfold discrim; nlinarith [sq_nonneg (B u w + B w u).re])).symm⟩
  have h0 : u + (t : ℂ) • w = 0 :=
    ha _ (Complex.ext (by rw [hexp, Complex.zero_re]; exact ht) (im_apply_self_eq_zero B hB _))
  have hu' : u = (-t : ℂ) • w := by rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add, h0]
  have : (B u u).re = t * t * (B w w).re := by
    rw [hu']
    simp only [LinearMap.map_smulₛₗ₂, LinearMap.map_smul, smul_eq_mul, map_neg, Complex.conj_ofReal,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, neg_zero]
    ring
  nlinarith [mul_self_nonneg t]

/-- Agreement with the Casselman notion: `IsUnitary F ρ` (admissible, with an invariant
positive definite hermitian form) iff `ρ` is admissible and `Representation.IsUnitary ρ conj`
(an invariant anisotropic hermitian form). Converse: an anisotropic hermitian form is definite or
negative definite, and `-B` fixes the sign. Catches a unitary condition that drops positivity
(e.g. semidefinite forms), invariance or the hermitian clause.
Catalogue: nt-def-unitary-representation-2. -/
theorem isUnitary_iff_isAdmissible_and_isUnitary {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin 2) F) V) :
    IsUnitary F ρ ↔ IsAdmissible F ρ ∧ ρ.IsUnitary (starRingEnd ℂ) := by
  refine ⟨fun ⟨hadm, B, hB, hpos, hinv⟩ => ⟨hadm, B, hB, fun v hv => ?_, hinv⟩,
    fun ⟨hadm, B, hB, ha, hinv⟩ => ⟨hadm, ?_⟩⟩
  · by_contra hne
    have := hpos v hne
    rw [hv, Complex.zero_re] at this
    exact lt_irrefl 0 this
  · by_cases h : ∃ u, 0 < (B u u).re
    · obtain ⟨u, hu⟩ := h
      exact ⟨B, hB, fun w hw => re_apply_self_pos_of_anisotropic B hB ha hu hw, hinv⟩
    · refine ⟨-B, ⟨fun v w => ?_⟩, fun v hv => ?_, fun g v w => ?_⟩
      · simp only [LinearMap.neg_apply, map_neg, hB.eq v w]
      · have h0 : (B v v).re ≠ 0 :=
          fun h0 => hv (ha v (Complex.ext h0 (im_apply_self_eq_zero B hB v)))
        simp only [LinearMap.neg_apply, Complex.neg_re, Left.neg_pos_iff]
        exact lt_of_le_of_ne (not_lt.1 fun h' => h ⟨v, h'⟩) h0
      · simp only [LinearMap.neg_apply, hinv g v w]

section HeckeRep

variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]

/-- Non-instance: the zero action of `H_F` on `ℂ` violates (2.3). Catches (2.3) dropped, and a
`HeckeRep` that demands more than multiplicativity (e.g. unital).
Catalogue: nt-def-admissible-representation-8. -/
theorem exists_heckeRep_not_isAdmissible :
    ∃ π : HeckeRep F ℂ, (∀ f, π.act f = 0) ∧ ¬ π.IsJLAdmissible :=
  ⟨⟨0, fun _ _ _ => by simp only [LinearMap.zero_apply, mul_zero]⟩, fun _ => rfl, fun ⟨h, _⟩ => by
    obtain ⟨f, hf⟩ := h 1
    simp only [LinearMap.zero_apply, zero_ne_one] at hf⟩

/-- Degenerate case: on the zero space the zero action is admissible and not irreducible. Catches
`V ≠ 0` dropped from irreducibility. Catalogue: nt-def-admissible-representation-8. -/
theorem exists_heckeRep_punit_isAdmissible :
    ∃ π : HeckeRep F PUnit, π.IsJLAdmissible ∧ ¬ π.IsIrreducible :=
  ⟨⟨0, fun _ _ _ => by simp only [LinearMap.zero_apply, mul_zero]⟩,
    ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ _ => inferInstance⟩,
    fun ⟨h, _⟩ => not_nontrivial PUnit h⟩

/-- The convention: the zero action on `ℂ` is irreducible (`ℂ` has no proper nonzero subspace) but,
not being admissible, is not ⸢irreducible⸣ in the source's sense. Catches ⸢irreducible⸣ read
without ⸢admissible⸣.
Catalogue: nt-not-standing-convention-irreducible-means-admissible-and-irreduc. -/
theorem exists_heckeRep_isIrreducible_not_isIrreducibleAdmissible :
    ∃ π : HeckeRep F ℂ, π.IsIrreducible ∧ ¬ π.IsIrreducibleJLAdmissible :=
  ⟨⟨0, fun _ _ _ => by simp only [LinearMap.zero_apply, mul_zero]⟩,
    ⟨inferInstance, fun W _ => Ideal.eq_bot_or_top W⟩,
    fun ⟨⟨h, _⟩, _⟩ => by
      obtain ⟨f, hf⟩ := h 1
      simp only [LinearMap.zero_apply, zero_ne_one] at hf⟩

end HeckeRep

variable [IsNonarchimedeanLocalField F]

/-- `F` is T1: `{0}` is closed, its complement being a union of open spheres. -/
instance t1Space_field : T1Space F := by
  refine IsTopologicalAddGroup.t1Space F
    (isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_))
  have hx0 : (valuation F).restrict x ≠ 0 := by
    rw [Ne, Valuation.restrict_eq_zero_iff, Valuation.zero_iff]; exact hx
  refine ⟨{y | (valuation F).restrict y = (valuation F).restrict x},
    fun y hy (h0 : y = 0) => hx0 ?_, Valuation.isOpen_sphere hx0, rfl⟩
  rw [← show (valuation F).restrict y = (valuation F).restrict x from hy, h0, map_zero]

lemma isOpen_intMatrices : IsOpen (intMatrices F) := by
  have : intMatrices F = ⋂ i, ⋂ j, (fun M : Matrix (Fin 2) (Fin 2) F => M i j) ⁻¹' 𝒪[F] := by
    ext M; simp only [intMatrices, Fin.forall_fin_two, Fin.isValue, Set.mem_ofPred_eq,
        Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    Valuation.isOpen_integer.preimage (continuous_id.matrix_elem i j)

lemma isCompact_intMatrices : IsCompact (intMatrices F) := by
  have hO : IsCompact (𝒪[F] : Set F) :=
    isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace 𝒪[F])
  have : intMatrices F =
      Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => (𝒪[F] : Set F) :=
    Set.ext fun M => ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hO

/-- `GL(2, 𝒪_F)` is open in `GL(2, F)`. Catches a wrong topology on `GL(2, F)` or a wrong
subgroup (e.g. `SL(2, 𝒪_F)`). Catalogue: nt-def-admissible-representation-6. -/
theorem isOpen_integers : IsOpen (integers F : Set (GL (Fin 2) F)) := by
  rw [coe_integers]
  exact ((isOpen_intMatrices F).prod ((isOpen_intMatrices F).preimage
    MulOpposite.continuous_unop)).preimage Units.continuous_embedProduct

/-- `GL(2, 𝒪_F)` is compact. Catches `integers` taken to be all of `GL(2, F)`.
Catalogue: nt-def-admissible-representation-6. -/
theorem isCompact_integers : IsCompact (integers F : Set (GL (Fin 2) F)) := by
  rw [coe_integers]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage ((isCompact_intMatrices F).prod
    ((MulOpposite.opHomeomorph.symm.isCompact_preimage).2 (isCompact_intMatrices F)))

/-- `F` is totally disconnected: `{y | v(y) < v(x)}` is a clopen set containing `0` but not
`x ≠ 0`. -/
instance totallyDisconnectedSpace_field : TotallyDisconnectedSpace F := by
  refine totallyDisconnectedSpace_iff_connectedComponent_zero.2
    (Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun x hx => ?_⟩)
  by_contra hx0
  have hr : (valuation F).restrict x ≠ 0 := by
    rw [Ne, Valuation.restrict_eq_zero_iff, Valuation.zero_iff]; exact hx0
  have h0 : (0 : F) ∈ {y | (valuation F).restrict y < (valuation F).restrict x} := by
    simpa using zero_lt_iff.2 hr
  exact lt_irrefl ((valuation F).restrict x) ((Valuation.isClopen_ball (v := valuation F)
    ((valuation F).restrict x)).connectedComponent_subset h0 hx)

/-- `GL(2, F)` is in Casselman's regime: `GL(2, 𝒪_F)` is compact and totally disconnected, so its
open subgroups (among them the congruence subgroups) are compact open in `GL(2, F)` and form a
basis of neighbourhoods of `1`. Feeds the regime conjunct of `Representation.IsAdmissible` to the
agreement lemma below. Catalogue: nt-def-admissible-representation-6. -/
theorem compactOpenBasis_generalLinearGroup : Subgroup.CompactOpenBasis (GL (Fin 2) F) := by
  have : CompactSpace (integers F) := isCompact_iff_compactSpace.1 (isCompact_integers F)
  have : TotallyDisconnectedSpace (integers F) := by
    have : TotallyDisconnectedSpace F := totallyDisconnectedSpace_field F
    have : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) F) :=
      inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → F))
    have : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) F)ᵐᵒᵖ :=
      MulOpposite.opHomeomorph.totallyDisconnectedSpace
    exact ⟨(Units.isEmbedding_embedProduct.comp Topology.IsEmbedding.subtypeVal)
      |>.isTotallyDisconnected (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  refine ⟨fun t => ⟨fun ht => ?_, fun ⟨K, ⟨hK, _⟩, hKt⟩ =>
    Filter.mem_of_superset (hK.mem_nhds K.one_mem) hKt⟩⟩
  obtain ⟨U, hUt, hU, h1⟩ := mem_nhds_iff.1 ht
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage continuous_subtype_val) (show ((1 : integers F) : GL (Fin 2) F) ∈ U from h1)
  refine ⟨H.toSubgroup.map (integers F).subtype, ⟨?_, ?_⟩, ?_⟩
  · rw [Subgroup.coe_map]
    exact (isOpen_integers F).isOpenMap_subtype_val _ H.isOpen'
  · rw [Subgroup.coe_map]
    exact H.isClosed.isCompact.image continuous_subtype_val
  · rintro _ ⟨h, hh, rfl⟩
    exact hUt (hH hh)

/-- Agreement with Canon's reused notion: `IsAdmissible F ρ` ((2.1) and (2.2) relative to
`GL(2, 𝒪_F)`) iff `ρ` is `Representation.IsAdmissible` (`GL(2, F)` in Casselman's regime, which
`compactOpenBasis_generalLinearGroup` supplies; smooth; `V^K` finite-dimensional for every compact
open `K`). Catches (2.2) taken relative to a subgroup that is not compact open.
Catalogue: nt-def-admissible-representation-6. -/
theorem isAdmissible_iff_representation_isAdmissible {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin 2) F) V) : IsAdmissible F ρ ↔ ρ.IsAdmissible := by
  refine ⟨fun ⟨hs, h⟩ => ⟨⟨compactOpenBasis_generalLinearGroup F, hs⟩, fun K hc ho => ?_⟩,
    fun ⟨⟨_, hs⟩, h⟩ => ⟨hs, fun K' hle ho => ?_⟩⟩
  · have hKo : IsOpen ((K ⊓ integers F : Subgroup _) : Set (GL (Fin 2) F)) := by
      rw [Subgroup.coe_inf]; exact ho.inter (isOpen_integers F)
    have := h _ inf_le_right hKo
    let e : Representation.invariants (ρ.comp K.subtype) →ₗ[ℂ]
        Representation.invariants (ρ.comp (K ⊓ integers F).subtype) :=
      { toFun := fun v => ⟨v, fun g => v.2 ⟨g, g.2.1⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective e fun a b h =>
      Subtype.ext (by have h' := congrArg Subtype.val h; exact h')
  · exact h K' ((isCompact_integers F).of_isClosed_subset (K'.isClosed_of_isOpen ho) hle) ho

/-- `ξ_σ ∈ H_F` for `σ` finite-dimensional and smooth, so condition (2.4) is not vacuous. Catches
`H_F` cut down to bi-invariant functions, and a carrier of `S(X, E)` or smoothness that is
too weak or too strong. Catalogue: nt-def-hecke-algebra-10. -/
theorem characterIdempotent_mem_heckeAlgebra {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ (integers F) W) (hσ : σ.IsSmooth) :
    characterIdempotent F σ ∈ heckeAlgebra F := by
  choose L hL hfix using fun i => hσ (Module.finBasis ℂ W i)
  have hL' : IsOpen ((⨅ i, L i : Subgroup (integers F)) : Set (integers F)) := by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hL
  have hσL : ∀ l ∈ (⨅ i, L i), σ l = 1 := fun l hl =>
    (Module.finBasis ℂ W).ext fun i => hfix i l (Subgroup.mem_iInf.1 hl i)
  have hU := (isOpen_integers F).isOpenMap_subtype_val _ hL'
  have hinv : ∀ g, ∀ l ∈ (⨅ i, L i),
      characterIdempotent F σ (g * l) = characterIdempotent F σ g := by
    intro g l hl
    by_cases hg : g ∈ integers F
    · have hgl : g * l ∈ integers F := mul_mem hg l.2
      have e : (⟨g * l, hgl⟩ : integers F)⁻¹ = l⁻¹ * (⟨g, hg⟩ : integers F)⁻¹ := by
        ext; simp only [InvMemClass.coe_inv, _root_.mul_inv_rev, Units.val_mul, coe_units_inv,
            Subgroup.coe_mul]
      simp only [characterIdempotent, dif_pos hg, dif_pos hgl]
      rw [e, map_mul, hσL _ (inv_mem hl), one_mul]
    · have hgl : g * l ∉ integers F := fun h => hg (by simpa using mul_mem h (inv_mem l.2))
      simp only [characterIdempotent, dif_neg hg, dif_neg hgl]
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => ⟨x • (Subtype.val ''
    ((⨅ i, L i : Subgroup (integers F)) : Set (integers F))), hU.leftCoset x,
      ⟨1, ⟨1, one_mem _, rfl⟩, mul_one x⟩, ?_⟩, ?_⟩
  · rintro y ⟨u, ⟨l, hl, rfl⟩, rfl⟩
    exact hinv x l hl
  · exact HasCompactSupport.intro' (isCompact_integers F)
      ((integers F).isClosed_of_isOpen (isOpen_integers F))
      fun g hg => dif_neg hg

/-- Every elementary idempotent lies in `H_F`. Catches a family condition missing finite
dimension or smoothness of the `σ_i`. Catalogue: nt-def-elementary-idempotents-of-h-f. -/
theorem IsElementaryIdempotent.mem_heckeAlgebra {ξ : GL (Fin 2) F → ℂ}
    (hξ : IsElementaryIdempotent F ξ) : ξ ∈ heckeAlgebra F := by
  obtain ⟨r, W, _, _, σ, hσ, -, rfl⟩ := hξ
  exact Submodule.sum_mem _ fun i _ =>
    haveI := (hσ i).1; characterIdempotent_mem_heckeAlgebra F (σ i) (hσ i).2.1

/-- `1_{GL(2, 𝒪_F)} ∈ H_F`. -/
lemma indK_mem_heckeAlgebra : indK F ∈ heckeAlgebra F :=
  characterIdempotent_trivial F ▸ characterIdempotent_mem_heckeAlgebra F _ (trivial_isSmooth ℂ)

/-- Non-instance: the trivial representation on the infinite-dimensional `ℕ →₀ ℂ` is smooth but not
admissible (`V^{GL(2, 𝒪_F)} = V`). Catches (2.2) dropped from admissibility.
Catalogue: nt-def-admissible-representation-6. -/
theorem trivial_finsupp_not_isAdmissible :
    ¬ IsAdmissible F (Representation.trivial ℂ (GL (Fin 2) F) (ℕ →₀ ℂ)) := fun ⟨_, h⟩ =>
  trivial_not_finiteDimensionalInvariantsBelow _ (isOpen_integers F) h

section Measure

variable [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)]

/-- A Haar measure with `vol(GL(2, 𝒪_F)) = 1` exists, so `haar F` is not the fallback `0`.
Catches nothing on its own; it feeds `haar_integers`. Catalogue: nt-def-hecke-algebra-10. -/
theorem exists_haar : ∃ μ : Measure (GL (Fin 2) F), μ.IsHaarMeasure ∧
    μ (integers F : Set (GL (Fin 2) F)) = 1 :=
  ⟨Measure.haarMeasure ⟨⟨integers F, isCompact_integers F⟩,
    show (interior (integers F : Set (GL (Fin 2) F))).Nonempty by
      rw [(isOpen_integers F).interior_eq]; exact ⟨1, one_mem _⟩⟩,
    inferInstance, Measure.haarMeasure_self⟩

/-- The normalisation: `vol(GL(2, 𝒪_F)) = 1` for `haar F`. Catches an unnormalised Haar measure.
Catalogue: nt-def-hecke-algebra-10. -/
theorem haar_integers : haar F (integers F : Set (GL (Fin 2) F)) = 1 := by
  rw [haar, dif_pos (exists_haar F)]; exact (exists_haar F).choose_spec.2

omit [IsNonarchimedeanLocalField F] in
/-- `convolution` unfolded: `(f₁ * f₂)(h) = ∫ f₁(g) f₂(g⁻¹ h) dg`. -/
lemma convolution_eq_integral (f₁ f₂ : GL (Fin 2) F → ℂ) (h : GL (Fin 2) F) :
    convolution F f₁ f₂ h = ∫ g, f₁ g * f₂ (g⁻¹ * h) ∂haar F := by
  simp only [convolution, heckeConvolution, mconvolution_apply, ContinuousLinearMap.mul_apply']

/-- `1_K * 1_K = 1_K` for `K = GL(2, 𝒪_F)`. Catches a convolution without the translate
`g⁻¹ h`, and a measure with `vol(K) ≠ 1`. Catalogue: nt-def-hecke-algebra-10. -/
theorem convolution_indK (h : GL (Fin 2) F) : convolution F (indK F) (indK F) h = indK F h := by
  have hm : MeasurableSet (integers F : Set (GL (Fin 2) F)) := (isOpen_integers F).measurableSet
  rw [convolution_eq_integral]
  by_cases hh : h ∈ integers F
  · have e : (fun g => indK F g * indK F (g⁻¹ * h)) = indK F := by
      funext g
      by_cases hg : g ∈ integers F
      · simp only [indK, Set.indicator, SetLike.mem_coe, hg, ↓reduceIte, Pi.one_apply,
          mul_mem (inv_mem hg) hh, mul_one]
      · simp only [indK, Set.indicator, SetLike.mem_coe, hg, ↓reduceIte, Pi.one_apply, mul_ite,
          mul_one, mul_zero, ite_self]
    have hI : ∫ g, indK F g ∂haar F = (haar F).real (integers F : Set (GL (Fin 2) F)) • (1 : ℂ) :=
      integral_indicator_const (1 : ℂ) hm
    rw [e, hI]
    simp only [Measure.real, haar_integers, ENNReal.toReal_one, one_smul, indK, Set.indicator,
        SetLike.mem_coe, hh, ↓reduceIte, Pi.one_apply]
  · have e : (fun g => indK F g * indK F (g⁻¹ * h)) = 0 := by
      funext g
      by_cases hg : g ∈ integers F
      · have : g⁻¹ * h ∉ integers F := fun h' => hh (by simpa using mul_mem hg h')
        simp only [indK, Set.indicator, SetLike.mem_coe, hg, ↓reduceIte, Pi.one_apply, this,
            mul_zero, Pi.zero_apply]
      · simp only [indK, Set.indicator, SetLike.mem_coe, hg, ↓reduceIte, Pi.one_apply, mul_ite,
          mul_one, mul_zero, ite_self, Pi.zero_apply]
    rw [e]
    simp only [integral_zero', indK, Set.indicator, SetLike.mem_coe, hh, ↓reduceIte]

/-- The elementary idempotent of the trivial representation of `GL(2, 𝒪_F)` is idempotent. Catches
a normalisation of `ξ_σ` or of the measure off by a constant.
Catalogue: nt-def-elementary-idempotents-of-h-f. -/
theorem characterIdempotent_trivial_idempotent :
    convolution F (characterIdempotent F (Representation.trivial ℂ (integers F) ℂ))
      (characterIdempotent F (Representation.trivial ℂ (integers F) ℂ)) =
      characterIdempotent F (Representation.trivial ℂ (integers F) ℂ) := by
  rw [characterIdempotent_trivial]
  exact funext (convolution_indK F)

/-- Non-instance for (2.4): for any `π₀ : HeckeRep F ℂ` with `π₀(1_K) = 1` (the witness's
`trivialHeckeRep`, `π₀(f) = ∫ f dg`, is one), `π(f) = π₀(f)(1) • 1` on `ℕ →₀ ℂ` satisfies (2.3)
(`π(1_K) = 1`) but is not admissible: the elementary idempotent `1_K` has infinite-dimensional
range. Catches (2.4) dropped from admissibility, and elementary idempotents forced to be `0`.
Catalogue: nt-def-admissible-representation-8. -/
theorem exists_heckeRep_not_isJLAdmissible (π₀ : HeckeRep F ℂ)
    (h₀ : π₀.act ⟨indK F, indK_mem_heckeAlgebra F⟩ = 1) :
    ∃ π : HeckeRep F (ℕ →₀ ℂ), (∀ v, ∃ f, π.act f v = v) ∧ ¬ π.IsJLAdmissible := by
  have hT : ∀ (T : Module.End ℂ ℂ) (z : ℂ), T z = z * T 1 := fun T z => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  let act : smoothCompactSupport (GL (Fin 2) F) →ₗ[ℂ] Module.End ℂ (ℕ →₀ ℂ) :=
    { toFun := fun f => π₀.act f 1 • (1 : Module.End ℂ (ℕ →₀ ℂ))
      map_add' := fun f g => by simp only [map_add, LinearMap.add_apply, add_smul]
      map_smul' := fun c f => by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply] }
  have hact : ∀ f, act f = π₀.act f 1 • (1 : Module.End ℂ (ℕ →₀ ℂ)) := fun _ => rfl
  refine ⟨⟨act, fun f g hfg => ?_⟩, fun v => ⟨⟨indK F, indK_mem_heckeAlgebra F⟩, ?_⟩,
    fun hπ => ?_⟩
  · rw [hact, hact, hact, π₀.map_conv f g hfg, Module.End.mul_apply, hT (π₀.act f),
      smul_mul_smul_comm, mul_one, mul_comm]
  · rw [hact, h₀, Module.End.one_apply, one_smul, Module.End.one_apply]
  · have h1 := hπ.2 ⟨indK F, indK_mem_heckeAlgebra F⟩ (isElementaryIdempotent_indK F)
    rw [hact, h₀, Module.End.one_apply, one_smul, Module.End.one_eq_id,
      LinearMap.range_id] at h1
    exact finsupp_not_finite (Module.Finite.equiv Submodule.topEquiv)

end Measure

end Local

/-- The inclusion `ℚˣ → ℂˣ`. -/
def ratIncl : ℚˣ →* ℂˣ := Units.map (algebraMap ℚ ℂ : ℚ →* ℂ)

/-- `χ ∘ det` at the scalar matrix `2`: `χ(det 2·1) = χ(4) = 4`. Catches `χ(det g)⁻¹`
(`1/4`), `χ` forgotten (`1`) and `χ` of an entry in place of the determinant (`2`).
Catalogue: nt-def-the-representation-of-gf-via-det-and-the-twist. -/
theorem detCharacter_scalar_two :
    detCharacter ratIncl (GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℚ) two_ne_zero)) 1 =
      4 := by
  norm_num [detCharacter, ratIncl, Representation.trivial_apply]

/-- Degenerate case: twisting by the trivial character changes nothing. Catches a twist that
replaces `ρ` (e.g. by the trivial representation).
Catalogue: nt-def-the-representation-of-gf-via-det-and-the-twist. -/
theorem twist_one {F V : Type*} [Field F] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin 2) F) V) : twist (1 : Fˣ →* ℂˣ) ρ = ρ := by
  ext g v
  simp only [Representation.twist_apply, MonoidHom.one_comp, MonoidHom.one_apply, Units.val_one,
      one_smul]

/-- Twisting `χ ∘ det` by `χ` again, at the scalar matrix `2`: `χ(4) · χ(4) = 16`. Catches
a twist that replaces `ρ` by the trivial representation or forgets `χ` (`4`), and `χ(det g)⁻¹`
(`1/16`). Catalogue: nt-def-the-representation-of-gf-via-det-and-the-twist. -/
theorem twist_detCharacter_scalar_two :
    twist ratIncl (detCharacter ratIncl)
      (GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (2 : ℚ) two_ne_zero)) 1 = 16 := by
  norm_num [detCharacter, ratIncl, Representation.trivial_apply]

/-- Reuse: the twist is Canon's `Representation.twist` by the character `χ ∘ det` of `GL(2, F)`,
definitionally (the module's declaration is an alias of it). Catches a twist redefined apart from
the reused one (e.g. by `χ(det g)⁻¹`).
Catalogue: nt-def-the-representation-of-gf-via-det-and-the-twist. -/
theorem twist_eq_representation_twist {F V : Type*} [Field F] [AddCommGroup V] [Module ℂ V]
    (χ : Fˣ →* ℂˣ) (ρ : Representation ℂ (GL (Fin 2) F) V) :
    twist χ ρ = ρ.twist (χ.comp GeneralLinearGroup.det) := rfl

end JacquetLanglandsAdmissibleSanity

end
