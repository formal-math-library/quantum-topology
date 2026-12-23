import Canon.NumberTheory.PAdicHodge.Admissible.PeriodRing
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

universe u v w

open CategoryTheory TensorProduct Representation

namespace PeriodRingSanity

variable {E : Type u} [Field E] {G : Type v} [Group G] (B : Type w) [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B]

/-- Agreement: in `PeriodRing.of B`, `g` acts on `B` by `b ↦ g • b`, the given action.
Catalogue: nt-def-period-ring. -/
theorem of_ρ_hom_apply (g : G) (b : B) :
    ((PeriodRing.of (E := E) (G := G) B).ρ g).hom b = g • b :=
  rfl

/-- Agreement: in `PeriodRing.of B`, `g * h` acts on `B` as `b ↦ g • (h • b)`, the given action
(not the trivial one, and composed in the order of `G`).
Catalogue: nt-def-period-ring. -/
theorem of_ρ_mul_hom_apply (g h : G) (b : B) :
    ((PeriodRing.of (E := E) (G := G) B).ρ (g * h)).hom b = g • h • b := by
  rw [of_ρ_hom_apply, mul_smul]

/-- For `Gal(ℂ/ℝ)` acting on `ℂ`, the elements of the period ring `ℂ` fixed by every
`g` are exactly the real numbers.
Catalogue: nt-def-period-ring. -/
theorem of_complex_fixed :
    {z : ℂ | ∀ g : ℂ ≃ₐ[ℝ] ℂ,
        ((PeriodRing.of (E := ℝ) (G := ℂ ≃ₐ[ℝ] ℂ) ℂ).ρ g).hom z = z} =
      Set.range ((↑) : ℝ → ℂ) := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_range, of_ρ_hom_apply, AlgEquiv.smul_def]
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (by
      have h' := h Complex.conjAe
      rwa [Complex.conjAe_coe] at h')
    exact ⟨r, hr.symm⟩
  · rintro ⟨r, rfl⟩ g
    exact (by simpa using g.commutes r : g (r : ℂ) = r)

/-- Agreement (the converse of `PeriodRing.of`): bundling the action `g • b = (B.ρ g) b` on the
carrier of a period ring `B` gives back `B`.
Catalogue: nt-def-period-ring. -/
theorem of_V_eq_self (B : PeriodRing.{u, v, w} E G) : PeriodRing.of (E := E) (G := G) B.V = B :=
  rfl

/-- Agreement: on the carrier of `PeriodRing.of B'`, the action of `G` declared for bundled period
rings is the given action on `B'`.
Catalogue: nt-def-period-ring. -/
theorem smul_of_eq {B' : Type w} [CommRing B'] [Algebra E B'] [MulSemiringAction G B']
    [SMulCommClass G E B'] (g : G) (b : B') :
    (g • (show (PeriodRing.of (E := E) (G := G) B').V from b)) = (g • b : B') :=
  rfl

/-- Degenerate: for a trivial group `G`, every element acts on a period ring as the identity, so a
period ring is a commutative `E`-algebra.
Catalogue: nt-def-period-ring. -/
theorem ρ_eq_id_of_subsingleton [Subsingleton G] (A : PeriodRing.{u, v, w} E G) (g : G) :
    A.ρ g = 𝟙 A.V := by
  rw [Subsingleton.elim g 1, A.ρ.map_one, End.one_def]

/-- Characterisation: an `E`-algebra map `f : B → B'` underlies a morphism
`PeriodRing.of B ⟶ PeriodRing.of B'` iff it is `G`-equivariant.
Catalogue: nt-def-period-ring. -/
theorem of_hom_iff {B' : Type w} [CommRing B'] [Algebra E B'] [MulSemiringAction G B']
    [SMulCommClass G E B'] (f : B →ₐ[E] B') :
    (∃ φ : PeriodRing.of (E := E) (G := G) B ⟶ PeriodRing.of B', φ.hom.hom = f) ↔
      ∀ (g : G) (b : B), f (g • b) = g • f b := by
  constructor
  · rintro ⟨φ, rfl⟩ g b
    exact congrArg (fun k => k.hom b) (φ.comm g)
  · intro hf
    exact ⟨⟨CommAlgCat.ofHom f, fun g => by ext b; exact hf g b⟩, rfl⟩

/-- The space of periods of the trivial line `E` is `F = B^G`.
Catalogue: nt-def-space-of-p-adic-periods. -/
theorem coe_periodSpace_trivial :
    (periodSpace B (trivial E G E) : Set B) = {b | ∀ g : G, g • b = b} := by
  have hP : periods B (trivial E G E) = {b | ∀ g : G, g • b = b} := by
    ext b
    constructor
    · rintro ⟨d, v, rfl⟩ g
      have h := d.2 g v
      rw [trivial_apply] at h
      exact h.symm
    · intro hb
      refine ⟨⟨LinearMap.toSpanSingleton E B b, by
        intro g c
        show c • b = g • (c • b)
        rw [smul_comm g c b, hb g]⟩, 1, ?_⟩
      show (1 : E) • b = b
      exact one_smul E b
  let F : Submodule (FixedPoints.subalgebra E B G) B :=
    LinearMap.range (Algebra.linearMap (FixedPoints.subalgebra E B G) B)
  have hF : (F : Set B) = {b | ∀ g : G, g • b = b} := by
    ext b
    constructor
    · rintro ⟨c, rfl⟩ g
      exact c.2 g
    · intro hb
      exact ⟨⟨b, hb⟩, rfl⟩
  rw [periodSpace, hP, ← hF, Submodule.span_eq]

/-- Degenerate: the zero representation has space of periods `0`.
Catalogue: nt-def-space-of-p-adic-periods. -/
theorem periodSpace_of_subsingleton {V : Type*} [AddCommGroup V] [Module E V] [Subsingleton V]
    (ρ : Representation E G V) : periodSpace B ρ = ⊥ := by
  rw [periodSpace, Submodule.span_eq_bot]
  rintro _ ⟨d, v, rfl⟩
  rw [Subsingleton.elim v 0, map_zero]

/-- Characterisation: the space of periods is `G`-stable.
Catalogue: nt-def-space-of-p-adic-periods. -/
theorem smul_mem_periodSpace {V : Type*} [AddCommGroup V] [Module E V]
    (ρ : Representation E G V) (g : G) {b : B} (hb : b ∈ periodSpace B ρ) :
    g • b ∈ periodSpace B ρ := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, v, rfl⟩ := hx
    exact Submodule.subset_span ⟨d, ρ g v, d.2 g v⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul c x _ hx =>
    have h : g • (c • x) = c • (g • x) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, smul_mul',
        show g • (c : B) = c from c.2 g]
    rw [h]
    exact Submodule.smul_mem _ c hx

/-- `b ⊗ 1 ∈ D_B(E)` iff `b ∈ B^G`. -/
theorem tmul_one_mem_periodModule_trivial_iff (b : B) :
    b ⊗ₜ[E] (1 : E) ∈ periodModule B (trivial E G E) ↔ b ∈ FixedPoints.subalgebra E B G := by
  constructor
  · intro h g
    have h' := congrArg (_root_.TensorProduct.rid E B) (h g)
    simpa using h'
  · intro h g
    have hg : g • b = b := h g
    simp [hg]

/-- Test (dimension test, easiest instance): for `B ≠ 0`, `dim_F D_B(E) = 1 = dim_E E` for the
trivial line `E`, which is `B`-admissible.
Catalogue: nt-def-b-admissible-representation. -/
theorem finrank_periodModule_trivial [Nontrivial B] :
    Module.finrank (FixedPoints.subalgebra E B G) (periodModule B (trivial E G E)) =
      Module.finrank E E := by
  let one : periodModule B (trivial E G E) :=
    ⟨1 ⊗ₜ 1, (tmul_one_mem_periodModule_trivial_iff B 1).2 (one_mem _)⟩
  have hcoe : ∀ c : FixedPoints.subalgebra E B G,
      ((c • one : periodModule B (trivial E G E)) : B ⊗[E] E) = (c : B) ⊗ₜ 1 := fun c => by
    change (c : B) • ((1 : B) ⊗ₜ[E] (1 : E)) = _
    rw [smul_tmul', smul_eq_mul, mul_one]
  let f := LinearMap.toSpanSingleton (FixedPoints.subalgebra E B G)
    (periodModule B (trivial E G E)) one
  have hf : Function.Bijective f := by
    constructor
    · intro c c' h
      have h' := congrArg
        (fun d : periodModule B (trivial E G E) => _root_.TensorProduct.rid E B (d : B ⊗[E] E)) h
      simp only [f, LinearMap.toSpanSingleton_apply, hcoe, _root_.TensorProduct.rid_tmul,
        one_smul] at h'
      exact Subtype.ext h'
    · intro d
      have hd : (d : B ⊗[E] E) = _root_.TensorProduct.rid E B d ⊗ₜ 1 := by
        rw [← _root_.TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]
      have hF : _root_.TensorProduct.rid E B d ∈ FixedPoints.subalgebra E B G :=
        (tmul_one_mem_periodModule_trivial_iff B _).1 (by rw [← hd]; exact d.2)
      exact ⟨⟨_, hF⟩, Subtype.ext ((hcoe _).trans hd.symm)⟩
  rw [← (LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_self, Module.finrank_self]

/-- The trivial line `E` is `B`-admissible for every `(E,G)`-ring `B`: `α_B(E)` is
bijective.
Catalogue: nt-def-b-admissible-representation. -/
theorem isPeriodAdmissible_trivial : IsPeriodAdmissible B (trivial E G E) := by
  let one : periodModule B (trivial E G E) :=
    ⟨1 ⊗ₜ 1, (tmul_one_mem_periodModule_trivial_iff B 1).2 (one_mem _)⟩
  have key : ∀ d : periodModule B (trivial E G E),
      ∃ c : FixedPoints.subalgebra E B G, d = c • one := fun d => by
    have hd : (d : B ⊗[E] E) = _root_.TensorProduct.rid E B d ⊗ₜ 1 := by
      rw [← _root_.TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]
    have hF : _root_.TensorProduct.rid E B d ∈ FixedPoints.subalgebra E B G :=
      (tmul_one_mem_periodModule_trivial_iff B _).1 (by rw [← hd]; exact d.2)
    refine ⟨⟨_, hF⟩, Subtype.ext (hd.trans ?_)⟩
    change _ = _root_.TensorProduct.rid E B d • ((1 : B) ⊗ₜ[E] (1 : E))
    rw [smul_tmul', smul_eq_mul, mul_one]
  have inv : ∀ y,
      _root_.TensorProduct.rid E B (periodComparison B (trivial E G E) y) ⊗ₜ one = y := by
    intro y
    induction y using _root_.TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_tmul]
    | add y y' hy hy' => simp only [map_add, add_tmul, hy, hy']
    | tmul b d =>
      obtain ⟨c, rfl⟩ := key d
      rw [← _root_.TensorProduct.smul_tmul]
      congr 1
      rw [periodComparison, LinearMap.liftBaseChange_tmul]
      change _root_.TensorProduct.rid E B ((c • b) • ((1 : B) ⊗ₜ[E] (1 : E))) = c • b
      rw [smul_tmul', smul_eq_mul, mul_one, _root_.TensorProduct.rid_tmul, one_smul]
  refine ⟨fun y y' h => ?_, fun x => ⟨_root_.TensorProduct.rid E B x ⊗ₜ one, ?_⟩⟩
  · rw [← inv y, ← inv y', h]
  · rw [periodComparison, LinearMap.liftBaseChange_tmul]
    change _root_.TensorProduct.rid E B x • ((1 : B) ⊗ₜ[E] (1 : E)) = x
    rw [smul_tmul', smul_eq_mul, mul_one, ← _root_.TensorProduct.rid_symm_apply,
      LinearEquiv.symm_apply_apply]

/-- Degenerate: the zero representation is `B`-admissible for every `(E,G)`-ring `B`.
Catalogue: nt-def-b-admissible-representation. -/
theorem isPeriodAdmissible_of_subsingleton {V : Type*} [AddCommGroup V] [Module E V]
    [Subsingleton V] (ρ : Representation E G V) : IsPeriodAdmissible B ρ := by
  have : Subsingleton (periodModule B ρ) := ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- Non-instance: with `B = E` (on which `G`, acting by `E`-algebra maps, acts trivially), a line
on which some `g₀` acts by a scalar other than `1` is not `E`-admissible: `D_E(V) = 0`.
Catalogue: nt-def-b-admissible-representation. -/
theorem not_isPeriodAdmissible_of_apply_one_ne [MulSemiringAction G E] [SMulCommClass G E E]
    (ρ : Representation E G E) (g₀ : G) (h : ρ g₀ 1 ≠ 1) : ¬ IsPeriodAdmissible E ρ := by
  have hE : ∀ (g : G) (c : E), g • c = c := fun g c => by
    rw [← mul_one c, ← smul_eq_mul, smul_comm, smul_one]
  let ψ := _root_.TensorProduct.rid E E
  have hψ : ∀ y : E ⊗[E] E, ψ ((ofDistribMulAction E G E).tprod ρ g₀ y) = ρ g₀ 1 * ψ y := by
    intro y
    induction y using _root_.TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | tmul b e =>
      have he : ρ g₀ e = e * ρ g₀ 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      simp only [Representation.tprod_apply, map_tmul, ofDistribMulAction_apply_apply, hE, ψ,
        _root_.TensorProduct.rid_tmul, he, smul_eq_mul]
      ring
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, mul_add]
  have hzero : ∀ x : periodModule E ρ, (x : E ⊗[E] E) = 0 := by
    intro x
    have h1 : ψ x = ρ g₀ 1 * ψ x := by rw [← hψ, x.2 g₀]
    have h2 : (ρ g₀ 1 - 1) * ψ x = 0 := by rw [sub_mul, ← h1, one_mul, sub_self]
    exact ψ.map_eq_zero_iff.1 ((mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h))
  rintro ⟨-, hs⟩
  obtain ⟨y, hy⟩ := hs (1 ⊗ₜ 1)
  have h0 : ∀ y, periodComparison E ρ y = 0 := fun y => by
    induction y using _root_.TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul b d =>
      rw [periodComparison, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, hzero d,
        smul_zero]
    | add y y' hy hy' => rw [map_add, hy, hy', add_zero]
  rw [h0] at hy
  have h1 := congrArg ψ hy
  rw [map_zero, _root_.TensorProduct.rid_tmul, one_smul] at h1
  exact one_ne_zero h1.symm

end PeriodRingSanity
