/-
Semi-invariants under an equivariant localisation.
-/
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebra
import Canon.Lemmas.ShortProofs.QuiverReduction.ProjAway
import Canon.Lemmas.ShortProofs.QuiverReduction.SemiInvariantProj

/-!
# Semi-invariants under an equivariant localisation

Let `χ : Z → Z'` be an equivariant map of algebras with an action of `GL_d` that inverts an
invariant `δ` and nothing else.  Then the graded algebra of semi-invariants of `Z' / I Z'` is that
of `Z / I` with `δ` inverted.

* `ShortProofs.QuiverReduction.IsEquivariantAway χ δ`: the hypothesis on `χ`.
* `ShortProofs.QuiverReduction.semiInvariantMap`: the map between the graded algebras.
* `ShortProofs.QuiverReduction.invertsZero_semiInvariantMap`: it inverts `δ` and nothing else.
-/

noncomputable section

open QuantumGroup ReductiveDatum
open scoped Polynomial

namespace ShortProofs.QuiverReduction

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {Z Z' : Type} [CommRing Z] [Algebra ℂ Z]
  [CommRing Z'] [Algebra ℂ Z'] {σ : GlModuleAlgebra d Z} {σ' : GlModuleAlgebra d Z'}
  {I : Ideal Z} {I' : Ideal Z'} {θ : Q.I₀ → ℤ} {χ : Z →ₐ[ℂ] Z'} {δ : Z}

/-- An equivariant map takes semi-invariants modulo `I` to semi-invariants modulo `I'`. -/
theorem map_mem_semiInvariants
    (he : ∀ w h z, χ ((σ.atVertex w).act h z) = (σ'.atVertex w).act h (χ z))
    (hI : I ≤ I'.comap χ) {m : ℕ} {z : Z} (hz : z ∈ σ.semiInvariants I θ m) :
    χ z ∈ σ'.semiInvariants I' θ m := fun v => by
  refine ⟨fun μ => ?_, fun p => ⟨?_, ?_⟩⟩
  · rw [← he, ← map_smul, ← map_sub]
    exact hI ((hz v).1 μ)
  · rw [← he]
    exact hI ((hz v).2 p).1
  · rw [← he]
    exact hI ((hz v).2 p).2

/-- The map between the algebras of semi-invariants given by an equivariant map. -/
def semiInvariantMap (he : ∀ w h z, χ ((σ.atVertex w).act h z) = (σ'.atVertex w).act h (χ z))
    (hI : I ≤ I'.comap χ) : σ.semiInvariantGrading I θ →+*ᵍ σ'.semiInvariantGrading I' θ where
  toRingHom := ((Polynomial.mapRingHom (Ideal.quotientMap I' χ.toRingHom hI)).comp
    (σ.semiInvariantAlgebra I θ).val.toRingHom).codRestrict
      (σ'.semiInvariantAlgebra I' θ).toSubsemiring fun p m => by
    obtain ⟨z, hz, e⟩ := p.2 m
    exact ⟨χ z, map_mem_semiInvariants he hI hz,
      (congrArg (Ideal.quotientMap I' χ.toRingHom hI) e).trans (Polynomial.coeff_map _ _).symm⟩
  map_mem hp n hn := (Polynomial.coeff_map _ _).trans ((congrArg _ (hp n hn)).trans (map_zero _))

/-- Its value on a homogeneous element. -/
theorem semiInvariantMap_homogeneous
    (he : ∀ w h z, χ ((σ.atVertex w).act h z) = (σ'.atVertex w).act h (χ z))
    (hI : I ≤ I'.comap χ) {m : ℕ} (z : σ.semiInvariants I θ m) :
    semiInvariantMap he hI (σ.homogeneous I θ m z) =
      σ'.homogeneous I' θ m ⟨χ z.1, map_mem_semiInvariants he hI z.2⟩ :=
  Subtype.ext (Polynomial.map_monomial _)

/-- Homogeneous elements multiply as their lifts do. -/
theorem homogeneous_mul {i j : ℕ} (a : σ.semiInvariants I θ i) (b : σ.semiInvariants I θ j) :
    σ.homogeneous I θ i a * σ.homogeneous I θ j b =
      σ.homogeneous I θ (i + j) ⟨a.1 * b.1, σ.mul_semiInvariant I θ a.2 b.2⟩ :=
  Subtype.ext ((Polynomial.monomial_mul_monomial _ _ _ _).trans
    (congrArg _ (map_mul (Ideal.Quotient.mk I) _ _).symm))

/-- A homogeneous element is zero exactly when its lift lies in the ideal. -/
theorem homogeneous_eq_zero {m : ℕ} (a : σ.semiInvariants I θ m) :
    σ.homogeneous I θ m a = 0 ↔ a.1 ∈ I :=
  Subtype.ext_iff.trans
    ((Polynomial.monomial_eq_zero_iff _ m).trans Ideal.Quotient.eq_zero_iff_mem)

/-- The inverse of an invariant is one. -/
theorem inv_mem_semiInvariants {a b : Z} (ha : a ∈ σ.semiInvariants I θ 0) (hab : a * b = 1) :
    b ∈ σ.semiInvariants I θ 0 := by
  have key : ∀ v x, (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ x) a ∈ I →
      (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ x) b ∈ I := by
    intro v x hx
    have h1 := σ.atVertex_act_ι_mul v x a b
    rw [hab, Bialgebra.ModuleAlgebra.act_one, envelopingAlgebra.counit_ι, zero_smul] at h1
    have h2 : (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ x) b =
        -(b * b) * (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ x) a := by
      linear_combination (-b) * h1 - (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ x) b * hab
    rw [h2]
    exact I.mul_mem_left _ hx
  refine fun v => ⟨fun μ => ?_, fun p => ⟨key v _ ((ha v).2 p).1, key v _ ((ha v).2 p).2⟩⟩
  have h := (ha v).1 μ
  simp only [Nat.cast_zero, zero_mul, zero_smul, sub_zero] at h ⊢
  exact key v _ h

/-- Powers of an invariant are invariant. -/
theorem pow_mem_semiInvariants (hδ : δ ∈ σ.semiInvariants I θ 0) (k : ℕ) :
    δ ^ k ∈ σ.semiInvariants I θ 0 := by
  induction k with
  | zero =>
    rw [pow_zero, ← map_one (algebraMap ℂ Z)]
    exact σ.algebraMap_semiInvariant I θ 1
  | succ k ih =>
    have h0 := σ.mul_semiInvariant I θ ih hδ
    rwa [← pow_succ, add_zero] at h0

/-- The map of algebras `χ` **inverts `δ`** and nothing else. -/
structure InvertsElement (χ : Z →ₐ[ℂ] Z') (δ : Z) : Prop where
  /-- It is injective. -/
  injective : Function.Injective χ
  /-- The image of `δ` is a unit. -/
  isUnit : IsUnit (χ δ)
  /-- Every element is a fraction. -/
  surj : ∀ z, ∃ (w : Z) (n : ℕ), χ δ ^ n * z = χ w

/-- It is the localisation at `δ`. -/
theorem InvertsElement.isLocalization (h : InvertsElement χ δ) :
    letI := χ.toRingHom.toAlgebra
    IsLocalization.Away δ Z' := by
  let := χ.toRingHom.toAlgebra
  constructor; constructor
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact h.isUnit.pow n
  · intro z
    obtain ⟨w, n, e⟩ := h.surj z
    exact ⟨⟨w, ⟨_, n, rfl⟩⟩, (mul_comm _ _).trans ((congrArg (· * z) (map_pow χ _ n)).trans e)⟩
  · exact fun {a b} e => ⟨1, congrArg _ (h.injective e)⟩

/-- A point of `Z` at which `δ` does not vanish is one of `Z'`. -/
theorem InvertsElement.exists_comp_eq (h : InvertsElement χ δ) {x : Z →ₐ[ℂ] ℂ} (hx : x δ ≠ 0) :
    ∃ y : Z' →ₐ[ℂ] ℂ, ∀ z, y (χ z) = x z := by
  let := χ.toRingHom.toAlgebra
  have := h.isLocalization
  have : IsScalarTower ℂ Z Z' := .of_algebraMap_eq fun c => (χ.commutes c).symm
  have hu : ∀ z : Submonoid.powers δ, IsUnit (x z) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact hx.isUnit.pow n
  have key : ∀ z, IsLocalization.liftAlgHom (M := Submonoid.powers δ) (S := Z') (f := x) hu
      (algebraMap Z Z' z) = x z := fun z => by
    rw [IsLocalization.liftAlgHom_apply]
    exact IsLocalization.lift_eq _ _
  exact ⟨_, key⟩

/-- What goes into the extended ideal is in the ideal after multiplication with a power of `δ`. -/
theorem InvertsElement.exists_pow_mul_mem (h : InvertsElement χ δ) {y : Z}
    (hy : χ y ∈ I.map χ) : ∃ n : ℕ, δ ^ n * y ∈ I := by
  have key : ∀ z ∈ I.map χ, ∃ n : ℕ, ∃ a ∈ I, χ δ ^ n * z = χ a := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact ⟨0, a, ha, by simp⟩
    | zero => exact ⟨0, 0, I.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, a, ha, ea⟩ := hx
      obtain ⟨k, b, hb, eb⟩ := hy
      refine ⟨n + k, δ ^ k * a + δ ^ n * b,
        I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb), ?_⟩
      rw [map_add, map_mul, map_mul, ← ea, ← eb, map_pow, map_pow]
      ring
    | smul c x _ hx =>
      obtain ⟨n, a, ha, ea⟩ := hx
      obtain ⟨w, k, ew⟩ := h.surj c
      refine ⟨k + n, w * a, I.mul_mem_left _ ha, ?_⟩
      rw [map_mul, ← ea, ← ew, smul_eq_mul]
      ring
  obtain ⟨n, a, ha, e⟩ := key _ hy
  refine ⟨n, ?_⟩
  rwa [h.injective ((map_mul χ _ _).trans ((congrArg (· * χ y) (map_pow χ δ n)).trans e))]

/-- One power of `δ` does for finitely many elements. -/
theorem InvertsElement.exists_pow_mul_mem_of_finite (h : InvertsElement χ δ) {κ : Type*} [Finite κ]
    {y : κ → Z} (hy : ∀ k, χ (y k) ∈ I.map χ) : ∃ n : ℕ, ∀ k, δ ^ n * y k ∈ I := by
  choose n hn using fun k => h.exists_pow_mul_mem (hy k)
  cases nonempty_fintype κ
  refine ⟨Finset.univ.sup n, fun k => ?_⟩
  rw [← Nat.sub_add_cancel (Finset.le_sup (f := n) (Finset.mem_univ k)), pow_add, mul_assoc]
  exact I.mul_mem_left _ (hn k)

/-- The weight condition for all coweights follows from that for the coordinates. -/
theorem act_h_sub_mem {v : Q.I₀} {m : ℕ} {z : Z}
    (h : ∀ i : Fin (d v), (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ
        (lieAlgebra.h (gl (d v)) ℂ (Pi.evalAddMonoidHom (fun _ => ℤ) i))) z -
      ((m : ℂ) * (θ v : ℂ)) • z ∈ I) (μ : (Fin (d v) → ℤ) →+ ℤ) :
    (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl (d v)) ℂ μ)) z -
      ((m : ℂ) * (μ (fun _ => θ v) : ℂ)) • z ∈ I := by
  let F : ((Fin (d v) → ℤ) →+ ℤ) →+ Z := AddMonoidHom.mk' (fun μ =>
    (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl (d v)) ℂ μ)) z -
      ((m : ℂ) * (μ (fun _ => θ v) : ℂ)) • z) fun μ ν => by
    have h1 : envelopingAlgebra.ι (gl (d v)) ℂ (lieAlgebra.h (gl (d v)) ℂ (μ + ν)) = _ :=
      (congrArg _ (lieAlgebra.h_add _ ℂ μ ν)).trans
        (map_add (envelopingAlgebra.ιLinear (gl (d v)) ℂ) _ _)
    rw [h1, map_add, LinearMap.add_apply, AddMonoidHom.add_apply, Int.cast_add, mul_add, add_smul]
    exact add_sub_add_comm _ _ _ _
  have e : μ = ∑ i, μ (Pi.single i 1) • Pi.evalAddMonoidHom (fun _ => ℤ) i := by
    refine AddMonoidHom.ext fun x => ?_
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    rw [AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hx : Pi.single i (x i) = x i • Pi.single (M := fun _ => ℤ) i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hx, map_zsmul, smul_eq_mul, AddMonoidHom.smul_apply, smul_eq_mul, mul_comm]
    rfl
  change F μ ∈ I
  rw [e, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_zsmul]
  exact zsmul_mem (h i) _

/-- A fraction that is a semi-invariant has a semi-invariant numerator. -/
theorem InvertsElement.exists_semiInvariant [Finite Q.I₀] (h : InvertsElement χ δ)
    (he : ∀ w h z, χ ((σ.atVertex w).act h z) = (σ'.atVertex w).act h (χ z))
    (hδ : δ ∈ σ.semiInvariants I θ 0) {m : ℕ} {z : Z'}
    (hz : z ∈ σ'.semiInvariants (I.map χ) θ m) :
    ∃ n : ℕ, ∃ w ∈ σ.semiInvariants I θ m, χ δ ^ n * z = χ w := by
  obtain ⟨w, n, hw⟩ := h.surj z
  have hI : I ≤ (I.map χ).comap χ := Ideal.le_comap_map
  have hpow := pow_mem_semiInvariants hδ
  have hw' : χ w ∈ σ'.semiInvariants (I.map χ) θ m := by
    rw [← hw, ← map_pow, ← zero_add m]
    exact σ'.mul_semiInvariant _ θ (map_mem_semiInvariants he hI (hpow n)) hz
  let y : (Σ v : Q.I₀, Fin (d v) ⊕ (Fin (d v - 1) ⊕ Fin (d v - 1))) → Z := fun k =>
    k.2.elim
      (fun i => (σ.atVertex k.1).act (envelopingAlgebra.ι _ ℂ
          (lieAlgebra.h (gl (d k.1)) ℂ (Pi.evalAddMonoidHom (fun _ => ℤ) i))) w -
        ((m : ℂ) * (θ k.1 : ℂ)) • w)
      (Sum.elim
        (fun p => (σ.atVertex k.1).act (envelopingAlgebra.ι _ ℂ (lieAlgebra.e (gl (d k.1)) ℂ p)) w)
        fun p => (σ.atVertex k.1).act (envelopingAlgebra.ι _ ℂ (lieAlgebra.f (gl (d k.1)) ℂ p)) w)
  have hy : ∀ k, χ (y k) ∈ I.map χ := by
    rintro ⟨v, i | p | p⟩
    · change χ (_ - _) ∈ _
      rw [map_sub, map_smul, he]
      exact (hw' v).1 _
    · exact (he _ _ _).symm ▸ ((hw' v).2 p).1
    · exact (he _ _ _).symm ▸ ((hw' v).2 p).2
  obtain ⟨N, hN⟩ := h.exists_pow_mul_mem_of_finite hy
  have hmul : ∀ v x, (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ x) (δ ^ N * w) =
      (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ x) (δ ^ N) * w +
        δ ^ N * (σ.atVertex v).act (envelopingAlgebra.ι _ ℂ x) w := fun v x =>
    σ.atVertex_act_ι_mul v x _ _
  refine ⟨N + n, δ ^ N * w, fun v => ⟨act_h_sub_mem fun i => ?_, fun p => ⟨?_, ?_⟩⟩, ?_⟩
  · have h1 := (hpow N v).1 (Pi.evalAddMonoidHom (fun _ => ℤ) i)
    rw [Nat.cast_zero, zero_mul, zero_smul, sub_zero] at h1
    rw [hmul, add_sub_assoc, ← mul_smul_comm, ← mul_sub]
    exact I.add_mem (I.mul_mem_right _ h1) (hN ⟨v, .inl i⟩)
  · rw [hmul]
    exact I.add_mem (I.mul_mem_right _ ((hpow N v).2 p).1) (hN ⟨v, .inr (.inl p)⟩)
  · rw [hmul]
    exact I.add_mem (I.mul_mem_right _ ((hpow N v).2 p).2) (hN ⟨v, .inr (.inr p)⟩)
  · rw [pow_add, mul_assoc, hw, map_mul, map_pow]

/-- Products with powers of an invariant. -/
theorem homogeneous_pow_mul (hδ : δ ∈ σ.semiInvariants I θ 0) (n : ℕ) {m : ℕ}
    (z : σ.semiInvariants I θ m) (w : σ.semiInvariants I θ m) (hw : w.1 = δ ^ n * z.1) :
    σ.homogeneous I θ 0 ⟨δ, hδ⟩ ^ n * σ.homogeneous I θ m z = σ.homogeneous I θ m w := by
  refine Subtype.ext ?_
  change Polynomial.monomial 0 _ ^ n * Polynomial.monomial m _ = Polynomial.monomial m _
  rw [Polynomial.monomial_zero_left, ← Polynomial.C_pow, Polynomial.C_mul_monomial, ← map_pow,
    ← map_mul, hw]

/-- **The semi-invariants of the localisation are those of the algebra with `δ` inverted.** -/
theorem invertsZero_semiInvariantMap [Finite Q.I₀] (h : InvertsElement χ δ)
    (he : ∀ w h z, χ ((σ.atVertex w).act h z) = (σ'.atVertex w).act h (χ z))
    (hI : I' = I.map χ) (hI' : I ≤ I'.comap χ) (hδ : δ ∈ σ.semiInvariants I θ 0) :
    InvertsZero (semiInvariantMap (θ := θ) he hI') (σ.homogeneous I θ 0 ⟨δ, hδ⟩) := by
  subst hI
  have hχ : χ δ ∈ σ'.semiInvariants (I.map χ) θ 0 := map_mem_semiInvariants he hI' hδ
  refine ⟨σ.homogeneous_mem I θ 0 _, ?_, fun m b hb => ?_, fun m a ha h0 => ?_⟩
  · obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 h.isUnit
    refine ⟨σ'.homogeneous _ θ 0 ⟨u, inv_mem_semiInvariants hχ hu⟩, σ'.homogeneous_mem _ θ 0 _, ?_⟩
    rw [semiInvariantMap_homogeneous, homogeneous_mul]
    refine Subtype.ext ((congrArg (Polynomial.monomial 0) ?_).trans Polynomial.monomial_zero_one)
    exact (congrArg (Ideal.Quotient.mk _) hu).trans (map_one _)
  · obtain ⟨z, rfl⟩ := exists_eq_homogeneous hb
    obtain ⟨n, w, hw, e⟩ := h.exists_semiInvariant he hδ z.2
    refine ⟨n, σ.homogeneous I θ m ⟨w, hw⟩, σ.homogeneous_mem I θ m _, ?_⟩
    rw [semiInvariantMap_homogeneous, semiInvariantMap_homogeneous]
    exact homogeneous_pow_mul hχ n z _ e.symm
  · obtain ⟨z, rfl⟩ := exists_eq_homogeneous ha
    rw [semiInvariantMap_homogeneous, homogeneous_eq_zero] at h0
    obtain ⟨n, hn⟩ := h.exists_pow_mul_mem h0
    have hz : δ ^ n * z.1 ∈ σ.semiInvariants I θ m := by
      have hz := σ.mul_semiInvariant I θ (pow_mem_semiInvariants hδ n) z.2
      rwa [zero_add] at hz
    exact ⟨n, (homogeneous_pow_mul hδ n z ⟨_, hz⟩ rfl).trans ((homogeneous_eq_zero _).2 hn)⟩

end ShortProofs.QuiverReduction

end
