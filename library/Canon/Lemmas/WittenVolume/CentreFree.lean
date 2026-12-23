/-
The quotient of a compact connected group of matrices by its centre.
-/
import Canon.Lemmas.WittenVolume.SummableDegrees

/-!
# The quotient of a compact connected group by its centre

Let `G` be a compact connected group with a faithful matrix representation.  The quotient by the
centre has a faithful matrix representation, the conjugation action on the span of the image of
`G`, and trivial centre: if `g` is central modulo the centre, conjugation by `g` moves each
element of the Lie algebra by an element orthogonal to itself.  A compact connected group of
matrices with trivial centre has semisimple Lie algebra, so the inverse squares of the degrees of
its irreducible representations are summable.

## Main results

* `WittenVolume.IsIrrepSystem.summable_inv_pow_degree_of_center_eq_bot`: summability.
* `WittenVolume.center_quotient_center_eq_bot`: the quotient has trivial centre.
* `WittenVolume.exists_monoidHom_ker_eq_center`: its faithful representation.
-/

open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace WittenVolume

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {n : Type*} [Fintype n] [DecidableEq n] {ι : G →* Matrix n n ℂ}
  (hι : Continuous ι) (hinj : Function.Injective ι)

include hι hinj in
/-- An element whose image commutes with the Lie algebra of a connected group is central. -/
theorem mem_center_of_forall_commute [PreconnectedSpace G] {g : G}
    (h : ∀ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), ι g * X = X * ι g) :
    g ∈ Subgroup.center G := by
  refine Subgroup.mem_center_iff.2 fun k => hinj ?_
  rw [map_mul, map_mul]
  refine forall_of_forall_exp hι (P := fun k => ι k * ι g = ι g * ι k) (by simp)
    (fun a b ha hb => ?_) (fun a X hX ha => ?_) k
  · rw [map_mul, Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  · rw [ha]
    exact exp_mul_eq_mul_exp (h X hX).symm

variable (hu : ∀ g, ι g ∈ unitaryGroup n ℂ)

include hι hinj hu in
/-- If the centre of a connected group is trivial, so is that of its complexified Lie algebra. -/
theorem eq_zero_of_forall_commute [PreconnectedSpace G] (hZ : Subgroup.center G = ⊥)
    {z : Matrix n n ℂ} (hz : z ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι)))
    (hc : ∀ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), z * X = X * z) : z = 0 := by
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra (G := MonoidHom.mrange ι)
    (isCompact_range hι).isClosed
  have key : ∀ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι),
      (∀ Y ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), X * Y = Y * X) → X = 0 := by
    intro X hX hXc
    have h1 : ∀ t : ℝ, exp (t • X) = 1 := fun t => by
      obtain ⟨g, hg⟩ := hX t
      have hgc : g ∈ Subgroup.center G := mem_center_of_forall_commute hι hinj fun Y hY => by
        rw [hg]
        exact exp_mul_eq_mul_exp (by rw [smul_mul_assoc, mul_smul_comm, hXc Y hY])
      rw [← hg, (hZ ▸ hgc : g ∈ (⊥ : Subgroup G)), map_one]
    exact (JonesRep.hasDerivAt_exp_smul_zero X).unique
      ((hasDerivAt_const (0 : ℝ) (1 : Matrix n n ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall h1))
  have hdec : ∀ z ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι)),
      ∃ a ∈ 𝔤, ∃ b ∈ 𝔤, a + Complex.I • b = z := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem x hx => exact ⟨x, (h𝔤 x).2 hx, 0, zero_mem _, by simp⟩
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', rfl⟩ := hy
      exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by rw [smul_add]; abel⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      refine ⟨c.re • a - c.im • b, sub_mem (𝔤.smul_mem _ ha) (𝔤.smul_mem _ hb),
        c.im • a + c.re • b, add_mem (𝔤.smul_mem _ ha) (𝔤.smul_mem _ hb), ?_⟩
      ext i j
      apply Complex.ext <;> simp <;> ring
  obtain ⟨a, ha, b, hb, rfl⟩ := hdec z hz
  have haH := conjTranspose_eq_neg hu ((h𝔤 a).1 ha)
  have hbH := conjTranspose_eq_neg hu ((h𝔤 b).1 hb)
  have hc' : ∀ Y ∈ Gauge.lieAlgebra (MonoidHom.mrange ι),
      (-a + Complex.I • b) * Y = Y * (-a + Complex.I • b) := fun Y hY => by
    have h := congrArg conjTranspose (hc Y hY)
    simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_smul, haH, hbH,
      conjTranspose_eq_neg hu hY] at h
    simpa using h.symm
  have hac : ∀ Y ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), a * Y = Y * a := fun Y hY => by
    have h := congrArg₂ (· - ·) (hc Y hY) (hc' Y hY)
    simp only [← sub_mul, ← mul_sub, add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_smul ℂ a,
      smul_mul_assoc, mul_smul_comm] at h
    exact smul_right_injective _ two_ne_zero h
  have hbc : ∀ Y ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), b * Y = Y * b := fun Y hY => by
    have h := hc Y hY
    rw [add_mul, mul_add, hac Y hY, add_right_inj, smul_mul_assoc, mul_smul_comm] at h
    exact smul_right_injective _ Complex.I_ne_zero h
  rw [key a ((h𝔤 a).1 ha) hac, key b ((h𝔤 b).1 hb) hbc, smul_zero, add_zero]

include hι hinj in
/-- **Summability.** In a complete system of irreducible representations of a connected compact
group of matrices with trivial centre the inverse `s`-th powers of the degrees are summable for
`2 ≤ s`. -/
theorem IsIrrepSystem.summable_inv_pow_degree_of_center_eq_bot [PreconnectedSpace G]
    (hZ : Subgroup.center G = ⊥) {J : Type*} {d : J → ℕ}
    {π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ} (h : IsIrrepSystem π) {s : ℕ} (hs : 2 ≤ s) :
    Summable fun j => ((d j : ℝ) ^ s)⁻¹ := by
  obtain ⟨P, Q, ι', hPQ, hQP, hι', hu, hconj⟩ := exists_conj_unitary hι
  have hinj' : Function.Injective ι' := injective_of_conj hinj hQP hconj
  obtain ⟨L, hL, hK⟩ := exists_isKilling_of_forall_commute hι' hu fun z hz hc =>
    eq_zero_of_forall_commute hι' hinj' hu hZ hz hc
  exact h.summable_inv_pow_degree_of_isKilling hι' hinj' hu hL hK hs

include hι hinj hu in
/-- An element of a connected group of unitary matrices all of whose commutators are central is
itself central. -/
theorem mem_center_of_forall_commutator_mem [PreconnectedSpace G] {g : G}
    (h : ∀ k, g * k * g⁻¹ * k⁻¹ ∈ Subgroup.center G) : g ∈ Subgroup.center G := by
  refine mem_center_of_forall_commute hι hinj fun X hX => ?_
  set c := ι g with hcdef
  set D := c * X * ι g⁻¹ - X with hD
  have hDc : ∀ k, ι k * D = D * ι k := by
    intro k
    have hd : HasDerivAt (fun t : ℝ => c * exp (t • X) * ι g⁻¹ * exp (t • -X)) D 0 := by
      have h1 := (((JonesRep.hasDerivAt_exp_smul_zero X).const_mul c).mul_const (ι g⁻¹)).mul
        (JonesRep.hasDerivAt_exp_smul_zero (-X))
      refine h1.congr_deriv ?_
      simp only [zero_smul, NormedSpace.exp_zero, mul_one]
      rw [show c * ι g⁻¹ = 1 by rw [hcdef, ← map_mul, mul_inv_cancel, map_one], one_mul,
        ← sub_eq_add_neg, hD]
    refine (hd.const_mul (ι k)).unique ((hd.mul_const (ι k)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_))
    obtain ⟨a, ha⟩ := hX t
    have hb : ι a⁻¹ = exp (t • -X) := by
      let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
      refine left_inv_eq_right_inv (a := ι a) (by rw [← map_mul, inv_mul_cancel, map_one]) ?_
      rw [ha, smul_neg, ← exp_add_of_commute (Commute.refl (t • X)).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    show ι k * (c * exp (t • X) * ι g⁻¹ * exp (t • -X)) =
      c * exp (t • X) * ι g⁻¹ * exp (t • -X) * ι k
    rw [← ha, ← hb, hcdef, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg ι (Subgroup.mem_center_iff.1 (h a) k)
  have hci : ι g⁻¹ = cᴴ := by
    refine left_inv_eq_right_inv (a := c) (by rw [hcdef, ← map_mul, inv_mul_cancel, map_one]) ?_
    exact (mem_unitaryGroup_iff).1 (hu g)
  have hcc : cᴴ * c = 1 := mem_unitaryGroup_iff'.1 (hu g)
  have hcc' : c * cᴴ = 1 := mem_unitaryGroup_iff.1 (hu g)
  have h0 : D = 0 := by
    refine trace_conjTranspose_mul_self_eq_zero_iff.1 ?_
    have hH : cᴴ * Dᴴ = Dᴴ * cᴴ := by
      simpa only [conjTranspose_mul] using (congrArg conjTranspose (hDc g)).symm
    conv_lhs => rw [show Dᴴ * D = Dᴴ * (c * X * cᴴ) - Dᴴ * X by rw [← mul_sub, ← hci, ← hD]]
    rw [trace_sub, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, hH, mul_assoc Dᴴ, hcc,
      mul_one, sub_self]
  rw [hD, sub_eq_zero, hci] at h0
  calc c * X = c * X * (cᴴ * c) := by rw [hcc, mul_one]
    _ = X * c := by rw [← mul_assoc, h0]

include hι hinj in
/-- **The quotient of a connected compact group of matrices by its centre has trivial centre.** -/
theorem center_quotient_center_eq_bot [PreconnectedSpace G] :
    Subgroup.center (G ⧸ Subgroup.center G) = ⊥ := by
  obtain ⟨P, Q, ι', hPQ, hQP, hι', hu, hconj⟩ := exists_conj_unitary hι
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  induction x using QuotientGroup.induction_on with
  | H g =>
    refine (QuotientGroup.eq_one_iff g).2
      (mem_center_of_forall_commutator_mem hι' (injective_of_conj hinj hQP hconj) hu fun k => ?_)
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv,
      ← Subgroup.mem_center_iff.1 hx k, mul_inv_cancel_right, mul_inv_cancel]

omit [CompactSpace G] in
include hι hinj in
/-- A group with a faithful matrix representation has one with kernel its centre, the action by
conjugation on the span of the image. -/
theorem exists_monoidHom_ker_eq_center :
    ∃ (k : ℕ) (ρ : G →* Matrix (Fin k) (Fin k) ℂ),
      Continuous ρ ∧ ρ.ker = Subgroup.center G := by
  let A := Submodule.span ℂ (Set.range ι)
  have hA : ∀ g, ∀ X ∈ A, ι g * X * ι g⁻¹ ∈ A := fun g X hX => by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [← map_mul, ← map_mul]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_mem ha hb
    | smul r a _ h => rw [mul_smul_comm, smul_mul_assoc]; exact A.smul_mem r h
  let T : G →* Module.End ℂ A :=
    { toFun := fun g => LinearMap.restrict
        (LinearMap.mulRight ℂ (ι g⁻¹) ∘ₗ LinearMap.mulLeft ℂ (ι g)) (hA g)
      map_one' := LinearMap.ext fun X => Subtype.ext (by simp)
      map_mul' := fun a b => LinearMap.ext fun X => Subtype.ext (by
        show ι (a * b) * X.1 * ι (a * b)⁻¹ = ι a * (ι b * X.1 * ι b⁻¹) * ι a⁻¹
        rw [_root_.mul_inv_rev, map_mul, map_mul]
        simp only [mul_assoc]) }
  let b := Module.finBasis ℂ A
  refine ⟨_, (LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp T, ?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    show Continuous fun g => LinearMap.toMatrixAlgEquiv b (T g) i j
    simp only [LinearMap.toMatrixAlgEquiv_apply]
    exact ((b.coord i).continuous_of_finiteDimensional).comp
      (((hι.mul continuous_const).mul (hι.comp continuous_inv)).subtype_mk _)
  · ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    refine ((LinearMap.toMatrixAlgEquiv b).injective.eq_iff' (map_one _)).trans ?_
    constructor
    · intro h k
      have := congrArg Subtype.val (LinearMap.congr_fun h ⟨ι k, Submodule.subset_span ⟨k, rfl⟩⟩)
      change ι g * ι k * ι g⁻¹ = ι k at this
      rw [← map_mul, ← map_mul] at this
      exact (mul_inv_eq_iff_eq_mul.1 (hinj this)).symm
    · intro h
      refine LinearMap.ext fun X => Subtype.ext ?_
      obtain ⟨X, hX⟩ := X
      show ι g * X * ι g⁻¹ = X
      induction hX using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        rw [← map_mul, ← map_mul, ← h k, mul_inv_cancel_right]
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add, add_mul, ha, hb]
      | smul r a _ h => rw [mul_smul_comm, smul_mul_assoc, h]

end WittenVolume

end
