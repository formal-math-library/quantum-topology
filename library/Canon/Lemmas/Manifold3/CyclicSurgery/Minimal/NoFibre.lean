/-
No vertex of the tree of a lift is fixed by all commutators.
-/
import Canon.Lemmas.CharacterVariety.Reducibility
import Canon.Lemmas.CharacterVariety.TracePolynomial
import Canon.Lemmas.Manifold3.CyclicSurgery.Minimal.LiftAction

/-!
# Commutators do not fix a vertex

For `A`, `B` of determinant one let `K` be their commutator.  The number `tr [A, K] - 2` is
`(tr K - 2) (tr K + 2 - (tr A)²)` and it is multiplied by `(tr A)²` when `A` is squared.  If all
commutator traces lie in a discrete valuation ring and `tr A` does not, repeated squaring forces
this number to vanish, so `tr K = 2`.  On a curve of characters with a commutator trace different
from `2` this is impossible at an ideal point.  Hence no vertex of the tree is fixed by a normal
subgroup with abelian quotient: the surface of an ideal point is not a fibre or semifibre.

## Main results

* `Manifold3.CyclicSurgery.exists_commutator_curveTrace_notMem`: some commutator trace has a pole
  at an ideal point.
* `Manifold3.CyclicSurgery.exists_moved_of_isCyclic_quotient`: a normal subgroup with cyclic
  quotient moves every vertex.
-/

open Matrix

namespace Manifold3.CyclicSurgery

open AlgebraicSet CharacterVariety

section Matrix

variable {R : Type*} [CommRing R]

/-- The trace of `A A B` for a matrix `A` of determinant one. -/
theorem trace_mul_mul_self (A : SpecialLinearGroup (Fin 2) R) (B : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (A.1 * A.1 * B) =
      Matrix.trace A.1 * Matrix.trace (A.1 * B) - Matrix.trace B := by
  have h := A.2
  rw [det_fin_two] at h
  simp only [trace_fin_two, mul_apply, Fin.sum_univ_two]
  linear_combination (-(B 0 0 + B 1 1)) * h

/-- The trace of `[A, [A, B]]` in terms of the traces of `A` and of `[A, B]`. -/
theorem trace_commutator_commutator_sub_two (A B : SpecialLinearGroup (Fin 2) R) :
    Matrix.trace (A * (A * B * A⁻¹ * B⁻¹) * A⁻¹ * (A * B * A⁻¹ * B⁻¹)⁻¹).1 - 2 =
      (Matrix.trace (A * B * A⁻¹ * B⁻¹).1 - 2) *
        (Matrix.trace (A * B * A⁻¹ * B⁻¹).1 + 2 - Matrix.trace A.1 ^ 2) := by
  have hB : Matrix.trace (B * A⁻¹ * B⁻¹).1 = Matrix.trace A.1 := by
    rw [SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul, ← mul_assoc,
      inv_mul_cancel, one_mul, SpecialLinearGroup.coe_inv, trace_fin_two, adjugate_fin_two,
      trace_fin_two]
    simp [add_comm]
  have hAK : Matrix.trace (A * (A * B * A⁻¹ * B⁻¹)).1 =
      Matrix.trace A.1 * (Matrix.trace (A * B * A⁻¹ * B⁻¹).1 - 1) := by
    rw [show A * (A * B * A⁻¹ * B⁻¹) = A * A * (B * A⁻¹ * B⁻¹) by group,
      show A * B * A⁻¹ * B⁻¹ = A * (B * A⁻¹ * B⁻¹) by group, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul A (B * A⁻¹ * B⁻¹),
      trace_mul_mul_self, hB]
    ring
  rw [trace_commutator_eq A (A * B * A⁻¹ * B⁻¹), hAK]
  ring

/-- Squaring `A` multiplies `tr [A, C] - 2` by the square of `tr A`. -/
theorem trace_commutator_sq_sub_two (A C : SpecialLinearGroup (Fin 2) R) :
    Matrix.trace (A * A * C * (A * A)⁻¹ * C⁻¹).1 - 2 =
      Matrix.trace A.1 ^ 2 * (Matrix.trace (A * C * A⁻¹ * C⁻¹).1 - 2) := by
  have hAA : Matrix.trace (A * A).1 = Matrix.trace A.1 ^ 2 - 2 := by
    have h := trace_mul_mul_self A 1
    rw [mul_one, mul_one, trace_one, Fintype.card_fin] at h
    rw [SpecialLinearGroup.coe_mul, h]
    push_cast
    ring
  rw [trace_commutator_eq (A * A) C, trace_commutator_eq A C, hAA, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul A C, trace_mul_mul_self]
  ring

end Matrix

variable {G Γ : Type*} [Group G] [Group Γ]

/-- If all commutator traces of a representation lie in a discrete valuation ring, an element
whose trace does not lie there has commutator trace `2` with every element. -/
theorem trace_commutator_eq_two_of_notMem {K : Type*} [Field K] (O : ValuationSubring K)
    [IsDiscreteValuationRing O] (ρ : G →* SpecialLinearGroup (Fin 2) K)
    (hint : ∀ g h : G, Matrix.trace (ρ (g * h * g⁻¹ * h⁻¹)).1 ∈ O) (a b : G)
    (ha : Matrix.trace (ρ a).1 ∉ O) : Matrix.trace (ρ (a * b * a⁻¹ * b⁻¹)).1 = 2 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  set c := a * b * a⁻¹ * b⁻¹ with hc
  let s : G → O := fun g => ⟨Matrix.trace (ρ (g * c * g⁻¹ * c⁻¹)).1 - 2,
    sub_mem (hint g c) (ofNat_mem O 2)⟩
  have hdvd : ∀ (n : ℕ) (g : G), Matrix.trace (ρ g).1 ∉ O → ϖ ^ n ∣ s g := by
    intro n
    induction n with
    | zero => exact fun g _ => by simp
    | succ n ih =>
      intro g hg
      set x := Matrix.trace (ρ g).1 with hx
      have hx0 : x ≠ 0 := fun h => hg (h ▸ O.zero_mem)
      have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hg
      have hgg : Matrix.trace (ρ (g * g)).1 ∉ O := by
        intro h
        apply hg
        have e : Matrix.trace (ρ (g * g)).1 = x * x - 2 := by
          rw [map_mul, SpecialLinearGroup.coe_mul]
          have := trace_mul_mul_self (ρ g) 1
          rw [mul_one, mul_one, trace_one, Fintype.card_fin] at this
          rw [this]
          norm_num [hx]
        have hxx : x * x ∈ O := by
          rw [show x * x = Matrix.trace (ρ (g * g)).1 + 2 by rw [e]; ring]
          exact add_mem h (ofNat_mem O 2)
        rw [show x = x * x * x⁻¹ by field_simp]
        exact O.mul_mem _ _ hxx hinv
      have hdiv : ϖ ∣ (⟨x⁻¹, hinv⟩ : O) := by
        rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq]
        intro hu
        obtain ⟨u, hu⟩ := hu
        apply hg
        have h1 : ((u : O) : K) * ((u⁻¹ : Oˣ) : O) = 1 := congrArg Subtype.val u.mul_inv
        rw [congrArg Subtype.val hu] at h1
        have h2 : x = (((u⁻¹ : Oˣ) : O) : K) := by
          calc x = x * (x⁻¹ * (((u⁻¹ : Oˣ) : O) : K)) := by rw [h1, mul_one]
            _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
        rw [h2]
        exact SetLike.coe_mem _
      have hs : s g = ⟨x⁻¹, hinv⟩ * ⟨x⁻¹, hinv⟩ * s (g * g) := by
        apply Subtype.ext
        simp only [s, MulMemClass.coe_mul, map_mul, map_inv]
        rw [trace_commutator_sq_sub_two (ρ g) (ρ c), ← hx]
        field_simp
      rw [hs, pow_succ']
      exact mul_dvd_mul (dvd_mul_of_dvd_left hdiv _) (ih _ hgg)
  have hzero : s a = 0 := by
    by_contra hne
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hϖ
    have := hdvd (n + 1) a ha
    rw [hu, Units.dvd_mul_left] at this
    exact absurd ((pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).1 this) (by omega)
  have h0 : Matrix.trace (ρ (a * c * a⁻¹ * c⁻¹)).1 - 2 = 0 := congrArg Subtype.val hzero
  have ht := hint a b
  rw [← hc] at ht
  simp only [hc, map_mul, map_inv] at h0 ht ⊢
  rw [trace_commutator_commutator_sub_two] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    apply ha
    set x := Matrix.trace (ρ a).1
    have hxx : x * x ∈ O := by
      rw [show x * x = _ from (sq x).symm.trans (sub_eq_zero.1 h).symm]
      exact add_mem ht (ofNat_mem O 2)
    have hx0 : x ≠ 0 := fun h => ha (h ▸ O.zero_mem)
    rw [show x = x * x * x⁻¹ by field_simp]
    exact O.mul_mem _ _ hxx ((O.mem_or_inv_mem x).resolve_left ha)

variable {C : Curve (characterCoordinateRing G)} {x : Place ℂ C.functionField}
  {D : Curve (coordinateRing G)} {y : Place ℂ D.functionField}

/-- Two trace functions different from constants on a curve differ from them at a common
character. -/
theorem exists_character_ne {a c : G} {z w : ℂ}
    (ha : curveTrace C a ≠ algebraMap ℂ C.functionField z)
    (hc : curveTrace C c ≠ algebraMap ℂ C.functionField w) :
    ∃ ρ : G →* SpecialLinearGroup (Fin 2) ℂ, characterMapB ρ ∈ C.carrier ∧
      Matrix.trace (ρ a).1 ≠ z ∧ Matrix.trace (ρ c).1 ≠ w := by
  let f : G → characterCoordinateRing G := fun g =>
    ⟨traceFunction g, Algebra.subset_adjoin (Set.mem_range_self g)⟩
  let F := (f a - algebraMap ℂ _ z) * (f c - algebraMap ℂ _ w)
  have hF : algebraMap (characterCoordinateRing G) C.functionField F ≠
      algebraMap ℂ C.functionField 0 := by
    rw [map_mul, map_sub, map_sub, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, map_zero]
    exact mul_ne_zero (sub_ne_zero.2 ha) (sub_ne_zero.2 hc)
  rw [ne_eq, Curve.algebraMap_functionField_eq_const_iff] at hF
  push Not at hF
  obtain ⟨⟨_, ρ, rfl⟩, hmem, hne⟩ := hF
  refine ⟨ρ, hmem, fun h => hne ?_, fun h => hne ?_⟩
  · exact mul_eq_zero_of_left (sub_eq_zero.2 h) _
  · exact mul_eq_zero_of_right _ (sub_eq_zero.2 h)

/-- **A commutator with a pole.** At a point of a lift of an ideal point of a curve of
characters with a commutator trace different from `2`, some commutator trace has a pole. -/
theorem exists_commutator_curveTrace_notMem (h : IsLift D y C x)
    (hirr : ∃ g h : G, curveTrace C (g * h * g⁻¹ * h⁻¹) ≠ 2) :
    ∃ g h : G, curveTrace C (g * h * g⁻¹ * h⁻¹) ∉ x.ring := by
  by_contra! hall
  obtain ⟨g, k, hgk⟩ := hirr
  obtain ⟨a, ha⟩ := exists_curveTrace_notMem h.1
  have hpole : Matrix.trace (curveTautologicalRep D a).1 ∉ y.ring := fun he =>
    ha ((trace_mem_iff h a).1 he)
  have htwo : ∀ b, curveTrace C (a * b * a⁻¹ * b⁻¹) = 2 := by
    intro b
    obtain ⟨-, -, hcl, -⟩ := id h
    set φ : C.functionField →+* D.functionField := functionFieldMap (n := 2) D C hcl with hφdef
    apply φ.injective
    rw [map_ofNat, map_curveTrace D C hcl φ hφdef]
    exact trace_commutator_eq_two_of_notMem y.ring (curveTautologicalRep D)
      (fun g h' => (trace_mem_iff h _).2 (hall g h')) a b hpole
  have hne : ∀ z : ℂ, curveTrace C a ≠ algebraMap ℂ C.functionField z := fun z he =>
    ha (he ▸ x.algebraMap_mem z)
  have haa : curveTrace C (a * a) ≠ algebraMap ℂ C.functionField 2 := by
    intro he
    have hpow : curveTrace C (a * a) = curveTrace C a ^ 2 - algebraMap ℂ C.functionField 2 := by
      rw [curveTrace, curveTrace, ← map_pow, IsScalarTower.algebraMap_apply ℂ
        (characterCoordinateRing G) C.functionField, ← map_sub]
      congr 1
      refine Subtype.ext (funext fun χ => ?_)
      obtain ⟨_, ρ, rfl⟩ := χ
      have e := trace_mul_mul_self (ρ a) 1
      rw [mul_one, mul_one, trace_one, Fintype.card_fin, ← SpecialLinearGroup.coe_mul,
        ← map_mul] at e
      change Matrix.trace (ρ (a * a)).1 = Matrix.trace (ρ a).1 ^ 2 - 2
      rw [e]
      norm_num [sq]
    rw [hpow, sub_eq_iff_eq_add, ← map_add] at he
    apply ha
    have hx0 : curveTrace C a ≠ 0 := fun h0 => ha (h0 ▸ x.ring.zero_mem)
    rw [show curveTrace C a = curveTrace C a ^ 2 * (curveTrace C a)⁻¹ by field_simp, he]
    exact x.ring.mul_mem _ _ (x.algebraMap_mem _) ((x.ring.mem_or_inv_mem _).resolve_left ha)
  obtain ⟨ρ, hρC, hρa, hρgk⟩ := exists_character_ne haa
    (c := g * k * g⁻¹ * k⁻¹) (w := 2) (fun he => hgk (by rw [he, map_ofNat]))
  have hscal : ∀ c : ℂ, (ρ a).1 ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro c hc
    apply hρa
    have hdet := (ρ a).2
    rw [hc, det_smul, det_one, Fintype.card_fin, mul_one] at hdet
    rw [map_mul, SpecialLinearGroup.coe_mul, hc]
    simp only [trace_fin_two, mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    simp
    linear_combination 2 * hdet
  obtain ⟨v, w, hv, hw, hvw⟩ := exists_forall_eigenvector_eq_smul (ρ a) hscal
  apply hρgk
  have hcover : ((⊤ : Subgroup G) : Set G) ⊆
      (Subgroup.comap ρ (lineStabilizer v hv) : Set G) ∪
        (Subgroup.comap ρ (lineStabilizer w hw) : Set G) := by
    intro b _
    have hb : Matrix.trace (ρ a * ρ b * (ρ a)⁻¹ * (ρ b)⁻¹).1 = 2 := by
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
      have h1 : curveTrace C (a * b * a⁻¹ * b⁻¹) = algebraMap ℂ C.functionField 2 := by
        rw [htwo b, map_ofNat]
      exact ((Curve.algebraMap_functionField_eq_const_iff C _ _).1 h1) (characterMapB ρ) hρC
    obtain ⟨t, ht, hAt, ν, hbt⟩ := exists_common_eigenvector_of_trace_commutator_eq_two _ _ hb
    have hstab : ∀ {u : Fin 2 → ℂ} (hu : u ≠ 0), (∃ c : ℂ, t = c • u) →
        b ∈ Subgroup.comap ρ (lineStabilizer u hu) := by
      rintro u hu ⟨c, rfl⟩
      have hc : c ≠ 0 := by
        rintro rfl
        exact ht (zero_smul _ _)
      refine ⟨ν, ?_⟩
      rw [Matrix.mulVec_smul, smul_comm] at hbt
      exact smul_right_injective _ hc hbt
    rcases hvw t hAt with hc | hc
    · exact Or.inl (hstab hv hc)
    · exact Or.inr (hstab hw hc)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  rcases SubgroupClass.subset_union.1 hcover with h1 | h1
  · obtain ⟨μ, hμ⟩ := h1 (Subgroup.mem_top g)
    obtain ⟨ν, hν⟩ := h1 (Subgroup.mem_top k)
    exact trace_commutator_eq_two_of_mulVec_eq hv hμ hν
  · obtain ⟨μ, hμ⟩ := h1 (Subgroup.mem_top g)
    obtain ⟨ν, hν⟩ := h1 (Subgroup.mem_top k)
    exact trace_commutator_eq_two_of_mulVec_eq hw hμ hν

/-- **Not a fibre.** In the action at a lift of an ideal point, a normal subgroup with cyclic
quotient has no fixed vertex, if some commutator trace is not the constant `2` on the curve. -/
theorem exists_moved_of_isCyclic_quotient (h : IsLift D y C x)
    (hirr : ∃ g h : G, curveTrace C (g * h * g⁻¹ * h⁻¹) ≠ 2) (π : G →* Γ)
    (act : Γ →* Equiv.Perm (BruhatTitsB.Vertex y.ring D.functionField))
    (hact : ∀ g v, act (π g) v = curveTautologicalRep D g • v)
    (N : Subgroup Γ) [N.Normal] [IsCyclic (Γ ⧸ N)]
    (u : BruhatTitsB.Vertex y.ring D.functionField) : ∃ n ∈ N, act n u ≠ u := by
  obtain ⟨g, k, hgk⟩ := exists_commutator_curveTrace_notMem h hirr
  refine ⟨π (g * k * g⁻¹ * k⁻¹), ?_, fun he => hgk ?_⟩
  · rw [← QuotientGroup.eq_one_iff, map_mul, map_mul, map_mul, map_inv, map_inv,
      QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_inv]
    have := IsCyclic.isMulCommutative (α := Γ ⧸ N)
    rw [this.is_comm.comm ((π g : Γ ⧸ N)) (π k), mul_inv_cancel_right, mul_inv_cancel]
  · rw [hact] at he
    refine (trace_mem_iff h _).1 ?_
    exact BruhatTitsB.mem_of_mem_range_algebraMap _
      ((BruhatTitsB.Vertex.exists_smul_eq_iff _).1 ⟨u, he⟩)

end Manifold3.CyclicSurgery
