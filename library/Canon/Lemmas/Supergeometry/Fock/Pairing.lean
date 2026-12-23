import Canon.Lemmas.Supergeometry.Fock.WedgeSpan

/-!
# Pairings of exterior algebras

A symmetric form on a vector space gives a pairing of its exterior algebra with itself.

## Main definitions

* `Fock.pairing g`: the pairing.

## Main results

* `Fock.pairing_op`: the operators of a vector are adjoint to those for the opposite form.
* `Fock.eq_zero_of_pairing`: the pairing of the exterior algebra on odd chains is perfect.
-/

open Module

noncomputable section

namespace Fock

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- The contractions with the elements of the exterior algebra, by a map `g` from vectors to
functionals. -/
def interior (g : V →ₗ[ℝ] Dual ℝ V) :
    ExteriorAlgebra ℝ V →ₐ[ℝ] Module.End ℝ (ExteriorAlgebra ℝ V) :=
  ExteriorAlgebra.lift ℝ ⟨contract ∘ₗ g, fun v => LinearMap.ext fun _ =>
    CliffordAlgebra.contractLeft_contractLeft (g v) _⟩

theorem interior_ι_mul (g : V →ₗ[ℝ] Dual ℝ V) (v : V) (w z : ExteriorAlgebra ℝ V) :
    interior g (ExteriorAlgebra.ι ℝ v * w) z = contract (g v) (interior g w z) := by
  rw [interior, map_mul, ExteriorAlgebra.lift_ι_apply]
  rfl

theorem contract_interior (g : V →ₗ[ℝ] Dual ℝ V) (f : Dual ℝ V) (w z : ExteriorAlgebra ℝ V) :
    contract f (interior g w z) =
      interior g (CliffordAlgebra.involute w) (contract f z) := by
  induction w using induction with
  | one => simp
  | smul r x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul v x hx =>
    rw [interior_ι_mul, CliffordAlgebra.contractLeft_comm, hx, map_mul, involute_ι, neg_mul,
      map_neg, LinearMap.neg_apply, interior_ι_mul]

/-- The pairing of the exterior algebra with itself. -/
def pairing (g : V →ₗ[ℝ] Dual ℝ V) : ExteriorAlgebra ℝ V →ₗ[ℝ] ExteriorAlgebra ℝ V →ₗ[ℝ] ℝ :=
  (interior g).toLinearMap.compr₂ ExteriorAlgebra.algebraMapInv.toLinearMap

variable {g : V →ₗ[ℝ] Dual ℝ V}

theorem pairing_one (z : ExteriorAlgebra ℝ V) : pairing g 1 z = ExteriorAlgebra.algebraMapInv z :=
  congrArg (fun k : Module.End ℝ (ExteriorAlgebra ℝ V) => ExteriorAlgebra.algebraMapInv (k z))
    (map_one (interior g))

theorem algebraMapInv_ι_mul (v : V) (z : ExteriorAlgebra ℝ V) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℝ v * z) = 0 := by
  rw [map_mul, ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.lift_ι_apply]
  exact zero_mul _

theorem pairing_ι_mul' (v : V) (w z : ExteriorAlgebra ℝ V) :
    pairing g (ExteriorAlgebra.ι ℝ v * w) z =
      pairing g (CliffordAlgebra.involute w) (contract (g v) z) :=
  congrArg _ ((interior_ι_mul g v w z).trans (contract_interior g (g v) w z))

theorem pairing_involute (w z : ExteriorAlgebra ℝ V) :
    pairing g (CliffordAlgebra.involute w) z = pairing g w (CliffordAlgebra.involute z) := by
  induction w using induction generalizing z with
  | one =>
    rw [map_one, pairing_one, pairing_one]
    induction z using induction with
    | one => simp
    | smul r x hx => simp [hx]
    | add x y hx hy => simp [hx, hy]
    | ι_mul v x hx => rw [algebraMapInv_ι_mul, map_mul, involute_ι, neg_mul, map_neg,
        algebraMapInv_ι_mul, neg_zero]
  | smul r x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul v x hx =>
    rw [map_mul, involute_ι, neg_mul, map_neg, LinearMap.neg_apply, pairing_ι_mul',
      CliffordAlgebra.involute_involute, pairing_ι_mul', hx, involute_contract,
      CliffordAlgebra.involute_involute, map_neg]

theorem pairing_ι_mul (v : V) (w z : ExteriorAlgebra ℝ V) :
    pairing g (ExteriorAlgebra.ι ℝ v * w) z =
      -pairing g w (contract (g v) (CliffordAlgebra.involute z)) := by
  rw [pairing_ι_mul', pairing_involute, involute_contract, map_neg]

theorem pairing_contract (hg : ∀ v w, g v w = g w v) (v : V) (w z : ExteriorAlgebra ℝ V) :
    pairing g (contract (g v) w) z =
      pairing g w (ExteriorAlgebra.ι ℝ v * CliffordAlgebra.involute z) := by
  induction w using induction generalizing z with
  | one => simp [pairing_one, algebraMapInv_ι_mul]
  | smul r x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul u x hx =>
    rw [contract_ι_mul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, pairing_ι_mul,
      hx, pairing_ι_mul, map_mul CliffordAlgebra.involute, involute_ι, involute_contract,
      CliffordAlgebra.involute_involute, neg_mul, map_neg, contract_ι_mul, hg]
    simp

/-- The operators of a vector are adjoint to those for the opposite form. -/
theorem pairing_op (hg : ∀ v w, g v w = g w v) (v : V) {c : ℝ} (hc : c * c = 1)
    (w z : ExteriorAlgebra ℝ V) : pairing g (op (v, c • g v) w) z =
      c * pairing g (CliffordAlgebra.involute w) (op (v, -c • g v) z) := by
  have h₁ : op (v, c • g v) w = ExteriorAlgebra.ι ℝ v * w - c • contract (g v) w := by
    rw [op_apply, map_smul, LinearMap.smul_apply]
  have h₂ : op (v, -c • g v) z = ExteriorAlgebra.ι ℝ v * z + c • contract (g v) z := by
    rw [op_apply, map_smul, LinearMap.smul_apply, neg_smul, sub_neg_eq_add]
  have h₃ : pairing g (CliffordAlgebra.involute w) (ExteriorAlgebra.ι ℝ v * z) =
      -pairing g w (ExteriorAlgebra.ι ℝ v * CliffordAlgebra.involute z) := by
    rw [pairing_involute, map_mul CliffordAlgebra.involute, involute_ι, neg_mul, map_neg]
  rw [h₁, h₂, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, pairing_ι_mul',
    pairing_contract hg, map_add, map_smul, smul_eq_mul, smul_eq_mul, h₃]
  linear_combination -(pairing g (CliffordAlgebra.involute w) (contract (g v) z)) * hc

theorem pairing_map {g' : V' →ₗ[ℝ] Dual ℝ V'} {f : V →ₗ[ℝ] V'}
    (hf : ∀ v w, g' (f v) (f w) = g v w) (w z : ExteriorAlgebra ℝ V) :
    pairing g' (ExteriorAlgebra.map f w) (ExteriorAlgebra.map f z) = pairing g w z := by
  induction w using induction generalizing z with
  | one =>
    rw [map_one, pairing_one, pairing_one]
    induction z using induction with
    | one => simp
    | smul r x hx => simp [hx]
    | add x y hx hy => simp [hx, hy]
    | ι_mul v x hx => rw [map_mul, ExteriorAlgebra.map_apply_ι, algebraMapInv_ι_mul,
        algebraMapInv_ι_mul]
  | smul r x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul v x hx =>
    have e : g' (f v) ∘ₗ f = g v := LinearMap.ext (hf v)
    rw [map_mul, ExteriorAlgebra.map_apply_ι, pairing_ι_mul, involute_map, ← map_contract, e, hx,
      pairing_ι_mul]

theorem pairing_one_right (w : ExteriorAlgebra ℝ V) :
    pairing g w 1 = ExteriorAlgebra.algebraMapInv w := by
  induction w using induction with
  | one => exact pairing_one 1
  | smul r x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul v x hx => rw [pairing_ι_mul, algebraMapInv_ι_mul, map_one,
      CliffordAlgebra.contractLeft_one, map_zero, neg_zero]

section Chain

variable {X : Type*} [InvolutiveNeg X]

/-- The symmetric form on chains for which the generators are orthonormal. -/
def Chain.form : Chain X →ₗ[ℝ] Dual ℝ (Chain X) :=
  lift coeff coeff_neg

theorem Chain.form_of (x : X) : form (.of x) = coeff x :=
  lift_of _ _ x

theorem Chain.form_comm (v w : Chain X) : form v w = form w v :=
  LinearMap.congr_fun (LinearMap.congr_fun (hom_ext fun x => hom_ext fun y => by
    rw [LinearMap.flip_apply, form_of, form_of, coeff_comm] : form = form.flip) v) w

theorem exists_representatives (X : Type*) [InvolutiveNeg X] [Finite X] : ∃ R : List X,
    (R.Pairwise fun x y => x ≠ y ∧ x ≠ -y) ∧ (∀ x ∈ R, x ≠ -x) ∧
      ∀ x, x = -x ∨ x ∈ R ∨ -x ∈ R := by
  have := Fintype.ofFinite X
  suffices ∀ l : List X, ∃ R : List X, (R.Pairwise fun x y => x ≠ y ∧ x ≠ -y) ∧
      (∀ x ∈ R, x ≠ -x) ∧ ∀ x ∈ l, x = -x ∨ x ∈ R ∨ -x ∈ R by
    obtain ⟨R, h, h', h''⟩ := this Finset.univ.toList
    exact ⟨R, h, h', fun x => h'' x (by simp)⟩
  intro l
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons x l ih =>
    obtain ⟨R, h, h', h''⟩ := ih
    by_cases hx : x = -x ∨ x ∈ R ∨ -x ∈ R
    · exact ⟨R, h, h', List.forall_mem_cons.2 ⟨hx, h''⟩⟩
    · rw [not_or, not_or] at hx
      refine ⟨x :: R, List.pairwise_cons.2 ⟨fun y hy => ⟨?_, ?_⟩, h⟩,
        List.forall_mem_cons.2 ⟨hx.1, h'⟩, List.forall_mem_cons.2 ⟨by simp, fun y hy => ?_⟩⟩
      · rintro rfl
        exact hx.2.1 hy
      · rintro rfl
        exact hx.2.2 (by rwa [neg_neg])
      · exact (h'' y hy).imp_right (.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))

theorem ι_mul_wedge_eq_zero {x : X} {L : List X} (h : x ∈ L) :
    ExteriorAlgebra.ι ℝ (.of x) * wedge id L = 0 := by
  induction L with
  | nil => simp at h
  | cons y L ih =>
    rw [wedge_cons, ← mul_assoc]
    rcases List.mem_cons.1 h with rfl | h
    · rw [id, ExteriorAlgebra.ι_sq_zero, zero_mul]
    · rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ) _ _), neg_mul,
        mul_assoc, ih h, mul_zero, neg_zero]

/-- An element of the exterior algebra is a number if all its contractions vanish. -/
theorem eq_smul_one_of_contract [Finite X] {w : ExteriorAlgebra ℝ (Chain X)}
    (h : ∀ x, contract (Chain.coeff x) w = 0) : w = ExteriorAlgebra.algebraMapInv w • 1 := by
  obtain ⟨R, h₁, h₂, h₃⟩ := exists_representatives X
  have key {L : List X} (h₁ : L.Pairwise fun x y => x ≠ y ∧ x ≠ -y) (h₂ : ∀ x ∈ L, x ≠ -x) :
      ∃ D : Module.End ℝ (ExteriorAlgebra ℝ (Chain X)), ∀ w : ExteriorAlgebra ℝ (Chain X),
        (∀ x, contract (Chain.coeff x) w = 0) → D (wedge id L * w) = w := by
    induction L with
    | nil => exact ⟨1, fun w _ => one_mul w⟩
    | cons x L ih =>
      rw [List.pairwise_cons] at h₁
      rw [List.forall_mem_cons] at h₂
      obtain ⟨D, hD⟩ := ih h₁.2 h₂.2
      refine ⟨D * contract (Chain.coeff x), fun w hw => ?_⟩
      have h₀ : contract (Chain.coeff x) (wedge id L) = 0 :=
        contract_wedge fun y hy => Chain.coeff_of_ne (h₁.1 y hy).1 (h₁.1 y hy).2
      rw [Module.End.mul_apply, wedge_cons, mul_assoc, contract_ι_mul, id,
        Chain.coeff_of_self h₂.1, one_smul, contract_mul, h₀, hw, zero_mul, mul_zero, add_zero,
        mul_zero, sub_zero, hD w hw]
  obtain ⟨D, hD⟩ := key h₁ h₂
  have h₄ (v : Chain X) : wedge id R * ExteriorAlgebra.ι ℝ v = 0 := by
    refine LinearMap.congr_fun (Chain.hom_ext fun x => ?_ :
      LinearMap.mulLeft ℝ (wedge id R) ∘ₗ ExteriorAlgebra.ι ℝ = 0) v
    have h₅ {x : X} (hx : x ∈ R) : wedge id R * ExteriorAlgebra.ι ℝ (.of x) = 0 :=
      (smul_eq_zero_iff_right (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))).1
        ((ι_mul_wedge (.of x) id R).symm.trans (ι_mul_wedge_eq_zero hx))
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
    rcases h₃ x with hx | hx | hx
    · rw [Chain.of_eq_zero hx, map_zero, mul_zero]
    · exact h₅ hx
    · rw [← neg_neg x, Chain.of_neg, map_neg, mul_neg, h₅ hx, neg_zero]
  have h₅ (w) : wedge id R * w = ExteriorAlgebra.algebraMapInv w • wedge id R := by
    induction w using induction with
    | one => simp
    | smul r x hx => simp [hx, mul_smul]
    | add x y hx hy => simp [hx, hy, mul_add, add_smul]
    | ι_mul v x hx => rw [← mul_assoc, h₄, zero_mul, algebraMapInv_ι_mul, zero_smul]
  have h₆ := hD 1 fun x => CliffordAlgebra.contractLeft_one ..
  rw [mul_one] at h₆
  exact (hD w h).symm.trans ((congrArg D (h₅ w)).trans ((map_smul D _ _).trans (congrArg _ h₆)))

/-- The pairing of the exterior algebra on odd chains is perfect. -/
theorem eq_zero_of_pairing [Finite X] {w : ExteriorAlgebra ℝ (Chain X)}
    (h : ∀ z, pairing Chain.form w z = 0) : w = 0 := by
  have := Fintype.ofFinite X
  suffices ∀ (L : List X) (w : ExteriorAlgebra ℝ (Chain X)), (∀ z, pairing Chain.form w z = 0) →
      (∀ x ∉ L, contract (Chain.coeff x) w = 0) → w = 0 from
    this Finset.univ.toList w h fun x hx => (hx (by simp)).elim
  intro L
  induction L with
  | nil =>
    intro w hw h
    rw [eq_smul_one_of_contract fun x => h x List.not_mem_nil, ← pairing_one_right, hw, zero_smul]
  | cons x L ih =>
    intro w hw h
    have h₀ : contract (Chain.coeff x) w = 0 := by
      refine ih _ (fun z => ?_) fun y hy => ?_
      · rw [← Chain.form_of, pairing_contract Chain.form_comm, hw]
      · by_cases e : y = x
        · rw [e, CliffordAlgebra.contractLeft_contractLeft]
        · rw [CliffordAlgebra.contractLeft_comm, h y (by simp [e, hy]), map_zero, neg_zero]
    refine ih w hw fun y hy => ?_
    by_cases e : y = x
    · rw [e, h₀]
    · exact h y (by simp [e, hy])

end Chain

end Fock

end
