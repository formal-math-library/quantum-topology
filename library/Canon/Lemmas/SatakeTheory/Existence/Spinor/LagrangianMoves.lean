import Canon.Lemmas.SatakeTheory.Existence.Spinor.VacuumCharacter
import Canon.Lemmas.SatakeTheory.Existence.Spinor.VectorGroup

/-!
# Lagrangian submodules moved by products of vectors

Two Lagrangian submodules that share the deep part of a dual system differ by vectors of finite
rank.  Where a minor of their position is invertible, a product of vectors of invertible length
moves the first to the second: some partners are exchanged by reflections, and what remains is the
graph of a skew matrix, which is a product of transvections.

## Main definitions

* `SatakeTheory.vectorMoves Q`: the maps by which products of vectors of invertible length act.

## Main results

* `SatakeTheory.IsLagrangian.mem_of_forall_polar`: a Lagrangian submodule is its own orthogonal.
* `SatakeTheory.exists_mem_vectorGroup_of_isUnit_det`: the product that moves one to the other.
-/

open CliffordAlgebra QuadraticMap

namespace SatakeTheory

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (Q : QuadraticForm R V)

/-- The linear maps by which the products of vectors of invertible length move the vectors. -/
def vectorMoves : Subgroup (V ≃ₗ[R] V) where
  carrier := {ρ | ∃ c ∈ vectorGroup Q, ∃ ν ε, IsSpinor Q ρ ν ε c}
  mul_mem' := by
    rintro ρ ρ' ⟨c, hc, ν, ε, h⟩ ⟨c', hc', ν', ε', h'⟩
    exact ⟨c * c', mul_mem hc hc', _, _, h.mul h'⟩
  one_mem' := ⟨1, one_mem _, _, _, .one⟩
  inv_mem' := by
    rintro ρ ⟨c, hc, ν, ε, h⟩
    exact ⟨c⁻¹, inv_mem hc, _, _, h.inv⟩

variable {Q}

theorem exists_reflection_mem_vectorMoves {v : V} {u : Rˣ} (hu : Q v = u) :
    ∃ ρ ∈ vectorMoves Q, ∀ w, ρ w = w - (↑u⁻¹ * polar Q v w) • v := by
  obtain ⟨ρ, c, h, hc, hρ⟩ := exists_isSpinor_reflection hu
  exact ⟨ρ, ⟨c, Subgroup.subset_closure ⟨v, hu ▸ u.isUnit, hc⟩, _, _, h⟩, hρ⟩

/-- The transvection of two orthogonal isotropic vectors is a product of four reflections, where
some vector of invertible length is orthogonal to both. -/
theorem exists_transvection_mem_vectorMoves {w x y : V} (hw : IsUnit (Q w)) (hx : Q x = 0)
    (hy : Q y = 0) (hxy : polar Q x y = 0) (hwx : polar Q w x = 0) (hwy : polar Q w y = 0) :
    ∃ ρ ∈ vectorMoves Q, ∀ v, ρ v = v + (polar Q y v • x - polar Q x v • y) := by
  obtain ⟨u, hu⟩ := hw
  have hlen (a b : R) : Q (w + (a • x + b • y)) = u := by
    rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul,
      QuadraticMap.map_smul, hx, hy, hu, polar_add_right, polar_smul_right, polar_smul_right,
      polar_smul_right, polar_smul_left, hwx, hwy, hxy]
    simp
  have hpol (a b : R) (v : V) : polar Q (w + (a • x + b • y)) v =
      polar Q w v + (a * polar Q x v + b * polar Q y v) := by
    rw [polar_add_left, polar_add_left, polar_smul_left, polar_smul_left, smul_eq_mul, smul_eq_mul]
  obtain ⟨ρ₁, h₁, h₁'⟩ := exists_reflection_mem_vectorMoves (hlen u 0)
  obtain ⟨ρ₂, h₂, h₂'⟩ := exists_reflection_mem_vectorMoves (hlen 0 1)
  obtain ⟨ρ₃, h₃, h₃'⟩ := exists_reflection_mem_vectorMoves (hlen (-u) 1)
  obtain ⟨ρ₄, h₄, h₄'⟩ := exists_reflection_mem_vectorMoves (hlen 0 0)
  refine ⟨ρ₁ * ρ₂ * ρ₃ * ρ₄, mul_mem (mul_mem (mul_mem h₁ h₂) h₃) h₄, fun v => ?_⟩
  change ρ₁ (ρ₂ (ρ₃ (ρ₄ v))) = _
  simp only [h₁', h₂', h₃', h₄', hpol, polar_sub_right, polar_smul_right, polar_add_right,
    polar_self, hu, hx, hy, hxy, hwx, hwy, polar_comm Q y x, polar_comm Q x w, polar_comm Q y w,
    smul_eq_mul, smul_zero, two_nsmul]
  have huu : (u : R) * ↑u⁻¹ = 1 := u.mul_inv
  match_scalars <;> grind

theorem polar_sum_smul_right {n : ℕ} (v : V) (a : Fin n → R) (x : Fin n → V) :
    polar Q v (∑ i, a i • x i) = ∑ i, a i * polar Q v (x i) :=
  (map_sum (polarBilin Q v) _ _).trans (Finset.sum_congr rfl fun _ _ => polar_smul_right Q _ _ _)

/-- The product of the transvections that a matrix gives on isotropic vectors orthogonal to each
other. -/
theorem exists_mem_vectorMoves_sum {w : V} (hw : IsUnit (Q w)) {n : ℕ} {x : Fin n → V}
    (hx : ∀ i, Q (x i) = 0) (hxx : ∀ i j, polar Q (x i) (x j) = 0)
    (hwx : ∀ i, polar Q w (x i) = 0) (t : Matrix (Fin n) (Fin n) R) :
    ∃ ρ ∈ vectorMoves Q, ∀ v, ρ v =
      v + ∑ i, ∑ j, t i j • (polar Q (x j) v • x i - polar Q (x i) v • x j) := by
  classical
  suffices ∀ S : Finset (Fin n × Fin n), ∃ ρ ∈ vectorMoves Q, ∀ v, ρ v =
      v + ∑ s ∈ S, t s.1 s.2 • (polar Q (x s.2) v • x s.1 - polar Q (x s.1) v • x s.2) by
    simpa only [← Finset.univ_product_univ, Finset.sum_product] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun v => by simp⟩
  | insert s S hs ih =>
    obtain ⟨ρ, hρ, hρ'⟩ := ih
    obtain ⟨σ, hσ, hσ'⟩ := exists_transvection_mem_vectorMoves hw (x := t s.1 s.2 • x s.1)
      (y := x s.2) (by rw [QuadraticMap.map_smul, hx, smul_zero]) (hx _)
      (by rw [polar_smul_left, hxx, smul_zero]) (by rw [polar_smul_right, hwx, smul_zero]) (hwx _)
    refine ⟨σ * ρ, mul_mem hσ hρ, fun v => ?_⟩
    have hv (i : Fin n) : polar Q (x i) (ρ v) = polar Q (x i) v := by
      rw [hρ', polar_add_right, add_eq_left]
      change polarBilin Q (x i) _ = 0
      simp [hxx]
    change σ (ρ v) = _
    rw [hσ', polar_smul_left, hv, hv, hρ', Finset.sum_insert hs]
    module

variable {L : Submodule R V}

/-- Reflections exchange vectors of a dual system with their partners, up to sign. -/
theorem IsDualSystem.exists_mem_vectorMoves (hL : ∀ x ∈ L, Q x = 0) {n : ℕ} {e f : Fin n → V}
    (h : IsDualSystem Q L e f) (J : Finset (Fin n)) :
    ∃ ρ ∈ vectorMoves Q, (∀ v ∈ deepPart Q L f, ρ v = v) ∧
      ∀ i, ρ (e i) = if i ∈ J then -f i else e i := by
  classical
  have hee (i j : Fin n) : polar Q (e i) (e j) = 0 :=
    polar_eq_zero_of_isotropic hL (h.mem i) (h.mem j)
  induction J using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun v _ => rfl, fun i => by simp⟩
  | insert j J hj ih =>
    obtain ⟨ρ, hρ, hD, he⟩ := ih
    obtain ⟨σ, hσ, hσ'⟩ := exists_reflection_mem_vectorMoves (Q := Q) (v := e j + f j) (u := 1)
      (by rw [QuadraticMap.map_add Q, hL _ (h.mem j), h.isotropic, h.polar_eq, if_pos rfl]; simp)
    refine ⟨σ * ρ, mul_mem hσ hρ, fun v hv => ?_, fun i => ?_⟩
    · change σ (ρ v) = v
      rw [hD v hv, hσ', polar_comm, polar_add_right, hv.2,
        polar_eq_zero_of_isotropic hL hv.1 (h.mem j)]
      simp
    · change σ (ρ (e i)) = _
      rw [he, hσ', polar_add_left]
      by_cases hij : i = j
      · subst hij
        simp [hj, hee, polar_comm Q (f i), h.polar_eq]
      · by_cases hi : i ∈ J
        · simp [hi, hij, polar_neg_right, h.polar_eq, h.polar_eq_zero, Ne.symm hij]
        · simp [hi, hij, polar_comm Q (f j), h.polar_eq, hee]

/-- A vector orthogonal to a Lagrangian submodule modulo an ideal lies in it modulo the ideal. -/
theorem IsLagrangian.exists_sub_mem (h : IsLagrangian Q L) {p : Ideal R} {v : V}
    (hv : ∀ l ∈ L, polar Q l v ∈ p) : ∃ l ∈ L, v - l ∈ p • (⊤ : Submodule R V) := by
  obtain ⟨n, e, f, hef, hf⟩ := h.exists_isDualSystem {v}
  obtain ⟨l, hl, y, hy, rfl⟩ := Submodule.mem_sup.1 (hf v (Finset.mem_singleton_self v))
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hy
  refine ⟨l, hl, ?_⟩
  rw [add_sub_cancel_left]
  refine sum_mem fun i _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
  have := hv (e i) (hef.mem i)
  rw [polar_add_right, polar_eq_zero_of_isotropic h.isotropic (hef.mem i) hl, zero_add,
    polar_sum_smul_right] at this
  simpa [hef.polar_eq] using this

/-- A Lagrangian submodule is its own orthogonal. -/
theorem IsLagrangian.mem_of_forall_polar (h : IsLagrangian Q L) {v : V}
    (hv : ∀ l ∈ L, polar Q l v = 0) : v ∈ L := by
  obtain ⟨l, hl, hvl⟩ := h.exists_sub_mem (p := ⊥) hv
  rw [Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at hvl
  rwa [hvl]

/-- **One Lagrangian submodule is moved to another** by a product of vectors of invertible length,
where a minor of their position is invertible. -/
theorem exists_mem_vectorGroup_of_isUnit_det [Invertible (2 : R)] {L₀ L₁ : Submodule R V}
    (h₀ : IsLagrangian Q L₀) (h₁ : ∀ x ∈ L₁, Q x = 0) {n : ℕ} {e f : Fin n → V}
    (h : IsDualSystem Q L₀ e f) (hD : deepPart Q L₀ f ≤ L₁)
    (haux : ∃ w, IsUnit (Q w) ∧ ∀ i, polar Q w (e i) = 0 ∧ polar Q w (f i) = 0)
    (J : Finset (Fin n)) {l : Fin n → V} (hl : ∀ a, l a ∈ L₁)
    (hdet : IsUnit (Matrix.of fun a i => polar Q (l a) (if i ∈ J then e i else f i)).det) :
    ∃ c ∈ vectorGroup Q, ∃ ρ ν ε, IsSpinor Q ρ ν ε c ∧ L₀.map (ρ : V →ₗ[R] V) = L₁ := by
  classical
  obtain ⟨w, hw, hw'⟩ := haux
  have hee (i j : Fin n) : polar Q (e i) (e j) = 0 :=
    polar_eq_zero_of_isotropic h₀.isotropic (h.mem i) (h.mem j)
  have hfe (i j : Fin n) : polar Q (f i) (e j) = if j = i then 1 else 0 := by
    rw [polar_comm, h.polar_eq]
  -- the two halves of the dual system, after the exchange
  let x (i : Fin n) : V := if i ∈ J then e i else f i
  let y (i : Fin n) : V := if i ∈ J then f i else e i
  have hx (i : Fin n) : Q (x i) = 0 := by
    grind [h.isotropic i, h₀.isotropic _ (h.mem i)]
  have hxx (i j : Fin n) : polar Q (x i) (x j) = 0 := by
    grind [h.polar_eq_zero, h.polar_eq]
  have hyy (i j : Fin n) : polar Q (y i) (y j) = 0 := by
    grind [h.polar_eq_zero, h.polar_eq]
  have hxy (i j : Fin n) : polar Q (x i) (y j) = if i = j then 1 else 0 := by
    grind [h.polar_eq_zero, h.polar_eq]
  have hdx {d : V} (hd : d ∈ deepPart Q L₀ f) (i : Fin n) : polar Q d (x i) = 0 := by
    grind [hd.2 i, polar_eq_zero_of_isotropic h₀.isotropic hd.1 (h.mem i)]
  have hdy {d : V} (hd : d ∈ deepPart Q L₀ f) (i : Fin n) : polar Q d (y i) = 0 := by
    grind [hd.2 i, polar_eq_zero_of_isotropic h₀.isotropic hd.1 (h.mem i)]
  have hspan {z : V} (hz : z ∈ L₀) : ∃ d ∈ deepPart Q L₀ f, ∃ a : Fin n → R,
      z = d + ∑ i, a i • e i :=
    ⟨_, h.sub_sum_mem_deepPart hz, _, (sub_add_cancel _ _).symm⟩
  -- vectors of the second submodule dual to the first half
  obtain ⟨m, hm, hmx⟩ : ∃ m : Fin n → V, (∀ i, m i ∈ L₁) ∧
      ∀ i j, polar Q (x j) (m i) = if i = j then 1 else 0 := by
    let M : Matrix (Fin n) (Fin n) R := Matrix.of fun a i => polar Q (l a) (x i)
    refine ⟨fun i => ∑ a, M⁻¹ i a • l a, fun i => sum_mem fun a _ => L₁.smul_mem _ (hl a),
      fun i j => ?_⟩
    rw [polar_sum_smul_right, ← Matrix.one_apply, ← Matrix.nonsing_inv_mul M hdet, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => congrArg _ (polar_comm _ _ _)
  -- their parts in the span of the dual system
  let y' (i : Fin n) : V := y i + ∑ j, polar Q (m i) (y j) • x j
  have hxy' (i j : Fin n) : polar Q (x i) (y' j) = if i = j then 1 else 0 := by
    simp [y', polar_add_right, polar_sum_smul_right, hxx, hxy]
  have hyy' (i j : Fin n) : polar Q (y i) (y' j) = polar Q (m j) (y i) := by
    simp [y', polar_add_right, polar_sum_smul_right, hyy, polar_comm Q (y i) (x _), hxy]
  have hy' (i : Fin n) : y' i ∈ L₁ := by
    have hxm (j : Fin n) : polar Q (x j) (m i - y' i) = 0 := by
      rw [polar_sub_right, hxy', hmx, sub_eq_zero]
      exact if_congr eq_comm rfl rfl
    have hym (j : Fin n) : polar Q (y j) (m i - y' i) = 0 := by
      rw [polar_sub_right, hyy', polar_comm, sub_self]
    have he (j : Fin n) : polar Q (e j) (m i - y' i) = 0 := by
      grind
    have hf (j : Fin n) : polar Q (f j) (m i - y' i) = 0 := by
      grind
    suffices m i - y' i ∈ L₁ by simpa using sub_mem (hm i) this
    refine hD ⟨h₀.mem_of_forall_polar fun z hz => ?_, fun j => by rw [polar_comm, hf]⟩
    obtain ⟨d, hd, a, rfl⟩ := hspan hz
    have hdm : polar Q d (m i) = 0 := polar_eq_zero_of_isotropic h₁ (hD hd) (hm i)
    have hdy' : polar Q d (y' i) = 0 := by
      simp [y', polar_add_right, polar_sum_smul_right, hdx hd, hdy hd]
    rw [polar_add_left, polar_sub_right, hdm, hdy', polar_comm, polar_sum_smul_right]
    simp [polar_comm Q (m i - _), he]
  -- the matrix of the second submodule is skew
  have hskew (i j : Fin n) : polar Q (m i) (y j) + polar Q (m j) (y i) = 0 := by
    have h' := polar_eq_zero_of_isotropic h₁ (hy' i) (hy' j)
    rw [polar_add_left, hyy', polar_comm Q (∑ j, _), polar_sum_smul_right] at h'
    simpa [polar_comm Q (y' j), hxy', add_comm] using h'
  obtain ⟨ρ, hρ, hρD, hρe⟩ := h.exists_mem_vectorMoves h₀.isotropic J
  obtain ⟨σ, hσ, hσ'⟩ := exists_mem_vectorMoves_sum hw hx hxx (fun i => by grind)
    (Matrix.of fun i j => ⅟(2 : R) * polar Q (m j) (y i))
  have hσy (i : Fin n) : σ (y i) = y' i := by
    simp only [hσ', hxy, y', Matrix.of_apply, smul_sub, ite_smul, one_smul, zero_smul, smul_ite,
      smul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [← sub_smul, ← mul_sub, sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left (hskew i j),
      ← two_mul, invOf_mul_cancel_left']
  have hσD {d : V} (hd : d ∈ deepPart Q L₀ f) : σ d = d := by
    simp [hσ', polar_comm Q (x _), hdx hd]
  obtain ⟨c, hc, ν, ε, hcρ⟩ := mul_mem hσ hρ
  have hle {z : V} (hz : z ∈ L₀) : (σ * ρ) z ∈ L₁ := by
    change σ (ρ z) ∈ L₁
    obtain ⟨d, hd, a, rfl⟩ := hspan hz
    rw [map_add, map_add, hρD d hd, hσD hd, map_sum, map_sum]
    refine add_mem (hD hd) (sum_mem fun i _ => ?_)
    rw [map_smul, map_smul, hρe]
    refine L₁.smul_mem _ ?_
    have := hσy i ▸ hy' i
    by_cases hi : i ∈ J <;> simpa [y, hi] using this
  refine ⟨c, hc, _, ν, ε, hcρ, le_antisymm ?_ fun v hv => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hle hz
  · refine ⟨(σ * ρ).symm v, h₀.mem_of_forall_polar fun z hz => ?_, (σ * ρ).apply_symm_apply v⟩
    rw [← hcρ.polar_eq, LinearEquiv.apply_symm_apply]
    exact polar_eq_zero_of_isotropic h₁ (hle hz) hv

end SatakeTheory
