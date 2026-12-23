/-
The images of circles and chains under isomorphisms of vertical groups.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Shape
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.CircleMatching

/-!
# Circles and pairs under isomorphisms

An isomorphism of vertical groups permutes the reflections up to conjugation.  It keeps mirrors
and chains apart, different pairs go to different pairs, and a circle without a chain has a
matrix.

## Main results

* `LowDimensionalTopology.Fibred.full_eq_of_iff`: mirrors go to mirrors.
* `LowDimensionalTopology.Fibred.pair_inj`: different pairs go to different pairs.
* `LowDimensionalTopology.Fibred.ActsOnCircle.exists_units`: the matrix at a circle without a chain.

This file contains lemmas and auxiliary definitions only.
-/

open LowDimensionalTopology.SeifertBordered LowDimensionalTopology.GraphSystems DihedralGroup

namespace LowDimensionalTopology.Fibred

variable {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ} {full : Fin n → Bool} {full' : Fin n' → Bool} {len : Fin n → ℕ}
  {len' : Fin n' → ℕ}

/-- A mirror carries no chain. -/
theorem not_chained_of_full {j : Fin n} (h : full j = true) : ¬ Chained full len j :=
  fun hc => by simpa [h] using hc.1

/-- **Mirrors go to mirrors.** -/
theorem full_eq_of_iff (hX : IsVerticalShape ε g α β full len)
    (hX' : IsVerticalShape ε' g' α' β' full' len')
    (φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β') {p : Σ j, Fin (len j)}
    {q : Σ j, Fin (len' j)} {z : BorderedGroup ε' g' n' α' β'}
    (h : ∀ x, x ∈ reflectionSubgroup ε g α β full len p ↔
      z⁻¹ * φ x * z ∈ reflectionSubgroup ε' g' α' β' full' len' q) :
    full' q.1 = full p.1 := by
  cases hp : full p.1 <;> cases hq : full' q.1
  · rfl
  · simp only [reflectionSubgroup, hp, hq, Bool.false_eq_true, if_false, if_true] at h
    have hmem : ∀ w ∈ peripheralSubgroup q.1, ∃ m : ℤ,
        z⁻¹ * φ fibre ^ m * z = (w : BorderedGroup ε' g' n' α' β') := fun w hw => by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 ((h (φ.symm (z * w * z⁻¹))).2 (by
        rw [φ.apply_symm_apply, show z⁻¹ * (z * w * z⁻¹) * z = w by group]; exact hw))
      refine ⟨m, ?_⟩
      rw [← map_zpow, hm, φ.apply_symm_apply]
      group
    obtain ⟨a, ha⟩ := hmem _ (periph_mem_peripheralSubgroup q.1)
    obtain ⟨b, hb⟩ := hmem fibre (Subgroup.subset_closure (Or.inr rfl))
    have e : (periph q.1 : BorderedGroup ε' g' n' α' β') ^ b * fibre ^ (-a) = 1 := by
      have hc : ∀ c : ℤ, z⁻¹ * φ fibre ^ c * z = (z⁻¹ * φ fibre * z⁻¹⁻¹) ^ c := fun c => by
        rw [conj_zpow, inv_inv]
      rw [← ha, ← hb, hc, hc, ← zpow_mul, ← zpow_mul, ← zpow_add,
        show a * b + b * -a = 0 by ring, zpow_zero]
    obtain ⟨rfl, -⟩ := hX'.periph_fibre_indep (not_chained_of_full hq) e
    simp only [zpow_zero, mul_one, inv_mul_cancel] at hb
    have := hX'.fibre_inf (m := 1) (by rw [zpow_one, ← hb])
    omega
  · simp only [reflectionSubgroup, hp, hq, Bool.false_eq_true, if_false, if_true] at h
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1
      ((h (periph p.1)).1 (periph_mem_peripheralSubgroup _))
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.1
      ((h fibre).1 (Subgroup.subset_closure (Or.inr rfl)))
    have hf : φ (periph p.1 ^ b * fibre ^ (-a)) = 1 := by
      rw [map_mul, map_zpow, map_zpow,
        show φ (periph p.1) = z * fibre ^ a * z⁻¹ by rw [ha]; group,
        show φ fibre = z * fibre ^ b * z⁻¹ by rw [hb]; group, conj_zpow, conj_zpow, ← zpow_mul,
        ← zpow_mul]
      calc _ = z * (fibre ^ (a * b) * fibre ^ (b * -a)) * z⁻¹ := by group
        _ = 1 := by
          rw [← zpow_add, show a * b + b * -a = 0 by ring, zpow_zero, mul_one, mul_inv_cancel]
    obtain ⟨rfl, -⟩ := hX.periph_fibre_indep (not_chained_of_full hp)
      ((map_eq_one_iff φ φ.injective).1 hf)
    have h1 : φ fibre = 1 := by
      calc φ fibre = z * (z⁻¹ * φ fibre * z) * z⁻¹ := by group
        _ = 1 := by rw [← hb, zpow_zero, mul_one, mul_inv_cancel]
    have := hX.fibre_inf (m := 1) (by rw [zpow_one]; exact (map_eq_one_iff φ φ.injective).1 h1)
    omega
  · rfl

variable {Ψ : VerticalGroup ε g α β full len ≃* VerticalGroup ε' g' α' β' full' len'}
  {e : (Σ j, Fin (len j)) ≃ Σ j, Fin (len' j)}
  {d : (Σ j, Fin (len j)) → VerticalGroup ε' g' α' β' full' len'}

/-- The index of the image of a reflection along a chain. -/
theorem equiv_chainIndex (hd : ∀ p, Ψ (vMirror p) = d p * vMirror (e p) * (d p)⁻¹) {j : Fin n}
    (h : 0 < len j) {j' : Fin n'} (h' : 0 < len' j') {i q : ℤ}
    {x : VerticalGroup ε' g' α' β' full' len'}
    (hi : Ψ (chainRefl h i) = x * chainRefl h' q * x⁻¹) :
    e ⟨j, chainIndex h i⟩ = ⟨j', chainIndex h' q⟩ := by
  set p : Σ j, Fin (len j) := ⟨j, chainIndex h i⟩
  set C := Ψ (vIncl (periph j ^ (i / (len j : ℤ))))
  have h1 := chainIndex_eq_of_conj (e p).2.pos h' (i := ((e p).2 : ℕ)) (A := C * d p) (B := x)
    (m := q) (by
      rw [chainRefl_natCast, ← hi, show chainRefl h i = vIncl (periph j ^ (i / (len j : ℤ))) *
        vMirror p * (vIncl (periph j ^ (i / (len j : ℤ))))⁻¹ from rfl, map_mul, map_mul, map_inv,
        hd]
      simp only [C]
      group)
  rw [chainIndex_natCast] at h1
  exact h1

/-- The two ends of a pair, up to order. -/
theorem pair_eq_of_conj (hX : IsVerticalShape ε g α β full len) {j l : Fin n} (hj : 0 < len j)
    (hl : 0 < len l) (hfj : full j = false) (i : Fin (len j)) (m : Fin (len l))
    {u : VerticalGroup ε g α β full len} {a b : ℤ}
    (hab : a = (m : ℕ) ∧ b = (m : ℕ) + 1 ∨ a = (m : ℕ) + 1 ∧ b = (m : ℕ))
    (h₀ : u * chainRefl hj (i : ℕ) * u⁻¹ = chainRefl hl a)
    (h₁ : u * chainRefl hj ((i : ℕ) + 1) * u⁻¹ = chainRefl hl b) :
    (⟨j, i⟩ : Σ j, Fin (len j)) = ⟨l, m⟩ := by
  have e₀ := chainIndex_eq_of_conj hj hl (A := u) (B := 1) (i := ((i : ℕ) : ℤ)) (m := a)
    (by simpa using h₀)
  have e₁ := chainIndex_eq_of_conj hj hl (A := u) (B := 1) (i := ((i : ℕ) : ℤ) + 1) (m := b)
    (by simpa using h₁)
  rw [chainIndex_natCast] at e₀
  rcases hab with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · rw [chainIndex_natCast] at e₀
    exact e₀
  obtain rfl : j = l := congrArg Sigma.fst e₀
  rw [chainIndex_natCast] at e₁
  replace e₀ : i = chainIndex hj ((m : ℕ) + 1 : ℤ) := eq_of_heq (Sigma.mk.inj e₀).2
  replace e₁ : chainIndex hj ((i : ℕ) + 1 : ℤ) = m := eq_of_heq (Sigma.mk.inj e₁).2
  obtain ⟨q, hq⟩ : (len j : ℤ) ∣ (m : ℕ) + 1 - (i : ℕ) := by
    have h := congrArg (fun v : Fin (len j) => ((v : ℕ) : ℤ)) e₀
    simp only [coe_chainIndex] at h
    rw [h]
    exact Int.dvd_self_sub_emod
  obtain ⟨q', hq'⟩ : (len j : ℤ) ∣ (m : ℕ) - ((i : ℕ) + 1) := by
    have h := congrArg (fun v : Fin (len j) => ((v : ℕ) : ℤ)) e₁
    simp only [coe_chainIndex] at h
    rw [← h, dvd_sub_comm]
    exact Int.dvd_self_sub_emod
  have hsum : (len j : ℤ) * (q - q') = 2 := by linear_combination -hq + hq'
  have hle : len j ≤ 2 := by
    exact_mod_cast Int.le_of_dvd two_pos ⟨q - q', hsum.symm⟩
  have hi := i.isLt
  have hm := m.isLt
  obtain hlen | hlen : len j = 1 ∨ len j = 2 := by omega
  · rw [show i = m from Fin.ext (by omega)]
  exfalso
  have hp := toBase_mem_zpowers_of_conj hj hfj (i := ((i : ℕ) : ℤ)) (A := u)
    (B := vIncl (periph j ^ q)) (by
      rw [h₀, ← chainRefl_add_length]
      congr 1
      linarith [mul_comm q (len j : ℤ)])
  have hp' := toBase_mem_zpowers_of_conj hj hfj (i := ((i : ℕ) : ℤ) + 1) (A := u)
    (B := vIncl (periph j ^ q')) (by
      rw [h₁, ← chainRefl_add_length]
      congr 1
      linarith [mul_comm q' (len j : ℤ)])
  simp only [MirrorGroup.toBase_incl] at hp hp'
  have h2 : periph j ^ (q - q') ∈ Subgroup.zpowers (fibre : BorderedGroup ε g n α β) := by
    have := mul_mem hp (inv_mem hp')
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← zpow_neg, ← zpow_add] at this
    rw [show q - q' = -(-q + q') by ring, zpow_neg]
    exact inv_mem this
  rw [hlen] at hsum
  push_cast at hsum
  rw [show q - q' = 1 by linarith, zpow_one] at h2
  exact hX.periph_not_mem (fun ⟨h₁, h₂, h₃, h₄⟩ => by
    have := hX.solid h₁ h₂ h₃ (by omega) j; subst h₄; simp at this; omega) j h2

/-- **Different pairs go to different pairs.** -/
theorem pair_inj (hX : IsVerticalShape ε g α β full len) {p p' : Σ j, Fin (len j)}
    (hp : full p.1 = false) {q : Σ j, Fin (len' j)} {sc sc' dc dc' : ℤˣ}
    (hA : GraphSystems.ActsBy annulusMatrixMap Ψ.toMonoidHom
      (verticalAnnulusEnd p.2.pos (p.2 : ℕ)) (verticalAnnulusEnd q.2.pos (q.2 : ℕ))
      (signMatrix sc dc))
    (hA' : GraphSystems.ActsBy annulusMatrixMap Ψ.toMonoidHom
      (verticalAnnulusEnd p'.2.pos (p'.2 : ℕ)) (verticalAnnulusEnd q.2.pos (q.2 : ℕ))
      (signMatrix sc' dc')) :
    p = p' := by
  obtain ⟨x, a, ha, h₀, h₁, -⟩ := exists_pair_images hA
  obtain ⟨x', a', ha', h₀', h₁', -⟩ := exists_pair_images hA'
  simp only [MulEquiv.coe_toMonoidHom] at h₀ h₁ h₀' h₁'
  obtain ⟨u, hu⟩ := Ψ.surjective (x' * x⁻¹)
  have move : ∀ {i i' c : ℤ},
      Ψ (chainRefl p.2.pos i) = x * chainRefl q.2.pos c * x⁻¹ →
      Ψ (chainRefl p'.2.pos i') = x' * chainRefl q.2.pos c * x'⁻¹ →
      u * chainRefl p.2.pos i * u⁻¹ = chainRefl p'.2.pos i' := fun e e' => Ψ.injective (by
    rw [map_mul, map_mul, map_inv, hu, e, e']
    group)
  by_cases hd : dc = dc'
  · subst hd
    obtain rfl : a = a' := by
      rcases Int.units_eq_one_or dc with e | e <;> simp [endShift, e] at ha ha' <;> omega
    exact pair_eq_of_conj hX p.2.pos p'.2.pos hp p.2 p'.2 (Or.inl ⟨rfl, rfl⟩) (move h₀ h₀')
      (move h₁ h₁')
  · obtain ⟨e₁, e₂⟩ : a = a' + dc' ∧ a + dc = a' := by
      rcases Int.units_eq_one_or dc with e | e <;> rcases Int.units_eq_one_or dc' with e' | e'
      all_goals first
        | exact absurd (e.trans e'.symm) hd
        | (simp [endShift, e, e'] at ha ha' ⊢; omega)
    rw [e₁] at h₀
    rw [e₂] at h₁
    exact pair_eq_of_conj hX p.2.pos p'.2.pos hp p.2 p'.2 (Or.inr ⟨rfl, rfl⟩) (move h₀ h₁')
      (move h₁ h₀')

/-- The value of a homomorphism on a boundary subgroup, by a matrix. -/
def ActsOnCircle (φ : BorderedGroup ε g n α β →* BorderedGroup ε' g' n' α' β') (j : Fin n)
    (j' : Fin n') (z : BorderedGroup ε' g' n' α' β') (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsUnit M.det ∧ φ (periph j) = z * (periph j' ^ M 0 0 * fibre ^ M 1 0) * z⁻¹ ∧
    φ fibre = z * (periph j' ^ M 0 1 * fibre ^ M 1 1) * z⁻¹

/-- The matrix at a torus, in the bordered groups. -/
theorem actsOnCircle_of_actsBy {φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β'}
    (hφ : ∀ x, MirrorGroup.toBase _ (Ψ x) = φ (MirrorGroup.toBase _ x)) {j : Fin n}
    {j' : Fin n'} {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : IsUnit M.det)
    (hA : GraphSystems.ActsBy torusMap Ψ.toMonoidHom (verticalTorusEnd j) (verticalTorusEnd j')
      M) :
    ∃ z, ActsOnCircle φ.toMonoidHom j j' z M := by
  obtain ⟨x, hx⟩ := hA
  have key : ∀ v : Fin 2 → ℤ, φ (periph j ^ v 0 * fibre ^ v 1) = MirrorGroup.toBase _ x *
      (periph j' ^ (M.mulVec v) 0 * fibre ^ (M.mulVec v) 1) * (MirrorGroup.toBase _ x)⁻¹ :=
    fun v => by
      have h := congrArg (MirrorGroup.toBase _) (hx (Multiplicative.ofAdd v))
      simp only [MulEquiv.coe_toMonoidHom, hφ, verticalTorusEnd, MonoidHom.comp_apply, map_mul,
        map_inv, MirrorGroup.toBase_incl, torusMap_apply] at h
      exact h
  refine ⟨MirrorGroup.toBase _ x, hdet, ?_, ?_⟩
  · simpa [Matrix.mulVec, dotProduct] using key ![1, 0]
  · simpa [Matrix.mulVec, dotProduct] using key ![0, 1]

/-- **The matrix at a circle without a chain is triangular** once the fibre is kept. -/
theorem ActsOnCircle.exists_units (hX' : IsVerticalShape ε' g' α' β' full' len')
    {φ : BorderedGroup ε g n α β →* BorderedGroup ε' g' n' α' β'} {j : Fin n} {j' : Fin n'}
    (hj' : ¬ Chained full' len' j') {z : BorderedGroup ε' g' n' α' β'}
    {M : Matrix (Fin 2) (Fin 2) ℤ} (h : ActsOnCircle φ j j' z M) {m : ℤ}
    (hm : φ fibre = fibre ^ m) :
    M 0 1 = 0 ∧ IsUnit m ∧ M 1 1 = ((sign z : ℤˣ) : ℤ) * m ∧ IsUnit (M 0 0) := by
  obtain ⟨hdet, -, h2⟩ := h
  obtain ⟨h01, h11⟩ := hX'.periph_fibre_indep hj' (p := M 0 1)
    (q := M 1 1 - ((sign z : ℤˣ) : ℤ) * m) (by
      have e : z⁻¹ * fibre ^ m * z =
          (fibre : BorderedGroup ε' g' n' α' β') ^ (((sign z : ℤˣ) : ℤ) * m) := by
        calc z⁻¹ * fibre ^ m * z = (z⁻¹ * fibre * z⁻¹⁻¹) ^ m := by rw [conj_zpow, inv_inv]
          _ = _ := by rw [conj_fibre_bordered, map_inv, Int.units_inv_eq_self, ← zpow_mul]
      rw [zpow_sub, ← mul_assoc, ← e, ← hm, h2]
      group)
  have hM11 : M 1 1 = ((sign z : ℤˣ) : ℤ) * m := by linarith
  rw [Matrix.det_fin_two, h01, zero_mul, sub_zero, IsUnit.mul_iff, hM11, IsUnit.mul_iff] at hdet
  exact ⟨h01, hdet.2.2, hM11, hdet.1⟩

end LowDimensionalTopology.Fibred
