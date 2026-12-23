import Canon.Lemmas.SatakeTheory.Existence.Spinor.VacuumProduct

/-!
# Spinors of a sum of a quadratic module and a hyperbolic one

Let `g` be an isometry of quadratic modules, and `K₀`, `K₁` isotropic submodules orthogonal to its
image that differ by exchanges of vectors with dual ones. A spinor of the first module that moves
`L₀` to `L₁` gives a spinor of the second that moves the sum with `K₀` to the sum with `K₁`, and it
takes the vacuum to the product with the exchanged vectors.

## Main results

* `SatakeTheory.IsDualSystem.exists_exchange`: exchanges in an isotropic submodule.
* `SatakeTheory.exists_isSpinor_map_sup`: spinors of an orthogonal summand.
* `SatakeTheory.exists_isSpinor_of_exchange`: the spinor of a sum.
* `SatakeTheory.vectorProd_smul_vectorProd_smul`: vectors created and removed in the reversed order.
-/

open CliffordAlgebra QuadraticMap

namespace SatakeTheory

variable {R V V' : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  {Q : QuadraticForm R V}

/-- A vector that kills an element of a module also kills its product with vectors orthogonal to
it. -/
theorem ι_smul_vectorProd_smul_eq_zero {F : Type*} [AddCommGroup F] [Module R F]
    [Module (CliffordAlgebra Q) F] [IsScalarTower R (CliffordAlgebra Q) F] {n : ℕ} {f : Fin n → V}
    {v : V} (h : ∀ i, polar Q v (f i) = 0) {t : F} (ht : ι Q v • t = 0) :
    ι Q v • vectorProd Q f • t = 0 := by
  induction n with
  | zero => simpa [vectorProd] using ht
  | succ n ih =>
    rw [vectorProd_succ, mul_smul, ι_smul_ι_smul_of_polar_eq_zero (h 0), ih fun i => h i.succ,
      smul_zero, neg_zero]

/-- Vectors created and removed in the reversed order change nothing. -/
theorem vectorProd_smul_vectorProd_smul {F : Type*} [AddCommGroup F] [Module R F]
    [Module (CliffordAlgebra Q) F] [IsScalarTower R (CliffordAlgebra Q) F] {n : ℕ} {e f : Fin n → V}
    (he : ∀ i j, polar Q (e i) (f j) = if i = j then 1 else 0) {t : F}
    (ht : ∀ i, ι Q (e i) • t = 0) : vectorProd Q (e ∘ Fin.rev) • vectorProd Q f • t = t := by
  induction n with
  | zero => simp [vectorProd]
  | succ n ih =>
    have h : vectorProd Q (e ∘ Fin.rev) =
        vectorProd Q ((fun i => e i.succ) ∘ Fin.rev) * ι Q (e 0) := by
      rw [vectorProd, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      simp [vectorProd, Fin.rev_castSucc]
    rw [h, vectorProd_succ, mul_smul, mul_smul (ι Q (f 0)), ι_smul_ι_smul, he, if_pos rfl, one_smul,
      ι_smul_vectorProd_smul_eq_zero (fun i => by rw [he, if_neg (Fin.succ_ne_zero i).symm]) (ht 0),
      smul_zero, sub_zero]
    exact ih (fun i j => by simp [he]) fun i => ht _

namespace IsDualSystem

variable {L : Submodule R V} {n : ℕ} {e f : Fin n → V}

/-- A product of vectors of invertible length exchanges vectors of an isotropic submodule with
dual ones. -/
theorem exists_isSpinor (h : IsDualSystem Q L e f) (hL : ∀ x ∈ L, Q x = 0) :
    ∃ c ∈ vectorGroup Q, ∃ ρ ν ε, IsSpinor Q ρ ν ε c ∧ (∀ v ∈ deepPart Q L f, ρ v = v) ∧
      (∀ i, ρ (e i) = f i) ∧
        (c : CliffordAlgebra Q) • vacuum Q L = vectorProd Q f • vacuum Q L := by
  induction n with
  | zero => exact ⟨1, one_mem _, 1, 1, 1, .one, fun _ _ => rfl, nofun, by simp [vectorProd]⟩
  | succ n ih =>
    have h' : IsDualSystem Q L (fun i => e i.succ) fun i => f i.succ :=
      ⟨fun i => h.mem _, fun i => h.isotropic _, fun i j => h.polar_eq_zero _ _,
        fun i j => by simp [h.polar_eq]⟩
    obtain ⟨c, hc, ρ, ν, ε, hs, hd, he, hv⟩ := ih h'
    have hQ : Q (f 0 - e 0) = ((-1 : Rˣ) : R) := by
      rw [sub_eq_add_neg, QuadraticMap.map_add Q, h.isotropic, QuadraticMap.map_neg,
        hL _ (h.mem 0), polar_neg_right, polar_comm, h.polar_eq, if_pos rfl]
      simp
    obtain ⟨σ, c₀, hs₀, hc₀, hσ⟩ := exists_isSpinor_reflection hQ
    have hσ' {w : V} (h₁ : polar Q (f 0) w = 0) (h₂ : polar Q (e 0) w = 0) : σ w = w := by
      rw [hσ, polar_sub_left, h₁, h₂]
      simp
    have he₀ : e 0 ∈ deepPart Q L fun i => f i.succ :=
      ⟨h.mem 0, fun i => by rw [h.polar_eq, if_neg (Fin.succ_ne_zero i).symm]⟩
    refine ⟨c₀ * c, mul_mem (Subgroup.subset_closure ⟨_, hQ ▸ Units.isUnit _, hc₀⟩) hc, _, _, _,
      hs₀.mul hs, fun v hv => ?_, fun i => ?_, ?_⟩
    · change σ (ρ v) = v
      rw [hd v ⟨hv.1, fun i => hv.2 i.succ⟩]
      exact hσ' (by rw [polar_comm, hv.2]) (polar_eq_zero_of_isotropic hL (h.mem 0) hv.1)
    · change σ (ρ (e i)) = f i
      cases i using Fin.cases with
      | zero =>
        rw [hd _ he₀, hσ, polar_sub_left, polar_comm, h.polar_eq, if_pos rfl,
          polar_eq_zero_of_isotropic hL (h.mem 0) (h.mem 0)]
        simp
      | succ i =>
        rw [he]
        exact hσ' (h.polar_eq_zero _ _) (by rw [h.polar_eq, if_neg (Fin.succ_ne_zero i).symm])
    · rw [Units.val_mul, mul_smul, hv, hc₀, map_sub, sub_smul, ι_smul_vectorProd_smul_eq_zero he₀.2
        (ι_smul_vacuum (h.mem 0)), sub_zero, vectorProd_succ, mul_smul]

/-- **Exchange.** In an isotropic submodule some vectors are replaced by vectors dual to them: a
product of vectors of invertible length moves the one submodule to the other, and the vacuum to the
product of the new vectors. -/
theorem exists_exchange (h : IsDualSystem Q L e f) (hL : ∀ x ∈ L, Q x = 0) :
    ∃ c ∈ vectorGroup Q, ∃ ρ ν ε, IsSpinor Q ρ ν ε c ∧
      L.map (ρ : V →ₗ[R] V) = deepPart Q L f ⊔ Submodule.span R (Set.range f) ∧
        (c : CliffordAlgebra Q) • vacuum Q L = vectorProd Q f • vacuum Q L := by
  obtain ⟨c, hc, ρ, ν, ε, hs, hd, he, hv⟩ := h.exists_isSpinor hL
  refine ⟨c, hc, ρ, ν, ε, hs, le_antisymm ?_ (sup_le (fun v hv => ⟨v, hv.1, hd v hv⟩)
    (Submodule.span_le.2 ?_)), hv⟩
  · rintro _ ⟨l, hl, rfl⟩
    have h₁ := sub_add_cancel l (∑ i, polar Q l (f i) • e i)
    rw [← h₁, map_add, LinearEquiv.coe_coe, hd _ (h.sub_sum_mem_deepPart hl), map_sum]
    refine add_mem (Submodule.mem_sup_left (h.sub_sum_mem_deepPart hl)) (sum_mem fun i _ => ?_)
    rw [map_smul, he]
    exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
  · rintro _ ⟨i, rfl⟩
    exact ⟨e i, h.mem i, he i⟩

end IsDualSystem

section Sum

variable {Q' : QuadraticForm R V'} (g : V' →ₗ[R] V) (hg : ∀ x, Q (g x) = Q' x)
  {K₀ K K₁ : Submodule R V} {p q : ℕ}

section Isotropic

include hg

/-- A sum with an orthogonal isotropic submodule is isotropic. -/
theorem isotropic_map_sup {L : Submodule R V'} (hL : ∀ y ∈ L, Q' y = 0) (h : ∀ y ∈ K, Q y = 0)
    (hK : ∀ x, ∀ y ∈ K, polar Q (g x) y = 0) : ∀ y ∈ L.map g ⊔ K, Q y = 0 := by
  intro _ hy
  obtain ⟨_, ⟨z, hz, rfl⟩, y, hyK, rfl⟩ := Submodule.mem_sup.1 hy
  rw [QuadraticMap.map_add Q, hg, hL z hz, h y hyK, hK z y hyK, add_zero, add_zero]

/-- Exchanges in an orthogonal summand. -/
theorem IsDualSystem.exists_exchange_map_sup {L : Submodule R V'} (hL : ∀ y ∈ L, Q' y = 0)
    (h : ∀ y ∈ K, Q y = 0) (hK : ∀ x, ∀ y ∈ K ⊔ K₁, polar Q (g x) y = 0) {v w : Fin p → V}
    (hvw : IsDualSystem Q K v w) (hK₁ : deepPart Q K w ⊔ Submodule.span R (Set.range w) = K₁) :
    ∃ c ∈ vectorGroup Q, ∃ ρ ν ε, IsSpinor Q ρ ν ε c ∧
      (L.map g ⊔ K).map (ρ : V →ₗ[R] V) = L.map g ⊔ K₁ ∧
        (c : CliffordAlgebra Q) • vacuum Q (L.map g ⊔ K) =
          vectorProd Q w • vacuum Q (L.map g ⊔ K) := by
  have hw (i : Fin p) (x : V') : polar Q (g x) (w i) = 0 :=
    hK x _ (Submodule.mem_sup_right (hK₁.le (Submodule.mem_sup_right
      (Submodule.subset_span ⟨i, rfl⟩))))
  obtain ⟨c, hc, ρ, ν, ε, hs, hρ, hv⟩ := IsDualSystem.exists_exchange (L := L.map g ⊔ K)
    ⟨fun i => Submodule.mem_sup_right (hvw.mem i), hvw.isotropic, hvw.polar_eq_zero, hvw.polar_eq⟩
    (isotropic_map_sup g hg hL h fun x y hy => hK x y (Submodule.mem_sup_left hy))
  refine ⟨c, hc, ρ, ν, ε, hs, hρ.trans ?_, hv⟩
  rw [← hK₁, ← sup_assoc]
  congr 1
  refine le_antisymm ?_ (sup_le ?_ fun y hy => ⟨Submodule.mem_sup_right hy.1, hy.2⟩)
  · rintro _ ⟨hy, hy'⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, y, hyK, rfl⟩ := Submodule.mem_sup.1 hy
    refine add_mem (Submodule.mem_sup_left ⟨z, hz, rfl⟩)
      (Submodule.mem_sup_right ⟨hyK, fun i => ?_⟩)
    have := hy' i
    rwa [polar_add_left, hw, zero_add] at this
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨Submodule.mem_sup_left ⟨z, hz, rfl⟩, fun i => hw i z⟩

end Isotropic

variable [Invertible (2 : R)]

/-- **Spinors of an orthogonal summand.** A product of vectors of invertible length, moved by an
isometry `g`, moves the images of submodules as before and fixes what is orthogonal to the image. -/
theorem exists_isSpinor_map_sup (hK : ∀ x, ∀ y ∈ K, polar Q (g x) y = 0)
    {c : (CliffordAlgebra Q')ˣ} (hc : c ∈ vectorGroup Q') {ρ : V' ≃ₗ[R] V'} {ν ε : Rˣ}
    (h : IsSpinor Q' ρ ν ε c) {L₀ L₁ : Submodule R V'} (hρ : L₀.map (ρ : V' →ₗ[R] V') = L₁) :
    ∃ c' ∈ vectorGroup Q, ∃ ρ' ν' ε', IsSpinor Q ρ' ν' ε' c' ∧
      (c' : CliffordAlgebra Q) = cliffordMap g hg (c : CliffordAlgebra Q') ∧
        (L₀.map g ⊔ K).map (ρ' : V →ₗ[R] V) = L₁.map g ⊔ K := by
  obtain ⟨c', hc', hcc'⟩ := exists_mem_vectorGroup_map g hg hc
  obtain ⟨ρ', ν', ε', h'⟩ := exists_isSpinor_of_mem_vectorGroup hc'
  have hy (z : CliffordAlgebra Q') {y : V} (hy : y ∈ K) :
      ι Q y * cliffordMap g hg z = involute (cliffordMap g hg z) * ι Q y := by
    induction z using CliffordAlgebra.left_induction with
    | algebraMap r => rw [cliffordMap_algebraMap, AlgHom.commutes, Algebra.commutes]
    | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, add_mul]
    | ι_mul a x ha =>
      rw [map_mul, cliffordMap_ι, ← mul_assoc, eq_sub_of_add_eq (ι_mul_ι_add_swap y (g x)),
        polar_comm, hK x y hy, map_zero, zero_sub, neg_mul, mul_assoc, ha, map_mul, involute_ι,
        neg_mul, neg_mul, mul_assoc]
  have hK' : K.map (ρ' : V →ₗ[R] V) = K := by
    have (y : V) (hyK : y ∈ K) : ρ' y = y := by
      refine ι_injective_of_invertible_two Q ((Units.mul_left_inj c').1 ?_)
      rw [h'.ι_mul, hcc', hy _ hyK, ← hcc', h'.involute_eq, smul_mul_assoc]
    exact le_antisymm (by rintro _ ⟨y, hy, rfl⟩; exact (this y hy).symm ▸ hy)
      fun y hy => ⟨y, hy, this y hy⟩
  refine ⟨c', hc', ρ', ν', ε', h', hcc', ?_⟩
  rw [Submodule.map_sup, hK', ← hρ, ← Submodule.map_comp, ← Submodule.map_comp]
  exact congrArg (fun f => L₀.map f ⊔ K)
    (LinearMap.ext fun x => (h.of_cliffordMap g hg h' hcc').1 x)

/-- **The spinor of a sum.** `K₀`, `K`, `K₁` are isotropic submodules orthogonal to the image of an
isometry `g`; vectors `v` of `K₀` exchanged for `w` give `K`, vectors `x` of `K` exchanged for `u`
give `K₁`. If `c` moves `L₀` to `L₁`, the sums with `K₀` and `K₁` are moved to each other by a
product of vectors of invertible length that takes the vacuum to `u c w`. -/
theorem exists_isSpinor_of_exchange {v w : Fin p → V} {x u : Fin q → V}
    (hvw : IsDualSystem Q K₀ v w) (hK : deepPart Q K₀ w ⊔ Submodule.span R (Set.range w) = K)
    (hxu : IsDualSystem Q K x u) (hK₁ : deepPart Q K u ⊔ Submodule.span R (Set.range u) = K₁)
    (h₀ : ∀ y ∈ K₀, Q y = 0) (h : ∀ y ∈ K, Q y = 0)
    (horth : ∀ z, ∀ y ∈ K₀ ⊔ K ⊔ K₁, polar Q (g z) y = 0)
    {c : (CliffordAlgebra Q')ˣ} (hc : c ∈ vectorGroup Q') {ρ : V' ≃ₗ[R] V'} {ν ε : Rˣ}
    (hs : IsSpinor Q' ρ ν ε c) {L₀ L₁ : Submodule R V'} (hρ : L₀.map (ρ : V' →ₗ[R] V') = L₁)
    (hL₀ : ∀ y ∈ L₀, Q' y = 0) :
    ∃ c' ∈ vectorGroup Q, ∃ ρ' ν' ε', IsSpinor Q ρ' ν' ε' c' ∧
      (L₀.map g ⊔ K₀).map (ρ' : V →ₗ[R] V) = L₁.map g ⊔ K₁ ∧
        (c' : CliffordAlgebra Q) • vacuum Q (L₀.map g ⊔ K₀) =
          (vectorProd Q u * cliffordMap g hg (c : CliffordAlgebra Q') * vectorProd Q w) •
            vacuum Q (L₀.map g ⊔ K₀) := by
  have hL₁ : ∀ y ∈ L₁, Q' y = 0 := by
    rw [← hρ]
    rintro _ ⟨y, hy, rfl⟩
    exact (hs.map_form y).trans (hL₀ y hy)
  obtain ⟨a, ha, ρa, νa, εa, hsa, hρa, hva⟩ := hvw.exists_exchange_map_sup g hg hL₀ h₀
    (fun z y hy => horth z y (Submodule.mem_sup_left hy)) hK
  obtain ⟨b, hb, ρb, νb, εb, hsb, hcb, hρb⟩ := exists_isSpinor_map_sup g hg (K := K)
    (fun z y hy => horth z y (Submodule.mem_sup_left (Submodule.mem_sup_right hy))) hc hs hρ
  obtain ⟨d, hd, ρd, νd, εd, hsd, hρd, hvd⟩ := hxu.exists_exchange_map_sup g hg hL₁ h
    (fun z y hy => horth z y (sup_le_sup_right le_sup_right K₁ hy)) hK₁
  have hρab : (L₀.map g ⊔ K₀).map ((ρb * ρa : V ≃ₗ[R] V) : V →ₗ[R] V) = L₁.map g ⊔ K :=
    (Submodule.map_comp _ _ _).trans ((congrArg _ hρa).trans hρb)
  let t : vacuumLine Q (L₀.map g ⊔ K₀) (L₁.map g ⊔ K) := ⟨_, (hsb.mul hsa).smul_vacuum_mem hρab⟩
  refine ⟨d * (b * a), mul_mem hd (mul_mem hb ha), _, _, _, hsd.mul (hsb.mul hsa),
    (Submodule.map_comp _ _ _).trans ((congrArg _ hρab).trans hρd), ?_⟩
  have h₁ := congrArg (vacuumHom t) hvd
  rw [map_smul, map_smul, vacuumHom_vacuum] at h₁
  have h₂ : t.1 = (cliffordMap g hg (c : CliffordAlgebra Q') * vectorProd Q w) •
      vacuum Q (L₀.map g ⊔ K₀) := by
    rw [← hcb, mul_smul, ← hva, ← mul_smul]
    rfl
  rw [Units.val_mul, mul_smul, mul_assoc, mul_smul (vectorProd Q u), ← h₂]
  exact h₁

end Sum

end SatakeTheory
