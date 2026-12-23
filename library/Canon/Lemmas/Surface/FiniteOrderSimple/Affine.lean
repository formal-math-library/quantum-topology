/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Affine representations over a finite linear group

Let `T` be a linear action of a group `π` on a finite-dimensional complex space `V` with finite
image, and `c` a crossed homomorphism for it. The affine maps `w ↦ T x w + c x` are a linear
representation of `π` on `V × ℂ`. An element that fixes only zero in `V` goes to an element of
finite order, and the image of a subgroup is infinite unless the subgroup fixes a point. For
free groups of rank at least two and for surface groups of genus at least two there are crossed
homomorphisms without fixed point.

## Main results

* `Surface.FiniteOrderSimple.exists_rep_of_crossed`: the representation of a crossed
  homomorphism, with the translation homomorphism on a normal subgroup of finite index.
* `Surface.FiniteOrderSimple.exists_crossed_freeGroup`: free groups of rank at least two.
* `Surface.FiniteOrderSimple.exists_crossed_surface`: surface groups of genus at least two.
-/

noncomputable section

namespace Surface.FiniteOrderSimple

open Function

/-! ### Affine maps -/

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The affine map `w ↦ L w + v` of `V`, as a linear automorphism of `V × ℂ`. -/
def affine (L : V ≃ₗ[ℂ] V) (v : V) : (V × ℂ) ≃ₗ[ℂ] (V × ℂ) where
  toFun p := (L p.1 + p.2 • v, p.2)
  map_add' p q := by ext <;> simp [add_smul]; abel
  map_smul' r p := by ext <;> simp [smul_smul, smul_add]
  invFun p := (L.symm (p.1 - p.2 • v), p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- The value of an affine map. -/
@[simp]
theorem affine_apply (L : V ≃ₗ[ℂ] V) (v : V) (p : V × ℂ) :
    affine L v p = (L p.1 + p.2 • v, p.2) :=
  rfl

/-- Affine maps multiply by the rule of the semidirect product. -/
theorem affine_mul (L L' : V ≃ₗ[ℂ] V) (v v' : V) :
    affine L v * affine L' v' = affine (L * L') (L v' + v) := by
  ext p <;> simp [add_assoc]

/-- The trivial affine map. -/
@[simp]
theorem affine_one : affine (1 : V ≃ₗ[ℂ] V) 0 = 1 := by
  ext p <;> simp

/-- An affine map with no fixed vector in its linear part has finite order if that part has. -/
theorem isOfFinOrder_affine [FiniteDimensional ℂ V] {L : V ≃ₗ[ℂ] V} (hL : IsOfFinOrder L)
    (hfix : ∀ w, L w = w → w = 0) (v : V) : IsOfFinOrder (affine L v) := by
  obtain ⟨N, hN, hLN⟩ := isOfFinOrder_iff_pow_eq_one.1 hL
  -- the fixed point of the affine map
  let T : V →ₗ[ℂ] V := LinearMap.id - L.toLinearMap
  have hT : Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    exact hfix w (sub_eq_zero.1 hw).symm
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hT v
  have hu' : L u + v = u := by
    rw [← hu]; simp [T]
  have hfixed : ∀ n : ℕ, (affine L v ^ n) (u, 1) = (u, 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, LinearEquiv.mul_apply, affine_apply]; simpa [hu'] using ih
  have hlin : ∀ (n : ℕ) (w : V), (affine L v ^ n) (w, 0) = ((L ^ n) w, 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro w; rw [pow_succ, LinearEquiv.mul_apply, affine_apply]; simp [ih, pow_succ]
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, LinearEquiv.ext fun p => ?_⟩
  have hp : p = (p.1 - p.2 • u, (0 : ℂ)) + p.2 • ((u, 1) : V × ℂ) := by ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul, hlin, hfixed, hLN]
  simp

/-! ### Crossed homomorphisms of free groups -/

variable {α : Type*}

/-- The crossed homomorphism of a free group with given values at the generators, for a given
linear action: the translation part of the affine map of a word. -/
def crossed (R : FreeGroup α →* (V ≃ₗ[ℂ] V)) (v : α → V) (w : FreeGroup α) : V :=
  (FreeGroup.lift (fun a => affine (R (FreeGroup.of a)) (v a)) w (0, 1)).1

/-- The affine map of a word has the prescribed linear part and the crossed translation part. -/
theorem lift_affine_eq (R : FreeGroup α →* (V ≃ₗ[ℂ] V)) (v : α → V) (w : FreeGroup α) :
    FreeGroup.lift (fun a => affine (R (FreeGroup.of a)) (v a)) w =
      affine (R w) (crossed R v w) := by
  suffices h : ∃ c, FreeGroup.lift (fun a => affine (R (FreeGroup.of a)) (v a)) w = affine (R w) c by
    obtain ⟨c, hc⟩ := h
    have : crossed R v w = c := by simp [crossed, hc]
    rw [this, hc]
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, by simp⟩
  | of a => exact ⟨v a, by simp⟩
  | inv_of a _ =>
    refine ⟨-(R (FreeGroup.of a))⁻¹ (v a), ?_⟩
    rw [map_inv, inv_eq_iff_mul_eq_one, FreeGroup.lift_apply_of, affine_mul, map_inv,
      mul_inv_cancel, map_neg, ← LinearEquiv.mul_apply, mul_inv_cancel]
    simp
  | mul x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    exact ⟨R x c' + c, by rw [map_mul, hc, hc', affine_mul, map_mul]⟩

variable {R : FreeGroup α →* (V ≃ₗ[ℂ] V)}

/-- The crossed homomorphism vanishes at the neutral element. -/
@[simp]
theorem crossed_one (v : α → V) : crossed R v 1 = 0 := by simp [crossed]

/-- The crossed homomorphism at a generator. -/
@[simp]
theorem crossed_of (v : α → V) (a : α) : crossed R v (FreeGroup.of a) = v a := by simp [crossed]

/-- The rule of a crossed homomorphism. -/
theorem crossed_mul (v : α → V) (x y : FreeGroup α) :
    crossed R v (x * y) = crossed R v x + R x (crossed R v y) := by
  have h := lift_affine_eq R v (x * y)
  rw [map_mul, lift_affine_eq, lift_affine_eq, affine_mul] at h
  have := congrArg (fun e : (V × ℂ) ≃ₗ[ℂ] (V × ℂ) => (e (0, 1)).1) h
  simpa [add_comm] using this.symm

/-- The crossed homomorphism at an inverse. -/
theorem crossed_inv (v : α → V) (x : FreeGroup α) :
    crossed R v x⁻¹ = -R x⁻¹ (crossed R v x) := by
  have h := crossed_mul (R := R) v x⁻¹ x
  rw [inv_mul_cancel, crossed_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The crossed homomorphism is linear in its values at the generators. -/
def crossedLinear (R : FreeGroup α →* (V ≃ₗ[ℂ] V)) (w : FreeGroup α) : (α → V) →ₗ[ℂ] V where
  toFun v := crossed R v w
  map_add' v v' := by
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of a => simp
    | inv_of a h => simp only [crossed_inv, h, map_add, neg_add]
    | mul x y hx hy => simp only [crossed_mul, hx, hy, map_add]; abel
  map_smul' r v := by
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of a => simp
    | inv_of a h => simp only [crossed_inv, h, map_smul, RingHom.id_apply, smul_neg]
    | mul x y hx hy =>
      simp only [crossed_mul, hx, hy, map_smul, RingHom.id_apply, smul_add]

/-- A commutator whose two entries have zero value has zero value. -/
theorem crossed_commutator_eq_zero (v : α → V) {a b : α} (ha : v a = 0) (hb : v b = 0) :
    crossed R v (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹) =
      0 := by
  simp [crossed_mul, crossed_inv, ha, hb]

/-- A product of words of zero value has zero value. -/
theorem crossed_prod_eq_zero (v : α → V) {l : List (FreeGroup α)}
    (h : ∀ x ∈ l, crossed R v x = 0) : crossed R v l.prod = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, crossed_mul, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp

/-! ### The representation of a crossed homomorphism -/

/-- **The affine representation of a crossed homomorphism.** Elements without a fixed vector go
to elements of finite order; on the kernel `K` of the linear action the representation is given
by a homomorphism `θ` to a vector space, which kills the powers of those elements, and on a
subgroup without a fixed point it has infinite image and `θ` does not vanish. -/
theorem exists_rep_of_crossed {π : Type*} [Group π] [FiniteDimensional ℂ V]
    (T : π →* (V ≃ₗ[ℂ] V)) (hT : (Set.range T).Finite) (c : π → V)
    (hmul : ∀ x y, c (x * y) = c x + T x (c y)) :
    ∃ (d : ℕ) (ρ : π →* GL (Fin d) ℂ) (K : Subgroup π)
      (θ : K →* Multiplicative (Fin d → ℂ)), K.Normal ∧ K.FiniteIndex ∧
      (∀ x, (∀ w, T x w = w → w = 0) → IsOfFinOrder (ρ x)) ∧
      (∀ k, θ k = 1 ↔ ρ k = 1) ∧
      (∀ x, (∀ w, T x w = w → w = 0) → ∀ (m : ℤ) (hm : x ^ m ∈ K), θ ⟨x ^ m, hm⟩ = 1) ∧
      ∀ H : Subgroup π, (¬ ∃ u, ∀ x ∈ H, T x u + c x = u) →
        ¬ (ρ '' (H : Set π)).Finite ∧ ∃ k : K, (k : π) ∈ H ∧ θ k ≠ 1 := by
  classical
  have hone : c 1 = 0 := by
    have := hmul 1 1
    rw [mul_one, map_one] at this
    simpa using this
  let ρ₀ : π →* ((V × ℂ) ≃ₗ[ℂ] (V × ℂ)) := MonoidHom.mk' (fun x => affine (T x) (c x))
    fun x y => by rw [affine_mul, map_mul, hmul, add_comm]
  let bas := Module.finBasis ℂ (V × ℂ)
  let d := Module.finrank ℂ (V × ℂ)
  let toGL : ((V × ℂ) ≃ₗ[ℂ] (V × ℂ)) →* GL (Fin d) ℂ :=
    (Units.map (LinearMap.toMatrixAlgEquiv bas).toMulEquiv.toMonoidHom).comp
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (V × ℂ)).symm.toMonoidHom
  have htoGL : Injective toGL :=
    (Units.map_injective (LinearMap.toMatrixAlgEquiv bas).injective).comp
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (V × ℂ)).symm.injective
  let ρ := toGL.comp ρ₀
  let K := T.ker
  have hK : ∀ k : K, T (k : π) = 1 := fun k => k.2
  let θ : K →* Multiplicative (Fin d → ℂ) := MonoidHom.mk'
    (fun k => Multiplicative.ofAdd (bas.equivFun (c k, 0)))
    (fun k l => by
      rw [Subgroup.coe_mul, hmul, hK k, ← ofAdd_add, ← map_add, Prod.mk_add_mk, add_zero]
      rfl)
  have hθ : ∀ k : K, θ k = 1 ↔ ρ k = 1 := fun k => by
    have h1 : θ k = 1 ↔ c k = 0 := by
      rw [show θ k = Multiplicative.ofAdd (bas.equivFun (c k, 0)) from rfl, ofAdd_eq_one,
        LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero]
      simp
    rw [h1]
    show _ ↔ toGL (affine (T k) (c k)) = 1
    rw [map_eq_one_iff toGL htoGL, hK k]
    refine ⟨fun h => by rw [h, affine_one], fun h => ?_⟩
    simpa using congrArg (fun e : (V × ℂ) ≃ₗ[ℂ] (V × ℂ) => (e (0, 1)).1) h
  have : Finite T.range := hT.to_subtype
  have hKfin : K.FiniteIndex := by
    have : Finite (π ⧸ K) := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange T).symm.toEquiv
    exact Subgroup.finiteIndex_of_finite_quotient
  have hfo : ∀ x, (∀ w, T x w = w → w = 0) → IsOfFinOrder (ρ x) := fun x hx => by
    refine toGL.isOfFinOrder ?_
    exact isOfFinOrder_affine (T.range.subtype.isOfFinOrder
      (isOfFinOrder_of_finite (⟨T x, x, rfl⟩ : T.range))) hx _
  refine ⟨d, ρ, K, θ, inferInstance, hKfin, hfo, hθ, fun x hx m hm => ?_, fun H hnofix => ?_⟩
  · obtain ⟨N, hN, hxN⟩ := isOfFinOrder_iff_pow_eq_one.1 ((hfo x hx).zpow (i := m))
    have h1 : θ (⟨x ^ m, hm⟩ ^ N) = 1 := (hθ _).2 (by simpa [map_zpow] using hxN)
    rw [map_pow] at h1
    have h2 : (N : ℕ) • Multiplicative.toAdd (θ ⟨x ^ m, hm⟩) = 0 := by
      rw [← toAdd_pow, h1]; rfl
    rcases smul_eq_zero.1 ((Nat.cast_smul_eq_nsmul ℂ N _).trans h2) with h3 | h3
    · exact absurd (Nat.cast_eq_zero.1 h3) hN.ne'
    · exact Multiplicative.toAdd.injective h3
  · have hinf : ¬ (ρ '' (H : Set π)).Finite := by
      intro hfin
      -- a finite group of affine maps has a fixed point
      let S := H.map ρ₀
      have : Finite S := by
        have h' : (ρ₀ '' (H : Set π)).Finite :=
          Set.Finite.of_finite_image (f := toGL) (by rwa [Set.image_image]) htoGL.injOn
        exact h'.to_subtype
      let _ := Fintype.ofFinite S
      have hsnd : ∀ s : S, ((s : (V × ℂ) ≃ₗ[ℂ] (V × ℂ)) (0, 1)).2 = 1 := by
        rintro ⟨_, x, -, rfl⟩
        simp [ρ₀]
      let q : V × ℂ := (Fintype.card S : ℂ)⁻¹ • ∑ s : S, (s : (V × ℂ) ≃ₗ[ℂ] (V × ℂ)) (0, 1)
      have hq2 : q.2 = 1 := by simp [q, Prod.snd_sum, hsnd]
      refine hnofix ⟨q.1, fun x hx => ?_⟩
      have h1 : ρ₀ x q = q := by
        simp only [q, map_smul, map_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.mulLeft (⟨ρ₀ x, x, hx, rfl⟩ : S)) _ _ fun s => by simp
      have h2 := congrArg Prod.fst h1
      simpa [ρ₀, hq2] using h2
    refine ⟨hinf, ?_⟩
    by_contra hcon
    push Not at hcon
    refine hinf ?_
    -- otherwise the image on `H` depends only on the linear part
    refine ((Set.toFinite (Set.univ : Set T.range)).image
      (fun y : T.range => if h : ∃ x ∈ H, T x = y then ρ h.choose else 1)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨T x, x, rfl⟩, Set.mem_univ _, ?_⟩
    have h : ∃ y ∈ H, T y = T x := ⟨x, hx, rfl⟩
    simp only [dif_pos h]
    have hk : x⁻¹ * h.choose ∈ K := by simp [K, MonoidHom.mem_ker, h.choose_spec.2]
    have := (hθ ⟨_, hk⟩).1 (hcon ⟨_, hk⟩ (H.mul_mem (H.inv_mem hx) h.choose_spec.1))
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm

/-! ### Crossed homomorphisms without fixed point -/

/-- On a free group of rank at least two every action on a nonzero space has a crossed
homomorphism without a fixed point. -/
theorem exists_crossed_freeGroup [FiniteDimensional ℂ V] [Nontrivial V] {a b : α} (hab : a ≠ b)
    (T : FreeGroup α →* (V ≃ₗ[ℂ] V)) :
    ∃ c : FreeGroup α → V, (∀ x y, c (x * y) = c x + T x (c y)) ∧
      ¬ ∃ u, ∀ x, T x u + c x = u := by
  classical
  let δ : V →ₗ[ℂ] V × V :=
    (LinearMap.id - (T (FreeGroup.of a)).toLinearMap).prod
      (LinearMap.id - (T (FreeGroup.of b)).toLinearMap)
  have hδ : ¬ Surjective δ := fun h => by
    have h1 := LinearMap.finrank_le_finrank_of_surjective (f := δ) h
    rw [Module.finrank_prod] at h1
    have h2 := Module.finrank_pos (R := ℂ) (M := V)
    omega
  obtain ⟨⟨y, z⟩, hyz⟩ := not_forall.1 hδ
  let v : α → V := Pi.single a y + Pi.single b z
  refine ⟨crossed T v, crossed_mul v, fun ⟨u, hu⟩ => hyz ⟨u, ?_⟩⟩
  have ha := hu (FreeGroup.of a)
  have hb := hu (FreeGroup.of b)
  simp only [crossed_of, v, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab,
    Pi.single_eq_of_ne hab.symm, add_zero, zero_add] at ha hb
  simp [δ, LinearMap.prod_apply, sub_eq_iff_eq_add', ha, hb]

/-- On a surface group of genus at least two, an action in which the first and the last
generator `aᵢ` fix only zero has a crossed homomorphism without a fixed point on any subgroup
containing the last handle. -/
theorem exists_crossed_surface [FiniteDimensional ℂ V] [Nontrivial V] {g : ℕ} (hg : 2 ≤ g)
    (T : PresentedGroup ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* (V ≃ₗ[ℂ] V))
    (hfix : ∀ (i : Fin g) (w : V), T (PresentedGroup.of (Sum.inl i)) w = w → w = 0) :
    ∃ c : PresentedGroup ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) → V,
      (∀ x y, c (x * y) = c x + T x (c y)) ∧
      ∀ H : Subgroup (PresentedGroup ({surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g)))),
        PresentedGroup.of (Sum.inl ⟨g - 1, by omega⟩) ∈ H →
        PresentedGroup.of (Sum.inr ⟨g - 1, by omega⟩) ∈ H → ¬ ∃ u, ∀ x ∈ H, T x u + c x = u := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  let P : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) →*
      PresentedGroup ({surfaceRelator (n + 1)} : Set (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)))) :=
    PresentedGroup.mk _
  let R : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) →* (V ≃ₗ[ℂ] V) := T.comp P
  have hPr : P (surfaceRelator (n + 1)) = 1 := PresentedGroup.one_of_mem (Set.mem_singleton _)
  have hRr : R (surfaceRelator (n + 1)) = 1 := by simp [R, hPr]
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  let last : Fin (n + 1) := ⟨n + 1 - 1, by omega⟩
  have hlast : last ≠ 0 := by simp [Fin.ext_iff, last]; omega
  let L := crossedLinear R (surfaceRelator (n + 1))
  have hsurj : ∀ y : V, ∃ u : V, L (Pi.single (Sum.inr 0) u) = y := by
    let u₀ : V →ₗ[ℂ] V := L.comp (LinearMap.single ℂ (fun _ => V) (Sum.inr 0))
    suffices h : Injective u₀ from LinearMap.surjective_of_injective h
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    let a := FreeGroup.of (Sum.inl (0 : Fin (n + 1)) : Fin (n + 1) ⊕ Fin (n + 1))
    let b := FreeGroup.of (Sum.inr (0 : Fin (n + 1)) : Fin (n + 1) ⊕ Fin (n + 1))
    let v : Fin (n + 1) ⊕ Fin (n + 1) → V := Pi.single (Sum.inr 0) u
    have hv : crossed R v (surfaceRelator (n + 1)) = 0 := hu
    rw [surfaceRelator_succ, crossed_mul] at hv
    rw [crossed_prod_eq_zero (R := R) v (l := List.ofFn _)] at hv
    swap
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      refine crossed_commutator_eq_zero v ?_ ?_ <;> simp [v, Fin.succ_ne_zero]
    rw [map_zero, add_zero] at hv
    have e : R a u = R (a * b * a⁻¹ * b⁻¹) u := by
      have : crossed R v (a * b * a⁻¹ * b⁻¹) = R a u - R (a * b * a⁻¹ * b⁻¹) u := by
        simp [crossed_mul, crossed_inv, a, b, v, sub_eq_add_neg, map_mul, LinearEquiv.mul_apply]
      exact sub_eq_zero.1 (this.symm.trans hv)
    have hb : R a (R b⁻¹ u) = R b⁻¹ u := by
      have e' : R (a⁻¹ * (a * b * a⁻¹ * b⁻¹)) u = u := by
        rw [map_mul, LinearEquiv.mul_apply, ← e, ← LinearEquiv.mul_apply, ← map_mul,
          inv_mul_cancel, map_one]
        rfl
      have e'' : R (b * a⁻¹) (R b⁻¹ u) = u := by
        rw [← LinearEquiv.mul_apply, ← map_mul]
        convert e' using 3
        group
      have := congrArg (fun y => R b⁻¹ y) e''
      simp only [← LinearEquiv.mul_apply, ← map_mul] at this
      have e3 : R (a⁻¹ * b⁻¹) u = R b⁻¹ u := by convert this using 3; group
      conv_lhs => rw [← e3, ← LinearEquiv.mul_apply, ← map_mul]
      congr 2
      group
    have h0 : R b⁻¹ u = 0 := hfix 0 _ hb
    simpa using h0
  obtain ⟨u, hu⟩ := hsurj (-L (Pi.single (Sum.inr last) w))
  let v : Fin (n + 1) ⊕ Fin (n + 1) → V := Pi.single (Sum.inr last) w + Pi.single (Sum.inr 0) u
  have hLv : crossed R v (surfaceRelator (n + 1)) = 0 := by
    show L v = 0
    simp only [v, map_add, hu, add_neg_cancel]
  let ρ₀ : PresentedGroup ({surfaceRelator (n + 1)} : Set (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))))
      →* ((V × ℂ) ≃ₗ[ℂ] (V × ℂ)) :=
    PresentedGroup.toGroup (f := fun x => affine (R (FreeGroup.of x)) (v x)) fun r hr => by
      rw [Set.mem_singleton_iff.1 hr, lift_affine_eq, hLv, hRr, affine_one]
  have hρ₀ : ∀ z, ρ₀ (P z) = affine (R z) (crossed R v z) := fun z => by
    rw [← lift_affine_eq]
    induction z using FreeGroup.induction_on with
    | C1 => simp
    | of a => exact (PresentedGroup.toGroup.of _).trans (FreeGroup.lift_apply_of).symm
    | inv_of a h => simp [map_inv, h]
    | mul x y hx hy => simp [map_mul, hx, hy]
  have hform : ∀ x, ∃ c, ρ₀ x = affine (T x) c := fun x => by
    obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ x
    exact ⟨_, hρ₀ z⟩
  choose c hc using hform
  refine ⟨c, fun x y => ?_, fun H ha hb ⟨u, hu⟩ => ?_⟩
  · have := congrArg (fun e : (V × ℂ) ≃ₗ[ℂ] (V × ℂ) => (e (0, 1)).1)
      ((hc (x * y)).symm.trans (map_mul ρ₀ x y))
    simpa [hc x, hc y, affine_mul, add_comm] using this
  · have hcv : ∀ i, c (PresentedGroup.of i) = v i := fun i => by
      have h1 := (hc (PresentedGroup.of i)).symm.trans (PresentedGroup.toGroup.of _)
      simpa using congrArg (fun e : (V × ℂ) ≃ₗ[ℂ] (V × ℂ) => (e (0, 1)).1) h1
    have hl0 : (Sum.inr last : Fin (n + 1) ⊕ Fin (n + 1)) ≠ Sum.inr 0 := by simp [hlast]
    have hqa := hu _ ha
    rw [hcv] at hqa
    simp only [v, last, Pi.add_apply, Pi.single_eq_of_ne Sum.inl_ne_inr, add_zero] at hqa
    have hu0 : u = 0 := hfix _ _ hqa
    have hqb := hu _ hb
    rw [hcv] at hqb
    simp only [hu0, map_zero, zero_add] at hqb
    refine hw ?_
    rw [← hqb]
    simp only [v, Pi.add_apply, last, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne hl0, add_zero]

end Surface.FiniteOrderSimple
