/-
Subgroups of index two of surface groups.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.SurfaceSymmetry
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Subgroups of index two of surface groups

A subgroup of index two of a nonorientable surface group whose homomorphisms to the group of order
two lift to the integers contains no generator: a generator in it gives torsion in its
abelianisation.  A subgroup of index two of an orientable surface group cannot have primitives of
all restricted cup products: the transfer of the defect would be two on a product of commutators.

## Main results

* `LowDimensionalTopology.IBundle.forall_notMem_of_index_two`: the orientable double cover.
* `LowDimensionalTopology.IBundle.exists_lift_of_surjective`: homomorphisms to the group of order two lift.
* `LowDimensionalTopology.IBundle.exists_isPrimitive_of_cupPairing_eq_zero`: zero pairing gives a primitive.
* `LowDimensionalTopology.IBundle.false_of_index_two_orientable`: no index two with all primitives.
-/

open Port.SurfaceWord LowDimensionalTopology.BoundarySign LowDimensionalTopology.ListedGroup Subgroup
open scoped commutatorElement

namespace LowDimensionalTopology.IBundle

section Squares

variable {k : ℕ} {S : Type*} [Group S] {π : FreeGroup (Fin k) →* S}

/-- The orientable double cover is the only subgroup of index two whose homomorphisms to the group
of order two lift to the integers: no generator lies in it. -/
theorem forall_notMem_of_index_two (hπ : Function.Surjective π)
    (hker : π.ker = normalClosure {squaresWord k}) {H : Subgroup S} (hH : H.index = 2)
    (hlift : ∀ f : H →* Multiplicative (ZMod 2), ∃ F : H →* Multiplicative ℤ,
      ∀ h, f h = Multiplicative.ofAdd ((F h).toAdd : ZMod 2)) (i : Fin k) :
    π (FreeGroup.of i) ∉ H := by
  classical
  intro hi
  have : H.Normal := Subgroup.normal_of_index_eq_two hH
  -- a generator outside
  obtain ⟨j, hj⟩ : ∃ j, π (FreeGroup.of j) ∉ H := by
    by_contra! hall
    have htop : H = ⊤ := (Subgroup.eq_top_iff' H).2 fun x => by
      obtain ⟨u, rfl⟩ := hπ x
      induction u using FreeGroup.induction_on with
      | C1 => simp
      | of x => exact hall x
      | inv_of x hx => rw [map_inv]; exact H.inv_mem hx
      | mul u v hu hv => rw [map_mul]; exact H.mul_mem hu hv
    rw [htop, index_top] at hH
    omega
  -- the action on two copies of the group of order two
  let E : Type := ZMod 2 × ZMod 2
  let g : Fin k → Equiv.Perm E := fun l =>
    if π (FreeGroup.of l) ∈ H then
        { toFun := fun p => (p.1 + if l = i ∧ p.2 = 0 then 1 else 0, p.2)
          invFun := fun p => (p.1 - if l = i ∧ p.2 = 0 then 1 else 0, p.2)
          left_inv := fun p => by simp
          right_inv := fun p => by simp }
    else Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)
  have hg : ∀ l (p : E), g l p = if π (FreeGroup.of l) ∈ H then
      (p.1 + (if l = i ∧ p.2 = 0 then 1 else 0), p.2) else (p.1, p.2 + 1) := fun l p => by
    by_cases h : π (FreeGroup.of l) ∈ H
    · simp [g, h]
    · simp [g, h]; rfl
  have hz : ∀ z : ZMod 2, z + z = 0 := by decide
  have hsq : ∀ l, g l * g l = 1 := fun l => Equiv.ext fun p => by
    rw [Equiv.Perm.mul_apply, hg, hg]
    by_cases h : π (FreeGroup.of l) ∈ H <;> simp [h, add_assoc, hz]
  have hle : π.ker ≤ (FreeGroup.lift g).ker := by
    rw [hker]
    refine normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    rw [SetLike.mem_coe, MonoidHom.mem_ker, squaresWord, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx
    rw [Function.comp_apply, map_pow, FreeGroup.lift_apply_of, pow_two, hsq]
  let Ψ : S →* Equiv.Perm E := π.liftOfSurjective hπ ⟨_, hle⟩
  have hΨ : ∀ u, Ψ (π u) = FreeGroup.lift g u := fun u =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_, hle⟩ _
  have hmul2 : ∀ {a b : S}, a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) :=
    Subgroup.mul_mem_iff_of_index_two hH
  -- each element translates, and moves the layers exactly outside the subgroup
  have hshape : ∀ s, ∃ u : ZMod 2 → ZMod 2, ∀ p : E,
      Ψ s p = (p.1 + u p.2, p.2 + if s ∈ H then 0 else 1) := fun s => by
    obtain ⟨w, rfl⟩ := hπ s
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨fun _ => 0, fun p => by simp⟩
    | of l =>
      rw [hΨ, FreeGroup.lift_apply_of]
      by_cases h : π (FreeGroup.of l) ∈ H
      · exact ⟨fun b => if l = i ∧ b = 0 then 1 else 0, fun p => by simp [hg, h]⟩
      · exact ⟨fun _ => 0, fun p => by simp [hg, h]⟩
    | inv_of l _ =>
      rw [map_inv π, map_inv Ψ, hΨ, FreeGroup.lift_apply_of,
        inv_eq_of_mul_eq_one_right (hsq l)]
      by_cases h : π (FreeGroup.of l) ∈ H
      · exact ⟨fun b => if l = i ∧ b = 0 then 1 else 0, fun p => by simp [hg, h]⟩
      · exact ⟨fun _ => 0, fun p => by simp [hg, h]⟩
    | mul a b ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      refine ⟨fun c => v c + u (c + if π b ∈ H then 0 else 1), fun p => ?_⟩
      rw [map_mul π, map_mul Ψ, Equiv.Perm.mul_apply, hv, hu]
      refine Prod.ext (by simp [add_assoc]) ?_
      by_cases h1 : π a ∈ H <;> by_cases h2 : π b ∈ H <;>
        simp [hmul2, h1, h2, add_assoc, hz]
  -- the first coordinate on the layer zero
  let f : H →* Multiplicative (ZMod 2) :=
    MonoidHom.mk' (fun h => Multiplicative.ofAdd (Ψ (h : S) (0, 0)).1) fun a b => by
      obtain ⟨u, hu⟩ := hshape a
      obtain ⟨v, hv⟩ := hshape b
      rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, ← ofAdd_add, hv, hu, hu]
      simp [add_comm]
  obtain ⟨F, hF⟩ := hlift f
  -- the relation and its conjugate
  set t := π (FreeGroup.of j) with ht
  let sq : Fin k → H := fun l => ⟨π (FreeGroup.of l) * π (FreeGroup.of l), hmul2.2 Iff.rfl⟩
  let cj : H →* H :=
    MonoidHom.mk' (fun h => ⟨t * (h : S) * t⁻¹, (inferInstance : H.Normal).conj_mem _ h.2 t⟩)
      fun a b => Subtype.ext (by simp)
  have hrel : π (squaresWord k) = 1 :=
    MonoidHom.mem_ker.1 (by rw [hker]; exact subset_normalClosure rfl)
  have hprod : (List.ofFn sq).prod = 1 := H.subtype_injective (by
    rw [map_list_prod, List.map_ofFn, map_one, ← hrel,
      squaresWord, map_list_prod, List.map_ofFn]
    congr 2
    funext l
    simp [sq, pow_two])
  let D : Fin k → ℤ := fun l => (F (sq l)).toAdd - (F (cj (sq l))).toAdd
  have hD : (List.ofFn D).sum = 0 := by
    have h1 : ∀ φ : H →* Multiplicative ℤ, (List.ofFn fun l => (φ (sq l)).toAdd).sum = 0 :=
      fun φ => by
        have h := congrArg Multiplicative.toAdd (congrArg φ hprod)
        rw [map_list_prod, List.map_ofFn, toAdd_list_sum, List.map_ofFn, map_one, toAdd_one] at h
        exact h
    have hsub : (List.ofFn D).sum =
        (List.ofFn fun l => (F (sq l)).toAdd).sum -
          (List.ofFn fun l => ((F.comp cj) (sq l)).toAdd).sum := by
      simp [D, List.sum_ofFn, Finset.sum_sub_distrib]
    rw [hsub, h1, h1, sub_zero]
  let d : Fin k → ℤ := fun l => if h : π (FreeGroup.of l) ∈ H then
    (F ⟨_, h⟩).toAdd - (F (cj ⟨_, h⟩)).toAdd else 0
  have hD2 : ∀ l, D l = 2 * d l := fun l => by
    by_cases h : π (FreeGroup.of l) ∈ H
    · have e : sq l = ⟨_, h⟩ * ⟨_, h⟩ := rfl
      simp only [D, d, dif_pos h, e, map_mul, toAdd_mul]
      ring
    · obtain ⟨m, hm⟩ : ∃ m : H, t = π (FreeGroup.of l) * m :=
        ⟨⟨(π (FreeGroup.of l))⁻¹ * t, hmul2.2 (iff_of_false (fun hc => h (by simpa using hc)) hj)⟩,
          by simp⟩
      let a := π (FreeGroup.of l)
      let cl : H →* H :=
        MonoidHom.mk' (fun h => ⟨a * (h : S) * a⁻¹, (inferInstance : H.Normal).conj_mem _ h.2 a⟩)
          fun x y => Subtype.ext (by simp)
      have hfix : cl (sq l) = sq l := Subtype.ext (by simp [cl, sq, a]; group)
      have he : cj (sq l) = cl (m * sq l * m⁻¹) := Subtype.ext (by
        simp [cj, cl, sq, a, hm]; group)
      have hc : F (cj (sq l)) = F (sq l) := by
        rw [he, map_mul cl, map_mul cl, map_inv cl, map_mul, map_mul, map_inv, hfix,
          mul_comm (F (cl m)), mul_inv_cancel_right]
      simp [D, d, dif_neg h, hc]
  have hd0 : (List.ofFn d).sum = 0 := by
    simp only [List.sum_ofFn, hD2, ← Finset.mul_sum] at hD
    rw [List.sum_ofFn]
    omega
  -- modulo two only the generator `i` counts
  have hFf : ∀ h : H, (((F h).toAdd : ℤ) : ZMod 2) = (Ψ (h : S) (0, 0)).1 := fun h =>
    (congrArg Multiplicative.toAdd (hF h)).symm
  have hmod : ∀ l, ((d l : ℤ) : ZMod 2) = if l = i then 1 else 0 := fun l => by
    by_cases h : π (FreeGroup.of l) ∈ H
    · have ht2 : Ψ t⁻¹ = Ψ t := by
        rw [map_inv, ht, hΨ, FreeGroup.lift_apply_of]
        exact inv_eq_of_mul_eq_one_right (hsq j)
      simp only [d, dif_pos h, Int.cast_sub, hFf]
      simp only [cj, MonoidHom.mk'_apply, map_mul, Equiv.Perm.mul_apply, ht2]
      have hj' : π (FreeGroup.of j) ∉ H := hj
      simp only [ht, hΨ, FreeGroup.lift_apply_of, hg, h, hj', if_true, if_false, zero_add,
        and_true]
      have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
      by_cases hl : l = i <;> simp [hl, h10]
    · have hl : l ≠ i := fun e => h (e ▸ hi)
      simp [d, dif_neg h, hl]
  have h2 : (((List.ofFn d).sum : ℤ) : ZMod 2) = 1 := by
    rw [List.sum_ofFn, Int.cast_sum]
    simp [hmod]
  rw [hd0] at h2
  simp at h2

end Squares

section Orientable

variable {g : ℕ} {S : Type*} [Group S] {π : FreeGroup (Fin g × Fin 2) →* S}
  (hπ : Function.Surjective π) (hker : π.ker = normalClosure {orientableWord g})

include hπ hker in
/-- **Homomorphisms of an orientable surface group to the group of order two lift to the
integers.** -/
theorem exists_lift_of_surjective (f : S →* Multiplicative (ZMod 2)) :
    ∃ F : S →* Multiplicative ℤ, ∀ h, f h = Multiplicative.ofAdd ((F h).toAdd : ZMod 2) := by
  let v : FreeGroup (Fin g × Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun x => Multiplicative.ofAdd (((f (π (.of x))).toAdd).val : ℤ)
  have hle : π.ker ≤ v.ker := by
    rw [hker]
    refine normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    rw [SetLike.mem_coe, MonoidHom.mem_ker, orientableWord, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Function.comp_apply, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
      mul_comm]
  refine ⟨π.liftOfSurjective hπ ⟨v, hle⟩, fun h => ?_⟩
  obtain ⟨u, rfl⟩ := hπ h
  rw [show π.liftOfSurjective hπ ⟨v, hle⟩ (π u) = v u from
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨v, hle⟩ _]
  refine DFunLike.congr_fun (FreeGroup.ext_hom (f.comp π)
    ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp v) fun x => ?_) u
  simp [v]

include hπ hker in
/-- **A pairing that vanishes gives a primitive**, when some pairing does not vanish. -/
theorem exists_isPrimitive_of_cupPairing_eq_zero {T U : List (List ℕ)} {s : List Bool}
    (hb : boundsTest T s U = true) {l : ℕ → ℕ → S} (hl : IsLabelling U l)
    (hne : ∃ c e, cupPairing T s U l c e ≠ 0) {c e : S →* Multiplicative ℤ}
    (h0 : cupPairing T s U l c e = 0) :
    ∃ φ, IsPrimitive (fun a b => (cup c e a b : ℚ)) φ := by
  obtain ⟨c', e', hne⟩ := hne
  obtain ⟨k, hk⟩ := exists_heisenberg_cup π c e
  obtain ⟨k', hk'⟩ := exists_heisenberg_cup π c' e'
  set r := orientableWord g
  obtain ⟨ψ, hψ⟩ := exists_isPrimitive_of_relator hπ hker
    (w := fun a b => ((k' r * cup c e a b - k r * cup c' e' a b : ℤ) : ℚ))
    (k := fun u => ((k' r * k u - k r * k' u : ℤ) : ℚ))
    (fun a => by simp [cup]) (fun a => by simp [cup])
    (fun u v => by rw [hk, hk']; push_cast; ring)
    (by push_cast; ring)
  have h := chainValue_eq_of_primitive (w := fun _ _ => (0 : ℤ))
    (w' := fun a b => k' r * cup c e a b - k r * cup c' e' a b) (φ := ψ) hb hl
    (by simpa using hψ)
  have hlin : chainValue T s U l (fun a b => k' r * cup c e a b - k r * cup c' e' a b) =
      k' r * cupPairing T s U l c e - k r * cupPairing T s U l c' e' := by
    simp only [cupPairing, chainValue]
    induction signedFaces T s with
    | nil => simp [chainEval]
    | cons q C ih =>
      simp only [chainEval, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      cases U.any fun v => decide (v = q.1)
      · simp
      · simp; ring
  have hz : chainValue T s U l (fun _ _ => (0 : ℤ)) = 0 := by
    simp only [chainValue]
    induction signedFaces T s with
    | nil => rfl
    | cons q C ih =>
      simp only [chainEval, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      cases U.any fun v => decide (v = q.1) <;> simp
  rw [hlin, hz, h0] at h
  have hkr : k r = 0 := by
    rcases mul_eq_zero.1 (show k r * cupPairing T s U l c' e' = 0 by linarith) with h' | h'
    exacts [h', absurd h' hne]
  exact exists_isPrimitive_of_relator hπ hker (w := fun a b => (cup c e a b : ℚ))
    (k := fun u => (k u : ℚ)) (fun a => by simp [cup]) (fun a => by simp [cup])
    (fun u v => by rw [hk]; push_cast; ring) (by exact_mod_cast hkr)

include hπ hker in
/-- **An orientable surface group of positive genus has no subgroup of index two with primitives
of all restricted cup products.** -/
theorem false_of_index_two_orientable (hg : g ≠ 0) {H : Subgroup S} (hH : H.index = 2)
    (hprim : ∀ c e : S →* Multiplicative ℤ,
      ∃ φ : H → ℚ, IsPrimitive (fun a b : H => (cup c e (a : S) b : ℚ)) φ) : False := by
  classical
  let i₀ : Fin g := ⟨0, Nat.pos_of_ne_zero hg⟩
  have hcoord : ∀ b : Fin 2, ∃ c : S →* Multiplicative ℤ, ∀ x, (c (π (.of x))).toAdd =
      if x = (i₀, b) then 1 else 0 := fun b => by
    let v : FreeGroup (Fin g × Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift fun x => Multiplicative.ofAdd (if x = (i₀, b) then 1 else 0)
    have hle : π.ker ≤ v.ker := by
      rw [hker]
      refine normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
      rw [SetLike.mem_coe, MonoidHom.mem_ker, orientableWord, map_list_prod, List.map_ofFn]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      rw [Function.comp_apply, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
        mul_comm]
    refine ⟨π.liftOfSurjective hπ ⟨v, hle⟩, fun x => ?_⟩
    rw [show π.liftOfSurjective hπ ⟨v, hle⟩ (π (.of x)) = v (.of x) from
      MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨v, hle⟩ _]
    simp [v]
  obtain ⟨c, hc⟩ := hcoord 0
  obtain ⟨e, he⟩ := hcoord 1
  obtain ⟨k, hk⟩ := exists_heisenberg_cup π c e
  obtain ⟨φ, hφ⟩ := hprim c e
  have hk1 : k 1 = 0 := by
    have h := hk 1 1
    simp [cup] at h
    omega
  have hkinv : ∀ u, k u⁻¹ = -k u + (c (π u)).toAdd * (e (π u)).toAdd := fun u => by
    have h := hk u u⁻¹
    rw [mul_inv_cancel, hk1] at h
    simp [cup] at h
    linarith
  have hkcomm : ∀ u v, k ⁅u, v⁆ =
      (c (π u)).toAdd * (e (π v)).toAdd - (c (π v)).toAdd * (e (π u)).toAdd := fun u v => by
    rw [commutatorElement_def, hk, hk, hk, hkinv, hkinv]
    simp [cup]
    ring
  -- the relator has value one
  have hkr : k (orientableWord g) = 1 := by
    have key : ∀ L : List (Fin g), k (L.map fun i =>
        ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆).prod =
          (L.map fun i => if i = i₀ then (1 : ℤ) else 0).sum := fun L => by
      induction L with
      | nil => simpa using hk1
      | cons i L ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, hk, ih, hkcomm,
          hc, he, hc, he]
        have : c (π ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆) = 1 := by
          rw [map_commutatorElement, map_commutatorElement,
            commutatorElement_eq_one_iff_mul_comm, mul_comm]
        simp only [cup, this, toAdd_one, zero_mul, add_zero]
        simp
    have h := key (List.finRange g)
    rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, List.sum_ofFn] at h
    simpa [orientableWord] using h
  -- the defect on the preimage and its transfer
  have hP : (H.comap π).index = 2 := (index_comap_of_surjective H hπ).trans hH
  have : (H.comap π).Normal := Subgroup.normal_of_index_eq_two hP
  obtain ⟨a, ha⟩ : ∃ a, a ∉ H.comap π := by
    by_contra! hall
    rw [show H.comap π = ⊤ from eq_top_iff.2 fun x _ => hall x, index_top] at hP
    omega
  let D : H.comap π →* Multiplicative ℚ :=
    MonoidHom.mk' (fun u => Multiplicative.ofAdd ((k u : ℚ) - φ ⟨π u, u.2⟩)) fun u v => by
      have h1 := hφ ⟨π u, u.2⟩ ⟨π v, v.2⟩
      have h2 : (k ((u : FreeGroup (Fin g × Fin 2)) * v) : ℚ) =
          k u + k v + (cup c e (π u) (π v) : ℚ) := by exact_mod_cast hk u v
      have h3 : φ ⟨π (u * v : FreeGroup (Fin g × Fin 2)), (u * v).2⟩ =
          φ (⟨π u, u.2⟩ * ⟨π v, v.2⟩) := congrArg φ (Subtype.ext (map_mul π _ _))
      rw [← ofAdd_add]
      simp only [Subgroup.coe_mul]
      rw [h3, h2]
      simp only at h1
      exact congrArg Multiplicative.ofAdd (by linarith)
  let τ : H.comap π →* H.comap π :=
    MonoidHom.mk' (fun u => ⟨a * u * a⁻¹, (inferInstance : (H.comap π).Normal).conj_mem _ u.2 a⟩)
      fun u v => Subtype.ext (by simp)
  obtain ⟨E, hE⟩ := exists_transfer_of_index_two hP ha (τ := τ) (fun _ => rfl) D
  have hr : π (orientableWord g) = 1 :=
    MonoidHom.mem_ker.1 (by rw [hker]; exact subset_normalClosure rfl)
  let rP : H.comap π := ⟨orientableWord g, by rw [mem_comap, hr]; exact H.one_mem⟩
  have hφ1 : φ 1 = 0 := by
    have h := hφ 1 1
    simp [cup] at h
    linarith
  have hconj : k (a * orientableWord g * a⁻¹) = 1 := by
    rw [hk, hk, hkinv, map_mul, hr, mul_one, hkr]
    simp [cup]
    ring
  have hD : ∀ u : H.comap π, π u = 1 → D u = Multiplicative.ofAdd (k u : ℚ) := fun u hu => by
    have : (⟨π u, u.2⟩ : H) = 1 := Subtype.ext hu
    simp [D, this, hφ1]
  have h2 : E (orientableWord g) = Multiplicative.ofAdd (2 : ℚ) := by
    rw [show orientableWord g = (rP : FreeGroup (Fin g × Fin 2)) from rfl, hE, hD rP hr,
      hD (τ rP) (by simp [τ, rP, hr]), ← ofAdd_add]
    simp only [τ, rP, MonoidHom.mk'_apply, hkr, hconj]
    norm_num
  have h1 : E (orientableWord g) = 1 := by
    rw [orientableWord, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    rw [Function.comp_apply, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
      mul_comm]
  rw [h1] at h2
  exact two_ne_zero (congrArg Multiplicative.toAdd h2).symm

end Orientable

end LowDimensionalTopology.IBundle
