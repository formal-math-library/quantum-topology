import Canon.Other.Proofs.Manifold.Surface.CombinatorialMap
import Canon.Other.Proofs.Lemmas.Manifold.PermOrbits
import Mathlib.Data.Fintype.Parity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod

/-!
# Mod 2 homology of combinatorial maps

The boundary maps of the cellular chain complex of a combinatorial map with coefficients in
`ZMod 2`, their ranks, and the Euler characteristic: it is even, at most `2`, and the first
homology has dimension `2g`.
-/

namespace Canon.CombinatorialMap

open Equiv Equiv.Perm
open scoped Classical

variable (m : CombinatorialMap)

theorem edgeOf_edgeFlip (d : m.Dart) : m.edgeOf (m.edgeFlip d) = m.edgeOf d :=
  Quotient.sound ((sameCycle_apply_left).mpr (SameCycle.refl _ _))

theorem vertexOf_rotation (d : m.Dart) : m.vertexOf (m.rotation d) = m.vertexOf d :=
  congrArg Sum.inl (Quotient.sound ((sameCycle_apply_left).mpr (SameCycle.refl _ _)))

theorem faceOf_facePerm (d : m.Dart) : m.faceOf (m.facePerm d) = m.faceOf d :=
  congrArg Sum.inl (Quotient.sound ((sameCycle_apply_left).mpr (SameCycle.refl _ _)))

theorem facePerm_apply (d : m.Dart) : m.facePerm d = m.rotation (m.edgeFlip d) := rfl

theorem vertexOf_facePerm (d : m.Dart) :
    m.vertexOf (m.facePerm d) = m.vertexOf (m.edgeFlip d) := by
  rw [facePerm_apply, vertexOf_rotation]

theorem edgeFlip_sq : m.edgeFlip * m.edgeFlip = 1 :=
  Equiv.ext m.edgeFlip_edgeFlip

/-- Two darts have the same edge if and only if they are equal or opposite. -/
theorem edgeOf_eq_iff {d e : m.Dart} :
    m.edgeOf d = m.edgeOf e ↔ d = e ∨ d = m.edgeFlip e := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (Quotient.exact h : SameCycle m.edgeFlip d e)
    rcases Int.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      simpa [zpow_add, ← two_mul, zpow_mul, pow_two, edgeFlip_sq] using hi
    · right
      have : m.edgeFlip d = e := by simpa [zpow_add, zpow_mul, pow_two, edgeFlip_sq] using hi
      rw [← this, m.edgeFlip_edgeFlip]
  · rintro (rfl | rfl)
    · rfl
    · exact m.edgeOf_edgeFlip e

theorem sum_dart_edge {M : Type*} [AddCommMonoid M] (f : m.Dart → M) (x : m.Dart) :
    (∑ d, if m.edgeOf d = m.edgeOf x then f d else 0) = f x + f (m.edgeFlip x) := by
  have : (Finset.univ.filter fun d => m.edgeOf d = m.edgeOf x) = {x, m.edgeFlip x} := by
    ext d; simp [edgeOf_eq_iff]
  rw [← Finset.sum_filter, this, Finset.sum_pair (m.edgeFlip_ne x).symm]

/-- A property of darts that is preserved by the rotation and by the edge involution holds for all
darts as soon as it holds for one. -/
theorem dart_induction {P : m.Dart → Prop} (hr : ∀ d, P d → P (m.rotation d))
    (hf : ∀ d, P d → P (m.edgeFlip d)) {d : m.Dart} (hd : P d) (e : m.Dart) : P e := by
  obtain ⟨g, hg, rfl⟩ := m.connected d e
  induction hg using Subgroup.closure_induction'' generalizing d with
  | one => exact hd
  | mem x hx =>
      rcases hx with rfl | rfl
      · exact hr _ hd
      · exact hf _ hd
  | inv_mem x hx =>
      have hinv : x⁻¹ = x ^ (orderOf x - 1) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ',
          Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
      rw [hinv]
      generalize orderOf x - 1 = n
      induction n with
      | zero => exact hd
      | succ n ih =>
          rw [pow_succ']
          rcases hx with rfl | rfl
          · exact hr _ ih
          · exact hf _ ih
  | mul x y _ _ hx hy => exact hx (hy hd)

/-- The boundary of a boundary is zero. -/
theorem edgeBoundary_faceBoundary (p : m.Face) (v : m.Vertex) :
    m.edgeBoundary (m.faceBoundary p) v = 0 := by
  unfold edgeBoundary faceBoundary
  calc _ = ∑ d, ∑ x, (if m.vertexOf d = v then
            (if m.faceOf x = p ∧ m.edgeOf x = m.edgeOf d then (1 : ZMod 2) else 0) else 0) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs <;> simp
    _ = ∑ x, (if m.faceOf x = p then ((if m.vertexOf x = v then (1 : ZMod 2) else 0) +
          (if m.vertexOf (m.edgeFlip x) = v then 1 else 0)) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : m.faceOf x = p
        · rw [if_pos h,
            ← m.sum_dart_edge (fun d => if m.vertexOf d = v then (1 : ZMod 2) else 0) x]
          refine Finset.sum_congr rfl fun d _ => ?_
          simp only [h, true_and, eq_comm (a := m.edgeOf x)]
          split_ifs <;> rfl
        · simp [h]
    _ = (∑ x, if m.faceOf x = p ∧ m.vertexOf x = v then (1 : ZMod 2) else 0) +
          ∑ x, if m.faceOf (m.facePerm x) = p ∧ m.vertexOf (m.facePerm x) = v then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [faceOf_facePerm, vertexOf_facePerm]
        by_cases h : m.faceOf x = p <;> simp [h]
    _ = 0 := by
        rw [Equiv.sum_comp m.facePerm
          (fun x => if m.faceOf x = p ∧ m.vertexOf x = v then (1 : ZMod 2) else 0)]
        exact CharTwo.add_self_eq_zero _

theorem add_self_pi {ι : Type*} (y : ι → ZMod 2) : y + y = 0 :=
  funext fun _ => CharTwo.add_self_eq_zero _

theorem nonempty_or_isolated (v : m.Vertex) :
    (∃ d, m.vertexOf d = v) ∨ IsEmpty m.Dart := by
  rcases v with q | h
  · induction q using Quotient.inductionOn with | _ d => exact Or.inl ⟨d, rfl⟩
  · exact Or.inr h.down

/-- The boundary map from 1-chains to 0-chains mod 2. -/
noncomputable def boundary₁ : (m.Edge → ZMod 2) →ₗ[ZMod 2] (m.Vertex → ZMod 2) where
  toFun x := m.edgeBoundary x
  map_add' x y := by
    funext v
    simp only [edgeBoundary, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  map_smul' c x := by
    funext v
    simp only [edgeBoundary, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp

/-- The boundary map from 2-chains to 1-chains mod 2. -/
noncomputable def boundary₂ : (m.Face → ZMod 2) →ₗ[ZMod 2] (m.Edge → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) m.faceBoundary

theorem boundary₁_apply (x : m.Edge → ZMod 2) (v : m.Vertex) :
    m.boundary₁ x v = m.edgeBoundary x v := rfl

theorem boundary₂_single (p : m.Face) :
    m.boundary₂ (Pi.single p 1) = m.faceBoundary p := by
  simp [boundary₂]

theorem boundary₂_apply_edgeOf (c : m.Face → ZMod 2) (x : m.Dart) :
    m.boundary₂ c (m.edgeOf x) = c (m.faceOf x) + c (m.faceOf (m.edgeFlip x)) := by
  simp only [boundary₂, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, faceBoundary, Finset.mul_sum]
  rw [Finset.sum_comm, ← m.sum_dart_edge (fun d => c (m.faceOf d)) x]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : m.edgeOf d = m.edgeOf x <;> simp [h]

theorem boundary₁_comp_boundary₂ (c : m.Face → ZMod 2) : m.boundary₁ (m.boundary₂ c) = 0 := by
  simp only [boundary₂, Fintype.linearCombination_apply, map_sum, map_smul]
  refine Finset.sum_eq_zero fun p _ => ?_
  have : m.boundary₁ (m.faceBoundary p) = 0 := funext fun v => m.edgeBoundary_faceBoundary p v
  simp [this]

theorem range_boundary₂_le : LinearMap.range m.boundary₂ ≤ LinearMap.ker m.boundary₁ := by
  rintro _ ⟨c, rfl⟩
  exact m.boundary₁_comp_boundary₂ c

theorem sum_edgeBoundary (x : m.Edge → ZMod 2) : ∑ v, m.edgeBoundary x v = 0 := by
  simp only [edgeBoundary]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.sum_involution (fun d _ => m.edgeFlip d) (fun d _ => ?_)
    (fun d _ _ => m.edgeFlip_ne d) (fun d _ => Finset.mem_univ _)
    (fun d _ => m.edgeFlip_edgeFlip d)
  rw [edgeOf_edgeFlip]
  exact CharTwo.add_self_eq_zero _

theorem boundary₁_single (x : m.Dart) :
    m.boundary₁ (Pi.single (m.edgeOf x) 1) =
      Pi.single (m.vertexOf x) 1 + Pi.single (m.vertexOf (m.edgeFlip x)) 1 := by
  funext v
  rw [boundary₁_apply, edgeBoundary, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  rw [show (if v = m.vertexOf x then (1 : ZMod 2) else 0) = if m.vertexOf x = v then 1 else 0 by
      simp only [eq_comm],
    show (if v = m.vertexOf (m.edgeFlip x) then (1 : ZMod 2) else 0) =
      if m.vertexOf (m.edgeFlip x) = v then 1 else 0 by simp only [eq_comm],
    ← m.sum_dart_edge (fun d => if m.vertexOf d = v then (1 : ZMod 2) else 0) x]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Pi.single_apply]
  split_ifs <;> rfl

/-- The sum of the values of a 0-chain. -/
noncomputable def augmentation : (m.Vertex → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ v, LinearMap.proj v

theorem augmentation_apply (y : m.Vertex → ZMod 2) : m.augmentation y = ∑ v, y v := by
  simp [augmentation]

/-- By connectedness, every even 0-chain is a boundary. -/
theorem range_boundary₁ : LinearMap.range m.boundary₁ = LinearMap.ker m.augmentation := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact (m.augmentation_apply _).trans (m.sum_edgeBoundary x)
  intro y hy
  have hy' : ∑ v, y v = 0 := (m.augmentation_apply y).symm.trans hy
  by_cases hD : IsEmpty m.Dart
  · have : Subsingleton m.Vertex := by
      refine ⟨fun a b => ?_⟩
      rcases a with a | a
      · exact a.inductionOn fun d => isEmptyElim d
      rcases b with b | b
      · exact b.inductionOn fun d => isEmptyElim d
      cases a
      cases b
      rfl
    have : y = 0 := by
      funext v
      rw [Fintype.sum_subsingleton _ v] at hy'
      exact hy'
    rw [this]
    exact zero_mem _
  · obtain ⟨d₀⟩ := not_isEmpty_iff.mp hD
    have key : ∀ d, (Pi.single (m.vertexOf d₀) 1 + Pi.single (m.vertexOf d) 1 :
        m.Vertex → ZMod 2) ∈ LinearMap.range m.boundary₁ := by
      refine m.dart_induction (P := fun d => (Pi.single (m.vertexOf d₀) 1 +
        Pi.single (m.vertexOf d) 1 : m.Vertex → ZMod 2) ∈ LinearMap.range m.boundary₁)
        (fun d hd => by rwa [vertexOf_rotation]) (fun d hd => ?_) (d := d₀) ?_
      · have h2 := add_mem hd (LinearMap.mem_range_self m.boundary₁ (Pi.single (m.edgeOf d) 1))
        rw [boundary₁_single, add_assoc, ← add_assoc (Pi.single (m.vertexOf d) 1),
          add_self_pi, zero_add] at h2
        exact h2
      · rw [add_self_pi]
        exact zero_mem _
    have hsum : y = ∑ v, y v • (Pi.single (m.vertexOf d₀) 1 + Pi.single v 1 :
        m.Vertex → ZMod 2) := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hy', zero_smul, zero_add]
      exact (pi_eq_sum_univ' y)
    rw [hsum]
    refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
    obtain ⟨d, rfl⟩ := (m.nonempty_or_isolated v).resolve_right hD
    exact key d

theorem finrank_range_boundary₁ :
    Module.finrank (ZMod 2) (LinearMap.range m.boundary₁) + 1 = Nat.card m.Vertex := by
  obtain ⟨v⟩ : Nonempty m.Vertex := by
    by_cases hD : IsEmpty m.Dart
    · exact ⟨Sum.inr ⟨hD⟩⟩
    · exact (not_isEmpty_iff.mp hD).map m.vertexOf
  have hsurj : Function.Surjective m.augmentation := fun a => ⟨Pi.single v a, by
    simp [augmentation_apply]⟩
  have := m.augmentation.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_pi] at this
  rw [range_boundary₁, Nat.card_eq_fintype_card]
  omega

/-- By connectedness, the only nonzero 2-cycle is the sum of all faces. -/
theorem ker_boundary₂ :
    LinearMap.ker m.boundary₂ = Submodule.span (ZMod 2) {fun _ : m.Face => (1 : ZMod 2)} := by
  refine le_antisymm (fun c hc => ?_) ?_
  · by_cases hD : IsEmpty m.Dart
    · refine Submodule.mem_span_singleton.mpr ⟨c (Sum.inr ⟨hD⟩), funext fun p => ?_⟩
      rcases p with p | p
      · exact p.inductionOn fun d => isEmptyElim d
      · simp
    · obtain ⟨d₀⟩ := not_isEmpty_iff.mp hD
      have hflip : ∀ d, c (m.faceOf (m.edgeFlip d)) = c (m.faceOf d) := fun d => by
        have h := congrFun (show m.boundary₂ c = 0 from hc) (m.edgeOf d)
        rw [boundary₂_apply_edgeOf, Pi.zero_apply] at h
        exact (CharTwo.add_eq_zero.mp h).symm
      have hall : ∀ d, c (m.faceOf d) = c (m.faceOf d₀) := by
        refine m.dart_induction (P := fun d => c (m.faceOf d) = c (m.faceOf d₀))
          (fun d hd => ?_) (fun d hd => (hflip d).trans hd) (d := d₀) rfl
        have : m.rotation d = m.facePerm (m.edgeFlip d) := by
          rw [facePerm_apply, m.edgeFlip_edgeFlip]
        rw [this, faceOf_facePerm, hflip, hd]
      refine Submodule.mem_span_singleton.mpr ⟨c (m.faceOf d₀), funext fun p => ?_⟩
      rcases p with p | p
      · induction p using Quotient.inductionOn with
        | _ d =>
          simp only [Pi.smul_apply, smul_eq_mul, mul_one]
          exact (hall d).symm
      · exact absurd p.down hD
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    show m.boundary₂ _ = 0
    funext e
    induction e using Quotient.inductionOn with
    | _ d =>
      rw [show Quotient.mk _ d = m.edgeOf d from rfl, boundary₂_apply_edgeOf]
      exact CharTwo.add_self_eq_zero _

theorem finrank_range_boundary₂ :
    Module.finrank (ZMod 2) (LinearMap.range m.boundary₂) + 1 = Nat.card m.Face := by
  obtain ⟨p⟩ : Nonempty m.Face := by
    by_cases hD : IsEmpty m.Dart
    · exact ⟨Sum.inr ⟨hD⟩⟩
    · exact (not_isEmpty_iff.mp hD).map m.faceOf
  have hne : (fun _ : m.Face => (1 : ZMod 2)) ≠ 0 := fun h => one_ne_zero (congrFun h p)
  have := m.boundary₂.finrank_range_add_finrank_ker
  rw [ker_boundary₂, finrank_span_singleton hne, Module.finrank_pi] at this
  rwa [Nat.card_eq_fintype_card]

theorem finrank_ker_boundary₁ :
    Module.finrank (ZMod 2) (LinearMap.ker m.boundary₁) + Nat.card m.Vertex =
      Nat.card m.Edge + 1 := by
  have h := m.boundary₁.finrank_range_add_finrank_ker
  have h' := m.finrank_range_boundary₁
  rw [Module.finrank_pi, ← Nat.card_eq_fintype_card] at h
  omega

theorem eulerChar_le_two : m.eulerChar ≤ 2 := by
  have h := Submodule.finrank_mono m.range_boundary₂_le
  have h' := m.finrank_ker_boundary₁
  have h'' := m.finrank_range_boundary₂
  unfold eulerChar
  omega

theorem card_dart : Fintype.card m.Dart = 2 * Nat.card m.Edge := by
  rw [Nat.card_eq_fintype_card, mul_comm, ← Finset.card_univ,
    ← Finset.card_univ (α := m.Edge), ← smul_eq_mul,
    Finset.card_eq_sum_card_fiberwise (f := m.edgeOf) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _), ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Quotient.inductionOn with
  | _ d =>
    have : (Finset.univ.filter fun x => m.edgeOf x = m.edgeOf d) = {d, m.edgeFlip d} := by
      ext x; simp [edgeOf_eq_iff]
    exact (congrArg Finset.card this).trans (Finset.card_pair (m.edgeFlip_ne d).symm)

theorem even_eulerChar : Even m.eulerChar := by
  by_cases hD : IsEmpty m.Dart
  · have hV : Nat.card m.Vertex = 1 := by
      rw [Nat.card_sum, Nat.card_of_isEmpty, zero_add]
      have : Unique (PLift (IsEmpty m.Dart)) := ⟨⟨⟨hD⟩⟩, fun _ => rfl⟩
      exact Nat.card_unique
    have hF : Nat.card m.Face = 1 := by
      rw [Nat.card_sum, Nat.card_of_isEmpty, zero_add]
      have : Unique (PLift (IsEmpty m.Dart)) := ⟨⟨⟨hD⟩⟩, fun _ => rfl⟩
      exact Nat.card_unique
    have hE : Nat.card m.Edge = 0 := Nat.card_of_isEmpty
    rw [eulerChar, hV, hF, hE]
    decide
  · have hV : Nat.card m.Vertex = Nat.card (Quotient (SameCycle.setoid m.rotation)) := by
      rw [Nat.card_sum]
      have : IsEmpty (PLift (IsEmpty m.Dart)) := ⟨fun h => hD h.down⟩
      simp
    have hF : Nat.card m.Face = Nat.card (Quotient (SameCycle.setoid m.facePerm)) := by
      rw [Nat.card_sum]
      have : IsEmpty (PLift (IsEmpty m.Dart)) := ⟨fun h => hD h.down⟩
      simp
    have key : ∀ a b : ℕ, ((-1 : ℤˣ) ^ a = (-1) ^ b) → (Even a ↔ Even b) := fun a b hab => by
      rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
      · exact iff_of_true ha hb
      · rw [ha.neg_one_pow, hb.neg_one_pow] at hab
        exact absurd hab (by decide)
      · rw [ha.neg_one_pow, hb.neg_one_pow] at hab
        exact absurd hab (by decide)
      · exact iff_of_false (Nat.not_even_iff_odd.mpr ha) (Nat.not_even_iff_odd.mpr hb)
    have h := congrArg Equiv.Perm.sign (show m.facePerm = m.rotation * m.edgeFlip from rfl)
    simp only [map_mul, sign_eq_neg_one_pow_card_quotient, ← hV, ← hF, ← pow_add,
      card_dart] at h
    replace h := key _ _ h
    simp only [Nat.even_add, even_two_mul, true_iff] at h
    have hE : Nat.card (Quotient (SameCycle.setoid m.edgeFlip)) = Nat.card m.Edge := rfl
    rw [hE] at h
    simp only [eulerChar, Int.even_add, Int.even_sub, Int.even_coe_nat]
    tauto

/-- `V - E + F = 2 - 2g`. -/
theorem eulerChar_eq_two_sub : m.eulerChar = 2 - 2 * (m.genus : ℤ) := by
  obtain ⟨k, hk⟩ := m.even_eulerChar
  have := m.eulerChar_le_two
  rw [genus, Int.toNat_of_nonneg (by omega)]
  omega

/-- The first mod 2 homology of the surface has dimension `2g`. -/
theorem finrank_cycles_eq :
    Module.finrank (ZMod 2) (LinearMap.ker m.boundary₁) =
      Module.finrank (ZMod 2) (LinearMap.range m.boundary₂) + 2 * m.genus := by
  have h' := m.finrank_ker_boundary₁
  have h'' := m.finrank_range_boundary₂
  have h := m.eulerChar_eq_two_sub
  unfold eulerChar at h
  omega

end Canon.CombinatorialMap
