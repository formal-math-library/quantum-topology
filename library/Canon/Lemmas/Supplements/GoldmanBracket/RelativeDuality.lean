/-
The duality of the cup product on the parabolic cocycles of a surface group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Pairing
import Canon.Lemmas.Goldman.Parabolic.RelatorChain

/-!
# The duality of the cup product on parabolic cocycles

Let `aᵢ`, `bᵢ`, `cⱼ` present a group with the relation `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ = 1`.  A cocycle `u` of a
representation is parabolic when `u cⱼ = ξⱼ - cⱼ ξⱼ` for some `ξⱼ`.  For an invariant nondegenerate
symmetric form, a parabolic cocycle that pairs to zero with all parabolic cocycles is a coboundary.

## Main results

* `Supplements.exists_cocycle_of_surfaceRelation`: cocycles with given values at the generators.
* `Supplements.exists_coboundary_of_forall_parabolic`: the radical of the pairing.
-/

open scoped commutatorElement
open Goldman

namespace Supplements

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {π : Type*} [Group π]
  {ρ : Representation k π V} {g r : ℕ} {a b : Fin g → π} {c : Fin r → π}

/-- The value of a cocycle at a product, letter by letter. -/
theorem cocycle_mul_prod {u : π → V} (hu : ∀ x y, u (x * y) = u x + ρ x (u y)) (L : List π)
    (y : π) : u (y * L.prod) = u y + ∑ i : Fin L.length, ρ (y * (L.take i).prod) (u L[i]) := by
  induction L generalizing y with
  | nil => simp
  | cons x L ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.take_zero, List.prod_nil, mul_one,
      List.take_succ_cons, List.prod_cons, Fin.val_zero, Fin.val_succ, Fin.getElem_fin,
      List.getElem_cons_zero, List.getElem_cons_succ, ← mul_assoc]
    have h := ih (y * x)
    simp only [Fin.getElem_fin] at h
    rw [h, hu, add_assoc]

/-- **Cocycles with given values at the generators**, when the values solve the linearised
relation. -/
theorem exists_cocycle_of_surfaceRelation (h : Surface.IsPresentedBySurfaceRelation a b c)
    (α : (Fin g → V) × (Fin g → V)) (γ : Fin r → V)
    (hrel : relatorDifferential ρ a b α +
      ∑ j : Fin r, ρ (commutatorPrefix a b g * ((List.ofFn c).take j).prod) (γ j) = 0) :
    ∃ v : π → V, (∀ x y, v (x * y) = v x + ρ x (v y)) ∧
      (∀ i, v (a i) = α.1 i ∧ v (b i) = α.2 i) ∧ ∀ j, v (c j) = γ j := by
  set q := FreeGroup.lift (Sum.elim (Sum.elim a b) c)
  obtain ⟨W, hW, hWs⟩ := FurtherTheory.Faithful.exists_freeCocycle (ρ.comp q)
    (Sum.elim (Sum.elim α.1 α.2) γ)
  let A : Fin g → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin r) := fun i => .of (.inl (.inl i))
  let A' : Fin g → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin r) := fun i => .of (.inl (.inr i))
  let C : Fin r → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin r) := fun i => .of (.inr i)
  have hR : W (commutatorPrefix A A' g * (List.ofFn C).prod) = 0 := by
    rw [cocycle_mul_prod hW, relatorDifferential_apply_cocycle hW, ← hrel]
    congr 1
    · simp only [relatorDifferential, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [A, A', q, hWs, Function.comp_def, commutatorPrefix, map_list_prod, List.map_take,
        List.map_ofFn, map_commutatorElement]
    · refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
      simp [A, A', C, q, hWs, Function.comp_def, commutatorPrefix, map_list_prod, List.map_take,
        List.map_ofFn, map_commutatorElement]
      rfl
  let N : Subgroup (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin r)) :=
    { carrier := {n | q n = 1 ∧ W n = 0}
      one_mem' := ⟨map_one q, cocycle_one hW⟩
      mul_mem' := fun {x y} hx hy =>
        ⟨by rw [map_mul, hx.1, hy.1, one_mul], by rw [hW, hx.2, hy.2, map_zero, add_zero]⟩
      inv_mem' := fun {x} hx =>
        ⟨by rw [map_inv, hx.1, inv_one], by rw [cocycle_inv hW, hx.2, map_zero, neg_zero]⟩ }
  have hN : N.Normal := ⟨fun n hn x => ⟨by simp [hn.1], by
    have h1 : (ρ.comp q) (x * n) = (ρ.comp q) x := by simp [hn.1]
    rw [hW, h1, hW, hn.2, map_zero, add_zero, ← hW, mul_inv_cancel, cocycle_one hW]⟩⟩
  have hker : q.ker ≤ N := by
    rw [h.2]
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    rw [← commutatorPrefix_self]
    refine ⟨?_, hR⟩
    rw [← MonoidHom.mem_ker, h.2, ← commutatorPrefix_self]
    exact Subgroup.subset_normalClosure rfl
  choose s hs using h.1
  have hWs' : ∀ w, W (s (q w)) = W w := fun w => by
    have h1 : (s (q w))⁻¹ * w ∈ N := hker (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel])
    conv_rhs => rw [← mul_inv_cancel_left (s (q w)) w, hW, h1.2, map_zero, add_zero]
  have hgen : ∀ i, W (s (Sum.elim (Sum.elim a b) c i)) = Sum.elim (Sum.elim α.1 α.2) γ i :=
    fun i => by rw [← hWs, ← hWs' (.of i), FreeGroup.lift_apply_of]
  refine ⟨fun x => W (s x), fun x y => ?_, fun i => ⟨hgen (.inl (.inl i)), hgen (.inl (.inr i))⟩,
    fun j => hgen (.inr j)⟩
  have h2 := hWs' (s x * s y)
  rw [map_mul, hs, hs, hW] at h2
  show W (s (x * y)) = W (s x) + ρ x (W (s y))
  rw [h2, MonoidHom.comp_apply, hs]

variable {B : LinearMap.BilinForm k V}

/-- A functional that vanishes on the kernel of a map is the pairing of the map with a vector. -/
theorem exists_eq_form_apply_of_ker [FiniteDimensional k V] (hn : B.Nondegenerate) {M : Type*}
    [AddCommGroup M] [Module k M] (D : M →ₗ[k] V) (f : M →ₗ[k] k) (h : ∀ m, D m = 0 → f m = 0) :
    ∃ z, ∀ m, f m = B z (D m) := by
  have hf : f ∈ LinearMap.range D.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact h
  obtain ⟨φ, rfl⟩ := hf
  obtain ⟨z, rfl⟩ := (B.toDual hn).surjective φ
  exact ⟨z, fun m => rfl⟩

variable (ρ a b B) in
/-- The cup product on the handles of a cocycle with a cocycle with given values there. -/
noncomputable def handlePairing (u : π → V) : (Fin g → V) × (Fin g → V) →ₗ[k] k :=
  ∑ i : Fin g,
    (B (leftTranslated ρ u (commutatorPrefix a b i) -
        leftTranslated ρ u (commutatorPrefix a b i * (a i * b i * (a i)⁻¹))) ∘ₗ
      LinearMap.proj i ∘ₗ LinearMap.fst k _ _ +
    B (leftTranslated ρ u (commutatorPrefix a b i * a i) -
        leftTranslated ρ u (commutatorPrefix a b i * ⁅a i, b i⁆)) ∘ₗ
      LinearMap.proj i ∘ₗ LinearMap.snd k _ _)

/-- Adding a coboundary to the first cocycle. -/
theorem handlePairing_add_coboundary (hB : ∀ (w : π) x y, B (ρ w x) (ρ w y) = B x y)
    (hs : ∀ x y, B x y = B y x) (u : π → V) (z : V) (α : (Fin g → V) × (Fin g → V)) :
    handlePairing ρ a b B (fun x => u x + (ρ x z - z)) α =
      handlePairing ρ a b B u α - B z (relatorDifferential ρ a b α) := by
  have hl : ∀ x, leftTranslated ρ (fun x => u x + (ρ x z - z)) x =
      leftTranslated ρ u x + (z - ρ x⁻¹ z) := fun x => by simp [leftTranslated]
  rw [hs, relatorDifferential_adjoint hB, handlePairing, handlePairing, LinearMap.sum_apply,
    LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hl, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add, LinearMap.sub_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply, hs (α.1 i), hs (α.2 i)]
  ring

/-- A cocycle whose cup products on the handles vanish is zero on their generators. -/
theorem eq_zero_of_handlePairing_eq_zero (hn : B.Nondegenerate) {u : π → V}
    (hu : ∀ x y, u (x * y) = u x + ρ x (u y)) (h : ∀ α, handlePairing ρ a b B u α = 0)
    (i : Fin g) : u (a i) = 0 ∧ u (b i) = 0 := by
  refine eq_zero_of_handle_coefficients_eq_zero hu (fun i => sub_eq_zero.1 (hn.1 _ fun x => ?_))
    (fun i => sub_eq_zero.1 (hn.1 _ fun x => ?_)) i
  · have h1 := h (Pi.single i x, 0)
    rw [handlePairing, LinearMap.sum_apply, Finset.sum_eq_single i
      (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at h1
    simpa using h1
  · have h1 := h (0, Pi.single i x)
    rw [handlePairing, LinearMap.sum_apply, Finset.sum_eq_single i
      (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at h1
    simpa using h1

/-- The pairing of parabolic cocycles on the chain of the relation, letter by letter. -/
theorem sum_relatorChain_cup_add (hB : ∀ (w : π) x y, B (ρ w x) (ρ w y) = B x y) {u v : π → V}
    (hu : ∀ x y, u (x * y) = u x + ρ x (u y)) (hv : ∀ x y, v (x * y) = v x + ρ x (v y))
    (ξ : Fin r → V) :
    (relatorChain a b c).sum (fun xy n => n • B (u xy.1) (ρ xy.1 (v xy.2))) +
        ∑ j, B (ξ j) (v (c j)) =
      handlePairing ρ a b B u (v ∘ a, v ∘ b) + ∑ j : Fin r, B (leftTranslated ρ u
        (commutatorPrefix a b g * ((List.ofFn c).take j).prod) + ξ j) (v (c j)) := by
  have h1 := linearCombination_cup_relatorChain hB hu hv a b c
  rw [Finsupp.linearCombination_apply] at h1
  rw [h1, handleSum_cup hB hu hv, QuasiHamiltonian.wordCup_cons, QuasiHamiltonian.wordCocycle_id hv,
    id, ← sum_cup_prefix hB hu hv, add_assoc]
  congr 1
  · simp [handlePairing]
  · simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
    congr 1
    refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
    simp [leftTranslated, apply_left_eq hB]
    rfl

/-- **The duality of the cup product on parabolic cocycles.**  A parabolic cocycle of a surface
group that pairs to zero with all parabolic cocycles is a coboundary. -/
theorem exists_coboundary_of_forall_parabolic [FiniteDimensional k V]
    (h : Surface.IsPresentedBySurfaceRelation a b c)
    (hB : ∀ (w : π) x y, B (ρ w x) (ρ w y) = B x y) (hn : B.Nondegenerate)
    (hs : ∀ x y, B x y = B y x) {u : π → V} (hu : ∀ x y, u (x * y) = u x + ρ x (u y))
    {ξ : Fin r → V} (hξ : ∀ j, u (c j) = ξ j - ρ (c j) (ξ j))
    (H : ∀ v : π → V, (∀ x y, v (x * y) = v x + ρ x (v y)) →
      (∀ j, ∃ η, v (c j) = η - ρ (c j) η) →
      (relatorChain a b c).sum (fun xy n => n • B (u xy.1) (ρ xy.1 (v xy.2))) +
        ∑ j, B (ξ j) (v (c j)) = 0) :
    ∃ z, ∀ x, u x = ρ x z - z := by
  let P : ℕ → π := fun j => commutatorPrefix a b g * ((List.ofFn c).take j).prod
  -- the linearised relation and the pairing, on the values at the handles and the vectors `η`
  obtain ⟨z, hz⟩ := exists_eq_form_apply_of_ker hn
    ((relatorDifferential ρ a b).coprod
      (∑ j : Fin r, ρ (P j) ∘ₗ (LinearMap.id - ρ (c j)) ∘ₗ LinearMap.proj j))
    ((handlePairing ρ a b B u).coprod
      (∑ j : Fin r, B (leftTranslated ρ u (P j) + ξ j) ∘ₗ (LinearMap.id - ρ (c j)) ∘ₗ
        LinearMap.proj j)) fun m hm => by
    obtain ⟨v, hv, hab, hc⟩ := exists_cocycle_of_surfaceRelation h m.1
      (fun j => m.2 j - ρ (c j) (m.2 j)) (by simpa [P] using hm)
    have h1 := H v hv fun j => ⟨m.2 j, hc j⟩
    rw [sum_relatorChain_cup_add hB hu hv, show (v ∘ a, v ∘ b) = m.1 from
      Prod.ext (funext fun i => (hab i).1) (funext fun i => (hab i).2)] at h1
    simpa [hc] using h1
  -- subtract the coboundary of `z`
  let w : π → V := fun x => u x + (ρ x z - z)
  have hw : ∀ x y, w (x * y) = w x + ρ x (w y) := fun x y => by
    simp only [w, hu, map_mul, Module.End.mul_apply, map_add, map_sub]
    abel
  let Z : Subgroup π :=
    { carrier := {x | w x = 0}
      one_mem' := cocycle_one hw
      mul_mem' := fun {x y} hx hy => by
        show w (x * y) = 0
        rw [hw, hx, hy, map_zero, add_zero]
      inv_mem' := fun {x} hx => by
        show w x⁻¹ = 0
        rw [cocycle_inv hw, hx, map_zero, neg_zero] }
  have hab : ∀ i, a i ∈ Z ∧ b i ∈ Z := eq_zero_of_handlePairing_eq_zero hn hw fun α => by
    have h1 := hz (α, 0)
    rw [handlePairing_add_coboundary hB hs, sub_eq_zero]
    simpa using h1
  have hc : ∀ j : Fin r, P j ∈ Z → c j ∈ Z := fun j hj => by
    have hl : leftTranslated ρ u (P j) = ρ (P j)⁻¹ z - z := by
      rw [leftTranslated, show u (P j) = z - ρ (P j) z by
        rw [eq_neg_of_add_eq_zero_left hj, neg_sub]]
      simp
    have h1 : ∀ η, B (ξ j - z) (η - ρ (c j) η) = 0 := fun η => by
      have h2 := hz (0, Pi.single j η)
      simp only [LinearMap.coprod_apply, map_zero, zero_add, LinearMap.sum_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sub_apply, LinearMap.id_apply] at h2
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
        Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
        Pi.single_eq_same, hl, hs z, apply_left_eq hB, hs _ (ρ (P j)⁻¹ z)] at h2
      rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub] at h2
      convert h2 using 2
      congr 1
      abel
    have h2 : ρ (c j) (ξ j - z) = ξ j - z := sub_eq_zero.1 (hn.1 _ fun y => by
      rw [map_sub B, LinearMap.sub_apply, apply_left_eq hB, ← map_sub]
      simpa only [Representation.self_inv_apply] using h1 (ρ (c j)⁻¹ y))
    show u (c j) + (ρ (c j) z - z) = 0
    rw [map_sub, sub_eq_iff_eq_add] at h2
    rw [hξ, h2]
    abel
  have hP : ∀ j, j ≤ r → P j ∈ Z := fun j hj => by
    induction j with
    | zero =>
      simpa [P] using (Subgroup.closure_le Z).2 (Set.union_subset
        (Set.range_subset_iff.2 fun i => (hab i).1) (Set.range_subset_iff.2 fun i => (hab i).2))
        (commutatorPrefix_mem_closure g)
    | succ j ih =>
      have h1 : P (j + 1) = P j * c ⟨j, hj⟩ := by
        simp [P, List.prod_take_succ (List.ofFn c) j (by simpa using hj), mul_assoc]
      rw [h1]
      exact mul_mem (ih (Nat.le_of_succ_le hj)) (hc ⟨j, hj⟩ (ih (Nat.le_of_succ_le hj)))
  have hZ : ∀ x, w x = 0 := fun x => by
    obtain ⟨y, rfl⟩ := h.1 x
    refine FreeGroup.range_lift_le (s := Z) (Set.range_subset_iff.2 ?_) ⟨y, rfl⟩
    rintro ((i | i) | j)
    exacts [(hab i).1, (hab i).2, hc j (hP j j.2.le)]
  refine ⟨-z, fun x => ?_⟩
  rw [eq_neg_of_add_eq_zero_left (hZ x), map_neg]
  abel

end Supplements
