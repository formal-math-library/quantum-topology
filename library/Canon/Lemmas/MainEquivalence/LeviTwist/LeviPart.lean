import Canon.Lemmas.Comodule.ActComm
import Canon.Lemmas.SatakeTheory.Parabolic.Contraction

/-!
# Representations of a parabolic subgroup that come from its Levi subgroup

The functions on the attractor `P` of a cocharacter `l` are graded by non-negative degrees, and
those of degree zero are the functions on the Levi subgroup `M`.  So every non-zero representation
of `P` has a non-zero subrepresentation on which `P` acts through its retraction onto `M`.

## Main results

* `MainEquivalence.LeviTwist.exists_levi_subobject`.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence.LeviTwist

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X) (l : X →+ ℤ)

/-- A form on the functions of the attractor that vanishes in the degrees less than `n`. -/
def VanishesBelow (n : ℕ) (φ : (H ⧸ attractorIdeal T l) →ₗ[k] k) : Prop :=
  ∀ x, l x < n → ∀ a ∈ T.grading x, φ (Ideal.Quotient.mk _ a) = 0

variable {T l}

/-- Every form vanishes in negative degrees. -/
theorem vanishesBelow_zero (φ : (H ⧸ attractorIdeal T l) →ₗ[k] k) : VanishesBelow T l 0 φ :=
  fun _ hx _ ha => by rw [mk_eq_zero_of_neg T l ha hx, map_zero]

/-- The degrees add up in a convolution. -/
theorem VanishesBelow.conv {n m : ℕ} {φ ψ : (H ⧸ attractorIdeal T l) →ₗ[k] k}
    (hφ : VanishesBelow T l n φ) (hψ : VanishesBelow T l m ψ) :
    VanishesBelow T l (n + m)
      (LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ ∘ₗ Coalgebra.comul) := by
  classical
  intro x hx a ha
  have hmem := T.comul_mem x ha
  change LinearMap.mul' k k (TensorProduct.map φ ψ (TensorProduct.map
    (Ideal.Quotient.mkₐ k _).toLinearMap (Ideal.Quotient.mkₐ k _).toLinearMap
      (Coalgebra.comul a))) = 0
  generalize Coalgebra.comul (R := k) a = z at hmem
  induction hmem using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, w, hyw, b, hb, c, hc, rfl⟩ := hz
    change φ (Ideal.Quotient.mk _ b) * ψ (Ideal.Quotient.mk _ c) = 0
    rcases lt_or_ge (l y) n with hy | hy
    · rw [hφ y hy b hb, zero_mul]
    · rw [hψ w (by have := congrArg l hyw; rw [map_add] at this; push_cast at hx; omega) c hc,
        mul_zero]
  | zero => simp
  | add z z' _ _ hz hz' => rw [map_add, map_add, map_add, hz, hz', add_zero]
  | smul c z _ hz => rw [map_smul, map_smul, map_smul, hz, smul_zero]

/-- A function on the attractor has a bounded degree. -/
theorem exists_apply_eq_zero (b : H ⧸ attractorIdeal T l) :
    ∃ n : ℕ, ∀ φ, VanishesBelow T l n φ → φ b = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨(T.coaction a).coeff.support.sup (fun x => (l x).toNat) + 1, fun φ hφ => ?_⟩
  rw [← T.sum_coaction a, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun x hx => hφ x ?_ _ (T.coeff_coaction_mem a x)
  have := Finset.le_sup (f := fun x => (l x).toNat) hx
  push_cast
  omega

variable (V : FDComod.{u, u} k (H ⧸ attractorIdeal T l))

/-- The vectors killed by the forms that vanish in the degrees less than `n`. -/
def lowVectors (n : ℕ) : Submodule k V :=
  ⨅ (φ) (_ : VanishesBelow T l n φ), LinearMap.ker (FDComod.act φ V)

variable {V}

/-- The vectors killed by the forms that vanish in the degrees less than `n`. -/
theorem mem_lowVectors {n : ℕ} {v : V} :
    v ∈ lowVectors V n ↔ ∀ φ, VanishesBelow T l n φ → FDComod.act φ V v = 0 := by
  simp [lowVectors]

/-- Every vector is killed by the forms that vanish in low degrees. -/
theorem exists_mem_lowVectors (v : V) : ∃ n, v ∈ lowVectors V n := by
  suffices h : ∀ z : V ⊗[k] (H ⧸ attractorIdeal T l), ∃ n : ℕ, ∀ φ, VanishesBelow T l n φ →
      φ.lTensor V z = 0 by
    obtain ⟨n, hn⟩ := h (V.coact v)
    exact ⟨n, mem_lowVectors.2 fun φ hφ => by rw [FDComod.act_apply, hn φ hφ, map_zero]⟩
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, fun φ _ => map_zero _⟩
  | tmul v b =>
    obtain ⟨n, hn⟩ := exists_apply_eq_zero b
    exact ⟨n, fun φ hφ => by rw [LinearMap.lTensor_tmul, hn φ hφ, TensorProduct.tmul_zero]⟩
  | add z z' hz hz' =>
    obtain ⟨n, hn⟩ := hz
    obtain ⟨m, hm⟩ := hz'
    refine ⟨max n m, fun φ hφ => ?_⟩
    rw [map_add, hn φ fun x hx => hφ x (hx.trans_le (by simp)),
      hm φ fun x hx => hφ x (hx.trans_le (by simp)), add_zero]

/-- The vectors killed by the forms that vanish in degree zero are a subrepresentation. -/
theorem act_mem_lowVectors (φ : (H ⧸ attractorIdeal T l) →ₗ[k] k) {v : V}
    (hv : v ∈ lowVectors V 1) : FDComod.act φ V v ∈ lowVectors V 1 :=
  mem_lowVectors.2 fun ψ hψ => by
    have h := LinearMap.congr_fun (FDComod.act_comp_act ψ φ V) v
    rw [LinearMap.comp_apply] at h
    exact h.trans (mem_lowVectors.1 hv _ (hψ.conv (vanishesBelow_zero φ)))

/-- A non-zero representation has a non-zero vector killed by the forms that vanish in degree
zero. -/
theorem lowVectors_one_ne_bot [Nontrivial V] : lowVectors V 1 ≠ ⊥ := by
  classical
  have hex : ∃ n, lowVectors V n ≠ ⊥ := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨n, hn⟩ := exists_mem_lowVectors v
    exact ⟨n, fun h => hv ((Submodule.mem_bot k).1 (h ▸ hn))⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Nat.find_spec hex)
  match hn : Nat.find hex with
  | 0 =>
    rw [hn] at hv
    refine absurd (mem_lowVectors.1 hv _ (vanishesBelow_zero Coalgebra.counit)) ?_
    rwa [FDComod.act_counit]
  | n + 1 =>
    rw [hn] at hv
    refine fun h => hv0 ((Submodule.mem_bot k).1 (h ▸ mem_lowVectors.2 fun φ hφ => ?_))
    by_contra h'
    have hmin := not_not.1 (Nat.find_min hex (m := n) (by omega))
    refine h' ((Submodule.mem_bot k).1 (hmin ▸ mem_lowVectors.2 fun ψ hψ => ?_))
    have h := LinearMap.congr_fun (FDComod.act_comp_act ψ φ V) v
    rw [LinearMap.comp_apply] at h
    exact h.trans (mem_lowVectors.1 hv _ (hψ.conv hφ))

variable (T l) in
/-- The retraction of the attractor onto the Levi subgroup, on functions on the attractor. -/
def retraction : (H ⧸ attractorIdeal T l) →ₐc[k] (H ⧸ attractorIdeal T l) :=
  (leviHom T l).comp (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l))

/-- The retraction changes a form by one that vanishes in degree zero. -/
theorem vanishesBelow_retraction_sub (φ : (H ⧸ attractorIdeal T l) →ₗ[k] k) :
    VanishesBelow T l 1 (φ ∘ₗ (retraction T l).toCoalgHom.toLinearMap - φ) := by
  intro x hx a ha
  change φ (leviHom T l (Ideal.Quotient.mk _ a)) - φ _ = 0
  rcases (show l x ≤ 0 from Int.le_of_lt_add_one hx).lt_or_eq with h | h
  · have h' : Ideal.Quotient.mk (fixedIdeal T l) a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨x, h.ne, ha⟩)
    rw [mk_eq_zero_of_neg T l ha h, h', map_zero, sub_self]
  · rw [leviHom_of_mem T l ha h, sub_self]

/-- A representation killed by the forms that vanish in degree zero comes from the Levi subgroup. -/
theorem lTensor_retraction_coact {u : V} (hu : u ∈ lowVectors V 1) :
    (retraction T l).toCoalgHom.toLinearMap.lTensor V (V.coact u) = V.coact u := by
  refine sub_eq_zero.1 (FDComod.eq_zero_of_forall_rid_lTensor_eq_zero _ fun φ =>
    (TensorProduct.rid k V).injective ?_)
  have h := mem_lowVectors.1 hu _ (vanishesBelow_retraction_sub φ)
  rw [FDComod.act_apply, LinearMap.lTensor_sub, LinearMap.sub_apply,
    LinearMap.lTensor_comp_apply] at h
  rw [map_sub, map_zero, h]

/-- Every non-zero representation of the attractor has a non-zero subrepresentation on which the
attractor acts through its retraction onto the Levi subgroup. -/
theorem exists_levi_subobject (V : FDComod.{u, u} k (H ⧸ attractorIdeal T l)) [Nontrivial V] :
    ∃ (U : FDComod.{u, u} k (H ⧸ attractorIdeal T l)) (i : U ⟶ V),
      Function.Injective (FDComod.Hom.toLinearMap i) ∧ Nontrivial U ∧
        ∀ u : U, (retraction T l).toCoalgHom.toLinearMap.lTensor U (U.coact u) = U.coact u := by
  let i := FDComod.ofStableι V (lowVectors V 1) fun φ v hv => act_mem_lowVectors φ hv
  refine ⟨_, i, Subtype.val_injective, Submodule.nontrivial_iff_ne_bot.2 lowVectors_one_ne_bot,
    fun u => lTensor_retraction_coact (mem_lowVectors.2 fun φ hφ => Subtype.val_injective ?_)⟩
  exact (LinearMap.congr_fun (FDComod.act_comm φ i) u).trans
    (mem_lowVectors.1 (Subtype.prop u) φ hφ)

end MainEquivalence.LeviTwist
