import Canon.Lemmas.MainEquivalence.HighestParts.FixedSimples
import Canon.Lemmas.SatakeTheory.Braiding.Flip

/-!
# Exchanges of the factors for a monoid

Let `A` be a bialgebra inside a commutative Hopf algebra without zero divisors: the functions on a
monoid with a dense connected group. An exchange of the factors of tensor products of
finite-dimensional comodules of `A` moves the vectors of all comodules past a simple comodule by the
action of one central point of the monoid.

## Main results

* `SatakeTheory.IsExchange.exists_algHom_of_simple`
-/

open CategoryTheory MonoidalCategory FDComod WithConv
open scoped TensorProduct

noncomputable section

universe u

namespace SatakeTheory.IsExchange

variable {k A H : Type u} [Field k] [CommRing A] [Bialgebra k A] [CommRing H] [HopfAlgebra k H]
  {i : A →ₐc[k] H} {c : ∀ M N : FDComod k A, M ⊗ N ⟶ N ⊗ M} {χ : A →ₗ[k] k} {M : FDComod k A}
  {m : M}

/-- Coefficients are linear in the functional. -/
theorem coeffMap_sum {ι : Type*} (s : Finset ι) (M : FDComod k A) (a : ι → k) (ξ : ι → M →ₗ[k] k)
    (v : M) : coeffMap M (∑ l ∈ s, a l • ξ l) v = ∑ l ∈ s, a l • coeffMap M (ξ l) v := by
  simp only [coeffMap_apply, ← LinearMap.coe_rTensorHom, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]

/-- The coefficients of the two sides of the exchange with a vector of a part. -/
theorem sum_coeffMap_slide_mul (hm : m ∈ part c χ M) {N : FDComod k A} {d : ℕ}
    (b : Module.Basis (Fin d) k N) (ω : M →ₗ[k] k) (ζ : N →ₗ[k] k) (j : Fin d) :
    ∑ l, coeffMap M (ω ∘ₗ slide c M N (b l) ζ) m * coeff N b l j =
      coeffMap N ζ (act χ N (b j)) * coeffMap M ω m := by
  have h0 : ∀ t : N ⊗[k] M, LinearMap.mul' k k (TensorProduct.map ζ ω t) =
      ω (TensorProduct.lid k M (ζ.rTensor M t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h1 : (LinearMap.mul' k k ∘ₗ TensorProduct.map ζ ω) ∘ₗ lin c M N =
      ∑ l, (1 : k) • (LinearMap.mul' k k ∘ₗ
        TensorProduct.map (ω ∘ₗ slide c M N (b l) ζ) (b.coord l)) := by
    refine TensorProduct.ext (LinearMap.ext fun m' => b.ext fun j' => (h0 _).trans ?_)
    simp [Finsupp.single_apply, slide_apply]
  have h := coeffMap_hom (c M N) (LinearMap.mul' k k ∘ₗ TensorProduct.map ζ ω) (m ⊗ₜ[k] b j)
  rw [h1, coeffMap_sum, hm N (b j)] at h
  refine (Finset.sum_congr rfl fun l _ => ?_).trans
    (h.symm.trans (coeffMap_tensor N M ζ ω _ m))
  rw [one_smul]
  exact (coeffMap_tensor M N _ _ m (b j)).symm

variable [IsAlgClosed k] [IsDomain H] (hi : Function.Injective i)
include hi

/-- A vector of a part is an eigenvector of the coefficients of the exchange, and so are its
translates by the points of the monoid. -/
theorem coeffMap_slide_of_injective (hm : m ∈ part c χ M) {N : FDComod k A} {d : ℕ}
    (b : Module.Basis (Fin d) k N) (ω : M →ₗ[k] k) (ζ : N →ₗ[k] k) (p : Fin d) :
    coeffMap M (ω ∘ₗ slide c M N (b p) ζ) m = ζ (act χ N (b p)) • coeffMap M ω m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hN : IsComatrix (k := k) fun p q => i (coeff N b p q) := by
    have h := isComatrix_coeff (corestrictObj i.toCoalgHom N) b
    exact (funext₂ fun p q => coeff_corestrictObj i.toCoalgHom N b p q) ▸ h
  let a := ∑ j, i (coeffMap N ζ (act χ N (b j))) * HopfAlgebra.antipode k (i (coeff N b j p))
  have ha : ∀ ω : M →ₗ[k] k,
      i (coeffMap M (ω ∘ₗ slide c M N (b p) ζ) m) = a * i (coeffMap M ω m) := by
    intro ω
    calc i (coeffMap M (ω ∘ₗ slide c M N (b p) ζ) m)
        = ∑ l, i (coeffMap M (ω ∘ₗ slide c M N (b l) ζ) m) *
            ∑ j, i (coeff N b l j) * HopfAlgebra.antipode k (i (coeff N b j p)) := by
          simp only [hN.sum_mul_antipode, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
      _ = ∑ j, i (∑ l, coeffMap M (ω ∘ₗ slide c M N (b l) ζ) m * coeff N b l j) *
            HopfAlgebra.antipode k (i (coeff N b j p)) := by
          simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by rw [sum_coeffMap_slide_mul hm, map_mul]; ring
  let e := Module.finBasis k M
  let T := LinearMap.toMatrix e e (slide c M N (b p) ζ)
  have hε (x : A) : Coalgebra.counit (R := k) (i x) = Coalgebra.counit (R := k) x :=
    CoalgHomClass.counit_comp_apply i x
  obtain ⟨s, hs⟩ : ∃ s : k, algebraMap k H s = a := by
    refine exists_algebraMap_eq_of_mulVec T (x := fun r => i (coeffMap M (e.coord r) m)) ?_
      (funext fun q => ?_)
    · refine fun h => hm0 (e.ext_elem fun r => ?_)
      simpa [counit_coeffMap, hε] using congrArg (Coalgebra.counit (R := k)) (congrFun h r)
    · have h : e.coord q ∘ₗ slide c M N (b p) ζ = ∑ r, T q r • e.coord r :=
        e.ext fun r => by simp [T, LinearMap.toMatrix_apply, Finsupp.single_apply]
      refine Eq.trans ?_ (ha (e.coord q))
      rw [h, coeffMap_sum]
      simp [Matrix.mulVec, dotProduct, Algebra.smul_def, AlgHomClass.commutes]
  obtain ⟨ξ, hξ⟩ : ∃ ξ : M →ₗ[k] k, ξ m = 1 := Module.Projective.exists_dual_eq_one k hm0
  have h := congrArg (Coalgebra.counit (R := k)) (ha ξ)
  rw [← hs, ← Algebra.smul_def, map_smul, hε, hε, counit_coeffMap, counit_coeffMap,
    LinearMap.comp_apply, lin_tmul_eq_iff.1 (hm N (b p)) ζ, map_smul, hξ, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at h
  exact hi ((ha ω).trans (by rw [h, map_smul, Algebra.smul_def, hs]))

/-- The parts are subcomodules. -/
theorem act_mem_part_of_injective (hm : m ∈ part c χ M) (θ : A →ₗ[k] k) :
    act θ M m ∈ part c χ M := by
  intro N n
  let b := Module.finBasis k N
  have h : lin c M N ∘ₗ TensorProduct.mk k M N (act θ M m) =
      (TensorProduct.mk k N M).flip (act θ M m) ∘ₗ act χ N := by
    refine b.ext fun p => lin_tmul_eq_iff.2 fun ζ => ?_
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ω => ?_)
    rw [map_sub, sub_eq_zero, map_smul, apply_act M ω]
    refine (apply_act M (ω ∘ₗ slide c M N (b p) ζ) θ m).trans ?_
    rw [coeffMap_slide_of_injective hi hm, map_smul]
  exact LinearMap.congr_fun h n

/-- A functional with a non-zero part is central. -/
theorem commute_of_part_ne_bot (hM : part c χ M ≠ ⊥) (θ : A →ₗ[k] k) :
    Commute (toConv χ) (toConv θ) := by
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 hM
  obtain ⟨ξ, hξ⟩ : ∃ ξ : M →ₗ[k] k, ξ m = 1 := Module.Projective.exists_dual_eq_one k hm0
  have hξ0 : coeffMap M ξ m ≠ 0 := fun h => by
    simpa [counit_coeffMap, hξ] using congrArg (Coalgebra.counit (R := k)) h
  have : IsDomain A := hi.isDomain i
  refine WithConv.ofConv_injective (act_injective fun N => ?_)
  let b := Module.finBasis k N
  rw [act_mul, act_mul]
  refine b.ext fun j => ?_
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ζ => ?_)
  have h : ζ ∘ₗ act χ N = ∑ l, ζ (act χ N (b l)) • b.coord l :=
    b.ext fun l => by simp [Finsupp.single_apply]
  rw [map_sub, sub_eq_zero]
  refine Eq.trans (apply_act N (ζ ∘ₗ act χ N) θ (b j))
    (Eq.trans ?_ (apply_act N ζ θ (act χ N (b j))).symm)
  refine congrArg θ (mul_right_cancel₀ hξ0 (Eq.trans ?_ (sum_coeffMap_slide_mul hm b ξ ζ j)))
  rw [h, coeffMap_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeffMap_slide_of_injective hi hm, smul_mul_assoc, smul_mul_assoc, mul_comm]
  rfl

/-- **Vectors move past a simple comodule by a central point** of the monoid. -/
theorem exists_algHom_of_simple (hc : IsExchange c) (V : FDComod k A) [Simple V] :
    ∃ p : A →ₐ[k] k, (∀ (N : FDComod k A) (v : V) (n : N),
      lin c V N (v ⊗ₜ[k] n) = act p.toLinearMap N n ⊗ₜ[k] v) ∧
        ∀ θ : A →ₗ[k] k, Commute (toConv p.toLinearMap) (toConv θ) := by
  have : Nontrivial V := Module.finrank_pos_iff.1 (finrank_ne_zero_of_simple V).bot_lt
  obtain ⟨χ, hχ⟩ := hc.exists_part_ne_bot V
  obtain ⟨p, rfl⟩ := hc.exists_algHom hχ
  refine ⟨p, fun N v n => ?_, commute_of_part_ne_bot hi hχ⟩
  have h := (eq_bot_or_eq_top_of_simple V _ fun θ m hm =>
    act_mem_part_of_injective hi hm θ).resolve_left hχ
  exact (h.symm ▸ Submodule.mem_top : v ∈ part c p.toLinearMap V) N n

end SatakeTheory.IsExchange

end
