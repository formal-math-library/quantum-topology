/-
The simple objects without spinors of the category of `𝔰𝔬_{2n+1}` at level `2n+1`.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Level
import Canon.Lemmas.KazhdanWenzl.VectorFusion.TypeB
import Canon.Lemmas.Tilting.LowRank.Twist

/-!
# The simple objects without spinors

The weights of the category of `𝔰𝔬_{2n+1}` at level `2n+1` that are vectors of the lattice `ℤ ^ n`.

* `TensorCat.OrthogonalLevel.weight_mem_alcove_iff`: the vectors in the alcove.
* `TensorCat.OrthogonalLevel.exists_isVectorFamily`: their simple objects.
* `TensorCat.OrthogonalLevel.scaledWeightForm_weight`: the invariant form in coordinates.
* `TensorCat.OrthogonalLevel.twistScalar_eq`: the twists of these objects.
-/

open CategoryTheory MonoidalCategory TubaWenzl QuantumGroup Tilting CartanDatum
  StandardCoordinates
open ClassicalSeries (B)

/-- The objects with a highest weight in the alcove are simple. -/
theorem Tilting.quantumGroupCategory.HasHighestWeight.simple {I : Type*} [Fintype I]
    [DecidableEq I] {C : CartanDatum I} (hC : C.IsSimple) {ζ : ℂˣ} {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf (ζ ^ 2))) {V : quantumGroupCategory C ζ}
    (hV : quantumGroupCategory.HasHighestWeight C ζ x V) : Simple V := by
  obtain ⟨-, T, hT, -⟩ := quantumGroupCategory.exists_simple_family hC ζ hx
  obtain ⟨e⟩ := hV.nonempty_iso hC ζ ⟨_, (hT x hx).1, ⟨Iso.refl _⟩⟩
  have : Simple ((quantumGroupCategory.functor C ζ).obj (T x)) := (hT x hx).2
  exact Simple.of_iso (Y := (quantumGroupCategory.functor C ζ).obj (T x)) e

namespace TensorCat.OrthogonalLevel

variable {n : ℕ} {C : CartanDatum (Fin (B.rank n))} {ζ : ℂˣ}

/-- The coordinates of type `B`. -/
abbrev coordinates (hn : 1 ≤ n) (hcartan : C.cartan = B.cartanMatrix n) :
    C.StandardCoordinates n :=
  ofSeries (S := B) (by decide) hn hcartan

/-- The Weyl alcove at `8n` in coordinates. -/
theorem weight_mem_alcove_iff (hn : 1 ≤ n) (hcartan : C.cartan = B.cartanMatrix n)
    (hC : C.IsSimple) (x : Fin n → ℤ) :
    (coordinates hn hcartan).weight x ∈ C.alcove (8 * n) ↔ x ∈ weightsB n true (2 * n + 1) := by
  rcases hn.eq_or_lt with rfl | hn
  · refine (mem_alcove_iff_of_rank_one hC).trans ?_
    have h := ofSeries_weight_typeB_one hcartan x (0 : Fin 1)
    change 0 ≤ (coordinates hn hcartan).weight x (0 : Fin 1) ∧
      (coordinates hn hcartan).weight x (0 : Fin 1) + 1 < _ ↔ _
    rw [show (coordinates hn hcartan).weight x (0 : Fin 1) = 2 * x 0 from h, weightsB_one,
      Set.mem_ofPred_eq]
    omega
  · refine (weight_mem_alcove_iff_typeB hn hcartan hC _ x).trans ?_
    rw [mem_weightsB_iff hn, if_pos (by omega), if_pos rfl]
    refine and_congr_right fun _ => ?_
    omega

/-- The multiples of the first basis vector in the alcove. -/
theorem single_mem_weightsB (hn : 1 ≤ n) {two : Bool} {M a : ℕ} (ha : a ≤ M) :
    (Pi.single ⟨0, hn⟩ (a : ℤ) : Fin n → ℤ) ∈ weightsB n two M := by
  refine ⟨fun i j hij => ?_, fun i j hi => ⟨fun _ hj => ?_, ?_⟩⟩
  · rw [Fin.le_def] at hij
    simp only [Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  · simp only [Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  · simp only [Pi.single_apply, Fin.ext_iff]
    split_ifs
    omega

/-- The first basis vector in the alcove. -/
theorem single_one_mem_weightsB (hn : 1 ≤ n) :
    (Pi.single ⟨0, hn⟩ 1 : Fin n → ℤ) ∈ weightsB n true (2 * n + 1) :=
  Nat.cast_one (R := ℤ) ▸ single_mem_weightsB hn (a := 1) (by omega)

/-- The loops of a family matter at labels only. -/
theorem _root_.Tilting.IsVectorFamily.congr_loop {I : Type*} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} {ζ : ℂˣ} {K : C.StandardCoordinates n} {e : Fin n → ℤ}
    {loop loop' : Set (Fin n → ℤ)} {L : (Fin n → ℤ) → quantumGroupCategory C ζ}
    (hL : IsVectorFamily ζ K e loop L)
    (h : ∀ x, K.weight x ∈ C.alcove (orderOf (ζ ^ 2)) → (x ∈ loop ↔ x ∈ loop')) :
    IsVectorFamily ζ K e loop' L :=
  { hL with
    finrank_hom := fun x y hx hy => by
      classical
      rw [hL.finrank_hom x y hx hy]
      exact if_congr (or_congr_right (and_congr_right fun _ => h x hx)) rfl rfl }

/-- **The simple objects without spinors** of `𝔰𝔬_{2n+1}` at level `2n+1`. -/
theorem exists_isVectorFamily (hn : 1 ≤ n) (hcartan : C.cartan = B.cartanMatrix n)
    (hC : C.IsSimple) (hζ : orderOf (ζ ^ 2) = 8 * n) :
    ∃ L, IsVectorFamily ζ (coordinates hn hcartan) (Pi.single ⟨0, hn⟩ 1)
      (loopsB n true (2 * n + 1)) L := by
  have hal := weight_mem_alcove_iff hn hcartan hC
  rw [← hζ] at hal
  have hω := (hal _).2 (single_one_mem_weightsB hn)
  rcases hn.eq_or_lt with rfl | hn'
  · obtain ⟨L, hL⟩ := exists_isVectorFamily_of_rank_one hC (coordinates hn hcartan)
      (ofSeries_weight_typeB_one hcartan) hω
    refine ⟨L, hL.congr_loop fun x _ => ?_⟩
    simp only [loopsB, Set.mem_ofPred_eq, hζ, Fin.forall_fin_one, forall_const]
    omega
  · obtain ⟨L, hL⟩ := exists_isVectorFamily_typeB hn' hcartan hC hω
    exact ⟨L, hL.congr_loop fun x hx => last_ne_zero_iff_mem_loopsB hn' ((hal x).1 hx)⟩

/-- The roots of type `B` generate the lattice. -/
theorem exists_vector_eq (hn : 1 ≤ n) (hcartan : C.cartan = B.cartanMatrix n) (v : Fin n → ℤ) :
    ∃ β, (coordinates hn hcartan).vector β = v := by
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).1 ?_
  let j : Fin (B.rank n) := ⟨n - 1, Nat.sub_lt hn one_pos⟩
  have hj : (j : ℕ) + 1 = n := Nat.sub_add_cancel hn
  have hlast : B.simpleRoot n j = Pi.single ⟨n - 1, by omega⟩ 1 := funext fun l => by
    rw [ClassicalSeries.simpleRoot_last (by decide) hj, if_pos rfl, Pi.single_apply]
    exact if_congr (by rw [Fin.ext_iff]; simp only; omega) rfl rfl
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun l _ => ?_
  have h := Submodule.smul_mem _ (v l)
    (add_mem (FurtherTheory.ClassicalRMatrix.sub_single_mem (S := B) l ⟨n - 1, by omega⟩)
      (hlast ▸ Submodule.subset_span (R := ℤ) (Set.mem_range_self (f := B.simpleRoot n) j)))
  rwa [sub_add_cancel, ← Pi.single_smul, smul_eq_mul, mul_one] at h

/-- The invariant form in coordinates. -/
theorem scaledWeightForm_weight (hn : 1 ≤ n) (hcartan : C.cartan = B.cartanMatrix n)
    (hC : C.IsSimple) (v w : Fin n → ℤ) :
    C.scaledWeightForm ((coordinates hn hcartan).weight v) ((coordinates hn hcartan).weight w) =
      2 * C.index * (v ⬝ᵥ w) := by
  have hD := C.index_pos hC.1
  let K := coordinates hn hcartan
  obtain ⟨j, hj⟩ := hC.2.2
  have h (v w : Fin n → ℤ) : (K.root j ⬝ᵥ K.root j) *
      C.scaledWeightForm (K.weight v) (K.weight w) = C.index * (2 * (v ⬝ᵥ w)) := by
    obtain ⟨β, hβ⟩ := exists_vector_eq hn hcartan v
    have h := K.root_dotProduct_mul_scaledWeightForm hC.2.1 one_ne_zero
      (hβ.trans (one_smul ℤ v).symm) w j
    rwa [hj, Nat.cast_one, mul_one] at h
  -- the square length of the last root, by that of the first basis vector
  have h1 := h (Pi.single ⟨0, hn⟩ 1) (Pi.single ⟨0, hn⟩ 1)
  have h2 := mul_scaledWeightForm_vectorWeight (by decide) hn hcartan hC
  rw [if_pos rfl, one_mul, ← ofSeries_weight_single_zero (by decide) hn hcartan
    (fun h => absurd h (by decide)) hn] at h2
  rw [h2, single_dotProduct, Pi.single_eq_same] at h1
  have hr : K.root j ⬝ᵥ K.root j = 1 :=
    mul_right_cancel₀ (b := 2 * C.index) (by omega) (h1.trans (by ring))
  have h3 := h v w
  rw [hr] at h3
  linarith

/-- **The twists of the simple objects without spinors.** -/
theorem twistScalar_eq (hn : 1 ≤ n) (hcartan : C.cartan = B.cartanMatrix n) (hC : C.IsSimple)
    {s : ℂˣ} [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    {Θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hΘ : quantumGroupCategory.IsRMatrixRibbon C s Θ) {x : Fin n → ℤ}
    (hx : (coordinates hn hcartan).weight x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {X : quantumGroupCategory C (s ^ C.index)} (hX : quantumGroupCategory.HasHighestWeight C
      (s ^ C.index) ((coordinates hn hcartan).weight x) X) :
    twistScalar ℂ Θ X = (((s ^ C.index) ^ 2) ^
      (x ⬝ᵥ x + x ⬝ᵥ fun l => 2 * ((n : ℤ) - l) - 1) : ℂˣ) := by
  have hX1 := hX.simple hC hx
  obtain ⟨⟨T⟩, hT, ⟨e⟩⟩ := hX
  have hT1 : Simple ((quantumGroupCategory.functor C (s ^ C.index)).obj T) := Simple.of_iso e.symm
  have hρ := ofSeries_weight_two_rho (S := B) (by decide) hn hcartan
  rw [if_pos rfl] at hρ
  have h1 := scaledWeightForm_weight hn hcartan hC x x
  have h2 := scaledWeightForm_weight hn hcartan hC x fun l => 2 * ((n : ℤ) - l) - 1
  rw [hρ, scaledWeightForm_smul_right] at h2
  refine (twistScalar_eq_of_iso ℂ Θ e).trans
    ((quantumGroupCategory.twistScalar_functor_obj C s hC hΘ hx hT (id_nonzero _)).trans ?_)
  rw [h1, h2, ← mul_add, zpow_mul, mul_comm 2, zpow_mul]
  rfl

end TensorCat.OrthogonalLevel
