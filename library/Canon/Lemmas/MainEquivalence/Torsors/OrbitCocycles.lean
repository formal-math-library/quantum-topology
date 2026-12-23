import Canon.Lemmas.MainEquivalence.Torsors.GluingPoints
import Canon.Lemmas.MainEquivalence.Torsors.MovedFrames

/-!
# The functions of an orbit as cocycles

Let a torus bundle on a curve be changed at a point of the second chart by a dominant cocharacter.
The first cohomology of the line of a positive root grows, and the functions that belong to the
coordinates of the orbit of the cocharacter span the new part.  So they span the cohomology together
with functions that did so before.  Linear forms that have the value one at the functions with
simple poles for the simple roots give the character of the orbit.

## Main results

* `SatakeTheory.MainEquivalence.IsChartCoordinate.exists_eq_add_mul`: the value at the point.
* `SatakeTheory.MainEquivalence.isSpanning_append`: functions that span the cohomology.
* `SatakeTheory.MainEquivalence.sum_append`: the character.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField HopfAlgebra
  LanglandsStatement Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {C : TwoChartCover X.hom}

/-- Functions on the overlap that are regular on the second chart come from it. -/
theorem exists_i₁_eq {f : C.toTwoChartCurve.A}
    (h : ∀ y : Place k (FunctionField X),
      FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring →
        FunctionField.ofOverlap C (1 ⊗ₜ f) ∈ y.ring) : ∃ a, C.toTwoChartCurve.i₁ a = f := by
  have hψ := isFunctionField_ofOverlap C
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  obtain ⟨b, hb⟩ := (hψ.mem_range_iff₁ (FunctionField.ofOverlap C (1 ⊗ₜ f))).2 fun y hy => by
    by_cases h' : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∈ y.ring
    · exact (hψ.mem_range_iff _).1 ⟨_, rfl⟩ y h' hy
    · exact h y h'
  have h (b) : C.toTwoChartCurve.i₁ (Algebra.TensorProduct.lid k _ b) =
      Algebra.TensorProduct.lid k _ (C.toTwoChartCurve.res₁ k b) := by
    induction b with
    | zero => simp
    | add b c hb hc => rw [map_add, map_add, map_add, map_add, hb, hc]
    | tmul r a => simp
  exact ⟨_, (h b).trans ((congrArg (Algebra.TensorProduct.lid k _) (hψ.injective hb)).trans
    (one_smul k _))⟩

variable {τ : C.toTwoChartCurve.Aˣ} (ht : IsUniformizerAt x t)

section

variable (hτ : IsChartCoordinate C t τ)

include ht hτ

/-- **The value at the point**: functions on the second chart are constants modulo a coordinate at a
point off the first one. -/
theorem IsChartCoordinate.exists_eq_add_mul (a : C.toTwoChartCurve.A₁) :
    ∃ (c : k) (b : C.toTwoChartCurve.A₁), C.toTwoChartCurve.i₁ a =
      algebraMap k _ c + τ * C.toTwoChartCurve.i₁ b := by
  have hψ := isFunctionField_ofOverlap C
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  let ψ : C.toTwoChartCurve.A →ₐ[k] FunctionField X :=
    (FunctionField.ofOverlap C).comp Algebra.TensorProduct.includeRight
  have ha {y : Place k (FunctionField X)}
      (hy : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ y.ring) :
      ψ (C.toTwoChartCurve.i₁ a) ∈ y.ring :=
    (hψ.mem_range_iff₁ _).1 ⟨1 ⊗ₜ a, rfl⟩ y ((y.ring.mem_or_inv_mem _).resolve_left hy)
  have hx : FunctionField.ofOverlap C (C.toTwoChartCurve.coord k) ∉ (FunctionField.place x).ring :=
    fun h => hτ.notMem ((coord_mem_ring_iff C x).1.1 h)
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_ord_pos _ (ha hx)
  have hτ₀ : ψ τ ≠ 0 := (τ.isUnit.map ψ).ne_zero
  obtain ⟨b, hb⟩ := exists_i₁_eq (C := C) (f := (τ⁻¹ : C.toTwoChartCurve.Aˣ) *
    (C.toTwoChartCurve.i₁ a - algebraMap k _ c)) fun y hy => by
      have h : ψ ((τ⁻¹ : C.toTwoChartCurve.Aˣ) * (C.toTwoChartCurve.i₁ a - algebraMap k _ c)) =
          (ψ τ)⁻¹ * (ψ (C.toTwoChartCurve.i₁ a) - algebraMap k _ c) := by
        rw [map_mul, map_sub, AlgHom.commutes, map_units_inv]
      refine (congrArg (· ∈ y.ring) h).mpr ?_
      by_cases hxy : y = FunctionField.place x
      · subst hxy
        obtain hc | hc := hc
        · rw [hc, sub_self, mul_zero]
          exact zero_mem _
        · have h₀ : ψ (C.toTwoChartCurve.i₁ a) - algebraMap k _ c ≠ 0 := fun h => by
            simp [h] at hc
          have h₁ : ord (FunctionField.place x) (ψ τ) = 1 :=
            (congrArg _ hτ.eq_ofGerm).trans (FunctionField.ord_ofGerm ht)
          refine mem_ring_of_ord_nonneg _ ?_
          rw [ord_mul _ (inv_ne_zero hτ₀) h₀, ord_inv]
          omega
      · refine mul_mem ((mem_ring_iff y (inv_ne_zero hτ₀)).2 ?_)
          (sub_mem (ha hy) (y.algebraMap_mem c))
        rw [ord_inv]
        exact (neg_eq_zero.2 (hτ.ord_eq_zero hy hxy)).ge
  exact ⟨c, b, by rw [hb, Units.mul_inv_cancel_left, add_sub_cancel]⟩

/-- Multiples of functions on the second chart are combinations of products with powers of the
coordinate, modulo a given power. -/
theorem IsChartCoordinate.range_mulLeft_le (u : C.toTwoChartCurve.A) (n : ℕ) :
    LinearMap.range (LinearMap.mulLeft k u ∘ₗ C.toTwoChartCurve.i₁.toLinearMap) ≤
      Submodule.span k {z | ∃ e < n, u * (τ : C.toTwoChartCurve.A) ^ e = z} ⊔
        LinearMap.range (LinearMap.mulLeft k (u * (τ : C.toTwoChartCurve.A) ^ n) ∘ₗ
          C.toTwoChartCurve.i₁.toLinearMap) := by
  induction n with
  | zero => exact le_sup_of_le_right (by rw [pow_zero, mul_one])
  | succ n ih =>
    refine ih.trans (sup_le (le_sup_of_le_left (Submodule.span_mono ?_)) ?_)
    · rintro _ ⟨e, he, rfl⟩
      exact ⟨e, Nat.lt_succ_of_lt he, rfl⟩
    · rintro _ ⟨a, rfl⟩
      obtain ⟨c, b, h⟩ := hτ.exists_eq_add_mul ht a
      refine Submodule.mem_sup.2 ⟨c • (u * (τ : C.toTwoChartCurve.A) ^ n), Submodule.smul_mem _ _
        (Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩), _, ⟨b, rfl⟩, ?_⟩
      change _ + u * (τ : C.toTwoChartCurve.A) ^ (n + 1) * C.toTwoChartCurve.i₁ b =
        u * (τ : C.toTwoChartCurve.A) ^ n * C.toTwoChartCurve.i₁ a
      rw [h, mul_add, pow_succ, Algebra.smul_def, mul_comm (algebraMap k _ c)]
      ring

end

variable {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {ι : Type u} {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base}
  {γ : Multiplicative Λ →* C.toTwoChartCurve.A} {n n' : ℕ} {i : Fin n → ι}
  {f : Fin n → C.toTwoChartCurve.A} {κ : Λ →+ ℤ}
  (hκ : ∀ i : b.support, 0 ≤ κ (D.P.root i)) (p : Fin n' ≃ D.OrbitIndex b b.height κ)

include ht

include hκ in
/-- **The functions of an orbit** and functions that span the cohomology of the lines of the
positive roots span that of the changed lines. -/
theorem isSpanning_append (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hτ : IsChartCoordinate C t τ)
    (h : (TorusFrame.ofPoint P.toBorelTorus C γ).IsSpanning D i f) :
    (TorusFrame.ofPoint P.toBorelTorus C (movePoint γ τ κ)).IsSpanning D
      (Fin.append i fun j => (p j).1.1) (Fin.append f fun j => D.orbitFunction b γ τ (p j)) where
  root_mem j := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left]
      exact h.root_mem j
    · rw [Fin.append_right]
      exact hpos ▸ ⟨_, (p j).1.2, rfl⟩
  span_sup_coboundaries j hj := by
    have hj' : b.IsPos j := D.P.root.injective.mem_set_image.1 (hpos ▸ hj)
    have hκj : 0 ≤ κ (D.P.root j) := by
      obtain ⟨f, -, hf, h⟩ := b.exists_root_eq_sum_int j
      have hf' : 0 < f := hf.resolve_right fun hf => hj'.not_ge
        ((RootPairing.Base.height_eq_sum h).trans_le (Finset.sum_nonpos fun i _ => hf.le i))
      rw [h, map_sum]
      exact Finset.sum_nonneg fun i hi => (map_zsmul κ _ _).ge.trans' (mul_nonneg (hf'.le i)
        (hκ ⟨i, hi⟩))
    refine top_le_iff.1 ((h.span_sup_coboundaries j hj).ge.trans (sup_le
      (le_sup_of_le_left (Submodule.span_mono ?_)) (sup_le (le_sup_of_le_right le_sup_left)
        ((hτ.range_mulLeft_le ht (γ (ofAdd (D.P.root j))) (κ (D.P.root j)).toNat).trans
          (sup_le_sup (Submodule.span_mono ?_) (le_trans (le_of_eq ?_) le_sup_right))))))
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨Fin.castAdd n' s, (Fin.append_left _ _ s).trans hs, Fin.append_left _ _ s⟩
    · rintro _ ⟨e, he, rfl⟩
      have h₀ : 0 < b.height j := hj'
      let q : D.OrbitIndex b b.height κ := ⟨⟨j, hj'⟩, e + (b.height j).toNat, by
        change _ < (b.height j + D.P.root' j κ).toNat
        rw [show D.P.root' j κ = κ (D.P.root j) from hev _ _]
        omega⟩
      refine ⟨Fin.natAdd n (p.symm q), (Fin.append_right _ _ _).trans ?_,
        (Fin.append_right _ _ _).trans ?_⟩ <;> rw [p.apply_symm_apply]
      refine congrArg (γ (ofAdd (D.P.root j)) * ·) ?_
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]
      exact congrArg (fun m : ℤ => ((τ ^ m : C.toTwoChartCurve.Aˣ) : C.toTwoChartCurve.A))
        (by simp only [q]; omega)
    · refine congrArg (fun u => LinearMap.range (LinearMap.mulLeft k u ∘ₗ
        C.toTwoChartCurve.i₁.toLinearMap)) (congrArg (γ (ofAdd (D.P.root j)) * ·) ?_)
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg hκj]
      rfl

/-- **The character of an orbit**: the sum of the coordinates of the orbit with the values of the
linear forms at its functions. -/
theorem sum_append {l : ι → Dual k C.toTwoChartCurve.A} (hτ : IsChartCoordinate C t τ)
    (hl : ∀ j, (TorusFrame.ofPoint P.toBorelTorus C γ).coboundaries (D.P.root j) ≤
      LinearMap.ker (l j)) (hl₁ : ∀ j, l j ≠ 0 ↔ j ∈ b.support)
    (hlx : ∀ i : b.support, l i (γ (ofAdd (D.P.root i)) * (τ⁻¹ : C.toTwoChartCurve.Aˣ)) = 1)
    {B R : Type u} [CommRing B] [Algebra k B] [CommRing R] [Algebra k R] (y : Fin n → R)
    (θ : MvPolynomial (D.OrbitIndex b b.height κ) B →ₐ[k] R) :
    ∑ j, l (Fin.append i (fun j => (p j).1.1) j)
        (Fin.append f (fun j => D.orbitFunction b γ τ (p j)) j) •
          Fin.append y (fun j => θ (.X (p j))) j =
      ∑ j, l (i j) (f j) • y j + θ (D.orbitCharacter b b.height κ B) := by
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) ?_
  · rw [Fin.append_left, Fin.append_left, Fin.append_left]
  have hχ : D.orbitCharacter b b.height κ B =
      ∑ q : Σ i : b.support, Fin (b.height i + D.P.root' i κ).toNat,
        if (q.2 : ℕ) = 0 then .X ⟨⟨q.1, b.isPos_of_mem_support q.1.2⟩, q.2⟩ else 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CellDatum.orbitParameter, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · simp [h]
    · rfl
  let e (q : Σ i : b.support, Fin (b.height i + D.P.root' i κ).toNat) :=
    p.symm ⟨⟨q.1, b.isPos_of_mem_support q.1.2⟩, q.2⟩
  have he : Function.Injective e := fun ⟨⟨i, hi⟩, j⟩ ⟨⟨i', hi'⟩, j'⟩ h => by
    cases p.symm.injective h
    rfl
  rw [hχ, map_sum]
  refine (Fintype.sum_of_injective e he _ _ (fun j hj => ?_) fun q => ?_).symm
  · have h : (p j).1.1 ∉ b.support := fun h => hj ⟨⟨⟨_, h⟩, (p j).2⟩, p.symm_apply_apply j⟩
    rw [Fin.append_right, not_not.1 ((hl₁ _).not.2 h), LinearMap.zero_apply, zero_smul]
  rw [Fin.append_right, Fin.append_right, Fin.append_right, p.apply_symm_apply]
  have h₁ := b.height_one_of_mem_support q.1.2
  obtain ⟨a, ha⟩ := hτ.exists_eq ht
  split_ifs with h
  · refine ((congrArg (· • _) (Eq.trans ?_ (hlx q.1))).trans (one_smul k _)).symm
    refine congrArg (fun u : C.toTwoChartCurve.Aˣ => l q.1 (γ (ofAdd (D.P.root q.1)) * u)) ?_
    rw [h, h₁, Nat.cast_zero, zero_sub, zpow_neg_one]
  · refine (map_zero θ).trans ((congrArg (· • _) (hl _ (Submodule.mem_sup_right
      ⟨a ^ ((q.2 : ℕ) - 1), ?_⟩))).trans (zero_smul k _)).symm
    change γ (ofAdd (D.P.root q.1)) * C.toTwoChartCurve.i₁ (a ^ ((q.2 : ℕ) - 1)) =
      γ (ofAdd (D.P.root q.1)) * (τ ^ ((q.2 : ℤ) - b.height q.1) : C.toTwoChartCurve.Aˣ)
    have h₂ : (((q.2 : ℕ) - 1 : ℕ) : ℤ) = (q.2 : ℤ) - b.height q.1 := by omega
    rw [map_pow, ha, ← Units.val_pow_eq_pow_val, ← zpow_natCast, h₂]

end SatakeTheory.MainEquivalence
