import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Walls
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.WeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterExpansion

/-!
# Weyl modules of the closed alcove

For a simple datum with zero in the fundamental alcove each orbit of the affine Weyl group meets
the closure of the alcove once: the orbit of `ρ` has one point in the alcove, which is the nearest
one to every point of the closure. So the Weyl module of a dominant weight `n` with `n + ρ` in the
closure is simple, and it is the indecomposable tilting module of highest weight `n`. So is every
Weyl module at a parameter that is not a root of unity, where the affine Weyl group is finite.

The closure is given by `2 (x, ψ) ≤ ℓ (φ, φ)`, for `φ` the highest short root and `ψ` the root of
the upper wall.

## Main statements

* `Canon.CartanDatum.IsSimple.eq_of_mem_affineWeylGroup_of_weightPairing_le`
* `Canon.LusztigSpecialisation.isHighestWeightTilting_weylModule_of_weightPairing_le`
* `Canon.LusztigSpecialisation.isHighestWeightTilting_weylModule_of_orderOf_eq_zero`
-/

noncomputable section

open Finsupp

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I} {l : ℕ}

omit [Fintype I] in
/-- A product of reflections in walls through a point fixes the point. -/
lemma apply_eq_self_of_mem_closure_wallReflection {κ : Type*}
    {W : κ → (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} {iv : κ → I} {c : κ → ℤ} {p : I → ℤ}
    {b : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)} (hb : b ∈ Subgroup.closure
      {r | ∃ v, W v p (iv v) = c v ∧ r = D.wallReflection (W v) (iv v) (c v)}) : b p = p := by
  induction hb using Subgroup.closure_induction with
  | mem r hr =>
    obtain ⟨v, hv, rfl⟩ := hr
    rw [wallReflection_apply, hv, sub_self, zero_smul, sub_zero]
  | one => rfl
  | mul a b _ _ ha hb => show a (b p) = p; rw [hb, ha]
  | inv a _ ha => rw [AffineEquiv.inv_def, AffineEquiv.symm_apply_eq, ha]

/-- An orbit of the affine Weyl group has at most one point in the closed fundamental alcove, for
zero in the open one. -/
theorem IsSimple.eq_of_mem_affineWeylGroup_of_weightPairing_le (h : D.IsSimple)
    (h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove (reducedOrder l)) {x y : I → ℤ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxb : ∀ φ ψ, D.IsHighestShortRoot φ → D.IsAlcoveWallRoot (reducedOrder l) ψ →
      2 * D.weightPairing x ψ ≤ reducedOrder l * D.form φ φ)
    (hyb : ∀ φ ψ, D.IsHighestShortRoot φ → D.IsAlcoveWallRoot (reducedOrder l) ψ →
      2 * D.weightPairing y ψ ≤ reducedOrder l * D.form φ φ)
    {a : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)} (ha : a ∈ D.affineWeylGroup l) (hax : a x = y) : y = x := by
  classical
  obtain ⟨w₀, hw₀, j₀, φ, ψ, hφ, hψ, hψu, -, key⟩ := h.exists_upperWall l
  have hd : (0 : ℤ) < D.d j₀ := by exact_mod_cast D.d_pos j₀
  have hC : ∀ z : I → ℤ, (∀ i, 0 < z i) → -(D.translationMultiple l j₀ : ℤ) < w₀ z j₀ →
      ∀ w ∈ D.weightLattice.weylGroup, ∀ i, |w z i| < D.translationMultiple l i :=
    fun z hz hlt w hw i => by
      have hmem : z - D.weylVector ∈ D.fundamentalAlcove (reducedOrder l) := by
        refine ⟨by simpa using hz, fun φ' ψ' hφ' hψ' => ?_⟩
        rw [sub_add_cancel, IsHighestShortRoot.unique hφ' hφ, hψu ψ' hψ']
        nlinarith [key z]
      simpa using h.abs_apply_lt_translationMultiple hmem hw i
  set T : ℤ := (D.translationMultiple l j₀ : ℤ) with hT
  let W : Unit ⊕ I → (I → ℤ) ≃ₗ[ℤ] (I → ℤ) := Sum.elim (fun _ => w₀) fun _ => 1
  let iv : Unit ⊕ I → I := Sum.elim (fun _ => j₀) id
  let c : Unit ⊕ I → ℤ := Sum.elim (fun _ => -T) fun _ => 0
  have hW : ∀ v, W v ∈ D.weightLattice.weylGroup := by
    rintro (u | i)
    exacts [hw₀, one_mem _]
  have hc : ∀ v, (D.translationMultiple l (iv v) : ℤ) ∣ c v := by
    rintro (u | i)
    exacts [(dvd_refl _).neg_right, dvd_zero _]
  have hρ : ∀ v, c v < W v D.weylVector (iv v) := by
    rintro (u | i)
    · have := h0.2 φ ψ hφ hψ
      rw [zero_add] at this
      show -T < w₀ D.weylVector j₀
      nlinarith [key D.weylVector]
    · show (0 : ℤ) < D.weylVector i
      exact Int.zero_lt_one
  have huniq : ∀ b ∈ D.affineWeylGroup l, (∀ v, c v < W v (b D.weylVector) (iv v)) → b = 1 :=
    fun b hb hin => h.1.eq_one_of_mem_affineWeylGroup_of_abs_lt (x := D.weylVector)
      (y := b D.weylVector) (fun i => hρ (.inr i)) (fun i => hin (.inr i))
      (hC _ (fun i => hρ (.inr i)) (hρ (.inl ())))
      (hC _ (fun i => hin (.inr i)) (hin (.inl ()))) hb rfl
  have hclosed : ∀ z : I → ℤ, (∀ i, 0 ≤ z i) →
      (∀ φ ψ, D.IsHighestShortRoot φ → D.IsAlcoveWallRoot (reducedOrder l) ψ →
        2 * D.weightPairing z ψ ≤ reducedOrder l * D.form φ φ) →
      ∀ v, c v ≤ W v z (iv v) := by
    intro z hz hzb
    rintro (u | i)
    · show -T ≤ w₀ z j₀
      nlinarith [key z, hzb φ ψ hφ hψ]
    · exact hz i
  have hp := hclosed x hx hxb
  have hq := hclosed y hy hyb
  obtain ⟨h1, -⟩ := h.1.weightExponent_sub_le_of_walls hW hc hρ huniq hq ha
  obtain ⟨h2, h3⟩ := h.1.weightExponent_sub_le_of_walls hW hc hρ huniq hp (inv_mem ha)
  have hinv : a⁻¹ y = x := by rw [← hax]; exact a.symm_apply_apply x
  have e1 := h.1.weightExponent_sub_affineWeylGroup ha D.weylVector x
  have e2 := h.1.weightExponent_sub_affineWeylGroup (inv_mem ha) D.weylVector y
  rw [hax] at e1
  rw [hinv] at e2
  have hfix := apply_eq_self_of_mem_closure_wallReflection (h3 (by linarith))
  rw [AffineEquiv.inv_def, AffineEquiv.symm_apply_eq, hax] at hfix
  exact hfix.symm

omit [Fintype I] in
/-- The negative of a dominant weight has no larger pairing with the wall root than the weight,
after a move by the Weyl group. -/
theorem IsSimple.weightPairing_le_of_neg_mem_orbit (h : D.IsSimple) {r : ℕ} {z z' : I → ℤ}
    (hz : ∀ i, 0 ≤ z i) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ D.weightLattice.weylGroup)
    (he : w (-z) = z') {ψ : I →₀ ℤ} (hψ : D.IsAlcoveWallRoot r ψ) :
    D.weightPairing z' ψ ≤ D.weightPairing z ψ := by
  obtain ⟨g, hg, -, hge⟩ := exists_pairing_companion hw
  have e : D.weightPairing z' ψ = -D.weightPairing z (g⁻¹ ψ) := by
    have := hge (-z) (g⁻¹ ψ)
    rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.coe_one, id_eq, he] at this
    rw [this, show D.weightPairing (-z) (g⁻¹ ψ) = -D.weightPairing z (g⁻¹ ψ) by
      simp [weightPairing, linearCombination_apply, Finsupp.sum, Finset.sum_neg_distrib]]
  have hψ' : ψ ∈ D.positiveRoots := by
    unfold IsAlcoveWallRoot at hψ
    split_ifs at hψ
    exacts [hψ.1, IsHighestShortRoot.mem_positiveRoots hψ]
  obtain ⟨⟨g₁, hg₁, j, hj⟩, hψ0⟩ := hψ'
  have hneg : -(g⁻¹ ψ) = (g⁻¹ * g₁ * D.simpleReflection j) (single j 1) := by
    rw [LinearEquiv.mul_apply, simpleReflection_single_self, map_neg, LinearEquiv.mul_apply, hj]
  have hgW := mul_mem (mul_mem (inv_mem hg) hg₁) (D.simpleReflection_mem_weylGroup j)
  rw [e, ← map_neg]
  rcases h.1.nonneg_or_nonpos hgW j with hp | hp <;> rw [← hneg] at hp
  · refine weightPairing_mono hz ?_
    have hpos : -(g⁻¹ ψ) ∈ D.positiveRoots := ⟨⟨_, hgW, j, hneg.symm⟩, hp⟩
    unfold IsAlcoveWallRoot at hψ
    split_ifs at hψ
    · exact hψ.2 _ hpos
    · refine hψ.2 _ ⟨.inl hpos, fun γ hγ => ?_⟩
      rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg, D.form_of_mem_weylGroup (inv_mem hg)]
      exact hψ.1.2 γ hγ
  · exact (weightPairing_mono hz hp).trans
      (weightPairing_mono hz hψ0)

omit [Fintype I] in
/-- A weight below another pairs with the wall root no more than it. -/
theorem IsSimple.weightPairing_le_of_le (h : D.IsSimple) {r : ℕ} {x x' : I → ℤ} {y : I →₀ ℤ}
    (hy : 0 ≤ y) (e : x = x' + D.weightLattice.rootHom y) {ψ : I →₀ ℤ}
    (hψ : D.IsAlcoveWallRoot r ψ) : D.weightPairing x' ψ ≤ D.weightPairing x ψ := by
  have hd : ∀ i, 0 ≤ D.rootLattice.coroot i ψ := by
    unfold IsAlcoveWallRoot at hψ
    split_ifs at hψ
    exacts [IsHighestRoot.coroot_nonneg h.1 hψ, IsHighestShortRoot.coroot_nonneg h.1 hψ]
  rw [e, weightPairing_add_left, D.weightPairing_rootHom]
  linarith [form_nonneg_of_dominant (D := D) hy hd, D.form_comm y ψ]

/-- At order zero the affine Weyl group is the Weyl group. -/
theorem exists_weylGroup_apply_eq_of_mem_affineWeylGroup_zero {a : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)}
    (ha : a ∈ D.affineWeylGroup 0) :
    ∃ w ∈ D.weightLattice.weylGroup, ∀ z, a z = w z := by
  induction ha using Subgroup.closure_induction with
  | mem b hb =>
    obtain ⟨⟨i, c⟩, rfl⟩ := hb
    exact ⟨D.weightLattice.reflection i, Subgroup.subset_closure ⟨i, rfl⟩, fun z => by
      simp [affineSimpleReflection, translationMultiple, reducedOrder]⟩
  | one => exact ⟨1, one_mem _, fun _ => rfl⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨u, hu, hau⟩ := iha
    obtain ⟨v, hv, hbv⟩ := ihb
    exact ⟨u * v, mul_mem hu hv, fun z => by
      show a (b z) = u (v z)
      rw [hbv, hau]⟩
  | inv a _ iha =>
    obtain ⟨u, hu, hau⟩ := iha
    exact ⟨u⁻¹, inv_mem hu, fun z => a.injective (by
      rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply, hau, ← LinearEquiv.mul_apply,
        mul_inv_cancel]; rfl)⟩

end CartanDatum

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
  {word : List I}

/-- The Weyl modules of the closed alcove are simple. -/
theorem isSimpleModule_weylModule_of_weightPairing_le (hD : D.IsSimple)
    (hs : s ^ D.weightDenominator = ζ) (hword : D.IsLongestWord word)
    (h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove
      (CartanDatum.reducedOrder (orderOf (ζ ^ D.symmetriserGcd)))) {n : I → ℕ}
    (hn : ∀ φ ψ, D.IsHighestShortRoot φ →
      D.IsAlcoveWallRoot (CartanDatum.reducedOrder (orderOf (ζ ^ D.symmetriserGcd))) ψ →
      2 * D.weightPairing ((fun i => (n i : ℤ)) + D.weylVector) ψ ≤
        CartanDatum.reducedOrder (orderOf (ζ ^ D.symmetriserGcd)) * D.form φ φ) :
    IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ n) := by
  have := fun m => finiteDimensional_weylModule (ζ := ζ) (n := m) hD.1
  refine isSimpleModule_weylModule_of_linked (s := s) (word := word) hD.1 n hs
    (fun ν => exists_isRMatrixAction_commute_monodromy hD.1 hword hs (isTypeOne_weylModule D ζ n)
      (isTypeOne_weylModule D ζ ν)) fun μ x hμ hx e ⟨a, ha, hax⟩ => ?_
  have hpos : ∀ ν : I → ℤ, (∀ i, 0 ≤ ν i) → ∀ i, 0 ≤ (ν + D.weylVector) i := fun ν hν i => by
    have := hν i
    simp only [Pi.add_apply, CartanDatum.weylVector]
    omega
  refine add_right_cancel (hD.eq_of_mem_affineWeylGroup_of_weightPairing_le h0
    (hpos _ fun i => Int.natCast_nonneg (n i)) (hpos μ hμ) hn (fun φ ψ hφ hψ => ?_) ha hax)
  have := hD.weightPairing_le_of_le (x := (fun i => (n i : ℤ)) + D.weylVector)
    (x' := μ + D.weylVector) hx (by rw [e, add_right_comm]) hψ
  linarith [hn φ ψ hφ hψ]

/-- The Weyl modules of the closed alcove are the indecomposable tilting modules of their highest
weights. -/
theorem isHighestWeightTilting_weylModule_of_weightPairing_le (hD : D.IsSimple)
    (hs : s ^ D.weightDenominator = ζ) (hword : D.IsLongestWord word)
    (h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove
      (CartanDatum.reducedOrder (orderOf (ζ ^ D.symmetriserGcd)))) {n : I → ℕ}
    (hn : ∀ φ ψ, D.IsHighestShortRoot φ →
      D.IsAlcoveWallRoot (CartanDatum.reducedOrder (orderOf (ζ ^ D.symmetriserGcd))) ψ →
      2 * D.weightPairing ((fun i => (n i : ℤ)) + D.weylVector) ψ ≤
        CartanDatum.reducedOrder (orderOf (ζ ^ D.symmetriserGcd)) * D.form φ φ) :
    IsHighestWeightTilting D ζ (WeylModule D ζ n) n := by
  refine isHighestWeightTilting_weylModule_of_isSimpleModule hD.1 n
    (isSimpleModule_weylModule_of_weightPairing_le hD hs hword h0 hn) fun m ⟨w, hw, hwm⟩ =>
    isSimpleModule_weylModule_of_weightPairing_le hD hs hword h0 fun φ ψ hφ hψ => ?_
  have := hD.weightPairing_le_of_neg_mem_orbit (fun i => Int.natCast_nonneg (n i)) hw hwm hψ
  have h := hn φ ψ hφ hψ
  rw [CartanDatum.weightPairing_add_left] at h ⊢
  linarith

/-- At a parameter that is not a root of unity every Weyl module is simple. -/
theorem isSimpleModule_weylModule_of_orderOf_eq_zero (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (hword : D.IsLongestWord word)
    (hζ : orderOf (ζ ^ D.symmetriserGcd) = 0) (n : I → ℕ) :
    IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ n) := by
  have := fun m => finiteDimensional_weylModule (ζ := ζ) (n := m) hD
  refine isSimpleModule_weylModule_of_linked (s := s) (word := word) hD n hs
    (fun ν => exists_isRMatrixAction_commute_monodromy hD hword hs (isTypeOne_weylModule D ζ n)
      (isTypeOne_weylModule D ζ ν)) fun μ x hμ hx e ⟨a, ha, hax⟩ => ?_
  rw [hζ] at ha
  obtain ⟨w, hw, haw⟩ := CartanDatum.exists_weylGroup_apply_eq_of_mem_affineWeylGroup_zero ha
  have hpos : ∀ ν : I → ℤ, (∀ i, 0 ≤ ν i) → ∀ i, 0 < (ν + D.weylVector) i := fun ν hν i => by
    have := hν i
    simp only [Pi.add_apply, CartanDatum.weylVector]
    omega
  rw [haw] at hax
  rw [hD.eq_one_of_apply_pos hw (hpos _ fun i => Int.natCast_nonneg (n i))
    (hax ▸ hpos μ hμ)] at hax
  exact (add_right_cancel hax).symm

/-- At a parameter that is not a root of unity every Weyl module is the indecomposable tilting
module of its highest weight. -/
theorem isHighestWeightTilting_weylModule_of_orderOf_eq_zero (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (hword : D.IsLongestWord word)
    (hζ : orderOf (ζ ^ D.symmetriserGcd) = 0) (n : I → ℕ) :
    IsHighestWeightTilting D ζ (WeylModule D ζ n) n :=
  isHighestWeightTilting_weylModule_of_isSimpleModule hD n
    (isSimpleModule_weylModule_of_orderOf_eq_zero hD hs hword hζ n)
    fun m _ => isSimpleModule_weylModule_of_orderOf_eq_zero hD hs hword hζ m

end LusztigSpecialisation

end Canon
