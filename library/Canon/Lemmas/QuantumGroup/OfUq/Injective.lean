/-
The comparison map from the quantum group over the field of fractions to the h-adic quantum
group is injective, and so is the change of the ground field of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.OfUq.Compat
import Canon.Lemmas.QuantumGroup.UhIntegral.RootVector

/-!
# The comparison map `U_q(𝔤) → Frac k⟦h⟧ ⊗ U_h(𝔤)` is injective

Let `k` be a field of characteristic zero, `C` a Cartan datum of finite type and `t` a power
series with nonzero constant coefficient.

* `Uq.eq_zero_of_forall_smul_simpleModule_eq_zero`: for `q` not a root of unity the simple
  modules of the dominant weights separate the quantum group.
* `UhB.ofUq_injective`: the comparison map `UhB.ofUq` from the quantum group over the field of
  fractions of `k⟦X⟧`, at the image of `q = e^{t h}`, to the extension of scalars of `U_h(𝔤)`
  is injective.
* `Uq.fieldChange_injective`: for `q₀` not a root of unity, the change of the ground field of
  the quantum group along a homomorphism of fields is injective.
* `UhB.ofUq_comp_fieldChange_injective`: the composite of the two, from the quantum group over
  a field `K₀` mapping to the field of fractions of `k⟦X⟧`, is injective.

An element of the kernel of the comparison map acts by zero on the simple module `L(x)` of every
dominant weight (`UhB.smul_simpleModule_eq_zero_of_ofUq_eq_zero`), so the second follows from the
first.  For the first, write an element `u` that kills every `L(x)` in the basis
`F^(m) K_m K_γ E^(n)` of a longest word and take a term whose `E^(n)` has the least height.
The matrix entries of `u` from the weight `x - wt n` to the weight `x - wt m` of `L(x)` only
see the terms with these two weights, on which `K_γ` acts through the highest weight space, by
the scalar `q ^ (γ, x)`.  The independence of the `F^(m)` and of the `E^(n)` on `L(x)` for
large `x` (`UhB.eq_zero_of_forall_sum_mul_repr_eq_zero`) then makes a combination of the
characters `x ↦ q ^ (γ, x)` vanish, and distinct characters are linearly independent.

For the third, the change of the ground field carries the PBW basis `f^n K_j e^m` of a longest
word over `K₀` to the PBW basis over `K`.
-/

open PowerSeries TensorProduct

namespace QuantumGroup

namespace UhB

section Blocks

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

/-- In the simple module `L(x)` with a basis of weight vectors, let `f` be homogeneous of degree
`-η'` and `e` homogeneous of degree `B'`, where the height of `B'` is at least that of `B`.
Unless `η' = η` and `B' = B`, the matrix entries of `f * e` from the basis vectors of weight
`x - B` to those of weight `x - η` vanish: either the degrees do not fit, or `e` maps the
weight `x - B` to a weight that is not below `x`. -/
theorem repr_mul_smul_eq_zero_of_ne (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (x : I → ℕ) {ι : Type*}
    (b : Module.Basis ι k
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))))
    (y : ι → I → ℤ)
    (hb : ∀ a, b a ∈ weightSpace q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))) (C.weight (y a)))
    {η B η' B' : I →₀ ℤ} {f e : Uq k q (RootDatum.rootLattice C)}
    (hf : f ∈ Uq.gradedPart k q (RootDatum.rootLattice C) (-η'))
    (he : e ∈ Uq.gradedPart k q (RootDatum.rootLattice C) B')
    (hsum : ∑ i, B i ≤ ∑ i, B' i) (hne : ¬(η' = η ∧ B' = B)) {a' a : ι}
    (ha' : y a' = (fun i => (x i : ℤ)) - C.toWeight ⇑η)
    (ha : y a = (fun i => (x i : ℤ)) - C.toWeight ⇑B) :
    b.repr ((f * e) • b a) a' = 0 := by
  by_cases h1 : B' = B
  · -- the degrees of `f` do not fit
    have h2 : η' ≠ η := fun h => hne ⟨h, h1⟩
    refine repr_smul_eq_zero_of_mem_gradedPart hq b y hb (SetLike.mul_mem_graded hf he) ?_
    intro hcon
    apply h2
    rw [ha', ha, h1] at hcon
    have h3 : C.toWeight ⇑η' = C.toWeight ⇑η := by
      funext i
      have h4 := congrFun hcon i
      simp only [Finsupp.coe_add, Finsupp.coe_neg, CartanDatum.toWeight_add,
        CartanDatum.toWeight_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at h4
      linarith
    exact DFunLike.coe_injective (hC.toWeight_injective h3)
  · -- `e` kills the basis vector
    have hv := Uq.smul_mem_weightSpace_of_mem_gradedPart he (hb a)
    have h0 : e • b a = 0 := by
      by_contra hne0
      have hbot : weightSpace q (RootDatum.rootLattice C)
          (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
          (C.weight (y a + C.toWeight ⇑B')) ≠ ⊥ := fun hbot => hne0 (by
        rw [hbot] at hv
        exact (Submodule.mem_bot _).mp hv)
      obtain ⟨-, hvac, hEv⟩ := isHighestWeightVector_simpleVac q (RootDatum.rootLattice C)
        (C.weight fun i => (x i : ℤ))
      obtain ⟨ν, hν⟩ := Uq.exists_of_weightSpace_ne_bot hq hvac hEv (span_simpleVac _ _ _) hbot
      rw [ha] at hν
      have h4 : C.toWeight (⇑B - ⇑B') = C.toWeight fun i => (ν.count i : ℤ) := by
        rw [CartanDatum.toWeight_sub]
        funext i
        have h5 := congrFun hν i
        simp only [Pi.sub_apply, Pi.add_apply] at h5 ⊢
        linarith
      have h5 := hC.toWeight_injective h4
      apply h1
      refine DFunLike.coe_injective (eq_of_le_of_sum_le (fun i => ?_) hsum)
      have h7 := congrFun h5 i
      simp only [Pi.sub_apply] at h7
      have h8 := Int.natCast_nonneg (ν.count i)
      omega
    rw [mul_smul, h0, smul_zero, map_zero, Finsupp.zero_apply]

/-- In the simple module `L(x)` with a basis of weight vectors, a homogeneous element `e` of
degree `B` maps a basis vector of weight `x - B` into the highest weight space, on which `K_γ`
acts by the scalar `q ^ (γ, x)`. -/
theorem K_smul_smul_basis (x : I → ℕ) {ι : Type*}
    (b : Module.Basis ι k
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))))
    (y : ι → I → ℤ)
    (hb : ∀ a, b a ∈ weightSpace q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))) (C.weight (y a)))
    {B : I →₀ ℤ} {e : Uq k q (RootDatum.rootLattice C)}
    (he : e ∈ Uq.gradedPart k q (RootDatum.rootLattice C) B) {a : ι}
    (ha : y a = (fun i => (x i : ℤ)) - C.toWeight ⇑B) (γ : I →₀ ℤ) :
    Uq.K k q (RootDatum.rootLattice C) γ • e • b a =
      ((q ^ C.weight (fun i => (x i : ℤ)) γ : kˣ) : k) • e • b a := by
  have h1 := Uq.smul_mem_weightSpace_of_mem_gradedPart he (hb a)
  rw [ha, sub_add_cancel] at h1
  exact h1 γ

end Blocks

end UhB

namespace Uq

section Separation

open UhB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

/-- The simple module of a dominant weight has a finite basis of weight vectors, with weights
given by their coordinates. -/
theorem exists_basis_weight_simpleModule (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : I → ℕ) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) k
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))))
      (y : Fin d → I → ℤ), ∀ a, b a ∈ weightSpace q (RootDatum.rootLattice C)
        (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ)))
        (C.weight (y a)) := by
  have hx : C.IsDominant fun i => (x i : ℤ) := fun i => Int.natCast_nonneg _
  have := finiteDimensional_simpleModule (k := k) (q := q) hC hq hx
  have hV : ⨆ wt ∈ Set.range fun z : I → ℤ => C.weight z, weightSpace q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))) wt = ⊤ := by
    rw [eq_top_iff, ← Uq.iSup_weightSpace_of_span (K_smul_simpleVac q (RootDatum.rootLattice C) _)
      (E_smul_simpleVac q (RootDatum.rootLattice C) _)
      (span_simpleVac q (RootDatum.rootLattice C) _)]
    refine iSup₂_le fun wt hwt => ?_
    obtain ⟨ν, -, rfl⟩ := hwt
    exact le_iSup₂_of_le _ ⟨_, rfl⟩ le_rfl
  obtain ⟨d, b, wt, hb⟩ := exists_basis_mem_weightSpace hq hV
  choose y hy using fun a => (hb a).1
  exact ⟨d, b, y, fun a => by rw [show C.weight (y a) = wt a from hy a]; exact (hb a).2⟩

/-- **The simple modules separate the quantum group.**  For a Cartan datum of finite type, `q`
not a root of unity and `2 ≠ 0` in `k`, an element of the quantum group that acts by zero on the
simple modules of all the dominant weights is zero. -/
theorem eq_zero_of_forall_smul_simpleModule_eq_zero (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (h2 : (2 : k) ≠ 0)
    {u : Uq k q (RootDatum.rootLattice C)}
    (hu : ∀ (x : I → ℕ)
      (v : SimpleModule q (RootDatum.rootLattice C) (C.weight fun i => (x i : ℤ))), u • v = 0) :
    u = 0 := by
  classical
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  have hred : C.IsReducedWord w := hw.1
  obtain ⟨hdeg, -, hE, hF⟩ :=
    Uq.linearIndependent_pbwMonomial (k := k) hC hq hw
  -- the weights of the ordered monomials
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin w.length → ℕ) → I →₀ ℤ,
      ∀ n, wt n = ∑ r, n r • C.wordRoot w r := ⟨_, fun _ => rfl⟩
  have hwt0 : ∀ n, 0 ≤ wt n := fun n => by
    rw [hwt]
    exact Finset.sum_nonneg fun r _ =>
      nsmul_nonneg (CartanDatum.IsReducedWord.wordRoot_nonneg C hred r) _
  have hdegwt : ∀ n, ((pbwDeg C w n : ℕ) : ℤ) = ∑ i, wt n i := fun n => by
    rw [hwt]
    exact natCast_pbwDeg C hred n
  -- the ordered monomials in the divided powers
  obtain ⟨eD, heD⟩ : ∃ eD : (Fin w.length → ℕ) →
      Uq (k) q (RootDatum.rootLattice C),
      eD = pbwDividedE q C
        (Uq.E (k) q (RootDatum.rootLattice C))
        (Uq.F (k) q (RootDatum.rootLattice C))
        (fun i => Uq.K (k) q (RootDatum.rootLattice C)
          (Finsupp.single i 1))
        (fun i => Uq.K (k) q (RootDatum.rootLattice C)
          (Finsupp.single i (-1))) w := ⟨_, rfl⟩
  obtain ⟨fD, hfD⟩ : ∃ fD : (Fin w.length → ℕ) →
      Uq (k) q (RootDatum.rootLattice C),
      fD = pbwDividedF q C
        (Uq.E (k) q (RootDatum.rootLattice C))
        (Uq.F (k) q (RootDatum.rootLattice C))
        (fun i => Uq.K (k) q (RootDatum.rootLattice C)
          (Finsupp.single i 1))
        (fun i => Uq.K (k) q (RootDatum.rootLattice C)
          (Finsupp.single i (-1))) w := ⟨_, rfl⟩
  have hEli : LinearIndependent (k) eD ∧ ∀ n, eD n ∈
      Uq.posPart (k) q (RootDatum.rootLattice C) := by
    rw [heD]
    exact linearIndependent_pbwDividedE_and_mem_posPart hq w hE.1 hE.2
  have hFli : LinearIndependent (k) fD ∧ ∀ m, fD m ∈
      Uq.negPart (k) q (RootDatum.rootLattice C) := by
    rw [hfD]
    exact linearIndependent_pbwDividedF_and_mem_negPart hq w hF.1 hF.2
  have hEdeg : ∀ n, eD n ∈
      Uq.gradedPart (k) q (RootDatum.rootLattice C) (wt n) :=
    fun n => by
      rw [heD, hwt]
      exact pbwDividedE_mem_gradedPart w (fun r => (hdeg r).1) n
  have hFdeg : ∀ m, fD m ∈
      Uq.gradedPart (k) q (RootDatum.rootLattice C) (-wt m) :=
    fun m => by
      rw [hfD, hwt]
      exact Uq.pbwDividedF_mem_gradedPart w (fun r => (hdeg r).2) m
  -- the basis `F^(m) K_m K_γ E^(n)`
  obtain ⟨-, ⟨bas, hbas⟩, -⟩ := Uq.pbw_basis_dividedPowers_of_linearIndependent hq h2 w
    (fun r => (hdeg r).2) hE.1 hE.2 hF.1 hF.2
  have hbas' : ∀ m n γ, bas (m, n, γ) =
      fD m * Uq.K (k) q (RootDatum.rootLattice C) (wt m) *
        Uq.K (k) q (RootDatum.rootLattice C) γ * eD n := by
    intro m n γ
    rw [hbas, hfD, heD, hwt]
  -- the characters `x ↦ q ^ (γ, x)`
  obtain ⟨χ, hχ⟩ : ∃ χ : (I → ℕ) → (I →₀ ℤ) → k, ∀ x γ, χ x γ =
      ((q ^ C.weight (fun i => (x i : ℤ)) γ : kˣ) :
        k) := ⟨_, fun _ _ => rfl⟩
  have hχ0 : ∀ x γ, χ x γ ≠ 0 := fun x γ => by
    rw [hχ]
    exact Units.ne_zero _
  have hχadd : ∀ x x' γ, χ (x + x') γ = χ x γ * χ x' γ := fun x x' γ => by
    have h1 : (fun i => (((x + x') i : ℕ) : ℤ)) = (fun i => (x i : ℤ)) + fun i => (x' i : ℤ) := by
      funext i
      simp
    rw [hχ, hχ, hχ, h1, CartanDatum.weight_add, AddMonoidHom.add_apply, zpow_add, Units.val_mul]
  have hχzero : ∀ γ, χ 0 γ = 1 := fun γ => by
    have h1 : (fun i => (((0 : I → ℕ) i : ℕ) : ℤ)) = 0 := by
      funext i
      simp
    rw [hχ, h1, CartanDatum.weight_zero, AddMonoidHom.zero_apply, zpow_zero, Units.val_one]
  have hχsingle : ∀ (i : I) γ, χ (Pi.single i 1) γ =
      (((q ^ C.d i) ^ γ i : kˣ) : k) := fun i γ => by
    have h1 : C.weight (fun j => (((Pi.single i 1 : I → ℕ) j : ℕ) : ℤ)) γ = (C.d i : ℤ) * γ i := by
      rw [CartanDatum.weight_apply, Finsupp.sum_fintype _ _ fun j => by rw [zero_mul],
        Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
          (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
      push_cast
      ring
    rw [hχ, h1, zpow_mul, zpow_natCast]
  -- reduction to the vanishing of the coordinates
  by_contra hu0
  obtain ⟨c, hc⟩ : ∃ c, c = bas.repr u := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := fun h => hu0 (by
    rw [hc] at h
    exact (LinearEquiv.map_eq_zero_iff bas.repr).mp h)
  -- a term whose `E^(n)` has the least height
  obtain ⟨⟨m₀, n₀, γ₀⟩, hσ₀, hmin⟩ := Finset.exists_min_image c.support
    (fun σ => pbwDeg C w σ.2.1) (Finsupp.support_nonempty_iff.mpr hc0)
  obtain ⟨M, hM⟩ : ∃ M : Finset (Fin w.length → ℕ), M = c.support.image Prod.fst := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Finset (Fin w.length → ℕ), N = c.support.image fun σ => σ.2.1 :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Finset (I →₀ ℤ), G = c.support.image fun σ => σ.2.2 := ⟨_, rfl⟩
  have hsub : c.support ⊆ M ×ˢ N ×ˢ G := fun σ hσ => by
    rw [Finset.mem_product, Finset.mem_product, hM, hN, hG]
    exact ⟨Finset.mem_image_of_mem _ hσ, Finset.mem_image_of_mem _ hσ,
      Finset.mem_image_of_mem _ hσ⟩
  have hu_eq : u = ∑ m ∈ M, ∑ n ∈ N, ∑ γ ∈ G, c (m, n, γ) • bas (m, n, γ) := by
    have h1 : u = ∑ σ ∈ M ×ˢ N ×ˢ G, c σ • bas σ := by
      rw [← Finsupp.sum_of_support_subset c hsub (fun σ a => a • bas σ) fun σ _ =>
        zero_smul _ _, hc]
      exact (bas.linearCombination_repr u).symm
    rw [h1, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_product]
  -- the coordinates of the least term against the characters
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : I → ℕ, x₀ = fun i => max (wt m₀ i).toNat (wt n₀ i).toNat :=
    ⟨_, rfl⟩
  have hp : ∀ z : I → ℕ, ∑ γ ∈ G, c (m₀, n₀, γ) * χ (x₀ + z) γ = 0 := by
    intro z
    have hηx : ∀ i, wt m₀ i ≤ ((x₀ + z) i : ℕ) := fun i => by
      have h1 : (wt m₀ i).toNat ≤ (x₀ + z) i := by
        rw [hx₀, Pi.add_apply]
        exact (le_max_left _ _).trans (Nat.le_add_right _ _)
      exact Int.toNat_le.mp h1
    have hBx : ∀ i, wt n₀ i ≤ ((x₀ + z) i : ℕ) := fun i => by
      have h1 : (wt n₀ i).toNat ≤ (x₀ + z) i := by
        rw [hx₀, Pi.add_apply]
        exact (le_max_right _ _).trans (Nat.le_add_right _ _)
      exact Int.toNat_le.mp h1
    obtain ⟨d, b, y, hb⟩ := exists_basis_weight_simpleModule hC hq (x₀ + z)
    have hkill := hu (x₀ + z)
    refine eq_zero_of_forall_sum_mul_repr_eq_zero hC hq (x₀ + z) b y hb fD eD hFli.1 hEli.1
      (hwt0 m₀) hηx (hwt0 n₀) hBx (M.filter fun m => wt m = wt m₀)
      (N.filter fun n => wt n = wt n₀) (fun m _ => hFli.2 m)
      (fun m hm => (Finset.mem_filter.mp hm).2 ▸ hFdeg m) (fun n _ => hEli.2 n)
      (fun n hn => (Finset.mem_filter.mp hn).2 ▸ hEdeg n)
      (fun m n => ∑ γ ∈ G, c (m, n, γ) * χ (x₀ + z) γ) (fun a' a ha' ha => ?_) m₀
      (Finset.mem_filter.mpr ⟨by rw [hM]; exact Finset.mem_image_of_mem _ hσ₀, rfl⟩) n₀
      (Finset.mem_filter.mpr ⟨by rw [hN]; exact Finset.mem_image_of_mem _ hσ₀, rfl⟩)
    -- the terms of other weights do not contribute
    have hV : ∀ m n γ, ¬(wt m = wt m₀ ∧ wt n = wt n₀) →
        c (m, n, γ) * b.repr (bas (m, n, γ) • b a) a' = 0 := by
      intro m n γ hne
      by_cases hc' : c (m, n, γ) = 0
      · rw [hc', zero_mul]
      have h1 : pbwDeg C w n₀ ≤ pbwDeg C w n := hmin (m, n, γ) (Finsupp.mem_support_iff.mpr hc')
      have h3 : ∑ i, wt n₀ i ≤ ∑ i, wt n i := by
        rw [← hdegwt, ← hdegwt]
        exact_mod_cast h1
      have h4 : fD m * Uq.K (k) q (RootDatum.rootLattice C) (wt m) *
          Uq.K (k) q (RootDatum.rootLattice C) γ ∈
          Uq.gradedPart (k) q (RootDatum.rootLattice C) (-wt m) := by
        have h5 := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hFdeg m)
          (Uq.K_mem_gradedPart (k) q (RootDatum.rootLattice C) (wt m)))
          (Uq.K_mem_gradedPart (k) q (RootDatum.rootLattice C) γ)
        rwa [add_zero, add_zero] at h5
      rw [hbas', repr_mul_smul_eq_zero_of_ne hC hq (x₀ + z) b y hb h4 (hEdeg n) h3 hne ha' ha,
        mul_zero]
    -- on the terms of these weights `K_γ` acts by the character
    have hS : ∀ m n γ, wt m = wt m₀ → wt n = wt n₀ →
        c (m, n, γ) * b.repr (bas (m, n, γ) • b a) a' = c (m, n, γ) * χ (x₀ + z) γ *
          b.repr ((fD m * Uq.K (k) q (RootDatum.rootLattice C)
            (wt m₀) * eD n) • b a) a' := by
      intro m n γ hm hn
      have h1 : bas (m, n, γ) • b a = χ (x₀ + z) γ •
          (fD m * Uq.K (k) q (RootDatum.rootLattice C)
            (wt m₀) * eD n) • b a := by
        rw [hbas', hm, mul_smul, mul_smul _ (eD n), mul_smul _ (Uq.K _ _ _ γ),
          K_smul_smul_basis (x₀ + z) b y hb (hn ▸ hEdeg n) ha γ, ← hχ, smul_comm]
      rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact (mul_assoc _ _ _).symm
    have h0 : ∑ m ∈ M, ∑ n ∈ N, ∑ γ ∈ G, c (m, n, γ) * b.repr (bas (m, n, γ) • b a) a' = 0 := by
      have h1 := congrArg (fun v => b.repr v a') (hkill (b a))
      simp only [map_zero, Finsupp.zero_apply] at h1
      rw [← h1]
      conv_rhs => rw [hu_eq]
      simp only [Finset.sum_smul, map_sum, Finsupp.finsetSum_apply, smul_assoc, map_smul,
        Finsupp.smul_apply, smul_eq_mul]
    rw [← h0, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with h2
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun γ _ => (hS m n γ h1 h2).symm
      · exact (Finset.sum_eq_zero fun γ _ => hV m n γ fun h => h2 h.2).symm
    · exact (Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun γ _ =>
        hV m n γ fun h => h1 h.1).symm
  -- distinct characters are linearly independent
  obtain ⟨Χ, hΧ⟩ : ∃ Χ : (I →₀ ℤ) → (Multiplicative (I → ℕ) →* k),
      ∀ γ z, Χ γ z = χ (Multiplicative.toAdd z) γ :=
    ⟨fun γ => { toFun := fun z => χ (Multiplicative.toAdd z) γ
                map_one' := hχzero γ
                map_mul' := fun z z' => hχadd _ _ γ }, fun _ _ => rfl⟩
  have hΧinj : Function.Injective Χ := by
    intro γ γ' h
    refine Finsupp.ext fun i => ?_
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i 1))
    rw [hΧ, hΧ, toAdd_ofAdd, hχsingle, hχsingle] at h1
    have h3 : (q ^ C.d i) ^ (γ i - γ' i) = 1 := by
      rw [zpow_sub, Units.ext h1, mul_inv_cancel]
    have h4 := Uq.zpow_eq_one_of_pow_ne_one hq (C.d_pos i).ne' _ h3
    omega
  have hli := (linearIndependent_monoidHom (Multiplicative (I → ℕ))
    (k)).comp Χ hΧinj
  have h1 := linearIndependent_iff'.mp hli G (fun γ => c (m₀, n₀, γ) * χ x₀ γ) (by
    funext z
    rw [Finset.sum_apply, Pi.zero_apply, ← hp (Multiplicative.toAdd z)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Pi.smul_apply, Function.comp_apply, hΧ, smul_eq_mul, hχadd, mul_assoc]) γ₀ (by
    rw [hG]
    exact Finset.mem_image_of_mem _ hσ₀)
  exact Finsupp.mem_support_iff.mp hσ₀ ((mul_eq_zero.mp h1).resolve_right (hχ0 x₀ γ₀))

end Separation

end Uq

namespace UhB

section Injective

variable {I : Type*} [DecidableEq I] [Fintype I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧}

/-- **The comparison map is injective.**  For a Cartan datum of finite type, a field `k` of
characteristic zero and a power series `t` with nonzero constant coefficient, the comparison
map from the quantum group over the field of fractions of `k⟦X⟧`, at the image of
`q = e^{t h}`, to the extension of scalars of `U_h(𝔤)` is injective. -/
theorem ofUq_injective (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) :
    Function.Injective (ofUq k C t ht) := by
  classical
  refine (injective_iff_map_eq_zero (ofUq k C t ht)).mpr fun u hu =>
    Uq.eq_zero_of_forall_smul_simpleModule_eq_zero hC (qFrac_pow_ne_one k t ht) ?_
      fun x => smul_simpleModule_eq_zero_of_ofUq_eq_zero hC ht x hu
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  have h3 : (2 : FractionRing k⟦X⟧) = algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (PowerSeries.C 2) := by
    rw [map_ofNat, map_ofNat]
  rw [h3]
  intro h4
  have h5 := (IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)) (h4.trans (map_zero _).symm)
  have h6 := congrArg (PowerSeries.constantCoeff (R := k)) h5
  rw [PowerSeries.constantCoeff_C, map_zero] at h6
  exact two_ne_zero h6

end Injective

end UhB

namespace Uq

section FieldChange

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K₀ K : Type*} [Field K₀]
  [Field K] {σ : K₀ →+* K} {q₀ : K₀ˣ} {q : Kˣ}

/-- **The change of the ground field is injective.**  For a Cartan datum of finite type and
`q₀` not a root of unity, the ring homomorphism from the quantum group over `K₀` at `q₀` to the
quantum group over `K` at `q = σ q₀` induced by a homomorphism of fields `σ : K₀ → K` is
injective: it carries the PBW basis `f^n K_j e^m` of a longest word to the PBW basis. -/
theorem fieldChange_injective (hq : Units.map (σ : K₀ →* K) q₀ = q) (hC : C.IsFiniteType)
    (hq₀ : ∀ n : ℕ, n ≠ 0 → q₀ ^ n ≠ 1) :
    Function.Injective (fieldChange σ q₀ q (RootDatum.rootLattice C) hq) := by
  classical
  have hq' : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn h => by
    rw [← hq, ← map_pow] at h
    exact hq₀ n hn (Units.map_injective σ.injective (h.trans (map_one _).symm))
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨-, -, -, b₀, hb₀⟩ := pbw_basis_of_isLongestWord (k := K₀) (q := q₀) hC hq₀ hw
  obtain ⟨-, -, -, b, hb⟩ := pbw_basis_of_isLongestWord (k := K) (q := q) hC hq' hw
  have hmap : ∀ s, fieldChange σ q₀ q (RootDatum.rootLattice C) hq (b₀ s) = b s := by
    rintro ⟨n, j, m⟩
    rw [hb₀, hb, map_mul, map_mul, fieldChange_K, pbwMonomialF, pbwMonomialF, pbwMonomialE,
      pbwMonomialE, map_list_prod, map_list_prod, List.map_reverse, List.map_ofFn,
      List.map_ofFn]
    simp only [Function.comp_def, map_pow, fieldChange_rootVectorE hq hq₀,
      fieldChange_rootVectorF hq hq₀]
  refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
  have h1 : u = ∑ s ∈ (b₀.repr u).support, b₀.repr u s • b₀ s :=
    (b₀.linearCombination_repr u).symm
  rw [h1, map_sum] at hu
  simp only [fieldChange_smul, hmap] at hu
  have h2 := linearIndependent_iff'.mp b.linearIndependent (b₀.repr u).support
    (fun s => σ (b₀.repr u s)) hu
  have h3 : b₀.repr u = 0 := Finsupp.ext fun s => by
    by_cases hs : s ∈ (b₀.repr u).support
    · exact σ.injective ((h2 s hs).trans (map_zero σ).symm)
    · exact Finsupp.notMem_support_iff.mp hs
  exact (LinearEquiv.map_eq_zero_iff b₀.repr).mp h3

end FieldChange

end Uq

namespace UhB

section Composite

variable {I : Type*} [DecidableEq I] [Fintype I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧} {K₀ : Type*} [Field K₀] {σ : K₀ →+* FractionRing k⟦X⟧}
  {q₀ : K₀ˣ}

/-- For a Cartan datum of finite type, the change of the ground field along a homomorphism of
fields `σ : K₀ → Frac k⟦X⟧` carrying `q₀` to the image of `q = e^{t h}`, followed by the
comparison map to the extension of scalars of `U_h(𝔤)`, is injective. -/
theorem ofUq_comp_fieldChange_injective
    (hq : Units.map (σ : K₀ →* FractionRing k⟦X⟧) q₀ = qFrac k t) (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) :
    Function.Injective ((ofUq k C t ht).toRingHom.comp
      (Uq.fieldChange σ q₀ (qFrac k t) (RootDatum.rootLattice C) hq)) := by
  have hq₀ : ∀ n : ℕ, n ≠ 0 → q₀ ^ n ≠ 1 := fun n hn h =>
    qFrac_pow_ne_one k t ht n hn (by rw [← hq, ← map_pow, h, map_one])
  rw [RingHom.coe_comp]
  exact (ofUq_injective hC ht).comp (Uq.fieldChange_injective hq hC hq₀)

end Composite

end UhB

end QuantumGroup
