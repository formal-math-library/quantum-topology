import Canon.Lemmas.Soergel.ConeHomology
import Canon.Lemmas.Soergel.Normalisation
import Canon.Lemmas.Soergel.RouquierBraid
import Canon.Lemmas.Soergel.Symmetrizer.ConeCalculus

/-!
# The growth rule of the Elias–Hogancamp recursion

When a strand wraps once around a symmetrizer `K_l`, the result is an extension of the larger
symmetrizer `K_{l+1}` by a shifted copy of `K_l` (Elias–Hogancamp, Proposition 2.18 and the proof
of Proposition 4.20). If the triply graded homologies of the two ends are free and lie in
homological degrees of one parity, the homology of the middle term is free, lies in the same
degrees, and its ranks are the sums of the ranks of the ends. This file contains the two halves
of this argument for arbitrary complexes of graded bimodules: the mapping cone, and the parity
argument.

## Main definitions

* `Soergel.HHH.IsFreeOfParity M p`: the triply graded homology of `M` is free of finite rank in
  every tridegree and vanishes in the homological degrees `b` with `b + p` odd.

## Main results

* `Soergel.HHH.isFreeOfParity_of_cone`: the parity argument for the third term `B` of a cone
  `(A → B)`, knowing `A` and the cone.
* `Soergel.BimoduleComplex.IsCone.isFreeOfParity_target`,
  `Soergel.BimoduleComplex.IsCone.isEvenFree_target`: the same for the predicate `IsCone`: if `C`
  is a mapping cone of a map `M → N` and the homologies of `M` and `C` are free and lie in the
  degrees of one parity, so is that of `N`, and the ranks add up.
* `Soergel.HHH.nonempty_linearEquiv_conj_tensor`: conjugation of `F(g) ⊗ E` by a braid whose
  complex commutes with `E` does not change the triply graded homology.
* `Soergel.BimoduleComplex.IsCone.tensor_of_absorb`: the growth rule as a mapping cone, for
  arbitrary complexes `E' ≃ cone (Q^(2+c) T^d (Y ⊗ E) → Q^c T^d (X ⊗ E))` and `P` with
  `P ⊗ Y ≃ R` and `P ⊗ E' ≃ Q^c T^d E'`: then `U ⊗ E' ≃ cone (Q² (U ⊗ E) → U ⊗ P ⊗ X ⊗ E)`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The triply graded homology of `M` is free of finite rank in every tridegree, and it is
concentrated in the homological degrees of the parity of `p`: it vanishes in every homological
degree `b` such that `b + p` is odd. -/
def HHH.IsFreeOfParity (M : BimoduleComplex k n) (p : ℤ) : Prop :=
  ∀ a j b : ℤ, Module.Free k (HHH M a j b) ∧ Module.Finite k (HHH M a j b) ∧
    (Odd (b + p) → Subsingleton (HHH M a j b))

theorem HHH.isEvenFree_iff_isFreeOfParity_zero (M : BimoduleComplex k n) :
    HHH.IsEvenFree M ↔ HHH.IsFreeOfParity M 0 := by
  simp only [HHH.IsEvenFree, HHH.IsFreeOfParity, add_zero]

/-- Transport along isomorphisms that shift the internal degree by `c` and the homological
degree by `d`. -/
theorem HHH.IsFreeOfParity.of_linearEquiv {M N : BimoduleComplex k n} {p : ℤ}
    (h : HHH.IsFreeOfParity N p) (c d : ℤ)
    (e : ∀ a j b : ℤ, Nonempty (HHH M a j b ≃ₗ[k] HHH N (a + c) j (b + d))) :
    HHH.IsFreeOfParity M (p + d) := by
  intro a j b
  obtain ⟨e⟩ := e a j b
  obtain ⟨h1, h2, h3⟩ := h (a + c) j (b + d)
  refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, fun hb => ?_⟩
  have : Subsingleton (HHH N (a + c) j (b + d)) := h3 (by rwa [add_assoc, add_comm d p])
  exact e.toEquiv.subsingleton

/-- Transport along isomorphisms that preserve the three degrees. -/
theorem HHH.IsFreeOfParity.of_linearEquiv' {M N : BimoduleComplex k n} {p : ℤ}
    (h : HHH.IsFreeOfParity N p)
    (e : ∀ a j b : ℤ, Nonempty (HHH M a j b ≃ₗ[k] HHH N a j b)) :
    HHH.IsFreeOfParity M p := by
  intro a j b
  obtain ⟨e⟩ := e a j b
  obtain ⟨h1, h2, h3⟩ := h a j b
  refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, fun hb => ?_⟩
  have : Subsingleton (HHH N a j b) := h3 hb
  exact e.toEquiv.subsingleton

/-- The triply graded homology of a shifted complex, with the degrees of the target named. -/
theorem HHH.nonempty_linearEquiv_shift (M : BimoduleComplex k n) (a b p j q p' q' : ℤ)
    (hp : p' = p - a) (hq : q' = q - b) :
    Nonempty (HHH (M.shift a b) p j q ≃ₗ[k] HHH M p' j q') := by
  subst hp hq
  exact Crossing.HHH_shift_nonempty_linearEquiv M a b p j q

/-- **The parity argument for the last term of a cone.** Let `(A → B)` be the cone of a
homomorphism of homological degree one. If the triply graded homology of `A` is free and
concentrated in the homological degrees of the parity of `p + 1`, and that of the cone is free
and concentrated in the degrees of the parity of `p`, then that of `B` is free and concentrated
in the degrees of the parity of `p`, and its rank in homological degree `b` is the rank of that
of `A` in degree `b - 1` plus the rank of that of the cone in degree `b`. -/
theorem HHH.isFreeOfParity_of_cone [Nontrivial k] (A B : BimoduleComplex k n)
    (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (p : ℤ)
    (hA : HHH.IsFreeOfParity A (p + 1)) (hC : HHH.IsFreeOfParity (cone A B f hf hd) p) :
    HHH.IsFreeOfParity B p ∧
      ∀ a j b : ℤ, Module.finrank k (HHH B a j b) =
        Module.finrank k (HHH A a j (b - 1)) + Module.finrank k (HHH (cone A B f hf hd) a j b) := by
  have key : ∀ a j b : ℤ, (Module.Free k (HHH B a j b) ∧ Module.Finite k (HHH B a j b) ∧
      Module.finrank k (HHH B a j b) =
        Module.finrank k (HHH A a j (b - 1)) +
          Module.finrank k (HHH (cone A B f hf hd) a j b)) ∧
      (Odd (b + p) → Subsingleton (HHH B a j b)) := by
    intro a j b
    obtain ⟨α, β, δ, h1, h2, h3⟩ := HHH.exists_cone_exact A B f hf hd a j
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by ring⟩
    rw [add_sub_cancel_right]
    have i1 := (hA a j b').1
    have i2 := (hA a j b').2.1
    have i3 := (hC a j (b' + 1)).1
    have i4 := (hC a j (b' + 1)).2.1
    rcases Int.even_or_odd (b' + 1 + p) with hb | hb
    · -- the two neighbours of the sequence vanish
      have hC0 : Subsingleton (HHH (cone A B f hf hd) a j b') :=
        (hC a j b').2.2 (by
          have : b' + p = (b' + 1 + p) - 1 := by ring
          rw [this]
          exact hb.sub_odd odd_one)
      have hA0 : Subsingleton (HHH A a j (b' + 1)) :=
        (hA a j (b' + 1)).2.2 (by
          have : b' + 1 + (p + 1) = (b' + 1 + p) + 1 := by ring
          rw [this]
          exact hb.add_one)
      have hδ : Function.Injective (δ b') := by
        refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
        obtain ⟨z, rfl⟩ := (h2 b' x).1 hx
        rw [Subsingleton.elim z 0, map_zero]
      have hα : Function.Surjective (α (b' + 1)) := fun z =>
        (h1 (b' + 1) z).1 (Subsingleton.elim _ _)
      refine ⟨free_finite_finrank_of_shortExact hδ hα (h3 b'), fun hb' => ?_⟩
      exact absurd hb (Int.not_even_iff_odd.2 hb')
    · have hC0 : Subsingleton (HHH (cone A B f hf hd) a j (b' + 1)) := (hC a j (b' + 1)).2.2 hb
      have hA0 : Subsingleton (HHH A a j b') :=
        (hA a j b').2.2 (by
          have : b' + (p + 1) = b' + 1 + p := by ring
          rw [this]
          exact hb)
      have hB0 : Subsingleton (HHH B a j (b' + 1)) := by
        refine ⟨fun y y' => ?_⟩
        have h0 : ∀ y : HHH B a j (b' + 1), y = 0 := by
          intro y
          obtain ⟨x, rfl⟩ := (h3 b' y).1 (Subsingleton.elim _ _)
          rw [Subsingleton.elim x 0, map_zero]
        rw [h0 y, h0 y']
      refine ⟨⟨Module.Free.of_subsingleton k _, Module.Finite.of_finite, ?_⟩, fun _ => hB0⟩
      rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton,
        Module.finrank_zero_of_subsingleton]
  exact ⟨fun a j b => ⟨(key a j b).1.1, (key a j b).1.2.1, (key a j b).2⟩,
    fun a j b => (key a j b).1.2.2⟩

/-- **Parity, the last term unknown.** Let `C` be the mapping cone of a map from `M` to `N`.
If the triply graded homologies of `M` and of `C` are free and concentrated in the homological
degrees of the parity of `p`, then so is that of `N`, and in every tridegree its rank is the sum
of the ranks of those of `M` and of `C`. -/
theorem BimoduleComplex.IsCone.isFreeOfParity_target [Nontrivial k] {C M N : BimoduleComplex k n}
    (h : IsCone C M N) {p : ℤ} (hM : HHH.IsFreeOfParity M p) (hC : HHH.IsFreeOfParity C p) :
    HHH.IsFreeOfParity N p ∧ ∀ a j b : ℤ, Module.finrank k (HHH N a j b) =
      Module.finrank k (HHH M a j b) + Module.finrank k (HHH C a j b) := by
  obtain ⟨φ, e⟩ := h
  obtain ⟨hf, hd, hc⟩ := twist_eq_cone φ
  rw [hc] at e
  have eA : ∀ a j b : ℤ, Nonempty (HHH (M.shift 0 (-1)) a j b ≃ₗ[k] HHH M (a + 0) j (b + 1)) :=
    fun a j b => HHH.nonempty_linearEquiv_shift M 0 (-1) a j b _ _ (by ring) (by ring)
  obtain ⟨hN, hrank⟩ := HHH.isFreeOfParity_of_cone (M.shift 0 (-1)) N φ.toFun hf hd p
    (hM.of_linearEquiv 0 1 eA)
    (hC.of_linearEquiv' fun a j b =>
      (e.homotopyEquivalent.nonempty_linearEquiv_HHH a j b).map LinearEquiv.symm)
  refine ⟨hN, fun a j b => ?_⟩
  obtain ⟨e₁⟩ := eA a j (b - 1)
  rw [hrank a j b, e₁.finrank_eq, add_zero, sub_add_cancel,
    e.homotopyEquivalent.finrank_HHH_eq a j b]

/-- **Parity, the last term unknown.** Let `C` be the mapping cone of a map from `M` to `N`.
If the triply graded homologies of `M` and of `C` are even and free, then so is that of `N`, and
in every tridegree its rank is the sum of the ranks of those of `M` and of `C`. -/
theorem BimoduleComplex.IsCone.isEvenFree_target [Nontrivial k] {C M N : BimoduleComplex k n}
    (h : IsCone C M N) (hM : HHH.IsEvenFree M) (hC : HHH.IsEvenFree C) :
    HHH.IsEvenFree N ∧ ∀ a j b : ℤ, Module.finrank k (HHH N a j b) =
      Module.finrank k (HHH M a j b) + Module.finrank k (HHH C a j b) := by
  obtain ⟨hN, hrank⟩ := h.isFreeOfParity_target
    ((HHH.isEvenFree_iff_isFreeOfParity_zero M).1 hM)
    ((HHH.isEvenFree_iff_isFreeOfParity_zero C).1 hC)
  exact ⟨(HHH.isEvenFree_iff_isFreeOfParity_zero N).2 hN, hrank⟩

/-! ### Braids -/

/-- **Conjugation by a braid that commutes with the complex.** If the Rouquier complex of the
braid `c` commutes with `E` up to homotopy equivalence, then the triply graded homology of
`F(c g c⁻¹) ⊗ E` is that of `F(g) ⊗ E`, for every braid `g`. -/
theorem HHH.nonempty_linearEquiv_conj_tensor {E : BimoduleComplex k n}
    (hE : E.RightFreeUpToHtpy) {c : Braid.BraidGroup n} (hc : c ∈ commutingBraids E)
    (g : Braid.BraidGroup n) (a j b : ℤ) :
    Nonempty (HHH ((rouquierBraid k n (c * g * c⁻¹)).tensor E) a j b ≃ₗ[k]
      HHH ((rouquierBraid k n g).tensor E) a j b) := by
  have hc' : HtpyEquiv ((rouquierBraid k n c⁻¹).tensor E) (E.tensor (rouquierBraid k n c⁻¹)) :=
    mem_commutingBraids.1 (inv_mem hc)
  have h : HtpyEquiv ((rouquierBraid k n (c * g * c⁻¹)).tensor E)
      (((rouquierBraid k n c).tensor ((rouquierBraid k n g).tensor E)).tensor
        (rouquierBraid k n c⁻¹)) :=
    ((((htpyEquiv_rouquierBraid_mul k n (c * g) c⁻¹).trans
      ((htpyEquiv_rouquierBraid_mul k n c g).tensor (HtpyEquiv.refl _))).tensor
        (HtpyEquiv.refl E)).trans
      ((HtpyEquiv.assoc _ _ _).trans ((HtpyEquiv.refl _).tensor hc'))).trans
      (((HtpyEquiv.assoc _ _ _).trans
        ((HtpyEquiv.refl _).tensor (HtpyEquiv.assoc _ _ _).symm)).trans
          (HtpyEquiv.assoc _ _ _).symm)
  obtain ⟨e₁⟩ := h.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_conj c
    (exists_rightFree_htpyEquiv_rouquierBraid_tensor g hE) a j b
  exact ⟨e₁.trans e₂⟩

/-! ### The growth rule as a mapping cone -/

/-- **The growth rule, as a mapping cone.** Let `E'` be the mapping cone of a chain map
`Q^c' T^d (Y ⊗ E) → Q^c T^d (X ⊗ E)` with `c' = 2 + c`, let `P` be a complex with `P ⊗ Y ≃ R`,
and suppose that `E'` absorbs `P` with the shift `Q^c T^d`. Then, for every complex `U`, the
complex `U ⊗ E'` is the mapping cone of a chain map `Q² (U ⊗ E) → U ⊗ P ⊗ X ⊗ E`. -/
theorem BimoduleComplex.IsCone.tensor_of_absorb {E E' X Y P : BimoduleComplex k n} {c c' d : ℤ}
    (hcone : IsCone E' ((Y.tensor E).shift c' d) ((X.tensor E).shift c d)) (hc : c' = 2 + c)
    (hinv : HtpyEquiv (P.tensor Y) (regular k n))
    (habs : HtpyEquiv (P.tensor E') (E'.shift c d)) (U : BimoduleComplex k n) :
    IsCone (U.tensor E') ((U.tensor E).shift 2 0) (U.tensor (P.tensor (X.tensor E))) := by
  -- the three vertices of the cone tensored with `U ⊗ P` on the left
  have eC : HtpyEquiv ((U.tensor E').shift c d) ((U.tensor P).tensor E') :=
    ((HtpyEquiv.assoc U P E').trans (((HtpyEquiv.refl U).tensor habs).trans
      (HtpyEquiv.tensorShift U E' c d))).symm
  have eY : HtpyEquiv ((U.tensor P).tensor (Y.tensor E)) (U.tensor E) :=
    (HtpyEquiv.assoc U P (Y.tensor E)).trans ((HtpyEquiv.refl U).tensor
      ((HtpyEquiv.assoc P Y E).symm.trans
        ((hinv.tensor (HtpyEquiv.refl E)).trans (HtpyEquiv.leftUnit E))))
  have eM : HtpyEquiv ((U.tensor P).tensor ((Y.tensor E).shift c' d))
      (((U.tensor E).shift 2 0).shift c d) :=
    ((HtpyEquiv.tensorShift (U.tensor P) (Y.tensor E) c' d).trans (eY.shift c' d)).trans
      (HtpyEquiv.shift_shift (U.tensor E) 2 0 c d hc.symm (zero_add d)).symm
  have eN : HtpyEquiv ((U.tensor P).tensor ((X.tensor E).shift c d))
      ((U.tensor (P.tensor (X.tensor E))).shift c d) :=
    (HtpyEquiv.tensorShift (U.tensor P) (X.tensor E) c d).trans
      ((HtpyEquiv.assoc U P (X.tensor E)).shift c d)
  have h := ((((hcone.tensorLeft (U.tensor P)).of_htpyEquiv eC).congr eM eN).shift (-c) (-d))
  -- undo the shift
  have unshift : ∀ M : BimoduleComplex k n, HtpyEquiv ((M.shift c d).shift (-c) (-d)) M :=
    fun M => (HtpyEquiv.shift_shift M c d (-c) (-d) (add_neg_cancel c) (add_neg_cancel d)).trans
      (HtpyEquiv.shift_zero M)
  exact (h.of_htpyEquiv (unshift _).symm).congr (unshift _) (unshift _)

/-! ### Words -/

namespace Symmetrizer

theorem mem_rising {n a l : ℕ} {e : Bool} {x : Fin (n - 1) × Bool} (hx : x ∈ rising n a l e) :
    x.2 = e ∧ a ≤ x.1.val := by
  simp only [rising, List.mem_filterMap, List.mem_range] at hx
  obtain ⟨j, -, hj⟩ := hx
  by_cases h : a + j < n - 1
  · rw [dif_pos h, Option.some.injEq] at hj
    subst hj
    exact ⟨rfl, Nat.le_add_right a j⟩
  · rw [dif_neg h] at hj
    exact absurd hj (by simp)

theorem length_rising {n a l : ℕ} (e : Bool) (h : a + l ≤ n - 1) :
    (rising n a l e).length = l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [rising_succ n a l e (by omega), List.length_append, ih (by omega)]
    rfl

end Symmetrizer

end Soergel
