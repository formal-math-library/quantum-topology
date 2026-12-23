import Canon.Soergel.TwistedAction
import Canon.Lemmas.Soergel.RightFreeCrossing
import Canon.Lemmas.Soergel.Yified.CoTranslation
import Canon.Lemmas.Soergel.Yified.RightFreeHomotopy
import Canon.Lemmas.Soergel.Yified.TranslationCrossing
import Canon.Lemmas.Soergel.Yified.WordVanishing

/-!
# Translations for the words

The translations of a word are built by appending letters: on the tensor product of a complex
with translations and a complex with translations that are exact on the left, the sum of the two
translations is exact up to homotopy on both sides, and the homotopies on the right are removed
with an operator that exists because the product is free on the right.

## Main results

* `Soergel.TwistedAction.nonempty_translation_tensor`: appending a complex.
* `Soergel.TwistedAction.exists_translation`: the translations of a word.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

section Ring

variable {A : Type*} [Ring A] {D K x y : A}

/-- The commutator of `D K + K D` with an element that commutes with `D`. -/
theorem anticommutator_commutator (h : Commute D x) :
    (D * K + K * D) * x - x * (D * K + K * D) =
      D * (K * x - x * K) + (K * x - x * K) * D := by
  have h1 : K * D * x = K * x * D := by rw [mul_assoc, h.eq, mul_assoc]
  have h2 : x * (D * K) = D * x * K := by rw [← mul_assoc, ← h.eq]
  rw [add_mul, mul_add, h1, h2]
  noncomm_ring

/-- Jacobi's identity for two commuting elements. -/
theorem commutator_commutator (h : Commute x y) :
    (K * y - y * K) * x - x * (K * y - y * K) = (K * x - x * K) * y - y * (K * x - x * K) := by
  simp only [sub_mul, mul_sub, mul_assoc]
  rw [h.eq, h.left_comm]
  abel

end Ring

namespace TwistedAction

variable {k : Type} [CommRing k] {n : ℕ}

/-- A translation for an action is one for the same action with an equal permutation. -/
theorem nonempty_translation_cast {M : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}
    {T : TwistedAction M σ} {i : Fin n} (h : σ = τ) (hT : Nonempty (T.Translation i)) :
    Nonempty ((T.cast h).Translation i) := by
  subst h
  exact hT

/-- The commutator of a partial derivative and the multiplication by a variable. -/
theorem pderiv_X_mul_sub (i l : Fin n) (f : MvPolynomial (Fin n) k) :
    MvPolynomial.pderiv i (MvPolynomial.X l * f) - MvPolynomial.X l * MvPolynomial.pderiv i f =
      if i = l then f else 0 := by
  rw [MvPolynomial.pderiv_mul, add_sub_cancel_right, MvPolynomial.pderiv_X]
  by_cases h : i = l
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- On the polynomial ring the derivative is a translation. -/
theorem nonempty_translation_regular (i : Fin n) :
    Nonempty ((TwistedAction.regular k n).Translation i) := by
  refine ⟨{
    Δ := (MvPolynomial.pderiv i).toLinearMap
    Δξ := fun _ => 0
    η := fun _ => 0
    hasBidegree_Δ := ?_
    hasBidegree_Δξ := fun _ => hasBidegree_zero
    hasBidegree_η := fun _ => hasBidegree_zero
    commute_xr_η := fun _ _ => Commute.zero_right _
    xl_η_symm := fun _ _ => by simp
    Δ_xl := fun l => ?_
    Δ_xr := fun l => ?_
    Δξ_xl := fun _ _ => by simp
    Δξ_xr := fun _ _ => Commute.zero_left _ }⟩
  · intro a b f hf
    by_cases hb : b = 0
    · subst hb
      have hf' : MvPolynomial.IsWeightedHomogeneous (fun _ : Fin n => (2 : ℤ)) f a := hf
      exact hf'.pderiv (by ring)
    · have hf' : f = 0 := by
        rw [regular_piece_of_ne k n a hb] at hf
        exact hf
      subst hf'
      have h0 : (MvPolynomial.pderiv i).toLinearMap (0 : MvPolynomial (Fin n) k) = 0 := map_zero _
      exact (congrArg (· ∈ _) h0).mpr (zero_mem _)
  · refine LinearMap.ext fun f => (pderiv_X_mul_sub i l f).trans ?_
    by_cases h : i = l <;> simp [h] <;> rfl
  · refine LinearMap.ext fun f => (pderiv_X_mul_sub i l f).trans ?_
    by_cases h : i = l <;> simp [h] <;> rfl

section Tensor

variable {X L : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}
  {T : TwistedAction X σ} {T' : TwistedAction L τ} {i : Fin n}

/-- On the tensor product of a complex with a translation of the strand `i` and a complex with a
translation of the strand `σ i` that is exact on the left there is a translation of the strand
`i`, if the product is free on the right. -/
theorem nonempty_translation_tensor (hP : (X.tensor L).RightFree) (A : T.Translation i)
    (B : T'.CoTranslation (σ i)) : Nonempty ((T.tensor T').Translation i) := by
  set P := X.tensor L
  have hA : ∀ l, A.η l ∈ X.rightCentralizer := fun l =>
    mem_rightCentralizer.mpr fun m => (A.commute_xr_η m l).symm
  have hA' : ∀ m, A.Δξ m ∈ X.rightCentralizer := fun m =>
    mem_rightCentralizer.mpr fun l => A.Δξ_xr m l
  have hB : ∀ l, B.η l ∈ L.leftCentralizer := fun l =>
    mem_leftCentralizer.mpr fun m => (B.commute_xl_η m l).symm
  have hB' : ∀ m, B.Δξ m ∈ L.leftCentralizer := fun m =>
    mem_leftCentralizer.mpr fun l => B.Δξ_xl m l
  set D : Module.End k P.carrier := P.d
  set Ξ : Fin n → Module.End k P.carrier := (T.tensor T').ξ
  have hΞl : ∀ m l, Commute (Ξ m) (P.xl l) := fun m l =>
    ((T.tensor T').isTwistedAction.x_ξ l m).symm
  have hΞr : ∀ m l, Commute (Ξ m) (P.xr l) := fun m l =>
    ((T.tensor T').isTwistedAction.y_ξ l m).symm
  have hξS : ∀ m u, X.sign (T.ξ m u) = -T.ξ m (X.sign u) := fun m u =>
    LinearMap.congr_fun ((T.hasBidegree_ξ m).sign_anticomm (by decide)) u
  have hηS : ∀ l u, X.sign (A.η l u) = -A.η l (X.sign u) := fun l u =>
    LinearMap.congr_fun ((A.hasBidegree_η l).sign_anticomm (by decide)) u
  -- the homotopies of the two factors
  set E : Fin n → Module.End k P.carrier := fun l => tensorLeftEnd X L ⟨A.η l, hA l⟩ with hE
  set R : Fin n → Module.End k P.carrier := fun l =>
    tensorSign X L * tensorRightEnd X L ⟨B.η l, hB l⟩ with hR
  have hE_xr : ∀ l m, Commute (P.xr m) (E l) := fun l m => tensor_ext X L fun _ _ => rfl
  have hR_xl : ∀ l m, R l * P.xl m = P.xl m * R l := fun l m => tensor_ext X L fun u v =>
    congrArg (fun w => tmul X L w (B.η l v)) (LinearMap.congr_fun (X.sign_comp_xl m) u)
  have hRd : ∀ l, P.HasBidegree (R l) 0 (-1) := fun l =>
    ((hasBidegree_tensorSign X L).mul
      (hasBidegree_tensorRightEnd (M := X) (g := ⟨B.η l, hB l⟩)
        (B.hasBidegree_η l))).of_eq (by ring) (by ring)
  have hRsymm : ∀ m l, P.xr m * R l - R l * P.xr m = P.xr l * R m - R m * P.xr l := fun m l =>
    tensor_ext X L fun u v => by
      show tmul X L (X.sign u) (L.xr m (B.η l v)) - tmul X L (X.sign u) (B.η l (L.xr m v)) =
        tmul X L (X.sign u) (L.xr l (B.η m v)) - tmul X L (X.sign u) (B.η m (L.xr l v))
      rw [← tmul_sub, ← tmul_sub]
      exact congrArg _ (LinearMap.congr_fun (B.xr_η_symm m l) v)
  -- the sum of the two translations
  obtain ⟨Δ₀, hΔ₀⟩ : ∃ Δ₀ : Module.End k P.carrier, ∀ u v,
      Δ₀ (tmul X L u v) = tmul X L (A.Δ u) v + tmul X L u (B.Δ v) := by
    refine ⟨tensorLift X L (tmulₗ X L ∘ₗ A.Δ + (tmulₗ X L).compl₂ B.Δ) fun j u v => ?_,
      fun u v => rfl⟩
    show tmul X L (A.Δ (X.xr j u)) v + tmul X L (X.xr j u) (B.Δ v) =
      tmul X L (A.Δ u) (L.xl j v) + tmul X L u (B.Δ (L.xl j v))
    have h1 := LinearMap.congr_fun (A.Δ_xr j) u
    have h2 := LinearMap.congr_fun (B.Δ_xl j) v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, sub_eq_iff_eq_add] at h1 h2
    rw [h1, h2, add_tmul, tmul_add, xr_tmul, xr_tmul]
    by_cases h : σ i = j <;> simp [h]
    abel
  have hΔd : P.HasBidegree Δ₀ (-2) 0 := by
    intro a b t ht
    refine tensor_piece_induction X L (motive := fun t => Δ₀ t ∈ P.piece (a + -2) (b + 0))
      ?_ (by simp) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) t ht
    intro r s u v hu hv
    rw [hΔ₀]
    refine add_mem ?_ ?_
    · have := tmul_mem_piece X L (A.hasBidegree_Δ r s u hu) hv
      rwa [show r + -2 + (a - r) = a + -2 by ring,
        show s + 0 + (b - s) = b + 0 by ring] at this
    · have := tmul_mem_piece X L hu (B.hasBidegree_Δ _ _ v hv)
      rwa [show r + (a - r + -2) = a + -2 by ring,
        show s + (b - s + 0) = b + 0 by ring] at this
  have hΔl : ∀ l, Δ₀ * P.xl l - P.xl l * Δ₀ =
      (if i = l then 1 else 0) + (D * E l + E l * D) := fun l => tensor_ext X L fun u v => by
    have h := LinearMap.congr_fun (A.Δ_xl l) u
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
      sub_eq_iff_eq_add] at h
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply, P, D, E,
      tensor_xl_tmul, hΔ₀, map_add, tensor_d_tmul, tensorLeftEnd_tmul, hηS, h, add_tmul,
      neg_tmul]
    by_cases hl : i = l <;> simp [hl] <;> abel
  have hΔr : ∀ l, Δ₀ * P.xr l - P.xr l * Δ₀ =
      (if (τ * σ) i = l then 1 else 0) + (D * R l + R l * D) := fun l =>
    tensor_ext X L fun u v => by
      have h := LinearMap.congr_fun (B.Δ_xr l) v
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
        sub_eq_iff_eq_add] at h
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply, P, D, R,
        tensorSign, tensor_xr_tmul, hΔ₀, map_add, tensor_d_tmul, tensorLeftEnd_tmul,
        tensorRightEnd_tmul, sign_d_apply, sign_sign_apply, neg_tmul, h, tmul_add,
        Equiv.Perm.mul_apply]
      by_cases hl : τ (σ i) = l <;> simp [hl] <;> abel
  -- the sum of the two corrections
  set Δξ₀ : Fin n → Module.End k P.carrier := fun m =>
    tensorLeftEnd X L ⟨A.Δξ m, hA' m⟩ + tensorRightEnd X L ⟨B.Δξ (σ m), hB' (σ m)⟩ with hΔξ
  have hΔξl : ∀ m l, Δξ₀ m * P.xl l - P.xl l * Δξ₀ m = Ξ m * E l + E l * Ξ m := fun m l =>
    tensor_ext X L fun u v => by
      have h := LinearMap.congr_fun (A.Δξ_xl m l) u
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
        sub_eq_iff_eq_add] at h
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply, P, Ξ, E, Δξ₀,
        TwistedAction.tensor, tensorHomotopy, tensorSign, tensor_xl_tmul, map_add,
        tensorLeftEnd_tmul, tensorRightEnd_tmul, hηS, h, add_tmul, neg_tmul]
      abel
  have hΔξr : ∀ m l, Δξ₀ m * P.xr l - P.xr l * Δξ₀ m = Ξ m * R l + R l * Ξ m := fun m l =>
    tensor_ext X L fun u v => by
      have h := LinearMap.congr_fun (B.Δξ_xr (σ m) l) v
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
        sub_eq_iff_eq_add] at h
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply, P, Ξ, R, Δξ₀,
        TwistedAction.tensor, tensorHomotopy, tensorSign, tensor_xr_tmul, map_add,
        tensorLeftEnd_tmul, tensorRightEnd_tmul, hξS, sign_sign_apply, h, tmul_add, neg_tmul]
      abel
  have hEsymm : ∀ m l, P.xl m * E l - E l * P.xl m = P.xl l * E m - E m * P.xl l := fun m l =>
    tensor_ext X L fun u v => by
      show tmul X L (X.xl m (A.η l u)) v - tmul X L (A.η l (X.xl m u)) v =
        tmul X L (X.xl l (A.η m u)) v - tmul X L (A.η m (X.xl l u)) v
      rw [← sub_tmul, ← sub_tmul]
      exact congrArg (fun w => tmul X L w v) (LinearMap.congr_fun (A.xl_η_symm m l) u)
  -- the operator that removes the homotopies on the right
  obtain ⟨K, hKd, hK⟩ := hP.exists_xr_commutator (R := fun l => -R l) (p := 0) (q := -1)
    (fun l a b t ht => neg_mem (hRd l a b t ht)) (fun m l => by
      rw [mul_neg, neg_mul, mul_neg, neg_mul, ← neg_sub', ← neg_sub', hRsymm])
  have hsub : ∀ {f g : Module.End k P.carrier} {p q : ℤ}, P.HasBidegree f p q →
      P.HasBidegree g p q → P.HasBidegree (f - g) p q :=
    fun hf hg a b t ht => sub_mem (hf a b t ht) (hg a b t ht)
  refine ⟨{
    Δ := Δ₀ + (D * K + K * D)
    Δξ := fun m => Δξ₀ m + (Ξ m * K + K * Ξ m)
    η := fun l => E l + (K * P.xl l - P.xl l * K)
    hasBidegree_Δ := hΔd.add (((hasBidegree_d.mul hKd).of_eq (by ring) (by ring)).add
      ((hKd.mul hasBidegree_d).of_eq (by ring) (by ring)))
    hasBidegree_Δξ := fun m =>
      ((hasBidegree_tensorLeftEnd (f := ⟨A.Δξ m, hA' m⟩) (A.hasBidegree_Δξ m)).add
        (hasBidegree_tensorRightEnd (g := ⟨B.Δξ (σ m), hB' _⟩) (B.hasBidegree_Δξ _))).add
      (((((T.tensor T').hasBidegree_ξ m).mul hKd).of_eq (by ring) (by ring)).add
        ((hKd.mul ((T.tensor T').hasBidegree_ξ m)).of_eq (by ring) (by ring)))
    hasBidegree_η := fun l =>
      (hasBidegree_tensorLeftEnd (f := ⟨A.η l, hA l⟩) (A.hasBidegree_η l)).add
        (hsub ((hKd.mul (hasBidegree_xl l)).of_eq (by ring) (by ring))
          (((hasBidegree_xl l).mul hKd).of_eq (by ring) (by ring)))
    commute_xr_η := fun m l => (hE_xr l m).add_right ?_
    xl_η_symm := fun m l => ?_
    Δ_xl := fun l => ?_
    Δ_xr := fun l => ?_
    Δξ_xl := fun m l => ?_
    Δξ_xr := fun m l => ?_ }⟩
  · have h := commutator_commutator (K := K)
      (show Commute (P.xr m) (P.xl l) from (P.xl_xr_comm l m).symm)
    rw [hK, neg_mul, mul_neg, hR_xl, sub_self, sub_eq_zero] at h
    exact h.symm
  · have h := commutator_commutator (K := K)
      (show Commute (P.xl m) (P.xl l) from P.xl_comm m l)
    rw [mul_add, add_mul, add_sub_add_comm, hEsymm, mul_add (P.xl l), add_mul _ _ (P.xl l),
      add_sub_add_comm, ← neg_sub _ (P.xl m * _), h, neg_sub]
  · rw [add_mul, mul_add, add_sub_add_comm, hΔl,
      anticommutator_commutator (show Commute D (P.xl l) from P.d_xl l)]
    noncomm_ring
  · rw [add_mul, mul_add, add_sub_add_comm, hΔr,
      anticommutator_commutator (show Commute D (P.xr l) from P.d_xr l), hK]
    noncomm_ring
  · rw [add_mul, mul_add, add_sub_add_comm, hΔξl, anticommutator_commutator (hΞl m l)]
    show _ = Ξ m * _ + _ * Ξ m
    noncomm_ring
  · show _ * _ = _ * _
    rw [← sub_eq_zero, add_mul, mul_add, add_sub_add_comm, hΔξr,
      anticommutator_commutator (hΞr m l), hK]
    noncomm_ring

end Tensor

/-- The complex of a word has a homotopy equivalent model, free on the right and bounded, with a
twisted action that has translations of all strands. -/
theorem exists_translation (w : List (Fin (n - 1) × Bool)) :
    ∃ (M : BimoduleComplex k n)
      (T : TwistedAction M (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹),
      M.RightFree ∧ IsHomBounded M ∧ HtpyEquiv (rouquierEH k n w) M ∧
        ∀ i, Nonempty (T.Translation i) := by
  suffices H : ∃ (M : BimoduleComplex k n) (T : TwistedAction M (Braid.strandPerm w)),
      M.RightFree ∧ IsHomBounded M ∧ HtpyEquiv (rouquierEH k n w) M ∧
        ∀ i, Nonempty (T.Translation i) by
    obtain ⟨M, T, h1, h2, h3, h4⟩ := H
    exact ⟨M, T.cast (Braid.strandPerm_eq_toPerm_inv w), h1, h2, h3,
      fun i => nonempty_translation_cast _ (h4 i)⟩
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨Soergel.regular k n, TwistedAction.regular k n, RightFree.regular,
      isHomBounded_regular, HtpyEquiv.refl _, nonempty_translation_regular⟩
  | append_singleton w a ih =>
    obtain ⟨M, T, hfree, hbdd, hequiv, htrans⟩ := ih
    have hperm : Braid.BraidGroup.adjSwap n a.1 * Braid.strandPerm w =
        Braid.strandPerm (w ++ [a]) := by
      rw [Braid.strandPerm_append, Braid.strandPerm_cons, Braid.strandPerm_nil, one_mul]
    have hL : (if a.2 then positiveEH k n a.1 else negativeEH k n a.1).RightFree ∧
        IsHomBounded (if a.2 then positiveEH k n a.1 else negativeEH k n a.1) := by
      obtain ⟨j, b⟩ := a
      cases b
      · exact ⟨rightFree_negativeEH j, isHomBounded_negativeEH j⟩
      · exact ⟨rightFree_positiveEH j, isHomBounded_positiveEH j⟩
    refine ⟨_, (T.tensor (TwistedAction.letter k n a)).cast hperm, hfree.tensor hL.1,
      hbdd.tensor hL.2,
      (htpyEquiv_rouquierEH_append w [a]).trans (hequiv.tensor (HtpyEquiv.rightUnit _)),
      fun i => nonempty_translation_cast hperm ?_⟩
    obtain ⟨A⟩ := htrans i
    obtain ⟨B⟩ := nonempty_coTranslation_letter k n a (Braid.strandPerm w i)
    exact nonempty_translation_tensor (hfree.tensor hL.1) A B

end TwistedAction

end Soergel
