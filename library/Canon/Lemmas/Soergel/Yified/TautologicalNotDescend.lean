import Canon.Lemmas.Soergel.NonvanishingHomology
import Canon.Lemmas.Soergel.Yified.Reduction
import Canon.Lemmas.Soergel.Yified.TautologicalHomology
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.Tensor
import Canon.Soergel.TwistedAction
import Mathlib.RingTheory.Flat.Basic

/-!
# The first tautological operator does not descend

For a twisted action with one cycle on a complex that is bounded below in the degree `a + 2 b`, in
which `x` and `y` have positive degree, the range of `x` plus that of `y` is the whole y-ified
homology only if the triply graded homology vanishes (graded Nakayama, and the sequence
`0 → C[y] → C[y] → C → 0`).  As `[F 1, y] = 1`, the operator `F 1` then does not preserve it.

## Main results

* `Soergel.TwistedAction.exists_tautologicalHomology_one_notMem`.
* `Soergel.rouquierAction_exists_tautologicalHomology_one_notMem`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

section BoundedBelow

variable {k : Type} [CommRing k] {n : ℕ}

/-- The parts of degree `a + 2 b < c` of a complex vanish. -/
def IsPieceBoundedBelow (M : BimoduleComplex k n) (c : ℤ) : Prop :=
  ∀ a b : ℤ, a + 2 * b < c → M.piece a b = ⊥

namespace IsPieceBoundedBelow

variable {M N : BimoduleComplex k n} {c c' : ℤ}

theorem shift (h : IsPieceBoundedBelow M c) (α β : ℤ) :
    IsPieceBoundedBelow (M.shift α β) (c + α + 2 * β) :=
  fun a b hab => h (a - α) (b - β) (by omega)

theorem cone (hM : IsPieceBoundedBelow M c) (hN : IsPieceBoundedBelow N c')
    (f : M.carrier →ₗ[k] N.carrier) (hf : M.IsHom N 1 f) (hd : N.d ∘ₗ f + f ∘ₗ M.d = 0) :
    IsPieceBoundedBelow (BimoduleComplex.cone M N f hf hd) (min c c') := fun a b hab => by
  change (M.piece a b).prod (N.piece a b) = ⊥
  rw [hM a b (by omega), hN a b (by omega), Submodule.prod_bot]

theorem tensor (hM : IsPieceBoundedBelow M c) (hN : IsPieceBoundedBelow N c') :
    IsPieceBoundedBelow (M.tensor N) (c + c') := fun a b hab =>
  BimoduleComplex.tensor_piece_eq_bot M N a b fun p q m m' hm hm' => by
    by_cases h : p + 2 * q < c
    · rw [hM p q h] at hm
      exact Or.inl hm
    · rw [hN (a - p) (b - q) (by omega)] at hm'
      exact Or.inr hm'

end IsPieceBoundedBelow

theorem isPieceBoundedBelow_regular : IsPieceBoundedBelow (regular k n) 0 := fun a b hab => by
  change (if b = 0 then polyPiece k n a else ⊥) = ⊥
  split_ifs with hb
  · exact polyPiece_eq_bot_of_neg k n (by omega)
  · rfl

theorem isPieceBoundedBelow_soergel (i : Fin (n - 1)) :
    IsPieceBoundedBelow (soergel k n i) (-1) := fun a b hab => by
  change (if b = 0 then soergelPiece k n i (a + 1) else ⊥) = ⊥
  split_ifs with hb
  · exact Crossing.soergelPiece_eq_bot_of_neg k n i (by omega)
  · rfl

theorem isPieceBoundedBelow_positiveEH (i : Fin (n - 1)) :
    IsPieceBoundedBelow (positiveEH k n i) (min (-1) (0 + -1 + 2 * 1)) :=
  (isPieceBoundedBelow_soergel i).cone (isPieceBoundedBelow_regular.shift (-1) 1) _ _ _

theorem isPieceBoundedBelow_negativeEH (i : Fin (n - 1)) :
    IsPieceBoundedBelow (negativeEH k n i) (min (0 + 1 + 2 * -1) (-1)) :=
  (isPieceBoundedBelow_regular.shift 1 (-1)).cone (isPieceBoundedBelow_soergel i) _ _ _

theorem exists_isPieceBoundedBelow_rouquierEH (w : List (Fin (n - 1) × Bool)) :
    ∃ c, IsPieceBoundedBelow (rouquierEH k n w) c := by
  induction w with
  | nil => exact ⟨0, isPieceBoundedBelow_regular⟩
  | cons x w ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨i, e⟩ := x
    cases e
    · exact ⟨_, (isPieceBoundedBelow_negativeEH i).tensor hc⟩
    · exact ⟨_, (isPieceBoundedBelow_positiveEH i).tensor hc⟩

end BoundedBelow

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [Field k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
  (T : TwistedAction M σ) {c : ℤ}

/-- The Hochschild cohomology of a bounded complex is bounded below in the degree `a + 2 b`. -/
theorem hochschildPiece_eq_bot_of_lt (hc : IsPieceBoundedBelow M c) (a j b : ℤ)
    (h : a + 2 * b + 2 * n < c) : M.hochschildPiece Finset.univ a j b = ⊥ := by
  have hK : M.koszulPiece Finset.univ a j b = ⊥ := (Submodule.eq_bot_iff _).mpr fun φ hφ => by
    rw [mem_koszulPiece] at hφ
    funext I
    by_cases hI : (I.1.card : ℤ) = j
    · have hn : I.1.card ≤ n := card_finset_fin_le I.1
      have := (hφ I).1
      rw [hc _ _ (by omega)] at this
      exact this
    · exact (hφ I).2 hI
  simp [hochschildPiece, hK, Submodule.submoduleOf, Submodule.ker_subtype]
  exact Submodule.map_bot _

/-- The y-ified homology of a bounded complex is bounded below in the degree `a + 2 b`. -/
theorem homologyPiece_eq_bot_of_lt (hc : IsPieceBoundedBelow M c) (a j b : ℤ)
    (h : a + 2 * b + 2 * n < c) : T.homologyPiece a j b = ⊥ := by
  have hE : T.yifiedComplexPiece a j b = ⊥ := by
    refine Submodule.span_eq_bot.mpr ?_
    rintro _ ⟨m, v, hv, rfl⟩
    simp only at hv
    rw [hochschildPiece_eq_bot_of_lt hc _ _ _ (by omega), Submodule.mem_bot] at hv
    rw [hv, TensorProduct.tmul_zero]
  simp [homologyPiece, hE, Submodule.submoduleOf, Submodule.ker_subtype]
  exact Submodule.map_bot _

/-- **Graded Nakayama.** If `x` and `y` together surject onto the y-ified homology of a bounded
complex, it is zero. -/
theorem subsingleton_yifiedHomology_of_range_sup_eq_top (hc : IsPieceBoundedBelow M c) (r : Fin n)
    (q : Quotient (Equiv.Perm.SameCycle.setoid σ))
    (hJ : LinearMap.range (T.xAct r) ⊔ LinearMap.range (T.yAct q) = ⊤) :
    Subsingleton T.YifiedHomology := by
  set P : ℤ × ℤ × ℤ → Submodule k T.YifiedHomology :=
    fun d => T.homologyPiece d.1 d.2.1 d.2.2 with hP
  have hint : DirectSum.IsInternal P := T.isInternal_homologyPiece
  have key : ∀ N : ℕ, ∀ d : ℤ × ℤ × ℤ, d.1 + 2 * d.2.2 + 2 * n < c + N → P d = ⊥ := by
    intro N
    induction N with
    | zero => exact fun d hd => T.homologyPiece_eq_bot_of_lt hc _ _ _ (by omega)
    | succ N ih =>
      intro d hd
      refine (Submodule.eq_bot_iff _).mpr fun z hz => ?_
      obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩ := Submodule.mem_sup.mp
        (hJ.ge (Submodule.mem_top (x := z)))
      have hrel := fun a j b z hz =>
        (T.homology_relations r r q q).2.2.2.2.2.2.2 a j b z hz
      have hx := Internal.proj_apply_of_mapsTo P hint
        (Equiv.prodCongr (Equiv.addRight (2 : ℤ)) (Equiv.refl (ℤ × ℤ)))
        (fun d z hz => (hrel d.1 d.2.1 d.2.2 z hz).1) (d.1 - 2, d.2) u
      have hy := Internal.proj_apply_of_mapsTo P hint
        (Equiv.prodCongr (Equiv.addRight (-2 : ℤ))
          (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (2 : ℤ))))
        (fun d z hz => by
          have h := (hrel d.1 d.2.1 d.2.2 z hz).2.1
          simpa [hP, sub_eq_add_neg] using h) (d.1 + 2, d.2.1, d.2.2 - 2) v
      simp only [Equiv.prodCongr_apply, Equiv.coe_addRight, Equiv.coe_refl, Prod.map_apply, id,
        sub_add_cancel, add_neg_cancel_right] at hx hy
      rw [← Internal.proj_of_mem P hint hz, ← huv, map_add, hx, hy,
        (Submodule.eq_bot_iff _).mp (ih (d.1 - 2, d.2) (by simp only; omega)) _
          (Internal.proj_mem P hint _ _),
        (Submodule.eq_bot_iff _).mp (ih (d.1 + 2, d.2.1, d.2.2 - 2) (by simp only; omega)) _
          (Internal.proj_mem P hint _ _), map_zero, map_zero, add_zero]
  have htop : (⊤ : Submodule k T.YifiedHomology) = ⊥ := by
    rw [← hint.submodule_iSup_eq_top, iSup_eq_bot]
    exact fun d => key (d.1 + 2 * d.2.2 + 2 * n - c + 1).toNat d (by omega)
  exact (Submodule.subsingleton_iff k).mp (subsingleton_of_bot_eq_top htop.symm)

/-- An exact Hochschild complex has no triply graded homology. -/
theorem subsingleton_HHH_of_exact {M : BimoduleComplex k n}
    (hd : ∀ v, M.hochschildDifferential Finset.univ v = 0 →
      ∃ u, M.hochschildDifferential Finset.univ u = v) (a j b : ℤ) :
    Subsingleton (HHH M a j b) := by
  set d := M.hochschildDifferential Finset.univ
  set P := M.hochschildPiece Finset.univ with hP
  obtain ⟨e⟩ := M.nonempty_HHH_equiv_piece a j b
  have hint := M.isInternal_hochschildPiece Finset.univ
  have key : LinearMap.ker d ⊓ P a j b ≤ (P a j (b - 1)).map d := fun v hv => by
    obtain ⟨u, rfl⟩ := hd v hv.1
    refine ⟨Internal.proj (fun d : ℤ × ℤ × ℤ => P d.1 d.2.1 d.2.2) hint (a, j, b - 1) u,
      Internal.proj_mem (fun d : ℤ × ℤ × ℤ => P d.1 d.2.1 d.2.2) hint (a, j, b - 1) u, ?_⟩
    have h := Internal.proj_apply_of_mapsTo (fun d : ℤ × ℤ × ℤ => P d.1 d.2.1 d.2.2) hint
      (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight (1 : ℤ))))
      (fun _ _ hz => M.hochschildDifferential_mem_hochschildPiece Finset.univ hz)
      (a, j, b - 1) u
    simp only [Equiv.prodCongr_apply, Equiv.coe_addRight, Equiv.coe_refl, Prod.map_apply, id,
      sub_add_cancel] at h
    exact h.symm.trans
      (Internal.proj_of_mem (fun d : ℤ × ℤ × ℤ => P d.1 d.2.1 d.2.2) hint (i := (a, j, b)) hv.2)
  have htop := Submodule.submoduleOf_eq_top.mpr key
  have := Submodule.Quotient.subsingleton_iff.mpr htop
  exact e.toEquiv.subsingleton

/-- With one variable `y` the triply graded homology vanishes with the y-ified homology. -/
theorem subsingleton_HHH_of_subsingleton_yifiedHomology {r : Fin n} (hσ : ∀ i, σ.SameCycle r i)
    (h : Subsingleton T.YifiedHomology) (a j b : ℤ) : Subsingleton (HHH M a j b) := by
  set Q := Quotient (Equiv.Perm.SameCycle.setoid σ)
  set q : Q := Quotient.mk _ r
  let V := M.HochschildTotal Finset.univ
  let D : Module.End k (MvPolynomial Q k ⊗[k] V) := T.yifiedD
  let π : MvPolynomial Q k ⊗[k] V →ₗ[k] V := constantPart Q V
  let Y : Module.End k (MvPolynomial Q k ⊗[k] V) := coeffMulX V q
  have hex : ∀ w, D w = 0 → ∃ u, D u = w := fun w hw =>
    (Submodule.Quotient.mk_eq_zero ((LinearMap.range D).submoduleOf (LinearMap.ker D))).mp
      (h.elim (Submodule.Quotient.mk (⟨w, hw⟩ : LinearMap.ker D) : T.YifiedHomology) 0)
  have hπD : ∀ v, π (D v) = M.hochschildDifferential Finset.univ (π v) :=
    LinearMap.congr_fun (constantPart_comp_extensionDifferential _ _ _)
  have hYinj : Function.Injective Y :=
    Module.Flat.rTensor_preserves_injective_linearMap (R := k) _
      (mul_right_injective₀ (MvPolynomial.X_ne_zero q))
  have hYD : ∀ u, D (Y u) = Y (D u) := fun u =>
    (LinearMap.congr_fun (commute_coeffMulX_extensionDifferential q _ _ _).eq u).symm
  have hkerY : ∀ w, π w = 0 → w ∈ LinearMap.range Y := by
    intro w hw
    have hw' : w ∈ LinearMap.ker (constantPart Q V) := hw
    rw [ker_constantPart] at hw'
    refine (iSup_le (fun c => ?_) : _ ≤ LinearMap.range Y) hw'
    induction c using Quotient.inductionOn with
    | h i => exact (congrArg (fun c => LinearMap.range (coeffMulX (k := k) V c))
        (Quotient.sound (hσ i).symm)).le
  have hd : ∀ v, M.hochschildDifferential Finset.univ v = 0 →
      ∃ u, M.hochschildDifferential Finset.univ u = v := by
    intro v hv
    obtain ⟨v₁, rfl⟩ := constantPart_surjective (k := k) (ι := Q) v
    obtain ⟨w, hw⟩ := hkerY (D v₁) ((hπD v₁).trans hv)
    obtain ⟨u, hu⟩ := hex w (hYinj (by
      rw [← hYD, hw, map_zero]
      exact LinearMap.congr_fun T.yifiedD_mul_self v₁))
    obtain ⟨t, ht⟩ := hex (v₁ - Y u) (by rw [map_sub, hYD, hu, hw, sub_self])
    refine ⟨π t, ?_⟩
    rw [← hπD, ht, map_sub]
    exact sub_eq_self.mpr (constantPart_coeffMulX q u)
  exact subsingleton_HHH_of_exact hd a j b

/-- **`F 1` does not descend**: if the complex is bounded and has nonzero triply graded homology,
`F 1` does not preserve the range of `x` plus that of `y`. -/
theorem exists_tautologicalHomology_one_notMem {r : Fin n} (hσ : ∀ i, σ.SameCycle r i)
    (hc : IsPieceBoundedBelow M c) (hH : ∃ a j b : ℤ, Nontrivial (HHH M a j b)) :
    ∃ z ∈ LinearMap.range (T.xAct r) ⊔ LinearMap.range (T.yAct (Quotient.mk _ r)),
      T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) 1 z ∉
        LinearMap.range (T.xAct r) ⊔ LinearMap.range (T.yAct (Quotient.mk _ r)) := by
  by_contra! h
  obtain ⟨a, j, b, hab⟩ := hH
  refine not_subsingleton_iff_nontrivial.mpr hab
    (T.subsingleton_HHH_of_subsingleton_yifiedHomology hσ
      (T.subsingleton_yifiedHomology_of_range_sup_eq_top hc r (Quotient.mk _ r)
        (eq_top_iff.mpr fun w _ => ?_)) a j b)
  have h1 := LinearMap.congr_fun (T.tautologicalHomology_commutator_yAct hσ 1) w
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Nat.cast_one, one_smul, Nat.sub_self,
    pow_zero, Module.End.one_apply] at h1
  rw [← add_sub_cancel_right w
      (T.yAct (Quotient.mk _ r)
          (T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) 1 w)), ← h1]
  exact sub_mem (h _ (Submodule.mem_sup_right ⟨w, rfl⟩)) (Submodule.mem_sup_right ⟨_, rfl⟩)

end TwistedAction

/-- For a braid word closing to a knot, `F 1` does not descend to the y-ified homology modulo
`x` and `y`. -/
theorem rouquierAction_exists_tautologicalHomology_one_notMem (n : ℕ)
    (β : List (Fin (n - 1) × Bool)) (r : Fin n)
    (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk β)))⁻¹.SameCycle r i) :
    let T := rouquierAction ℚ n β
    let J := LinearMap.range (T.xAct r) ⊔ LinearMap.range (T.yAct (Quotient.mk _ r))
    ∃ z ∈ J, T.tautologicalHomology (fun _ => r)
      (TwistedAction.mk_eq_of_forall_sameCycle hσ) 1 z ∉ J := by
  obtain ⟨c, hc⟩ := exists_isPieceBoundedBelow_rouquierEH (k := ℚ) β
  exact (rouquierAction ℚ n β).exists_tautologicalHomology_one_notMem hσ hc
    (exists_nontrivial_HHH_rouquierEH (Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_lt r.isLt)) β)

end Soergel
