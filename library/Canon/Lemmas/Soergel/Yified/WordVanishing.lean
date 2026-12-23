import Canon.Lemmas.Soergel.Yified.Obstruction
import Canon.Lemmas.Soergel.RouquierBraid
import Canon.Lemmas.Soergel.Tensor

/-!
# Chain maps of negative degree between Rouquier complexes of one braid

Rouquier complexes are invertible, and the regular bimodule is concentrated in homological degree
zero; so all chain maps of nonzero homological degree between Rouquier complexes of one braid
are null-homotopic.

## Main results

* `Soergel.BimoduleComplex.negHomTrivial_of_htpyEquiv`: between models of one braid.
* `Soergel.isHomBounded_rouquierEH`.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

theorem nullHom_regular {a b : ℤ} (hb : b ≠ 0) :
    NullHom (regular k n) (regular k n) a b := by
  intro f hf
  have h0 : f = 0 := by
    refine Internal.ext_of_isInternal (fun s : ℤ × ℤ => (regular k n).piece s.1 s.2)
      (regular k n).isInternal ?_
    rintro ⟨p, q⟩ m hm
    rw [LinearMap.zero_apply]
    rcases eq_or_ne q 0 with rfl | hq
    · have h := hf.mem p 0 m hm
      rw [zero_add, regular_piece_of_ne k n (p + a) hb] at h
      exact h
    · rw [regular_piece_of_ne k n p hq] at hm
      rw [(Submodule.mem_bot k).mp hm, map_zero]
  rw [h0]
  exact IsNullHtpy.zero _ _ a b

/-- If `X ⊗ Y` is homotopy equivalent to `R` and `Y ⊗ Z` as well, a chain map out of `X` is
null-homotopic once its product with `Y` is. -/
theorem isNullHtpy_of_tensorRight {X X' Y Z : BimoduleComplex k n}
    (hYZ : HtpyEquiv (Y.tensor Z) (regular k n)) {a b : ℤ} {f : X.carrier →ₗ[k] X'.carrier}
    (hf : IsChainMap X X' a b f)
    (h : IsNullHtpy (X.tensor Y) (X'.tensor Y) a b
      (tensorMap f LinearMap.id hf.xr (fun _ _ => rfl))) :
    IsNullHtpy X X' a b f := by
  obtain ⟨d⟩ := hYZ
  have h1 := h.tensorRight Z
  let i : X.carrier →ₗ[k] ((X.tensor Y).tensor Z).carrier :=
    (assocEquiv X Y Z).symm.toLinearMap ∘ₗ
      (tensorMap LinearMap.id d.g (fun _ _ => rfl) d.hg.xl ∘ₗ (rightUnitEquiv X).toLinearMap)
  let j : ((X'.tensor Y).tensor Z).carrier →ₗ[k] X'.carrier :=
    (rightUnitEquiv X').symm.toLinearMap ∘ₗ
      (tensorMap LinearMap.id d.f (fun _ _ => rfl) d.hf.xl ∘ₗ
        (assocEquiv X' Y Z).toLinearMap)
  have hi : IsChainMap X ((X.tensor Y).tensor Z) 0 0 i :=
    (IsChainMap.of_comm (IsBimodHom.symm _ (assocEquiv_isBimodHom X Y Z))
      (fun m => (assocEquiv X Y Z).injective (by simp [assocEquiv_d]))).comp
      (((d.isChainMap_g.tensorLeft X)).comp
        (IsChainMap.of_comm (rightUnitEquiv_isBimodHom X) (rightUnitEquiv_d X)))
  have hj : IsChainMap ((X'.tensor Y).tensor Z) X' 0 0 j :=
    (IsChainMap.of_comm (IsBimodHom.symm _ (rightUnitEquiv_isBimodHom X'))
      (fun m => (rightUnitEquiv X').injective (by rw [LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, rightUnitEquiv_d, LinearEquiv.apply_symm_apply]))).comp
      (((d.isChainMap_f.tensorLeft X')).comp
        (IsChainMap.of_comm (assocEquiv_isBimodHom X' Y Z) (assocEquiv_d X' Y Z)))
  have h2 : IsNullHtpy X X' a b (j ∘ₗ (tensorMap (tensorMap f LinearMap.id hf.xr (fun _ _ => rfl))
      LinearMap.id h.isChainMap.xr (fun _ _ => rfl) ∘ₗ i)) :=
    (IsNullHtpy.comp_left hj ((h1.comp_right hi).congr_deg (zero_add a) (zero_add b))).congr_deg
      (add_zero a) (add_zero b)
  have h3 : IsNullHtpy X X' a b ((rightUnitEquiv X').symm.toLinearMap ∘ₗ
      (tensorMap LinearMap.id (d.f ∘ₗ d.g - LinearMap.id) (fun _ _ => rfl)
        d.isNullHtpy_fg.isChainMap.xl ∘ₗ
        (tensorMap f LinearMap.id hf.xr (fun _ _ => rfl) ∘ₗ (rightUnitEquiv X).toLinearMap))) :=
    (IsNullHtpy.comp_left (IsChainMap.of_comm (IsBimodHom.symm _ (rightUnitEquiv_isBimodHom X'))
      (fun m => (rightUnitEquiv X').injective (by rw [LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, rightUnitEquiv_d, LinearEquiv.apply_symm_apply])))
      (((d.isNullHtpy_fg.tensorLeft X').comp_right
        ((hf.tensorRight (regular k n)).comp
          (IsChainMap.of_comm (rightUnitEquiv_isBimodHom X) (rightUnitEquiv_d X)))))).congr_deg
      (by ring) (by ring)
  have key : f = j ∘ₗ (tensorMap (tensorMap f LinearMap.id hf.xr (fun _ _ => rfl))
      LinearMap.id h.isChainMap.xr (fun _ _ => rfl) ∘ₗ i) -
      (rightUnitEquiv X').symm.toLinearMap ∘ₗ
      (tensorMap LinearMap.id (d.f ∘ₗ d.g - LinearMap.id) (fun _ _ => rfl)
        d.isNullHtpy_fg.isChainMap.xl ∘ₗ
        (tensorMap f LinearMap.id hf.xr (fun _ _ => rfl) ∘ₗ (rightUnitEquiv X).toLinearMap)) := by
    have hn : ∀ t, assocEquiv X' Y Z (tensorMap (tensorMap f LinearMap.id hf.xr (fun _ _ => rfl))
        LinearMap.id h.isChainMap.xr (fun _ _ => rfl) t) =
        tensorMap f LinearMap.id hf.xr (fun _ _ => rfl) (assocEquiv X Y Z t) := fun t => by
      have e : (assocEquiv X' Y Z).toLinearMap ∘ₗ
          tensorMap (tensorMap f LinearMap.id hf.xr (fun _ _ => rfl))
            LinearMap.id h.isChainMap.xr (fun _ _ => rfl) =
          tensorMap f LinearMap.id hf.xr (fun _ _ => rfl) ∘ₗ
            (assocEquiv X Y Z).toLinearMap := tensor_ext_left X Y Z fun x y z => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, assocEquiv_tmul, tensorMap_tmul,
          LinearMap.id_coe, id_eq]
      exact LinearMap.congr_fun e t
    refine LinearMap.ext fun m => (rightUnitEquiv X').injective ?_
    simp only [i, j, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hn,
      LinearEquiv.apply_symm_apply, map_sub, rightUnitEquiv_apply, tensorMap_tmul,
      LinearMap.id_coe, id_eq, tmul_sub]
    abel
  rw [key]
  exact h2.sub h3

/-- Complexes homotopy equivalent to the Rouquier complexes of one braid have no chain maps of
negative homological degree up to homotopy. -/
theorem negHomTrivial_of_htpyEquiv (β : Braid.BraidGroup n) {M N : BimoduleComplex k n}
    (hM : HtpyEquiv (rouquierBraid k n β) M) (hN : HtpyEquiv (rouquierBraid k n β) N) :
    NegHomTrivial M N := by
  intro p q hq
  refine (NullHom.htpyEquiv_right_iff hN).mp ((NullHom.htpyEquiv_left_iff hM).mp fun f hf => ?_)
  refine isNullHtpy_of_tensorRight (htpyEquiv_rouquierBraid_inv_mul k n β) hf ?_
  exact (NullHom.htpyEquiv_right_iff (htpyEquiv_rouquierBraid_mul_inv k n β)).mpr
    ((NullHom.htpyEquiv_left_iff (htpyEquiv_rouquierBraid_mul_inv k n β)).mpr
      (nullHom_regular hq.ne)) _ (hf.tensorRight _)

/-! ### Boundedness -/

theorem isHomBounded_regular : IsHomBounded (regular k n) :=
  ⟨0, fun a b hb => regular_piece_of_ne k n a (abs_pos.mp (by exact_mod_cast hb))⟩

theorem IsHomBounded.shift {M : BimoduleComplex k n} (h : IsHomBounded M) (c e : ℤ) :
    IsHomBounded (M.shift c e) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A + e.natAbs, fun a b hb => hA (a - c) (b - e) ?_⟩
  have h1 := abs_sub_abs_le_abs_sub b e
  push_cast at hb
  omega

theorem isHomBounded_soergel (i : Fin (n - 1)) : IsHomBounded (soergel k n i) :=
  ⟨0, fun a b hb => if_neg (abs_pos.mp (by exact_mod_cast hb))⟩

theorem IsHomBounded.cone {A B : BimoduleComplex k n} (hA : IsHomBounded A) (hB : IsHomBounded B)
    (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) :
    IsHomBounded (BimoduleComplex.cone A B f hf hd) := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  refine ⟨a₀ + b₀, fun a b hb => ?_⟩
  change (A.piece a b).prod (B.piece a b) = ⊥
  push_cast at hb
  rw [ha₀ a b (by omega), hb₀ a b (by omega), Submodule.prod_bot]

theorem IsHomBounded.twist {A B : BimoduleComplex k n} (hA : IsHomBounded A)
    (hB : IsHomBounded B) (φ : TwistMap A B) : IsHomBounded (BimoduleComplex.twist A B φ) := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  refine ⟨a₀ + b₀, fun a b hb => ?_⟩
  change (A.piece a b).prod (B.piece a b) = ⊥
  push_cast at hb
  rw [ha₀ a b (by omega), hb₀ a b (by omega), Submodule.prod_bot]

theorem IsHomBounded.tensor {L X : BimoduleComplex k n} (hL : IsHomBounded L)
    (hX : IsHomBounded X) : IsHomBounded (L.tensor X) := by
  obtain ⟨l, hl⟩ := hL
  obtain ⟨c, hc⟩ := hX
  refine ⟨l + c, fun a b hb => ?_⟩
  push_cast at hb
  rcases lt_abs.mp hb with hb | hb
  · exact tensor_piece_eq_bot_of_lt L X l c (fun p q hq => hl p q (lt_abs.mpr (Or.inl hq)))
      (fun p q hq => hc p q (lt_abs.mpr (Or.inl hq))) a b (by omega)
  · exact tensor_piece_eq_bot_of_gt L X (-l) (-c)
      (fun p q hq => hl p q (lt_abs.mpr (Or.inr (by omega))))
      (fun p q hq => hc p q (lt_abs.mpr (Or.inr (by omega)))) a b (by omega)

end BimoduleComplex

open BimoduleComplex

theorem isHomBounded_positiveEH (i : Fin (n - 1)) : IsHomBounded (positiveEH k n i) :=
  (isHomBounded_soergel i).cone (isHomBounded_regular.shift (-1) 1) _ _ _

theorem isHomBounded_negativeEH (i : Fin (n - 1)) : IsHomBounded (negativeEH k n i) :=
  (isHomBounded_regular.shift 1 (-1)).cone (isHomBounded_soergel i) _ _ _

/-- The Rouquier complex of a braid word is bounded in homological degree. -/
theorem isHomBounded_rouquierEH (w : List (Fin (n - 1) × Bool)) :
    IsHomBounded (rouquierEH k n w) := by
  induction w with
  | nil => exact isHomBounded_regular
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · exact (isHomBounded_negativeEH i).tensor ih
    · exact (isHomBounded_positiveEH i).tensor ih

end Soergel
