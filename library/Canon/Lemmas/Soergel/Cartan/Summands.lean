import Canon.Lemmas.Soergel.Cartan.Words

/-!
# The Rouquier complexes of words are complexes of Soergel bimodules

Bounded complexes of Soergel bimodules are stable under direct summands and sums, shifts and
tensor products with a bimodule `B_s` on the left.  Hence the tensor product of `F_s` or `F_s⁻¹`
with such a complex is one, and so is the Rouquier complex of every word.

* `Soergel.isSoergelComplex_rouquierCartan`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {C : QuantumGroup.CartanDatum (Fin n)}

omit [CharZero k] in
/-- The polynomial ring is a bounded complex of Soergel bimodules. -/
theorem isSoergelComplex_regular : IsSoergelComplex k (C.rootRealization k) (regular k n) := by
  refine ⟨⟨0, fun a b hb => ?_⟩, fun b => ?_⟩
  · change (if b = 0 then polyPiece k n a else ⊥) = ⊥
    rw [if_neg]
    rintro rfl
    simp at hb
  · rcases eq_or_ne b 0 with rfl | hb
    · refine ⟨1, fun _ => [], fun _ => 0, fun _ => shiftIn 0 0 _, fun _ => shiftOut 0 0 _,
        fun _ => ?_, fun _ => ?_, fun a x _ => ?_⟩
      · exact (isBimodHom_zero_iff_isHom 0 _).1
          ((shiftIn_isRHom 0 0 (regular k n)).isBimodHom fun _ _ => rfl)
      · exact (isBimodHom_zero_iff_isHom 0 _).1
          (((shiftOut_isRHom 0 0 (regular k n)).congr_deg neg_zero neg_zero).isBimodHom
            fun _ _ => rfl)
      · rw [Fin.sum_univ_one]
        rfl
    · refine ⟨0, Fin.elim0, Fin.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0,
        fun t => t.elim0, fun a x hx => ?_⟩
      have h : (regular k n).piece a b = ⊥ := if_neg hb
      rw [h, Submodule.mem_bot] at hx
      simp [hx]

omit [CharZero k] in
/-- A complex that is, as a graded bimodule, a summand of a sum of two bounded complexes of
Soergel bimodules is one. -/
theorem IsSoergelComplex.of_sum {X A B : BimoduleComplex k n} {pA : X.carrier →ₗ[k] A.carrier}
    {iA : A.carrier →ₗ[k] X.carrier} {pB : X.carrier →ₗ[k] B.carrier}
    {iB : B.carrier →ₗ[k] X.carrier} (hpA : IsBimodHom X A 0 0 pA) (hiA : IsBimodHom A X 0 0 iA)
    (hpB : IsBimodHom X B 0 0 pB) (hiB : IsBimodHom B X 0 0 iB)
    (hsum : ∀ x, iA (pA x) + iB (pB x) = x) (hA : IsSoergelComplex k (C.rootRealization k) A)
    (hB : IsSoergelComplex k (C.rootRealization k) B) : IsSoergelComplex k (C.rootRealization k) X
        := by
  obtain ⟨⟨NA, hNA⟩, hA⟩ := hA
  obtain ⟨⟨NB, hNB⟩, hB⟩ := hB
  refine ⟨⟨max NA NB, fun a b hb => ?_⟩, fun b => ?_⟩
  · push_cast at hb
    rw [max_lt_iff] at hb
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hxA := hpA.mem a b x hx
    have hxB := hpB.mem a b x hx
    rw [add_zero, add_zero] at hxA hxB
    rw [hNA a b hb.1, Submodule.mem_bot] at hxA
    rw [hNB a b hb.2, Submodule.mem_bot] at hxB
    rw [← hsum x, hxA, hxB, map_zero, map_zero, add_zero]
  · obtain ⟨rA, wA, mA, ιA, πA, hιA, hπA, hA⟩ := hA b
    obtain ⟨rB, wB, mB, ιB, πB, hιB, hπB, hB⟩ := hB b
    let e : Fin rA ⊕ Fin rB ≃ Fin (rA + rB) := finSumFinEquiv
    let w : Fin rA ⊕ Fin rB → List (Fin n) := Sum.elim wA wB
    let m : Fin rA ⊕ Fin rB → ℤ := Sum.elim mA mB
    let ι : ∀ t, X.carrier →ₗ[k] ((cartanBottSamelson k (C.rootRealization k) (w t)).shift (m t)
        b).carrier := fun t =>
      match t with
      | .inl t => ιA t ∘ₗ pA
      | .inr t => ιB t ∘ₗ pB
    let π : ∀ t, ((cartanBottSamelson k (C.rootRealization k) (w t)).shift (m t) b).carrier →ₗ[k]
        X.carrier := fun t =>
      match t with
      | .inl t => iA ∘ₗ πA t
      | .inr t => iB ∘ₗ πB t
    have hι : ∀ t, X.IsHom ((cartanBottSamelson k (C.rootRealization k) (w t)).shift (m t) b) 0
        (ι t) := by
      intro t
      rw [← isBimodHom_zero_iff_isHom]
      match t with
      | .inl t =>
        exact (((isBimodHom_zero_iff_isHom 0 _).2 (hιA t)).comp hpA).congr_deg (add_zero 0)
          (add_zero 0)
      | .inr t =>
        exact (((isBimodHom_zero_iff_isHom 0 _).2 (hιB t)).comp hpB).congr_deg (add_zero 0)
          (add_zero 0)
    have hπ : ∀ t, ((cartanBottSamelson k (C.rootRealization k) (w t)).shift (m t) b).IsHom X 0
        (π t) := by
      intro t
      rw [← isBimodHom_zero_iff_isHom]
      match t with
      | .inl t =>
        exact (hiA.comp ((isBimodHom_zero_iff_isHom 0 _).2 (hπA t))).congr_deg (add_zero 0)
          (add_zero 0)
      | .inr t =>
        exact (hiB.comp ((isBimodHom_zero_iff_isHom 0 _).2 (hπB t))).congr_deg (add_zero 0)
          (add_zero 0)
    refine ⟨rA + rB, fun t => w (e.symm t), fun t => m (e.symm t), fun t => ι (e.symm t),
      fun t => π (e.symm t), fun t => hι _, fun t => hπ _, fun a x hx => ?_⟩
    rw [Equiv.sum_comp e.symm (fun t => π t (ι t x)), Fintype.sum_sum_type]
    change ∑ t, iA (πA t (ιA t (pA x))) + ∑ t, iB (πB t (ιB t (pB x))) = x
    have hxA := hpA.mem a b x hx
    have hxB := hpB.mem a b x hx
    rw [add_zero, add_zero] at hxA hxB
    rw [← map_sum, ← map_sum, hA a _ hxA, hB a _ hxB, hsum]

omit [CharZero k] in
/-- A complex that is isomorphic as a graded bimodule to a bounded complex of Soergel bimodules
is one. -/
theorem IsSoergelComplex.of_equiv {X Y : BimoduleComplex k n} (e : X.carrier ≃ₗ[k] Y.carrier)
    (he : IsBimodHom X Y 0 0 e.toLinearMap) (hY : IsSoergelComplex k (C.rootRealization k) Y) :
    IsSoergelComplex k (C.rootRealization k) X :=
  IsSoergelComplex.of_sum he (IsBimodHom.symm e he) (IsBimodHom.zero X Y 0 0)
    (IsBimodHom.zero Y X 0 0) (fun x => by simp) hY hY

omit [CharZero k] in
/-- Shifts of bounded complexes of Soergel bimodules are bounded complexes of Soergel
bimodules. -/
theorem IsSoergelComplex.shift {M : BimoduleComplex k n}
    (hM : IsSoergelComplex k (C.rootRealization k) M)
    (c d : ℤ) : IsSoergelComplex k (C.rootRealization k) (M.shift c d) := by
  obtain ⟨⟨N, hN⟩, hM⟩ := hM
  refine ⟨⟨N + d.natAbs, fun a b hb => ?_⟩, fun b => ?_⟩
  · push_cast at hb
    have h : (N : ℤ) < |b - d| := by
      have := abs_sub_abs_le_abs_sub b d
      linarith
    exact hN (a - c) (b - d) h
  · obtain ⟨r, w, m, ι, π, hι, hπ, hM⟩ := hM (b - d)
    refine ⟨r, w, fun t => m t + c,
      fun t => (shiftShiftEquiv _ (m t) (b - d) c d (m t + c) b).toLinearMap ∘ₗ
        shiftMap (ι t) c d,
      fun t => shiftMap (π t) c d ∘ₗ
        (shiftShiftEquiv _ (m t) (b - d) c d (m t + c) b).symm.toLinearMap,
      fun t => ?_, fun t => ?_, fun a x hx => ?_⟩
    · rw [← isBimodHom_zero_iff_isHom]
      exact ((shiftShiftEquiv_isBimodHom _ _ _ _ _ rfl (sub_add_cancel b d)).comp
        (((isBimodHom_zero_iff_isHom 0 _).2 (hι t)).shiftMap c d)).congr_deg (add_zero 0)
        (add_zero 0)
    · rw [← isBimodHom_zero_iff_isHom]
      exact ((((isBimodHom_zero_iff_isHom 0 _).2 (hπ t)).shiftMap c d).comp
        (IsBimodHom.symm _ (shiftShiftEquiv_isBimodHom _ _ _ _ _ rfl
          (sub_add_cancel b d)))).congr_deg (add_zero 0) (add_zero 0)
    · apply (unshift M c d).injective
      simp only [map_sum, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.symm_apply_apply, unshift_shiftMap]
      exact hM (a - c) _ hx

omit [CharZero k] in
/-- The tensor product of `B_s` with a bounded complex of Soergel bimodules is one. -/
theorem IsSoergelComplex.reflectionBimodule_tensor {M : BimoduleComplex k n}
    (hM : IsSoergelComplex k (C.rootRealization k) M) (i : Fin n) :
    IsSoergelComplex k (C.rootRealization k) ((reflectionBimodule k (C.rootRealization k) i).tensor
        M) := by
  obtain ⟨⟨N, hN⟩, hM⟩ := hM
  refine ⟨⟨N, fun a b hb => ?_⟩, fun b => ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    refine tensor_piece_induction (reflectionBimodule k (C.rootRealization k) i) M
        (motive := fun x => x = 0)
      ?_ rfl ?_ ?_ x hx
    · intro p q u v hu hv
      rcases eq_or_ne q 0 with rfl | hq
      · rw [sub_zero, hN _ _ hb, Submodule.mem_bot] at hv
        rw [hv, BimoduleComplex.tmul_zero]
      · have h : (reflectionBimodule k (C.rootRealization k) i).piece p q = ⊥ := if_neg hq
        rw [h, Submodule.mem_bot] at hu
        rw [hu, BimoduleComplex.zero_tmul]
    · intro y z hy hz
      rw [hy, hz, add_zero]
    · intro r y hy
      rw [hy, smul_zero]
  · obtain ⟨r, w, m, ι, π, hι, hπ, hM⟩ := hM b
    have hι' := fun t => (isBimodHom_zero_iff_isHom 0 _).2 (hι t)
    have hπ' := fun t => (isBimodHom_zero_iff_isHom 0 _).2 (hπ t)
    let e := fun t =>
      tensorShiftEquiv (reflectionBimodule k (C.rootRealization k) i)
          (cartanBottSamelson k (C.rootRealization k) (w t)) (m t) b
    refine ⟨r, fun t => i :: w t, m,
      fun t => (e t).toLinearMap ∘ₗ tensorMap LinearMap.id (ι t) (fun _ _ => rfl) (hι' t).xl,
      fun t => tensorMap LinearMap.id (π t) (fun _ _ => rfl) (hπ' t).xl ∘ₗ (e t).symm.toLinearMap,
      fun t => ?_, fun t => ?_, fun a x hx => ?_⟩
    · rw [← isBimodHom_zero_iff_isHom]
      exact ((tensorShiftEquiv_isBimodHom _ _ _ _).comp
        ((IsBimodHom.id _).tensorMap (hι' t))).congr_deg (by simp) (by simp)
    · rw [← isBimodHom_zero_iff_isHom]
      exact (((IsBimodHom.id _).tensorMap (hπ' t)).comp
        (IsBimodHom.symm _ (tensorShiftEquiv_isBimodHom _ _ _ _))).congr_deg (by simp) (by simp)
    · have heq : ∀ t y, (e t).symm (e t y) = y := fun t => (e t).symm_apply_apply
      change ∑ t, tensorMap LinearMap.id (π t) (fun _ _ => rfl) (hπ' t).xl
        ((e t).symm (e t (tensorMap LinearMap.id (ι t) (fun _ _ => rfl) (hι' t).xl x))) = x
      simp only [heq]
      refine tensor_piece_induction (reflectionBimodule k (C.rootRealization k) i) M
        (motive := fun x => ∑ t, tensorMap LinearMap.id (π t) (fun _ _ => rfl) (hπ' t).xl
          (tensorMap LinearMap.id (ι t) (fun _ _ => rfl) (hι' t).xl x) = x) ?_ ?_ ?_ ?_ x hx
      · intro p q u v hu hv
        simp only [tensorMap_tmul, LinearMap.id_coe, id_eq]
        rcases eq_or_ne q 0 with rfl | hq
        · rw [sub_zero] at hv
          change ∑ t, tmulₗ _ M u (π t (ι t v)) = _
          rw [← map_sum, hM _ v hv]
          rfl
        · have h : (reflectionBimodule k (C.rootRealization k) i).piece p q = ⊥ := if_neg hq
          rw [h, Submodule.mem_bot] at hu
          simp [hu]
      · simp
      · intro y z hy hz
        simp only [map_add, Finset.sum_add_distrib, hy, hz]
      · intro c y hy
        simp only [map_smul, ← Finset.smul_sum, hy]

omit [CharZero k] in
/-- The tensor product of a cone with a complex is a bounded complex of Soergel bimodules if the
tensor products of its two terms are. -/
theorem IsSoergelComplex.cone_tensor {A B M : BimoduleComplex k n}
    {f : A.carrier →ₗ[k] B.carrier} (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0)
    (hA : IsSoergelComplex k (C.rootRealization k) (A.tensor M))
        (hB : IsSoergelComplex k (C.rootRealization k) (B.tensor M)) :
    IsSoergelComplex k (C.rootRealization k) ((cone A B f hf hd).tensor M) := by
  refine IsSoergelComplex.of_sum
    (((isBimodHom_coneFst A B f hf hd).tensorMap (IsBimodHom.id M)).congr_deg (by simp) (by simp))
    (((isBimodHom_coneInl A B f hf hd).tensorMap (IsBimodHom.id M)).congr_deg (by simp) (by simp))
    (((isBimodHom_coneSnd A B f hf hd).tensorMap (IsBimodHom.id M)).congr_deg (by simp) (by simp))
    (((isBimodHom_coneInr A B f hf hd).tensorMap (IsBimodHom.id M)).congr_deg (by simp) (by simp))
    (fun x => ?_) hA hB
  induction x using tensor_induction with
  | tmul u v =>
    simp only [tensorMap_tmul, LinearMap.id_coe, id_eq]
    rw [← BimoduleComplex.add_tmul, coneInl_coneFst_add_coneInr_coneSnd]
  | add y z hy hz =>
    simp only [map_add]
    rw [add_add_add_comm, hy, hz]

/-- The tensor product of `F_s` with a bounded complex of Soergel bimodules is one. -/
theorem IsSoergelComplex.cartanPositive_tensor {M : BimoduleComplex k n}
    (hM : IsSoergelComplex k (C.rootRealization k) M) (i : Fin n) :
    IsSoergelComplex k (C.rootRealization k) ((cartanPositive k (C.rootRealization k) i).tensor M)
        :=
  IsSoergelComplex.cone_tensor _ _ (hM.reflectionBimodule_tensor i)
    (IsSoergelComplex.of_equiv (shiftRegularTensorEquiv M (-1) 1)
      (shiftRegularTensorEquiv_isBimodHom M (-1) 1) (hM.shift _ _))

/-- The tensor product of `F_s⁻¹` with a bounded complex of Soergel bimodules is one. -/
theorem IsSoergelComplex.cartanNegative_tensor {M : BimoduleComplex k n}
    (hM : IsSoergelComplex k (C.rootRealization k) M) (i : Fin n) :
    IsSoergelComplex k (C.rootRealization k) ((cartanNegative k (C.rootRealization k) i).tensor M)
        :=
  IsSoergelComplex.cone_tensor _ _
    (IsSoergelComplex.of_equiv (shiftRegularTensorEquiv M 1 (-1))
      (shiftRegularTensorEquiv_isBimodHom M 1 (-1)) (hM.shift _ _))
    (hM.reflectionBimodule_tensor i)

variable (k C)

/-- The Rouquier complex of a word is a bounded complex of Soergel bimodules. -/
theorem isSoergelComplex_rouquierCartan (w : List (Fin n × Bool)) :
    IsSoergelComplex k (C.rootRealization k) (rouquierCartan k (C.rootRealization k) w) := by
  induction w with
  | nil => exact isSoergelComplex_regular
  | cons x w ih =>
    rw [rouquierCartan] at ih
    rw [rouquierCartan, List.foldr_cons]
    obtain ⟨i, _ | _⟩ := x
    · simp only [Bool.false_eq_true, if_false]
      exact ih.cartanNegative_tensor i
    · simp only [if_true]
      exact ih.cartanPositive_tensor i

end Soergel
