import Canon.Lemmas.RepresentationTheory.CellAction.Anchors
import Canon.Lemmas.Soergel.Cartan.CellModule
import Canon.Lemmas.Soergel.Cartan.Tensor

/-!
# Rouquier complexes and cell functors

A complex of bimodules gives a complex of modules over the fundamental weights. Homotopy
equivalent complexes have the same anchors, and `F_s⁻¹ ⊗ X` is a twisted cone of `X` at `s`, so
that the rules of anchors apply to Rouquier complexes.

* `Soergel.cellComplex`: the complex of modules over the weights.
* `Soergel.anchor_congr`: anchors only depend on the homotopy type.
* `Soergel.cfmTwistCone`: the twisted cone `CFm C i X`.
-/

open MvPolynomial CellAction

noncomputable section

namespace Soergel

open BimoduleComplex Weighted

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))

/-- The complex of modules over the fundamental weights of a complex of bimodules. -/
def cellComplex (X : BimoduleComplex k n) : CellComplex k (Fin n) (Weighted C X) where
  piece a b := (X.piece a b).toAddSubgroup.comap (of C X).symm.toLinearMap.toAddMonoidHom
  d := Weighted.map X.d X.d_xl_apply
  d_mem {a b m} hm := X.d_mem a b _ hm
  smul_mem b := fun {r d} hr {a m} hm => by
    obtain ⟨x, rfl⟩ := (of C X).surjective m
    rw [smul_of]
    exact weightAct_mem hr hm

omit [CharZero k] in
theorem mem_cellComplex_piece {X : BimoduleComplex k n} {a b : ℤ} {x : X.carrier} :
    of C X x ∈ (cellComplex C X).piece a b ↔ x ∈ X.piece a b :=
  Iff.rfl

omit [CharZero k] in
theorem cellComplex_d_of (X : BimoduleComplex k n) (x : X.carrier) :
    (cellComplex C X).d (of C X x) = of C X (X.d x) :=
  rfl

variable {C} {V : Type} {𝒞 : Cells (cartanWeights k C) V}

open CellComplex in
/-- A homotopy equivalence keeps the anchors. -/
theorem anchor_of_htpyData {X Y : BimoduleComplex k n} (e : HtpyData X Y) {v : V} {l : ℤ}
    (hA : Anchor 𝒞 (cellComplex C X) v l) : Anchor 𝒞 (cellComplex C Y) v l := by
  obtain ⟨a, b, m, hl, ⟨hm, hs, hd⟩, hnb⟩ := hA
  have mem : ∀ {A B : BimoduleComplex k n} {f : A.carrier →ₗ[k] B.carrier} {q : ℤ}
      (hf : IsBimodHom A B 0 q f) {a b : ℤ} {m : Weighted C A},
      m ∈ (cellComplex C A).piece a b →
        Weighted.map f hf.xl m ∈ (cellComplex C B).piece a (b + q) := by
    intro A B f q hf a b m hm
    have := hf.mem a b _ hm
    rwa [add_zero] at this
  have hfd : ∀ x, (cellComplex C Y).d (Weighted.map e.f e.hf.xl x) =
      Weighted.map e.f e.hf.xl ((cellComplex C X).d x) := fun x => (e.f_d x).symm
  have hgd : ∀ x, (cellComplex C X).d (Weighted.map e.g e.hg.xl x) =
      Weighted.map e.g e.hg.xl ((cellComplex C Y).d x) := fun x => (e.g_d x).symm
  refine ⟨a, b, Weighted.map e.f e.hf.xl m, hl, ⟨?_, hs.map _, ?_⟩, ?_⟩
  · simpa using mem e.hf hm
  · rw [hfd]
    exact hd.map _
  · rintro ⟨z, hz, hzs, hzm⟩
    refine hnb ⟨Weighted.map e.g e.hg.xl z - Weighted.map e.h e.hh.xl m,
      sub_mem (by simpa using mem e.hg hz) ?_, (hzs.map _).sub (hs.map _), ?_⟩
    · simpa [← sub_eq_add_neg] using mem e.hh hm
    · have key : Weighted.map e.g e.hg.xl (Weighted.map e.f e.hf.xl m) - m =
          (cellComplex C X).d (Weighted.map e.h e.hh.xl m) +
            Weighted.map e.h e.hh.xl ((cellComplex C X).d m) := e.gf m
      have h1 := (hzm.map (Weighted.map e.g e.hg.xl)).sub (hd.map (Weighted.map e.h e.hh.xl))
      convert h1 using 1
      rw [map_sub, map_sub, ← hgd, sub_sub, ← sub_eq_zero]
      linear_combination (norm := abel) (-1 : ℤ) • key

/-- Homotopy equivalent complexes have the same anchors. -/
theorem anchor_congr {X Y : BimoduleComplex k n} (h : HtpyEquiv X Y) {v : V} {l : ℤ} :
    CellComplex.Anchor 𝒞 (cellComplex C X) v l ↔
      CellComplex.Anchor 𝒞 (cellComplex C Y) v l := by
  obtain ⟨e⟩ := h
  exact ⟨anchor_of_htpyData e, anchor_of_htpyData e.symm⟩

/-! ### The twist `B_s ⊗ X` -/

variable (C) (hdet : (rootMatrix k C).det ≠ 0) (i : Fin n) (X : BimoduleComplex k n)

/-- The map `x ↦ (1 ⊗ 1) ⊗ x`. -/
def twistUnit : Weighted C X →+ Weighted C (CBfun C i X) where
  toFun m := of C _ (CBfun.inl ((of C X).symm m))
  map_zero' := by simp
  map_add' m m' := by simp

omit [CharZero k] in
theorem twistUnit_of (x : X.carrier) :
    twistUnit C i X (of C X x) = of C _ (CBfun.inl x) := rfl

include hdet in
theorem root_smul_CBfun (u : (CBfun C i X).carrier) :
    (cartanWeights k C).root i • of C (CBfun C i X) u =
      of C _ (CBfun.inl (X.xl i (X.xl i (CBfun.snd u))) + CBfun.inr (CBfun.fst u)) := by
  rw [Weighted.root_smul hdet]
  refine congrArg _ (CBfun.ext ?_ ?_)
  · rw [CBfun.fst_xl, halfCartan_self, map_add, CBfun.fst_inl, CBfun.fst_inr]
    simp
  · rw [CBfun.snd_xl, halfCartan_self, map_add, CBfun.snd_inl, CBfun.snd_inr]
    simp

include hdet in
theorem twistUnit_add_root_smul (x y : X.carrier) :
    twistUnit C i X (of C X x) + (cartanWeights k C).root i • twistUnit C i X (of C X y) =
      of C _ (CBfun.inl x + CBfun.inr y) := by
  rw [twistUnit_of, twistUnit_of, root_smul_CBfun C hdet, ← map_add]
  simp

include hdet in
theorem weightOp_inl (a : Fin n) (x : X.carrier) :
    weightOp C (CBfun C i X) a (CBfun.inl x) =
      CBfun.inl (weightOp C X a x) +
        (if a = i then (2 : k)⁻¹ else 0) • (CBfun.inr x - CBfun.inl (X.xl i x)) := by
  have h : ∑ l, (rootMatrix k C)⁻¹ l a * halfCartan k C i l =
      if a = i then (2 : k)⁻¹ else 0 := by
    have e : ∑ l, rootMatrix k C i l * (rootMatrix k C)⁻¹ l a = if i = a then 1 else 0 := by
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
        Matrix.one_apply]
    calc _ = (2 : k)⁻¹ * ∑ l, rootMatrix k C i l * (rootMatrix k C)⁻¹ l a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [halfCartan, rootMatrix, Matrix.of_apply]
          ring
      _ = _ := by
          rw [e]
          by_cases ha : a = i
          · subst ha; simp
          · simp [ha, Ne.symm ha]
  refine CBfun.ext ?_ ?_ <;>
    simp only [weightOp_apply, map_add, map_sum, map_smul, map_sub, CBfun.fst_inl, CBfun.fst_inr,
      CBfun.snd_inl, CBfun.snd_inr, CBfun.fst_xl, CBfun.snd_xl, map_zero, smul_add, smul_zero,
      Finset.sum_add_distrib, smul_smul, zero_add, add_zero, sub_zero, zero_sub, smul_neg,
      ← Finset.sum_smul, h,
      Finset.sum_neg_distrib, Finset.sum_const_zero]

include hdet in
/-- The weight at another letter commutes with `x ↦ (1 ⊗ 1) ⊗ x`. -/
theorem X_smul_twistUnit {a : Fin n} (ha : a ≠ i) (m : Weighted C X) :
    (MvPolynomial.X a : MvPolynomial (Fin n) k) • twistUnit C i X m =
      twistUnit C i X ((MvPolynomial.X a : MvPolynomial (Fin n) k) • m) := by
  obtain ⟨x, rfl⟩ := (of C X).surjective m
  rw [twistUnit_of, smul_of, smul_of, twistUnit_of, weightAct, polyAct_X, weightAct, polyAct_X,
    weightOp_inl C hdet, if_neg ha, zero_smul, add_zero]

include hdet in
theorem X_self_smul_twistUnit (m : Weighted C X) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • twistUnit C i X m =
      twistUnit C i X
        ((MvPolynomial.X i - MvPolynomial.C (2 : k)⁻¹ * (cartanWeights k C).root i :
          MvPolynomial (Fin n) k) • m) +
        (cartanWeights k C).root i •
          twistUnit C i X ((MvPolynomial.C (2 : k)⁻¹ : MvPolynomial (Fin n) k) • m) := by
  obtain ⟨x, rfl⟩ := (of C X).surjective m
  rw [sub_smul, mul_smul, Weighted.root_smul hdet, C_smul, C_smul, ← map_smul (of C X),
    ← map_smul (of C X), smul_of (X := X), ← map_sub, twistUnit_add_root_smul C hdet,
    twistUnit_of,
    smul_of, weightAct, polyAct_X, weightAct, polyAct_X, weightOp_inl C hdet, if_pos rfl]
  congr 1
  simp only [map_sub, map_smul, smul_sub]
  abel

include hdet in
/-- `x ↦ (1 ⊗ 1) ⊗ x` is linear over the invariants of the reflection at `i`. -/
theorem isInvLinear_twistUnit : (cartanWeights k C).IsInvLinear i (twistUnit C i X) := by
  set Ω := cartanWeights k C with hΩ
  set α := Ω.root i with hα
  set u := twistUnit C i X
  set T : MvPolynomial (Fin n) k := MvPolynomial.X i - MvPolynomial.C (2 : k)⁻¹ * α with hT
  have hTi : Ω.refl i T = T := by
    have h2 : (MvPolynomial.C (2 : k)⁻¹ : MvPolynomial (Fin n) k) * 2 = 1 := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    rw [hT, map_sub, map_mul, hα, Ω.refl_C, Ω.refl_root, Ω.refl_X_self]
    linear_combination Ω.root i * h2
  have hsq : ∀ z, α • α • u z = u (α • α • z) := fun z => by
    obtain ⟨x, rfl⟩ := (of C X).surjective z
    rw [twistUnit_of, root_smul_CBfun C hdet, root_smul_CBfun C hdet, Weighted.root_smul hdet,
      Weighted.root_smul hdet, twistUnit_of]
    simp
  have key : ∀ r : MvPolynomial (Fin n) k, ∃ e o, Ω.refl i e = e ∧ Ω.refl i o = o ∧
      e + α * o = r ∧ ∀ m, r • u m = u (e • m) + α • u (o • m) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      refine ⟨MvPolynomial.C c, 0, Ω.refl_C i c, map_zero _, by simp, fun m => ?_⟩
      obtain ⟨x, rfl⟩ := (of C X).surjective m
      rw [C_smul, C_smul, zero_smul, map_zero, smul_zero, add_zero, ← map_smul (of C X),
        twistUnit_of, twistUnit_of, ← map_smul (of C _), map_smul CBfun.inl]
    | add p q hp hq =>
      obtain ⟨e, o, he, ho, hr, h⟩ := hp
      obtain ⟨e', o', he', ho', hr', h'⟩ := hq
      exact ⟨e + e', o + o', by rw [map_add, he, he'], by rw [map_add, ho, ho'],
        by rw [← hr, ← hr']; ring, fun m => by
          rw [add_smul, h, h', add_smul, add_smul, map_add, map_add, smul_add,
            add_add_add_comm]⟩
    | mul_X p a hp =>
      obtain ⟨e, o, he, ho, hr, h⟩ := hp
      by_cases ha : a = i
      · subst ha
        set c : MvPolynomial (Fin n) k := MvPolynomial.C (2 : k)⁻¹ with hc
        have hci : Ω.refl a c = c := Ω.refl_C a _
        refine ⟨e * T + α * α * (o * c), o * T + e * c, ?_, ?_, ?_, fun m => ?_⟩
        · rw [map_add, map_mul, map_mul _ (α * α), hα, Ω.root_sq_invariant, map_mul, he, hTi,
            ho,
            hci]
        · rw [map_add, map_mul, map_mul, he, hTi, ho, hci]
        · rw [← hr, hT]
          ring
        · rw [mul_smul, X_self_smul_twistUnit C hdet, smul_add, h, smul_comm p α, h, smul_add,
            hsq, add_smul, add_smul, map_add, map_add, smul_add]
          simp only [mul_smul, hT, hc, hα, hΩ]
          abel
      · have hX : Ω.refl i (MvPolynomial.X a) = MvPolynomial.X a := Ω.refl_X_of_ne ha
        exact ⟨e * MvPolynomial.X a, o * MvPolynomial.X a, by rw [map_mul, he, hX],
          by rw [map_mul, ho, hX], by rw [← hr]; ring, fun m => by
            rw [mul_smul, X_smul_twistUnit C hdet i X ha, h, mul_smul, mul_smul]⟩
  intro r hr m
  obtain ⟨e, o, he, ho, hd, h⟩ := key r
  have ho0 : o = 0 := by
    have h1 := congrArg (Ω.refl i) hd
    rw [map_add, map_mul, he, ho, hr, hα, Ω.refl_root, ← hd] at h1
    exact (mul_eq_zero.1 ((mul_eq_zero.1 (show (2 : MvPolynomial (Fin n) k) * (α * o) = 0 by
      linear_combination -h1)).resolve_left two_ne_zero)).resolve_left (Ω.root_ne_zero i)
  subst ho0
  rw [h, show e = r by simpa using hd]
  simp

include hdet in
/-- `B_s ⊗ X` is the twist of `X` at `s`. -/
theorem isTwist_twistUnit : (cartanWeights k C).IsTwist i (twistUnit C i X) where
  invLinear := isInvLinear_twistUnit C hdet i X
  injective m m' h := by
    obtain ⟨x, rfl⟩ := (of C X).surjective m
    obtain ⟨y, rfl⟩ := (of C X).surjective m'
    rw [twistUnit_add_root_smul C hdet, LinearEquiv.map_eq_zero_iff] at h
    exact ⟨by simpa using congrArg CBfun.fst h, by simpa using congrArg CBfun.snd h⟩
  surjective e := by
    obtain ⟨z, rfl⟩ := (of C _).surjective e
    exact ⟨of C X (CBfun.fst z), of C X (CBfun.snd z), by
      rw [twistUnit_add_root_smul C hdet]
      exact congrArg _ (CBfun.ext (by simp) (by simp))⟩

/-! ### The cone `F_s⁻¹ ⊗ X` -/

theorem fst_snd_isTwist (e : (CBfun C i X).carrier) :
    (isTwist_twistUnit C hdet i X).fst (of C _ e) = of C X (CBfun.fst e) ∧
      (isTwist_twistUnit C hdet i X).snd (of C _ e) = of C X (CBfun.snd e) := by
  have h : of C (CBfun C i X) e = twistUnit C i X (of C X (CBfun.fst e)) +
      (cartanWeights k C).root i • twistUnit C i X (of C X (CBfun.snd e)) := by
    rw [twistUnit_add_root_smul C hdet]
    exact congrArg _ (CBfun.ext (by simp) (by simp))
  rw [h]
  exact (isTwist_twistUnit C hdet i X).coord_pair _ _

/-- `CFm C i X`, the model of `F_s⁻¹ ⊗ X`, is a twisted cone of `X` at `s`. -/
def cfmTwistCone : TwistCone (cartanWeights k C) (cellComplex C X) (cellComplex C (CFm C i X)) i
    (Weighted C (CBfun C i X)) where
  u := twistUnit C i X
  isTwist := isTwist_twistUnit C hdet i X
  dN := (cellComplex C (CBfun C i X)).d
  dN_u m := congrArg (of C _) (CBfun.ext (by rfl) (show X.d 0 = 0 from map_zero _))
  j := Weighted.map (CFm.lift C i 0 CBfun.fst CBfun.snd) (fun p x => CFm.ext C i
    (show (0 : X.carrier) = X.xl p 0 from (map_zero _).symm) (CBfun.fst_xl ..) (CBfun.snd_xl ..))
  ι := Weighted.map (CFm.lift C i LinearMap.id 0 0) (fun p x => CFm.ext C i rfl
    (by simp [CFm.p1_xl, CFm.p1_lift, CFm.p2_lift])
    (by simp [CFm.p2_xl, CFm.p1_lift, CFm.p2_lift]))
  r := Weighted.map (CBfun.inl ∘ₗ CFm.p1 C i + CBfun.inr ∘ₗ CFm.p2 C i) (fun p x =>
    CBfun.ext (by simp [CBfun.fst_xl, CFm.p1_xl, add_assoc])
      (by simp [CBfun.snd_xl, CFm.p2_xl, smul_sub]; abel))
  q := Weighted.map (CFm.p0 C i) (fun p x => CFm.p0_xl C i p x)
  decomp e := by
    obtain ⟨z, rfl⟩ := (of C _).surjective e
    simp only [Weighted.map_of, ← map_add (of C _)]
    exact congrArg _ (CFm.ext C i (by simp [CFm.p0_lift]) (by simp [CFm.p1_lift])
      (by simp [CFm.p2_lift]))
  r_j z := by
    obtain ⟨z, rfl⟩ := (of C _).surjective z
    simp only [Weighted.map_of]
    exact congrArg _ (CBfun.ext (by simp [CFm.p1_lift]) (by simp [CFm.p2_lift]))
  q_j z := rfl
  r_ι m := by
    obtain ⟨x, rfl⟩ := (of C _).surjective m
    rw [Weighted.map_of, Weighted.map_of, ← map_zero (of C (CBfun C i X))]
    exact congrArg _ (CBfun.ext (by simp [CFm.p1_lift]) (by simp [CFm.p2_lift]))
  q_ι m := rfl
  d_j z := by
    obtain ⟨z, rfl⟩ := (of C _).surjective z
    simp only [Weighted.map_of, cellComplex_d_of]
    exact congrArg _ (CFm.ext C i (by simp [CFm.p0_d, CFm.p0_lift])
      (by simp [CFm.p1_d, CFm.p0_lift, CFm.p1_lift, CBfun.fst_d])
      (by simp [CFm.p2_d, CFm.p0_lift, CFm.p2_lift, CBfun.snd_d]))
  c := 1
  c_ne_zero := one_ne_zero
  d_ι m := by
    obtain ⟨x, rfl⟩ := (of C X).surjective m
    rw [map_one, one_smul, Weighted.root_smul hdet, twistUnit_add_root_smul C hdet]
    simp only [Weighted.map_of, cellComplex_d_of, ← map_sub (of C (CFm C i X))]
    exact congrArg _ (CFm.ext C i (by simp [CFm.p0_d, CFm.p0_lift])
      (by simp [CFm.p1_d, CFm.p0_lift, CFm.p1_lift])
      (by simp [CFm.p2_d, CFm.p0_lift, CFm.p2_lift]))
  u_mem {a b m} hm := by
    obtain ⟨x, rfl⟩ := (of C X).surjective m
    rw [mem_cellComplex_piece] at hm
    rw [twistUnit_of, Weighted.map_of, mem_cellComplex_piece, CFm.mem_piece_iff]
    simpa [CFm.p0_lift, CFm.p1_lift, CFm.p2_lift] using hm
  ι_mem {a b m} hm := by
    obtain ⟨x, rfl⟩ := (of C X).surjective m
    rw [mem_cellComplex_piece] at hm
    rw [Weighted.map_of, mem_cellComplex_piece, CFm.mem_piece_iff]
    simpa [CFm.p0_lift, CFm.p1_lift, CFm.p2_lift] using hm
  q_mem {a b e} he := by
    obtain ⟨z, rfl⟩ := (of C _).surjective e
    rw [mem_cellComplex_piece, CFm.mem_piece_iff, sub_neg_eq_add] at he
    exact he.1
  fst_mem {a b e} he := by
    obtain ⟨z, rfl⟩ := (of C _).surjective e
    rw [mem_cellComplex_piece, CFm.mem_piece_iff] at he
    rw [Weighted.map_of, (fst_snd_isTwist C hdet i X _).1, mem_cellComplex_piece]
    simpa using he.2.1
  snd_mem {a b e} he := by
    obtain ⟨z, rfl⟩ := (of C _).surjective e
    rw [mem_cellComplex_piece, CFm.mem_piece_iff] at he
    rw [Weighted.map_of, (fst_snd_isTwist C hdet i X _).2, mem_cellComplex_piece]
    simpa using he.2.2

end Soergel
