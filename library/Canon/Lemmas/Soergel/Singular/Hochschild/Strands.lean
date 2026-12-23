import Canon.Lemmas.Soergel.Singular.Hochschild.Comparison
import Canon.Lemmas.Soergel.Singular.Hochschild.FreeLeft
import Canon.Lemmas.Soergel.Singular.PieceBound

/-!
# Hochschild homology over the polynomials in all strands

A complex of bimodules over the rings of the colours can be extended to the polynomials in all
strands on both sides. Its Hochschild homology over these polynomials is the sum of shifted copies
of the Hochschild homology over the ring of the colours.

## Main definitions

* `Soergel.Singular.strandsComplex`: the extended complex.

## Main results

* `Soergel.Singular.finrank_termwiseHomology_strandsComplex`.
-/

open MvPolynomial
open scoped TensorProduct

noncomputable section

/-- Two families of numbers that vanish in low degrees are equal, if the sums of their shifted
copies are, where one copy is not shifted and the others are shifted up. -/
theorem eq_of_sum_sub_eq {E : Type*} [Fintype E] {deg : E → ℤ} {e₀ : E} (h₀ : deg e₀ = 0)
    (hpos : ∀ e ≠ e₀, 0 < deg e) {f g : ℤ → ℕ} {p₀ : ℤ} (hf : ∀ p < p₀, f p = 0)
    (hg : ∀ p < p₀, g p = 0) (h : ∀ p, ∑ e, f (p - deg e) = ∑ e, g (p - deg e)) : f = g := by
  classical
  suffices key : ∀ n : ℕ, ∀ p < p₀ + n, f p = g p from
    funext fun p ↦ key (p - p₀ + 1).toNat p (by omega)
  intro n
  induction n with
  | zero => exact fun p hp ↦ by rw [hf p (by simpa using hp), hg p (by simpa using hp)]
  | succ n ih =>
    intro p hp
    have hp' := h p
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), ← Finset.add_sum_erase _ _
      (Finset.mem_univ e₀), Finset.sum_congr rfl fun e he ↦ ih (p - deg e) (by
        have := hpos e (Finset.ne_of_mem_erase he)
        push_cast at hp
        omega), h₀, sub_zero] at hp'
    exact Nat.add_right_cancel hp'

namespace Soergel

open GradedBimoduleComplex

section Graded

variable {k : Type} [CommRing k] {N : ℕ}

/-- A complex over the polynomials in variables of degree two on both sides. -/
def BimoduleComplex.ofGraded (M : GradedBimoduleComplex k (twoWeight N) (twoWeight N)) :
    BimoduleComplex k N where
  carrier := M.carrier
  xl := M.xl
  xr := M.xr
  xl_comm := M.xl_comm
  xr_comm := M.xr_comm
  xl_xr_comm := M.xl_xr_comm
  piece := M.piece
  isInternal := M.isInternal
  xl_mem := M.xl_mem
  xr_mem := M.xr_mem
  d := M.d
  d_xl := M.d_xl
  d_xr := M.d_xr
  d_mem := M.d_mem
  d_comp_d := M.d_comp_d

/-- The homology of a complex of bimodules over the polynomials is that of the complex over
weighted rings. -/
theorem nonempty_toGraded_equiv_tripleHomology (M : BimoduleComplex k N) (l j b : ℤ) :
    Nonempty (M.toGraded.termwiseHomology id id l j b ≃ₗ[k] tripleHomology M l (j - 2 * l) b) := by
  have h (l j b : ℤ) (f : Finset (Fin N) → M.toGraded.carrier) :
      f ∈ M.toGraded.hochschildChains id l j b ↔
        (show Finset (Fin N) → M.carrier from f) ∈ M.koszulChains l (j - 2 * l) b := by
    refine (M.toGraded.mem_hochschildChains id (f := f)).trans (Iff.trans ?_
      (M.mem_koszulChains (f := f)).symm)
    refine forall_congr' fun I ↦ and_congr_left' (forall_congr' fun hI ↦ ?_)
    rw [Finset.sum_const, ← hI, nsmul_eq_mul, mul_comm]
    rfl
  exact nonempty_termwise_equiv_triple M.toGraded id id M .id .id 0 0 (fun l j b f ↦ (h l j b f).1)
    (fun l j b f ↦ (h l j b f).2) (fun _ _ _ _ _ ↦ zero_mem _) (fun _ _ _ _ _ ↦ zero_mem _)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun f ↦ (sub_self f).trans ((add_zero _).trans (map_zero _)).symm)
    (fun f ↦ (sub_self f).trans ((add_zero _).trans (map_zero _)).symm) l j b

end Graded

/-- A chain map on the first factor is a chain map of the tensor products. -/
theorem GradedBimoduleComplex.tensorMap_id_d {k ι κ μ : Type} [CommRing k] {wl : ι → ℤ}
    {wm : κ → ℤ} {wr : μ → ℤ} {M M' : GradedBimoduleComplex k wl wm}
    {N : GradedBimoduleComplex k wm wr} {a : ℤ} {f : M.carrier →ₗ[k] M'.carrier}
    (hf : IsBimodHom M M' a 0 f) (hd : ∀ m, f (M.d m) = M'.d (f m)) (t : (M.tensor N).carrier) :
    tensorMap f .id hf.xr (IsBimodHom.id N).xl ((M.tensor N).d t) =
      (M'.tensor N).d (tensorMap f .id hf.xr (IsBimodHom.id N).xl t) := by
  induction t using tensor_induction with
  | tmul m m' => simp [tensor_d_tmul, hd, hf.sign_apply_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

namespace Singular

open Braid

variable (k : Type) [CommRing k] {n N : ℕ} (μ : Fin n → ℕ) (hN : ∑ a, μ a = N)

/-- The polynomials in all strands as a bimodule with the blocks on the right. -/
def regularBlock : GradedBimoduleComplex k (BimoduleComplex.twoWeight N) (colourWeight μ) :=
  (regularGraded k (BimoduleComplex.twoWeight N)).restrictRight (cableVar k μ hN)
    (cableVar_family k μ hN)

/-- A polynomial in the strands as an element of the bimodule with the blocks on the right. -/
def regularBlockElt : MvPolynomial (Fin N) k ≃ₗ[k] (regularBlock k μ hN).carrier :=
  .refl _ _

/-- A polynomial in the strands as an element of the bimodule with the blocks on the left. -/
def blockRegularElt : MvPolynomial (Fin N) k ≃ₗ[k] (blockRegular k μ hN).carrier :=
  .refl _ _

variable {k μ hN}

theorem regularBlock_rightAct (g : MvPolynomial (ColourVar μ) k) (f : MvPolynomial (Fin N) k) :
    (regularBlock k μ hN).rightAct g (regularBlockElt k μ hN f) =
      regularBlockElt k μ hN (aeval (cableVar k μ hN) g * f) :=
  (restrictRight_rightAct (regularGraded k (BimoduleComplex.twoWeight N)) _
    (cableVar_family k μ hN) g f).trans
      (regular_rightAct (wl := BimoduleComplex.twoWeight N) _ f)

theorem blockRegular_leftAct (g : MvPolynomial (ColourVar μ) k) (f : MvPolynomial (Fin N) k) :
    (blockRegular k μ hN).leftAct g (blockRegularElt k μ hN f) =
      blockRegularElt k μ hN (aeval (cableVar k μ hN) g * f) :=
  (restrictLeft_leftAct (regularGraded k (BimoduleComplex.twoWeight N)) _
    (cableVar_family k μ hN) g f).trans
      (regular_leftAct (wl := BimoduleComplex.twoWeight N) _ f)

variable [IsDomain k]

variable (k μ hN) in
/-- The polynomials on both sides of the blocks are the bimodule of the blocks. -/
theorem htpyEquiv_toGraded_blockBimodule :
    HtpyEquiv (blockBimodule k (cableBlock μ hN)).toGraded
      ((regularBlock k μ hN).tensor (blockRegular k μ hN)) := by
  let c := cableBlock μ hN
  let L := regularBlock k μ hN
  let B := blockRegular k μ hN
  let e := ofBlockTensor (k := k) c
  have hs (s : blockInvariants k c) : ∃ g, aeval (cableVar k μ hN) g = s.1 :=
    exists_aeval_blockVar_eq c (card_cableBlock μ hN) s.2
  let u : (L.tensor B).carrier →ₗ[k] (blockBimodule k c).carrier :=
    tensorLift L B (LinearMap.mk₂ k (fun f g ↦ e ((regularBlockElt k μ hN).symm f ⊗ₜ
      (blockRegularElt k μ hN).symm g))
      (fun f f' g ↦ by rw [map_add, TensorProduct.add_tmul, map_add])
      (fun r f g ↦ by rw [map_smul, ← map_smul]; rfl)
      (fun f g g' ↦ by rw [map_add, TensorProduct.tmul_add, map_add])
      (fun r f g ↦ by rw [map_smul, TensorProduct.tmul_smul, map_smul])) fun y f g ↦ by
      obtain ⟨f, rfl⟩ := (regularBlockElt k μ hN).surjective f
      obtain ⟨g, rfl⟩ := (blockRegularElt k μ hN).surjective g
      have h₁ := regularBlock_rightAct (hN := hN) (X y) f
      have h₂ := blockRegular_leftAct (hN := hN) (X y) g
      rw [rightAct_X, aeval_X] at h₁
      rw [leftAct_X, aeval_X] at h₂
      rw [h₁, h₂]
      exact congrArg e (TensorProduct.smul_tmul
        (⟨_, blockVar_mem_blockInvariants c y⟩ : blockInvariants k c) f g)
  let v₀ : MvPolynomial (Fin N) k ⊗[blockInvariants k c] MvPolynomial (Fin N) k →+
      (L.tensor B).carrier := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun f ↦ AddMonoidHom.mk' (fun g ↦ GradedBimoduleComplex.tmul L B
      (regularBlockElt k μ hN f) (blockRegularElt k μ hN g)) fun g g' ↦ by simp) fun f f' ↦ by
        ext g; simp) fun s f g ↦ by
      obtain ⟨p, hp⟩ := hs s
      have h := tmul_rightAct L B p (regularBlockElt k μ hN f) (blockRegularElt k μ hN g)
      rwa [regularBlock_rightAct, blockRegular_leftAct, hp] at h
  have hv (f g) : v₀ (f ⊗ₜ g) = GradedBimoduleComplex.tmul L B (regularBlockElt k μ hN f)
    (blockRegularElt k μ hN g) := rfl
  let v : (blockBimodule k c).carrier →ₗ[k] (L.tensor B).carrier :=
    { toFun t := v₀ (e.symm t)
      map_add' := by simp
      map_smul' r t := by
        rw [map_smul, RingHom.id_apply]
        generalize e.symm t = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul f g =>
          rw [← TensorProduct.tmul_smul, hv, hv, map_smul, GradedBimoduleComplex.tmul_smul]
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }
  have hvu : v ∘ₗ u = .id := GradedBimoduleComplex.tensor_ext L B fun f g ↦
    (congrArg v₀ (e.symm_apply_apply _)).trans (hv _ _)
  have huv : u ∘ₗ v = .id := by
    refine LinearMap.ext fun t ↦ ?_
    obtain ⟨t, rfl⟩ := e.surjective t
    change u (v₀ (e.symm (e t))) = e t
    rw [e.symm_apply_apply]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f g => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  refine (HtpyEquiv.of_eq (M := L.tensor B) (N := (blockBimodule k c).toGraded)
    (LinearEquiv.ofLinearMap u v huv hvu) ?_ ?_ ?_ ?_).symm
  · intro i t
    refine LinearMap.congr_fun (GradedBimoduleComplex.tensor_ext L B (f := u ∘ₗ (L.tensor B).xl i)
      (g := (blockBimodule k c).xl i ∘ₗ u) fun f g ↦ ?_) t
    obtain ⟨f, rfl⟩ := (regularBlockElt k μ hN).surjective f
    obtain ⟨g, rfl⟩ := (blockRegularElt k μ hN).surjective g
    have h : (X i * f) ⊗ₜ[blockInvariants k c] g = (X i ⊗ₜ 1) * (f ⊗ₜ g) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact congrArg e h
  · intro i t
    refine LinearMap.congr_fun (GradedBimoduleComplex.tensor_ext L B (f := u ∘ₗ (L.tensor B).xr i)
      (g := (blockBimodule k c).xr i ∘ₗ u) fun f g ↦ ?_) t
    obtain ⟨f, rfl⟩ := (regularBlockElt k μ hN).surjective f
    obtain ⟨g, rfl⟩ := (blockRegularElt k μ hN).surjective g
    have h : f ⊗ₜ[blockInvariants k c] (X i * g) = (1 ⊗ₜ X i) * (f ⊗ₜ g) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact congrArg e h
  · intro p q t ht
    refine tensor_piece_le L B (S := ((blockBimodule k c).piece p q).comap u) ?_ ht
    intro a b f g hf hg
    obtain ⟨f, rfl⟩ := (regularBlockElt k μ hN).surjective f
    obtain ⟨g, rfl⟩ := (blockRegularElt k μ hN).surjective g
    change f ∈ (if b = 0 then polyPiece k N a else ⊥) at hf
    change g ∈ (if q - b = 0 then polyPiece k N (p - a) else ⊥) at hg
    obtain rfl | hb := eq_or_ne b 0
    · obtain hq | hq := eq_or_ne (q - 0) 0
      · rw [if_pos rfl] at hf
        rw [if_pos hq] at hg
        obtain rfl := (sub_zero q).symm.trans hq
        exact Submodule.subset_span ⟨a, f, g, hf, hg, rfl⟩
      · rw [if_neg hq, Submodule.mem_bot] at hg
        rw [hg, map_zero, GradedBimoduleComplex.tmul_zero]
        exact zero_mem _
    · rw [if_neg hb, Submodule.mem_bot] at hf
      rw [hf, map_zero, GradedBimoduleComplex.zero_tmul]
      exact zero_mem _
  · intro t
    refine LinearMap.congr_fun (GradedBimoduleComplex.tensor_ext L B (f := u ∘ₗ (L.tensor B).d)
      (g := (blockBimodule k c).d ∘ₗ u) fun f g ↦ ?_) t
    change u ((L.tensor B).d (tmul L B f g)) = 0
    rw [tensor_d_tmul, show L.d f = 0 from rfl, show B.d g = 0 from rfl, zero_tmul, tmul_zero,
      add_zero, map_zero]

section Copies

variable {ι : Type} {wl : ι → ℤ} (V : GradedBimoduleComplex k wl (colourWeight μ))

variable (μ hN) in
omit [IsDomain k] in
/-- The polynomials over the ring of all strands are the polynomials with the blocks on both
sides. -/
theorem htpyEquiv_blockRegular_tensor_regularBlock :
    HtpyEquiv ((blockRegular k μ hN).tensor (regularBlock k μ hN)) (blockBothSides k μ hN) :=
  (HtpyEquiv.tensor_restrictRight (M := blockRegular k μ hN) (regularGraded k _) _
    (cableVar_family k μ hN)).symm.trans
      ((HtpyEquiv.rightUnit (blockRegular k μ hN)).restrictRight _ _)

theorem htpyEquiv_tensor_toGraded_blockBimodule :
    HtpyEquiv ((V.tensor (blockRegular k μ hN)).tensor (blockBimodule k (cableBlock μ hN)).toGraded)
      ((V.tensor (blockBothSides k μ hN)).tensor (blockRegular k μ hN)) :=
  (((HtpyEquiv.refl _).tensor (htpyEquiv_toGraded_blockBimodule k μ hN)).trans
    (HtpyEquiv.assoc _ _ _).symm).trans
      (((HtpyEquiv.assoc _ _ _).trans ((HtpyEquiv.refl V).tensor
        (htpyEquiv_blockRegular_tensor_regularBlock μ hN))).tensor (HtpyEquiv.refl _))

set_option maxSynthPendingDepth 3 in
/-- **The bimodule of the blocks copies a complex that is extended to all strands.** -/
theorem nonempty_termwiseHomology_tensor_blockBimodule_equiv {M : ℕ} (el : Fin M → ι)
    (er : Fin M → Fin N) (l p b : ℤ) :
    Nonempty (((V.tensor (blockRegular k μ hN)).tensor
        (blockBimodule k (cableBlock μ hN)).toGraded).termwiseHomology el er l p b ≃ₗ[k]
      ((e : blockExponents (cableBlock μ hN)) → (V.tensor (blockRegular k μ hN)).termwiseHomology
        el er l (p - 2 * ∑ x, (e.1 x : ℤ)) b)) := by
  classical
  let B := blockRegular k μ hN
  let i (e : blockExponents (cableBlock μ hN)) :
      (V.tensor B).carrier →ₗ[k] ((V.tensor (blockBothSides k μ hN)).tensor B).carrier :=
    tensorMap (copyInj μ hN V e) .id (isBimodHom_copyInj μ hN V e).xr (IsBimodHom.id B).xl
  let q (e : blockExponents (cableBlock μ hN)) :
      ((V.tensor (blockBothSides k μ hN)).tensor B).carrier →ₗ[k] (V.tensor B).carrier :=
    tensorMap (copyProj μ hN V e) .id (isBimodHom_copyProj μ hN V e).xr (IsBimodHom.id B).xl
  obtain ⟨e₁⟩ := (htpyEquiv_tensor_toGraded_blockBimodule
    (hN := hN) V).nonempty_termwiseHomology_equiv el er l p b
  refine ⟨e₁.trans (Nonempty.some (nonempty_termwiseHomology_equiv_pi el er _ i q
    (fun e ↦ ((isBimodHom_copyInj μ hN V e).tensorMap (.id B)).congr_deg (add_zero _) (add_zero _))
    (fun e ↦ tensorMap_id_d (isBimodHom_copyInj μ hN V e) (copyInj_d μ hN V e))
    (fun e ↦ ((isBimodHom_copyProj μ hN V e).tensorMap (.id B)).congr_deg (add_zero _) (add_zero _))
    (fun e ↦ tensorMap_id_d (isBimodHom_copyProj μ hN V e) (copyProj_d μ hN V e))
    (fun e e' t ↦ ?_) (fun t ↦ ?_) l p b))⟩
  · induction t using tensor_induction with
    | tmul v f =>
      simp only [i, q, tensorMap_tmul, copyProj_copyInj μ hN, LinearMap.id_apply]
      split_ifs <;> simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]; split_ifs <;> simp
  · induction t using tensor_induction with
    | tmul v f =>
      simp only [i, q, tensorMap_tmul, LinearMap.id_apply]
      exact (map_sum ((tmulₗ _ B).flip f) _ _).symm.trans
        (congrArg (fun v ↦ tmul _ B v f) (sum_copyInj_copyProj μ hN V v))
    | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]

end Copies

variable (X : GradedBimoduleComplex k (colourWeight μ) (colourWeight μ))

/-- A complex over the rings of the colours, extended to the polynomials in all strands on both
sides. -/
def strandsComplex {ν ν' : Fin n → ℕ} (hν : ∑ a, ν a = N) (hν' : ∑ a, ν' a = N)
    (X : GradedBimoduleComplex k (colourWeight ν) (colourWeight ν')) :
    GradedBimoduleComplex k (BimoduleComplex.twoWeight N) (BimoduleComplex.twoWeight N) :=
  ((regularBlock k ν hν).tensor X).tensor (blockRegular k ν' hν')

set_option maxSynthPendingDepth 3 in
theorem nonempty_pi_termwiseHomology_strandsComplex_equiv (l p b : ℤ) :
    Nonempty (((e : blockExponents (cableBlock μ hN)) →
        (strandsComplex hN hN X).termwiseHomology id id l (p - 2 * ∑ x, (e.1 x : ℤ)) b) ≃ₗ[k]
      ((e e' : blockExponents (cableBlock μ hN)) →
        X.termwiseHomology (colourVarAt μ) (colourVarAt μ) l
          (p - 2 * ∑ x, (e.1 x : ℤ) - 2 * ∑ x, (e'.1 x : ℤ)) b)) := by
  let V := (regularBlock k μ hN).tensor X
  let B := blockRegular k μ hN
  let M := BimoduleComplex.ofGraded (V.tensor B)
  let c := cableBlock μ hN
  obtain ⟨e₁⟩ := nonempty_termwiseHomology_tensor_blockBimodule_equiv (hN := hN) V id id l p b
  obtain ⟨e₂⟩ := (BimoduleComplex.htpyEquiv_toGraded_tensor M
    (blockBimodule k c)).nonempty_termwiseHomology_equiv id id l p b
  obtain ⟨e₃⟩ := nonempty_toGraded_equiv_tripleHomology (M.tensor (blockBimodule k c)) l p b
  obtain ⟨e₄⟩ := nonempty_termwiseHomology_equiv_tripleHomology M c
    (hasIntervalFibres_cableBlock μ hN) (card_cableBlock μ hN)
    ((M.toGraded.restrictLeft (cableVar k μ hN) (cableVar_family k μ hN)).restrictRight
      (cableVar k μ hN) (cableVar_family k μ hN))
    (colourVarAt μ) (colourVarAt μ) (fun _ ↦ rfl) (LinearEquiv.refl k M.carrier)
    (fun t m ↦ M.toGraded_leftAct _ m) (fun t m ↦ M.toGraded_rightAct _ m)
    (fun _ ↦ rfl) (fun _ _ ↦ Submodule.map_id _) l p b
  let W := (blockBothSides k μ hN).tensor X
  have h₁ : HtpyEquiv ((M.toGraded.restrictLeft (cableVar k μ hN)
      (cableVar_family k μ hN)).restrictRight (cableVar k μ hN) (cableVar_family k μ hN))
      (W.tensor (blockBothSides k μ hN)) :=
    ((HtpyEquiv.restrictLeft_tensor V B _ _).restrictRight _ _).trans
      ((HtpyEquiv.tensor_restrictRight _ B _ _).trans
        ((HtpyEquiv.restrictLeft_tensor (regularBlock k μ hN) X _ _).tensor (.refl _)))
  obtain ⟨e₅⟩ := h₁.nonempty_termwiseHomology_equiv (colourVarAt μ) (colourVarAt μ) l p b
  obtain ⟨e₆⟩ := nonempty_termwiseHomology_tensor_blockRegular_equiv μ hN W (colourVarAt μ)
    (colourVarAt μ) l p b
  exact ⟨e₁.symm.trans (e₂.symm.trans (e₃.trans (e₄.symm.trans (e₅.trans (e₆.trans
    (LinearEquiv.piCongrRight fun e ↦ (nonempty_termwiseHomology_blockBothSides_tensor_equiv X
      (colourVarAt μ) (colourVarAt μ) l _ b).some))))))⟩

omit [IsDomain k]

variable {K : Type} [Field K]

theorem pieceBound_strandsComplex {ν ν' : Fin n → ℕ} (hν : ∑ a, ν a = N) (hν' : ∑ a, ν' a = N)
    {X : GradedBimoduleComplex K (colourWeight ν) (colourWeight ν')} {c : ℤ} (hX : X.PieceBound c) :
    (strandsComplex hν hν' X).PieceBound (0 + c + 0) := by
  have h := PieceBound.regular (k := K) (wl := BimoduleComplex.twoWeight N) fun _ ↦ zero_lt_two
  exact (PieceBound.tensor (M := regularBlock K ν hν) ⟨h.fg, h.eq_bot⟩ hX).tensor
    (N := blockRegular K ν' hν') ⟨h.fg, h.eq_bot⟩

set_option maxSynthPendingDepth 3 in
/-- **Hochschild homology over the polynomials in all strands** is the sum of copies of that over
the ring of the colours, one for every monomial of the basis. -/
theorem finrank_termwiseHomology_strandsComplex {μ' : Fin n → ℕ} (h : μ' = μ)
    (hN' : ∑ a, μ' a = N) {X : GradedBimoduleComplex K (colourWeight μ) (colourWeight μ')} {c : ℤ}
    (hX : X.PieceBound c) (l p b : ℤ) :
    Module.finrank K ((strandsComplex hN hN' X).termwiseHomology id id l p b) =
      ∑ e : blockExponents (cableBlock μ hN), Module.finrank K (X.termwiseHomology (colourVarAt μ)
        (fun t ↦ ⟨(colourVarAt μ t).1, Fin.cast (congrFun h _).symm (colourVarAt μ t).2⟩) l
          (p - 2 * ∑ x, (e.1 x : ℤ)) b) := by
  subst h
  have hT := pieceBound_strandsComplex hN hN hX
  have hw (i : ColourVar μ') : 0 ≤ colourWeight μ' i := (colourWeight_pos μ' i).le
  let E := blockExponents (cableBlock μ' hN)
  have hfin (p : ℤ) := hX.finite_termwiseHomology (colourVarAt μ') (colourVarAt μ') l p b
  have hfin' (p : ℤ) := hT.finite_termwiseHomology id id l p b
  let deg (e : E) : ℤ := 2 * ∑ x, (e.1 x : ℤ)
  have hdeg (e : E) : 0 ≤ deg e := by positivity
  refine congrFun (eq_of_sum_sub_eq (deg := deg)
    (e₀ := ⟨0, mem_blockExponents.2 fun _ ↦ Nat.zero_le _⟩) (p₀ := -c)
    (f := fun p ↦ Module.finrank K ((strandsComplex hN hN X).termwiseHomology id id l p b))
    (g := fun p ↦ ∑ e : E, Module.finrank K (X.termwiseHomology (colourVarAt μ') (colourVarAt μ') l
      (p - deg e) b)) ?_ ?_ ?_ ?_ ?_) p
  · simp [deg]
  · intro e he
    refine (hdeg e).lt_of_ne fun h ↦ he (Subtype.ext (funext fun x ↦ ?_))
    have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Int.natCast_nonneg (e.1 x)).1
      (by simpa [deg] using h.symm) x (Finset.mem_univ x)
    exact_mod_cast this
  · intro p hp
    have := hT.subsingleton_termwiseHomology id id (fun _ ↦ zero_le_two) l (p := p) (b := b)
      (.inl (by omega))
    exact Module.finrank_zero_of_subsingleton
  · intro p hp
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have := hX.subsingleton_termwiseHomology (colourVarAt μ') (colourVarAt μ') hw l
      (p := p - deg e) (b := b) (.inl (by have := hdeg e; omega))
    exact Module.finrank_zero_of_subsingleton
  · intro p
    obtain ⟨e⟩ := nonempty_pi_termwiseHomology_strandsComplex_equiv (hN := hN) X l p b
    have h₁ (p : ℤ) : Module.Free K (X.termwiseHomology (colourVarAt μ') (colourVarAt μ') l p b) :=
      Module.Free.of_divisionRing K _
    have h₂ (p : ℤ) : Module.Free K ((strandsComplex hN hN X).termwiseHomology id id l p b) :=
      Module.Free.of_divisionRing K _
    refine (Module.finrank_pi_fintype K).symm.trans (e.finrank_eq.trans
      ((Module.finrank_pi_fintype K).trans (Finset.sum_congr rfl fun e _ ↦
        Module.finrank_pi_fintype K)))

end Singular

end Soergel
