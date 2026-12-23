import Canon.Lemmas.Soergel.BlockBimodule.TensorEnd
import Canon.Lemmas.Soergel.BlockBimodule.Exact
import Canon.Lemmas.Soergel.BlockBimodule.FreeBasis

/-!
# Endomorphisms of an invertible complex restricted on the left

Let `U` be an invertible complex and `e` a chain endomorphism of degree zero of `U` that commutes
with the right action of `R` and only with the left action of `R^P`.  Then `p ⊗ u ↦ p ⊗ e u` is
an endomorphism of `R ⊗_{R^P} R ⊗ U`, which is a scalar up to homotopy; taking the coordinate of
`1` in the basis of `R` over `R^P` shows that `e` is a scalar up to a homotopy of the same kind.
An idempotent among them that is not null-homotopic is homotopic to the identity. In the same way
the endomorphisms of negative degree vanish up to homotopy.

## Main results

* `Soergel.exists_htpy_smul_id_of_blockLinear`.
* `Soergel.exists_htpy_zero_of_blockLinear`: negative degrees.
* `Soergel.exists_htpy_id_of_blockLinear`: the idempotent case.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [Field k] {n : ℕ} {ι : Type*} {c : Fin n → ι} {U : BimoduleComplex k n}

/-- A map that commutes with the right action and with the left action of the polynomials
symmetric in blocks, on the ring `R ⊗_{R^P} R`: `a ⊗ b ↦ (a ⊗ 1) ⊗ e (b u)`. -/
def blockExtendAddHom (c : Fin n → ι) (e : U.carrier →ₗ[k] U.carrier)
    (hl : ∀ s ∈ blockInvariants k c, ∀ u, e (lact U s u) = lact U s (e u)) :
    BlockRing k c →+ (U.carrier →ₗ[k] ((blockBimodule k c).tensor U).carrier) :=
  TensorProduct.liftAddHom
    { toFun := fun a =>
        { toFun := fun b => tmulₗ (blockBimodule k c) U (ofBlock c (a ⊗ₜ 1)) ∘ₗ e ∘ₗ lact U b
          map_zero' := by ext u; simp
          map_add' := fun x y => by ext u; simp }
      map_zero' := by ext b u; simp
      map_add' := fun x y => by
        refine AddMonoidHom.ext fun b => LinearMap.ext fun u => ?_
        simp [TensorProduct.add_tmul] }
    (fun r a b => by
      refine LinearMap.ext fun u => ?_
      change tmul (blockBimodule k c) U (ofBlock c ((r.1 * a) ⊗ₜ[blockInvariants k c] 1))
          (e (lact U b u)) =
        tmul (blockBimodule k c) U (ofBlock c (a ⊗ₜ[blockInvariants k c] 1))
          (e (lact U (r.1 * b) u))
      rw [map_mul, Module.End.mul_apply, hl r.1 r.2, ← BimoduleComplex.ract_tmul, ract_ofBlock,
        mul_one]
      congr 2
      have h := TensorProduct.smul_tmul (R := blockInvariants k c) r a (1 : MvPolynomial (Fin n) k)
      simpa [Subalgebra.smul_def] using h)

theorem blockExtendAddHom_tmul (e : U.carrier →ₗ[k] U.carrier)
    (hl : ∀ s ∈ blockInvariants k c, ∀ u, e (lact U s u) = lact U s (e u))
    (a b : MvPolynomial (Fin n) k) (u : U.carrier) :
    blockExtendAddHom c e hl (a ⊗ₜ b) u =
      tmul (blockBimodule k c) U (ofBlock c (a ⊗ₜ[blockInvariants k c] 1)) (e (lact U b u)) := rfl

/-- The endomorphism `p ⊗ u ↦ p ⊗ e u` of `R ⊗_{R^P} R ⊗ U` before dividing by the relations. -/
def blockExtendBilin (c : Fin n → ι) (e : U.carrier →ₗ[k] U.carrier)
    (hl : ∀ s ∈ blockInvariants k c, ∀ u, e (lact U s u) = lact U s (e u)) :
    (blockBimodule k c).carrier →ₗ[k] U.carrier →ₗ[k] ((blockBimodule k c).tensor U).carrier :=
  ({ toFun := blockExtendAddHom c e hl
     map_add' := map_add _
     map_smul' := fun r t => by
       refine LinearMap.ext fun u => ?_
       induction t using TensorProduct.induction_on with
       | zero => simp
       | tmul a b =>
         rw [TensorProduct.smul_tmul', blockExtendAddHom_tmul, RingHom.id_apply,
           LinearMap.smul_apply, blockExtendAddHom_tmul, ← TensorProduct.smul_tmul', map_smul,
           BimoduleComplex.smul_tmul]
       | add x y hx hy =>
         simp only [smul_add, map_add, LinearMap.add_apply, hx, hy, RingHom.id_apply] } :
    BlockRing k c →ₗ[k] U.carrier →ₗ[k] ((blockBimodule k c).tensor U).carrier) ∘ₗ
    (ofBlock c).symm.toLinearMap

theorem blockExtendBilin_ofBlock (e : U.carrier →ₗ[k] U.carrier)
    (hl : ∀ s ∈ blockInvariants k c, ∀ u, e (lact U s u) = lact U s (e u))
    (a b : MvPolynomial (Fin n) k) (u : U.carrier) :
    blockExtendBilin c e hl (ofBlock c (a ⊗ₜ b)) u =
      tmul (blockBimodule k c) U (ofBlock c (a ⊗ₜ[blockInvariants k c] 1)) (e (lact U b u)) := rfl

/-- A property of `R ⊗_{R^P} R` that holds for pure tensors and is additive holds everywhere. -/
theorem blockBimodule_induction {motive : (blockBimodule k c).carrier → Prop}
    (tmul : ∀ a b, motive (ofBlock c (a ⊗ₜ b))) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y)) (t : (blockBimodule k c).carrier) :
    motive t := by
  obtain ⟨z, rfl⟩ := (ofBlock c).surjective t
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero
  | tmul a b => exact tmul a b
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

/-- The right action of a variable on `R ⊗_{R^P} R`. -/
theorem xr_ofBlock (p : Fin n) (a b : MvPolynomial (Fin n) k) :
    (blockBimodule k c).xr p (ofBlock c (a ⊗ₜ[blockInvariants k c] b)) =
      ofBlock c (a ⊗ₜ[blockInvariants k c] (X p * b)) := by
  rw [← ract_ofBlock, ← one_mul (X p : MvPolynomial (Fin n) k), ract_mul_X, map_one]
  rfl

/-- The endomorphism `p ⊗ u ↦ p ⊗ e u` of `R ⊗_{R^P} R ⊗ U`. -/
def blockExtend (c : Fin n → ι) (e : U.carrier →ₗ[k] U.carrier)
    (hl : ∀ s ∈ blockInvariants k c, ∀ u, e (lact U s u) = lact U s (e u)) :
    ((blockBimodule k c).tensor U).carrier →ₗ[k] ((blockBimodule k c).tensor U).carrier :=
  tensorLift (blockBimodule k c) U (blockExtendBilin c e hl) fun i m u => by
    induction m using blockBimodule_induction with
    | tmul a b =>
      rw [xr_ofBlock, blockExtendBilin_ofBlock, blockExtendBilin_ofBlock, mul_comm, lact_mul_X]
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem blockExtend_tmul (e : U.carrier →ₗ[k] U.carrier)
    (hl : ∀ s ∈ blockInvariants k c, ∀ u, e (lact U s u) = lact U s (e u))
    (a b : MvPolynomial (Fin n) k) (u : U.carrier) :
    blockExtend c e hl (tmul (blockBimodule k c) U (ofBlock c (a ⊗ₜ b)) u) =
      tmul (blockBimodule k c) U (ofBlock c (a ⊗ₜ[blockInvariants k c] 1)) (e (lact U b u)) := rfl

/-- A pure tensor with the second factor moved across. -/
theorem tmul_ofBlock_eq (a b : MvPolynomial (Fin n) k) (u : U.carrier) :
    tmul (blockBimodule k c) U (ofBlock c (a ⊗ₜ[blockInvariants k c] b)) u =
      tmul (blockBimodule k c) U (ofBlock c (a ⊗ₜ[blockInvariants k c] 1)) (lact U b u) := by
  rw [← BimoduleComplex.ract_tmul, ract_ofBlock, mul_one]

/-- The sign of `R ⊗_{R^P} R`, which is in degree zero, is the identity. -/
theorem sign_blockBimodule (m : (blockBimodule k c).carrier) : (blockBimodule k c).sign m = m := by
  refine Internal.induction_of_isInternal
    (fun p : ℤ × ℤ => (blockBimodule k c).piece p.1 p.2) (blockBimodule k c).isInternal
    (motive := fun m => (blockBimodule k c).sign m = m) (map_zero _) ?_
    (fun x y hx hy => by simp only [map_add, hx, hy]) m
  rintro ⟨a, b⟩ x hx
  by_cases hb : b = 0
  · rw [(blockBimodule k c).sign_of_mem hx, show (a, b).2 = 0 from hb]
    simp
  · change x ∈ (if b = 0 then subalgebraTensorPiece (blockInvariants k c) a else ⊥) at hx
    rw [if_neg hb] at hx
    have h0 : x = 0 := (Submodule.mem_bot k).1 hx
    rw [h0, map_zero]

/-- The extension of a chain endomorphism is one. -/
theorem isChainMap_blockExtend {a₀ : ℤ} {e : U.carrier →ₗ[k] U.carrier}
    (hl : ∀ s ∈ blockInvariants k c, ∀ u, e (lact U s u) = lact U s (e u))
    (hr : ∀ i u, e (U.xr i u) = U.xr i (e u))
    (hm : ∀ p q u, u ∈ U.piece p q → e u ∈ U.piece (p + a₀) q) (hd : ∀ u, e (U.d u) = U.d (e u)) :
    IsChainMap ((blockBimodule k c).tensor U) ((blockBimodule k c).tensor U) a₀ 0
      (blockExtend c e hl) := by
  refine IsChainMap.of_comm ⟨fun i t => ?_, fun i t => ?_, fun p q t ht => ?_⟩ fun t => ?_
  · induction t using tensor_induction with
    | tmul m u =>
      induction m using blockBimodule_induction with
      | tmul a b =>
        rw [tensor_xl_tmul, xl_ofBlock, blockExtend_tmul, blockExtend_tmul, tensor_xl_tmul,
          xl_ofBlock]
      | zero => simp
      | add x y hx hy => simp only [BimoduleComplex.add_tmul, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  · induction t using tensor_induction with
    | tmul m u =>
      induction m using blockBimodule_induction with
      | tmul a b =>
        rw [tensor_xr_tmul, blockExtend_tmul, blockExtend_tmul, tensor_xr_tmul,
          ← comp_lact U U (U.xr i) (fun j x => (U.xl_xr_comm_apply j i x).symm), hr]
      | zero => simp
      | add x y hx hy => simp only [BimoduleComplex.add_tmul, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  · rw [add_zero]
    revert t
    refine tensor_piece_induction _ U (motive := fun t => blockExtend c e hl t ∈
      ((blockBimodule k c).tensor U).piece (p + a₀) q) ?_ (by simp) (fun x y hx hy => by
      rw [map_add]; exact add_mem hx hy) (fun s x hx => by
      rw [map_smul]; exact Submodule.smul_mem _ _ hx)
    intro p' q' m u hmm hu
    rcases eq_or_ne q' 0 with rfl | hq
    · change m ∈ (if (0 : ℤ) = 0 then subalgebraTensorPiece (blockInvariants k c) p' else ⊥)
        at hmm
      rw [if_pos rfl] at hmm
      induction hmm using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨r, f, g, hf, hg, rfl⟩ := hx
        have h1 : ofBlock c (f ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k)) ∈
            (blockBimodule k c).piece r 0 := by
          change f ⊗ₜ[blockInvariants k c] (1 : MvPolynomial (Fin n) k) ∈
            (if (0 : ℤ) = 0 then subalgebraTensorPiece (blockInvariants k c) r else ⊥)
          rw [if_pos rfl]
          refine Submodule.subset_span ⟨r, f, 1, hf, ?_, rfl⟩
          rw [sub_self]
          exact (mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_one _ _)
        have h2 := tmul_mem_piece _ U h1 (hm _ _ _ (lact_mem_piece U hg hu))
        rw [show r + (p - p' + (p' - r) + a₀) = p + a₀ by ring,
          show (0 : ℤ) + (q - 0) = q by ring] at h2
        exact h2
      | zero =>
        change blockExtend c e hl (tmul _ U (ofBlock c 0) u) ∈ _
        rw [map_zero, BimoduleComplex.zero_tmul, map_zero]
        exact zero_mem _
      | add x y _ _ hx hy =>
        change blockExtend c e hl (tmul _ U (ofBlock c x + ofBlock c y) u) ∈ _
        rw [BimoduleComplex.add_tmul, map_add]
        exact add_mem hx hy
      | smul s x _ hx =>
        change blockExtend c e hl (tmul _ U (s • ofBlock c x) u) ∈ _
        rw [BimoduleComplex.smul_tmul, map_smul]
        exact Submodule.smul_mem _ _ hx
    · change m ∈ (if q' = 0 then subalgebraTensorPiece (blockInvariants k c) p' else ⊥) at hmm
      rw [if_neg hq] at hmm
      obtain rfl : m = 0 := (Submodule.mem_bot k).1 hmm
      rw [BimoduleComplex.zero_tmul, map_zero]
      exact zero_mem _
  · induction t using tensor_induction with
    | tmul m u =>
      have hdB : ∀ x : (blockBimodule k c).carrier, (blockBimodule k c).d x = 0 := fun _ => rfl
      have hsB : ∀ x : (blockBimodule k c).carrier, (blockBimodule k c).sign x = x := fun x =>
        sign_blockBimodule x
      induction m using blockBimodule_induction with
      | tmul a b =>
        rw [tensor_d_tmul, hdB, hsB, BimoduleComplex.zero_tmul, zero_add, blockExtend_tmul,
          blockExtend_tmul, tensor_d_tmul, hdB, hsB, BimoduleComplex.zero_tmul, zero_add,
          ← comp_lact U U U.d (fun j x => U.d_xl_apply j x), hd]
      | zero => simp
      | add x y hx hy => simp only [BimoduleComplex.add_tmul, map_add, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The coordinate of `1` in the basis of `R` over `R^P`, on `R ⊗_{R^P} R`: `a ⊗ b ↦ a₀ b`. -/
def blockCoordinateMul {c : Fin n → ι} (hc : HasIntervalFibres c) :
    (blockBimodule k c).carrier →ₗ[k] MvPolynomial (Fin n) k :=
  (LinearMap.mul' (blockInvariants k c) (MvPolynomial (Fin n) k) ∘ₗ
    TensorProduct.map
      ((Algebra.linearMap (blockInvariants k c) (MvPolynomial (Fin n) k)) ∘ₗ
        (blockBasis (k := k) hc).coord ⟨0, mem_blockExponents.2 fun _ => Nat.zero_le _⟩)
      LinearMap.id).restrictScalars k ∘ₗ (ofBlock c).symm.toLinearMap

theorem blockCoordinateMul_ofBlock (hc : HasIntervalFibres c) (a b : MvPolynomial (Fin n) k) :
    blockCoordinateMul hc (ofBlock c (a ⊗ₜ b)) =
      ((blockBasis hc).repr a ⟨0, mem_blockExponents.2 fun _ => Nat.zero_le _⟩).1 * b := rfl

theorem blockCoordinateMul_xr (hc : HasIntervalFibres c) (j : Fin n)
    (m : (blockBimodule k c).carrier) :
    blockCoordinateMul hc ((blockBimodule k c).xr j m) = X j * blockCoordinateMul hc m := by
  induction m using blockBimodule_induction with
  | tmul a b => rw [xr_ofBlock, blockCoordinateMul_ofBlock, blockCoordinateMul_ofBlock]; ring
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

theorem blockCoordinateMul_lact (hc : HasIntervalFibres c) {s : MvPolynomial (Fin n) k}
    (hs : s ∈ blockInvariants k c) (m : (blockBimodule k c).carrier) :
    blockCoordinateMul hc (lact (blockBimodule k c) s m) = s * blockCoordinateMul hc m := by
  induction m using blockBimodule_induction with
  | tmul a b =>
    rw [show lact (blockBimodule k c) s (ofBlock c (a ⊗ₜ[blockInvariants k c] b)) =
        ofBlock c ((s * a) ⊗ₜ[blockInvariants k c] b) from
      (lact_ofSubalgebraTensor _ s _).trans (congrArg _
        ((Algebra.TensorProduct.tmul_mul_tmul s a 1 b).trans (by rw [one_mul]))),
      blockCoordinateMul_ofBlock, blockCoordinateMul_ofBlock,
      show s * a = (⟨s, hs⟩ : blockInvariants k c) • a from rfl, map_smul, Finsupp.smul_apply]
    simp [mul_assoc]
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- A homotopy from the extension of an endomorphism to a scalar gives one on the complex. -/
theorem exists_htpy_of_isNullHtpy_blockExtend (hc : HasIntervalFibres c) {a₀ : ℤ}
    {e : U.carrier →ₗ[k] U.carrier}
    (hl : ∀ s ∈ blockInvariants k c, ∀ u, e (lact U s u) = lact U s (e u)) {r : k}
    (hn : IsNullHtpy ((blockBimodule k c).tensor U) ((blockBimodule k c).tensor U) a₀ 0
      (blockExtend c e hl - r • LinearMap.id)) :
    ∃ h : U.carrier →ₗ[k] U.carrier,
      (∀ s ∈ blockInvariants k c, ∀ u, h (lact U s u) = lact U s (h u)) ∧
      (∀ i u, h (U.xr i u) = U.xr i (h u)) ∧
      (∀ p q u, u ∈ U.piece p q → h u ∈ U.piece (p + a₀) (q - 1)) ∧
      ∀ u, e u - r • u = U.d (h u) + h (U.d u) := by
  obtain ⟨H, hH, heq⟩ := hn
  let π : ((blockBimodule k c).tensor U).carrier →ₗ[k] U.carrier :=
    contractLeft U (blockCoordinateMul hc) (blockCoordinateMul_xr hc)
  have hπ : ∀ m u, π (tmul _ U m u) = lact U (blockCoordinateMul hc m) u := fun m u => rfl
  let one : U.carrier →ₗ[k] ((blockBimodule k c).tensor U).carrier :=
    tmulₗ (blockBimodule k c) U (ofBlock c (1 ⊗ₜ[blockInvariants k c] 1))
  have hcoord : ((blockBasis (k := k) hc).repr (1 : MvPolynomial (Fin n) k)
      ⟨0, mem_blockExponents.2 fun _ => Nat.zero_le _⟩).1 = 1 := by
    have h : (1 : MvPolynomial (Fin n) k) =
        blockBasis hc ⟨0, mem_blockExponents.2 fun _ => Nat.zero_le _⟩ := by
      rw [blockBasis_apply, monomialOf_zero]
    conv_lhs => rw [h, Module.Basis.repr_self, Finsupp.single_eq_same]
    rfl
  have hπ1 : ∀ u, π (one u) = u := fun u => by
    refine (hπ _ u).trans ?_
    rw [blockCoordinateMul_ofBlock, hcoord, one_mul, map_one, Module.End.one_apply]
  have hπd : ∀ t, π (((blockBimodule k c).tensor U).d t) = U.d (π t) := by
    intro t
    induction t using tensor_induction with
    | tmul m u =>
      rw [tensor_d_tmul, show (blockBimodule k c).d m = 0 from rfl, BimoduleComplex.zero_tmul,
        zero_add, sign_blockBimodule m, hπ, hπ,
        comp_lact U U U.d (fun j x => U.d_xl_apply j x)]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hπmem : ∀ p q t, t ∈ ((blockBimodule k c).tensor U).piece p q → π t ∈ U.piece p q := by
    intro p q t ht
    revert t
    refine tensor_piece_induction _ U (motive := fun t => π t ∈ U.piece p q) ?_ (by simp)
      (fun x y hx hy => by
        rw [map_add]
        exact add_mem hx hy)
      (fun s x hx => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ hx)
    intro p' q' m u hmm hu
    rcases eq_or_ne q' 0 with rfl | hq
    · change m ∈ (if (0 : ℤ) = 0 then subalgebraTensorPiece (blockInvariants k c) p' else ⊥)
        at hmm
      rw [if_pos rfl] at hmm
      induction hmm using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨d, f, g, hf, hg, rfl⟩ := hx
        have h0 := blockBasis_repr_mem hc hf ⟨0, mem_blockExponents.2 fun _ => Nat.zero_le _⟩
        simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, mul_zero, sub_zero]
          at h0
        have h2 := lact_mem_piece U (mul_mem_polyPiece k n _ _ _ _ h0 hg) hu
        rw [show p - p' + (d + (p' - d)) = p by ring, sub_zero] at h2
        exact h2
      | zero =>
        change π (tmul _ U (ofBlock c 0) u) ∈ _
        rw [map_zero, BimoduleComplex.zero_tmul, map_zero]
        exact zero_mem _
      | add x y _ _ hx hy =>
        change π (tmul _ U (ofBlock c x + ofBlock c y) u) ∈ _
        rw [BimoduleComplex.add_tmul, map_add]
        exact add_mem hx hy
      | smul s x _ hx =>
        change π (tmul _ U (s • ofBlock c x) u) ∈ _
        rw [BimoduleComplex.smul_tmul, map_smul]
        exact Submodule.smul_mem _ _ hx
    · change m ∈ (if q' = 0 then subalgebraTensorPiece (blockInvariants k c) p' else ⊥) at hmm
      rw [if_neg hq] at hmm
      obtain rfl : m = 0 := (Submodule.mem_bot k).1 hmm
      rw [BimoduleComplex.zero_tmul, map_zero]
      exact zero_mem _
  have hπr : ∀ i t, π (((blockBimodule k c).tensor U).xr i t) = U.xr i (π t) := by
    intro i t
    induction t using tensor_induction with
    | tmul m u =>
      rw [tensor_xr_tmul, hπ, hπ,
        comp_lact U U (U.xr i) (fun j x => (U.xl_xr_comm_apply j i x).symm)]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hπl : ∀ s ∈ blockInvariants k c, ∀ t,
      π (lact ((blockBimodule k c).tensor U) s t) = lact U s (π t) := by
    intro s hs t
    induction t using tensor_induction with
    | tmul m u =>
      rw [lact_tensor_tmul, hπ, hπ, blockCoordinateMul_lact hc hs, map_mul, Module.End.mul_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  have honel : ∀ s ∈ blockInvariants k c, ∀ u,
      one (lact U s u) = lact ((blockBimodule k c).tensor U) s (one u) := by
    intro s hs u
    change tmul _ U _ (lact U s u) = lact _ s (tmul _ U _ u)
    rw [lact_tensor_tmul, ← BimoduleComplex.ract_tmul,
      show lact (blockBimodule k c) s (ofBlock c (1 ⊗ₜ[blockInvariants k c] 1)) =
        ract (blockBimodule k c) s (ofBlock c (1 ⊗ₜ[blockInvariants k c] 1)) from
        lact_subalgebraOne _ hs]
  refine ⟨π ∘ₗ H ∘ₗ one, fun s hs u => ?_, fun i u => ?_, fun p q u hu => ?_, fun u => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [honel s hs, comp_lact _ _ H hH.xl, hπl s hs]
  · simp only [LinearMap.comp_apply]
    rw [show one (U.xr i u) = ((blockBimodule k c).tensor U).xr i (one u) from
      (tensor_xr_tmul _ U i _ u).symm, hH.xr, hπr]
  · have h1 : one u ∈ ((blockBimodule k c).tensor U).piece p q := by
      have := tmul_mem_piece _ U (subalgebraOne_mem_piece
        (isGradedSubalgebra_blockInvariants k c)) hu
      rw [zero_add, zero_add] at this
      exact this
    have h2 := hπmem _ _ _ (hH.mem _ _ _ h1)
    rw [show q + (0 - 1) = q - 1 by ring] at h2
    exact h2
  · have h := congrArg π (heq (one u))
    have he : π (blockExtend c e hl (one u)) = e u := by
      change π (blockExtend c e hl (tmul _ U _ u)) = e u
      rw [blockExtend_tmul, map_one, Module.End.one_apply]
      exact hπ1 _
    have hdone : ((blockBimodule k c).tensor U).d (one u) = one (U.d u) := by
      change ((blockBimodule k c).tensor U).d (tmul _ U _ u) = tmul _ U _ (U.d u)
      rw [tensor_d_tmul, show (blockBimodule k c).d _ = 0 from rfl, BimoduleComplex.zero_tmul,
        zero_add, sign_blockBimodule _]
    simpa [he, hπ1, hπd, hdone] using h

/-- **An endomorphism linear over `R^P` on the left is a scalar up to homotopy.** -/
theorem exists_htpy_smul_id_of_blockLinear (hc : HasIntervalFibres c) (hU : IsInvertible U)
    {e : U.carrier →ₗ[k] U.carrier}
    (hl : ∀ s ∈ blockInvariants k c, ∀ u, e (lact U s u) = lact U s (e u))
    (hr : ∀ i u, e (U.xr i u) = U.xr i (e u))
    (hm : ∀ p q u, u ∈ U.piece p q → e u ∈ U.piece p q) (hd : ∀ u, e (U.d u) = U.d (e u)) :
    ∃ (r : k) (h : U.carrier →ₗ[k] U.carrier),
      (∀ s ∈ blockInvariants k c, ∀ u, h (lact U s u) = lact U s (h u)) ∧
      (∀ i u, h (U.xr i u) = U.xr i (h u)) ∧
      (∀ p q u, u ∈ U.piece p q → h u ∈ U.piece p (q - 1)) ∧
      ∀ u, e u - r • u = U.d (h u) + h (U.d u) := by
  obtain ⟨r, hr⟩ := (isNullHtpy_blockBimodule_tensor hU (isChainMap_blockExtend (a₀ := 0) (c := c)
    hl hr (by simpa using hm) hd)).2 rfl
  exact ⟨r, by simpa using exists_htpy_of_isNullHtpy_blockExtend hc hl hr⟩

/-- **An endomorphism of negative degree linear over `R^P` on the left vanishes up to homotopy.** -/
theorem exists_htpy_zero_of_blockLinear (hc : HasIntervalFibres c) (hU : IsInvertible U) {a₀ : ℤ}
    (ha₀ : a₀ < 0) {e : U.carrier →ₗ[k] U.carrier}
    (hl : ∀ s ∈ blockInvariants k c, ∀ u, e (lact U s u) = lact U s (e u))
    (hr : ∀ i u, e (U.xr i u) = U.xr i (e u))
    (hm : ∀ p q u, u ∈ U.piece p q → e u ∈ U.piece (p + a₀) q) (hd : ∀ u, e (U.d u) = U.d (e u)) :
    ∃ h : U.carrier →ₗ[k] U.carrier,
      (∀ s ∈ blockInvariants k c, ∀ u, h (lact U s u) = lact U s (h u)) ∧
      (∀ i u, h (U.xr i u) = U.xr i (h u)) ∧
      (∀ p q u, u ∈ U.piece p q → h u ∈ U.piece (p + a₀) (q - 1)) ∧
      ∀ u, e u = U.d (h u) + h (U.d u) := by
  have h := (isNullHtpy_blockBimodule_tensor hU (isChainMap_blockExtend (c := c) hl hr hm hd)).1 ha₀
  simpa using exists_htpy_of_isNullHtpy_blockExtend hc hl (r := 0) (by simpa using h)

/-- **An endomorphism linear over `R^P` on the left that is idempotent up to homotopy and not
null-homotopic is homotopic to the identity.** -/
theorem exists_htpy_id_of_blockLinear (hc : HasIntervalFibres c) (hU : IsInvertible U)
    {e : U.carrier →ₗ[k] U.carrier}
    (hl : ∀ s ∈ blockInvariants k c, ∀ u, e (lact U s u) = lact U s (e u))
    (hr : ∀ i u, e (U.xr i u) = U.xr i (e u))
    (hm : ∀ p q u, u ∈ U.piece p q → e u ∈ U.piece p q) (hd : ∀ u, e (U.d u) = U.d (e u))
    (hidem : ∃ K : U.carrier →ₗ[k] U.carrier, ∀ u, e (e u) - e u = U.d (K u) + K (U.d u))
    (hne : ¬ ∃ h : U.carrier →ₗ[k] U.carrier, ∀ u, e u = U.d (h u) + h (U.d u)) :
    ∃ h : U.carrier →ₗ[k] U.carrier,
      (∀ s ∈ blockInvariants k c, ∀ u, h (lact U s u) = lact U s (h u)) ∧
      (∀ i u, h (U.xr i u) = U.xr i (h u)) ∧
      (∀ p q u, u ∈ U.piece p q → h u ∈ U.piece p (q - 1)) ∧
      ∀ u, e u - u = U.d (h u) + h (U.d u) := by
  obtain ⟨r, h, h1, h2, h3, h4⟩ := exists_htpy_smul_id_of_blockLinear hc hU hl hr hm hd
  by_cases hr1 : r = 1
  · exact ⟨h, h1, h2, h3, fun u => by rw [← h4, hr1, one_smul]⟩
  obtain ⟨K, hK⟩ := hidem
  refine absurd ⟨(1 - r)⁻¹ • (e ∘ₗ h - K), fun u => ?_⟩ hne
  have h5 := congrArg e (h4 u)
  rw [map_sub, map_smul, map_add, hd] at h5
  have h6 : (1 - r) • e u = U.d ((e ∘ₗ h - K) u) + (e ∘ₗ h - K) (U.d u) := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    rw [sub_add_sub_comm, ← h5, ← hK u, sub_smul, one_smul]
    abel
  simp only [LinearMap.smul_apply, map_smul, ← smul_add, ← h6]
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hr1)), one_smul]

end Soergel
