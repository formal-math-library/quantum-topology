import Canon.Lemmas.Soergel.BlockBimodule.Cyclic
import Canon.Lemmas.Soergel.BlockBimodule.FactorsThrough
import Canon.Lemmas.Soergel.Bridge
import Canon.Lemmas.Soergel.SymmetricBalanced
import Canon.Lemmas.Soergel.Symmetrizer.Interchange

/-!
# `B_P ⊗ B_i` splits into two shifts of `B_P`

For a crossing inside a block, `B_P ⊗ B_i` is `R ⊗_{R^P} R ⊗_{R^s} R` with `R = R^s ⊕ x_i R^s`
in the middle, so its identity is a combination of composites through `B_P`
(`Soergel.factorsThrough_blockBimodule_tensor_soergel`).
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type*}

/-- The map `Y ⊗ B_i → Y` that sends `y ⊗ (f ⊗ g)` to `E (y f) g`, for a map `E` that commutes
with the right action of the invariant polynomials. -/
def rightOut (Y : BimoduleComplex k n) (i : Fin (n - 1)) (E : Y.carrier →ₗ[k] Y.carrier) :
    Y.carrier →ₗ[k] (soergel k n i).carrier →ₗ[k] Y.carrier :=
  LinearMap.mk₂ k (fun y t =>
      ract Y (kappaZero k n i ((ofTensor i).symm t)) (E y) +
        ract Y (kappaOne k n i ((ofTensor i).symm t)) (E (Y.xr (lo n i) y)))
    (fun y z t => by simp only [map_add]; abel)
    (fun c y t => by simp only [map_smul, smul_add])
    (fun y t u => by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c y t => by simp only [map_smul, LinearMap.smul_apply, smul_add])

variable {Y : BimoduleComplex k n} {i : Fin (n - 1)} {E : Y.carrier →ₗ[k] Y.carrier}

/-- The value of the map on a pure tensor of `B_i`. -/
theorem rightOut_tmul
    (hE : ∀ f ∈ invariants k n i, ∀ y, E (ract Y f y) = ract Y f (E y))
    (y : Y.carrier) (f g : MvPolynomial (Fin n) k) :
    rightOut Y i E y (ofTensor i (f ⊗ₜ[invariants k n i] g)) = ract Y g (E (ract Y f y)) := by
  have h0 : f - X (lo n i) * demazure (lo n i) (hi n i) f ∈ invariants k n i := by
    rw [mem_invariants, swapVar]
    rw [mul_comm]
    exact rename_swap_sub_demazure_mul_X (lo_ne_hi n i) f
  have h1 : demazure (lo n i) (hi n i) f ∈ invariants k n i := by
    rw [mem_invariants, swapVar]
    exact rename_swap_demazure (lo_ne_hi n i) f
  have hf : ract Y f y = ract Y (f - X (lo n i) * demazure (lo n i) (hi n i) f) y +
      ract Y (demazure (lo n i) (hi n i) f) (Y.xr (lo n i) y) := by
    conv_lhs => rw [← sub_add_cancel f (X (lo n i) * demazure (lo n i) (hi n i) f)]
    rw [map_add, LinearMap.add_apply, mul_comm (X (lo n i)), ract_mul_X]
  rw [hf, map_add, hE _ h0, hE _ h1, map_add]
  simp only [rightOut, LinearMap.mk₂_apply, LinearEquiv.symm_apply_apply, kappaZero_tmul,
    kappaOne_tmul]
  rw [mul_comm (f - _) g, mul_comm (demazure _ _ f) g, map_mul, map_mul, Module.End.mul_apply,
    Module.End.mul_apply]

/-- The map is balanced for the variables. -/
theorem rightOut_balanced
    (hE : ∀ f ∈ invariants k n i, ∀ y, E (ract Y f y) = ract Y f (E y))
    (p : Fin n) (y : Y.carrier) (t : (soergel k n i).carrier) :
    rightOut Y i E (Y.xr p y) t = rightOut Y i E y ((soergel k n i).xl p t) := by
  obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [soergel_xl_ofTensor, Algebra.TensorProduct.tmul_mul_tmul, one_mul, rightOut_tmul hE,
      rightOut_tmul hE, mul_comm, ract_mul_X]
  | add a b ha hb => simp only [map_add, ha, hb]

variable (Y i E) in
/-- The map `Y ⊗ B_i → Y` of tensor products. -/
def rightOutMap (hE : ∀ f ∈ invariants k n i, ∀ y, E (ract Y f y) = ract Y f (E y)) :
    (Y.tensor (soergel k n i)).carrier →ₗ[k] Y.carrier :=
  tensorLift Y (soergel k n i) (rightOut Y i E) (rightOut_balanced hE)

/-- The value of the map of tensor products on a pure tensor. -/
theorem rightOutMap_tmul (hE : ∀ f ∈ invariants k n i, ∀ y, E (ract Y f y) = ract Y f (E y))
    (y : Y.carrier) (f g : MvPolynomial (Fin n) k) :
    rightOutMap Y i E hE
        (BimoduleComplex.tmul Y (soergel k n i) y (ofTensor i (f ⊗ₜ[invariants k n i] g))) =
      ract Y g (E (ract Y f y)) :=
  rightOut_tmul hE y f g

/-- The map of tensor products is a bimodule map, one degree higher than `E`. -/
theorem isBimodHom_rightOutMap (hE : ∀ f ∈ invariants k n i, ∀ y, E (ract Y f y) = ract Y f (E y))
    {e : ℤ} (hxl : ∀ p y, E (Y.xl p y) = Y.xl p (E y))
    (hmem : ∀ a b y, y ∈ Y.piece a b → E y ∈ Y.piece (a + e) b) :
    IsBimodHom (Y.tensor (soergel k n i)) Y (e + 1) 0 (rightOutMap Y i E hE) := by
  refine ⟨fun p u => ?_, fun p u => ?_, fun a b u hu => ?_⟩
  · induction u using tensor_induction with
    | tmul y t =>
      obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f g =>
        simp only [rightOutMap, tensor_xl_tmul, tensorLift_tmul, rightOut_tmul hE]
        rw [comp_ract Y Y (Y.xl p) (fun q x => Y.xl_xr_comm_apply p q x), ← hxl,
          comp_ract Y Y (Y.xl p) (fun q x => Y.xl_xr_comm_apply p q x)]
      | add a b ha hb =>
        simp only [map_add, BimoduleComplex.tmul_add] at ha hb ⊢
        rw [ha, hb]
    | add x z hx hz => simp only [map_add, hx, hz]
  · induction u using tensor_induction with
    | tmul y t =>
      obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f g =>
        simp only [rightOutMap, tensor_xr_tmul, tensorLift_tmul, soergel_xr_ofTensor,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, rightOut_tmul hE]
        rw [mul_comm, ract_mul_X, comp_ract Y Y (Y.xr p) (fun q x => Y.xr_comm_apply p q x)]
      | add a b ha hb =>
        simp only [map_add, BimoduleComplex.tmul_add] at ha hb ⊢
        rw [ha, hb]
    | add x z hx hz => simp only [map_add, hx, hz]
  · refine tensor_piece_induction Y (soergel k n i) (motive := fun u => rightOutMap Y i E hE u ∈
      Y.piece (a + (e + 1)) (b + 0)) ?_ ?_ ?_ ?_ u hu
    · intro p q y t hy ht
      obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
      change ofTensor i t ∈ (if b - q = 0 then soergelPiece k n i (a - p + 1) else ⊥) at ht
      by_cases hb : b - q = 0
      · rw [if_pos hb] at ht
        obtain rfl : q = b := by omega
        change t ∈ soergelPiece k n i (a - p + 1) at ht
        induction ht using Submodule.span_induction with
        | mem t ht =>
          obtain ⟨d, f, g, hf, hg, rfl⟩ := ht
          simp only [rightOutMap, tensorLift_tmul, rightOut_tmul hE, add_zero]
          have := ract_mem_piece Y hg (hmem _ _ _ (ract_mem_piece Y hf hy))
          rwa [show p + d + e + (a - p + 1 - d) = a + (e + 1) by ring] at this
        | zero => simp
        | add x z _ _ hx hz => simp only [map_add, BimoduleComplex.tmul_add]; exact add_mem hx hz
        | smul c x _ hx =>
          simp only [map_smul, BimoduleComplex.tmul_smul]
          exact Submodule.smul_mem _ c hx
      · rw [if_neg hb] at ht
        have h0 : t = 0 := (ofTensor i).map_eq_zero_iff.1 ((Submodule.mem_bot k).1 ht)
        subst h0
        simp
    · simp
    · intro x z hx hz
      rw [map_add]
      exact add_mem hx hz
    · intro c x hx
      rw [map_smul]
      exact Submodule.smul_mem _ c hx

variable {c : Fin n → ι}

/-- An element of `R ⊗_{R^P} R`, as an element of the bimodule. -/
def ofBlock (c : Fin n → ι) : BlockRing k c ≃ₗ[k] (blockBimodule k c).carrier :=
  ofSubalgebraTensor (isGradedSubalgebra_blockInvariants k c)

/-- Right multiplication by a polynomial on `R ⊗_{R^P} R`. -/
theorem ract_ofBlock (f a b : MvPolynomial (Fin n) k) :
    ract (blockBimodule k c) f (ofBlock c (a ⊗ₜ[blockInvariants k c] b)) =
      ofBlock c (a ⊗ₜ[blockInvariants k c] (f * b)) :=
  (ract_ofSubalgebraTensor _ f _).trans (congrArg _
    ((Algebra.TensorProduct.tmul_mul_tmul 1 a f b).trans (by rw [one_mul])))

/-- Left multiplication by a variable on `R ⊗_{R^P} R`. -/
theorem xl_ofBlock (p : Fin n) (a b : MvPolynomial (Fin n) k) :
    (blockBimodule k c).xl p (ofBlock c (a ⊗ₜ[blockInvariants k c] b)) =
      ofBlock c ((X p * a) ⊗ₜ[blockInvariants k c] b) :=
  (subalgebraTensor_xl _ p _).trans (congrArg _
    ((Algebra.TensorProduct.tmul_mul_tmul (X p) a 1 b).trans (by rw [one_mul])))

/-- The divided difference on the right factor, on the ring `R ⊗_{R^P} R`. -/
def rightDemazureRing (h : c (lo n i) = c (hi n i)) : BlockRing k c →ₗ[k] BlockRing k c :=
  (TensorProduct.map
    (LinearMap.id : MvPolynomial (Fin n) k →ₗ[blockInvariants k c] MvPolynomial (Fin n) k)
    (demazureOver (blockInvariants k c) (lo_ne_hi n i) fun _ hs => hs _ _ h)).restrictScalars k

/-- The divided difference on the right factor of `R ⊗_{R^P} R`. -/
def rightDemazure (h : c (lo n i) = c (hi n i)) :
    (blockBimodule k c).carrier →ₗ[k] (blockBimodule k c).carrier :=
  (ofBlock c).toLinearMap ∘ₗ rightDemazureRing h ∘ₗ (ofBlock c).symm.toLinearMap

/-- The value of the divided difference on the right factor. -/
theorem rightDemazure_tmul (h : c (lo n i) = c (hi n i)) (f g : MvPolynomial (Fin n) k) :
    rightDemazure h (ofBlock c (f ⊗ₜ[blockInvariants k c] g)) =
      ofBlock c (f ⊗ₜ[blockInvariants k c] demazure (lo n i) (hi n i) g) := rfl

/-- The divided difference on the right factor commutes with the invariant polynomials acting on
the right. -/
theorem rightDemazure_ract (h : c (lo n i) = c (hi n i)) :
    ∀ f ∈ invariants k n i, ∀ y, rightDemazure h (ract (blockBimodule k c) f y) =
      ract (blockBimodule k c) f (rightDemazure h y) := by
  intro f hf y
  rw [mem_invariants, swapVar] at hf
  obtain ⟨y, rfl⟩ := (ofBlock c).surjective y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [rightDemazure_tmul, ract_ofBlock, ract_ofBlock, rightDemazure_tmul,
      demazure_invariant_mul (lo_ne_hi n i) hf]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The divided difference on the right factor commutes with the left multiplications. -/
theorem rightDemazure_xl (h : c (lo n i) = c (hi n i)) (p : Fin n)
    (y : (blockBimodule k c).carrier) :
    rightDemazure h ((blockBimodule k c).xl p y) =
      (blockBimodule k c).xl p (rightDemazure h y) := by
  obtain ⟨y, rfl⟩ := (ofBlock c).surjective y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [rightDemazure_tmul, xl_ofBlock, xl_ofBlock, rightDemazure_tmul]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The divided difference on the right factor lowers the internal degree by two. -/
theorem rightDemazure_mem (h : c (lo n i) = c (hi n i)) (a b : ℤ)
    (y : (blockBimodule k c).carrier) (hy : y ∈ (blockBimodule k c).piece a b) :
    rightDemazure h y ∈ (blockBimodule k c).piece (a + -2) b := by
  obtain ⟨y, rfl⟩ := (ofBlock c).surjective y
  change y ∈ (if b = 0 then subalgebraTensorPiece (blockInvariants k c) a else ⊥) at hy
  by_cases hb : b = 0
  · subst hb
    rw [if_pos rfl] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, f, g, hf, hg, rfl⟩ := hy
      rw [rightDemazure_tmul]
      have hg' : demazure (lo n i) (hi n i) g ∈ polyPiece k n (a + -2 - p) := by
        have := Crossing.demazure_mem_polyPiece k n (lo_ne_hi n i) hg
        rwa [show a - p - 2 = a + -2 - p by ring] at this
      have h' : f ⊗ₜ[blockInvariants k c] demazure (lo n i) (hi n i) g ∈
          subalgebraTensorPiece (blockInvariants k c) (a + -2) :=
        Submodule.subset_span ⟨p, f, _, hf, hg', rfl⟩
      exact h' 
    | zero => simp
    | add x z _ _ hx hz => rw [map_add, map_add]; exact add_mem hx hz
    | smul r x _ hx => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r hx
  · rw [if_neg hb] at hy
    rw [(Submodule.mem_bot k).1 hy]
    simp

/-- For a crossing inside a block, `R ⊗_{R^P} R ⊗ B_i` factors through `R ⊗_{R^P} R`. -/
theorem factorsThrough_blockBimodule_tensor_soergel (h : c (lo n i) = c (hi n i)) :
    FactorsThrough ((blockBimodule k c).tensor (soergel k n i)) (blockBimodule k c) := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : (blockBimodule k c).carrier,
      e₀ = subalgebraOne (isGradedSubalgebra_blockInvariants k c) := ⟨_, rfl⟩
  have he₀m : e₀ ∈ (blockBimodule k c).piece 0 0 :=
    he₀ ▸ subalgebraOne_mem_piece (isGradedSubalgebra_blockInvariants k c)
  have hdB : ∀ y : (blockBimodule k c).carrier, (blockBimodule k c).d y = 0 := fun _ => rfl
  have hd : ∀ u, ((blockBimodule k c).tensor (soergel k n i)).d u = 0 := fun u => by
    induction u using tensor_induction with
    | tmul y t =>
      rw [tensor_d_tmul, hdB, BimoduleComplex.zero_tmul, soergel_d_apply,
        BimoduleComplex.tmul_zero, add_zero]
    | add x z hx hz => rw [map_add, hx, hz, add_zero]
  have hid : ∀ f ∈ invariants k n i, ∀ y,
      (LinearMap.id : (blockBimodule k c).carrier →ₗ[k] (blockBimodule k c).carrier)
          (ract (blockBimodule k c) f y) =
        ract (blockBimodule k c) f
          ((LinearMap.id : (blockBimodule k c).carrier →ₗ[k] (blockBimodule k c).carrier) y) :=
    fun _ _ _ => rfl
  have hπ : IsChainMap ((blockBimodule k c).tensor (soergel k n i)) (blockBimodule k c) 1 0
      (rightOutMap (blockBimodule k c) i LinearMap.id hid) :=
    IsChainMap.of_comm ((isBimodHom_rightOutMap hid (e := 0) (fun _ _ => rfl)
      (fun a b y hy => by simpa using hy)).congr_deg (zero_add 1) rfl) fun u => by
      rw [hd, map_zero, hdB]
  have hρ : IsChainMap ((blockBimodule k c).tensor (soergel k n i)) (blockBimodule k c) (-1) 0
      (rightOutMap (blockBimodule k c) i (rightDemazure h) (rightDemazure_ract h)) :=
    IsChainMap.of_comm ((isBimodHom_rightOutMap (rightDemazure_ract h) (e := -2)
      (rightDemazure_xl h) (rightDemazure_mem h)).congr_deg (by norm_num) rfl) fun u => by
      rw [hd, map_zero, hdB]
  have hcentral : ∀ t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k,
      ∀ s ∈ blockInvariants k c,
      lact ((blockBimodule k c).tensor (soergel k n i)) s
          (BimoduleComplex.tmul _ _ e₀ (ofTensor i t)) =
        ract ((blockBimodule k c).tensor (soergel k n i)) s
          (BimoduleComplex.tmul _ _ e₀ (ofTensor i t)) := by
    intro t s hs
    have hs' : s ∈ invariants k n i := by
      rw [mem_invariants, swapVar]
      exact hs _ _ h
    have h1 : lact (blockBimodule k c) s e₀ = ract (blockBimodule k c) s e₀ :=
      he₀ ▸ lact_subalgebraOne (isGradedSubalgebra_blockInvariants k c) hs
    rw [lact_tensor_tmul, h1, ract_tmul, ract_tensor_tmul, lact_soergel, ract_soergel,
      tmul_one_eq_one_tmul k n i s hs']
  have hδ : ∀ (d : ℤ) (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k),
      ofTensor i t ∈ (soergel k n i).piece d 0 →
      ∃ δ : (blockBimodule k c).carrier →ₗ[k]
          ((blockBimodule k c).tensor (soergel k n i)).carrier,
        IsChainMap (blockBimodule k c) ((blockBimodule k c).tensor (soergel k n i)) d 0 δ ∧
        ∀ u v, δ (ofBlock c (u ⊗ₜ[blockInvariants k c] v)) =
          BimoduleComplex.tmul (blockBimodule k c) (soergel k n i)
            (lact (blockBimodule k c) u e₀)
            (ofTensor i ((1 ⊗ₜ[invariants k n i] v) * t)) := fun d t ht =>
    ⟨subalgebraLift _ _ (hcentral t), isChainMap_subalgebraLift _
      (by simpa using tmul_mem_piece _ (soergel k n i) he₀m ht) (hd _), fun u v => by
      refine (subalgebraLift_tmul u v).trans ?_
      rw [ract_tensor_tmul, lact_tensor_tmul, ract_soergel]⟩
  obtain ⟨Cx, hCx⟩ : ∃ Cx : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k,
      Cx = X (lo n i) ⊗ₜ[invariants k n i] 1 - 1 ⊗ₜ[invariants k n i] X (lo n i) := ⟨_, rfl⟩
  have h2m : ofTensor i Cx ∈ (soergel k n i).piece 1 0 := by
    subst hCx
    rw [map_sub]
    refine sub_mem (ofTensor_X_lo_mem_piece i) ?_
    have := ofTensor_one_tmul_mem_piece i (d := 2) (g := (X (lo n i) : MvPolynomial (Fin n) k))
      (by simpa using X_mul_mem_polyPiece k n (lo n i) 0 1 (one_mem_polyPiece k n))
    simpa using this
  obtain ⟨δ₁, hδ₁, hδ₁v⟩ := hδ (-1) _ (ofTensor_one_mem_piece i)
  obtain ⟨δ₂, hδ₂, hδ₂v⟩ := hδ 1 _ h2m
  have key : δ₁ ∘ₗ rightOutMap (blockBimodule k c) i LinearMap.id hid +
      δ₂ ∘ₗ rightOutMap (blockBimodule k c) i (rightDemazure h) (rightDemazure_ract h) =
      LinearMap.id := by
    refine tensor_ext (blockBimodule k c) (soergel k n i) fun y t => ?_
    obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
    obtain ⟨y, rfl⟩ := (ofBlock c).surjective y
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, BimoduleComplex.tmul_add, ha, hb]
    | tmul f g =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, BimoduleComplex.add_tmul, ha, hb]
      | tmul a b =>
        rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, rightOutMap_tmul,
          rightOutMap_tmul, LinearMap.id_apply, LinearMap.id_apply, ract_ofBlock,
          rightDemazure_tmul, ract_ofBlock, ract_ofBlock, hδ₁v, hδ₂v]
        have he : ofBlock c (a ⊗ₜ[blockInvariants k c] b) =
            ract (blockBimodule k c) b (lact (blockBimodule k c) a e₀) :=
          he₀ ▸ ofSubalgebraTensor_tmul _ a b
        rw [he, ract_tmul, lact_soergel, ← BimoduleComplex.tmul_add, ← map_add]
        congr 2
        rw [hCx]
        conv_rhs => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          eq_one_tmul_kappaZero_add k n i ((b * f) ⊗ₜ[invariants k n i] g),
          kappaZero_tmul, kappaOne_tmul]
        simp only [mul_one, one_mul, mul_sub, sub_mul,
          Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sub]
        ring_nf
  have hsum := add_mem
    (comp_mem_factoredMaps (M := (blockBimodule k c).tensor (soergel k n i))
      (N := blockBimodule k c) (add_neg_cancel (1 : ℤ)) hπ hδ₁)
    (comp_mem_factoredMaps (M := (blockBimodule k c).tensor (soergel k n i))
      (N := blockBimodule k c) (neg_add_cancel (1 : ℤ)) hρ hδ₂)
  rwa [key] at hsum

end Soergel
