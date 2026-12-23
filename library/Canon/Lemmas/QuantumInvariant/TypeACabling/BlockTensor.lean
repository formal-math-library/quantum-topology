/-
Tensor products of matrices on bundles of tensor factors.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.CableOperator
import Canon.Lemmas.QuantumInvariant.TypeACabling.CableCommute

/-!
# Tensor products over the bundles

`QuantumInvariant.piKron X` is the tensor product of a finite family of matrices and
`QuantumInvariant.blockOp s hM` the monoid homomorphism that puts operators on the bundles of
`s a` factors.  The intertwiners of `QuantumInvariant.cableMat` compose to tensor products of
their composites, and the operator of a braid inside a bundle is the operator of the braid on
that bundle (`QuantumInvariant.skeinOp_shiftAlg`).
-/

namespace QuantumInvariant

open IsLinkValue SiteMatrix

variable {K : Type*} [Field K]

section PiKron

variable {n : ℕ} {α β γ : Fin n → Type*}

/-- The tensor product of a family of matrices. -/
def piKron (X : ∀ j, Matrix (α j) (β j) K) : Matrix (∀ j, α j) (∀ j, β j) K :=
  Matrix.of fun f g => ∏ j, X j (f j) (g j)

/-- Tensor products multiply factorwise. -/
theorem piKron_mul [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)] (X : ∀ j, Matrix (α j) (β j) K)
    (Y : ∀ j, Matrix (β j) (γ j) K) :
    piKron X * piKron Y = piKron fun j => X j * Y j := by
  ext f h
  simp only [Matrix.mul_apply, piKron, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The tensor product of diagonal matrices is diagonal. -/
theorem piKron_diagonal [∀ j, DecidableEq (α j)] (d : ∀ j, α j → K) :
    piKron (fun j => Matrix.diagonal (d j)) = Matrix.diagonal fun f => ∏ j, d j (f j) := by
  ext f g
  rw [piKron, Matrix.of_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.diagonal_apply_ne _ hj)

end PiKron

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (s : Fin n → ℕ) {M : ℕ}
  (hM : ∑ a, s a = M)

/-- The states of the factors are the families of states of the bundles. -/
def bundleSplit : (Fin M → ι) ≃ ∀ a, Fin (s a) → ι :=
  ((Braid.cableSlot s hM (Equiv.refl _)).symm.arrowCongr (Equiv.refl ι)).trans
    (Equiv.piCurry fun _ _ => ι)

omit [Fintype ι] [DecidableEq ι] in
/-- The states of a bundle, unfolded. -/
theorem bundleSplit_apply (f : Fin M → ι) (a : Fin n) (j : Fin (s a)) :
    bundleSplit s hM f a j = f (Braid.cableSlot s hM (Equiv.refl _) ⟨a, j⟩) :=
  rfl

/-- The operators on the bundles. -/
def blockOp : (∀ a, Matrix (Fin (s a) → ι) (Fin (s a) → ι) K) →*
    Matrix (Fin M → ι) (Fin M → ι) K where
  toFun X := (piKron X).submatrix (bundleSplit s hM) (bundleSplit s hM)
  map_one' := by
    rw [show (1 : ∀ a, Matrix (Fin (s a) → ι) (Fin (s a) → ι) K) =
      fun a => Matrix.diagonal fun _ => 1 from funext fun a => (Matrix.diagonal_one).symm,
      piKron_diagonal]
    simp
  map_mul' X Y := by
    rw [Matrix.submatrix_mul_equiv, piKron_mul]
    rfl

/-- The slots of a bundle. -/
def bundleSlot (a : Fin n) (j : Fin (s a)) : Fin M :=
  Braid.cableSlot s hM (Equiv.refl _) ⟨a, j⟩

/-- An operator on one bundle. -/
theorem blockOp_mulSingle (a : Fin n) (X : Matrix (Fin (s a) → ι) (Fin (s a) → ι) K) :
    blockOp s hM (Pi.mulSingle a X) = embedOp (bundleSlot s hM a) X := by
  ext f g
  show ∏ b, (Pi.mulSingle a X : ∀ b, Matrix (Fin (s b) → ι) (Fin (s b) → ι) K) b
    (bundleSplit s hM f b) (bundleSplit s hM g b) = _
  rw [embedOp_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Pi.mulSingle_eq_same]
  have hrest : ∀ b ∈ Finset.univ.erase a,
      (Pi.mulSingle a X : ∀ b, Matrix (Fin (s b) → ι) (Fin (s b) → ι) K) b
        (bundleSplit s hM f b) (bundleSplit s hM g b) =
      if bundleSplit s hM f b = bundleSplit s hM g b then 1 else 0 := fun b hb => by
    rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hb), Matrix.one_apply]
  rw [Finset.prod_congr rfl hrest, Finset.prod_boole]
  by_cases h : ∀ j, (∀ i, bundleSlot s hM a i ≠ j) → f j = g j
  · rw [if_pos h, if_pos, mul_one]
    · rfl
    · exact fun b hb => funext fun j => h _ fun i e => Finset.ne_of_mem_erase hb
        (congrArg Sigma.fst ((Braid.cableSlot s hM (Equiv.refl _)).injective e)).symm
  · rw [if_neg h, if_neg, mul_zero]
    refine fun hb => h fun j hj => ?_
    obtain ⟨⟨b, i⟩, rfl⟩ := (Braid.cableSlot s hM (Equiv.refl _)).surjective j
    have hba : b ≠ a := fun e => by
      subst e
      exact hj i rfl
    exact congrFun (hb b (Finset.mem_erase.2 ⟨hba, Finset.mem_univ b⟩)) i

omit [Fintype ι] [DecidableEq ι] in
/-- A tensor power splits over the bundles. -/
theorem powOp_eq_blockOp (G : Matrix ι ι K) :
    (powOp G : Matrix (Fin M → ι) (Fin M → ι) K) =
      (piKron fun a => (powOp G : Matrix (Fin (s a) → ι) (Fin (s a) → ι) K)).submatrix
        (bundleSplit s hM) (bundleSplit s hM) := by
  ext f g
  simp only [powOp, piKron, Matrix.submatrix_apply, Matrix.of_apply, bundleSplit_apply]
  rw [← Fintype.prod_sigma (f := fun x : Σ a, Fin (s a) =>
    G (f (Braid.cableSlot s hM (Equiv.refl _) x)) (g (Braid.cableSlot s hM (Equiv.refl _) x)))]
  exact (Fintype.prod_equiv (Braid.cableSlot s hM (Equiv.refl _)) _ _ fun _ => rfl).symm

section Cable

variable {L σ : Type*} [Inhabited ι] (m : L → ℕ) (κ : Fin n → L)

omit [Fintype ι] [DecidableEq ι] in
/-- The tensor product of the intertwiners on the bundles. -/
theorem cableMat_eq_piKron (hM : ∑ a, m (κ a) = M) (A : ∀ ℓ, Matrix (Fin (m ℓ) → ι) σ K) :
    cableMat m A M κ = (piKron fun a => A (κ a)).submatrix
      (bundleSplit (fun a => m (κ a)) hM) id := by
  ext f g
  simp only [cableMat, piKron, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  refine Finset.prod_congr rfl fun a _ => congrArg (fun v => A (κ a) v (g a)) (funext fun j => ?_)
  rw [bundleSplit_apply]
  have hval : (Braid.cableSlot (fun a => m (κ a)) hM (Equiv.refl _) ⟨a, j⟩ : ℕ) =
      bundleOffset m κ a + j := by
    have h := val_cableSlot m κ hM (Equiv.refl _) ⟨a, j⟩
    simpa using h
  rw [natExt, dif_pos (hval ▸ Fin.isLt _)]
  exact congrArg f (Fin.ext hval.symm)

omit [DecidableEq ι] in
/-- The composite of the projections and the inclusions. -/
theorem cableMat_transpose_mul_cableMat (hM : ∑ a, m (κ a) = M)
    (A : ∀ ℓ, Matrix (Fin (m ℓ) → ι) σ K) (B : ∀ ℓ, Matrix σ (Fin (m ℓ) → ι) K) :
    (cableMat m (fun ℓ => (B ℓ).transpose) M κ).transpose * cableMat m A M κ =
      piKron fun a => B (κ a) * A (κ a) := by
  classical
  rw [cableMat_eq_piKron m κ hM, cableMat_eq_piKron m κ hM, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, ← piKron_mul]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The composite of the inclusions and the projections. -/
theorem cableMat_mul_cableMat_transpose [Fintype σ] (hM : ∑ a, m (κ a) = M)
    (A : ∀ ℓ, Matrix (Fin (m ℓ) → ι) σ K) (B : ∀ ℓ, Matrix σ (Fin (m ℓ) → ι) K) :
    cableMat m A M κ * (cableMat m (fun ℓ => (B ℓ).transpose) M κ).transpose =
      (piKron fun a => A (κ a) * B (κ a)).submatrix (bundleSplit (fun a => m (κ a)) hM)
        (bundleSplit (fun a => m (κ a)) hM) := by
  classical
  rw [cableMat_eq_piKron m κ hM, cableMat_eq_piKron m κ hM, Matrix.transpose_submatrix,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, ← piKron_mul]
  rfl

/-- A tensor power that the intertwiners exchange with a matrix is exchanged with its tensor
power. -/
theorem powOp_mul_cableMat [Fintype σ] [DecidableEq σ] (hM : ∑ a, m (κ a) = M)
    (A : ∀ ℓ, Matrix (Fin (m ℓ) → ι) σ K) {G : Matrix ι ι K} {G' : Matrix σ σ K}
    (hA : ∀ ℓ, (powOp G : Matrix (Fin (m ℓ) → ι) (Fin (m ℓ) → ι) K) * A ℓ = A ℓ * G') :
    (powOp G : Matrix (Fin M → ι) (Fin M → ι) K) * cableMat m A M κ =
      cableMat m A M κ * (powOp G' : Matrix (Fin n → σ) (Fin n → σ) K) := by
  rw [cableMat_eq_piKron m κ hM, powOp_eq_blockOp (fun a => m (κ a)) hM]
  refine ((Matrix.submatrix_mul_equiv _ _ _ _ _).trans ?_).trans
    (Matrix.submatrix_mul (piKron fun a => A (κ a)) (piKron fun _ : Fin n => G') _ id id
      Function.bijective_id)
  rw [piKron_mul, piKron_mul]
  exact congrArg (fun X => (piKron X).submatrix (bundleSplit (fun a => m (κ a)) hM) id)
    (funext fun a => hA (κ a))

end Cable

variable (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det)
  (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
    siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)

/-- The operator of a braid inside some of the strands. -/
theorem braidOp_shiftHom {k o : ℕ} (h : o + k ≤ M) (φ : Fin k → Fin M)
    (hφ : ∀ i, (φ i).val = o + i.val) (β : Braid.BraidGroup k) :
    (braidOp c hc hybe M (Braid.BraidGroup.shiftHom o h β)).unop =
      embedOp φ (braidOp c hc hybe k β).unop := by
  have hinj : Function.Injective φ := fun i l e => Fin.ext (by
    have h1 := congrArg Fin.val e
    rw [hφ, hφ] at h1
    omega)
  induction β using Braid.BraidGroup.induction_σ with
  | one => simp [embedOp_one]
  | gen i =>
    rw [Braid.BraidGroup.shiftHom_σ, braidOp_σ, braidOp_σ, MulOpposite.unop_op,
      MulOpposite.unop_op, siteOp_eq_pair, siteOp_eq_pair, embedOp_pair hinj]
    congr 1 <;> exact Fin.ext (by simp [hφ, fstSlot, sndSlot]; try omega)
  | mul a b ha hb =>
    simp only [map_mul, MulOpposite.unop_mul, ha, hb, embedOp_mul hinj]
  | inv a ha =>
    refine left_inv_eq_right_inv (a := embedOp φ (braidOp c hc hybe k a).unop) ?_ ?_
    · rw [← ha, ← MulOpposite.unop_mul, ← map_mul, map_inv, mul_inv_cancel, map_one,
        MulOpposite.unop_one]
    · rw [← embedOp_mul hinj, ← MulOpposite.unop_mul, ← map_mul, inv_mul_cancel, map_one,
        MulOpposite.unop_one, embedOp_one]

variable {x r : Kˣ} (hquad : (x : K)⁻¹ • c - (x : K) • c⁻¹ = ((r : K) - (r : K)⁻¹) • 1)

/-- **The operator of an element inside a bundle** is its operator on that bundle. -/
theorem skeinOp_shiftAlg (a : Fin n)
    (h : Braid.cableOffset s (Equiv.refl _) a + s a ≤ M)
    (u : Homfly.SkeinAlgebra K (x : K)⁻¹ ((r : K) - (r : K)⁻¹) (s a)) :
    (skeinOp c hc hybe hquad M (Homfly.SkeinAlgebra.shiftAlg _ _ _ h u)).unop =
      blockOp s hM (Pi.mulSingle a (skeinOp c hc hybe hquad (s a) u).unop) := by
  rw [blockOp_mulSingle]
  let E : Matrix (Fin (s a) → ι) (Fin (s a) → ι) K →ₗ[K] Matrix (Fin M → ι) (Fin M → ι) K :=
    { toFun := embedOp (bundleSlot s hM a)
      map_add' := fun X Y => by
        ext f g
        simp only [embedOp_apply, Matrix.add_apply]
        split_ifs <;> simp
      map_smul' := fun r X => by
        ext f g
        simp only [embedOp_apply, Matrix.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  let U : ∀ l, (Matrix (Fin l → ι) (Fin l → ι) K)ᵐᵒᵖ →ₗ[K] Matrix (Fin l → ι) (Fin l → ι) K :=
    fun _ => (MulOpposite.opLinearEquiv K).symm.toLinearMap
  have e : (U M).comp ((skeinOp c hc hybe hquad M).toLinearMap.comp
      (Homfly.SkeinAlgebra.shiftAlg _ _ _ h).toLinearMap) =
      E.comp ((U (s a)).comp (skeinOp c hc hybe hquad (s a)).toLinearMap) :=
    skein_linearMap_ext fun β => by
      show (skeinOp c hc hybe hquad M _).unop = embedOp _ (skeinOp c hc hybe hquad (s a) _).unop
      rw [AlgHom.toLinearMap_apply, Homfly.SkeinAlgebra.shiftAlg_ofBraid, skeinOp_ofBraid,
        skeinOp_ofBraid]
      exact braidOp_shiftHom c hc hybe h _ (fun i => Braid.cableSlot_val hM _ a i) β
  exact LinearMap.congr_fun e u

end QuantumInvariant
