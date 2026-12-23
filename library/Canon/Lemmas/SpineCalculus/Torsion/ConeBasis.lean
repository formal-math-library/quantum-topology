/-
Bases of homology under chain maps with acyclic cone.
-/
import Canon.Lemmas.SpineCalculus.Torsion.QuasiIso
import Canon.Lemmas.Torsion.Bridge
import Canon.Lemmas.Torsion.Laplacian

/-!
# Chain maps with acyclic cone

A chain map of complexes of matrices over a field whose cone has non-zero torsion is injective on
the homology (`exists_mulVec_eq_of_matTorsion_coneMat_ne_zero`) and carries each basis of the
homology to a basis (`exists_homology_basis_of_matTorsion_coneMat_ne_zero`).
-/

open Matrix CategoryTheory

namespace SpineCalculus.Torsion

open _root_.Torsion (matrixComplex matrixComplex_d_apply homologyπ_eq_zero_iff homologyπ_surjective
  homologyπ_cyclesMap_apply iCycles_cyclesMap_apply d_iCycles_apply exists_cycle_zero)

variable {F : Type} [Field F] {ι ι' : ℕ → Type} [∀ n, Fintype (ι n)]
  [∀ n, Fintype (ι' n)]
  {M : ∀ n, Matrix (ι n) (ι (n + 1)) F} {hM : ∀ n, M n * M (n + 1) = 0}
  {M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F} {hM' : ∀ n, M' n * M' (n + 1) = 0}
  {f : ∀ n, Matrix (ι' n) (ι n) F} {m : ℕ}

/-- Exactness of the cone, one degree up: a vector killed by the first matrix comes from the
second. -/
theorem exists_coneMat_mulVec_of_matTorsion_ne_zero (hf : ∀ n, M' n * f (n + 1) = f n * M n)
    (hM : ∀ n, M n * M (n + 1) = 0) (hM' : ∀ n, M' n * M' (n + 1) = 0)
    (hne : matTorsion (coneMat M' M f) ≠ 0) (hι : ∀ i, m < i → IsEmpty (ι i))
    (hι' : ∀ i, m < i → IsEmpty (ι' i)) (i : ℕ) (x : ι' (i + 1) → F) (y : ι i → F)
    (hx : M' i *ᵥ x + (-1 : F) ^ i • (f i *ᵥ y) = 0) (hy : shiftMat M i *ᵥ y = 0) :
    ∃ w z, x = M' (i + 1) *ᵥ w + (-1 : F) ^ (i + 1) • (f (i + 1) *ᵥ z) ∧ y = M i *ᵥ z := by
  have hac := (matTorsion_ne_zero_iff (coneMat_mul_eq_zero M' M f hM' hM hf)
    (isEmpty_sum_shiftIdx hι' hι)).1 hne
  obtain ⟨v, hv⟩ := _root_.Torsion.exists_mulVec_succ_eq_of_acyclic _ _ hac i (Sum.elim x y) (by
    rw [coneMat_mulVec_sumElim, hx, hy]
    funext p
    rcases p with p | p <;> rfl)
  rw [← Sum.elim_comp_inl_inr v, coneMat_mulVec_sumElim] at hv
  exact ⟨_, _, (congrArg (· ∘ Sum.inl) hv).symm, (congrArg (· ∘ Sum.inr) hv).symm⟩

/-- A chain map with acyclic cone is injective on the homology in positive degrees. -/
theorem exists_mulVec_eq_of_matTorsion_coneMat_ne_zero (hf : ∀ n, M' n * f (n + 1) = f n * M n)
    (hM : ∀ n, M n * M (n + 1) = 0) (hM' : ∀ n, M' n * M' (n + 1) = 0)
    (hne : matTorsion (coneMat M' M f) ≠ 0) (hι : ∀ i, m < i → IsEmpty (ι i))
    (hι' : ∀ i, m < i → IsEmpty (ι' i)) (i : ℕ) (x : ι (i + 1) → F) (hx : M i *ᵥ x = 0)
    (w : ι' (i + 1 + 1) → F) (hw : f (i + 1) *ᵥ x = M' (i + 1) *ᵥ w) :
    ∃ z, x = M (i + 1) *ᵥ z := by
  obtain ⟨-, z, -, hz⟩ := exists_coneMat_mulVec_of_matTorsion_ne_zero hf hM hM' hne hι hι' (i + 1)
    (-(-1 : F) ^ (i + 1) • w) x (by rw [mulVec_smul, ← hw, ← add_smul, neg_add_cancel, zero_smul])
    hx
  exact ⟨z, hz⟩

/-- **A chain map with acyclic cone carries bases of the homology to bases.** -/
theorem exists_homology_basis_of_matTorsion_coneMat_ne_zero
    (hf : ∀ n, M' n * f (n + 1) = f n * M n) (hne : matTorsion (coneMat M' M f) ≠ 0)
    (hι : ∀ i, m < i → IsEmpty (ι i)) (hι' : ∀ i, m < i → IsEmpty (ι' i)) {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex M hM).homology i)) :
    ∃ h' : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex M' hM').homology i),
      ∀ i j (y : (matrixComplex M hM).cycles i) (y' : (matrixComplex M' hM').cycles i),
        ((matrixComplex M' hM').iCycles i).hom y' =
            f i *ᵥ (((matrixComplex M hM).iCycles i).hom y : ι i → F) →
          ((matrixComplex M hM).homologyπ i).hom y = h i j →
            ((matrixComplex M' hM').homologyπ i).hom y' = h' i j := by
  let g : matrixComplex M hM ⟶ matrixComplex M' hM' :=
    ChainComplex.ofHom (fun n => ModuleCat.ofHom (Matrix.mulVecLin (f n))) fun n => by
      rw [_root_.Torsion.matrixComplex_d, _root_.Torsion.matrixComplex_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : ι (n + 1) → F) => ?_)
      show M' n *ᵥ (f (n + 1) *ᵥ x) = f n *ᵥ (M n *ᵥ x)
      rw [mulVec_mulVec, mulVec_mulVec, hf]
  have hgf : ∀ n (x : ι n → F), (g.f n).hom x = f n *ᵥ x := fun _ _ => rfl
  have hac := (matTorsion_ne_zero_iff (coneMat_mul_eq_zero M' M f hM' hM hf)
    (isEmpty_sum_shiftIdx hι' hι)).1 hne
  have hinj : ∀ i, Function.Injective (HomologicalComplex.homologyMap g i).hom := fun i => by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    obtain ⟨y, rfl⟩ := homologyπ_surjective _ i ξ
    rw [← homologyπ_cyclesMap_apply, homologyπ_eq_zero_iff] at hξ
    obtain ⟨w, hw⟩ := hξ
    rw [iCycles_cyclesMap_apply] at hw
    replace hw : M' i *ᵥ w = f i *ᵥ ((matrixComplex M hM).iCycles i).hom y :=
      (matrixComplex_d_apply M' hM' i w).symm.trans hw
    rw [homologyπ_eq_zero_iff]
    set x : ι i → F := ((matrixComplex M hM).iCycles i).hom y with hxdef
    have hx : shiftMat M i *ᵥ x = 0 := by
      cases i with
      | zero => exact funext fun p => (p : Empty).elim
      | succ i => exact (matrixComplex_d_apply M hM i x).symm.trans (d_iCycles_apply _ (i + 1) i y)
    have key : ∀ v : ι' (i + 1) → F, M' i *ᵥ v = f i *ᵥ x → ∃ z, x = M i *ᵥ z := fun v hv => by
      obtain ⟨-, z, -, hz⟩ := exists_coneMat_mulVec_of_matTorsion_ne_zero hf hM hM' hne hι hι' i
        (-(-1 : F) ^ i • v) x (by rw [mulVec_smul, hv, ← add_smul, neg_add_cancel, zero_smul]) hx
      exact ⟨z, hz⟩
    obtain ⟨z, hz⟩ := key w hw
    exact ⟨z, (matrixComplex_d_apply M hM i z).trans hz.symm⟩
  have hsurj : ∀ i, Function.Surjective (HomologicalComplex.homologyMap g i).hom := fun i ξ => by
    obtain ⟨y', rfl⟩ := homologyπ_surjective _ i ξ
    obtain ⟨y, w, hy⟩ : ∃ (y : (matrixComplex M hM).cycles i) (w : ι' (i + 1) → F),
        ((matrixComplex M' hM').iCycles i).hom y' =
          f i *ᵥ (((matrixComplex M hM).iCycles i).hom y : ι i → F) + M' i *ᵥ w := by
      cases i with
      | zero =>
        obtain ⟨v, hv⟩ := _root_.Torsion.exists_mulVec_eq_of_acyclic _ _ hac
          (Sum.elim (((matrixComplex M' hM').iCycles 0).hom y') fun p => (p : Empty).elim)
        rw [← Sum.elim_comp_inl_inr v, coneMat_mulVec_sumElim] at hv
        obtain ⟨y, hy⟩ := exists_cycle_zero (matrixComplex M hM) (v ∘ Sum.inr)
        refine ⟨y, v ∘ Sum.inl, ?_⟩
        rw [hy, add_comm]
        exact ((congrArg (· ∘ Sum.inl) hv).symm.trans
          (by rw [pow_zero, one_smul, Sum.elim_comp_inl]))
      | succ i =>
        have hy' : M' i *ᵥ ((matrixComplex M' hM').iCycles (i + 1)).hom y' = 0 :=
          (matrixComplex_d_apply M' hM' i _).symm.trans (d_iCycles_apply _ (i + 1) i y')
        obtain ⟨w, z, hw, hz⟩ := exists_coneMat_mulVec_of_matTorsion_ne_zero hf hM hM' hne hι hι' i
          (((matrixComplex M' hM').iCycles (i + 1)).hom y' : ι' (i + 1) → F) 0
          (by simpa using hy') (mulVec_zero _)
        obtain ⟨y, hy⟩ := _root_.Torsion.exists_cycle_of_d_eq_zero (matrixComplex M hM) i
          ((-1 : F) ^ (i + 1) • z)
          ((matrixComplex_d_apply M hM i _).trans (by rw [mulVec_smul, ← hz, smul_zero]; rfl))
        refine ⟨y, w, ?_⟩
        rw [hy, hw, mulVec_smul]
        exact add_comm _ _
    refine ⟨((matrixComplex M hM).homologyπ i).hom y, ?_⟩
    rw [← homologyπ_cyclesMap_apply]
    refine (sub_eq_zero.1 ?_).symm
    rw [← map_sub, homologyπ_eq_zero_iff]
    refine ⟨w, ?_⟩
    rw [map_sub, iCycles_cyclesMap_apply, hy]
    exact (matrixComplex_d_apply M' hM' i w).trans (add_sub_cancel_left _ _).symm
  refine ⟨fun i => (h i).map (LinearEquiv.ofBijective _ ⟨hinj i, hsurj i⟩),
    fun i j y y' hy hπ => ?_⟩
  rw [Module.Basis.map_apply, ← hπ]
  refine Eq.trans (congrArg _ ?_) (homologyπ_cyclesMap_apply g i y)
  refine (ModuleCat.mono_iff_injective ((matrixComplex M' hM').iCycles i)).1 inferInstance ?_
  rw [iCycles_cyclesMap_apply]
  exact hy

end SpineCalculus.Torsion
