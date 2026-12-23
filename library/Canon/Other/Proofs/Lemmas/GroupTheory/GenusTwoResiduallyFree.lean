import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.Handles

/-!
# The surface group of genus two is residually free

Folding one handle of the surface of genus two on the other retracts the group onto the free
group of that handle, and is injective on each handle. Composed with the twists along the curve
between the handles it gives maps to the free group that detect every element: bending a faithful
representation of the free group interpolates their characters polynomially, and an element on
which they are all trivial has constant trace, so is conjugate into a handle.

## Main results

* `Canon.SurfaceWord.exists_hom_freeGroup_genusTwo`
-/

open Polynomial Canon.CharacterVariety.CharacterRigidity
open Canon.CharacterVariety.HandlebodyDensity
open scoped MatrixGroups commutatorElement

namespace Canon.SurfaceWord

/-- Every element has polynomial trace along a bending, as its whole matrix has. -/
private lemma exists_polyMatrix_of_bending {G : Type*} [Group G] (B : Bending G) (g : G) :
    ∃ (d : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ[X]), ∀ (u : ℂˣ) (i j : Fin 2),
      (M i j).eval ((u : ℂ) ^ 2) = ((u : ℂ) ^ 2) ^ d * (B.fam u g).1 i j := by
  have hg : g ∈ Subgroup.closure ((B.side false : Set G) ∪ B.side true) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq, B.sup_eq_top]
    trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, Matrix.of fun i j => C ((B.fam 1 x).1 i j), fun u i j => by
        simp [B.fam_fixed u x hx]⟩
    · refine ⟨1, !![C ((B.fam 1 x).1 0 0) * X, C ((B.fam 1 x).1 0 1) * X ^ 2;
        C ((B.fam 1 x).1 1 0), C ((B.fam 1 x).1 1 1) * X], fun u i j => ?_⟩
      rw [B.fam_bent u x hx, coe_bent]
      fin_cases i <;> fin_cases j <;> simp <;> field_simp
  | one => exact ⟨0, 1, fun u i j => by fin_cases i <;> fin_cases j <;> simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨d, M, hM⟩ := hx
    obtain ⟨e, N, hN⟩ := hy
    exact ⟨d + e, M * N, fun u i j => by
      simp [map_mul (B.fam u), Matrix.mul_apply, Fin.sum_univ_two, hM, hN, pow_add]; ring⟩
  | inv x _ hx =>
    obtain ⟨d, M, hM⟩ := hx
    exact ⟨d, M.adjugate, fun u i j => by
      simp only [map_inv (B.fam u), Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp [hM]⟩

/-- An element with trace two at infinitely many parameters of a bending has constant trace. -/
private lemma hasDegreeLE_zero_of_infinite {G : Type*} [Group G] (B : Bending G) {g : G}
    {U : Set ℂˣ} (hU : ((fun u : ℂˣ => (u : ℂ) ^ 2) '' U).Infinite)
    (h : ∀ u ∈ U, sTr (B.fam u g) = 2) : B.HasDegreeLE g 0 := by
  obtain ⟨d, M, hM⟩ := exists_polyMatrix_of_bending B g
  have he : M 0 0 + M 1 1 = 2 * X ^ d := by
    refine eq_of_infinite_eval_eq _ _ (hU.mono ?_)
    rintro _ ⟨u, hu, rfl⟩
    show (M 0 0 + M 1 1).eval _ = (2 * X ^ d).eval _
    rw [eval_add, hM, hM, ← mul_add, ← sTr_eq, h u hu]
    simp [mul_comm]
  refine ⟨C 2, by simp, fun u => ?_⟩
  have hu : ((u : ℂ) ^ 2) ^ d ≠ 0 := by simp
  have key : ((u : ℂ) ^ 2) ^ d * sTr (B.fam u g) = ((u : ℂ) ^ 2) ^ d * 2 := by
    rw [sTr_eq, mul_add, ← hM, ← hM, ← eval_add, he]
    simp [mul_comm]
  simp [mul_left_cancel₀ hu key]

/-- The free group of a handle has a faithful representation with the commutator diagonal, at
which only powers of the commutator have an off-diagonal zero. -/
theorem exists_rep_diagonal : ∃ (σ : FreeGroup (Fin 2) →* SL(2, ℂ)) (μ : ℂˣ),
    Function.Injective σ ∧ σ handleCommutator = diag μ ∧
      ∀ w, (σ w).1 0 1 = 0 ∨ (σ w).1 1 0 = 0 → w ∈ Subgroup.zpowers handleCommutator := by
  obtain ⟨B, hside, hcore⟩ := exists_bending_handles (m := 1) le_rfl
  set σ := (B.fam 1).comp (firstHandle 1) with hσ
  have hz : ∀ w, (σ w).1 0 1 = 0 ∨ (σ w).1 1 0 = 0 →
      w ∈ Subgroup.zpowers handleCommutator := fun w hw => by
    have h := B.nondegenerate false (firstHandle 1 w) (by rw [hside]; exact ⟨w, rfl⟩) hw
    rw [show B.side false ⊓ B.side true = B.core from rfl, hcore, ← MonoidHom.map_zpowers] at h
    obtain ⟨v, hv, e⟩ := h
    exact firstHandle_injective le_rfl e ▸ hv
  have hinj : Function.Injective σ := by
    rw [injective_iff_map_eq_one]
    intro w hw
    by_contra hne
    obtain ⟨n, rfl⟩ := hz w (.inl (by simp [hw]))
    obtain ⟨j, hj⟩ := hz (.of 0 * handleCommutator ^ n * (.of 0)⁻¹) (.inl (by simp [hw]))
    have hn : n ≠ 0 := fun h => hne (by simp [h])
    simp only at hj
    have hcomm : Commute (.of 0 * handleCommutator * (.of 0)⁻¹) handleCommutator := by
      have h1 : Commute ((.of 0 * handleCommutator * (.of 0)⁻¹) ^ n) handleCommutator := by
        rw [conj_zpow, ← hj]
        exact (Commute.refl _).zpow_left j
      have h2 := zpow_left_injective hn (show (handleCommutator *
          (.of 0 * handleCommutator * (.of 0)⁻¹) * handleCommutator⁻¹) ^ n =
          (.of 0 * handleCommutator * (.of 0)⁻¹) ^ n by
        rw [conj_zpow, ← h1.eq, mul_inv_cancel_right])
      exact (mul_inv_eq_iff_eq_mul.1 h2).symm
    obtain ⟨k, hk⟩ := handleCommutator_centralizer.1 _ hcomm
    have hk1 := handleCommutator_centralizer.2 _ k hk.symm
    rw [hk1] at hk
    obtain ⟨l, hl⟩ := handleCommutator_centralizer.1 (.of 0)
      (mul_inv_eq_iff_eq_mul.1 ((zpow_one _).symm.trans hk).symm)
    let χ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift fun i => Multiplicative.ofAdd (if i = 0 then 1 else 0)
    have := congrArg χ hl
    simp [χ, handleCommutator, commutatorElement_def] at this
    exact absurd this (by decide)
  -- the commutator is fixed and bent, so diagonal
  have hc : firstHandle 1 handleCommutator ∈ B.core := hcore ▸ Subgroup.mem_zpowers _
  have hfix := B.fam_fixed twoUnit _ hc.1
  rw [B.fam_bent twoUnit _ hc.2] at hfix
  have h01 := congrArg (fun A : SL(2, ℂ) => A.1 0 1) hfix
  have h10 := congrArg (fun A : SL(2, ℂ) => A.1 1 0) hfix
  simp only [coe_bent] at h01 h10
  simp at h01 h10
  have e01 : (σ handleCommutator).1 0 1 = 0 := by
    simp [hσ]; linear_combination (1 / 3 : ℂ) * h01
  have e10 : (σ handleCommutator).1 1 0 = 0 := by
    simp [hσ]; linear_combination (-4 / 3 : ℂ) * h10
  have hdet := det_eq (σ handleCommutator)
  rw [e01, e10, mul_zero, sub_zero] at hdet
  refine ⟨σ, ⟨_, _, hdet, (mul_comm _ _).trans hdet⟩, hinj, Subtype.ext ?_, hz⟩
  rw [coe_diag]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e01, e10]

/-- A non-trivial element of the surface group of genus two survives in a map to a free group. -/
theorem exists_hom_freeGroup_genusTwo {w : SurfaceGroup 2} (hw : w ≠ 1) :
    ∃ f : SurfaceGroup 2 →* FreeGroup (Fin 2), f w ≠ 1 := by
  by_contra! hall
  obtain ⟨σ, μ, hσ, hμ, hz⟩ := exists_rep_diagonal
  obtain ⟨r, hr, hr'⟩ := exists_retraction (m := 1) le_rfl
  set c := handleCommutator
  let ro := r.comp (otherHandles 1)
  have hro : ro (orientableWord 1) = c⁻¹ := by
    simp [ro, c, otherHandles_orientableWord, hr]
  have hro' : Function.Injective ro := by
    let s : FreeGroup (Fin 2) →* FreeGroup (Fin 1 × Fin 2) :=
      FreeGroup.map fun i => (0, i.rev)
    refine Function.LeftInverse.injective (g := s) fun v => ?_
    exact DFunLike.congr_fun (f := s.comp ro) (g := MonoidHom.id _)
      (FreeGroup.ext_hom _ _ fun p => by
        obtain ⟨i, j⟩ := p
        obtain rfl := Fin.eq_zero i
        simpa [ro, s] using congrArg s (hr' j)) v
  -- the twisted retractions
  let f : ℤ → SurfaceGroup 2 →* FreeGroup (Fin 2) := fun n =>
    glueHandles (MonoidHom.id _) ((MulAut.conj (c ^ n)).toMonoidHom.comp ro) (by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hro, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, c]
      group)
  have hfam : ∀ u : ℂˣ, σ c *
      ((MulAut.conj (diag u)).toMonoidHom.comp (σ.comp ro)) (orientableWord 1) = 1 := fun u => by
    simp only [MonoidHom.comp_apply, hro, map_inv σ, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      c, hμ, ← map_inv, ← map_mul]
    rw [mul_inv_cancel_comm u μ⁻¹, mul_inv_cancel, map_one]
  have hcmem : Subgroup.zpowers (firstHandle 1 c) ≤ handleSide 1 false ⊓ handleSide 1 true := by
    rw [Subgroup.zpowers_le]
    exact ⟨⟨_, rfl⟩, (orientableWord 1)⁻¹, by rw [map_inv, otherHandles_orientableWord, inv_inv]⟩
  let B : Bending (SurfaceGroup 2) :=
    { side := handleSide 1
      sup_eq_top := top_le_iff.1 fun x _ => PresentedGroup.generated_by _ _ (fun p => by
        rcases Bool.eq_false_or_eq_true (sideOf p) with h | h
        · exact Subgroup.mem_sup_right (h ▸ of_mem_handleSide p)
        · exact Subgroup.mem_sup_left (h ▸ of_mem_handleSide p)) x
      fam := fun u => glueHandles σ _ (hfam u)
      fam_fixed := fun u a ha => by
        obtain ⟨v, rfl⟩ := ha
        simp
      fam_bent := fun u b hb => by
        obtain ⟨v, rfl⟩ := hb
        simp
      nondegenerate := fun e a ha h0 => by
        cases e
        · obtain ⟨v, rfl⟩ := ha
          simp only [glueHandles_firstHandle] at h0
          obtain ⟨n, rfl⟩ := hz v h0
          exact hcmem ⟨n, (map_zpow (firstHandle 1) _ n).symm⟩
        · obtain ⟨v, rfl⟩ := ha
          simp at h0
          obtain ⟨n, hn⟩ := hz _ h0
          have hv : v = orientableWord 1 ^ (-n) :=
            hro' (by simp [map_zpow, hro, ← hn])
          exact hcmem ⟨n, by
            simp [hv, map_zpow, otherHandles_orientableWord, c]⟩ }
  have hB : ∀ n : ℤ, B.fam (μ ^ n) = σ.comp (f n) := fun n => handles_hom_ext
    (fun v => by simp [B, f]) fun v => by
      simp only [B, f, glueHandles_otherHandles, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, map_mul, map_inv σ, map_zpow σ, hμ]
      rw [map_zpow diag]
  have hinf : ((fun u : ℂˣ => (u : ℂ) ^ 2) '' Set.range fun n : ℤ => μ ^ n).Infinite := by
    rw [← Set.range_comp]
    refine Set.infinite_range_of_injective fun m n h => ?_
    have h' : μ ^ (2 * m) = μ ^ (2 * n) := Units.ext (by
      simpa [two_mul, zpow_add, sq] using h)
    have : c ^ (2 * m) = c ^ (2 * n) := hσ (by
      rw [map_zpow, map_zpow, hμ, ← map_zpow diag, ← map_zpow diag, h'])
    refine mul_left_cancel₀ (two_ne_zero' ℤ) 
      ((injective_zpow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_of_isMulTorsionFree ?_)) this)
    exact fun h1 => by
      have := handleCommutator_centralizer.2 1 2 (by simp [c] at h1; simp [h1])
      omega
  obtain ⟨v, e, a, ha, rfl⟩ := B.exists_conj_mem
    (hasDegreeLE_zero_of_infinite B (g := w) hinf fun u hu => by
      obtain ⟨n, rfl⟩ := hu
      simp [hB, hall (f n), sTr_eq, one_add_one_eq_two])
  refine hw ?_
  have h1 : r a = 1 := by simpa using hall r
  cases e
  · obtain ⟨x, rfl⟩ := ha
    rw [hr] at h1
    simp [h1]
  · obtain ⟨x, rfl⟩ := ha
    rw [show x = 1 from hro' (by simpa [ro] using h1)]
    simp

end Canon.SurfaceWord
