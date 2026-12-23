import Canon.Lemmas.StableHomotopy.HomotopicHomeomorph
import Canon.Lemmas.StableHomotopy.StabilisationEquivalence
import Canon.Lemmas.StableHomotopy.ThomLoop

/-!
# Appending a coordinate vector to the frames is a weak equivalence

A bijection `e` of the last coordinates renames the coordinates and the vectors of the frames in
the Thom spectra of the complements of frames. It gives a map of spectra that is a homeomorphism
on every level. With the bijection that moves the first of `n + 1` coordinates to the end it
turns the stabilisation, which puts a new vector in front, into the map that appends one; so the
latter is a weak equivalence when the group fixes the appended vector.

## Main definitions

* `StiefelThom.spectrumRename e`: the renamed spectrum.

## Main statements

* `StiefelThom.weakEquivalences_spectrumExtend_id`.
-/

open Matrix CategoryTheory
open scoped unitInterval

noncomputable section

namespace StiefelThom

variable {Γ : Type} [Group Γ] {P : Type} {c : Bool} {q n N : ℕ}

/-- The point with the last coordinates and the vectors of the frame renamed by `e`. -/
def Disc.rename (e : Fin n ≃ Fin N) (x : Disc P c q n n) : Disc P c q N N :=
  ⟨(x.1.1, x.1.2.1.submatrix ((Equiv.refl (Fin q)).sumCongr e.symm) e.symm,
      x.1.2.2 ∘ (Equiv.refl (Fin q)).sumCongr e.symm), by
    refine ⟨?_, fun hc => ?_, ?_⟩
    · dsimp only
      rw [transpose_submatrix, submatrix_mul_equiv, x.2.1, submatrix_one_equiv]
    · dsimp only
      funext j
      exact (Equiv.sum_comp ((Equiv.refl (Fin q)).sumCongr e.symm)
        (fun i => x.1.2.1 i (e.symm j) * x.1.2.2 i)).trans (congrFun (x.2.2.1 hc) (e.symm j))
    · exact (Equiv.sum_comp ((Equiv.refl (Fin q)).sumCongr e.symm)
        (fun i => x.1.2.2 i * x.1.2.2 i)).trans_le x.2.2.2⟩

/-- Renaming keeps the length of the vector. -/
theorem Disc.rename_dotProduct (e : Fin n ≃ Fin N) (x : Disc P c q n n) :
    (Disc.rename e x).1.2.2 ⬝ᵥ (Disc.rename e x).1.2.2 = x.1.2.2 ⬝ᵥ x.1.2.2 :=
  Equiv.sum_comp ((Equiv.refl (Fin q)).sumCongr e.symm) (fun i => x.1.2.2 i * x.1.2.2 i)

/-- Renaming commutes with the group when the representations correspond. -/
theorem Disc.rename_smul [MulAction Γ P] (e : Fin n ≃ Fin N) {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ →* orthogonalGroup (Fin N) ℝ} (hρ : ∀ γ, (ρ' γ).1 = (ρ γ).1.submatrix e.symm e.symm)
    (γ : Γ) (x : Disc P c q n n) :
    Disc.rename e (Disc.smul ρ γ x) = Disc.smul ρ' γ (Disc.rename e x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
  show (x.1.2.1 * (ρ γ⁻¹).1).submatrix _ _ =
    x.1.2.1.submatrix ((Equiv.refl (Fin q)).sumCongr e.symm) e.symm * (ρ' γ⁻¹).1
  rw [hρ, submatrix_mul_equiv]

/-- Renaming commutes with the raising of the structure maps. -/
theorem Disc.rename_raise (e : Fin n ≃ Fin N) (t : I) (x : Disc P c q n n) :
    Disc.rename e (Disc.raise t x) = Disc.raise t (Disc.rename e x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · ext i j
    rcases i with i | b
    · induction i using Fin.lastCases <;> simp [Disc.rename, Disc.raise]
    · simp [Disc.rename, Disc.raise]
  · funext i
    rcases i with i | b
    · induction i using Fin.lastCases <;> simp [Disc.rename, Disc.raise]
    · simp [Disc.rename, Disc.raise]

theorem Disc.continuous_rename [TopologicalSpace P] (e : Fin n ≃ Fin N) :
    Continuous (Disc.rename e : Disc P c q n n → Disc P c q N N) := by
  have hval : Continuous fun x : Disc P c q n n => x.1 := continuous_subtype_val
  exact Continuous.subtype_mk (hval.fst.prodMk ((hval.snd.fst.matrix_submatrix _ _).prodMk
    (continuous_pi fun i => (continuous_apply _).comp hval.snd.snd))) _

variable [MulAction Γ P] (e : Fin n ≃ Fin N) {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
  {ρ' : Γ →* orthogonalGroup (Fin N) ℝ} (hρ : ∀ γ, (ρ' γ).1 = (ρ γ).1.submatrix e.symm e.symm)

/-- The map of Thom spaces that renames the coordinates. -/
def Space.rename : Space ρ P c n q → Space ρ' P c N q :=
  Quotient.map' (Sum.map (Disc.rename e) id) (by
    rintro a b (h | ⟨γ, rfl⟩)
    · refine Or.inl ⟨?_, ?_⟩
      · rcases a with x | u
        exacts [(Disc.rename_dotProduct e x).trans h.1, trivial]
      · rcases b with x | u
        exacts [(Disc.rename_dotProduct e x).trans h.2, trivial]
    · refine Or.inr ⟨γ, ?_⟩
      rcases a with x | u
      · exact congrArg Sum.inl (Disc.rename_smul e hρ γ x).symm
      · rfl)

include hρ in
theorem submatrix_symm_rename (γ : Γ) : (ρ γ).1 = (ρ' γ).1.submatrix e.symm.symm e.symm.symm := by
  rw [hρ, submatrix_submatrix]
  simp

/-- Renaming back undoes renaming. -/
theorem Space.rename_symm_rename (z : Space ρ P c n q) :
    Space.rename e.symm (submatrix_symm_rename e hρ) (Space.rename e hρ z) = z := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Space.mk ρ) (Subtype.ext (Prod.ext rfl (Prod.ext ?_ (funext fun i => ?_))))
      · ext i j
        rcases i with i | b <;> simp [Disc.rename]
      · rcases i with i | b <;> simp [Disc.rename]
    · rfl

variable [TopologicalSpace P]

theorem Space.continuous_rename :
    Continuous (Space.rename e hρ : Space ρ P c n q → Space ρ' P c N q) :=
  Continuous.quotient_map' ((Disc.continuous_rename e).sumMap continuous_id) _

/-- The map of Thom spectra that renames the last coordinates and the vectors of the frames. -/
def spectrumRename (c : Bool) : spectrum ρ P c n ⟶ spectrum ρ' P c N where
  app _ := ⟨Space.rename e hρ, Space.continuous_rename e hρ⟩
  app_base _ := rfl
  app_structMap _ t z := by
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (Space.mk ρ') (Disc.rename_raise e t x)
      · rfl

/-- Renaming is a weak equivalence. -/
theorem weakEquivalences_spectrumRename (c : Bool) :
    SequentialSpectrum.weakEquivalences (spectrumRename (P := P) e hρ c) :=
  SequentialSpectrum.weakEquivalences_of_homotopic_homeomorph _
    (fun _ =>
      { toFun := Space.rename e hρ
        invFun := Space.rename e.symm (submatrix_symm_rename e hρ)
        left_inv := Space.rename_symm_rename e hρ
        right_inv := fun z => Space.rename_symm_rename e.symm (submatrix_symm_rename e hρ) z
        continuous_toFun := Space.continuous_rename e hρ
        continuous_invFun := Space.continuous_rename e.symm _ })
    (fun _ => ⟨fun p => Space.rename e hρ p.1,
      (Space.continuous_rename e hρ).comp continuous_fst⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

section Extend

variable {ρ : Γ →* orthogonalGroup (Fin n) ℝ} {ρ' : Γ →* orthogonalGroup (Fin N) ℝ}

/-- The map that appends one coordinate vector fixed by the group to the frames is a weak
equivalence. -/
theorem weakEquivalences_spectrumExtend_id (hN : N = n + 1) (h : n ≤ N)
    (hρ : ∀ γ, (ρ' γ).1 = extendMatrix h (ρ γ).1) :
    SequentialSpectrum.weakEquivalences (spectrumExtend (φ := MonoidHom.id Γ) true h hρ
      (f := (id : P → P)) (fun _ _ => rfl) continuous_id) := by
  subst hN
  let e : Fin (n + 1) ≃ Fin (n + 1) := (finRotate (n + 1)).symm
  let ρ₁ : Γ →* orthogonalGroup (Fin (n + 1)) ℝ :=
    { toFun := fun γ => ⟨(ρ' γ).1.submatrix e e, (mem_orthogonalGroup_iff' _ ℝ).2 (by
        rw [transpose_submatrix,
          submatrix_mul_equiv]
        exact (congrArg (fun A : Matrix _ _ ℝ => A.submatrix e e)
          ((mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).1 (ρ' γ).2)).trans (submatrix_one_equiv e))⟩
      map_one' := Subtype.ext (by simp [submatrix_one_equiv])
      map_mul' := fun γ δ => Subtype.ext (by
        simp only [map_mul, Submonoid.coe_mul]
        rw [submatrix_mul_equiv]) }
  have hsucc : ∀ j : Fin n, e j.succ = Fin.castLE h j := fun j => (Equiv.symm_apply_eq _).2 (by
    rw [show Fin.castLE h j = j.castSucc from rfl, finRotate_apply, Fin.coeSucc_eq_succ])
  have hzero : e 0 = Fin.last n := (Equiv.symm_apply_eq _).2 finRotate_last.symm
  have h₁ : ∀ γ, (ρ₁ γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ) := fun γ => by
    ext i j
    show (ρ' γ).1 (e i) (e j) = _
    rw [hρ]
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [extendMatrix, hsucc, hzero, Fin.ext_iff, Nat.ne_of_gt]
  have h₂ : ∀ γ, (ρ' γ).1 = (ρ₁ γ).1.submatrix e.symm e.symm := fun γ => by
    show _ = ((ρ' γ).1.submatrix e e).submatrix e.symm e.symm
    ext i j
    simp
  have key : spectrumStab (φ := MonoidHom.id Γ) h₁ (f := (id : P → P)) (fun _ _ => rfl)
      continuous_id true ≫ spectrumRename e h₂ true =
        spectrumExtend (φ := MonoidHom.id Γ) true h hρ (f := (id : P → P)) (fun _ _ => rfl)
          continuous_id := by
    refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · refine congrArg (Space.mk ρ') (Subtype.ext (Prod.ext rfl (Prod.ext ?_ (funext fun i => ?_))))
        · ext i j
          show consFrame x.1.2.1 ((Equiv.refl (Fin q)).sumCongr e.symm i) (e.symm j) =
            extendFrame h x.1.2.1 i j
          obtain ⟨j, rfl⟩ := e.surjective j
          rw [Equiv.symm_apply_apply]
          rcases i with i | i
          · induction j using Fin.cases <;> simp [extendFrame, hsucc, hzero]
          · obtain ⟨i, rfl⟩ := e.surjective i
            rw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply]
            induction i using Fin.cases <;> induction j using Fin.cases <;>
              simp [extendFrame, extendZero, hsucc, hzero, Fin.ext_iff, Nat.ne_of_lt]
        · show cons x.1.2.2 0 ((Equiv.refl (Fin q)).sumCongr e.symm i) = extendZero h x.1.2.2 i
          rcases i with i | i
          · simp [extendZero]
          · obtain ⟨i, rfl⟩ := e.surjective i
            rw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply]
            induction i using Fin.cases <;> simp [extendZero, hsucc, hzero]
      · rfl
  rw [← key]
  exact SequentialSpectrum.weakEquivalences.comp_mem _ _ (weakEquivalences_spectrumStab_id h₁)
    (weakEquivalences_spectrumRename e h₂ true)

end Extend

end StiefelThom
