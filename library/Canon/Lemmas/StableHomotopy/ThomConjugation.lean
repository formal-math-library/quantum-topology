import Canon.Lemmas.StableHomotopy.HomotopyGroupFunctor
import Canon.Lemmas.StableHomotopy.LevelHomotopy
import Canon.Lemmas.StableHomotopy.SphereFamilyNull
import Canon.Lemmas.StableHomotopy.ThomSphere
import Canon.Lemmas.MilnorJoin.EquivariantMaps

/-!
# Conjugation acts trivially on the homotopy of Madsen–Tillmann spectra

An orthogonal matrix `R` of the last coordinates turns the frames and the vectors of the Thom
spectra, and a path of such matrices is a homotopy of the maps of spectra, level by level. For
an element `h` of the group, the map induced by conjugation with `h` and by the turn with `ρ h`
is, in the orbit of each point, a right translation of the universal bundle followed by that
turn. So it is the identity on homotopy groups when `ρ h` is in the component of `1`.

## Main definitions

* `StiefelThom.spectrumConjugate ρ h`: the map induced by conjugation with `h`.

## Main statements

* `StiefelThom.homotopyGroupMap_spectrumConjugate`
-/

open Matrix CategoryTheory
open scoped unitInterval

noncomputable section

namespace StiefelThom

section Turn

variable {Γ : Type} [Group Γ] {P : Type} {c : Bool} {q N m : ℕ}

/-- The point with its frame and vector turned by `R` in the last coordinates. -/
def Disc.rotate (R : orthogonalGroup (Fin N) ℝ) (x : Disc P c q N m) : Disc P c q N m :=
  ⟨(x.1.1, fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 R.1 * x.1.2.1,
      fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 R.1 *ᵥ x.1.2.2), by
    have hM : (fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 R.1)ᵀ *
        fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 R.1 = 1 := by
      rw [fromBlocks_transpose, fromBlocks_multiply]
      simp [(mem_orthogonalGroup_iff' (Fin N) ℝ).1 R.2]
    refine ⟨?_, fun hc => ?_, ?_⟩
    · dsimp only
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ x.1.2.1, hM, Matrix.one_mul,
        x.2.1]
    · dsimp only
      rw [transpose_mul, mulVec_mulVec, Matrix.mul_assoc, hM, Matrix.mul_one, x.2.2.1 hc]
    · dsimp only
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hM, one_mulVec]
      exact x.2.2.2⟩

/-- Turning by an orthogonal matrix keeps the squared length of the vector. -/
theorem Disc.rotate_dotProduct (R : orthogonalGroup (Fin N) ℝ) (x : Disc P c q N m) :
    (Disc.rotate R x).1.2.2 ⬝ᵥ (Disc.rotate R x).1.2.2 = x.1.2.2 ⬝ᵥ x.1.2.2 := by
  have hM : (fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 R.1)ᵀ *
      fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 R.1 = 1 := by
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp [(mem_orthogonalGroup_iff' (Fin N) ℝ).1 R.2]
  change (_ *ᵥ x.1.2.2) ⬝ᵥ (_ *ᵥ x.1.2.2) = _
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hM, one_mulVec]

/-- Turning by the identity does nothing. -/
theorem Disc.rotate_one (x : Disc P c q N m) : Disc.rotate (1 : orthogonalGroup (Fin N) ℝ) x = x :=
  Subtype.ext (Prod.ext rfl (Prod.ext
    (by simp [Disc.rotate, fromBlocks_one]) (by simp [Disc.rotate, fromBlocks_one])))

/-- Turning commutes with raising. -/
theorem Disc.rotate_raise (R : orthogonalGroup (Fin N) ℝ) (t : I) (x : Disc P c q N m) :
    Disc.rotate R (Disc.raise t x) = Disc.raise t (Disc.rotate R x) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · ext i j
    rcases i with i | b
    · induction i using Fin.lastCases <;>
        simp [Disc.rotate, Disc.raise, Matrix.mul_apply, one_apply]
    · simp [Disc.rotate, Disc.raise, Matrix.mul_apply]
  · funext i
    rcases i with i | b
    · induction i using Fin.lastCases <;>
        simp [Disc.rotate, Disc.raise, mulVec, dotProduct, one_apply]
    · simp [Disc.rotate, Disc.raise, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

variable [MulAction Γ P] (ρ : Γ →* orthogonalGroup (Fin m) ℝ)

/-- Turning commutes with the action of the group. -/
theorem Disc.rotate_smul (R : orthogonalGroup (Fin N) ℝ) (γ : Γ) (x : Disc P c q N m) :
    Disc.rotate R (Disc.smul ρ γ x) = Disc.smul ρ γ (Disc.rotate R x) :=
  Subtype.ext (Prod.ext rfl (Prod.ext (Matrix.mul_assoc _ _ _).symm rfl))

variable [TopologicalSpace P] {T : Type} [TopologicalSpace T] [LocallyCompactSpace T]

/-- The classes turned by a continuous family of orthogonal matrices. -/
def Space.rotateFamily (R : C(T, orthogonalGroup (Fin N) ℝ)) :
    C(Space ρ P c N q × T, Space ρ P c N q) :=
  ⟨Space.liftFamily ρ (fun x t => Space.mk ρ (Disc.rotate (R t) x)) (Space.base ρ)
      (fun x t hx => Space.mk_eq_base ((Disc.rotate_dotProduct (R t) x).trans hx))
      (fun γ x t => (congrArg (Space.mk ρ) (Disc.rotate_smul ρ (R t) γ x)).trans
        (Space.mk_smul γ _)),
    Space.continuous_liftFamily ρ _ _ ((Space.continuous_mk ρ).comp (by
      have hval : Continuous fun p : Disc P c q N m × T => p.1.1 :=
        continuous_subtype_val.comp continuous_fst
      have hR : Continuous fun p : Disc P c q N m × T =>
          fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 (R p.2).1 :=
        continuous_const.matrix_fromBlocks continuous_const continuous_const
          (continuous_subtype_val.comp (R.continuous.comp continuous_snd))
      exact Continuous.subtype_mk (hval.fst.prodMk
        ((hR.matrix_mul hval.snd.fst).prodMk (hR.matrix_mulVec hval.snd.snd))) _))⟩

/-- The turn of the Thom spectrum by a matrix of the last coordinates. -/
def spectrumRotate (R : orthogonalGroup (Fin N) ℝ) (c : Bool) :
    spectrum ρ P c N ⟶ spectrum ρ P c N where
  app _ := ⟨fun z => Space.rotateFamily ρ (ContinuousMap.const Unit R) (z, ()),
    (map_continuous _).comp (continuous_id.prodMk continuous_const)⟩
  app_base _ := rfl
  app_structMap _ t z := by
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (Space.mk ρ) (Disc.rotate_raise R t x)
      · rfl

/-- A turn by a matrix of the component of `1` is the identity on homotopy groups. -/
theorem homotopyGroupMap_spectrumRotate {R : orthogonalGroup (Fin N) ℝ} (hR : Joined R 1) (c : Bool)
    (p : ℤ) (z : (spectrum ρ P c N).homotopyGroup p) :
    (spectrumRotate (P := P) ρ R c).homotopyGroupMap p z = z := by
  let γ := hR.somePath
  rw [SequentialSpectrum.homotopyGroupMap_eq_of_levelHomotopy (g := 𝟙 _)
    (fun k => Space.rotateFamily (q := k) ρ γ.toContinuousMap) (fun k x => ?_) (fun k x => ?_)
    (fun _ _ => rfl) p]
  · exact SequentialSpectrum.Hom.homotopyGroupMap_id p z
  · induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (fun A => Space.mk ρ (Disc.rotate A x)) γ.source
      · rfl
  · induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact (congrArg (fun A => Space.mk ρ (Disc.rotate A x)) γ.target).trans
          (congrArg (Space.mk ρ) (Disc.rotate_one x))
      · rfl

/-- A turn by a matrix that a path joins to `1` is the identity in the homotopy category. -/
theorem map_spectrumRotate_eq {R : orthogonalGroup (Fin N) ℝ} (hR : Joined R 1) (c : Bool) :
    SequentialSpectrum.toHomotopyCategory.map (spectrumRotate (P := P) ρ R c) =
      SequentialSpectrum.toHomotopyCategory.map (𝟙 (spectrum ρ P c N)) := by
  let γ := hR.somePath
  refine (SequentialSpectrum.Homotopy.ofLevelwise
    (fun k => Space.rotateFamily (q := k) ρ γ.toContinuousMap) (fun _ _ => rfl)
    (fun k t x r => ?_) (fun k x => ?_) (fun k x => ?_)).eq_in_ho
  · induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (Space.mk ρ) (Disc.rotate_raise _ t x)
      · rfl
  · induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (fun A => Space.mk ρ (Disc.rotate A x)) γ.source
      · rfl
  · induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact (congrArg (fun A => Space.mk ρ (Disc.rotate A x)) γ.target).trans
          (congrArg (Space.mk ρ) (Disc.rotate_one x))
      · rfl

end Turn

section Conjugate

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {N : ℕ}
  (ρ : G →* orthogonalGroup (Fin N) ℝ) (h : G)

omit [IsTopologicalGroup G] in
/-- Conjugation by `h` followed by translation by `h⁻¹` commutes with the left action. -/
theorem conjTranslate_smul (γ : G) (p : MilnorJoin G) :
    h⁻¹ • MilnorJoin.mapFun (MulAut.conj h).toMonoidHom (γ • p) =
      MonoidHom.id G γ • h⁻¹ • MilnorJoin.mapFun (MulAut.conj h).toMonoidHom p := by
  rw [MilnorJoin.mapFun_smul, ← mul_smul, ← mul_smul]
  congr 1
  simp [MulAut.conj_apply, mul_assoc]

/-- Conjugation by `h` followed by translation is continuous on the Milnor join. -/
theorem continuous_conjTranslate :
    Continuous fun p : MilnorJoin G => h⁻¹ • MilnorJoin.mapFun (MulAut.conj h).toMonoidHom p :=
  (MilnorJoin.continuous_mapFun
    ((continuous_const.mul continuous_id).mul continuous_const)).const_smul h⁻¹

/-- The map induced by conjugation with `h` and by the turn with `ρ h`. -/
def spectrumConjugate (c : Bool) :
    spectrum ρ (MilnorJoin G) c N ⟶ spectrum ρ (MilnorJoin G) c N :=
  spectrumMap (φ := MonoidHom.id G) (fun _ => rfl) (conjTranslate_smul h) (continuous_conjTranslate h) c ≫
    spectrumRotate ρ (ρ h) c

/-- On a point the map conjugates the bundle by `h` and the frame and the vector by `ρ h`. -/
theorem spectrumConjugate_mk (c : Bool) (q : ℕ) (x : Disc (MilnorJoin G) c q N N) :
    ∃ y : Disc (MilnorJoin G) c q N N,
      y.1.1 = MilnorJoin.mapFun (MulAut.conj h).toMonoidHom x.1.1 ∧
      y.1.2.1 = fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 (ρ h).1 * x.1.2.1 * (ρ h).1ᵀ ∧
      y.1.2.2 = fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 (ρ h).1 *ᵥ x.1.2.2 ∧
      SequentialSpectrum.Hom.app (spectrumConjugate ρ h c) q (Space.mk ρ x) = Space.mk ρ y := by
  refine ⟨Disc.smul ρ h (Disc.rotate (ρ h)
    (Disc.map (fun p => h⁻¹ • MilnorJoin.mapFun (MulAut.conj h).toMonoidHom p) x)), ?_, ?_, rfl,
    (Space.mk_smul h _).symm⟩
  · exact smul_inv_smul h _
  · show fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 (ρ h).1 * x.1.2.1 * (ρ h⁻¹).1 = _
    rw [map_inv]
    rfl

/-- Conjugation by an element over the component of `1` is the identity on homotopy groups. -/
theorem homotopyGroupMap_spectrumConjugate (hh : Joined (ρ h) 1) (c : Bool) (p : ℤ)
    (z : (spectrum ρ (MilnorJoin G) c N).homotopyGroup p) :
    (spectrumConjugate ρ h c).homotopyGroupMap p z = z := by
  rw [spectrumConjugate, SequentialSpectrum.Hom.homotopyGroupMap_comp,
    homotopyGroupMap_spectrumRotate ρ hh]
  obtain ⟨H, hHc, hH, h0, h1⟩ := MilnorJoin.exists_equivariant_homotopy (MonoidHom.id G)
    (continuous_conjTranslate h) continuous_id (conjTranslate_smul h) fun _ _ => rfl
  have e := (spectrumMapHomotopy (n := N) (ρ := ρ) (ρ' := ρ) (φ := MonoidHom.id G) (fun _ => rfl)
    hH hHc (conjTranslate_smul h) (continuous_conjTranslate h) (f₁ := id) (fun _ _ => rfl) continuous_id
    h0 h1 c).eq_in_ho
  have i₁ : spectrumMap (P := MilnorJoin G) (P' := MilnorJoin G) (n := N) (φ := MonoidHom.id G)
      (ρ := ρ) (ρ' := ρ) (fun _ => rfl) (f := id) (fun _ _ => rfl) continuous_id c = 𝟙 _ := by
    refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  rw [i₁] at e
  rw [← SequentialSpectrum.hoHomotopyGroup_map, e, SequentialSpectrum.hoHomotopyGroup_map,
    SequentialSpectrum.Hom.homotopyGroupMap_id]

/-- Conjugation by an element over the component of `1` is the identity in the homotopy
category. -/
theorem map_spectrumConjugate_eq (hh : Joined (ρ h) 1) (c : Bool) :
    SequentialSpectrum.toHomotopyCategory.map (spectrumConjugate ρ h c) =
      SequentialSpectrum.toHomotopyCategory.map (𝟙 (spectrum ρ (MilnorJoin G) c N)) := by
  obtain ⟨H, hHc, hH, h0, h1⟩ := MilnorJoin.exists_equivariant_homotopy (MonoidHom.id G)
    (continuous_conjTranslate h) continuous_id (conjTranslate_smul h) fun _ _ => rfl
  have e := (spectrumMapHomotopy (n := N) (ρ := ρ) (ρ' := ρ) (φ := MonoidHom.id G) (fun _ => rfl)
    hH hHc (conjTranslate_smul h) (continuous_conjTranslate h) (f₁ := id) (fun _ _ => rfl) continuous_id
    h0 h1 c).eq_in_ho
  have i₁ : spectrumMap (P := MilnorJoin G) (P' := MilnorJoin G) (n := N) (φ := MonoidHom.id G)
      (ρ := ρ) (ρ' := ρ) (fun _ => rfl) (f := id) (fun _ _ => rfl) continuous_id c = 𝟙 _ := by
    refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  rw [i₁] at e
  rw [spectrumConjugate, Functor.map_comp, e, map_spectrumRotate_eq ρ hh, ← Functor.map_comp,
    Category.comp_id]

end Conjugate

end StiefelThom
