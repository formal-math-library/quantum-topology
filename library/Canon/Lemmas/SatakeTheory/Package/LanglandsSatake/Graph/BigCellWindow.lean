import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Graph.LoopClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.BigCellLoop

/-!
# Windows in a translate of the opposite big cell

For a loop `g` of level `N ≤ b` the classes in the window of radius `b` of the vectors of
`g t⁻¹ k[t⁻¹]ⁿ` form a complement of the window of `g`. If this complement meets the windows of
a loop `γ` only in zero, then projecting the classes of the columns of `g` along it to the windows
of `γ` gives the classes of the columns of a loop with the class of `γ`, which depends on the
projections linearly.

## Main definitions

* `LanglandsSatake.windowClass`: the class of a vector in the window.
* `LanglandsSatake.translatedPolar`: the vectors of `g t⁻¹ k[t⁻¹]ⁿ` without terms below the
  window.
* `LanglandsSatake.oppositeClasses`, `LanglandsSatake.oppositeLift`: their classes and the
  recovered vectors.

## Main results

* `LanglandsSatake.isCompl_window_oppositeClasses`: the complement.
* `LanglandsSatake.exists_loop_of_window`: the loop.
-/

noncomputable section

open Matrix LaurentSeries LanglandsStatement

open AlgebraicGeometry (LoopGroup ArcGroup)

universe u

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (g : LoopGroup k H k) (b : ℕ) (j : Fin ρ.count)

/-- The class of a vector in the window of radius `b`. -/
def windowClass : (Fin (ρ.size j) → LaurentSeries k) →ₗ[k] (ρ.Slots j b → k) :=
  (LinearMap.funLeft k k ULift.down).comp (LaurentSeries.truncate b)

/-- Coefficients of a class. -/
theorem windowClass_apply (v : Fin (ρ.size j) → LaurentSeries k) (p : ρ.Slots j b) :
    windowClass ρ b j v p = (v p.down.1).coeff ((p.down.2.1 : ℤ) - b) :=
  rfl

/-- The vectors in the kernel of the class below the window lie in the upper bound. -/
theorem mem_bound_of_windowClass_eq_zero {v : Fin (ρ.size j) → LaurentSeries k}
    (hv : v ∈ bound (-b : ℤ)) (h : windowClass ρ b j v = 0) : v ∈ bound (b : ℤ) := by
  intro a m hm
  rcases lt_or_ge m (-b : ℤ) with hm' | hm'
  · exact hv a m hm'
  · have := congrFun h ⟨a, ⟨(m + b).toNat, by omega⟩⟩
    rwa [windowClass_apply, show (((m + b).toNat : ℕ) : ℤ) - b = m by omega] at this

/-- The classes of the vectors of the upper bound vanish. -/
theorem windowClass_eq_zero {v : Fin (ρ.size j) → LaurentSeries k} (hv : v ∈ bound (b : ℤ)) :
    windowClass ρ b j v = 0 :=
  funext fun p => hv p.down.1 _ (by omega)

/-- Membership in the window of a loop. -/
theorem windowClass_mem_window_iff {b : ℕ} {γ : LoopGroup k H k} (hγ : ρ.IsBounded b γ)
    {v : Fin (ρ.size j) → LaurentSeries k} (hv : v ∈ bound (-b : ℤ)) :
    windowClass ρ b j v ∈ ρ.window b γ j ↔ ρ.matrix γ⁻¹ j *ᵥ v ∈ bound 0 := by
  have hband : InBand b ((bound 0).map (mulVecLinear (ρ.matrix γ j))) :=
    inBand_map (by simp) (matrix_mul_inv ρ γ j).1
      ((matrix_mem_degreeGE ρ hγ j).1)
      ((matrix_mem_degreeGE ρ hγ j).2) ⟨le_refl _, le_refl _⟩
  rw [← mem_map_mulVecLinear_iff (matrix_mul_inv ρ γ j).1 (matrix_mul_inv ρ γ j).2,
    hband.mem_iff, and_iff_right hv, ← map_window_down ρ hγ]
  refine ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
  rintro ⟨w, hw, e⟩
  have hwv : w = windowClass ρ b j v := funext fun p => congrFun e p.down
  exact hwv ▸ hw

/-- The vectors of `g t⁻¹ k[t⁻¹]ⁿ` without terms of degree below `-b`. -/
def translatedPolar : Submodule k (Fin (ρ.size j) → LaurentSeries k) where
  carrier := {w | w ∈ bound (-b : ℤ) ∧
    ∀ a (m : ℤ), 0 ≤ m → ((ρ.matrix g⁻¹ j *ᵥ w) a).coeff m = 0}
  add_mem' hv hw := ⟨add_mem hv.1 hw.1, fun a m hm => by
    simp [Matrix.mulVec_add, hv.2 a m hm, hw.2 a m hm]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' c w hw := ⟨Submodule.smul_mem _ c hw.1, fun a m hm => by
    have h := congrFun ((mulVecLinear (ρ.matrix g⁻¹ j)).map_smul c w) a
    rw [mulVecLinear_apply, mulVecLinear_apply] at h
    rw [h, Pi.smul_apply, HahnSeries.coeff_smul, hw.2 a m hm, smul_zero]⟩

/-- The classes in the window of the vectors of `g t⁻¹ k[t⁻¹]ⁿ`. -/
def oppositeClasses : Submodule k (ρ.Slots j b → k) :=
  (translatedPolar ρ g b j).map (windowClass ρ b j)

variable {g b} {N : ℕ}

/-- A vector of `g t⁻¹ k[t⁻¹]ⁿ` is determined by its class. -/
theorem eq_zero_of_windowClass (hg : ρ.IsBounded N g) (hN : N ≤ b)
    {w : Fin (ρ.size j) → LaurentSeries k} (hw : w ∈ translatedPolar ρ g b j)
    (h : windowClass ρ b j w = 0) : w = 0 := by
  have h0 : ρ.matrix g⁻¹ j *ᵥ w = 0 := funext fun a => HahnSeries.ext <| funext fun m => by
    rcases lt_or_ge m 0 with hm | hm
    · exact LaurentSeries.mulVec_mem_bound (q := (0 : ℤ))
        ((matrix_mem_degreeGE ρ hg j).2) (by omega)
        (mem_bound_of_windowClass_eq_zero ρ b j hw.1 h) a m hm
    · simpa using hw.2 a m hm
  have := congrArg (ρ.matrix g j *ᵥ ·) h0
  simpa [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).1] using this

variable (g b) in
/-- A linear map recovering a vector of `g t⁻¹ k[t⁻¹]ⁿ` from its class. -/
def oppositeLift (hg : ρ.IsBounded N g) (hN : N ≤ b) :
    (ρ.Slots j b → k) →ₗ[k] (Fin (ρ.size j) → LaurentSeries k) :=
  (translatedPolar ρ g b j).subtype.comp
    (LinearMap.exists_leftInverse_of_injective
      ((windowClass ρ b j).comp (translatedPolar ρ g b j).subtype)
      (LinearMap.ker_eq_bot'.2 fun w hw =>
        Subtype.ext (eq_zero_of_windowClass ρ j hg hN w.2 hw))).choose

/-- Its values lie in `g t⁻¹ k[t⁻¹]ⁿ`. -/
theorem oppositeLift_mem (hg : ρ.IsBounded N g) (hN : N ≤ b) (z : ρ.Slots j b → k) :
    oppositeLift ρ g b j hg hN z ∈ translatedPolar ρ g b j :=
  Subtype.prop _

/-- It recovers the classes. -/
theorem windowClass_oppositeLift (hg : ρ.IsBounded N g) (hN : N ≤ b) {z : ρ.Slots j b → k}
    (hz : z ∈ oppositeClasses ρ g b j) :
    windowClass ρ b j (oppositeLift ρ g b j hg hN z) = z := by
  obtain ⟨w, hw, rfl⟩ := hz
  have h := LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective
    ((windowClass ρ b j).comp (translatedPolar ρ g b j).subtype)
    (LinearMap.ker_eq_bot'.2 fun w hw =>
      Subtype.ext (eq_zero_of_windowClass ρ j hg hN w.2 hw))).choose_spec ⟨w, hw⟩
  exact congrArg (fun v => windowClass ρ b j (Subtype.val v)) h

/-- The window of `g` and the classes of `g t⁻¹ k[t⁻¹]ⁿ` are complements. -/
theorem isCompl_window_oppositeClasses (hg : ρ.IsBounded N g) (hN : N ≤ b) :
    IsCompl (ρ.window b g j) (oppositeClasses ρ g b j) := by
  have hgb : ρ.IsBounded b g := fun j a c m hm => hg j a c m (by omega)
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun z _ => ?_)⟩
  · rintro z hz ⟨w, hw, rfl⟩
    have h1 := (windowClass_mem_window_iff ρ j hgb hw.1).1 hz
    have h0 : ρ.matrix g⁻¹ j *ᵥ w = 0 := funext fun a => HahnSeries.ext <| funext fun m => by
      rcases lt_or_ge m 0 with hm | hm
      · exact h1 a m hm
      · simpa using hw.2 a m hm
    have := congrArg (ρ.matrix g j *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).1, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    simp [this]
  · let v := windowVec b fun q => z ⟨q⟩
    have hv : v ∈ bound (-b : ℤ) := windowVec_mem_bound _
    have hvz : windowClass ρ b j v = z := funext fun p =>
      congrFun (truncate_windowVec fun q => z ⟨q⟩) p.down
    let w : Fin (ρ.size j) → LaurentSeries k := fun a =>
      HahnSeries.truncLTLinearMap (Γ := ℤ) k 0 ((ρ.matrix g⁻¹ j *ᵥ v) a)
    have hp : ρ.matrix g⁻¹ j *ᵥ v - w ∈ bound 0 := fun a m hm => by simp [w, hm]
    have hgp : ρ.matrix g j *ᵥ (ρ.matrix g⁻¹ j *ᵥ v - w) ∈ bound (-b : ℤ) :=
      LaurentSeries.mulVec_mem_bound ((matrix_mem_degreeGE ρ hg j).1) (by omega) hp
    rw [← hvz, show v = ρ.matrix g j *ᵥ (ρ.matrix g⁻¹ j *ᵥ v - w) + ρ.matrix g j *ᵥ w by
      rw [Matrix.mulVec_sub, sub_add_cancel, Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).1,
        Matrix.one_mulVec], map_add]
    refine Submodule.add_mem_sup ((windowClass_mem_window_iff ρ j hgb hgp).2 ?_) ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rwa [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).2, Matrix.one_mulVec]
    · have : ρ.matrix g j *ᵥ w = v - ρ.matrix g j *ᵥ (ρ.matrix g⁻¹ j *ᵥ v - w) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).1, Matrix.one_mulVec,
          sub_sub_cancel]
      rw [this]
      exact sub_mem hv hgp
    · intro a m hm
      rw [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).2, Matrix.one_mulVec]
      simp [w, not_lt.2 hm]

variable {ρ}

/-- **The loop of a window in the translate of the opposite big cell**: its columns are those of
`g` less the recovered differences to the projections; `g⁻¹` times it and its inverse lie in `k[t⁻¹]`. -/
theorem exists_loop_of_window {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hg : ρ.IsBounded N g) (hN : N ≤ b) {γ : LoopGroup k H k} (hγ : ρ.IsBounded b γ)
    (hdisj : ∀ j, Disjoint (ρ.window b γ j) (oppositeClasses ρ g b j))
    (p : ∀ j, Fin (ρ.size j) → ρ.Slots j b → k) (hp : ∀ j c, p j c ∈ ρ.window b γ j)
    (hq : ∀ j c, windowClass ρ b j (fun a => ρ.matrix g j a c) - p j c ∈
      oppositeClasses ρ g b j) :
    ∃ y : LoopGroup k H k, γ⁻¹ * y ∈ (ArcGroup.toLoopGroup k H k).range ∧
      (∀ j a c, ρ.matrix (g⁻¹ * y) j a c ∈ polarSubalgebra k ∧
        ρ.matrix (g⁻¹ * y)⁻¹ j a c ∈ polarSubalgebra k) ∧
      ∀ j a c, ρ.matrix y j a c = ρ.matrix g j a c -
        oppositeLift ρ g b j hg hN (windowClass ρ b j (fun a => ρ.matrix g j a c) - p j c) a := by
  classical
  let v : ∀ j, Fin (ρ.size j) → Fin (ρ.size j) → LaurentSeries k := fun j c =>
    oppositeLift ρ g b j hg hN (windowClass ρ b j (fun a => ρ.matrix g j a c) - p j c)
  have hv : ∀ j c, v j c ∈ translatedPolar ρ g b j := fun j c => oppositeLift_mem ρ j hg hN _
  let h : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k) := fun j =>
    Matrix.of fun a c => (1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k)) a c -
      (ρ.matrix g⁻¹ j *ᵥ v j c) a
  have hgh : ∀ j a c, (ρ.matrix g j * h j) a c = ρ.matrix g j a c - v j c a := fun j a c => by
    have e : ρ.matrix g j *ᵥ (ρ.matrix g⁻¹ j *ᵥ v j c) = v j c := by
      rw [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).1, Matrix.one_mulVec]
    rw [← congrFun e a]
    simp [Matrix.mul_apply, h, Matrix.mulVec, dotProduct, Matrix.one_apply, mul_sub,
      Finset.sum_sub_distrib]
  -- the columns lie in the lattice of `γ`
  have hint : ∀ j a c, (ρ.matrix (g⁻¹ * γ)⁻¹ j * h j) a c ∈ degreeGE 0 := fun j a c => by
    set u := fun a => ρ.matrix g j a c - v j c a
    have hgcol : (fun a => ρ.matrix g j a c) ∈ bound (-b : ℤ) := fun a =>
      degreeGE_anti (by omega) ((matrix_mem_degreeGE ρ hg j).1 a c)
    have hu : u ∈ bound (-b : ℤ) := sub_mem hgcol (hv j c).1
    have hclass : windowClass ρ b j u = p j c := by
      change windowClass ρ b j ((fun a => ρ.matrix g j a c) - v j c) = _
      rw [map_sub, windowClass_oppositeLift ρ j hg hN (hq j c), sub_sub_cancel]
    have h1 := (windowClass_mem_window_iff ρ j hγ hu).1 (hclass ▸ hp j c) a
    rw [_root_.mul_inv_rev, inv_inv, ρ.matrix_mul, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hgh]
    exact h1
  -- the lattice meets the polar vectors only in zero
  have htr : ∀ j (w : Fin (ρ.size j) → LaurentSeries k),
      (∀ a (m : ℤ), 0 ≤ m → (w a).coeff m = 0) →
      (∀ a, (ρ.matrix (g⁻¹ * γ)⁻¹ j *ᵥ w) a ∈ degreeGE 0) → w = 0 := fun j w hw hw' => by
    rw [_root_.mul_inv_rev, inv_inv, ρ.matrix_mul, ← Matrix.mulVec_mulVec] at hw'
    have hint : ρ.matrix γ⁻¹ j *ᵥ (ρ.matrix g j *ᵥ w) ∈ bound 0 := hw'
    have hb' : ρ.matrix g j *ᵥ w ∈ bound (-b : ℤ) := by
      have := LaurentSeries.mulVec_mem_bound (q := (-b : ℤ))
        ((matrix_mem_degreeGE ρ hγ j).1) (by omega) hint
      rwa [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).1, Matrix.one_mulVec] at this
    have hmem : ρ.matrix g j *ᵥ w ∈ translatedPolar ρ g b j := ⟨hb', fun a m hm => by
      rw [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).2, Matrix.one_mulVec]
      exact hw a m hm⟩
    have h0 := Submodule.disjoint_def.1 (hdisj j) _
      ((windowClass_mem_window_iff ρ j hγ hb').2 hint) ⟨_, hmem, rfl⟩
    have := congrArg (ρ.matrix g⁻¹ j *ᵥ ·) (eq_zero_of_windowClass ρ j hg hN hmem h0)
    simpa [Matrix.mulVec_mulVec, (matrix_mul_inv ρ _ _).2] using this
  obtain ⟨y, hy, hpol, harc⟩ := exists_loop_of_bigCell hμ (g⁻¹ * γ) h
    (fun j a c m hm => by simp [h, (hv j c).2 a m hm]) hint htr
  refine ⟨g * y, ?_, fun j a c => ?_, fun j a c => ?_⟩
  · rw [← _root_.mul_assoc]
    rwa [_root_.mul_inv_rev, inv_inv] at harc
  · rw [inv_mul_cancel_left]
    refine ⟨fun m hm => ?_, hpol j a c⟩
    have hone : ((1 : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k)) a c).coeff m =
        0 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp [hm.ne']
    rw [hy]
    simp [h, (hv j c).2 a m hm.le, hone]
  · rw [ρ.matrix_mul, hy, hgh]

end SatakePackage.LanglandsSatake
