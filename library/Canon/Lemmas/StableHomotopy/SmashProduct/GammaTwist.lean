import Canon.Lemmas.StableHomotopy.SignThom.GammaTwist
import Canon.Lemmas.StableHomotopy.SmashProduct.Basic
import Canon.Lemmas.StableHomotopy.SmashProduct.LoopSwap
import Canon.Lemmas.StableHomotopy.SmashProduct.RoundSphere

/-!
# The twist by `1 - σ` is the smash product with the Thom spectrum

For every `ℤ/2`-spectrum `X` the twist `X^γ` is, in `ho Sh_{ℤ/2}`, the smash product of `X` with the
Thom spectrum `S^γ` of the virtual bundle `γ = 1 - σ` over the projective spaces.

## Main statements

* `GSpectrum.nonempty_iso_gammaTwist_smashProduct`
-/

open CategoryTheory GenLoop
open scoped unitInterval

noncomputable section

namespace GSpectrum

open SignThom

/-- The exchange of the loops out of `S¹` and out of `S^σ`. -/
def signLoopSwap (Y : GSpectrum.{0} ℤˣ) : Y.loop.signLoop ⟶ Y.signLoop.loop :=
  Hom.mk (X := Y.loop.signLoop) (Y := Y.signLoop.loop) Y.toSequentialSpectrum.loopSwap
    fun _ _ _ => rfl

variable (X : GSpectrum.{0} ℤˣ)

/-- The spectrum of the round spheres with the trivial action. -/
abbrev rounds : GSpectrum.{0} ℤˣ := (trivial ℤˣ).obj roundSpectrum

/-- The map `X ∧ T_m → Ω^σ (X ∧ S^{m+1})` that splits the vectors of `ℝ^{m+1}` along a line. -/
def smashEval (m : ℕ) : X.smashLevel signThom m ⟶ (X.smashLevel rounds m).signLoop :=
  Hom.mk (X := X.smashLevel signThom m) (Y := (X.smashLevel rounds m).signLoop)
    (X.toSequentialSpectrum.smashLoop (eval m) (eval_collar m))
    fun _ g => Quot.ind fun r => Path.ext (funext fun t =>
      congrArg (Quot.mk _) (Prod.ext rfl (eval_act g t r.2)))

/-- The map `Ω^σ (X ∧ S^{m+1}) → Ω Ω^σ (X ∧ S^{m+2})`. -/
def signLoopRound (m : ℕ) : (X.smashLevel rounds m).signLoop ⟶
    (X.smashLevel rounds (m + 1)).signLoop.loop :=
  signLoopMap (X.smashLevelMap rounds m) ≫ signLoopSwap _

theorem smashEval_signLoopRound (m : ℕ) : X.smashEval m ≫ X.signLoopRound m =
    X.smashLevelMap signThom m ≫ loopMap (X.smashEval (m + 1)) :=
  hom_ext (SequentialSpectrum.hom_ext fun _ => Quot.ind fun r => Path.ext (funext fun s =>
    Path.ext (funext fun t => congrArg (Quot.mk _) (Prod.ext rfl (eval_structMap s t r.2).symm))))

theorem borelWeakEquivalences_signLoopRound (m : ℕ) :
    borelWeakEquivalences ℤˣ (X.signLoopRound m) :=
  SequentialSpectrum.weakEquivalences.comp_mem _ _
    ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2
      (X.toSequentialSpectrum.weakEquivalences_smashLoop_roundSpectrum m))
    (SequentialSpectrum.weakEquivalences_loopSwap _)

/-- The map `X ∧ S^{m+1} → X ∧ T_{m+1}` onto the tangent space at a point. -/
def smashBack (m : ℕ) : (X.smashLevel rounds m).toSequentialSpectrum ⟶
    (X.smashLevel signThom (m + 1)).toSequentialSpectrum :=
  X.toSequentialSpectrum.smashMap (back m) (by rintro _ rfl; exact back_base m)

theorem smashEval_eq_one (m : ℕ) (n : ℤ) (z) (h : (X.smashEval m).hom.homotopyGroupMap n z = 1) :
    (X.smashLevelMap signThom m).hom.homotopyGroupMap n z = 1 := by
  have hb (p) (hp : p ∈ collar base) : (back m).comp (eval m) p = base :=
    (congrArg (back m) (eval_collar m p hp)).trans (back_base m)
  have h₁ := X.toSequentialSpectrum.homotopyGroupMap_smashLoop_eq
    (signThom.toSequentialSpectrum.structMap_collar m) hb (structMap_homotopicRel m) n
  have h₂ : X.toSequentialSpectrum.smashLoop ((back m).comp (eval m)) hb =
      (X.smashEval m).hom ≫ SequentialSpectrum.loopMap (X.smashBack m) :=
    SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl
  refine (DFunLike.congr_fun (h₁.trans (congrArg (fun f => f.homotopyGroupMap n) h₂)) z).trans ?_
  exact (SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ _ _).trans
    ((congrArg _ h).trans (map_one _))

theorem exists_smashEval_eq (m : ℕ) (n : ℤ) (z) : ∃ w,
    (X.smashEval (m + 1)).hom.homotopyGroupMap n w =
      (X.smashLevelMap rounds m).hom.homotopyGroupMap n z := by
  let κ : C(I × RoundSphere m, RoundSphere (m + 1)) :=
    (eval (m + 1)).comp ⟨fun p => (σ p.1, back m p.2), by fun_prop⟩
  have hκ (p) (hp : p ∈ collar (SignThom.round 1 : RoundSphere m)) : κ p = SignThom.round 1 :=
    eval_collar (m + 1) (σ p.1, back m p.2) (by
      rcases hp with h | h | h
      · exact Or.inr (Or.inl ((congrArg σ h).trans unitInterval.symm_zero))
      · exact Or.inl ((congrArg σ h).trans unitInterval.symm_one)
      · exact Or.inr (Or.inr ((congrArg (back m) h).trans (back_base m))))
  have h₁ := X.toSequentialSpectrum.homotopyGroupMap_smashLoop_eq
    (roundSpectrum.structMap_collar m) hκ (roundSpectrum_structMap_homotopicRel m) n
  have h₂ : X.toSequentialSpectrum.smashLoop κ hκ = (X.smashBack m ≫
      (X.smashEval (m + 1)).hom) ≫ SequentialSpectrum.loopInv _ :=
    SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl
  refine ⟨((X.smashBack m).homotopyGroupMap n z)⁻¹, ?_⟩
  refine Eq.trans ?_
    (DFunLike.congr_fun (h₁.trans (congrArg (fun f => f.homotopyGroupMap n) h₂)) z).symm
  refine Eq.trans ?_ (SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ _ _).symm
  refine Eq.trans ?_ (SequentialSpectrum.homotopyGroupMap_loopInv _ _ _).symm
  refine (map_inv _ _).trans (congrArg _ ?_)
  exact (SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ _ _).symm

theorem exists_loopMap_smashEval_eq (m : ℕ) (n : ℤ) (z) : ∃ w,
    (loopMap (X.smashEval (m + 1))).hom.homotopyGroupMap n w =
      (X.signLoopRound m).hom.homotopyGroupMap n z := by
  obtain ⟨w, hw⟩ := SequentialSpectrum.exists_loopMap_eq (X.exists_smashEval_eq m) n z
  refine ⟨w⁻¹, (map_inv _ _).trans ((congrArg _ hw).trans ?_)⟩
  refine Eq.trans ?_ (SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ _ _).symm
  exact (SequentialSpectrum.homotopyGroupMap_loopSwap _ _ _).symm

theorem iterateLoopMap_smashEval (m : ℕ) :
    iterateLoopMap m (X.smashEval m) ≫ iterateLoopMap m (X.signLoopRound m) =
      iterateLoopMap m (X.smashLevelMap signThom m) ≫
        iterateLoopMap (m + 1) (X.smashEval (m + 1)) :=
  (iterateLoopMap_comp m _ _).symm.trans
    ((congrArg _ (X.smashEval_signLoopRound m)).trans (iterateLoopMap_comp m _ _))

/-- The map from `X ∧ T`, for the Thom spectrum `T` of `1 - σ`, to the homotopy colimit of the
spectra `Ω^m Ω^σ (X ∧ S^{m+1})`. -/
def smashSignThomHom : X.smashProduct signThom ⟶
    diagonal (fun m => loop^[m] (X.smashLevel rounds m).signLoop)
      fun m => iterateLoopMap m (X.signLoopRound m) :=
  diagonalMap (fun m => iterateLoopMap m (X.smashEval m)) X.iterateLoopMap_smashEval

theorem borelWeakEquivalences_smashSignThomHom :
    borelWeakEquivalences ℤˣ X.smashSignThomHom :=
  SequentialSpectrum.weakEquivalences_diagonalMap _
    (fun m => congrArg Hom.hom (X.iterateLoopMap_smashEval m))
    (fun m => iterateLoopMap_eq_one m (X.smashEval_eq_one m))
    fun m => exists_iterateLoopMap_eq m (X.exists_loopMap_smashEval_eq m)

/-- The map from the twist `X^γ = Ω^σ (X ∧ S¹)` to the homotopy colimit of the spectra
`Ω^m Ω^σ (X ∧ S^{m+1})`. -/
def gammaTwistHom : X.gammaTwist ⟶
    diagonal (fun m => loop^[m] (X.smashLevel rounds m).signLoop)
      fun m => iterateLoopMap m (X.signLoopRound m) :=
  signLoopMap (Hom.mk (X := X.suspension) (Y := X.smashLevel rounds 0)
    X.toSequentialSpectrum.smashCircle fun _ _ => Quot.ind fun _ => rfl) ≫
      toDiagonal (E := fun m => loop^[m] (X.smashLevel rounds m).signLoop)
        fun m => iterateLoopMap m (X.signLoopRound m)

theorem borelWeakEquivalences_gammaTwistHom : borelWeakEquivalences ℤˣ X.gammaTwistHom := by
  have h₁ := (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
    X.toSequentialSpectrum.weakEquivalences_smashCircle
  have h₂ : SequentialSpectrum.weakEquivalences (SequentialSpectrum.toDiagonal
      (E := fun m => (loop^[m] (X.smashLevel rounds m).signLoop).toSequentialSpectrum)
      fun m => (iterateLoopMap m (X.signLoopRound m)).hom) :=
    SequentialSpectrum.weakEquivalences_toDiagonal fun m =>
      borelWeakEquivalences_iterateLoopMap m (X.borelWeakEquivalences_signLoopRound m)
  exact SequentialSpectrum.weakEquivalences.comp_mem _ _ h₁ h₂

/-- In `ho Sh_{ℤ/2}` the twist `X^γ` of a `ℤ/2`-spectrum `X` is the smash product of `X` with the
Thom spectrum of the virtual bundle `γ = 1 - σ`. -/
theorem nonempty_iso_gammaTwist_smashProduct :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj X.gammaTwist ≅
      (toBorelHomotopyCategory ℤˣ).obj (X.smashProduct signThom)) := by
  have := (borelWeakEquivalences ℤˣ).Q_inverts _ X.borelWeakEquivalences_gammaTwistHom
  have := (borelWeakEquivalences ℤˣ).Q_inverts _ X.borelWeakEquivalences_smashSignThomHom
  exact ⟨asIso ((borelWeakEquivalences ℤˣ).Q.map X.gammaTwistHom) ≪≫
    (asIso ((borelWeakEquivalences ℤˣ).Q.map X.smashSignThomHom)).symm⟩

end GSpectrum
