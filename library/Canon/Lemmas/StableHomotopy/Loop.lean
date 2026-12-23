import Canon.Lemmas.StableHomotopy.BinaryProduct
import Canon.Lemmas.StableHomotopy.PathSpectrum
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# The loop spectrum

For a spectrum `Z` the loop spectrum `ΩZ` has the loop spaces `Ω(Z_n)`, with the structure maps of
`Z` applied at each time of a loop.  Concatenation of loops is a map of spectra `ΩZ × ΩZ → ΩZ`,
reversal of loops a map `ΩZ → ΩZ`; concatenation is associative up to homotopy of maps of
spectra, the constant loop is a right unit up to homotopy and the reversed loop a right inverse
up to homotopy.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace Path

variable {W : Type*} [TopologicalSpace W] {w : W}

/-- Loops composed with a family `Φ (r, ·)` of self-maps of the interval that send the end points
to end points, as a map in the loop and in the parameter `r` of the family. -/
def loopReparam (Φ : C(I × I, I)) (h₀ : ∀ r, Φ (r, 0) = 0 ∨ Φ (r, 0) = 1)
    (h₁ : ∀ r, Φ (r, 1) = 0 ∨ Φ (r, 1) = 1) : C(Path w w × I, Path w w) where
  toFun q :=
    { toFun := fun t => q.1 (Φ (q.2, t))
      continuous_toFun := q.1.continuous.comp
        (Φ.continuous.comp (continuous_const.prodMk continuous_id))
      source' := by rcases h₀ q.2 with h | h <;> simp [h]
      target' := by rcases h₁ q.2 with h | h <;> simp [h] }
  continuous_toFun := Path.continuous_uncurry_iff.1 <| continuous_eval.comp
    ((continuous_fst.comp continuous_fst).prodMk (Φ.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

/-- The reparametrised loop at a time is the loop at the reparametrised time. -/
@[simp]
theorem loopReparam_apply (Φ : C(I × I, I)) (h₀ h₁) (p : Path w w) (r t : I) :
    loopReparam Φ h₀ h₁ (p, r) t = p (Φ (r, t)) := rfl

/-- The identity path of the interval, from `0` to `1`. -/
def idPath : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩

/-- The identity path of the interval is the identity map. -/
@[simp]
theorem idPath_apply (t : I) : idPath t = t := rfl

/-- The straight-line homotopy from the identity of the interval to a self-map `f` fixing the end
points, as a map of the square to the interval. -/
def reparamFamily (f : I → I) (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) : C(I × I, I) :=
  ⟨fun x => Path.Homotopy.reparam idPath f hf hf₀ hf₁ x,
    (Path.Homotopy.reparam idPath f hf hf₀ hf₁).continuous⟩

/-- The straight-line homotopy starts at the identity of the interval. -/
theorem reparamFamily_zero (f : I → I) (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (t : I) : reparamFamily f hf hf₀ hf₁ (0, t) = t :=
  (Path.Homotopy.reparam idPath f hf hf₀ hf₁).apply_zero t

/-- The straight-line homotopy ends at the given self-map of the interval. -/
theorem reparamFamily_one (f : I → I) (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (t : I) : reparamFamily f hf hf₀ hf₁ (1, t) = f t :=
  (Path.Homotopy.reparam idPath f hf hf₀ hf₁).apply_one t

/-- The straight-line homotopy fixes the end point `0` of the interval. -/
theorem reparamFamily_source (f : I → I) (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (r : I) : reparamFamily f hf hf₀ hf₁ (r, 0) = 0 :=
  Path.Homotopy.source (Path.Homotopy.reparam idPath f hf hf₀ hf₁) r

/-- The straight-line homotopy fixes the end point `1` of the interval. -/
theorem reparamFamily_target (f : I → I) (hf : Continuous f) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (r : I) : reparamFamily f hf hf₀ hf₁ (r, 1) = 1 :=
  Path.Homotopy.target (Path.Homotopy.reparam idPath f hf hf₀ hf₁) r

/-- The contraction of the loop "identity path followed by its reverse" of the interval, as a map
of the square to the interval. -/
def foldFamily : C(I × I, I) :=
  ⟨fun x => Path.Homotopy.reflTransSymm idPath x, (Path.Homotopy.reflTransSymm idPath).continuous⟩

/-- The contraction starts at the constant map to `0`. -/
theorem foldFamily_zero (t : I) : foldFamily (0, t) = 0 :=
  (Path.Homotopy.reflTransSymm idPath).apply_zero t

/-- The contraction ends at the identity path of the interval followed by its reverse. -/
theorem foldFamily_one (t : I) : foldFamily (1, t) = (idPath.trans idPath.symm) t :=
  (Path.Homotopy.reflTransSymm idPath).apply_one t

/-- The contraction sends the end point `0` of the interval to `0` at all times. -/
theorem foldFamily_source (r : I) : foldFamily (r, 0) = 0 :=
  Path.Homotopy.source (Path.Homotopy.reflTransSymm idPath) r

/-- The contraction sends the end point `1` of the interval to `0` at all times. -/
theorem foldFamily_target (r : I) : foldFamily (r, 1) = 0 :=
  Path.Homotopy.target (Path.Homotopy.reflTransSymm idPath) r

/-- A path composed with "the identity path of the interval followed by its reverse" is the path
followed by its reverse. -/
theorem apply_idPath_trans_symm {x y : W} (p : Path x y) (t : I) :
    p ((idPath.trans idPath.symm) t) = (p.trans p.symm) t := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

end Path

namespace SequentialSpectrum

variable (Z : SequentialSpectrum.{u})

/-- The loop spectrum `ΩZ`: its `n`-th space is the space of loops of `Z_n` at the base point,
based at the constant loop; its structure maps apply those of `Z` at each time of a loop. -/
abbrev loop : SequentialSpectrum.{u} where
  space n := Path (Z.base n) (Z.base n)
  base n := Path.refl (Z.base n)
  structMap n :=
    { toFun := fun q =>
        { toFun := fun t => Z.structMap n (q.1, q.2 t)
          continuous_toFun := (Z.structMap n).continuous.comp
            (continuous_const.prodMk q.2.continuous)
          source' := by rw [q.2.source]; exact Z.structMap_base n q.1
          target' := by rw [q.2.target]; exact Z.structMap_base n q.1 }
      continuous_toFun := Path.continuous_uncurry_iff.1 <| (Z.structMap n).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk (continuous_eval.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) }
  structMap_zero n p := Path.ext (funext fun t => Z.structMap_zero n (p t))
  structMap_one n p := Path.ext (funext fun t => Z.structMap_one n (p t))
  structMap_base n s := Path.ext (funext fun _ => Z.structMap_base n s)

/-- The structure maps of the loop spectrum apply those of the spectrum at each time. -/
@[simp]
theorem loop_structMap_apply (n : ℕ) (s : I) (p : Path (Z.base n) (Z.base n)) (t : I) :
    (Z.loop.structMap n (s, p) : Path (Z.base (n + 1)) (Z.base (n + 1))) t =
      Z.structMap n (s, p t) := rfl

variable {Z} {Z' : SequentialSpectrum.{u}}

/-- The map of loop spectra induced by a map of spectra: composition of loops with the map. -/
def loopMap (j : Z ⟶ Z') : Z.loop ⟶ Z'.loop where
  app n :=
    { toFun := fun p =>
        { toFun := fun t => Hom.app j n (p t)
          continuous_toFun := (Hom.app j n).continuous.comp p.continuous
          source' := by rw [p.source]; exact j.app_base n
          target' := by rw [p.target]; exact j.app_base n }
      continuous_toFun := Path.continuous_uncurry_iff.1 <| (Hom.app j n).continuous.comp
        continuous_eval }
  app_base n := Path.ext (funext fun _ => j.app_base n)
  app_structMap n s p := Path.ext (funext fun t => j.app_structMap n s (p t))

/-- The map of loop spectra composes the loops with the map. -/
@[simp]
theorem loopMap_app_apply (j : Z ⟶ Z') (n : ℕ) (p : Path (Z.base n) (Z.base n)) (t : I) :
    (Hom.app (loopMap j) n p : Path (Z'.base n) (Z'.base n)) t = Hom.app j n (p t) := rfl

variable (Z)

/-- The unique map from the point spectrum to a spectrum. -/
def fromPoint : point.{u} ⟶ Z where
  app n := ⟨fun _ => Z.base n, continuous_const⟩
  app_base _ := rfl
  app_structMap n s _ := (Z.structMap_base n s).symm

/-- Concatenation of loops, a map of spectra `ΩZ × ΩZ → ΩZ`. -/
def loopMul : prod Z.loop Z.loop ⟶ Z.loop where
  app _ := ⟨fun q => q.1.trans q.2, Path.continuous_trans⟩
  app_base _ := Path.refl_trans_refl
  app_structMap n s q := Path.ext (funext fun t => by
    show ((Z.loop.structMap n (s, q.1) : Path (Z.base (n + 1)) (Z.base (n + 1))).trans
      (Z.loop.structMap n (s, q.2) : Path (Z.base (n + 1)) (Z.base (n + 1)))) t =
        Z.structMap n (s, (q.1.trans q.2) t)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl)

/-- Concatenation of loops, levelwise. -/
@[simp]
theorem loopMul_app_apply (n : ℕ) (p q : Path (Z.base n) (Z.base n)) :
    Hom.app (loopMul Z) n (p, q) = p.trans q := rfl

variable {Z} in
/-- The map of loop spectra induced by a map of spectra commutes with concatenation of loops. -/
theorem loopMul_loopMap (j : Z ⟶ Z') :
    loopMul Z ≫ loopMap j =
      prodLift (prodFst _ _ ≫ loopMap j) (prodSnd _ _ ≫ loopMap j) ≫ loopMul Z' :=
  hom_ext fun n q => Path.ext (funext fun t => by
    show Hom.app j n ((q.1.trans q.2) t) =
      ((Hom.app (loopMap j) n q.1 : Path (Z'.base n) (Z'.base n)).trans
        (Hom.app (loopMap j) n q.2 : Path (Z'.base n) (Z'.base n))) t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl)

/-- Reversal of loops, a map of spectra `ΩZ → ΩZ`. -/
def loopInv : Z.loop ⟶ Z.loop where
  app _ := ⟨fun p => p.symm, Path.continuous_symm⟩
  app_base _ := Path.refl_symm
  app_structMap _ _ _ := Path.ext (funext fun _ => rfl)

/-- Reversal of loops, levelwise. -/
@[simp]
theorem loopInv_app_apply (n : ℕ) (p : Path (Z.base n) (Z.base n)) :
    Hom.app (loopInv Z) n p = p.symm := rfl

/-- The structure maps of the loop spectrum commute with concatenation of loops. -/
theorem loop_structMap_trans (n : ℕ) (s : I) (p q : Path (Z.base n) (Z.base n)) :
    (Z.loop.structMap n (s, p.trans q) : Path (Z.base (n + 1)) (Z.base (n + 1))) =
      (Z.loop.structMap n (s, p) : Path (Z.base (n + 1)) (Z.base (n + 1))).trans
        (Z.loop.structMap n (s, q)) :=
  ((loopMul Z).app_structMap n s (p, q)).symm

/-- The constant loop is a right unit for the concatenation of loops, up to homotopy of maps of
spectra: the identity of `ΩZ` is homotopic to "concatenate with the constant loop". -/
def loopMulReflHomotopy :
    Homotopy (𝟙 Z.loop) (prodLift (𝟙 Z.loop) (toPoint Z.loop ≫ fromPoint Z.loop) ≫ loopMul Z) :=
  Homotopy.ofLevelwise
    (fun _ => Path.loopReparam
      (Path.reparamFamily (fun t => ⟨Path.Homotopy.transReflReparamAux t,
        Path.Homotopy.transReflReparamAux_mem_I t⟩) (by fun_prop)
        (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
        (Subtype.ext Path.Homotopy.transReflReparamAux_one))
      (fun r => Or.inl (Path.reparamFamily_source _ _ _ _ r))
      (fun r => Or.inr (Path.reparamFamily_target _ _ _ _ r)))
    (fun _ _ => Path.ext (funext fun _ => rfl))
    (fun _ _ _ _ => Path.ext (funext fun _ => rfl))
    (fun _ p => Path.ext (funext fun t => congrArg p (Path.reparamFamily_zero _ _ _ _ t)))
    (fun _ p => Path.ext (funext fun t =>
      (congrArg p (Path.reparamFamily_one _ _ _ _ t)).trans
        (congrArg (fun q : Path _ _ => q t) (Path.Homotopy.trans_refl_reparam p)).symm))

/-- The reversed loop is a right inverse for the concatenation of loops, up to homotopy of maps
of spectra: the constant map is homotopic to "concatenate with the reversed loop". -/
def loopMulInvHomotopy :
    Homotopy (toPoint Z.loop ≫ fromPoint Z.loop)
      (prodLift (𝟙 Z.loop) (loopInv Z) ≫ loopMul Z) :=
  Homotopy.ofLevelwise
    (fun _ => Path.loopReparam Path.foldFamily
      (fun r => Or.inl (Path.foldFamily_source r)) (fun r => Or.inl (Path.foldFamily_target r)))
    (fun _ _ => Path.ext (funext fun _ => rfl))
    (fun _ _ _ _ => Path.ext (funext fun _ => rfl))
    (fun _ p => Path.ext (funext fun t =>
      (congrArg p (Path.foldFamily_zero t)).trans p.source))
    (fun _ p => Path.ext (funext fun t =>
      (congrArg p (Path.foldFamily_one t)).trans (Path.apply_idPath_trans_symm p t)))

/-- Concatenation of loops is associative up to homotopy of maps of spectra
`(ΩZ × ΩZ) × ΩZ → ΩZ`. -/
def loopMulAssocHomotopy :
    Homotopy
      (prodLift (prodFst _ _ ≫ prodFst _ _)
        (prodLift (prodFst _ _ ≫ prodSnd _ _) (prodSnd _ _) ≫ loopMul Z) ≫ loopMul Z)
      (prodLift (prodLift (prodFst _ _ ≫ prodFst _ _) (prodFst _ _ ≫ prodSnd _ _) ≫ loopMul Z)
        (prodSnd (prod Z.loop Z.loop) Z.loop) ≫ loopMul Z) :=
  Homotopy.ofLevelwise
    (fun n => (Path.loopReparam
      (Path.reparamFamily (fun t => ⟨Path.Homotopy.transAssocReparamAux t,
        Path.Homotopy.transAssocReparamAux_mem_I t⟩) (by fun_prop)
        (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
        (Subtype.ext Path.Homotopy.transAssocReparamAux_one))
      (fun r => Or.inl (Path.reparamFamily_source _ _ _ _ r))
      (fun r => Or.inr (Path.reparamFamily_target _ _ _ _ r))).comp
        ⟨fun x : ((Path (Z.base n) (Z.base n) × Path (Z.base n) (Z.base n)) ×
            Path (Z.base n) (Z.base n)) × I => (x.1.1.1.trans (x.1.1.2.trans x.1.2), x.2),
          (Path.continuous_trans.comp (((continuous_fst.comp continuous_fst).comp
            continuous_fst).prodMk (Path.continuous_trans.comp
              (((continuous_snd.comp continuous_fst).comp continuous_fst).prodMk
                (continuous_snd.comp continuous_fst))))).prodMk continuous_snd⟩)
    (fun n r => Path.ext (funext fun t => by
      show ((Path.refl (Z.base n)).trans ((Path.refl (Z.base n)).trans (Path.refl (Z.base n)))) _
        = Z.base n
      rw [Path.refl_trans_refl, Path.refl_trans_refl]
      rfl))
    (fun n s x r => Path.ext (funext fun t => by
      show ((Z.loop.structMap n (s, x.1.1) : Path (Z.base (n + 1)) (Z.base (n + 1))).trans
          ((Z.loop.structMap n (s, x.1.2) : Path (Z.base (n + 1)) (Z.base (n + 1))).trans
            (Z.loop.structMap n (s, x.2)))) _ =
        Z.structMap n (s, (x.1.1.trans (x.1.2.trans x.2)) _)
      rw [← loop_structMap_trans, ← loop_structMap_trans]
      rfl))
    (fun n x => Path.ext (funext fun t =>
      congrArg (x.1.1.trans (x.1.2.trans x.2)) (Path.reparamFamily_zero _ _ _ _ t)))
    (fun n x => Path.ext (funext fun t =>
      (congrArg (x.1.1.trans (x.1.2.trans x.2)) (Path.reparamFamily_one _ _ _ _ t)).trans
        (congrArg (fun q : Path _ _ => q t)
          (Path.Homotopy.trans_assoc_reparam x.1.1 x.1.2 x.2)).symm))

end SequentialSpectrum
