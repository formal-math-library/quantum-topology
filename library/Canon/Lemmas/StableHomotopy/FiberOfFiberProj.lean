import Canon.Lemmas.StableHomotopy.FiberInvariance
import Canon.Lemmas.StableHomotopy.FiberSequence
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrp

/-!
# The homotopy fibre of the projection of a homotopy fibre

For a map of spectra `f : X → Y`, a point of the homotopy fibre of `fiberProj f : fiber f → X` is a
point `x` of `X`, a path `γ` from `f x` to the base point and a path `δ` from `x` to the base
point. The loop `γ⁻¹ * fδ` gives a map to `ΩY`, and this map is a weak equivalence: the homotopy
fibre sequence rotates.

## Main results

* `SequentialSpectrum.fiberFiberProjToLoop`: the map `fiber (fiberProj f) → ΩY`.
* `SequentialSpectrum.weakEquivalences_fiberFiberProjToLoop`: it is a weak equivalence.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace SequentialSpectrum

/-- The constant loop is a left unit for the concatenation of loops, up to homotopy of maps of
spectra. -/
def loopReflMulHomotopy (Z : SequentialSpectrum.{u}) :
    Homotopy (𝟙 Z.loop) (prodLift (toPoint Z.loop ≫ fromPoint Z.loop) (𝟙 Z.loop) ≫ loopMul Z) :=
  Homotopy.ofLevelwise
    (fun _ => Path.loopReparam
      (Path.reparamFamily ((Path.refl (0 : I)).trans Path.idPath) (Path.continuous _)
        (Path.source _) (Path.target _))
      (fun r => Or.inl (Path.reparamFamily_source _ _ _ _ r))
      (fun r => Or.inr (Path.reparamFamily_target _ _ _ _ r)))
    (fun _ _ => Path.ext (funext fun _ => rfl))
    (fun _ _ _ _ => Path.ext (funext fun _ => rfl))
    (fun _ p => Path.ext (funext fun t => congrArg p (Path.reparamFamily_zero _ _ _ _ t)))
    (fun n p => Path.ext (funext fun t => by
      refine (congrArg p (Path.reparamFamily_one _ _ _ _ t)).trans ?_
      show p (((Path.refl (0 : I)).trans Path.idPath) t) = ((Path.refl (Z.base n)).trans p) t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact p.source
      · rfl))

variable {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y)

/-- The map `fiber (fiberProj f) → ΩY` that sends a point `x` with paths `γ` from `f x` and `δ`
from `x` to the base points to the loop `γ⁻¹ * fδ`. -/
def fiberFiberProjToLoop : fiber (fiberProj f) ⟶ Y.loop where
  app n :=
    let a : (fiber (fiberProj f)).space n → Y.space n := fun q => Hom.app f n q.1.1.1.1
    let γ : ∀ q : (fiber (fiberProj f)).space n, Path (a q) (Y.base n) := fun q =>
      ⟨q.1.1.1.2, q.1.1.2.1, q.1.1.2.2⟩
    let δ : ∀ q : (fiber (fiberProj f)).space n, Path (a q) (Y.base n) := fun q =>
      ⟨(Hom.app f n).comp q.1.2, congrArg (Hom.app f n) q.2.1,
        (congrArg (Hom.app f n) q.2.2).trans (f.app_base n)⟩
    { toFun := fun q => (γ q).symm.trans (δ q)
      continuous_toFun := Path.continuous_uncurry_iff.1 <|
        Path.trans_continuous_family _
          (Path.symm_continuous_family γ (continuous_eval.comp
            (((continuous_snd.comp continuous_subtype_val).comp ((continuous_fst.comp
              continuous_subtype_val).comp continuous_fst)).prodMk continuous_snd)))
          _ ((Hom.app f n).continuous.comp (continuous_eval.comp
            (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
              continuous_snd))) }
  app_base n := Path.ext (funext fun t => by
    refine (Path.trans_apply _ _ t).trans ?_
    split_ifs
    · rfl
    · exact f.app_base n)
  app_structMap n s q := Path.ext (funext fun t => by
    refine (Path.trans_apply _ _ t).trans ?_
    refine Eq.trans ?_ (congrArg (fun y => Y.structMap n (s, y)) (Path.trans_apply _ _ t)).symm
    split_ifs
    · rfl
    · exact f.app_structMap n s _)

/-- A loop of `Y` as a point of `fiber (fiberProj f)`: its image in `fiber f` with the constant
path of `X`. -/
def loopToFiberFiberProj : Y.loop ⟶ fiber (fiberProj f) where
  app n := ⟨fun w => ⟨(Hom.app (fiberIncl f) n w, ContinuousMap.const I (X.base n)), rfl, rfl⟩,
    Continuous.subtype_mk ((Hom.app (fiberIncl f) n).continuous.prodMk continuous_const) _⟩
  app_base _ := rfl
  app_structMap n s w := ContinuousMap.MappingFiber.ext
    ((fiberIncl f).app_structMap n s w) fun _ => (X.structMap_base n s).symm

/-- The loop followed by the projection to `fiber f` is its inclusion there. -/
theorem loopToFiberFiberProj_fiberProj :
    loopToFiberFiberProj f ≫ fiberProj (fiberProj f) = fiberIncl f := rfl

/-- A loop goes to its reverse followed by the constant loop. -/
theorem loopToFiberFiberProj_toLoop :
    loopToFiberFiberProj f ≫ fiberFiberProjToLoop f =
      loopInv Y ≫ prodLift (𝟙 Y.loop) (toPoint Y.loop ≫ fromPoint Y.loop) ≫ loopMul Y :=
  hom_ext fun n w => Path.ext (funext fun t => by
    refine (Path.trans_apply _ _ t).trans (Eq.trans ?_ (Path.trans_apply _ _ t).symm)
    split_ifs
    · rfl
    · exact f.app_base n)

/-- A loop of `X` goes to the constant loop followed by its image. -/
theorem fiberIncl_toLoop :
    fiberIncl (fiberProj f) ≫ fiberFiberProjToLoop f =
      loopMap f ≫ prodLift (toPoint Y.loop ≫ fromPoint Y.loop) (𝟙 Y.loop) ≫ loopMul Y :=
  hom_ext fun n w => Path.ext (funext fun t => by
    refine (Path.trans_apply _ _ t).trans (Eq.trans ?_ (Path.trans_apply _ _ t).symm)
    split_ifs <;> rfl)

/-- Maps of spectra that agree in the homotopy category agree on homotopy groups. -/
theorem homotopyGroupMap_eq_of_map_eq {A B : SequentialSpectrum.{u}} {a b : A ⟶ B}
    (h : toHomotopyCategory.map a = toHomotopyCategory.map b) (n : ℤ) (z : A.homotopyGroup n) :
    a.homotopyGroupMap n z = b.homotopyGroupMap n z :=
  congrArg (fun φ : toHomotopyCategory.obj A ⟶ toHomotopyCategory.obj B =>
    ((hoHomotopyGroupCommGrp n).map φ).hom z) h

/-- The map `fiber (fiberProj f) → ΩY` is a weak equivalence. -/
theorem weakEquivalences_fiberFiberProjToLoop :
    weakEquivalences (fiberFiberProjToLoop f) := by
  intro n
  set r := (fiberFiberProjToLoop f).homotopyGroupMap n with hr
  have hg : ∀ w, r ((loopToFiberFiberProj f).homotopyGroupMap n w) =
      (loopInv Y).homotopyGroupMap n w := fun w => by
    rw [hr, ← Hom.homotopyGroupMap_comp, loopToFiberFiberProj_toLoop, Hom.homotopyGroupMap_comp]
    exact (homotopyGroupMap_eq_of_map_eq (loopMulReflHomotopy Y).eq_in_ho n _).symm.trans
      (Hom.homotopyGroupMap_id _ _)
  have hv : ∀ v, r ((fiberIncl (fiberProj f)).homotopyGroupMap n v) =
      (loopMap f).homotopyGroupMap n v := fun v => by
    rw [hr, ← Hom.homotopyGroupMap_comp, fiberIncl_toLoop, Hom.homotopyGroupMap_comp]
    exact (homotopyGroupMap_eq_of_map_eq (loopReflMulHomotopy Y).eq_in_ho n _).symm.trans
      (Hom.homotopyGroupMap_id _ _)
  have hinv : ∀ w, (loopInv Y).homotopyGroupMap n ((loopInv Y).homotopyGroupMap n w) = w :=
    fun w => by
      rw [← Hom.homotopyGroupMap_comp, show loopInv Y ≫ loopInv Y = 𝟙 Y.loop from
        hom_ext fun _ p => Path.symm_symm p, Hom.homotopyGroupMap_id]
  refine ⟨(injective_iff_map_eq_one _).2 fun z hz => ?_,
    fun w => ⟨_, (hg _).trans (hinv w)⟩⟩
  obtain ⟨w, hw⟩ := exists_homotopyGroupMap_fiberIncl_eq f n
    ((fiberProj (fiberProj f)).homotopyGroupMap n z)
    (homotopyGroupMap_fiberProj_comp (fiberProj f) n z)
  have hp : (fiberProj (fiberProj f)).homotopyGroupMap n
      (z * ((loopToFiberFiberProj f).homotopyGroupMap n w)⁻¹) = 1 := by
    rw [map_mul, map_inv, ← Hom.homotopyGroupMap_comp (loopToFiberFiberProj f),
      loopToFiberFiberProj_fiberProj, hw, mul_inv_cancel]
  obtain ⟨v, hvz⟩ := exists_homotopyGroupMap_fiberIncl_eq (fiberProj f) n _ hp
  have h1 : (loopMap f).homotopyGroupMap n v = ((loopInv Y).homotopyGroupMap n w)⁻¹ := by
    rw [← hv, hvz, map_mul, map_inv, hg, show r z = 1 from hz, one_mul]
  have h2 : (fiberProj (fiberProj f)).homotopyGroupMap n z = 1 := by
    rw [← hw]
    refine (congrArg _ ?_).trans (homotopyGroupMap_loopMap_comp f n
      ((loopInv X).homotopyGroupMap n v⁻¹))
    rw [← Hom.homotopyGroupMap_comp, show loopInv X ≫ loopMap f = loopMap f ≫ loopInv Y from
      hom_ext fun _ _ => Path.ext (funext fun _ => rfl), Hom.homotopyGroupMap_comp, map_inv,
      h1, inv_inv, hinv]
  obtain ⟨v', rfl⟩ := exists_homotopyGroupMap_fiberIncl_eq (fiberProj f) n z h2
  have h3 : (loopMap f).homotopyGroupMap n v' = 1 := (hv v').symm.trans hz
  obtain ⟨v'', rfl⟩ := (X.loopHomotopyGroupEquiv n).symm.surjective v'
  obtain ⟨u, hu⟩ := exists_homotopyGroupMap_fiberProj_eq f (n + 1) v'' (by
    have h4 := loopHomotopyGroupEquiv_homotopyGroupMap f n ((X.loopHomotopyGroupEquiv n).symm v'')
    rw [MulEquiv.apply_symm_apply, h3, map_one] at h4
    exact h4.symm)
  subst hu
  exact fiberBoundary_homotopyGroupMap (fiberProj f) n u

end SequentialSpectrum

end
