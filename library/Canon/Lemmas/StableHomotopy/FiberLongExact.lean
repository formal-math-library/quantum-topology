import Canon.Lemmas.StableHomotopy.FiberExact
import Canon.Lemmas.StableHomotopy.SphereShiftClasses

/-!
# The long exact sequence of classes of maps into a fibre sequence of spectra

For a map of spectra `f : X → Y` with homotopy fibre `fiber f` and every spectrum `B`, the
sequence of groups of classes of maps in the homotopy category `ho S`

`[B, ΩX] → [B, ΩY] → [B, fiber f] → [B, X] → [B, Y]`

is exact.  Exactness at `[B, X]` is in `Canon.Lemmas.StableHomotopy.FiberExact`; this file proves
exactness at `[B, fiber f]` and at `[B, ΩY]`.  A map `A → fiber f` whose projection to `X` is
null-homotopic is deformed into a map through `ΩY`: the point moves along the null-homotopy
while its path is extended by the image of the track.  A map `A → ΩY` that is null-homotopic in
`fiber f` is homotopic to the image of the loops of `X` traced by the null-homotopy: the square
of the null-homotopy is swept by segments.

With the bijections `[B ∧ S¹, Z] ≃ [B, ΩZ]` of the adjunction between suspension and loops the
sequence reads `[B ∧ S¹, X] → [B ∧ S¹, Y] → [B, fiber f] → [B, X] → [B, Y]`, with the connecting
homomorphism `SequentialSpectrum.connecting` in the middle.

## Main results

* `SequentialSpectrum.exists_comp_map_fiberIncl_eq_iff`: exactness at `[B, fiber f]`.
* `SequentialSpectrum.exists_comp_map_loopMap_eq_iff`: exactness at `[B, ΩY]`.
* `SequentialSpectrum.connecting`, `SequentialSpectrum.connecting_eq_zero_iff`,
  `SequentialSpectrum.exists_connecting_eq_iff`: the connecting homomorphism
  `[B ∧ S¹, Y] → [B, fiber f]`, its kernel and its image.
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace SequentialSpectrum

variable {A X Y : SequentialSpectrum.{u}} {f : X ⟶ Y}

section Deform

variable (q : A ⟶ fiber f) (N : Homotopy (q ≫ fiberProj f) 0)

/-- For a map `q : A → fiber f` with a null-homotopy of its projection to `X`, the path of `q a`
reversed ends where the image under `f` of the track of `a` in the null-homotopy starts. -/
theorem deformPair_aux (n : ℕ) (a : A.space n) :
    (Hom.app q n a).1.2 (unitInterval.symm 1) = Hom.app f n (Hom.app N.hom n a 0) := by
  rw [unitInterval.symm_one]
  exact (Hom.app q n a).2.1.trans (congrArg (Hom.app f n)
    (congrArg (fun φ : A ⟶ X => Hom.app φ n a) N.eval_zero).symm)

/-- For a map `q : A → fiber f` with a null-homotopy of its projection to `X`, the pair of
composable paths of a point `a`: the path of `q a` reversed, from the base point to the image of
the projection of `q a`, and the image under `f` of the track of `a` in the null-homotopy. -/
def deformPair (n : ℕ) : C(A.space n, ContinuousMap.ComposablePaths (Y.space n)) :=
  ⟨fun a => ⟨((Hom.app q n a).1.2.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
      (Hom.app f n).comp (Hom.app N.hom n a)), deformPair_aux q N n a⟩,
    Continuous.subtype_mk (((ContinuousMap.continuous_precomp _).comp (continuous_snd.comp
      (continuous_subtype_val.comp (Hom.app q n).continuous))).prodMk
        ((ContinuousMap.continuous_postcomp (Hom.app f n)).comp (Hom.app N.hom n).continuous)) _⟩

/-- The path in `Y_n` of the deformation of a point `a` at the time `s`: from the image under
`f` of the point of the track of `a` at the time `s`, back along the image of the track, and
then along the path of `q a` to the base point. -/
def deformPath (n : ℕ) : C(A.space n × I, C(I, Y.space n)) :=
  (⟨fun p => p.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
      ContinuousMap.continuous_precomp _⟩ : C(C(I, Y.space n), C(I, Y.space n))).comp
    ((ContinuousMap.concatSpeed (Y.space n)).comp
      ⟨fun p => (deformPair q N n p.1, p.2),
        ((deformPair q N n).continuous.comp continuous_fst).prodMk continuous_snd⟩)

/-- The path of the deformation at the time `s`, evaluated at `t`: for `(1 - t) (1 + s) ≤ 1` the
point of the path of `q a` at the time `1 - (1 - t) (1 + s)`, and else the image under `f` of the
point of the track of `a` at the time `(1 - t) (1 + s) - 1`. -/
theorem deformPath_apply (n : ℕ) (a : A.space n) (s t : I) :
    deformPath q N n (a, s) t =
      if ((unitInterval.symm t : I) : ℝ) * (1 + s) ≤ 1 then
        (Hom.app q n a).1.2 (unitInterval.symm
          (Set.projIcc 0 1 zero_le_one (((unitInterval.symm t : I) : ℝ) * (1 + s))))
      else Hom.app f n (Hom.app N.hom n a
        (Set.projIcc 0 1 zero_le_one (((unitInterval.symm t : I) : ℝ) * (1 + s) - 1))) := rfl

/-- The path of the deformation at the time `s` starts at the image under `f` of the point of the
track of `a` at the time `s`. -/
theorem deformPath_apply_zero (n : ℕ) (a : A.space n) (s : I) :
    deformPath q N n (a, s) 0 = Hom.app f n (Hom.app N.hom n a s) := by
  show ContinuousMap.concatSpeed _ (deformPair q N n a, s) (unitInterval.symm 0) = _
  rw [unitInterval.symm_zero, ContinuousMap.concatSpeed_apply_one]
  rfl

/-- The path of the deformation at the time `s` ends at the base point of `Y_n`. -/
theorem deformPath_apply_one (n : ℕ) (a : A.space n) (s : I) :
    deformPath q N n (a, s) 1 = Y.base n := by
  show ContinuousMap.concatSpeed _ (deformPair q N n a, s) (unitInterval.symm 1) = _
  rw [unitInterval.symm_one, ContinuousMap.concatSpeed_apply_zero]
  show (Hom.app q n a).1.2 (unitInterval.symm 0) = _
  rw [unitInterval.symm_zero]
  exact (Hom.app q n a).2.2

/-- At the time `0` the path of the deformation is the path of `q a`. -/
theorem deformPath_zero (n : ℕ) (a : A.space n) (t : I) :
    deformPath q N n (a, 0) t = (Hom.app q n a).1.2 t := by
  show ContinuousMap.concatSpeed _ (deformPair q N n a, 0) (unitInterval.symm t) = _
  rw [ContinuousMap.concatSpeed_zero]
  show (Hom.app q n a).1.2 (unitInterval.symm (unitInterval.symm t)) = _
  rw [unitInterval.symm_symm]

/-- The paths of the deformation of the base point are constant at the base point. -/
theorem deformPath_base (n : ℕ) (s t : I) : deformPath q N n (A.base n, s) t = Y.base n := by
  rw [deformPath_apply]
  split_ifs
  · exact congrArg (fun z : (fiber f).space n => z.1.2 _) (q.app_base n)
  · exact (congrArg (Hom.app f n)
      (congrArg (fun p : C(I, X.space n) => p _) (N.hom.app_base n))).trans (f.app_base n)

/-- The paths of the deformation commute with the structure maps of the spectra. -/
theorem deformPath_structMap (n : ℕ) (u : I) (a : A.space n) (s t : I) :
    deformPath q N (n + 1) (A.structMap n (u, a), s) t =
      Y.structMap n (u, deformPath q N n (a, s) t) := by
  rw [deformPath_apply, deformPath_apply]
  split_ifs
  · exact congrArg (fun z : (fiber f).space (n + 1) => z.1.2 _) (q.app_structMap n u a)
  · exact (congrArg (Hom.app f (n + 1)) (congrArg (fun p : C(I, X.space (n + 1)) => p _)
      (N.hom.app_structMap n u a))).trans (f.app_structMap n u _)

/-- The loops of `Y` at the end of the deformation of a map `q : A → fiber f` along a
null-homotopy of its projection to `X`: a point `a` goes to the loop that runs back along the
image under `f` of the track of `a` and then along the path of `q a`. -/
def deformLoop : A ⟶ Y.loop where
  app n := ⟨fun a => ⟨deformPath q N n (a, 1),
      (deformPath_apply_zero q N n a 1).trans ((congrArg (Hom.app f n)
        (congrArg (fun φ : A ⟶ X => Hom.app φ n a) N.eval_one)).trans (f.app_base n)),
      deformPath_apply_one q N n a 1⟩,
    continuous_induced_rng.2 ((deformPath q N n).continuous.comp
      (continuous_id.prodMk continuous_const))⟩
  app_base n := Path.ext (funext fun t => deformPath_base q N n 1 t)
  app_structMap n u a := Path.ext (funext fun t => deformPath_structMap q N n u a 1 t)

/-- A map `q : A → fiber f` whose projection to `X` is null-homotopic is homotopic to a map
through the loop spectrum of `Y`: the point moves along the null-homotopy while the path is
extended by the image of the track. -/
def deformHomotopy : Homotopy q (deformLoop q N ≫ fiberIncl f) :=
  Homotopy.ofLevelwise
    (fun n => ⟨fun p => ⟨(Hom.app N.hom n p.1 p.2, deformPath q N n p),
        deformPath_apply_zero q N n p.1 p.2, deformPath_apply_one q N n p.1 p.2⟩,
      Continuous.subtype_mk ((continuous_eval.comp (((Hom.app N.hom n).continuous.comp
        continuous_fst).prodMk continuous_snd)).prodMk (deformPath q N n).continuous) _⟩)
    (fun n r => ContinuousMap.MappingFiber.ext
      (congrArg (fun p : C(I, X.space n) => p r) (N.hom.app_base n))
      fun t => deformPath_base q N n r t)
    (fun n u a r => ContinuousMap.MappingFiber.ext
      (congrArg (fun p : C(I, X.space (n + 1)) => p r) (N.hom.app_structMap n u a))
      fun t => deformPath_structMap q N n u a r t)
    (fun n a => ContinuousMap.MappingFiber.ext
      (congrArg (fun φ : A ⟶ X => Hom.app φ n a) N.eval_zero)
      fun t => deformPath_zero q N n a t)
    (fun n a => ContinuousMap.MappingFiber.ext
      (congrArg (fun φ : A ⟶ X => Hom.app φ n a) N.eval_one) fun _ => rfl)

end Deform

variable (f)

/-- The composite `ΩY → fiber f → X` is zero in the homotopy category. -/
theorem map_fiberIncl_comp_map :
    toHomotopyCategory.map (fiberIncl f) ≫ toHomotopyCategory.map (fiberProj f) = 0 := by
  rw [← Functor.map_comp, fiberIncl_fiberProj]
  exact map_toPoint_comp _

/-- The sequence `[B, ΩY] → [B, fiber f] → [B, X]` of classes of maps in the homotopy category
is exact at `[B, fiber f]`: a class of maps `B → fiber f` whose composite with the projection to
`X` is zero is the composite of a class of maps `B → ΩY` with the inclusion of the loops. -/
theorem exists_comp_map_fiberIncl_eq {B : SequentialSpectrum.{u}}
    (ψ : HomotopyClasses B (fiber f)) (h : ψ ≫ toHomotopyCategory.map (fiberProj f) = 0) :
    ∃ ω : HomotopyClasses B Y.loop, ω ≫ toHomotopyCategory.map (fiberIncl f) = ψ := by
  obtain ⟨ρ, rfl⟩ := Roof.exists_toHom_eq ψ
  obtain ⟨A', t, ht, ⟨N⟩⟩ :=
    (ρ.comp (fiberProj f)).exists_homotopy_zero ((ρ.toHom_comp (fiberProj f)).trans h)
  have N' : Homotopy ((t ≫ ρ.fwd) ≫ fiberProj f) 0 := N
  refine ⟨(⟨A', t ≫ ρ.back, weakEquivalences.comp_mem _ _ ht ρ.back_mem,
    deformLoop (t ≫ ρ.fwd) N'⟩ : Roof B Y.loop).toHom, ?_⟩
  rw [← Roof.toHom_comp]
  refine Eq.trans ?_ (Roof.toHom_eq_of_step (Roof.Step.refine ρ.back ρ.back_mem ρ.fwd t ht)).symm
  exact congrArg (Localization.Construction.wInv (t ≫ ρ.back)
    (weakEquivalences.comp_mem _ _ ht ρ.back_mem) ≫ ·) (deformHomotopy (t ≫ ρ.fwd) N').eq_in_ho.symm

/-- A class of maps `B → fiber f` is the composite of a class of maps `B → ΩY` with the
inclusion of the loops if and only if its composite with the projection to `X` is zero. -/
theorem exists_comp_map_fiberIncl_eq_iff {B : SequentialSpectrum.{u}}
    (ψ : HomotopyClasses B (fiber f)) :
    (∃ ω : HomotopyClasses B Y.loop, ω ≫ toHomotopyCategory.map (fiberIncl f) = ψ) ↔
      ψ ≫ toHomotopyCategory.map (fiberProj f) = 0 :=
  ⟨fun ⟨ω, hω⟩ => by
    rw [← hω, Category.assoc, map_fiberIncl_comp_map, Limits.comp_zero],
    exists_comp_map_fiberIncl_eq f ψ⟩

section Track

variable {f} (l : A ⟶ Y.loop) (N : Homotopy (l ≫ fiberIncl f) 0)

/-- For a map `l : A → ΩY` with a null-homotopy of its composite with the inclusion of the loops
in `fiber f`, the loops of `X` that the points of `A` trace in the null-homotopy. -/
def trackLoop : A ⟶ X.loop where
  app n := ⟨fun a => ⟨(ContinuousMap.MappingFiber.proj (Hom.app f n)).comp (Hom.app N.hom n a),
      congrArg (fun φ : A ⟶ fiber f => (Hom.app φ n a).1.1) N.eval_zero,
      congrArg (fun φ : A ⟶ fiber f => (Hom.app φ n a).1.1) N.eval_one⟩,
    continuous_induced_rng.2 (show Continuous fun a =>
        (ContinuousMap.MappingFiber.proj (Hom.app f n)).comp (Hom.app N.hom n a) from
      (ContinuousMap.continuous_postcomp _).comp (Hom.app N.hom n).continuous)⟩
  app_base n := Path.ext (funext fun s =>
    congrArg (fun p : C(I, (fiber f).space n) => (p s).1.1) (N.hom.app_base n))
  app_structMap n w a := Path.ext (funext fun s =>
    congrArg (fun p : C(I, (fiber f).space (n + 1)) => (p s).1.1) (N.hom.app_structMap n w a))

/-- The point at the time `r` of the path of the point at the time `s` of the track of `a` in
the null-homotopy, as a function of `a`, `s` and `r`. -/
def trackSquare (n : ℕ) : C((A.space n × I) × I, Y.space n) :=
  ⟨fun p => (Hom.app N.hom n p.1.1 p.1.2).1.2 p.2,
    continuous_eval.comp (((continuous_snd.comp continuous_subtype_val).comp
      (continuous_eval.comp (((Hom.app N.hom n).continuous.comp
        (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst)))).prodMk
          continuous_snd)⟩

/-- On the side `s = 0` the square of `a` is the loop `l a`. -/
theorem trackSquare_zero_left (n : ℕ) (a : A.space n) (r : I) :
    trackSquare l N n ((a, 0), r) = Hom.app l n a r :=
  congrArg (fun φ : A ⟶ fiber f => (Hom.app φ n a).1.2 r) N.eval_zero

/-- On the side `s = 1` the square of `a` is constant at the base point. -/
theorem trackSquare_one_left (n : ℕ) (a : A.space n) (r : I) :
    trackSquare l N n ((a, 1), r) = Y.base n :=
  congrArg (fun φ : A ⟶ fiber f => (Hom.app φ n a).1.2 r) N.eval_one

/-- On the side `r = 0` the square of `a` is the image under `f` of the track of `a` in `X`. -/
theorem trackSquare_zero_right (n : ℕ) (a : A.space n) (s : I) :
    trackSquare l N n ((a, s), 0) = Hom.app f n (Hom.app N.hom n a s).1.1 :=
  (Hom.app N.hom n a s).2.1

/-- On the side `r = 1` the square of `a` is constant at the base point. -/
theorem trackSquare_one_right (n : ℕ) (a : A.space n) (s : I) :
    trackSquare l N n ((a, s), 1) = Y.base n :=
  (Hom.app N.hom n a s).2.2

/-- The square of the base point is constant at the base point. -/
theorem trackSquare_base (n : ℕ) (s r : I) : trackSquare l N n ((A.base n, s), r) = Y.base n :=
  congrArg (fun p : C(I, (fiber f).space n) => (p s).1.2 r) (N.hom.app_base n)

/-- The squares commute with the structure maps of the spectra. -/
theorem trackSquare_structMap (n : ℕ) (w : I) (a : A.space n) (s r : I) :
    trackSquare l N (n + 1) ((A.structMap n (w, a), s), r) =
      Y.structMap n (w, trackSquare l N n ((a, s), r)) :=
  congrArg (fun p : C(I, (fiber f).space (n + 1)) => (p s).1.2 r) (N.hom.app_structMap n w a)

/-- The end point at the time `u` of the segments that sweep the square from its lower side to
its left side: it runs along the right side and then along the upper side. -/
def sweepEnd : C(I, I × I) :=
  ⟨fun u => (Set.projIcc 0 1 zero_le_one (2 - 2 * (u : ℝ)),
      Set.projIcc 0 1 zero_le_one (2 * (u : ℝ))),
    ((continuous_projIcc (h := zero_le_one)).comp
      (continuous_const.sub (continuous_const.mul continuous_subtype_val))).prodMk
      ((continuous_projIcc (h := zero_le_one)).comp
        (continuous_const.mul continuous_subtype_val))⟩

/-- At the time `0` the end point of the sweeping segment is the corner `(1, 0)`. -/
theorem sweepEnd_zero : sweepEnd 0 = (1, 0) := by
  refine Prod.ext ?_ ?_
  · exact Set.projIcc_of_right_le zero_le_one (by norm_num)
  · exact Set.projIcc_of_le_left zero_le_one (by norm_num)

/-- At the time `1` the end point of the sweeping segment is the corner `(0, 1)`. -/
theorem sweepEnd_one : sweepEnd 1 = (0, 1) := by
  refine Prod.ext ?_ ?_
  · exact Set.projIcc_of_le_left zero_le_one (by norm_num)
  · exact Set.projIcc_of_right_le zero_le_one (by norm_num)

/-- The end point of the sweeping segment lies on the right side or on the upper side of the
square. -/
theorem sweepEnd_eq_one (u : I) : (sweepEnd u).1 = 1 ∨ (sweepEnd u).2 = 1 := by
  rcases le_total (u : ℝ) (1 / 2) with h | h
  · exact Or.inl (Set.projIcc_of_right_le zero_le_one (by linarith))
  · exact Or.inr (Set.projIcc_of_right_le zero_le_one (by linarith))

/-- The homotopy of loops of `Y` from the image under `f` of the track of a point to its loop:
the square of the null-homotopy is swept by segments from the corner. -/
def trackHomotopy : Homotopy (trackLoop l N ≫ loopMap f) l :=
  Homotopy.ofLevelwise
    (fun n => ⟨fun p => ⟨⟨fun τ => trackSquare l N n
          ((p.1, τ * (sweepEnd p.2).1), τ * (sweepEnd p.2).2),
        (trackSquare l N n).continuous.comp (((continuous_const.prodMk
          (continuous_id.mul continuous_const)).prodMk (continuous_id.mul continuous_const)))⟩,
        by
          show trackSquare l N n ((p.1, 0 * (sweepEnd p.2).1), 0 * (sweepEnd p.2).2) = _
          rw [zero_mul, zero_mul, trackSquare_zero_left]
          exact (Hom.app l n p.1).source,
        by
          show trackSquare l N n ((p.1, 1 * (sweepEnd p.2).1), 1 * (sweepEnd p.2).2) = _
          rw [one_mul, one_mul]
          rcases sweepEnd_eq_one p.2 with h | h
          · rw [h, trackSquare_one_left]
          · rw [h, trackSquare_one_right]⟩,
      continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _
        ((trackSquare l N n).continuous.comp ((((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.mul (continuous_fst.comp (sweepEnd.continuous.comp
            (continuous_snd.comp continuous_fst))))).prodMk
              (continuous_snd.mul (continuous_snd.comp (sweepEnd.continuous.comp
                (continuous_snd.comp continuous_fst))))))))⟩)
    (fun n r => Path.ext (funext fun τ => trackSquare_base l N n _ _))
    (fun n w a r => Path.ext (funext fun τ => trackSquare_structMap l N n w a _ _))
    (fun n a => Path.ext (funext fun τ => by
      show trackSquare l N n ((a, τ * (sweepEnd 0).1), τ * (sweepEnd 0).2) = _
      rw [sweepEnd_zero, mul_one, mul_zero, trackSquare_zero_right]
      rfl))
    (fun n a => Path.ext (funext fun τ => by
      show trackSquare l N n ((a, τ * (sweepEnd 1).1), τ * (sweepEnd 1).2) = _
      rw [sweepEnd_one, mul_one, mul_zero, trackSquare_zero_left]))

end Track

/-- The composite `ΩX → ΩY → fiber f` is null-homotopic: a loop of `X` moves along itself while
the image of its remaining part is the path. -/
def loopMapFiberInclHomotopy : Homotopy (loopMap f ≫ fiberIncl f) 0 :=
  Homotopy.ofLevelwise
    (fun n => ⟨fun p => ⟨(p.1 p.2,
          ContinuousMap.tailPath ((Hom.app f n).comp p.1.toContinuousMap, p.2)),
        ContinuousMap.tailPath_apply_zero _ _,
        (ContinuousMap.tailPath_apply_one _ _).trans
          ((congrArg (Hom.app f n) p.1.target).trans (f.app_base n))⟩,
      have hc : Continuous fun p : Path (X.base n) (X.base n) × I => p.1.toContinuousMap :=
        continuous_induced_dom.comp continuous_fst
      Continuous.subtype_mk ((continuous_eval.comp (hc.prodMk continuous_snd)).prodMk
        (ContinuousMap.tailPath.continuous.comp
          (((ContinuousMap.continuous_postcomp (Hom.app f n)).comp hc).prodMk
            continuous_snd))) _⟩)
    (fun n _ => ContinuousMap.MappingFiber.ext rfl fun _ => f.app_base n)
    (fun n w _ _ => ContinuousMap.MappingFiber.ext rfl fun _ => f.app_structMap n w _)
    (fun n p => ContinuousMap.MappingFiber.ext p.source
      fun t => congrArg (fun δ : C(I, Y.space n) => δ t) (ContinuousMap.tailPath_zero _))
    (fun n p => ContinuousMap.MappingFiber.ext p.target
      fun t => (ContinuousMap.tailPath_one_apply _ t).trans
        ((congrArg (Hom.app f n) p.target).trans (f.app_base n)))

/-- The composite `ΩX → ΩY → fiber f` is zero in the homotopy category. -/
theorem map_loopMap_comp_map_fiberIncl :
    toHomotopyCategory.map (loopMap f) ≫ toHomotopyCategory.map (fiberIncl f) = 0 := by
  rw [← Functor.map_comp, (loopMapFiberInclHomotopy f).eq_in_ho, Functor.map_zero]

/-- The sequence `[B, ΩX] → [B, ΩY] → [B, fiber f]` of classes of maps in the homotopy category
is exact at `[B, ΩY]`: a class of maps `B → ΩY` whose composite with the inclusion of the loops
in the homotopy fibre is zero is the composite of a class of maps `B → ΩX` with the map of loop
spectra induced by `f`. -/
theorem exists_comp_map_loopMap_eq {B : SequentialSpectrum.{u}}
    (ω : HomotopyClasses B Y.loop) (h : ω ≫ toHomotopyCategory.map (fiberIncl f) = 0) :
    ∃ v : HomotopyClasses B X.loop, v ≫ toHomotopyCategory.map (loopMap f) = ω := by
  obtain ⟨ρ, rfl⟩ := Roof.exists_toHom_eq ω
  obtain ⟨A', t, ht, ⟨N⟩⟩ :=
    (ρ.comp (fiberIncl f)).exists_homotopy_zero ((ρ.toHom_comp (fiberIncl f)).trans h)
  have N' : Homotopy ((t ≫ ρ.fwd) ≫ fiberIncl f) 0 := N
  refine ⟨(⟨A', t ≫ ρ.back, weakEquivalences.comp_mem _ _ ht ρ.back_mem,
    trackLoop (t ≫ ρ.fwd) N'⟩ : Roof B X.loop).toHom, ?_⟩
  rw [← Roof.toHom_comp]
  refine Eq.trans ?_ (Roof.toHom_eq_of_step (Roof.Step.refine ρ.back ρ.back_mem ρ.fwd t ht)).symm
  exact congrArg (Localization.Construction.wInv (t ≫ ρ.back)
    (weakEquivalences.comp_mem _ _ ht ρ.back_mem) ≫ ·) (trackHomotopy (t ≫ ρ.fwd) N').eq_in_ho

/-- A class of maps `B → ΩY` is the composite of a class of maps `B → ΩX` with the map of loop
spectra induced by `f` if and only if its composite with the inclusion of the loops in the
homotopy fibre is zero. -/
theorem exists_comp_map_loopMap_eq_iff {B : SequentialSpectrum.{u}}
    (ω : HomotopyClasses B Y.loop) :
    (∃ v : HomotopyClasses B X.loop, v ≫ toHomotopyCategory.map (loopMap f) = ω) ↔
      ω ≫ toHomotopyCategory.map (fiberIncl f) = 0 :=
  ⟨fun ⟨v, hv⟩ => by
    rw [← hv, Category.assoc, map_loopMap_comp_map_fiberIncl, Limits.comp_zero],
    exists_comp_map_loopMap_eq f ω⟩

section Connecting

variable (B : SequentialSpectrum.{u})

/-- The bijection `[B ∧ S¹, Z] ≃ [B, ΩZ]` of the adjunction between the suspension and the loop
functor of the homotopy category of spectra. -/
def loopAdjunctionEquiv (Z : SequentialSpectrum.{u}) :
    HomotopyClasses B.suspension Z ≃ HomotopyClasses B Z.loop :=
  hoSuspensionLoopAdjunction.homEquiv (toHomotopyCategory.obj B) (toHomotopyCategory.obj Z)

/-- The bijections `[B ∧ S¹, Z] ≃ [B, ΩZ]` are natural in `Z`. -/
theorem loopAdjunctionEquiv_comp_map (η : HomotopyClasses B.suspension X) :
    loopAdjunctionEquiv B Y (η ≫ toHomotopyCategory.map f) =
      loopAdjunctionEquiv B X η ≫ toHomotopyCategory.map (loopMap f) :=
  Adjunction.homEquiv_naturality_right hoSuspensionLoopAdjunction
    (X := toHomotopyCategory.obj B) η (toHomotopyCategory.map f)

/-- The bijections `[B ∧ S¹, Z] ≃ [B, ΩZ]` take sums to sums. -/
theorem loopAdjunctionEquiv_add (Z : SequentialSpectrum.{u})
    (ξ ξ' : HomotopyClasses B.suspension Z) :
    loopAdjunctionEquiv B Z (ξ + ξ') = loopAdjunctionEquiv B Z ξ + loopAdjunctionEquiv B Z ξ' := by
  have : hoSuspension.{u}.Additive := Functor.additive_of_preserves_binary_products _
  exact hoSuspensionLoopAdjunction.homAddEquiv_add (toHomotopyCategory.obj B)
    (toHomotopyCategory.obj Z) ξ ξ'

/-- The connecting homomorphism `[B ∧ S¹, Y] → [B, fiber f]` of the fibre sequence of a map
`f : X → Y`: a class of maps `B ∧ S¹ → Y` goes to the class of its adjoint `B → ΩY` followed by
the inclusion of the loops in the homotopy fibre. -/
def connecting : HomotopyClasses B.suspension Y →+ HomotopyClasses B (fiber f) :=
  AddMonoidHom.mk' (fun ξ => loopAdjunctionEquiv B Y ξ ≫ toHomotopyCategory.map (fiberIncl f))
    fun ξ ξ' => (congrArg (· ≫ toHomotopyCategory.map (fiberIncl f))
      (loopAdjunctionEquiv_add B Y ξ ξ')).trans (Preadditive.add_comp _ _ _ _ _ _)

variable {B} in
/-- The bijections `[B ∧ S¹, Z] ≃ [B, ΩZ]` are natural in `B`. -/
theorem loopAdjunctionEquiv_map_comp {B' : SequentialSpectrum.{u}} (b : HomotopyClasses B' B)
    (Z : SequentialSpectrum.{u}) (ξ : HomotopyClasses B.suspension Z) :
    loopAdjunctionEquiv B' Z (hoSuspension.map b ≫ ξ) = b ≫ loopAdjunctionEquiv B Z ξ :=
  Adjunction.homEquiv_naturality_left hoSuspensionLoopAdjunction b ξ

variable {B} in
/-- The connecting homomorphisms `[B ∧ S¹, Y] → [B, fiber f]` are natural in `B`. -/
theorem connecting_map_comp {B' : SequentialSpectrum.{u}} (b : HomotopyClasses B' B)
    (ξ : HomotopyClasses B.suspension Y) :
    connecting f B' (hoSuspension.map b ≫ ξ) = b ≫ connecting f B ξ :=
  (congrArg (· ≫ toHomotopyCategory.map (fiberIncl f))
    (loopAdjunctionEquiv_map_comp b Y ξ)).trans (Category.assoc _ _ _)

/-- Exactness at `[B ∧ S¹, Y]`: the connecting homomorphism vanishes exactly on the classes
that are composites of a class of maps `B ∧ S¹ → X` with `f`. -/
theorem connecting_eq_zero_iff (ξ : HomotopyClasses B.suspension Y) :
    connecting f B ξ = 0 ↔
      ∃ η : HomotopyClasses B.suspension X, η ≫ toHomotopyCategory.map f = ξ := by
  refine (exists_comp_map_loopMap_eq_iff f (loopAdjunctionEquiv B Y ξ)).symm.trans ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    refine ⟨(loopAdjunctionEquiv B X).symm v, (loopAdjunctionEquiv B Y).injective ?_⟩
    refine (loopAdjunctionEquiv_comp_map f B _).trans (Eq.trans ?_ hv)
    exact congrArg (· ≫ toHomotopyCategory.map (loopMap f)) (Equiv.apply_symm_apply _ v)
  · rintro ⟨η, rfl⟩
    exact ⟨loopAdjunctionEquiv B X η, (loopAdjunctionEquiv_comp_map f B η).symm⟩

/-- Exactness at `[B, fiber f]`: the image of the connecting homomorphism is the set of the
classes of maps `B → fiber f` whose composite with the projection to `X` is zero. -/
theorem exists_connecting_eq_iff (ψ : HomotopyClasses B (fiber f)) :
    (∃ ξ : HomotopyClasses B.suspension Y, connecting f B ξ = ψ) ↔
      ψ ≫ toHomotopyCategory.map (fiberProj f) = 0 := by
  refine Iff.trans ⟨?_, ?_⟩ (exists_comp_map_fiberIncl_eq_iff f ψ)
  · rintro ⟨ξ, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨ω, rfl⟩
    exact ⟨(loopAdjunctionEquiv B Y).symm ω,
      congrArg (· ≫ toHomotopyCategory.map (fiberIncl f)) (Equiv.apply_symm_apply _ ω)⟩

end Connecting

end SequentialSpectrum
