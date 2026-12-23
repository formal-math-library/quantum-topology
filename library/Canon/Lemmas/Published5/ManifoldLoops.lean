import Canon.Lemmas.CobordismProgram.InfiniteLoop.Stages
import Canon.Published5.ManifoldGamma

/-!
# Loops of manifolds as simplices of the infinite loop space

A suspended manifold determines the manifold. Hence families of loops of tuples of disjoint
manifolds are determined by the simplices of the infinite loop space that they give.
-/

open Bundle CategoryTheory CobordismProgram Function Limits
open scoped unitInterval

/-- Different families of loops give different simplices of the infinite loop space if, for some
parameter, the structure maps of the spectrum are injective. -/
theorem CobordismProgram.ι_infiniteLoop_injective {B : SequentialSpectrum.{0}} (t : I)
    (h : ∀ n, Injective fun x => B.structMap n (t, x)) {q : ℕ} {L : SimplexCategoryᵒᵖ} :
    Injective ((colimit.ι (loopSystem B) q).app L) := by
  have hsucc (l : ℕ) : Injective (((loopSystem B).map (homOfLE l.le_succ)).app L) := by
    intro x y hxy
    rw [SphereGamma.loopSystem_map_succ] at hxy
    refine (TopCat.toSSetObjEquiv _ L).injective (ContinuousMap.ext fun s => GenLoop.ext _ _
      fun u => h l ?_)
    exact congrArg (fun z : (TopCat.toSSet.obj (loopStage B (l + 1))).obj L =>
      (TopCat.toSSetObjEquiv _ L z s).1 (Fin.cons t u)) hxy
  intro x y hxy
  obtain ⟨r, hr, _, hxy⟩ := ι_infiniteLoop_eq_iff.1 hxy
  refine (?_ : Injective (((loopSystem B).map (homOfLE hr)).app L)) hxy
  clear hxy
  induction r, hr using Nat.le_induction with
  | base => exact fun x y h => by simpa using h
  | succ r hr ih =>
    rw [← homOfLE_comp hr r.le_succ, Functor.map_comp]
    exact (hsucc r).comp (ih hr)

namespace Published5

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d : ℕ}

section Injective

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A manifold is determined by its translate by a vector. -/
theorem ManifoldSpace.translate_injective (v : V) :
    Injective (translate (v : OnePoint V) : ManifoldSpace F E d V → _) := by
  intro M N h
  have h := congrArg graph h
  rw [graph_translate, graph_translate] at h
  exact graph_injective (Set.image_injective.2 (fun a b h => by simpa [Prod.ext_iff] using h) h)

/-- A manifold is determined by its image under a linear embedding. -/
theorem ManifoldSpace.push_injective (A : V →L[ℝ] W) (R : W →L[ℝ] V) (hR : LeftInverse R A) :
    Injective (push A R hR : ManifoldSpace F E d V → _) := by
  intro M N h
  have h := congrArg graph h
  rw [graph_push, graph_push] at h
  exact graph_injective (Set.image_injective.2 (fun a b h => by
    simpa [Prod.ext_iff, hR.injective.eq_iff] using h) h)

end Injective

/-- A manifold is determined by its suspension in the middle of the interval. -/
theorem suspendManifold_injective (N : ℕ) :
    Injective fun M => suspendManifold F E d N (unitInterval.sigmoid 0, M) := by
  intro M M' h
  change ManifoldSpace.translate (lastAxis N (loopCoordinate _)) _ =
    ManifoldSpace.translate (lastAxis N (loopCoordinate _)) _ at h
  rw [loopCoordinate_sigmoid] at h
  exact ManifoldSpace.push_injective _ _ (dropLast_addLast N)
    (ManifoldSpace.translate_injective _ h)

/-- Families of loops of tuples are determined by their simplices. -/
theorem ι_tupleSpectrum_injective {k m q : ℕ} {L : SimplexCategoryᵒᵖ} : Injective
    ((colimit.ι (loopSystem (spectrumShift (tupleSpectrum F E d m) k)) q).app L) :=
  ι_infiniteLoop_injective (unitInterval.sigmoid 0) fun n _ _ h => DisjointManifolds.ext
    (funext fun S => suspendManifold_injective (k + n) (congrArg (fun M => M.part S) h))

end Published5
