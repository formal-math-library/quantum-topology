import Canon.Cluster.SemifieldSeed
import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.SourceOrbit
import Canon.Lemmas.Cluster.FiniteType.PositiveValue
import Canon.Lemmas.Cluster.FiniteType.ReachAcyclic
import Canon.Lemmas.Cluster.SemifieldSeed.Basic

/-!
# The values of the cluster variables at a positive real point

Every cluster variable is a subtraction-free expression in any cluster, so it has a value at a
positive real point with all coefficients sent to `1`, and these values are the coordinates of the
mutated points. With finitely many cluster variables, every acyclic part of every reachable matrix
is therefore dominant.

## Main declarations

* `SharedLemmas.ClusterType.hasValue_foldl_mutate`: the coordinates are values of cluster variables.
* `SharedLemmas.ClusterType.hereditary_of_finite`: acyclic parts are dominant when there are finitely
  many cluster variables.
-/

open Cluster Cluster.FiniteType Cluster.SemifieldSeed ClusterAlgebra

namespace SharedLemmas.ClusterType

variable {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The evaluation of polynomials over the group ring at a real point with every coefficient in
the group sent to `1`. -/
noncomputable def realPoint (P : Type*) [CoefficientSemifield P] (z : ι → ℝ) :
    MvPolynomial ι (MonoidAlgebra ℤ P) →+* ℝ :=
  MvPolynomial.eval₂Hom (MonoidAlgebra.lift ℤ ℝ P (1 : P →* ℝ)).toRingHom z

/-- Along mutations the cluster variables have the coordinates of the point as values. -/
theorem hasValue_foldl_mutate (S : SemifieldSeed P F ι) {p : PositivePoint ι} (hp : p.matrix = S.B)
    (ks : List ι) :
    (ks.foldl PositivePoint.mutate p).matrix = (ks.foldl SemifieldSeed.mutate S).B ∧
      ∀ i, HasValue (MvPolynomial.aeval S.x).toRingHom (realPoint P p.coord)
        ((ks.foldl SemifieldSeed.mutate S).x i) ((ks.foldl PositivePoint.mutate p).coord i) := by
  have hcoeff : ∀ y : P, HasValue (MvPolynomial.aeval S.x).toRingHom (realPoint P p.coord)
      (coeff y : F) 1 := fun y => by
    simpa [realPoint, coeff] using hasValue_map (f := (MvPolynomial.aeval S.x).toRingHom)
      (φ := realPoint P p.coord) (MvPolynomial.C (MonoidAlgebra.of ℤ P y))
  induction ks using List.reverseRecOn with
  | nil =>
    refine ⟨hp, fun i => ?_⟩
    simpa [realPoint] using hasValue_map (f := (MvPolynomial.aeval S.x).toRingHom)
      (φ := realPoint P p.coord) (MvPolynomial.X i)
  | append_singleton ks k ih =>
    rw [List.foldl_concat, List.foldl_concat]
    set q := ks.foldl PositivePoint.mutate p
    set T := ks.foldl SemifieldSeed.mutate S
    obtain ⟨hB, hval⟩ := ih
    refine ⟨by rw [q.matrix_mutate, hB]; rfl, fun i => ?_⟩
    rcases eq_or_ne i k with rfl | hi
    · have hx : (T.mutate i).x i = T.exchangeVariable i := Function.update_self _ _ _
      rw [hx, q.coord_mutate_self, exchangeVariable, hB]
      have h := ((hcoeff (T.y i)).mul (hasValue_prod Finset.univ
          (fun j _ => (hval j).pow (T.B j i).toNat))).add
        (hasValue_prod Finset.univ (fun j _ => (hval j).pow (-T.B j i).toNat))
      have h' := h.div S.algebraicIndependent
        ((hcoeff (T.y i + 1)).mul (hval i)) (by simpa using (q.coord_pos i).ne')
      simpa using h'
    · have hx : (T.mutate k).x i = T.x i := Function.update_of_ne hi _ _
      rw [hx, q.coord_mutate_of_ne k hi]
      exact hval i

/-- A word of mutations leads to a reachable seed. -/
theorem reachable_foldl (S : SemifieldSeed P F ι) (ks : List ι) :
    S.Reachable (ks.foldl SemifieldSeed.mutate S) := by
  induction ks using List.reverseRecOn with
  | nil => exact Reachable.refl S
  | append_singleton ks k ih =>
    rw [List.foldl_concat]
    exact ih.trans (reachable_mutate _ k)

/-- With finitely many cluster variables, every acyclic part of every reachable matrix is
dominant. -/
theorem hereditary_of_finite {S₀ : SemifieldSeed P F ι} (h : S₀.clusterVariables.Finite) :
    Hereditary S₀.B := by
  intro B' hr T hT
  obtain ⟨S, hS, rfl⟩ := exists_reachable_B hr
  rw [← hS.clusterVariables_eq] at h
  obtain ⟨d, hd, hskew⟩ := S.skewSymmetrizable
  have hB : Symmetrizes d S.B := ⟨hd, hskew⟩
  obtain ⟨p, hp, hp1⟩ := exists_positivePoint hB
  refine dominantOn_of_finite_coord hB hT hp hp1 ?_
  have hf : Function.Injective (MvPolynomial.aeval S.x).toRingHom := S.algebraicIndependent
  have hV := finite_values (φ := realPoint P p.coord) hf h
  refine (Set.Finite.pi' fun _ : ι => hV).subset ?_
  rintro _ ⟨ks, rfl⟩ i
  exact ⟨_, Set.mem_biUnion (reachable_foldl S ks) ⟨i, rfl⟩, (hasValue_foldl_mutate S hp ks).2 i⟩

end SharedLemmas.ClusterType
