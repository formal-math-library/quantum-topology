/-
The line over the circle `ℝ / ℤ`, as a principal bundle over a manifold for the discrete group of
the integers; it has no trivialisation over the whole circle.
-/
import Canon.Lemmas.Manifold.FlatTorusBundle
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# The line over the circle

* `PrincipalBundle.lineOverCircle`: the covering projection `ℝ¹ → ℝ¹ / ℤ¹` of the line onto the
  circle `Manifold.FlatTorus 1`, a principal bundle for the discrete group of the integers, which
  act on the line by the translations `x · n = x + n`. It is `PrincipalBundle.realLine` written
  over the flat torus of dimension one, a manifold with charts.
* `PrincipalBundle.not_exists_trivialization_lineOverCircle`: this bundle has no local
  trivialisation whose base set is the whole circle, because the line is connected.
* `PrincipalBundle.intChartedSpace`: the charts of the integers, written multiplicatively and
  with the discrete topology, as a manifold of dimension zero; a definition, to be made a local
  instance where the bundle is used. The total space of the bundle is the line, with its charts.
-/

open MulOpposite Set Topology Bundle
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

open Manifold.FlatTorus hiding proj

/-- The covering projection `ℝᵈ → ℝᵈ / ℤᵈ` is a covering map. -/
theorem isCoveringMap_flatTorus_proj (d : ℕ) :
    IsCoveringMap (Manifold.FlatTorus.proj : EuclideanSpace ℝ (Fin d) → Manifold.FlatTorus d) :=
  haveI := discreteTopology_ker_projHom d
  ((isQuotientMap_proj (d := d)).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (f := projHom d) DiscreteTopology.isDiscrete).isCoveringMap

/-- The action of the integers on the line `ℝ¹` by translations, `x · n = x + n`, as an action of
the opposite of the multiplicative copy of `ℤ`. -/
@[reducible]
def lineTranslationAction : MulAction (Multiplicative ℤ)ᵐᵒᵖ (EuclideanSpace ℝ (Fin 1)) where
  smul a x :=
    x + ((Multiplicative.toAdd a.unop : ℤ) : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  one_smul x := by
    change x + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = x
    simp
  mul_smul a b x := by
    change x + ((Multiplicative.toAdd (b.unop * a.unop) : ℤ) : ℝ) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) =
      x + ((Multiplicative.toAdd b.unop : ℤ) : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) +
        ((Multiplicative.toAdd a.unop : ℤ) : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    rw [toAdd_mul, Int.cast_add, add_smul, add_assoc]

/-- A translation of the line by an integer does not change the image in the circle. -/
theorem proj_add_intCast_smul (x : EuclideanSpace ℝ (Fin 1)) (n : ℤ) :
    Manifold.FlatTorus.proj (x + (n : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      Manifold.FlatTorus.proj x :=
  proj_eq_proj_iff.2 fun i => ⟨-n, by
    rw [Subsingleton.elim i 0]
    simp⟩

/-- Two points of the line with the same image in the circle differ by a unique integer. -/
theorem existsUnique_add_intCast_smul {x y : EuclideanSpace ℝ (Fin 1)}
    (h : Manifold.FlatTorus.proj x = Manifold.FlatTorus.proj y) :
    ∃! n : ℤ, x + (n : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = y := by
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h 0
  refine ⟨n, ?_, fun m hm => ?_⟩
  · ext i
    rw [Subsingleton.elim i 0]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one]
    linarith
  · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) hm
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
      mul_one] at h0
    have : (m : ℝ) = n := by linarith
    exact_mod_cast this

/-- The line over the circle `ℝ¹ / ℤ¹`: a principal bundle for the discrete group of the
integers, which act on the line by the translations `x · n = x + n`. It is the bundle
`PrincipalBundle.realLine` of the real line over `ℝ / ℤ`, written over the flat torus of
dimension one, which carries the charts of a manifold. -/
def lineOverCircle : PrincipalBundle.{0} (Multiplicative ℤ) (Manifold.FlatTorus 1) :=
  letI := lineTranslationAction
  haveI : ContinuousSMul (Multiplicative ℤ)ᵐᵒᵖ (EuclideanSpace ℝ (Fin 1)) :=
    ⟨continuous_prod_of_discrete_left.mpr fun a =>
      show Continuous fun x : EuclideanSpace ℝ (Fin 1) =>
        x + ((Multiplicative.toAdd a.unop : ℤ) : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      from continuous_id.add continuous_const⟩
  ofIsCoveringMap Manifold.FlatTorus.proj (isCoveringMap_flatTorus_proj 1) proj_surjective
    (fun a x => proj_add_intCast_smul x _)
    (fun x y h => by
      obtain ⟨n, hn, hu⟩ := existsUnique_add_intCast_smul h
      exact ⟨op (Multiplicative.ofAdd n), hn, fun a ha => by
        rw [← hu (Multiplicative.toAdd a.unop) ha]
        rfl⟩)

/-- The projection of `lineOverCircle` is the covering projection of the line onto the circle,
which reduces the coordinate modulo one. -/
theorem lineOverCircle_proj (x : EuclideanSpace ℝ (Fin 1)) :
    lineOverCircle.proj x = fun i => ((x i : ℝ) : AddCircle (1 : ℝ)) :=
  rfl

/-- The integer `n` acts on `lineOverCircle` by the translation `x ↦ x + n`. -/
theorem lineOverCircle_smul (n : ℤ) (x : EuclideanSpace ℝ (Fin 1)) :
    (show lineOverCircle.E from op (Multiplicative.ofAdd n) • (show lineOverCircle.E from x)) =
      x + (n : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  rfl

/-- The line over the circle has no local trivialisation over the whole circle: the line is
connected, and the product of the circle with the integers is not. -/
theorem not_exists_trivialization_lineOverCircle :
    ¬ ∃ e : Trivialization (Multiplicative ℤ) lineOverCircle.proj, e.baseSet = univ := by
  rintro ⟨e, he⟩
  have hsrc : e.source = univ := by rw [e.source_eq, he, preimage_univ]
  have htgt : ∀ y : Manifold.FlatTorus 1 × Multiplicative ℤ, y ∈ e.target := fun y => by
    rw [e.target_eq, he, univ_prod_univ]
    trivial
  have hc : Continuous fun x : lineOverCircle.E => (e x).2 := by
    have h := e.continuousOn_toFun
    rw [hsrc] at h
    exact continuous_snd.comp (continuousOn_univ.1 h)
  have hE : PreconnectedSpace lineOverCircle.E :=
    inferInstanceAs (PreconnectedSpace (EuclideanSpace ℝ (Fin 1)))
  have h1 := e.apply_symm_apply (htgt (Manifold.FlatTorus.proj 0, (1 : Multiplicative ℤ)))
  have h2 := e.apply_symm_apply (htgt (Manifold.FlatTorus.proj 0, Multiplicative.ofAdd (1 : ℤ)))
  have h3 := hE.constant hc
    (x := e.toOpenPartialHomeomorph.symm (Manifold.FlatTorus.proj 0, (1 : Multiplicative ℤ)))
    (y := e.toOpenPartialHomeomorph.symm (Manifold.FlatTorus.proj 0, Multiplicative.ofAdd (1 : ℤ)))
  rw [h1, h2] at h3
  exact absurd (congrArg Multiplicative.toAdd h3) (by simp)

/-- The charts of the integers, written multiplicatively and with the discrete topology, as a
manifold of dimension zero. -/
@[reducible]
def intChartedSpace : ChartedSpace (Fin 0 → ℝ) (Multiplicative ℤ) :=
  ChartedSpace.ofDiscreteTopology

/-- The charts of the total space of the line over the circle: the line itself. -/
instance chartedSpace_lineOverCircle :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) lineOverCircle.E :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))

/-- The total space of the line over the circle is a smooth manifold. -/
instance isManifold_lineOverCircle : IsManifold (𝓡 1) ∞ lineOverCircle.E :=
  inferInstanceAs (IsManifold (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1)))

end PrincipalBundle

end
