import Canon.Lemmas.LanglandsSatake.Fibre.ClassesFromClosed
import Canon.Lemmas.LanglandsStatement.Satake.InclusionExact
import Canon.Lemmas.SatakeTheory.CohomologyNotions.WeightFiltration

/-!
# The two filtrations and the weights seen on the closures of the orbits

For a Satake module the classes that belong to both filtrations by semi-infinite orbits at `l` are
those that restrict to zero on the closures of the other orbits of their degree.

## Main results

* `MatrixRealisation.weightSubspace_eq_closureWeights`,
  `MatrixRealisation.cohomologyWeightPart_eq_closureWeightPart`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement SatakeTheory LanglandsSatake
open scoped DirectSum

namespace LanglandsStatement

attribute [local instance] SheafOfModules.hasExt

attribute [local instance] HasDerivedCategory.standard in
theorem mem_classesWithSupport_iff_classesOutside {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] {T : Set X.left} (hT : IsClosed T) {e : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {x : (pointPushforward X e).obj M} :
    x ∈ classesWithSupport X hT e M ↔ ∀ (n : ℕ) (m : {m : ℕ // (m : ℤ) = n + e}),
      x n m ∈ classesOutside ⟨Tᶜ, hT.isOpen_compl⟩ (structureModuleOfDim X n) M m.1 := by
  simp only [mem_classesOutside_compl_iff]
  constructor
  · rintro ⟨b, rfl⟩ n m
    exact ⟨b n m, rfl⟩
  · intro h
    choose b hb using h
    exact ⟨b, funext fun n => funext fun m => hb n m⟩

namespace MatrixRealisation

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  (hG : HopfAlgebra.IsReductive k H)

section Level

variable {N : ℕ} {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hA : ρ.IsSatakeModule P N A)

include hG hA

/-- For an opposite Borel subgroup the classes of degree `⟨2ρ, l⟩` with support in the closure of
its orbit are those of weight `l`. -/
theorem mem_classesWithSupport_opposite_iff {P' : HopfAlgebra.BorelTorus k H X}
    (htorus : P'.torus = P.torus) (hneg : ∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots)
    {l : X →+ ℤ} {x : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A} :
    x ∈ classesWithSupport (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P' N l)
      (l P.twoRho) A ↔ x ∈ ρ.closureWeights P N l A := by
  let i : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A →ₗ[k]
      (totalPointPushforward (ρ.latticeAmbient N k)).obj A :=
    DirectSum.lof k ℤ (fun e => ((pointPushforward (ρ.latticeAmbient N k) e).obj A : Type u))
      (l P.twoRho)
  have hi : cohomologyComponent (ρ.latticeAmbient N k) A (l P.twoRho) (i x) = x :=
    cohomologyComponent_lof_self _ _ _ _
  have hi' : ∀ e, e ≠ l P.twoRho →
      cohomologyComponent (ρ.latticeAmbient N k) A e (i x) = 0 := fun e he =>
    cohomologyComponent_lof_of_ne _ _ he x
  have h1 : x ∈ ρ.closureWeights P N l A ↔ i x ∈ ρ.closureWeightsTotal P N l A := by
    rw [mem_closureWeightsTotal_iff, hi]
    exact ⟨fun h => ⟨h, hi'⟩, fun h => h.1⟩
  rw [h1, mem_closureWeightsTotal_iff_mem_supportedClasses hG hA htorus hneg,
    mem_classesWithSupport_iff_classesOutside]
  constructor
  · refine fun h => ⟨fun e => ?_, hi'⟩
    by_cases he : e = l P.twoRho
    · subst he
      rw [hi]
      exact h
    · rw [hi' e he]
      exact fun n m => zero_mem _
  · intro h
    have := h.1 (l P.twoRho)
    rw [hi] at this
    exact this

/-- **The two filtrations give the weights**. -/
theorem weightSubspace_eq_closureWeights (l : X →+ ℤ) :
    ρ.weightSubspace P N l A = ρ.closureWeights P N l A := by
  have := hG.1
  obtain ⟨P₁, ht, hn, -⟩ := exists_oppositeBorel hG P
  refine le_antisymm (fun x hx => ?_) (fun x hx => Submodule.mem_inf.2 ⟨?_, ?_⟩)
  · refine (mem_classesWithSupport_opposite_iff ρ P hG hA ht hn).1 ?_
    have h := hx.2
    simp only [SetLike.mem_coe, Submodule.mem_iInf] at h
    exact h P₁ ht hn
  · let i : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A →ₗ[k]
        (totalPointPushforward (ρ.latticeAmbient N k)).obj A :=
      DirectSum.lof k ℤ (fun e => ((pointPushforward (ρ.latticeAmbient N k) e).obj A : Type u))
        (l P.twoRho)
    have h1 : i x ∈ LinearMap.ker (totalRestriction (ρ.latticeAmbient N k) A
        (ρ.isClosed_semiInfiniteBoundary P N l)) := by
      rw [ker_totalRestriction_boundary hG hA l]
      exact Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem (fun _ => rfl) ⟨x, hx, rfl⟩)
    have h3 := (totalRestriction_eq_zero_iff _ _).1 (totalRestriction_eq_zero_of_subset _
      (ρ.isClosed_semiInfiniteClosure_diff_cell P N l)
      (fun y hy => by_contra fun h => hy.2 ⟨hy.1, h⟩) h1) (l P.twoRho)
    rw [show cohomologyComponent (ρ.latticeAmbient N k) A (l P.twoRho) (i x) = x from
      cohomologyComponent_lof_self _ _ _ _] at h3
    exact h3
  · simp only [Submodule.mem_iInf]
    exact fun P' ht hn => (mem_classesWithSupport_opposite_iff ρ P hG hA ht hn).2 hx

end Level

section Germs

attribute [local instance]
  MatrixRealisation.preservesFiniteLimits_pushforward_ambientInclusion
  MatrixRealisation.preservesFiniteColimits_pushforward_ambientInclusion

variable {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

include hG

/-- The weights of the cohomology of an object of the Satake category are those seen on the closures
of the orbits. -/
theorem cohomologyWeightPart_eq_closureWeightPart (A : ρ.SatakeCategory P) (l : X →+ ℤ) :
    ρ.cohomologyWeightPart P γ A l = ρ.closureWeightPart P γ A l := by
  obtain ⟨b, hb⟩ := A.property
  exact ρ.cohomologyWeightPart_eq_of_forall_le P γ A l fun n hn =>
    ρ.weightSubspace_eq_closureWeights P hG (hb n hn) l

end Germs

end MatrixRealisation

end LanglandsStatement

end
