import Canon.Bridge.Proofs.BHMV.LagrangianExists
import Canon.Bridge.Proofs.BHMV.SplittingFinite
import Canon.Lemmas.Links3.Proofs.BHMV.StateSpace
import Canon.Lemmas.Links3.Proofs.Skein.MappingClassAction
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.Dimension
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SurfaceAction
import Canon.Lemmas.QuantumRep.HeegaardOperators
import Canon.Lemmas.QuantumRep.RepTransport
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.Transport
import Canon.Published3.QuantumRep.OperatorEquiv

/-!
# Operators of surfaces without marked points

The algebra `Canon.QuantumRep.OperatorAlgebra` is the skein algebra of a surface modulo the skeins
that act by zero on the state spaces of the standard handlebodies.  The official operator space is
the quotient by the radical, the skeins that vanish in every embedding of the thickened surface into
space.  For a surface without boundary and without marked points the official space maps onto the
algebra, and an orientation-preserving diffeomorphism acts in the same way on both.  For a connected
closed surface and a parameter of order `2 p`, `p ≥ 3`, the map is bijective.

## Main results

* `Published3.Links.ClosedOperators.toOperator`: the map.
* `Published3.Links.ClosedOperators.toOperator_operatorEquiv`: the isomorphism given by a
  diffeomorphism.
* `Published3.Links.ClosedOperators.bijective_toOperator`: connected closed surfaces.
-/

open Function Module Set
open Skein Skein.OtherBridge
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.ClosedOperators

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [hE : Fact (finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F] [BoundarylessManifold I F]
  (o : Manifold.Orientation I F) (A : ℂˣ)

/-- A skein of the radical acts by zero on the state spaces. -/
theorem mem_nullSkeinIdeal_of_mem_radical {x : Canon.SkeinAlgebra o.toOther ℂ A}
    (hx : skeinAlgebraEquiv ℂ A o hE.out x ∈ QuantumRep.radical (thickenedOrientation o) A) :
    x ∈ Canon.QuantumRep.nullSkeinIdeal o.toOther ℂ A :=
  QuantumRep.mem_nullSkeinIdeal_of_mem_radical o A hx

/-- The skeins of the official operator space, in the other skein algebra: the surface has no marked
points to remove. -/
def toSkein : SkeinModule
      (thickenedOrientation (o.restrictOpens (QuantumRep.punctured (∅ : Set F)))) ℂ A ≃ₗ[ℂ]
    Canon.SkeinAlgebra o.toOther ℂ A :=
  (SkeinModule.mapEquiv (QuantumRep.forgetDiffeomorph (Diffeomorph.refl I F ∞))
    (QuantumRep.preserves_forgetDiffeomorph _ (Manifold.Orientation.Preserves.id o))).trans
      (skeinAlgebraEquiv ℂ A o hE.out).symm.toLinearEquiv

/-- The comparison in the official skein module. -/
theorem skeinAlgebraEquiv_toSkein (x : SkeinModule
      (thickenedOrientation (o.restrictOpens (QuantumRep.punctured (∅ : Set F)))) ℂ A) :
    skeinAlgebraEquiv ℂ A o hE.out (toSkein o A x) =
      SkeinModule.map _ (thickenedOrientation o) ℂ A
        (QuantumRep.forgetDiffeomorph (Diffeomorph.refl I F ∞)) x :=
  AlgEquiv.apply_symm_apply _ _

/-- The relations of the operator space are the skeins of the radical. -/
theorem mem_relations_iff (c : ConnectedComponents (I.boundary F) → ℕ) (d : F → ℕ)
    {x : SkeinModule
      (thickenedOrientation (o.restrictOpens (QuantumRep.punctured (∅ : Set F)))) ℂ A} :
    x ∈ QuantumRep.relations (thickenedOrientation
        (o.restrictOpens (QuantumRep.punctured (∅ : Set F)))) A c d ↔
      skeinAlgebraEquiv ℂ A o hE.out (toSkein o A x) ∈
        QuantumRep.radical (thickenedOrientation o) A := by
  have : IsEmpty (I.boundary F) :=
    isEmpty_coe_sort.2 ModelWithCorners.Boundaryless.boundary_eq_empty
  rw [QuantumRep.relations_eq_radical, skeinAlgebraEquiv_toSkein, QuantumRep.map_mem_radical_iff _
    (QuantumRep.preserves_forgetDiffeomorph _ (Manifold.Orientation.Preserves.id o))]

variable (c : ConnectedComponents (I.boundary F) → ℕ) (d : F → ℕ)

/-- The map of the official operator space of a surface without boundary and without marked points
to the operator algebra: the class of a skein goes to the class of the same skein. -/
def toOperator : QuantumRep.OperatorSpace o ∅ A c d →ₗ[ℂ]
    Canon.QuantumRep.OperatorAlgebra o.toOther ℂ A :=
  Submodule.liftQ _
    ((Ideal.Quotient.mkₐ ℂ (Canon.QuantumRep.nullSkeinIdeal o.toOther ℂ A)).toLinearMap ∘ₗ
      (toSkein o A).toLinearMap) fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.2
      (mem_nullSkeinIdeal_of_mem_radical o A ((mem_relations_iff o A c d).1 hx))

/-- The map on classes of skeins. -/
theorem toOperator_mk (x : SkeinModule
      (thickenedOrientation (o.restrictOpens (QuantumRep.punctured (∅ : Set F)))) ℂ A) :
    toOperator o A c d (Submodule.Quotient.mk x) = Ideal.Quotient.mk _ (toSkein o A x) :=
  rfl

/-- The map is onto. -/
theorem surjective_toOperator : Surjective (toOperator o A c d) := fun y => by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Submodule.Quotient.mk ((toSkein o A).symm y), by
    rw [toOperator_mk, LinearEquiv.apply_symm_apply]⟩

section Diffeomorphism

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [hE' : Fact (finrank ℝ E' = 2)] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']
  [IsManifold I' ∞ F'] [T2Space F'] [SecondCountableTopology F'] [BoundarylessManifold I' F']
  {o} {o' : Manifold.Orientation I' F'}
  {c' : ConnectedComponents (I'.boundary F') → ℕ} {d' : F' → ℕ}

/-- **The isomorphism given by a diffeomorphism.**  For an orientation-preserving diffeomorphism `Φ`
of surfaces without boundary, the maps of the official operator spaces onto the operator algebras
carry the official isomorphism given by `Φ` to that of the operator algebras. -/
theorem toOperator_operatorEquiv (Φ : F ≃ₘ^∞⟮I, I'⟯ F') (hΦ : o.Preserves o' Φ)
    (hc : ∀ (x : I.boundary F) (y : I'.boundary F'), Φ x = y →
      c' (ConnectedComponents.mk y) = c (ConnectedComponents.mk x))
    (x : QuantumRep.OperatorSpace o ∅ A c d) :
    toOperator o' A c' d'
        (QuantumRep.operatorEquiv A Φ hΦ (image_empty Φ) hc (fun _ h => h.elim) x) =
      Canon.QuantumRep.operatorEquiv ℂ A Φ ((o.preserves_toOther_iff o' Φ).2 hΦ)
        (toOperator o A c d x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine congrArg (Ideal.Quotient.mk _) ((skeinAlgebraEquiv ℂ A o' hE'.out).injective ?_ :
    toSkein o' A (SkeinModule.map _ _ ℂ A (QuantumRep.thickenedEquiv Φ (image_empty Φ)) y) =
      Canon.SkeinAlgebra.inducedMap ℂ A Φ.contMDiff Φ.injective
        ((o.preserves_toOther_iff o' Φ).2 hΦ) (toSkein o A y))
  let Θ := QuantumRep.forgetDiffeomorph (Diffeomorph.refl I F ∞)
  let Θ' := QuantumRep.forgetDiffeomorph (Diffeomorph.refl I' F' ∞)
  let Ψ := QuantumRep.thickenedEquiv Φ (image_empty Φ)
  have hΘ := QuantumRep.preserves_forgetDiffeomorph (Diffeomorph.refl I F ∞)
    (Manifold.Orientation.Preserves.id o)
  have hΘ' := QuantumRep.preserves_forgetDiffeomorph (Diffeomorph.refl I' F' ∞)
    (Manifold.Orientation.Preserves.id o')
  rw [skeinAlgebraEquiv_toSkein, SkeinAction.skeinAlgebraEquiv_inducedMap o hE.out ℂ A o' hE'.out,
    skeinAlgebraEquiv_toSkein, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← SkeinModule.map_comp Θ'.contMDiff Θ'.injective hΘ' Ψ.contMDiff Ψ.injective
      (QuantumRep.preserves_thickenedEquiv Φ hΦ (image_empty Φ)),
    ← SkeinModule.map_comp (Φ.contMDiff.prodMap contMDiff_id) (Φ.injective.prodMap injective_id)
      (preserves_prodMap_id_of_contMDiff Φ.contMDiff hΦ) Θ.contMDiff Θ.injective hΘ]
  rfl

end Diffeomorphism

end Surface

section Closed

open FurtherNotions.QuantumAction WRT

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
  (o : Manifold.Orientation (𝓡 2) F) {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
include hp hA

/-- The skeins that act by zero on the space of a splitting of the three-sphere along a connected
closed surface lie in the radical, as this space has the dimension of the vector space of the
surface. -/
theorem exists_splitting_mem_radical : ∃ (g : ℕ) (s : HeegaardSplitting o g),
    ∀ x : SkeinAlgebra o ℂ A, skeinOperator s ℂ A x = 0 →
      x ∈ QuantumRep.radical (thickenedOrientation o) A := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  let M : BordismB.ClosedOrientedManifold 2 := { carrier := F, orientation := o }
  obtain ⟨L, hL⟩ := M.exists_isLagrangianB
  let S : BordismB.ExtendedSurface := ⟨M, L, hL⟩
  have : ConnectedSpace S.surface.carrier := ‹ConnectedSpace F›
  obtain ⟨g, s, hs⟩ := exists_splitting_finrank_eq hp hA' S
  have := s.finite_bhmvSpace hp hA'
  have : Nontrivial (BHMVSpace s ℂ A) := ⟨_, _, s.mk_mk_empty_ne_zero ℂ A⟩
  have : Module.Finite ℂ (StateSpace p A S) :=
    Module.finite_of_finrank_pos (hs ▸ finrank_pos)
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  have hf := surjective_surfaceMap hp hA S
  have hker := ker_surfaceMap hp hA S
  set f := surfaceMap hp hA S
  have hle : LinearMap.ker f ≤ LinearMap.ker ρ.toLinearMap := fun x hx =>
    LinearMap.mem_ker.2 ((hρ x).trans (s.skeinOperator_eq_zero_of_mem_radical A (hker ▸ hx)))
  let φ := ((LinearMap.ker f).liftQ ρ.toLinearMap hle).comp
    (f.quotKerEquivOfSurjective hf).symm.toLinearMap
  have hφ : ∀ x, φ (f x) = ρ x := fun x =>
    congrArg ((LinearMap.ker f).liftQ ρ.toLinearMap hle)
      (f.quotKerEquivOfSurjective_symm_apply hf x)
  have hφi : Injective φ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 fun T => ?_
    · rw [finrank_linearMap, finrank_linearMap, hs]
    · obtain ⟨x, rfl⟩ := Export.surjective_skeinOperator s hp hA' T
      exact ⟨f x, (hφ x).trans (hρ x)⟩
  exact ⟨g, s, fun x hx =>
    hker.le (LinearMap.mem_ker.2 (hφi ((hφ x).trans ((hρ x).trans (hx.trans (map_zero φ).symm)))))⟩

/-- A skein of a connected closed surface that acts by zero on the state spaces lies in the
radical. -/
theorem mem_radical_of_mem_nullSkeinIdeal [SecondCountableTopology F]
    {x : Canon.SkeinAlgebra o.toOther ℂ A}
    (hx : x ∈ Canon.QuantumRep.nullSkeinIdeal o.toOther ℂ A) :
    skeinAlgebraEquiv ℂ A o finrank_euclideanSpace_fin x ∈
      QuantumRep.radical (thickenedOrientation o) A := by
  obtain ⟨g, s, hs⟩ := exists_splitting_mem_radical o hp hA
  obtain ⟨-, -, c, hc, Θ, -, -, hΘ⟩ := exists_bhmvStateSpace_equiv s ℂ A
  let G : Canon.ClosedOrientedManifold 2 := { carrier := F, orientation := o.toOther }
  have h0 := (Canon.QuantumRep.mem_nullSkeinIdeal _ ℂ A).1 hx G [g] c hc id contMDiff_id
    injective_id (Canon.isOrientationPreserving_id _)
  change Canon.bhmvRepresentation ℂ A hc (Canon.SkeinAlgebra.inducedMap ℂ A contMDiff_id
    injective_id (Canon.isOrientationPreserving_id o.toOther) _) = 0 at h0
  rw [Canon.SkeinAlgebra.map_id_apply] at h0
  refine hs _ (LinearMap.ext fun w => ?_)
  obtain ⟨v, rfl⟩ := Θ.surjective w
  rw [hΘ, h0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- **Connected closed surfaces.**  For a connected closed surface and a parameter of order `2 p`,
`p ≥ 3`, the official operator space is isomorphic to the operator algebra. -/
theorem bijective_toOperator [SecondCountableTopology F]
    (c : ConnectedComponents ((𝓡 2).boundary F) → ℕ) (d : F → ℕ) :
    Bijective (toOperator o A c d) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, surjective_toOperator o A c d⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_relations_iff o A c d).2
    (mem_radical_of_mem_nullSkeinIdeal o hp hA (Ideal.Quotient.eq_zero_iff_mem.1 hx)))

end Closed

end Published3.Links.ClosedOperators

end
