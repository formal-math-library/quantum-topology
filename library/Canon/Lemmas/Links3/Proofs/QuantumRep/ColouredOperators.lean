import Canon.Bridge.Proofs.QuantumRep.PuncturedOperator
import Canon.Lemmas.Links3.Proofs.QuantumRep.PeripheralLoop
import Canon.Lemmas.Links3.Proofs.QuantumRep.PuncturedNullSkeins
import Canon.Lemmas.Links3.Proofs.Skein.MappingClassAction
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointedSurface
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.PuncturedTransport
import Canon.Published3.QuantumRep.OperatorEquiv

/-!
# Diffeomorphisms of coloured surfaces and their operators

Let `S` be a surface without boundary with finitely many coloured points.  The official operator
space of `S` maps onto the operator algebra `Canon.QuantumRep.ColouredOperatorAlgebra`.  If `S` is
closed and connected and the parameter has order `2 p`, `p ≥ 3`, then this map is bijective.  For a
diffeomorphism of coloured surfaces these maps carry the official isomorphism of operator spaces to
the map `Canon.QuantumRep.colouredMap` of operator algebras.

## Main definitions

* `Published3.Links.ColouredOperators.toColoured`: the map of the operator space onto the algebra.

## Main results

* `Published3.Links.ColouredOperators.bijective_toColoured`: closed surfaces.
* `Published3.Links.ColouredOperators.colouredMap_toColoured`: the maps of a diffeomorphism.
-/

open QuantumRep Skein.OtherBridge
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.ColouredOperators

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (o : Manifold.Orientation (𝓡 2) S) (A : ℂˣ) (P : Finset S)
  (c : ConnectedComponents ((𝓡 2).boundary S) → ℕ) (d : S → ℕ)
  (k : ↥(P : Set S) → Canon.QuantumRep.suTwoColours (orderOf (A ^ 4)))

/-- The operators of a surface without boundary with coloured points, in the operator algebra of
the punctured surface modulo the relations of the loops around the points. -/
def toColoured (hk : ∀ p, (k p : ℕ) = d p) : OperatorSpace o (P : Set S) A c d →ₗ[ℂ]
    Canon.QuantumRep.ColouredOperatorAlgebra o.toOther ℂ A k :=
  (Ideal.quotientEquivAlgOfEq ℂ (congrArg (Canon.QuantumRep.meridianIdeal o.toOther ℂ A)
    (funext fun p => (hk p).symm))).toLinearMap ∘ₗ
      Submodule.liftQ _ (puncturedOperatorMap o A P d).toLinearMap fun _ hx =>
        LinearMap.mem_ker.2 (puncturedOperatorMap_eq_zero_of_mem_relations o A P c d hx)

/-- The value on the class of a skein of the punctured surface. -/
theorem toColoured_mk (hk : ∀ p, (k p : ℕ) = d p)
    (z : Canon.SkeinAlgebra (o.restrictOpens (punctured (P : Set S))).toOther ℂ A) :
    toColoured o A P c d k hk (Submodule.Quotient.mk
        (skeinAlgebraEquiv ℂ A (o.restrictOpens (punctured (P : Set S)))
          finrank_euclideanSpace_fin z)) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (Canon.SkeinAlgebra.inducedMap ℂ A
        (contMDiff_puncturedInclusion P) (puncturedInclusion_injective P)
        (isOrientationPreserving_puncturedInclusion o P) z)) := by
  refine (congrArg (Ideal.quotientEquivAlgOfEq ℂ (congrArg (Canon.QuantumRep.meridianIdeal
    o.toOther ℂ A) (funext fun p => (hk p).symm))) (?_ : puncturedOperatorMap o A P d _ =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (Canon.SkeinAlgebra.inducedMap ℂ A
        (contMDiff_puncturedInclusion P) (puncturedInclusion_injective P)
        (isOrientationPreserving_puncturedInclusion o P) z)))).trans rfl
  simp only [puncturedOperatorMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply]
  rfl

/-- The map is onto. -/
theorem toColoured_surjective (hk : ∀ p, (k p : ℕ) = d p) :
    Function.Surjective (toColoured o A P c d k hk) := fun y => by
  obtain ⟨y, rfl⟩ := (Ideal.quotientEquivAlgOfEq ℂ (congrArg (Canon.QuantumRep.meridianIdeal
    o.toOther ℂ A) (funext fun p => (hk p).symm))).surjective y
  obtain ⟨x, rfl⟩ := puncturedOperatorMap_surjective o A P d y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

section Closed

omit [SecondCountableTopology S] in
/-- The inclusion of one punctured surface in the other is an isomorphism of skein algebras, and
its inverse keeps null skeins. -/
theorem exists_puncturedInclusion_inverse :
    ∃ ρ : Canon.SkeinAlgebra (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) ℂ A →ₐ[ℂ]
        Canon.SkeinAlgebra (o.restrictOpens (punctured (P : Set S))).toOther ℂ A,
      Function.LeftInverse ρ (Canon.SkeinAlgebra.inducedMap ℂ A (contMDiff_puncturedInclusion P)
        (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P)) ∧
      Function.RightInverse ρ (Canon.SkeinAlgebra.inducedMap ℂ A (contMDiff_puncturedInclusion P)
        (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P)) ∧
      ∀ x ∈ Canon.QuantumRep.nullSkeinIdeal
          (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) ℂ A,
        ρ x ∈ Canon.QuantumRep.nullSkeinIdeal
          (o.restrictOpens (punctured (P : Set S))).toOther ℂ A := by
  have hc : ∀ x : Canon.QuantumRep.puncturedOpens P, (x : S) ∈ (punctured (P : Set S)) :=
    fun x hx => x.2 (P.finite_toSet.isClosed.closure_eq ▸ hx)
  have hρ : ContMDiff (𝓡 2) (𝓡 2) ∞ (opensMap _ _ id hc) := contMDiff_opensMap contMDiff_id hc
  have hρi : Function.Injective (opensMap _ _ id hc) := injective_opensMap Function.injective_id hc
  have hρo : Canon.IsOrientationPreserving (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P))
      (o.restrictOpens (punctured (P : Set S))).toOther (opensMap _ _ id hc) := by
    rw [← Manifold.Orientation.toOther_restrictOpens o (Canon.QuantumRep.puncturedOpens P)]
    exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2
      (preserves_opensMap contMDiff_id (Manifold.Orientation.Preserves.id o) hc)
  refine ⟨Canon.SkeinAlgebra.inducedMap ℂ A hρ hρi hρo, fun x => ?_, fun x => ?_,
    fun x hx => inducedMap_mem_nullSkeinIdeal hρ hρi hρo hx⟩
  · rw [← Canon.SkeinAlgebra.map_map hρ hρi hρo]
    exact Canon.SkeinAlgebra.map_id_apply x
  · rw [← Canon.SkeinAlgebra.map_map (contMDiff_puncturedInclusion P)
      (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P) hρ hρi hρo]
    exact Canon.SkeinAlgebra.map_id_apply x

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
  (S : BordismB.ClosedOrientedManifold 2) [ConnectedSpace S.carrier]
  [SecondCountableTopology S.carrier] (P : Finset S.carrier)
  (c : ConnectedComponents ((𝓡 2).boundary S.carrier) → ℕ) (d : S.carrier → ℕ)
include hp hA

/-- For a connected closed surface the map of the skein algebra of the punctured surface kills only
the relations of the operator space. -/
theorem mem_relations_of_puncturedOperatorMap_eq_zero
    {x : Skein.SkeinAlgebra (S.orientation.restrictOpens (punctured (P : Set S.carrier))) ℂ A}
    (hx : puncturedOperatorMap S.orientation A P d x = 0) :
    x ∈ relations (Skein.thickenedOrientation
      (S.orientation.restrictOpens (punctured (P : Set S.carrier)))) A c d := by
  obtain ⟨g, hS⟩ := FurtherNotions.PointAction.exists_isOfType S
  have hP : (P : Set S.carrier).Finite := P.finite_toSet
  obtain ⟨ρ, hρι, hιρ, hρ⟩ := exists_puncturedInclusion_inverse S.orientation A P
  set ι := Canon.SkeinAlgebra.inducedMap ℂ A (contMDiff_puncturedInclusion P)
    (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion S.orientation P)
  set E := skeinAlgebraEquiv ℂ A (S.orientation.restrictOpens (punctured (P : Set S.carrier)))
    finrank_euclideanSpace_fin
  set R := relations (Skein.thickenedOrientation
    (S.orientation.restrictOpens (punctured (P : Set S.carrier)))) A c d
  -- the operators of the relations form a two-sided ideal
  let N := Canon.QuantumRep.nullSkeinIdeal
    (S.orientation.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) ℂ A
  have hmk : ∀ y : Canon.QuantumRep.OperatorAlgebra
      (S.orientation.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) ℂ A,
      ∃ z, Ideal.Quotient.mk N (ι z) = y := fun y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨ρ y, congrArg _ (hιρ y)⟩
  let J : TwoSidedIdeal (Canon.QuantumRep.OperatorAlgebra
      (S.orientation.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) ℂ A) :=
    TwoSidedIdeal.mk' {y | ∃ z, Ideal.Quotient.mk N (ι z) = y ∧ E z ∈ R}
      ⟨0, by simp, by simp⟩
      (by
        rintro _ _ ⟨y, rfl, hy⟩ ⟨z, rfl, hz⟩
        exact ⟨y + z, by simp, by simpa using R.add_mem hy hz⟩)
      (by
        rintro _ ⟨y, rfl, hy⟩
        exact ⟨-y, by simp, by simpa using hy⟩)
      (by
        rintro y _ ⟨z, rfl, hz⟩
        obtain ⟨y, rfl⟩ := hmk y
        exact ⟨y * z, by simp, by
          rw [map_mul]
          exact (FurtherNotions.MarkedPoints.mul_mem_relations S.orientation A hS hP c d hz _).1⟩)
      (by
        rintro _ y ⟨z, rfl, hz⟩
        obtain ⟨y, rfl⟩ := hmk y
        exact ⟨z * y, by simp, by
          rw [map_mul]
          exact (FurtherNotions.MarkedPoints.mul_mem_relations S.orientation A hS hP c d hz _).2⟩)
  have hJ : ∀ {y}, y ∈ J ↔ ∃ z, Ideal.Quotient.mk N (ι z) = y ∧ E z ∈ R :=
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  obtain ⟨z, rfl⟩ := E.surjective x
  have h1 : Ideal.Quotient.mk N (ι z) ∈
      Canon.QuantumRep.meridianIdeal S.orientation.toOther ℂ A (P := P) fun q => d q := by
    refine Ideal.Quotient.eq_zero_iff_mem.1 (Eq.trans ?_ hx)
    simp only [puncturedOperatorMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, E,
      AlgEquiv.symm_apply_apply]
    rfl
  have h2 := Canon.QuantumRep.mem_of_mem_meridianIdeal (J := J) (fun q γ hγ => hJ.2 ?_) h1
  · obtain ⟨w, hw, hwR⟩ := hJ.1 h2
    have h3 := hρ _ (Ideal.Quotient.eq.1 hw.symm)
    rw [map_sub, hρι, hρι] at h3
    have h4 := (PuncturedNullSkeins.mem_nullSkeinIdeal_iff_of_punctured hp hA S hP).1 h3
    rw [map_sub] at h4
    exact (R.sub_mem_iff_left hwR).1 (le_sup_left (a := radical _ A) h4)
  · refine ⟨E.symm (FurtherNotions.MarkedPoints.pointClass S.orientation A P q) -
      algebraMap ℂ _ (peripheralValue (A : ℂ) (d q)), ?_, ?_⟩
    · rw [map_sub, map_sub, AlgHom.commutes,
        PeripheralLoop.inducedMap_pointClass S.orientation A hS q.2 hγ,
        meridianEigenvalue_eq_peripheralValue]
      rfl
    · rw [map_sub, AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
      refine le_sup_right (a := radical _ A) (Submodule.span_mono Set.subset_union_left ?_)
      simpa using FurtherNotions.MarkedPoints.sub_mul_mem_span S.orientation A hS hP d q.2 1

/-- **Closed surfaces.**  For a connected closed surface with finitely many coloured points the
operator space is the operator algebra. -/
theorem bijective_toColoured (k : ↥(P : Set S.carrier) →
      Canon.QuantumRep.suTwoColours (orderOf (A ^ 4))) (hk : ∀ p, (k p : ℕ) = d p) :
    Function.Bijective (toColoured S.orientation A P c d k hk) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, toColoured_surjective _ A P c d k hk⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h : Ideal.quotientEquivAlgOfEq ℂ (congrArg (Canon.QuantumRep.meridianIdeal
      S.orientation.toOther ℂ A) (funext fun p => (hk p).symm))
      (puncturedOperatorMap S.orientation A P d x) = 0 := hx
  exact (Submodule.Quotient.mk_eq_zero _).2 (mem_relations_of_puncturedOperatorMap_eq_zero hp hA S P
    c d ((map_eq_zero_iff _ (AlgEquiv.injective _)).1 h))

end Closed

section Diffeomorphism

variable {o A P c d k} {S' : Type*} [TopologicalSpace S'] [T2Space S'] [SecondCountableTopology S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {o' : Manifold.Orientation (𝓡 2) S'} {P' : Finset S'}
  {c' : ConnectedComponents ((𝓡 2).boundary S') → ℕ} {d' : S' → ℕ}
  {k' : ↥(P' : Set S') → Canon.QuantumRep.suTwoColours (orderOf (A ^ 4))}

omit [T2Space S] [T2Space S'] [SecondCountableTopology S] [SecondCountableTopology S'] in
/-- The restriction of a diffeomorphism to the punctured surfaces preserves orientations. -/
theorem isOrientationPreserving_puncturedEquiv (Θ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S') (hΘ : o.Preserves o' Θ)
    (hP : Θ '' (P : Set S) = P') : Canon.IsOrientationPreserving
      (o.restrictOpens (punctured (P : Set S))).toOther
      (o'.restrictOpens (punctured (P' : Set S'))).toOther
      (Published3.QuantumRep.puncturedEquiv Θ hP) :=
  (Manifold.Orientation.preserves_toOther_iff _ _ _).2
    (Manifold.Orientation.preserves_restrictOpens_of_comp (j := Θ) (fun _ => rfl)
      (fun _ => (Published3.QuantumRep.puncturedEquiv Θ hP).contMDiff.mdifferentiableAt (by simp))
      (fun _ _ => Θ.contMDiff.mdifferentiableAt (by simp)) fun x _ => hΘ x)

omit [SecondCountableTopology S] [SecondCountableTopology S'] in
/-- The restriction of a diffeomorphism to the two kinds of punctured surfaces. -/
theorem inducedMap_puncturedInclusion (Θ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S') (hΘ : o.Preserves o' Θ)
    (hP : Θ '' (P : Set S) = P')
    (z : Canon.SkeinAlgebra (o.restrictOpens (punctured (P : Set S))).toOther ℂ A) :
    Canon.SkeinAlgebra.inducedMap ℂ A (Canon.QuantumRep.puncturedDiffeo Θ hP).contMDiff
        (Canon.QuantumRep.puncturedDiffeo Θ hP).injective
        (Canon.QuantumRep.isOrientationPreserving_puncturedDiffeo Θ
          ((o.preserves_toOther_iff o' Θ).2 hΘ) hP)
        (Canon.SkeinAlgebra.inducedMap ℂ A (contMDiff_puncturedInclusion P)
          (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P) z) =
      Canon.SkeinAlgebra.inducedMap ℂ A (contMDiff_puncturedInclusion P')
        (puncturedInclusion_injective P') (isOrientationPreserving_puncturedInclusion o' P')
        (Canon.SkeinAlgebra.inducedMap ℂ A
          (Published3.QuantumRep.puncturedEquiv Θ hP).contMDiff
          (Published3.QuantumRep.puncturedEquiv Θ hP).injective
          (isOrientationPreserving_puncturedEquiv Θ hΘ hP) z) :=
  (Canon.SkeinAlgebra.map_map (Canon.QuantumRep.puncturedDiffeo Θ hP).contMDiff
    (Canon.QuantumRep.puncturedDiffeo Θ hP).injective
    (Canon.QuantumRep.isOrientationPreserving_puncturedDiffeo Θ
      ((o.preserves_toOther_iff o' Θ).2 hΘ) hP) (contMDiff_puncturedInclusion P)
    (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P)
    z).symm.trans (Canon.SkeinAlgebra.map_map (contMDiff_puncturedInclusion P')
      (puncturedInclusion_injective P') (isOrientationPreserving_puncturedInclusion o' P')
      (Published3.QuantumRep.puncturedEquiv Θ hP).contMDiff
      (Published3.QuantumRep.puncturedEquiv Θ hP).injective
      (isOrientationPreserving_puncturedEquiv Θ hΘ hP) z)

/-- **Diffeomorphisms of coloured surfaces.**  The maps of the operator spaces onto the operator
algebras carry the official isomorphism of a diffeomorphism `Θ` to the map of operator algebras. -/
theorem colouredMap_toColoured (Θ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S') (hΘ : o.Preserves o' Θ)
    (hP : Θ '' (P : Set S) = P')
    (hc : ∀ (x : (𝓡 2).boundary S) (y : (𝓡 2).boundary S'), Θ x = y →
      c' (ConnectedComponents.mk y) = c (ConnectedComponents.mk x))
    (hd : ∀ p ∈ (P : Set S), d' (Θ p) = d p) (hk : ∀ p, (k p : ℕ) = d p)
    (hk' : ∀ p, (k' p : ℕ) = d' p) (x : OperatorSpace o (P : Set S) A c d) :
    Canon.QuantumRep.colouredMap Θ ((o.preserves_toOther_iff o' Θ).2 hΘ) hP ℂ A (c := k) (c' := k')
        (fun p _ => Subtype.ext (((hk' _).trans (hd p p.2)).trans (hk p).symm))
        (toColoured o A P c d k hk x) =
      toColoured o' A P' c' d' k' hk' (Published3.QuantumRep.operatorEquiv A Θ hΘ hP hc hd x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, rfl⟩ := (skeinAlgebraEquiv ℂ A (o.restrictOpens (punctured (P : Set S)))
    finrank_euclideanSpace_fin).surjective x
  have h : Published3.QuantumRep.operatorEquiv A Θ hΘ hP hc hd (Submodule.Quotient.mk
      (skeinAlgebraEquiv ℂ A (o.restrictOpens (punctured (P : Set S)))
        finrank_euclideanSpace_fin z)) = Submodule.Quotient.mk (skeinAlgebraEquiv ℂ A
          (o'.restrictOpens (punctured (P' : Set S'))) finrank_euclideanSpace_fin
          (Canon.SkeinAlgebra.inducedMap ℂ A
            (Published3.QuantumRep.puncturedEquiv Θ hP).contMDiff
            (Published3.QuantumRep.puncturedEquiv Θ hP).injective
            (isOrientationPreserving_puncturedEquiv Θ hΘ hP) z)) :=
    congrArg Submodule.Quotient.mk (SkeinAction.skeinAlgebraEquiv_inducedMap _
      finrank_euclideanSpace_fin ℂ A _ finrank_euclideanSpace_fin _ _ _ z).symm
  refine (congrArg _ (toColoured_mk o A P c d k hk z)).trans ?_
  refine Eq.trans ?_ ((congrArg _ h).trans (toColoured_mk o' A P' c' d' k' hk' _)).symm
  exact congrArg (fun w => Ideal.Quotient.mk _ (Ideal.Quotient.mk _ w))
    (inducedMap_puncturedInclusion Θ hΘ hP z)

end Diffeomorphism

end Published3.Links.ColouredOperators

end
