import Canon.Lemmas.Links3.Proofs.QuantumRep.PeripheralLoop
import Canon.Lemmas.Links3.Proofs.QuantumRep.PuncturedNullSkeins
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointedSurface

/-!
# Quantum representations

The proofs let the mapping class group of a surface act on its operator algebra, the skein algebra
modulo the skeins that act by zero on the state spaces of all the standard handlebodies into whose
boundary the surface embeds.  With coloured marked points, the loops around a marked point are also
set equal to a scalar.  Officially it acts on the operator space `QuantumRep.OperatorSpace`, where
the skeins that vanish in every embedding of the thickened surface in `ℝ³` are zero.

For connected surfaces, at a parameter of order `2p` with `3 ≤ p`, the two are isomorphic with the
actions of the mapping classes.

## Main results

* `Published3.Links.QuantumRepresentation.exists_equiv_operatorAlgebra_of_closed`: closed surfaces.
* `Published3.Links.QuantumRepresentation.exists_equiv_operatorAlgebra_of_punctured`: punctured
  surfaces.
* `Published3.Links.QuantumRepresentation.exists_equiv_colouredOperatorAlgebra`: closed surfaces
  with coloured marked points.
-/

open Function Module Set
open scoped Manifold ContDiff
open FurtherNotions.ColouredCylinder FurtherNotions.MarkedPoints QuantumRep Skein Skein.OtherBridge

noncomputable section

namespace Published3.Links.QuantumRepresentation

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩

section Inclusion

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (o : Manifold.Orientation (𝓡 2) S) (A : ℂˣ) (P : Finset S)

/-- The inclusion of the punctured surfaces induces an isomorphism of skein algebras, which keeps
the null skeins. -/
theorem exists_inverse :
    ∃ r : Canon.SkeinAlgebra (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) ℂ A →
        Canon.SkeinAlgebra (o.restrictOpens (punctured (P : Set S))).toOther ℂ A,
      (∀ y, Canon.SkeinAlgebra.inducedMap ℂ A (contMDiff_puncturedInclusion P)
        (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P) (r y) =
          y) ∧
      (∀ x, r (Canon.SkeinAlgebra.inducedMap ℂ A (contMDiff_puncturedInclusion P)
        (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P) x) =
          x) ∧
      ∀ y ∈ Canon.QuantumRep.nullSkeinIdeal _ ℂ A, r y ∈ Canon.QuantumRep.nullSkeinIdeal _ ℂ A := by
  have hc : ∀ x : Canon.QuantumRep.puncturedOpens P, (x : S) ∈ punctured (P : Set S) :=
    fun x hx => x.2 (P.finite_toSet.isClosed.closure_eq ▸ hx)
  have hρ := contMDiff_opensMap (I := 𝓡 2) contMDiff_id hc
  have hρi := injective_opensMap injective_id hc
  have hρo : Canon.IsOrientationPreserving
      (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P))
      (o.restrictOpens (punctured (P : Set S))).toOther (opensMap _ _ id hc) := by
    rw [← Manifold.Orientation.toOther_restrictOpens o (Canon.QuantumRep.puncturedOpens P)]
    exact (Manifold.Orientation.preserves_toOther_iff _ _ _).2
      (preserves_opensMap contMDiff_id (Manifold.Orientation.Preserves.id o) hc)
  refine ⟨Canon.SkeinAlgebra.inducedMap ℂ A hρ hρi hρo, fun y => ?_, fun x => ?_, fun y hy =>
    inducedMap_mem_nullSkeinIdeal hρ hρi hρo hy⟩
  · rw [← Canon.SkeinAlgebra.map_map]
    exact Canon.SkeinAlgebra.map_id_apply y
  · rw [← Canon.SkeinAlgebra.map_map]
    exact Canon.SkeinAlgebra.map_id_apply x

variable [SecondCountableTopology S]

/-- The map of the skein algebra of the punctured surface to its operator algebra in the proofs, in
which no loop has been made a scalar. -/
def operatorMap : SkeinAlgebra (o.restrictOpens (punctured (P : Set S))) ℂ A →ₐ[ℂ]
    Canon.QuantumRep.OperatorAlgebra (o.toOther.restrict (Canon.QuantumRep.puncturedOpens P)) ℂ A :=
  (Ideal.Quotient.mkₐ ℂ _).comp ((Canon.SkeinAlgebra.inducedMap ℂ A (contMDiff_puncturedInclusion P)
    (puncturedInclusion_injective P) (isOrientationPreserving_puncturedInclusion o P)).comp
    (skeinAlgebraEquiv ℂ A (o.restrictOpens (punctured (P : Set S)))
      finrank_euclideanSpace_fin).symm.toAlgHom)

/-- The value of the map on a skein. -/
theorem operatorMap_apply (x : SkeinAlgebra (o.restrictOpens (punctured (P : Set S))) ℂ A) :
    operatorMap o A P x = Ideal.Quotient.mk _ (Canon.SkeinAlgebra.inducedMap ℂ A
      (contMDiff_puncturedInclusion P) (puncturedInclusion_injective P)
      (isOrientationPreserving_puncturedInclusion o P) ((skeinAlgebraEquiv ℂ A _
        finrank_euclideanSpace_fin).symm x)) :=
  rfl

/-- The map to the operator algebra of a coloured surface. -/
theorem puncturedOperatorMap_apply (d : S → ℕ)
    (x : SkeinAlgebra (o.restrictOpens (punctured (P : Set S))) ℂ A) :
    puncturedOperatorMap o A P d x = Ideal.Quotient.mk
      (Canon.QuantumRep.meridianIdeal o.toOther ℂ A (P := P) fun p => d p) (operatorMap o A P x) :=
  rfl

/-- The map is onto. -/
theorem operatorMap_surjective : Surjective (operatorMap o A P) := fun y => by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r, hr, -, -⟩ := exists_inverse o A P
  refine ⟨skeinAlgebraEquiv ℂ A _ finrank_euclideanSpace_fin (r y), ?_⟩
  rw [operatorMap_apply, AlgEquiv.symm_apply_apply, hr]

/-- The skeins that go to zero are the null skeins. -/
theorem mem_nullSkeinIdeal_of_operatorMap_eq_zero
    {x : SkeinAlgebra (o.restrictOpens (punctured (P : Set S))) ℂ A}
    (hx : operatorMap o A P x = 0) :
    (skeinAlgebraEquiv ℂ A (o.restrictOpens (punctured (P : Set S)))
      finrank_euclideanSpace_fin).symm x ∈ Canon.QuantumRep.nullSkeinIdeal _ ℂ A := by
  obtain ⟨r, -, hr, hr0⟩ := exists_inverse o A P
  rw [operatorMap_apply, Ideal.Quotient.eq_zero_iff_mem] at hx
  have h := hr0 _ hx
  rwa [hr] at h

/-- **Equivariance.**  The map to the operator algebra of a coloured surface carries the image of a
link under a diffeomorphism to the image of its operator. -/
theorem puncturedOperatorMap_eq_of_shadow {d : S → ℕ}
    (hd : ∀ x : ↥(P : Set S), d x ∈ Canon.QuantumRep.suTwoColours (orderOf (A ^ 4)))
    (f : Surface.diffeoGroup o (P : Set S))
    (hf : Canon.MappingClassGroup.mk o.toOther _ (Surface.diffeoGroupEquivOther o _ f) ∈
      Canon.QuantumRep.colourPreservingSubgroup o.toOther (P := P) fun x => d x)
    {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (P : Set S) × ℝ)}
    (h : shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L) :
    puncturedOperatorMap o A P d (SkeinModule.mk _ ℂ A L') =
      Canon.colouredQuantumRepresentation o.toOther ℂ A (fun x => ⟨d x, hd x⟩) ⟨_, hf⟩
        (puncturedOperatorMap o A P d (SkeinModule.mk _ ℂ A L)) := by
  obtain ⟨y, hy, hy'⟩ := exists_puncturedOperatorMap_eq o A P d f (SkeinModule.mk _ ℂ A L)
  rw [skeinMap_mk f.2 A h] at hy'
  exact hy'.trans ((congrArg _ hy).trans (Canon.colouredQuantumRepresentation_apply o.toOther ℂ A
    (fun x => ⟨d x, hd x⟩) ⟨_, hf⟩ y)).symm

end Inclusion

section Unmarked

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  (o : Manifold.Orientation (𝓡 2) F) {A : ℂˣ}

/-- **The quantum representation without marked points.**  When the null skeins of the proofs are
the skeins of the official radical, the official operator space and the operator algebra of the
proofs are isomorphic.  The class of a framed link goes to the class of the link with a vector field
that it thickens, and the mapping classes act in the same way. -/
theorem exists_equiv_operatorAlgebra
    (h : ∀ x : Canon.SkeinAlgebra o.toOther ℂ A,
      x ∈ Canon.QuantumRep.nullSkeinIdeal o.toOther ℂ A ↔
        skeinAlgebraEquiv ℂ A o finrank_euclideanSpace_fin x ∈ radical (thickenedOrientation o) A)
    (c : ConnectedComponents ((𝓡 2).boundary F) → ℕ) (d : F → ℕ) :
    ∃ Ψ : OperatorSpace o (∅ : Set F) A c d ≃ₗ[ℂ] Canon.QuantumRep.OperatorAlgebra o.toOther ℂ A,
      (∀ (K : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × Canon.openUnitInterval))
        (U : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
        (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set F) × ℝ)),
        thickeningClass K = Quotient.mk _ U → (U : Set (F × ℝ)) = shadow L →
          Ψ (OperatorSpace.mk o ∅ A c d L) =
            Ideal.Quotient.mk _ (Canon.SkeinAlgebra.mk o.toOther ℂ A K)) ∧
      ∀ (f : Surface.diffeoGroup o (∅ : Set F)) (x : OperatorSpace o (∅ : Set F) A c d),
        Ψ (rep o ∅ A c d (QuotientGroup.mk f) (preservesColours_empty d _) x) =
          Canon.quantumRepresentation o.toOther ℂ A
            (Canon.MappingClassGroup.mk o.toOther ∅ (Surface.diffeoGroupEquivOther o ∅ f))
            (Ψ x) := by
  let Φ := forgetDiffeomorph (Diffeomorph.refl (𝓡 2) F ∞)
  have hΦ := preserves_forgetDiffeomorph (Diffeomorph.refl (𝓡 2) F ∞)
    (Manifold.Orientation.Preserves.id o)
  let e := skeinAlgebraEquiv ℂ A o finrank_euclideanSpace_fin
  let θ := ((Ideal.Quotient.mkₐ ℂ (Canon.QuantumRep.nullSkeinIdeal o.toOther ℂ A)).toLinearMap.comp
    e.symm.toLinearMap).comp (SkeinModule.mapEquiv (R := ℂ) (A := A) Φ hΦ).toLinearMap
  have hθ : Surjective θ := (Ideal.Quotient.mk_surjective.comp e.symm.surjective).comp
    (SkeinModule.mapEquiv Φ hΦ).surjective
  have hker : relations (thickenedOrientation (o.restrictOpens (punctured (∅ : Set F)))) A c d =
      LinearMap.ker θ := by
    have : IsEmpty ((𝓡 2).boundary F) := by
      rw [isEmpty_coe_sort]
      exact ModelWithCorners.Boundaryless.boundary_eq_empty
    ext x
    rw [relations_eq_radical, LinearMap.mem_ker]
    refine (map_mem_radical_iff Φ hΦ).symm.trans (Iff.trans ?_ Ideal.Quotient.eq_zero_iff_mem.symm)
    rw [h]
    exact iff_of_eq (congrArg (· ∈ _) (e.apply_symm_apply _).symm)
  let Ψ : OperatorSpace o (∅ : Set F) A c d ≃ₗ[ℂ] Canon.QuantumRep.OperatorAlgebra o.toOther ℂ A :=
    (Submodule.quotEquivOfEq _ _ hker).trans (θ.quotKerEquivOfSurjective hθ)
  have hΨ : ∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set F) × ℝ))
      (U : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)), (U : Set (F × ℝ)) = shadow L →
      Ψ (OperatorSpace.mk o ∅ A c d L) =
        Ideal.Quotient.mk _ (e.symm (SkeinModule.mk (thickenedOrientation o) ℂ A U)) :=
    fun L U hU => congrArg (fun x => Ideal.Quotient.mk _ (e.symm x))
      (SkeinModule.map_mk_of_coe_eq Φ.contMDiff Φ.injective hΦ hU)
  refine ⟨Ψ, fun K U L hK hU => ?_, fun f x => ?_⟩
  · rw [hΨ L U hU, ← skeinAlgebraEquiv_mk ℂ A o finrank_euclideanSpace_fin K U hK,
      AlgEquiv.symm_apply_apply]
  · have hfs := Surface.contMDiff_of_mem_diffeoGroup f.2
    have hfo := (Manifold.Orientation.preserves_toOther_iff o o (f : F ≃ₜ F)).2 f.2.1.1.2.2
    let T := Canon.quantumRepresentation o.toOther ℂ A
      (Canon.MappingClassGroup.mk o.toOther ∅ (Surface.diffeoGroupEquivOther o ∅ f))
    refine LinearMap.congr_fun (f := Ψ.toLinearMap.comp
      (rep o ∅ A c d (QuotientGroup.mk f) (preservesColours_empty d _)).toLinearMap)
      (g := T.toLinearMap.comp Ψ.toLinearMap)
      (LinearMap.ext_on_range (span_range_operatorSpace_mk o ∅ A c d) fun L => ?_) x
    obtain ⟨L', hL'⟩ := exists_shadow_eq_image f.2 L
    let U : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) := L.map Φ
    let U' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ) := U.map (Prod.map (f : F ≃ₜ F) id)
    have hU : (U : Set (F × ℝ)) = shadow L := FramedLink.coe_map Φ.contMDiff Φ.injective hΦ L
    have hU' : (U' : Set (F × ℝ)) = shadow L' :=
      (FramedLink.coe_map_prodMap_id hfs (f : F ≃ₜ F).injective f.2.1.1.2.2 U).trans
        ((congrArg _ hU).trans hL'.symm)
    have h1 : Canon.SkeinAlgebra.inducedMap ℂ A hfs (f : F ≃ₜ F).injective hfo
        (e.symm (SkeinModule.mk (thickenedOrientation o) ℂ A U)) =
        e.symm (SkeinModule.mk (thickenedOrientation o) ℂ A U') := by
      rw [← e.symm_apply_apply (Canon.SkeinAlgebra.inducedMap _ _ _ _ _ _),
        SkeinAction.skeinAlgebraEquiv_inducedMap o finrank_euclideanSpace_fin ℂ A o
          finrank_euclideanSpace_fin hfs (f : F ≃ₜ F).injective hfo, AlgEquiv.apply_symm_apply,
        SkeinModule.map_prodMap_id_mk hfs (f : F ≃ₜ F).injective f.2.1.1.2.2]
    exact (congrArg Ψ (rep_mk_of_shadow (A := A) (c := c) (preservesColours_empty d _) f rfl
      hL')).trans ((hΨ L' _ hU').trans ((congrArg (Ideal.Quotient.mk _) h1).symm.trans
        (congrArg T (hΨ L _ hU)).symm))

end Unmarked

/-- Under a surjective map of algebras, a two-sided ideal above the kernel is the preimage of a
two-sided ideal. -/
theorem exists_twoSidedIdeal {k K B : Type*} [CommRing k] [Ring K] [Algebra k K] [Ring B]
    [Algebra k B] {q : K →ₐ[k] B} (hq : Surjective q) {N : Submodule k K}
    (hN : ∀ x ∈ N, ∀ y, y * x ∈ N ∧ x * y ∈ N) (h0 : ∀ x, q x = 0 → x ∈ N) :
    ∃ J : TwoSidedIdeal B, ∀ x, q x ∈ J ↔ x ∈ N := by
  have h1 : 0 ∈ q '' N := ⟨0, N.zero_mem, map_zero q⟩
  refine ⟨TwoSidedIdeal.mk' (q '' N) h1 ?_ ?_ ?_ ?_, fun x => ?_⟩
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, N.add_mem hx hy, map_add q x y⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, N.neg_mem hx, map_neg q x⟩
  · rintro a _ ⟨x, hx, rfl⟩
    obtain ⟨b, rfl⟩ := hq a
    exact ⟨b * x, (hN x hx b).1, map_mul q b x⟩
  · rintro _ a ⟨x, hx, rfl⟩
    obtain ⟨b, rfl⟩ := hq a
    exact ⟨x * b, (hN x hx b).2, map_mul q x b⟩
  · rw [TwoSidedIdeal.mem_mk']
    refine ⟨?_, mem_image_of_mem q⟩
    rintro ⟨y, hy, hyx⟩
    simpa using N.add_mem (h0 (x - y) (by rw [map_sub, hyx, sub_self])) hy

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
  (S : BordismB.ClosedOrientedManifold 2) [ConnectedSpace S.carrier]
  [SecondCountableTopology S.carrier]
include hp hA

/-- **The quantum representation of a closed surface.**  For a connected closed surface, at a
parameter of order `2p` with `3 ≤ p`, the quantum representation of the proofs is the official
one. -/
theorem exists_equiv_operatorAlgebra_of_closed
    (c : ConnectedComponents ((𝓡 2).boundary S.carrier) → ℕ) (d : S.carrier → ℕ) :
    ∃ Ψ : OperatorSpace S.orientation (∅ : Set S.carrier) A c d ≃ₗ[ℂ]
        Canon.QuantumRep.OperatorAlgebra S.orientation.toOther ℂ A,
      (∀ (K : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (S.carrier × Canon.openUnitInterval))
        (U : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ))
        (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S.carrier) × ℝ)),
        thickeningClass K = Quotient.mk _ U → (U : Set (S.carrier × ℝ)) = shadow L →
          Ψ (OperatorSpace.mk S.orientation ∅ A c d L) =
            Ideal.Quotient.mk _ (Canon.SkeinAlgebra.mk S.orientation.toOther ℂ A K)) ∧
      ∀ (f : Surface.diffeoGroup S.orientation (∅ : Set S.carrier))
        (x : OperatorSpace S.orientation (∅ : Set S.carrier) A c d),
        Ψ (rep S.orientation ∅ A c d (QuotientGroup.mk f) (preservesColours_empty d _) x) =
          Canon.quantumRepresentation S.orientation.toOther ℂ A
            (Canon.MappingClassGroup.mk S.orientation.toOther ∅
              (Surface.diffeoGroupEquivOther S.orientation ∅ f)) (Ψ x) :=
  exists_equiv_operatorAlgebra S.orientation
    (fun _ => NullSkeins.mem_nullSkeinIdeal_iff_of_closed hp hA S) c d

/-- **The quantum representation of a punctured surface.**  The same holds for a connected closed
surface without finitely many points, as an open surface without marked points. -/
theorem exists_equiv_operatorAlgebra_of_punctured {M : Set S.carrier} (hM : M.Finite)
    {o : Manifold.Orientation (𝓡 2) (punctured M)} (ho : o = S.orientation.restrictOpens _)
    (c : ConnectedComponents ((𝓡 2).boundary (punctured M)) → ℕ) (d : punctured M → ℕ) :
    ∃ Ψ : OperatorSpace o (∅ : Set (punctured M)) A c d ≃ₗ[ℂ]
        Canon.QuantumRep.OperatorAlgebra o.toOther ℂ A,
      (∀ (K : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (punctured M × Canon.openUnitInterval))
        (U : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured M × ℝ))
        (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set (punctured M)) × ℝ)),
        thickeningClass K = Quotient.mk _ U → (U : Set (punctured M × ℝ)) = shadow L →
          Ψ (OperatorSpace.mk o ∅ A c d L) =
            Ideal.Quotient.mk _ (Canon.SkeinAlgebra.mk o.toOther ℂ A K)) ∧
      ∀ (f : Surface.diffeoGroup o (∅ : Set (punctured M)))
        (x : OperatorSpace o (∅ : Set (punctured M)) A c d),
        Ψ (rep o ∅ A c d (QuotientGroup.mk f) (preservesColours_empty d _) x) =
          Canon.quantumRepresentation o.toOther ℂ A
            (Canon.MappingClassGroup.mk o.toOther ∅ (Surface.diffeoGroupEquivOther o ∅ f))
            (Ψ x) := by
  subst ho
  exact exists_equiv_operatorAlgebra _
    (fun _ => PuncturedNullSkeins.mem_nullSkeinIdeal_iff_of_punctured hp hA S hM) c d

/-- **The relations of a coloured surface.**  The map of the skein algebra of the punctured surface
to the operator algebra of the proofs kills nothing but the relations of the official operator
space. -/
theorem ker_puncturedOperatorMap (P : Finset S.carrier)
    (c : ConnectedComponents ((𝓡 2).boundary S.carrier) → ℕ) (d : S.carrier → ℕ) :
    LinearMap.ker (puncturedOperatorMap S.orientation A P d).toLinearMap =
      relations (puncturedOrientation S P) A c d := by
  refine le_antisymm (fun x hx => ?_) fun x hx =>
    puncturedOperatorMap_eq_zero_of_mem_relations S.orientation A P c d hx
  obtain ⟨g, hS⟩ := FurtherNotions.PointAction.exists_isOfType S
  obtain ⟨J, hJ⟩ := exists_twoSidedIdeal (operatorMap_surjective S.orientation A P)
    (N := relations (puncturedOrientation S P) A c d)
    (fun x hx => mul_mem_relations S.orientation A hS P.finite_toSet c d hx) fun x hx => by
      have h := (PuncturedNullSkeins.mem_nullSkeinIdeal_iff_of_punctured hp hA S P.finite_toSet).1
        (mem_nullSkeinIdeal_of_operatorMap_eq_zero S.orientation A P hx)
      rw [AlgEquiv.apply_symm_apply] at h
      exact Submodule.mem_sup_left h
  have hx' : puncturedOperatorMap S.orientation A P d x = 0 := hx
  rw [puncturedOperatorMap_apply, Ideal.Quotient.eq_zero_iff_mem] at hx'
  refine (hJ x).1 (Canon.QuantumRep.mem_of_mem_meridianIdeal (fun z γ hγ => ?_) hx')
  have h := operatorMap_apply S.orientation A P (pointClass S.orientation A P z)
  rw [PeripheralLoop.inducedMap_pointClass S.orientation A hS z.2 hγ] at h
  rw [← h, meridianEigenvalue_eq_peripheralValue, ← AlgHom.commutes (operatorMap S.orientation A P),
    ← map_sub, hJ]
  have h1 := sub_mul_mem_span S.orientation A hS P.finite_toSet d z.2 1
  rw [mul_one] at h1
  exact Submodule.mem_sup_right (Submodule.span_mono subset_union_left h1)

/-- **The coloured quantum representation.**  For a connected closed surface `S` with marked points
`P` and colours `d`, at a parameter `A` of order `2p` with `3 ≤ p`, the official operator space and
the operator algebra of the proofs are isomorphic.  The class of a framed link goes to the class of
the link with a vector field that it thickens, and the isomorphism carries the official action of a
mapping class that preserves the colours to the action in the proofs. -/
theorem exists_equiv_colouredOperatorAlgebra (P : Finset S.carrier)
    (c : ConnectedComponents ((𝓡 2).boundary S.carrier) → ℕ) {d : S.carrier → ℕ}
    (hd : ∀ x : ↥(P : Set S.carrier), d x ∈ Canon.QuantumRep.suTwoColours (orderOf (A ^ 4))) :
    ∃ Ψ : OperatorSpace S.orientation (P : Set S.carrier) A c d ≃ₗ[ℂ]
        Canon.QuantumRep.ColouredOperatorAlgebra S.orientation.toOther ℂ A fun x => ⟨d x, hd x⟩,
      (∀ (K : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ))
          (punctured (P : Set S.carrier) × Canon.openUnitInterval))
        (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (P : Set S.carrier) × ℝ)),
        thickeningClass K = Quotient.mk _ L →
          Ψ (OperatorSpace.mk S.orientation P A c d L) =
            Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (Canon.SkeinAlgebra.inducedMap ℂ A
              (contMDiff_puncturedInclusion P) (puncturedInclusion_injective P)
              (isOrientationPreserving_puncturedInclusion S.orientation P)
              (Canon.SkeinAlgebra.mk _ ℂ A K)))) ∧
      ∀ (f : Surface.diffeoGroup S.orientation (P : Set S.carrier))
        (hf : PreservesColours d (QuotientGroup.mk f : Surface.Mod S.orientation _)),
        ∃ hf' : Canon.MappingClassGroup.mk S.orientation.toOther _
            (Surface.diffeoGroupEquivOther S.orientation _ f) ∈
          Canon.QuantumRep.colourPreservingSubgroup S.orientation.toOther fun x => d x,
        ∀ x, Ψ (rep S.orientation P A c d (QuotientGroup.mk f) hf x) =
          Canon.colouredQuantumRepresentation S.orientation.toOther ℂ A _ ⟨_, hf'⟩ (Ψ x) := by
  let θ := (puncturedOperatorMap S.orientation A P d).toLinearMap
  let Ψ : OperatorSpace S.orientation (P : Set S.carrier) A c d ≃ₗ[ℂ]
      Canon.QuantumRep.ColouredOperatorAlgebra S.orientation.toOther ℂ A fun x => ⟨d x, hd x⟩ :=
    (Submodule.quotEquivOfEq _ _ (ker_puncturedOperatorMap hp hA S P c d).symm).trans
      (θ.quotKerEquivOfSurjective (puncturedOperatorMap_surjective S.orientation A P d))
  have hΨ : ∀ L, Ψ (OperatorSpace.mk S.orientation P A c d L) =
      puncturedOperatorMap S.orientation A P d (SkeinModule.mk _ ℂ A L) := fun L => rfl
  refine ⟨Ψ, fun K L hKL => ?_, fun f hf => ⟨fun x => hf f rfl x x.2, fun x => ?_⟩⟩
  · rw [hΨ, puncturedOperatorMap_apply, operatorMap_apply,
      ← skeinAlgebraEquiv_mk ℂ A _ finrank_euclideanSpace_fin K L hKL, AlgEquiv.symm_apply_apply]
  · have hf' : Canon.MappingClassGroup.mk S.orientation.toOther _
        (Surface.diffeoGroupEquivOther S.orientation _ f) ∈
        Canon.QuantumRep.colourPreservingSubgroup S.orientation.toOther fun x => d x :=
      fun x => hf f rfl x x.2
    let T := Canon.colouredQuantumRepresentation S.orientation.toOther ℂ A
      (fun x => ⟨d x, hd x⟩) ⟨_, hf'⟩
    refine LinearMap.congr_fun (f := Ψ.toLinearMap.comp
      (rep S.orientation P A c d (QuotientGroup.mk f) hf).toLinearMap)
      (g := T.toLinearMap.comp Ψ.toLinearMap) (LinearMap.ext_on_range
        (span_range_operatorSpace_mk S.orientation P A c d) fun L => ?_) x
    obtain ⟨L', hL'⟩ := exists_shadow_eq_image f.2 L
    exact (congrArg Ψ (rep_mk_of_shadow (A := A) (c := c) hf f rfl hL')).trans
      ((hΨ L').trans ((puncturedOperatorMap_eq_of_shadow S.orientation A P hd f hf' hL').trans
        (congrArg T (hΨ L)).symm))

end Published3.Links.QuantumRepresentation
