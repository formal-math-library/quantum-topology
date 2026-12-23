import Canon.Bridge.Proofs.QuantumGroup.RepQ.Datum
import Canon.Bridge.Proofs.QuantumGroup.RepQ.Functor
import Canon.Lemmas.FloerLinks.Webster.IntegralWeylModule
import Canon.Lemmas.FloerLinks.Webster.WeightBasis
import Canon.Lemmas.Links3.Proofs.QuantumGroup.HighestWeightRep

/-!
# Objects of `Rep_q(G)` as weight representations

An object of `Rep_q(G)` that is free of finite rank is a weight representation of the root datum of
`G`. Over a field in which `q` is no root of unity every weight representation is a direct summand
of a sum of such objects: it is a sum of simple representations with a highest weight vector, and
the Weyl module of the same highest weight contains the simple one.

## Main definitions and results

* `Published3.Links.StandardSeries.weightRep`: the weight representation of an object.
* `Published3.Links.StandardSeries.exists_sum_comp_eq_id`: the identity of a weight representation
  is a sum of maps through objects.
-/

universe u

open CategoryTheory QuantumGroup

noncomputable section

namespace Published3.Links.StandardSeries

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- The root datum of `G`, on its simple roots and its weight lattice. -/
abbrev rootDatum (G : ReductiveDatum I Λ) :
    Canon.RootDatum (G.otherCartan (Equiv.refl I)) Λ :=
  G.otherRootDatum (Equiv.refl I) (AddEquiv.refl Λ)

/-- The simple roots of `G` are linearly independent. -/
theorem rootHom_injective (G : ReductiveDatum I Λ) : Function.Injective (rootDatum G).rootHom :=
  Canon.WeightRepresentation.HighestVector.rootHom_injective
    (G.isReductive_otherRootDatum (Equiv.refl I) (AddEquiv.refl Λ)).finiteType

/-- An object of `Rep_q(G)` that is free of finite rank is a weight representation: the weight
spaces are the same, and the first divided powers act as `E i` and `F i`. -/
@[reducible]
def weightRep (V : FreeLusztigRep G k q) : Canon.WeightRepresentation (rootDatum G) q where
  space := V.obj.V
  free := V.property.2
  finite := V.property.1
  weightSpace := V.obj.weight
  weightSpace_indep := V.obj.iSupIndep_weight
  iSup_weightSpace := V.obj.iSup_weight
  E i := V.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1)
  F i := V.obj.ρ (RestrictedUq.F G.latticeDatum k q i 1)
  E_mem i x v hv := by simpa using V.obj.E_mem i 1 x v hv
  F_mem i x v hv := by simpa using V.obj.F_mem i 1 x v hv
  E_F_self i x v hv := by
    rw [otherQInt_eq]
    exact V.obj.rho_E_F_sub_apply i hv
  E_F_ne i j h := by rw [← map_mul, ← map_mul, RestrictedUq.E_mul_F_comm _ _ _ h]
  serre_E i j h := by
    have h0 := congrArg V.obj.ρ (RestrictedUq.qSerre_E G.latticeDatum k q h)
    rw [map_qSerre, map_zero] at h0
    simpa [Canon.CartanDatum.quantumSerre, qSerre, otherQBinom_eq] using! h0
  serre_F i j h := by
    have h0 := congrArg V.obj.ρ (RestrictedUq.qSerre_F G.latticeDatum k q h)
    rw [map_qSerre, map_zero] at h0
    simpa [Canon.CartanDatum.quantumSerre, qSerre, otherQBinom_eq] using! h0

/-- `K i` acts as the element `K` of the quantum group for the simple root. -/
theorem weightRep_K (V : FreeLusztigRep G k q) (i : I) :
    (weightRep V).K i = V.obj.ρ (RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i)) :=
  (weightRep V).ext_weight fun x v hv => by
    rw [(weightRep V).K_apply i hv, V.obj.K_apply _ x v hv]
    congr 2
    rw [Canon.WeightRepresentation.KValue, ← zpow_natCast, ← zpow_mul]
    rfl

/-- `K i⁻¹` acts as the element `K` of the quantum group for the negative of the simple root. -/
theorem weightRep_Kinv (V : FreeLusztigRep G k q) (i : I) :
    (weightRep V).Kinv i =
      V.obj.ρ (RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i)) :=
  (weightRep V).ext_weight fun x v hv => by
    rw [(weightRep V).Kinv_apply i hv, V.obj.K_apply _ x v hv]
    congr 2
    rw [Canon.WeightRepresentation.KValue, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
    rfl

variable {F : Type u} [Field F] {p : Fˣ}

/-- Every dominant weight is the weight of a highest weight vector of an object of `Rep_q(G)`. -/
theorem exists_highestVector (p : Fˣ) {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) :
    ∃ (M : FreeLusztigRep G F p) (h : (weightRep M).HighestVector), h.weight = x := by
  classical
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  let n : I → ℕ := fun i => (G.coroot i x).toNat
  have hn : ∀ i, G.coroot i x = n i := fun i => (Int.toNat_of_nonneg (hx i)).symm
  obtain ⟨N, e, deg, top, -, he, hspan, htop, -⟩ :=
    FloerLinks.Webster.exists_weightBasis G.cartan n G.isFiniteType hw
  refine ⟨⟨FloerLinks.Webster.weylModule G n x hn e deg he hspan F p,
    inferInstanceAs (Module.Finite F (Fin N → F)), inferInstanceAs (Module.Free F (Fin N → F))⟩,
    ⟨x, FloerLinks.Webster.specVec G n e F p (IntegrableModule.RootForm.vector _ n),
      fun h => ?_, ?_, fun i => ?_⟩, rfl⟩
  · have h1 : FloerLinks.Webster.specVec G n e F p (IntegrableModule.RootForm.vector _ n) =
        Pi.single top 1 :=
      (congrArg _ htop.symm).trans (FloerLinks.Webster.specVec_basis G n e F p top)
    exact Pi.single_ne_zero_iff.2 (one_ne_zero (α := F)) (h1.symm.trans h)
  · have h := FloerLinks.Webster.specVec_mem_coordDegree G n x e deg he F p
      (IntegrableModule.vector_mem_weightSpace G.cartan n)
    rwa [Finsupp.sum_zero_index, sub_zero] at h
  · exact FloerLinks.Webster.weylRep_E_vector G n x hn e deg he hspan F p i one_ne_zero

/-- Where `q` is no root of unity, the identity of a weight representation is a sum of maps through
objects of `Rep_q(G)`. -/
theorem exists_sum_comp_eq_id (hp : ∀ n : ℕ, 0 < n → p ^ n ≠ 1)
    (U : Canon.WeightRepresentation (rootDatum G) p) :
    ∃ (n : ℕ) (M : Fin n → FreeLusztigRep G F p) (f : ∀ k, U ⟶ weightRep (M k))
      (g : ∀ k, weightRep (M k) ⟶ U),
      ∀ u, ∑ k, (g k).toLinearMap ((f k).toLinearMap u) = u := by
  have hD := (G.isReductive_otherRootDatum (Equiv.refl I) (AddEquiv.refl Λ)).finiteType
  obtain ⟨n, h, φ, hφ⟩ := Canon.WeightRepresentation.exists_sum_eq_id hD hp U
  have hdom : ∀ k i, 0 ≤ G.coroot i (h k).weight := fun k i => by
    let := U.toWeightLattice.toModule hp
    have := U.toWeightLattice.isScalarTower hp
    have : FiniteDimensional F U.toWeightLattice.space := U.finite
    exact Canon.QuantumGroup.isDominant_of_singular hp ((h k).isHighestWeightVector hp) i
  choose M h' hw using fun k => exists_highestVector (G := G) p (hdom k)
  have e := fun k => ((h k).nonempty_iso hD hp (h' k) (hw k).symm).some
  choose r hr using fun k => (h' k).generated.exists_leftInverse_incl hD hp
  refine ⟨n, M, fun k => φ k ≫ (e k).hom ≫ (h' k).generated.incl,
    fun k => r k ≫ (e k).inv ≫ (h k).generated.incl, fun u => ?_⟩
  have hsum := congrArg (AddMonoidHom.mk' (fun f : U ⟶ U => f.toLinearMap u) fun _ _ => rfl) hφ
  rw [map_sum] at hsum
  refine (Finset.sum_congr rfl fun k _ => ?_).trans hsum
  change ((φ k ≫ (e k).hom ≫ (h' k).generated.incl) ≫
    r k ≫ (e k).inv ≫ (h k).generated.incl).toLinearMap u = _
  simp only [Category.assoc]
  rw [reassoc_of% (hr k), Iso.hom_inv_id_assoc]
  rfl

end Published3.Links.StandardSeries
