import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CoprimePair
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyLiftGeneric

/-!
# The torsor where the two roots are coprime

Over a smooth algebra of the parameters in which the root is invertible the torsor of the family
lies in the graphs at coprime roots, if its closed points are twisted graphs; so with a second
lattice it lies in the coprime part.

## Main results

* `LanglandsSatake.preimage_familyTorsor_subset_range_rootGraph`.
* `LanglandsSatake.preimage_familyTorsor_subset_range_coprimeTorsor`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Polynomial

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (ρ : MatrixRealisation k H) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {N a : ℕ} {R : Type u} [CommRing R]
  [Algebra k R] {s : R} {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra.Smooth k R']
  (σ : R →ₐ[k] R') (hs : IsUnit (σ s)) {r q : R'[X]} (hq : IsRootMultiplier N a (σ s) r q)
  (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H Λ)
  (hclosed : (familyTorsor ρ a (N + a) N s :
      Set (graphAmbient ρ a (N + a) ⨯ baseOver k R).left) ∩ closedPoints _ ⊆
    twistedPoints ρ a (N + a) N s)

include hG P hclosed in
/-- **Where the root is invertible the torsor consists of graphs at coprime roots.** -/
theorem preimage_familyTorsor_subset_range_rootGraph :
    (prod.map (𝟙 (graphAmbient ρ a (N + a))) (baseMap k σ)).left ⁻¹'
        (familyTorsor ρ a (N + a) N s : Set _) ⊆
      Set.range (rootGraph ρ (rfl : N + a = N + a) hs hq).left := by
  have := smooth_graphAmbient ρ a (N + a)
  have : Smooth (baseOver k R').hom :=
    (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).2 (RingHom.smooth_algebraMap.2 inferInstance)
  have := locallyOfFiniteType_prod (graphAmbient ρ a (N + a)) (baseOver k R')
  have := isClosedImmersion_rootGraph ρ (rfl : N + a = N + a) hs hq
  refine subset_of_forall_point
    ((familyTorsor ρ a (N + a) N s).isClosed.preimage (Scheme.Hom.continuous _))
    (rootGraph ρ (rfl : N + a = N + a) hs hq).left.isClosedEmbedding.isClosed_range
    fun (z : baseOver k k ⟶ _) hz => ?_
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_point (k := k) (A := k) (x := 𝟙 _) (Category.id_comp _)
    (z ≫ prod.snd : baseOver k k ⟶ baseOver k R')
  rw [Category.id_comp] at hψ
  have hz₂ : z ≫ prod.snd = baseMap k ψ := Over.OverMorphism.ext hψ
  have e : z = (z ≫ prod.fst) ≫ rationalSlice ψ _ := by
    rw [comp_rationalSlice, ← hz₂]
    refine Limits.prod.hom_ext ?_ ?_ <;> simp [prod.lift_fst, prod.lift_snd]
  have e' : z ≫ prod.map (𝟙 _) (baseMap k σ) =
      (z ≫ prod.fst) ≫ rationalSlice (ψ.comp σ) _ := by
    rw [comp_rationalSlice, ← baseMap_comp_baseMap, ← hz₂]
    refine Limits.prod.hom_ext ?_ ?_ <;> simp [prod.lift_fst, prod.lift_snd]
  have hmem : (z ≫ prod.fst).left (IsLocalRing.closedPoint k) ∈
      (rationalSlice (ψ.comp σ) (graphAmbient ρ a (N + a))).left ⁻¹'
        (familyTorsor ρ a (N + a) N s : Set _) := by
    change ((z ≫ prod.fst) ≫ rationalSlice (ψ.comp σ) _).left (IsLocalRing.closedPoint k) ∈
      (familyTorsor ρ a (N + a) N s : Set (graphAmbient ρ a (N + a) ⨯ baseOver k R).left)
    rw [← e']
    exact hz
  rw [preimage_familyTorsor_root ρ hs hq ψ (ψ.comp σ) rfl hG P hclosed] at hmem
  obtain ⟨u, -, hu⟩ := hmem
  refine ⟨(rationalSlice ψ _).left u, ?_⟩
  change (rationalSlice ψ _ ≫ rootGraph ρ (rfl : N + a = N + a) hs hq).left u = _
  rw [rationalSlice_comp_eq ψ _ (rootGraph_snd ρ rfl hs hq)]
  change (rationalSlice ψ _).left ((rootSlice ρ hs hq ψ).left u) = _
  rw [hu]
  exact congrArg (fun f => f.left (IsLocalRing.closedPoint k)) e.symm

include hG P hclosed in
/-- **With a second lattice the torsor consists of the coprime part.** -/
theorem preimage_familyTorsor_subset_range_coprimeTorsor :
    (prod.map prod.fst (baseMap k σ) :
        (graphAmbient ρ a (N + a) ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R' ⟶ _).left ⁻¹'
        (familyTorsor ρ a (N + a) N s : Set _) ⊆
      Set.range (coprimeTorsor ρ (rfl : N + a = N + a) hs hq).left := by
  intro o ho
  rw [coprimeTorsor, insertFactor_eq_parameterProdMap,
    range_parameterProdMap (rootGraph_snd ρ rfl hs hq) (Category.id_comp _)]
  refine ⟨preimage_familyTorsor_subset_range_rootGraph ρ σ hs hq hG P hclosed ?_, ⟨_, rfl⟩⟩
  change (prod.map prod.fst (𝟙 _) ≫ prod.map (𝟙 _) (baseMap k σ)).left o ∈
    (familyTorsor ρ a (N + a) N s : Set (graphAmbient ρ a (N + a) ⨯ baseOver k R).left)
  rw [prod.map_map, Category.comp_id, Category.id_comp]
  exact ho

end SatakePackage.LanglandsSatake

end
