import Canon.Lemmas.MainEquivalence.Centre.FiniteOrder
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ComposedCoefficients
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorPoints

/-!
# Scalars on the values of a product of groups

Let a group be a product, and let an endomorphism of finite order of the vacuum object of the second
factor act on all values at a sheaf by a scalar.  Then the endomorphism of the vacuum object of the
product that comes from it acts by this scalar on the values at exterior products with the sheaf.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.factorsFiniteSums_vacuum`: vacuum objects are compact.
* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.app_comp_eq_smul`,
  `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.app_comp_eq_smul_of_isPointSheaf`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsTheory HopfAlgebra
  SatakeTheory.CoarseFunctor
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open _root_.MainEquivalence (exteriorFunctor exists_exteriorFunctor_iso exists_retract_of_pow_eq_one
  map_comp_eq_smul_of_retract)

noncomputable section

namespace SatakeTheory.MainEquivalence.LanglandsDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)]

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- **The vacuum object is compact.** -/
theorem factorsFiniteSums_vacuum (D : LanglandsDatum X P Pd) (hGd : IsReductive k Hd) :
    factorsFiniteSums.{u} _ D.vacuum := by
  have : Algebra.Smooth k Hd := hGd.1
  have h := isCocomplete_halfTwisted D.L
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := isStableCategory_halfTwisted D.L) h
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := isStableCategory_qcoh D.LS)
    (isCocomplete_qcoh D.LS)
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := isStableCategory_halfTwisted D.L)
    (hD := isStableCategory_qcoh D.LS) h D.preservesSmallColimits
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  exact Triangulated.factorsFiniteSums_obj D.adj (factorsFiniteSums_structureSheaf
    (isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack))

namespace FactorFunctors

variable {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing Hd₁] [HopfAlgebra k Hd₁] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [CommRing Hd₂]
  [HopfAlgebra k Hd₂] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum Hd₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {π₁ : Hd₁ →ₐc[k] Hd} {π₂ : Hd₂ →ₐc[k] Hd} {D : LanglandsDatum X P Pd}
  {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂} (F : FactorFunctors π₁ π₂ D D₁ D₂)
  (hG : IsReductive k H) (hGd : IsReductive k Hd) (hG₁ : IsReductive k H₁)
  (hGd₁ : IsReductive k Hd₁) (hG₂ : IsReductive k H₂) (hGd₂ : IsReductive k Hd₂)
  (hC : ∀ C₂ : D₂.CompactFunctor, ∃ C : D.CompactFunctor,
    Nonempty (F.κ₂ ⋙ C₂.functor ≅ C.functor ⋙ F.R₂)) {l : D₂.Crystals ⥤ D.Crystals}
  (adj : l ⊣ F.κ₂) [F.κ₂.Additive] [F.κ₂.Linear k] {t : CatCenter D.Crystals}
  {t₂ : CatCenter D₂.Crystals} (h : ∀ M, F.κ₂.map (t.app M) = t₂.app (F.κ₂.obj M)) {n : ℕ}
  (hn : n ≠ 0) (ht : End.of (t₂.app D₂.vacuum) ^ n = 1) {c : k} {N₂ : D₂.Sheaves}
  (hc : ∀ i (a : D₂.Value N₂ i), t₂.app D₂.vacuum ≫ a = c • a)

include hG hGd hG₁ hGd₁ hG₂ hGd₂ hC adj h hn ht hc

/-- **Scalars on the values of one factor** are scalars on the values at exterior products. -/
theorem app_comp_eq_smul [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {N₁ : D₁.Sheaves} {m : ℤ}
    (a : D.Value (((exteriorFunctor hm (hoPull (localSystemsMap X F.q₂))
      (hoPull (localSystemsMap X F.q₁))).obj N₂).obj N₁) m) : t.app D.vacuum ≫ a = c • a := by
  obtain ⟨w⟩ : Nonempty (D.vacuum ≅ l.obj D₂.vacuum) := CompactFunctor.nonempty_object_iso F.adj₂
    (C := D.vacuumFunctor hG) (C₁ := D₂.vacuumFunctor hG₂) F.iso₂ adj
  -- the part on which `t₂` is not `c`
  obtain ⟨B, r, hr, hB⟩ := exists_retract_of_pow_eq_one hn ht c
  obtain ⟨C₂, ⟨e⟩⟩ := D₂.exists_compactFunctor hG₂ hGd₂
    ((factorsFiniteSums.{u} _).prop_of_retract r (D₂.factorsFiniteSums_vacuum hGd₂))
  obtain ⟨C, ⟨i⟩⟩ := hC C₂
  obtain ⟨e'⟩ := CompactFunctor.nonempty_object_iso F.adj₂ i adj
  obtain ⟨V⟩ := F.nonempty_valueProducts hG hGd hG₁ hGd₁ hG₂ hGd₂ i hm
  have hl (g : l.obj B ⟶ (D.e.obj (((exteriorFunctor hm (hoPull (localSystemsMap X F.q₂))
      (hoPull (localSystemsMap X F.q₁))).obj N₂).obj N₁))⟦m⟧) : g = 0 := by
    have h₀ : {z | ∃ i j h x₁ x₂, z = V.mul N₂ N₁ i j m h x₁ x₂} ⊆ {0} := by
      rintro _ ⟨i, j, h, x₁, x₂, rfl⟩
      have h₁ : x₁ = 0 := by
        rw [← cancel_epi e.inv, hB _ (hc i) (e.inv ≫ x₁), Limits.comp_zero]
      rw [h₁, map_zero, LinearMap.zero_apply]
      rfl
    have h' := Submodule.span_mono h₀ (V.mem_span N₂ N₁ m ((e' ≪≫ l.mapIso e).hom ≫ g))
    rw [Submodule.span_zero_singleton, Submodule.mem_bot] at h'
    rw [← cancel_epi (e' ≪≫ l.mapIso e).hom, h', Limits.comp_zero]
  have := adj.left_adjoint_additive
  have := adj.linear_leftAdjoint (R := k)
  have ht (M) : l.map (t₂.app M) = t.app (l.obj M) := (adj.homEquiv _ _).injective (by
    rw [adj.homEquiv_unit, adj.homEquiv_unit, h, adj.unit_naturality]
    exact (CatCenter.naturality t₂ _).symm)
  have h' := map_comp_eq_smul_of_retract hr hl (w.inv ≫ a)
  rw [ht, ← Category.assoc, ← CatCenter.naturality, Category.assoc, ← Linear.comp_smul] at h'
  exact (cancel_epi w.inv).1 h'

/-- **Scalars on the values at a component of a local system** are scalars on its values. -/
theorem app_comp_eq_smul_of_isPointSheaf
    (hπ : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : HopfAlgebra.Points k Hd R =>
      (pointsPrecomp π₁ R p, pointsPrecomp π₂ R p)) {y : D.LS.points _⦋0⦌}
    (hy : IsStronglyInitial (D.LS.proj.app _ y)) {N : D.Sheaves} (hN : IsPointSheaf D.LS y N)
    {N₁ : D₁.Sheaves} (hN₁ : IsPointSheaf D₁.LS ((Hom.points (localSystemsMap X F.q₁)).app _ y) N₁)
    (hN₂ : IsPointSheaf D₂.LS ((Hom.points (localSystemsMap X F.q₂)).app _ y) N₂) {m : ℤ}
    (a : D.Value N m) : t.app D.vacuum ≫ a = c • a := by
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k Hd₂ := hGd₂.1
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨u, -⟩ := exists_exteriorFunctor_iso hm
    (isPerfectArtinStack_localSystems (X := X) hGd₂ D₂.isClassifyingStack)
    (isEquivalence_underlyingPullback_lift_localSystemsMap X D.isClassifyingStack
      D₂.isClassifyingStack D₁.isClassifyingStack (fun R => Prod.swap_bijective.comp (hπ R))
      F.isInduced₂ F.isInduced₁) hy hN hN₂ hN₁
  have h' := F.app_comp_eq_smul hG hGd hG₁ hGd₁ hG₂ hGd₂ hC adj h hn ht hc hm
    (a ≫ (D.e.map u.inv)⟦m⟧' )
  rw [← Category.assoc, ← Linear.smul_comp] at h'
  exact (cancel_mono _).1 h'

end FactorFunctors

end SatakeTheory.MainEquivalence.LanglandsDatum

end
