/-
The framed cohomology of rigid spaces in positive degrees.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Examples.LensDegrees
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.OrbitCohomology

/-!
# Positive degrees of the framed cohomology of rigid spaces

Each orbit of dimension `d` in the intersection of the framed Lagrangians contributes the
cohomology of the orbit shifted by `d`, and an orbit has none above degree `d`.  So a rigid space
has no framed cohomology in positive degrees.

## Main results

* `FarTopology.SkeinFloer.hasFramedFloerRank_pos_of_rigid`
* `FarTopology.SkeinFloer.hasFramedFloerRank_lensSpace_pos`
-/

open CategoryTheory Limits TopologicalSpace Topology Opposite Set Manifold3 CharacterVariety
  Matrix TrivSqZeroExt AlgebraicTopology MicrolocalSheaf
  TopCat.Sheaf.Microlocal
open scoped MatrixGroups Manifold ContDiff

noncomputable section

namespace FarTopology.SkeinFloer

/-- The shifted constant sheaf of an orbit has no hypercohomology in positive degrees. -/
theorem subsingleton_hypercohomology_orbit_of_pos (k : Type) [CommRing k] (h2 : IsUnit (2 : k))
    {G : Type} [Group G] [Countable G]
    (hd : ∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ∀ a, ∃ c : ℂ, (τ a).1 *ᵥ v = c • v) →
      ∃ P : SL(2, ℂ), ∀ a, (P * τ a * P⁻¹).1 0 1 = 0 ∧ (P * τ a * P⁻¹).1 1 0 = 0)
    (ρ : G →* SL(2, ℂ)) (Z : TopCat.{0})
    (e : @Homeomorph Z (conjOrbit ρ) _ (TopologicalSpace.induced Subtype.val (repTopology G)))
    {i : ℕ} (hi : 0 < i) :
    Subsingleton ((ClassicalLanglands.hypercohomology k Z i).obj
      (singlePlus (-(Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) : ℤ))
        (CochainSheaf.unitSheaf k Z))) := by
  let _ := repTopology G
  have := metrizableSpace_repTopology (G := G)
  have : MetrizableSpace Z := e.isEmbedding.metrizableSpace
  obtain ⟨f⟩ := CochainSheaf.nonempty_hypercohomology_single_equiv (k := k)
    (CochainSheaf.paracompactSpace_opens (X := Z))
    (exists_contractible_opens_le_conjOrbit hd ρ e)
    (Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) : ℤ)
    (Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) + i) (m := (i : ℤ)) (by simp)
  have := (singularCohomology_conjOrbit_of_diagonalisable hd k h2 ρ).2
    (Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) + i) (by omega) (by omega)
  exact (f.trans (singularCohomologyB.equivOfHomotopyEquiv k k _ e.toHomotopyEquiv).symm
    ).toEquiv.subsingleton

/-- **Rigid spaces have no framed cohomology in positive degrees.** -/
theorem hasFramedFloerRank_pos_of_rigid (k : Type) [Field k] [CharZero k] {Y : Type*}
    [TopologicalSpace Y] [T2Space Y]
    (hsplit : ∃ (g : ℕ) (U₀ U₁ : Set Y),
      IsHeegaardSplitting g U₀ U₁ ∧ Nonempty (SplittingMarking g U₀ U₁)) {N : ℕ}
    (hN : ∀ y : Y,
      (∀ τ : FundamentalGroup Y y →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) →
        ∃ P : SL(2, ℂ), ∀ γ, (P * τ γ * P⁻¹).1 0 1 = 0 ∧ (P * τ γ * P⁻¹).1 1 0 = 0) ∧
      (∀ (ρ : FundamentalGroup Y y →* SL(2, ℂ)) (σ : FundamentalGroup Y y →* SL(2, DualNumber ℂ)),
        (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
          A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A) ∧
      Finite (CharRing ℂ (FundamentalGroup Y y) →ₐ[ℂ] ℂ) ∧
      (characterSet (FundamentalGroup Y y)).ncard = N) {i : ℕ} (hi : 0 < i) :
    HasFramedFloerRank k Y i 0 := by
  refine ⟨(hasFramedFloerRank_zero_of_rigid k N hsplit hN).1, fun g U₀ U₁ h μ K hK => ?_⟩
  obtain ⟨hd, hrig, hfin, hcard⟩ := hN μ.base.1
  let _ := repTopology (FundamentalGroup Y μ.base.1)
  obtain ⟨Γ, _, _, ι, _, ρ, Z, hdΓ, hι, hcl, hdis, hcov, hdeg, he⟩ :=
    exists_intersection_orbits h μ hd hrig
  let m : ι → ℕ := fun j => Module.finrank ℂ (LinearMap.range (commutatorMap (ρ j)))
  let e : ∀ j, TopCat.of (Z j) ⟶ μ.framedPair.intersection := fun j =>
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hrange : ∀ j, range (e j) = Z j := fun j => Subtype.range_coe
  have hopn : ∀ j, IsOpenEmbedding (e j) := fun j => (hcl j).isOpen.isOpenEmbedding_subtypeVal
  have hdisr : Pairwise fun a b => Disjoint (range (e a)) (range (e b)) := fun a b hab => by
    show Disjoint (range (e a)) (range (e b))
    rw [hrange a, hrange b]
    exact hdis hab
  have hcovr : ∀ x, ∃ j, x ∈ range (e j) := fun x =>
    (hcov x).imp fun j hj => (hrange j).symm ▸ hj
  obtain ⟨hcharts, c, S, hsurj, hopen, hconn⟩ := μ.exists_charts_of_rigid h hrig
  have hdim : ∀ j, ∀ x ∈ pieceOpens (hopn j), ∀ η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ),
      (∀ s, matrixAt x.1 s = (η (μ.spaceGenerator s)).1) →
        Module.finrank ℂ (LinearMap.range (commutatorMap η)) = m j := fun j x hx =>
    hdeg j x (by obtain ⟨z, -, rfl⟩ := hx; exact z.2)
  obtain ⟨G⟩ := μ.nonempty_stalkGenerators h k hrig (fun j => pieceOpens (hopn j)) m
    (fun a b hab => disjoint_iff.2 (pieceOpens_inf_eq_bot hopn hdisr hab)) hdim
    (fun j ⟨x, hx⟩ => by
      obtain ⟨η, hη⟩ := μ.exists_rep_of_mem_intersection h x
      have hle : m j ≤ g * 3 := (hdim j x hx η hη).symm ▸
        finrank_range_commutatorMap_le h μ η fun σ hσ => (hrig η σ hσ).imp fun _ hA => hA.2
      let e : Fin μ.framedPair.halfDim ≃ Fin (g * 3 - m j) ⊕ Fin (m j) :=
        (finCongr (Nat.sub_add_cancel hle).symm).trans finSumFinEquiv.symm
      exact ⟨_, e, exists_isOrientingForm_framedPair h μ hd hrig e
        (Subtype.coe_image_subset _ _) (fun _ ⟨y, hy, hyx⟩ => hyx ▸ hdim j y hy)⟩)
    fun n l e ν c' c f z D => D.stalkHomologyMap_element k f
  obtain ⟨s, hs⟩ := G.exists_pieceGenerators (top_le_iff.1 (le_iSup_pieceOpens hopn hcovr))
    c S hsurj hopen hconn hK
  have hS : Pairwise fun a b => Disjoint (pieceOpens (hopn a)) (pieceOpens (hopn b)) :=
    fun a b hab => disjoint_iff.2 (pieceOpens_inf_eq_bot hopn hdisr hab)
  have hzero : ∀ j, Subsingleton ((ClassicalLanglands.hypercohomology k (TopCat.of (Z j)) i).obj
      ((openRestrict (R := k) (hopn j)).mapCochainComplexPlus.obj K)) := fun j => by
    obtain ⟨φ⟩ := nonempty_hypercohomologyIso_openRestrict_of_iso_single (hopn j) K
      (let := HasDerivedCategory.standard
          (TopCat.Sheaf (ModuleCat.{0} k) μ.framedPair.intersection)
        let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{0} k) (TopCat.of (Z j)))
        nonempty_derivedInverseImage_iso_single_of_pieceGenerators hS (e j)
          (fun z => ⟨z, trivial, rfl⟩) hs) (i : ℤ)
    have := subsingleton_hypercohomology_orbit_of_pos k (isUnit_iff_ne_zero.2 two_ne_zero) hdΓ
      (ρ j) (TopCat.of (Z j)) (he j).some hi
    exact φ.toLinearEquiv.toEquiv.subsingleton_congr.2 this
  obtain ⟨F⟩ := nonempty_hypercohomology_linearEquiv_pi hopn hdisr hcovr K (i : ℤ)
  rw [Nat.cast_zero, rank_zero_iff]
  exact F.toEquiv.subsingleton

universe u

/-- A lens space of odd order has no framed cohomology in positive degrees. -/
theorem hasFramedFloerRank_lensSpace_pos (k : Type) [Field k] [CharZero k] {M : Type u}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {p : ℕ} {q : ℤ}
    {π : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
    (hπ : IsLensSpaceProjection (𝓡 3) p q π) (hp : Odd p) {i : ℕ} (hi : 0 < i) :
    HasFramedFloerRank k M i 0 :=
  hasFramedFloerRank_pos_of_rigid k ⟨1, _, _, hπ.isHeegaardSplitting hp.pos,
    nonempty_splittingMarking (hπ.isHeegaardSplitting hp.pos)⟩
    (fun y => ⟨(lensSpace_rigid hπ hp y).1, (lensSpace_rigid hπ hp y).2.1,
      (lensSpace_rigid hπ hp y).2.2.1, (lensSpace_rigid hπ hp y).2.2.2.1⟩) hi

end FarTopology.SkeinFloer

end
