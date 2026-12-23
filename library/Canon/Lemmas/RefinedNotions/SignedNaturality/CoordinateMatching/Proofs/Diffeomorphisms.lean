/-
Diffeomorphic pointed diagrams are matched for coordinate systems of orientations.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.CarriedLines
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateMatching.Proofs.LevelOrbits

/-!
# Diffeomorphic diagrams are matched for coordinate systems

A pointed diffeomorphism is the end of a deformation of the complex structure.  Near each parameter
and along biholomorphisms some regular paths have, class by class, the same signed counts for
coordinate systems of orientations.  So the diagrams are matched on generators with a strong domain
antichain.

## Main results

* `RefinedNotions.SignedNaturality.coordinateMatched_of_hasSameCounts`: equal counts of the classes.
* `RefinedNotions.SignedNaturality.coordinateMatched_of_isPointedDiffeomorphism`: diffeomorphic
  diagrams.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.SymFamily
open FloerAnalysis.Degeneration FloerTheory.TwistedInfinity FarFloer.Signs
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D D' : PointedDiagram} {f : Flavour} {S : Set D.Generator} {S' : Set D'.Generator}

/-- Equal signed counts of the classes give equal counts of each multiplicity. -/
theorem tamedCount_eq_of_hasSameCounts {σ : D.Surface → D'.Surface} {c : ClassCorrespondence D D' σ}
    (hS : ∀ x, x ∈ S ↔ c.gen x ∈ S') {J : PlusPath D} {J' : PlusPath D'} {o : TamedOrientations D}
    {o' : TamedOrientations D'} (h : c.HasSameCounts S J J' o o') {m : Fin D.k} {m' : Fin D'.k}
    (hm : D'.w m' = σ (D.w m)) (x y : S) (n : ℤ) (hfin : Finite (Disc D.lower D.upper J x.1 y.1))
    (hfin' : Finite (Disc D'.lower D'.upper J' (c.gen x.1) (c.gen y.1))) :
    tamedCount o' m' J' S' (c.gen.subtypeEquiv hS x) (c.gen.subtypeEquiv hS y) n =
      tamedCount o m J S x y n := by
  classical
  refine (tamedCount_eq_signedCount o' m' _ _ n (@Subtype.finite _ hfin' _)).trans (Eq.trans ?_
    (tamedCount_eq_signedCount o m x y n Subtype.finite).symm)
  refine (finsum_comp_equiv (c.cls x.1 y.1)).symm.trans (finsum_congr fun φ => ?_)
  have hiff := and_congr (c.isMaslovIndex_iff φ 1) (hm ▸ c.isClassMultiplicity_iff φ (D.w m) n)
  split_ifs with h₁ h₂ h₂
  · exact h x.1 x.2 y.1 y.2 φ h₂.1
  · exact absurd (hiff.1 h₁) h₂
  · exact absurd (hiff.2 h₂) h₁
  · rfl

/-- **Equal signed counts of the classes** at regular paths match two diagrams. -/
theorem coordinateMatched_of_hasSameCounts (hk : D.k = 1) (hk' : D'.k = 1)
    {σ : D.Surface → D'.Surface} {c : ClassCorrespondence D D' σ} (hw : range D'.w ⊆ σ '' range D.w)
    (hSS' : ∀ x, x ∈ S ↔ c.gen x ∈ S') (hS : IsClassClosed D S) (hs : HasStrongDomainAntichain D S)
    {A : AnalyticData D} {J : PlusPath D} (hJ : IsPlusRegular A J) {A' : AnalyticData D'}
    {J' : PlusPath D'} (hJ' : IsPlusRegular A' J') {o : TamedOrientations D}
    {o' : TamedOrientations D'} (ho : IsCoordinateSystem o) (ho' : IsCoordinateSystem o')
    (h : c.HasSameCounts S J J' o o') : CoordinateMatched f D D' S S' := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hs' := c.hasStrongDomainAntichain hSS' hs
  let m' : Fin D'.k := ⟨0, hk' ▸ one_pos⟩
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hw (mem_range_self m')
  refine coordinateMatched_of_isPlusRegular hk hk' hS (c.isClassClosed hSS' hS) (.inl hs) (.inl hs')
    hJ hJ' ho ho' m m' (nonempty_linearEquiv_of_units (c.gen.subtypeEquiv hSS') (fun _ => 1)
      fun x y n => ?_)
  rw [Units.val_one, one_mul, mul_one]
  exact tamedCount_eq_of_hasSameCounts hSS' h hm.symm x y n
    (A.finite_disc_of_strong (by norm_num) ENNReal.ofNat_ne_top hk hs hJ.1 hJ.2 x.2 y.2)
    (A'.finite_disc_of_strong (by norm_num) ENNReal.ofNat_ne_top hk' hs' hJ'.1 hJ'.2
      ((hSS' _).1 x.2) ((hSS' _).1 y.2))

/-- **Biholomorphic diagrams are matched.** -/
theorem coordinateMatched_of_biholomorph (hk : D.k = 1) (hk' : D'.k = 1)
    (σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hl : range (fun i => range (σ ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (σ ∘ D.upper i)) = range (range ∘ D'.upper))
    (hw : range D'.w ⊆ σ '' range D.w) (himg : IsImageSet σ S S') (hS : IsClassClosed D S)
    (hs : HasStrongDomainAntichain D S) : CoordinateMatched f D D' S S' := by
  obtain ⟨c, A, J, A', J', hSS', hJ, hJ', h⟩ := exists_hasSameCounts_of_biholomorph σ hl hu hw himg
  obtain ⟨o', ho'⟩ := exists_isCoordinateSystem_pointed D'
  obtain ⟨o, ho, h⟩ := h o'
  exact coordinateMatched_of_hasSameCounts hk hk' hw hSS' hS hs hJ hJ' (ho ho') ho' h

/-- **Any two parameters of a deformation of the complex structure are matched.** -/
theorem coordinateMatched_deformedSet {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [RiemannSurface T] (F : Beltrami.Deformation D.Surface T) (hk : D.k = 1)
    (hS : IsClassClosed D S) (hs : HasStrongDomainAntichain D S) (t t' : ℝ) :
    CoordinateMatched f (F.diagramAt t) (F.diagramAt t') (deformedSet F S t)
      (deformedSet F S t') := by
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D
  refine PreconnectedSpace.induction₂' (fun t t' => CoordinateMatched f (F.diagramAt t)
    (F.diagramAt t') (deformedSet F S t) (deformedSet F S t')) (fun t₀ => ?_)
      ⟨fun _ _ _ h h' => h.trans h' (show 0 < D.k by omega)⟩ t t'
  obtain ⟨J₀, hJ₀⟩ := exists_isPlusRegular (F.dataAt A₀ t₀)
  obtain ⟨o, ho⟩ := exists_isCoordinateSystem_pointed (F.diagramAt t₀)
  filter_upwards [eventually_exists_hasSameCounts F A₀ hk hJ₀ hs] with t ⟨K, hK, h, _⟩
  obtain ⟨o', ho', h⟩ := h o
  have key : CoordinateMatched f (F.diagramAt t₀) (F.diagramAt t) (deformedSet F S t₀)
      (deformedSet F S t) :=
    coordinateMatched_of_hasSameCounts (D := F.diagramAt t₀) (D' := F.diagramAt t) hk hk
      (range_subset_iff.2 fun m => ⟨_, mem_range_self m, rfl⟩)
      (mem_deformedSet_iff F S t₀ t) (isClassClosed_deformedSet F hS t₀)
      (hs.pushforward _ (F.isOrientationPreservingOn_fromBase t₀)
        (mem_iff_pushGenerator_mem_deformedSet F S t₀)) hJ₀ hK ho (ho' ho) h
  exact ⟨key, key.symm⟩

/-- **Diffeomorphic pointed diagrams are matched for coordinate systems**, when the generators
have a strong domain antichain. -/
theorem coordinateMatched_of_isPointedDiffeomorphism
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (he : D.IsPointedDiffeomorphism D' e)
    (hk : D.k = 1) (himg : IsImageSet e S S') (hS : IsClassClosed D S)
    (hs : HasStrongDomainAntichain D S) : CoordinateMatched f D D' S S' := by
  have hk' : D'.k = 1 := (k_eq_of_image_range_eq e.injective he.2.2.2).trans hk
  let F := Beltrami.Deformation.ofDiffeomorph e he.1
  obtain ⟨σ₀, hσ₀, hl₀, hu₀, hw₀⟩ := F.exists_biholomorph_diagramAt_zero
    (show F.weight 0 = 0 from Real.smoothTransition.zero)
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, hw₁⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one e he
    (show (Beltrami.Deformation.ofDiffeomorph e he.1).weight 1 = 1 from Real.smoothTransition.one)
  have hst (t : ℝ) : HasStrongDomainAntichain (F.diagramAt t) (deformedSet F S t) :=
    hs.pushforward _ (F.isOrientationPreservingOn_fromBase t)
      (mem_iff_pushGenerator_mem_deformedSet F S t)
  have h₀ : CoordinateMatched f (F.diagramAt 0) D (deformedSet F S 0) S :=
    coordinateMatched_of_biholomorph (D := F.diagramAt 0) hk hk σ₀ hl₀ hu₀ hw₀.ge
      (fun h x y q hx hy => by
        have hb : symmetricMap (F.toBase 0) x.1 = y.1 := by
          rw [hx, hy, symmetricMap_mk]
          exact congrArg SymmetricProductSpace.mk (funext fun i => (hσ₀ (q i)).symm)
        show symmetricMap (F.toBase 0) x.1 ∈ Subtype.val '' S ↔ _
        rw [hb]
        exact Subtype.val_injective.mem_set_image) (isClassClosed_deformedSet F hS 0) (hst 0)
  have h₁ : CoordinateMatched f (F.diagramAt 1) D' (deformedSet F S 1) S' :=
    coordinateMatched_of_biholomorph (D := F.diagramAt 1) hk hk' σ₁ hl₁ hu₁ hw₁.ge
      (fun h x y q hx hy => by
        obtain ⟨x₀, rfl⟩ := (D.pushGenerator (F.toBase 1).symm
          (F.isOrientationPreservingOn_fromBase 1)).surjective x
        rw [← mem_iff_pushGenerator_mem_deformedSet F S 1 x₀]
        refine himg h x₀ y (fun i => F.toBase 1 (q i)) ?_ (hy.trans ?_)
        · refine ((symmetricHomeomorph (F.toBase 1)).apply_symm_apply x₀.1).symm.trans ?_
          exact (congrArg (symmetricMap (F.toBase 1)) hx).trans (symmetricMap_mk _ _)
        · exact congrArg SymmetricProductSpace.mk (funext fun i => hσ₁ _))
      (isClassClosed_deformedSet F hS 1) (hst 1)
  exact (h₀.symm.trans (coordinateMatched_deformedSet F hk hS hs 0 1)
    (show 0 < D.k by omega)).trans h₁ (show 0 < D.k by omega)

end RefinedNotions.SignedNaturality

end
