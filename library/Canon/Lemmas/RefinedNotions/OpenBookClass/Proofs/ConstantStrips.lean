/-
Paths that are joined without low discs have one complex in the hat flavour.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SlowJoinings.Proofs.SlowJoining
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.NearJoinings
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.Openness
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.CornerRules

/-!
# Continuation maps of constant strips

Two regular paths over one marked surface may be the ends of a curve of paths without low discs for
the hat flavour.  Then a slow family over the strip between them has only constant strips of index
zero that avoid the basepoint.  So the two complexes in the hat flavour have one differential, and
the class of the continuation maps is that of the identity.

## Main results

* `RefinedNotions.OpenBookClass.levelMap_markedStrips_eq_id`: the map of constant strips.
* `RefinedNotions.OpenBookClass.exists_pathIso_hom_eq_id`: the class of the continuation maps.
-/

open scoped Manifold ContDiff ENNReal Topology
open CategoryTheory Set Filter HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FloerAnalysis.Degeneration FloerAnalysis.SymFamily
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Continuation (IsPathJoining)
open RefinedNotions.SignedNaturality (HasNoLowHatDiscs exists_slowJoining exists_nhds_hasNoLowHatDiscs
  exists_nhds_joining metric_markedData_trans SurfacePath)

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin D.k} {S : Set D.Generator}
  {X : MarkedSurface D.Surface} {A : AnalyticData D}

/-- **The map of a family with constant strips** of index zero that avoid the basepoint is the
identity of the chains, in the hat flavour. -/
theorem levelMap_markedStrips_eq_id (hk : D.k = 1) (hS : IsDiscSetting D .hat S)
    {K : ℝ → (markedDiagram D X).target.Path D.d} {P P' : (markedDiagram D X).target.Path D.d}
    {T : ℝ} (h : IsLowRegularJoining (markedData X A) 3 (markedGenerator D X '' S) K P P' T)
    (hc : ∀ x ∈ markedGenerator D X '' S, ∀ y ∈ markedGenerator D X '' S,
      ∀ φ : Cls (markedDiagram D X).lower (markedDiagram D X).upper x y,
        IsMaslovIndex (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper) φ 0 →
        IsClassMultiplicity (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper)
          ((markedDiagram D X).w m) φ 0 →
        ∀ u ∈ familyPoints (D := markedDiagram D X) K x y φ, ∀ z z', u z = u z') :
    levelMap (markedStrips m S X K) Flavour.hat.levels = LinearMap.id := by
  have hX := isDiscSetting_marked X hS
  have e : ∀ x y : S, markedStrips m S X K x y 0 =
      pointCoefficient (fun x y : S => y = x) x y 0 := by
    intro x y
    refine (continuationCount_eq_pointCount (D := markedDiagram D X) m K (markedGenerator D X x)
      (markedGenerator D X y) 0).trans ?_
    by_cases hxy : y = x
    · subst hxy
      exact (h.pointCount_self_zero (D := markedDiagram D X) hk m hX.antichain
        (mem_image_of_mem _ y.2)).trans (if_pos ⟨rfl, rfl⟩).symm
    · have h0 : IsEmpty (DiscLevels.Counted (A := Point (familyPoints (D := markedDiagram D X) K))
          (fun _ _ t => t.1.1) ((markedDiagram D X).w m) (markedGenerator D X x)
          (markedGenerator D X y) 0) := by
        refine ⟨fun ⟨⟨⟨φ, hφ⟩, u, hu⟩, hm⟩ => hxy ?_⟩
        have hc := hc _ (mem_image_of_mem _ x.2) _ (mem_image_of_mem _ y.2) φ hφ hm u hu
        have hu := hu.2.choose
        refine Subtype.ext ((markedGenerator D X).injective (Subtype.ext ?_))
        exact (hu.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans ((hc _ _).trans
          (hu.1 ⟨-Complex.I, by simp⟩ rfl))
      exact (congrArg Nat.cast (Nat.card_eq_zero.2 (.inl h0))).trans
        (Nat.cast_zero.trans (if_neg (c := (0 : ℤ) = 0 ∧ y = x) fun h => hxy h.2).symm)
  exact (FlavourLevels.levelMap_hat_congr e).trans ((levelMap_pointCoefficient_equiv (Equiv.refl S)
    (fun _ _ => Iff.rfl) _).trans (Finsupp.lmapDomain_id _ _))

/-- **Paths that are joined without low discs** have the identity as class of their continuation
maps, in the hat flavour. -/
theorem exists_pathIso_hom_eq_id {hk : D.k = 1} {hS : IsDiscSetting D .hat S} {r r' : PathDatum S X}
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d)}
    (hK : IsPathJoining K r.2.1 r'.2.1 1) (hA : ∀ t, (markedData X A).IsPath (K t))
    (hlow : ∀ t, HasNoLowHatDiscs S m X (K t)) :
    ∃ h, (pathIso m .hat hk hS r r').hom = VariableComplex.homMk (C := lowComplex m .hat S X r.2.1)
      (C' := lowComplex m .hat S X r'.2.1)
      (LinearMap.id (R := ZMod 2) (M := S × Flavour.hat.levels →₀ ZMod 2)) h := by
  have hX := isDiscSetting_marked X hS
  obtain ⟨J, T, hJ, hc⟩ := exists_slowJoining (D := markedDiagram D X) (by norm_num)
    ENNReal.ofNat_ne_top hK hA hlow hk (fun x hx y h => (hX.closed x y h).1 hx) hX.antichain
    r.2.2.2 r'.2.2.2
  have e := levelMap_markedStrips_eq_id hk hS hJ hc
  have h := (isEquivariantChainMap_joining hk hS (m := m) (f := .hat) hJ).1
  rw [pathIso_hom_eq hJ]
  exact ⟨e ▸ h, (VariableComplex.homMk_eq_iff _ _).2 (e ▸ h.homotopic)⟩

/-- **Regular paths near one without low discs** have the identity as class of their continuation
maps in the hat flavour, over all nearby surfaces of a trivialised family. -/
theorem exists_nhds_pathIso_hom_eq_id {hk : D.k = 1} {hS : IsDiscSetting D .hat S}
    {c : ℝ → MarkedSurface D.Surface} {P : SurfacePath D (c 0)} (hP : (markedData (c 0) A).IsPath P)
    (hlow : HasNoLowHatDiscs S m (c 0) P) {τ : ℝ → ℝ}
    {W : Set (SymmetricProductSpace (c 0).Carrier D.d)}
    {Φ : ∀ a, SymmetricProductSpace (c 0).Carrier D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
      𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (c (τ a)).Carrier D.d}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : (c 0).Carrier => TangentSpace 𝓘(ℝ, ℂ) x}
    {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : (c (τ a)).Carrier => TangentSpace 𝓘(ℝ, ℂ) x}
    (hW : W ⊆ symmetricHomeomorph (c 0).map '' A.nearDiagonal)
    (hF : IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ g g' univ 0 W) :
    ∃ O ∈ 𝓝 P, ∀ᶠ a in 𝓝 0, ∀ r r' : PathDatum S (c (τ a)),
      (markedData (c (τ a)) A).IsPath r.2.1 → (markedData (c (τ a)) A).IsPath r'.2.1 →
      pullbackPath (Φ a) r.2.1 ∈ O → pullbackPath (Φ a) r'.2.1 ∈ O →
      ∃ h, (pathIso m .hat hk hS r r').hom = VariableComplex.homMk
        (C := lowComplex m .hat S (c (τ a)) r.2.1) (C' := lowComplex m .hat S (c (τ a)) r'.2.1)
        (LinearMap.id (R := ZMod 2) (M := S × Flavour.hat.levels →₀ ZMod 2)) h := by
  have hF' : IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ (markedData (c 0) A).metric
      (fun a => (markedData (c (τ a)) A).metric) univ 0 W :=
    { hF with
      invariant := fun a _ => (markedData (c (τ a)) A).toNearlySymmetricData.metric_mul_I
      area_eq := fun a _ => metric_markedData_trans A (c 0) (c (τ a)) }
  obtain ⟨O, hO, h⟩ := exists_nhds_hasNoLowHatDiscs hk (fun x hx y h => (hS.closed x y h).1 hx)
    hS.antichain A.toNearlySymmetricData.isOpen_nearDiagonal
    A.toNearlySymmetricData.diagonal_subset subset_rfl hP hlow hW hF'
  obtain ⟨O', hO', h'⟩ := exists_nhds_joining hW hF' hP hO
  refine ⟨O', hO', ?_⟩
  filter_upwards [h, h'] with a h h' r r' hr hr' hrO hrO'
  obtain ⟨K, hK, hKA⟩ := h' _ _ hr hr' hrO hrO'
  refine exists_pathIso_hom_eq_id hK (fun t => (hKA t).1) fun t => h A (K t) (hKA t).1 ?_ (hKA t).2
  rw [← nearDiagonal_markedData]
  exact (hKA t).1.2.1

/-- The same over one marked surface. -/
theorem exists_nhds_pathIso_self_hom_eq_id {hk : D.k = 1} {hS : IsDiscSetting D .hat S}
    {P : SurfacePath D X} (hP : (markedData X A).IsPath P) (hlow : HasNoLowHatDiscs S m X P) :
    ∃ O ∈ 𝓝 P, ∀ r r' : PathDatum S X, (markedData X A).IsPath r.2.1 →
      (markedData X A).IsPath r'.2.1 → r.2.1 ∈ O → r'.2.1 ∈ O →
      ∃ h, (pathIso m .hat hk hS r r').hom = VariableComplex.homMk
        (C := lowComplex m .hat S X r.2.1) (C' := lowComplex m .hat S X r'.2.1)
        (LinearMap.id (R := ZMod 2) (M := S × Flavour.hat.levels →₀ ZMod 2)) h := by
  have hF := (markedData X A).toNearlySymmetricData.isTrivialisedFamily_refl
  have e : X.map.symm.trans X.map = Diffeomorph.refl 𝓘(ℝ, ℂ) X.Carrier ∞ :=
    Diffeomorph.ext X.map.apply_symm_apply
  obtain ⟨O, hO, h⟩ := exists_nhds_pathIso_hom_eq_id (hk := hk) (hS := hS) (c := fun _ => X)
    (τ := fun _ => 0) (Φ := fun _ => Diffeomorph.refl _ _ _) hP hlow (empty_subset _) (e ▸ hF)
  exact ⟨O, hO, fun r r' hr hr' hrO hrO' => h.self_of_nhds r r' hr hr'
    (by rwa [pullbackPath_refl]) (by rwa [pullbackPath_refl])⟩

end RefinedNotions.OpenBookClass
