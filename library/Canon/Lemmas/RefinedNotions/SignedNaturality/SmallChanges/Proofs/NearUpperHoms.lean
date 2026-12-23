/-
Morphisms of hat tops near paths without low discs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.PositiveTheory
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.UpperPathHoms

/-!
# Morphisms of hat tops near paths without low discs

Along a curve of marked surfaces let a path without low discs for the hat flavour vary continuously.
It need not be regular.  All regular paths near the members of the curve have the same morphism of
hat tops to a continuous path of another pair of families of circles.

## Main result

* `RefinedNotions.SignedNaturality.exists_upperPathHom_near`: the morphisms.
-/

open CategoryTheory Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open HeegaardFloer.ModuliTransport FloerAnalysis.SymFamily Function
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Sigma

variable {C : Type*} [Category C]

/-- Composites of equal morphisms. -/
theorem sigmaHom_comp_congr {A B Z A' B' Z' : C} {a : A ⟶ B} {f : B ⟶ Z} {a' : A' ⟶ B'}
    {f' : B' ⟶ Z'} (ha : sigmaHom a = sigmaHom a') (hf : sigmaHom f = sigmaHom f') :
    sigmaHom (a ≫ f) = sigmaHom (a' ≫ f') := by
  obtain ⟨ha₁, ha₂⟩ := Sigma.mk.inj ha
  obtain ⟨hf₁, hf₂⟩ := Sigma.mk.inj hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha₁
  obtain rfl : Z = Z' := congrArg Prod.snd hf₁
  rw [eq_of_heq ha₂, eq_of_heq hf₂]

/-- An identity followed by a morphism. -/
theorem sigmaHom_eqToIso_comp {A A' B : C} (e : A = A') (φ : A' ⟶ B) :
    sigmaHom ((eqToIso e).hom ≫ φ) = sigmaHom φ := by
  subst e
  simp

end Sigma

section Nearby

variable {N : ℕ} {M : MultiDiagram N} {Δ : MultiAnalyticData M} {c : ℝ → MarkedSurface M.Surface}

/-- The identifications of nearby surfaces can be those of the surfaces off a small set. -/
theorem exists_nearbyMulti_subset (Δ : MultiAnalyticData M)
    (hc : IsSurfaceFamily univ fun t => (c t).map)
    {V : Set (SymmetricProductSpace M.Surface M.d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin M.d → M.Surface | ¬ Injective p} ⊆ V)
    (hVΔ : V ⊆ Δ.nearDiagonal) :
    ∃ T : NearbyMulti Δ c, T.support ⊆ symmetricHomeomorph (c 0).map '' V := by
  have : CompactSpace M.Surface := M.isOfType.compactSpace
  obtain ⟨ε, τ, W, Φ, hε, hτ, hτid, -, hWV, hF⟩ :=
    hc.exists_isTrivialisedFamily isOpen_univ (mem_univ (0 : ℝ))
      (g := fun t => (markedMultiData (c t) Δ).metric)
      (area := fun x v w => Δ.metric.inner x (Complex.I * v) w)
      (fun t _ => isInvariantI_markedMetric (c t) Δ)
      (fun t _ => metric_markedMultiData (c t) Δ)
      ((symmetricHomeomorph (c 0).map).isOpenMap _ hV)
      (image_mk_subset_image_marking _ hdiag)
  exact ⟨⟨τ, W, Φ, hτ, eventually_of_mem (Metric.ball_mem_nhds 0 hε) hτid,
    hWV.trans (image_mono hVΔ), hF⟩, hWV⟩

/-- The identifications of nearby surfaces for two families, as identifications for more of them. -/
def nearbyOfPair {i j : Fin N} {hij : i ≠ j} {A : AnalyticData (M.pair i j hij)}
    (T : NearbyMulti (M := twoFamilies (M.pair i j hij)) (twoFamiliesData A) c)
    (hT : T.support ⊆ symmetricHomeomorph (c 0).map '' Δ.nearDiagonal) : NearbyMulti Δ c where
  time := T.time
  support := T.support
  map := T.map
  contDiff_time := T.contDiff_time
  time_eq := T.time_eq
  support_subset := hT
  isTrivialisedFamily :=
    { T.isTrivialisedFamily with
      invariant := fun a _ => isInvariantI_markedMetric (c (T.time a)) Δ
      area_eq := fun a _ => metric_markedData_trans (D := M.pair _ _ (zero_ne_one_index M))
        (Δ.pairData _ _ _) (c 0) (c (T.time a)) }

end Nearby

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Upper

variable {N : ℕ} {M : MultiDiagram N} {m : Fin M.k} {W : C(M.Surface, Circle)} {i j l : Fin N}
  {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {S₁ : Set (M.Generator i j)}
  {S₃ : Set (M.Generator i l)}
  (HX : ∀ X : MarkedSurface M.Surface, HasChangedHoms (D := markedMulti M X) (sideTwist W {i} X) m
    hij hjl hil (markedPoint M X i j '' S₁) (markedPoint M X i l '' S₃))
  (HM : IsUpperCorner M m S₁ S₃)

/-- **Morphisms of hat tops near paths without low discs** are constant, along a curve of marked
surfaces. -/
theorem exists_upperPathHom_near {A : AnalyticData (M.pair i j hij)} {Δ : MultiAnalyticData M}
    (hg : Δ.metric = A.metric) {c : ℝ → MarkedSurface M.Surface}
    {P : ∀ t, SurfacePath (M.pair i j hij) (c t)} (hP : IsContinuousCurve A.nearDiagonal c P)
    (hA : ∀ t, (markedData (D := M.pair i j hij) (c t) A).IsPath (P t))
    (hlow : HasNoLowHatDiscs (D := M.pair i j hij) S₁ m (c 0) (P 0))
    {q : ∀ t, LowPath (D := M.pair i l hil) (Δ.pairData i l hil) 3 S₃ (c t)}
    (hq : IsContinuousCurve Δ.nearDiagonal c fun t => (q t).1) :
    ∃ (Z : SignedGroup) (e : Z ⟶ (surfaceComplex (M.pair i l hil) W m S₃ (q 0).1).group),
      ∀ᶠ t in 𝓝 0, ∃ O ∈ 𝓝 (P t), ∀ r : LowPath (D := M.pair i j hij) A 3 S₁ (c t), r.1 ∈ O →
        sigmaHom (upperPathHom HX HM ⟨A, r⟩ ⟨_, q t⟩) = sigmaHom e := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hc := hP.isSurfaceFamily
  have H := hasTranslateIsos (D := M.pair i j hij) W HM.product.one m HM.product.fst
  obtain ⟨U⟩ := nonempty_translate A HM.product.one
  obtain ⟨T, hTs⟩ := exists_nearbyMulti_subset (M := twoFamilies (M.pair i j hij))
    (twoFamiliesData A) hc (U.data.data_conditions.1.inter Δ.data_conditions.1)
    (subset_inter U.data.data_conditions.2.1 Δ.data_conditions.2.1)
    (inter_subset_left.trans U.nearDiagonal_subset)
  let T' : NearbyMulti Δ c :=
    nearbyOfPair (hij := hij) T (hTs.trans (image_mono inter_subset_right))
  -- paths that are regular for both data
  obtain ⟨B, -, hV, hgB, -⟩ := A.exists_refinement_union
    (Δ.pairData i j hij).toNearlySymmetricData (Δ.pairData i j hij).disjoint_closure
  have hΔB : Δ.nearDiagonal ⊆ B.nearDiagonal := hV ▸ subset_union_right
  let TB : NearbyMulti (M := twoFamilies (M.pair i j hij)) (twoFamiliesData B) c :=
    nearbyOfPair (M := twoFamilies (M.pair i j hij)) (i := 0) (j := 1) (hij := by decide)
      (A := A) T (hTs.trans (image_mono (inter_subset_right.trans hΔB)))
  have toA : ∀ {X : MarkedSurface M.Surface} {R : SurfacePath (M.pair i j hij) X},
      IsSurfaceRegular B R → IsSurfaceRegular A R := fun h =>
    IsSurfaceRegular.of_pair (M := twoFamilies (M.pair i j hij)) (Δ := twoFamiliesData A) (i := 0)
      (j := 1) (hij := by decide) (A := B) hgB.symm (hV ▸ subset_union_left) h
  have toΔ : ∀ {X : MarkedSurface M.Surface} {R : SurfacePath (M.pair i j hij) X},
      IsSurfaceRegular B R → (markedMultiData X Δ).IsRegularPath 3 i j hij R := fun h =>
    IsSurfaceRegular.of_pair (M := M) (A := B) (hg.trans hgB.symm) hΔB h
  have low : ∀ {X : MarkedSurface M.Surface} {R : SurfacePath (M.pair i j hij) X},
      IsSurfaceRegular A R → (markedData (D := M.pair i j hij) X A).IsPath R ∧
        IsLowRegular (D := markedDiagram (M.pair i j hij) X) 3
          (markedGenerator (M.pair i j hij) X '' S₁) R := fun h =>
    ⟨isPath_surfaceData_iff.1 h.path, isLowRegular_of_isRegularPath h _⟩
  obtain ⟨R₀, hR₀⟩ := exists_regularPath (surfaceData (D := M.pair i j hij) (c 0) B)
    (show (0 : Fin 2) ≠ 1 by decide)
  obtain ⟨Q, hQ, hn⟩ := exists_isSurfaceRegular_near H HM.product.one HM.product.fst hP hA hlow T
  obtain ⟨e, _, O, hO, O₁, hO₁, h₁⟩ := H.exists_nhds_change HM.product.one HM.product.fst U hc
    (nearbyOfPair (M := U.multi) (i := 0) (j := 1) (hij := by decide) (A := A) T
      (hTs.trans (image_mono inter_subset_left))) ⟨Q, low hQ⟩ ⟨R₀, low (toA hR₀)⟩
  obtain ⟨Q₀, hQ₀⟩ := exists_regularPath (markedMultiData (c 0) Δ) hjl
  obtain ⟨e', O₂, hO₂, O₃, hO₃, h₂⟩ := exists_nhds_isSurfaceUpperHom T' (W := W) hc HM
    (fun X => (HX X).corner) hQ₀ ((HX (c 0)).hasHatTop _ hQ₀) (P₀ := R₀) (R₀ := (q 0).1)
    (isLowPath_of_isRegularPath (toΔ hR₀) _)
    ⟨(isNearlySymmetricPathFor_markedMultiData (c 0) Δ hil).2 (q 0).2.1, (q 0).2.2⟩
  refine ⟨_, e ≫ e', T'.eventually_of ?_⟩
  filter_upwards [h₁, h₂, TB.eventually_exists_isRegularPath hc (i := 0) (j := 1) (by decide) hp
    ENNReal.ofNat_ne_top hR₀.path (inter_mem hO₁ hO₂), hn O hO,
    eventually_nhds_pullbackPath_mem T' subset_rfl hq (fun t => (q t).2.1.1) hO₃]
    with a h₁ h₂ ⟨R, hR, hRO⟩ hn hn'
  obtain ⟨O', hO', hO'o, hmem⟩ := mem_nhds_iff.1 hn
  refine ⟨O', hO'o.mem_nhds hmem, fun r hr => ?_⟩
  let φ := upperPathMap HX HM
  obtain ⟨V₁, hV₁, V₂, hV₂, hVV⟩ := mem_prod_iff.1
    (φ.eventually_dataHom_eq_pathHom ⟨A, r⟩ ⟨_, q (T.time a)⟩)
  obtain ⟨p, hp, hpA, -⟩ :=
    exists_isSurfaceRegular_pair r.2.1 r.2.1 (inter_mem hV₁ (hO'o.mem_nhds hr))
  obtain ⟨s, hs, hsΔ, -⟩ := exists_isSurfaceRegular_pair (q (T.time a)).2.1 (q (T.time a)).2.1
    (inter_mem hV₂ hn')
  have hsΔ' := IsSurfaceRegular.of_pair (M := M) (Δ := Δ) rfl subset_rfl hsΔ
  obtain ⟨ψ, hψ, eψ⟩ := h₂ R s (toΔ hR) hsΔ' hRO.2 (hs.2 hsΔ'.path.1)
  obtain ⟨q', hq', hq'A, -, E, hE⟩ := hO' hp.2 hpA
  have e₀ := h₁ q' R hq'A (toA hR) hq' hRO.1 _ (isSurfaceChange_changeIso HM.product.one
    HM.product.fst hq'A (toA hR))
  have e₁ : φ.dataHom (toA hR) hsΔ = ψ :=
    (φ.pathHom_eq_dataHom ⟨A, R, low (toA hR)⟩ ⟨_, lowPathOf S₃ hsΔ'⟩ (toA hR) hsΔ).symm.trans
        (upperPathHom_eq HX HM (toΔ hR) hsΔ' hψ)
  have e₂ : sigmaHom (changeIso (D := M.pair i j hij) (W := W) (m := m) HM.product.one
      HM.product.fst hpA (toA hR)).hom = sigmaHom e := by
    refine Eq.trans ?_ e₀
    have ch := fun {X : MarkedSurface M.Surface} {P P' : SurfacePath (M.pair i j hij) X}
        (h : IsSurfaceRegular A P) (h' : IsSurfaceRegular A P') =>
      isSurfaceChange_changeIso (D := M.pair i j hij) (W := W) (m := m) HM.product.one
        HM.product.fst h h'
    rw [← H.comp_change HM.product.one HM.product.fst (ch hq'A hpA) (ch hpA (toA hR))
      (ch hq'A (toA hR)), hE]
    exact (sigmaHom_eqToIso_comp E _).symm
  refine (hVV (mk_mem_prod hp.1 hs.1) hpA hsΔ).symm.trans (Eq.trans (congrArg sigmaHom ?_)
    (sigmaHom_comp_congr e₂ eψ))
  exact (φ.iso_comp_dataHom hpA (toA hR) hsΔ).symm.trans
    (congrArg₂ (fun u v => CategoryStruct.comp (Iso.hom u) v)
      (RegularTheory.iso_eq_change _ hpA (toA hR)) e₁)

end Upper

end RefinedNotions.SignedNaturality
