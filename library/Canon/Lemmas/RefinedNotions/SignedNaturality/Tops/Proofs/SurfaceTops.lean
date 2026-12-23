/-
Hat tops of a pair of families of circles over all marked surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CornerTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.PathChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SurfaceComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.DiscCharacters
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.NearbyDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.RelatedTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.IntegralTops

/-!
# Hat tops over all marked surfaces

Let the domains of discs between the torsion generators of two families of circles form an
antichain.  If the families have an integral top, then they have hat tops for all regular paths over
all marked surfaces: changes of the path are isomorphisms, and on close marked surfaces there are
close regular paths with the same signed numbers of discs.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.HasHatTop.of_isRegularPath`: one surface.
* `RefinedNotions.SignedNaturality.hasHatTop_of_marked`: all marked surfaces.
* `RefinedNotions.SignedNaturality.HasIntegralTop.hasHatTop`: integral tops.
-/

open CategoryTheory Set Function Filter Topology HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerTheory.AbsoluteGrading (hasDegreeDifference_of_class)
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {i j : Fin N} {hij : i ≠ j}

section Surface

variable {D : MultiDiagram N} {m : Fin D.k} {Δ Δ' : MultiAnalyticData D} {P Q : D.PathOn}
  {χ : ClassCharacter D.Surface D.d} {f : Flavour}

/-- **Strips** take hat tops to hat tops. -/
theorem SignRule.IsHatTop.stripMap (hk : D.k = 1)
    (hS : IsDiscSetting (D.pair i j hij) f (torsionGenerators D m i j)) {K : ℝ → D.PathOn}
    (hK : IsRegularJoining Δ i j hij P Q K) {θ : torsionGenerators D m i j →₀ ℤ}
    (hθ : ((absoluteRule _ _).twist χ).IsHatTop m P θ) :
    ((absoluteRule _ _).twist χ).IsHatTop m Q (SignedNaturality.stripMap χ m K _ θ) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  obtain ⟨δ, hδ, -⟩ := exists_hasProductDegree
  refine hθ.map_of_isIso hδ hk hij hij hθ.hasOneTorsionClass (κ := 0) (fun x v hne => ?_)
    (hK.isIso_stripMap hk hS)
  rw [SignedNaturality.stripMap, matrixMap_single_apply, one_mul] at hne
  obtain ⟨t, ht⟩ := exists_strip_of_strips_ne_zero hne
  have := hδ.classes (D.pair i j hij) hk x.1 v.1 _
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m x.1).2 x.2)
    (hasDegreeDifference_of_class (D := D.pair i j hij) hk m t.1.1 t.1.2 ht)
  push_cast at this
  linarith

/-- **Hat tops of one regular path** give those of every other one. -/
theorem SignRule.HasHatTop.of_isRegularPath (hk : D.k = 1)
    (hS : IsDiscSetting (D.pair i j hij) f (torsionGenerators D m i j))
    (hP : Δ.IsRegularPath 3 i j hij P) (hQ : Δ'.IsRegularPath 3 i j hij Q)
    (h : ((absoluteRule _ _).twist χ).HasHatTop m i j P) :
    ((absoluteRule _ _).twist χ).HasHatTop m i j Q := by
  have key : ∀ {Δ : MultiAnalyticData D} {P Q : D.PathOn}, Δ.IsRegularPath 3 i j hij P →
      Δ.IsRegularPath 3 i j hij Q → ((absoluteRule _ _).twist χ).HasHatTop m i j P →
        ((absoluteRule _ _).twist χ).HasHatTop m i j Q := fun hP hQ ⟨_, hθ⟩ =>
    have ⟨_, hK⟩ := exists_isRegularJoining hP hQ
    ⟨_, hθ.stripMap hk hS hK⟩
  obtain ⟨R, hR, hR'⟩ := exists_isRegularPath_common Δ Δ' hij
  exact key hR' hQ (key hP hR h)

end Surface

section Marked

variable {M : MultiDiagram N} {m : Fin M.k} (W : C(M.Surface, Circle)) (T : Set (Fin N))
  {Δ Δ' : MultiAnalyticData M} {X Y : MarkedSurface M.Surface} (hk : M.k = 1)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hk in
/-- Hat tops over other marked surfaces, for a path with as many discs. -/
theorem hasHatTop_surface (hij : i ≠ j) {P : MarkedPath (M := M) X} {P' : MarkedPath (M := M) Y}
    (h : ∀ x ∈ torsionGenerators M m i j, ∀ y ∈ torsionGenerators M m i j,
      SignRule.discs (D := markedMulti M Y) (sideRule W T Y) m P' (markedPoint M Y i j x)
          (markedPoint M Y i j y) =
        SignRule.discs (D := markedMulti M X) (sideRule W T X) m P (markedPoint M X i j x)
          (markedPoint M X i j y))
    (ht : SignRule.HasHatTop (D := markedMulti M X) (sideRule W T X) m i j P) :
    SignRule.HasHatTop (D := markedMulti M Y) (sideRule W T Y) m i j P' := by
  obtain ⟨θ, hθ⟩ := ht
  have e : (θ.equivMapDomain (torsionEquiv hij X).symm).equivMapDomain (torsionEquiv hij X) = θ :=
    Finsupp.ext fun x => by simp [Finsupp.equivMapDomain_apply]
  exact ⟨_, isHatTop_surface hk hij h (e.symm ▸ hθ)⟩

variable {f : Flavour} (hS : IsDiscSetting (M.pair i j hij) f (torsionGenerators M m i j))
include hk hS

/-- **Close regular paths** on close surfaces have the same signed numbers of discs between torsion
generators. -/
theorem eventually_exists_discs {c : ℝ → MarkedSurface M.Surface}
    (hc : IsSurfaceFamily univ fun t => (c t).map) {P₀ : MarkedPath (M := M) (c 0)}
    (hP₀ : IsLowPath (markedMultiData (c 0) Δ) 3 hij (torsionGenerators (markedMulti M (c 0)) m i j)
      P₀) : ∀ᶠ t in 𝓝 0, ∃ P : MarkedPath (M := M) (c t),
      (markedMultiData (c t) Δ).IsRegularPath 3 i j hij P ∧ ∀ x ∈ torsionGenerators M m i j,
        ∀ y ∈ torsionGenerators M m i j,
          SignRule.discs (D := markedMulti M (c t)) (sideRule W T (c t)) m P
              (markedPoint M (c t) i j x) (markedPoint M (c t) i j y) =
            SignRule.discs (D := markedMulti M (c 0)) (sideRule W T (c 0)) m P₀
              (markedPoint M (c 0) i j x) (markedPoint M (c 0) i j y) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨F⟩ := nonempty_nearbyMulti (Δ := Δ) hc
  obtain ⟨O, hO, h⟩ := F.exists_nhds_signed_discs hij hk hp hp' hP₀.path
    (G := torsionGenerators M m i j) (fun x hx y hφ =>
      (hS.closed x y hφ).1 hx) hS.antichain
    (image_markedPoint_torsionGenerators m hij (c 0) ▸ hP₀.low)
  refine F.eventually_of ?_
  filter_upwards [h, F.eventually_exists_isRegularPath hc hij hp hp' hP₀.path hO]
    with a ha ⟨P, hP, hPO⟩
  have hi : ∀ i, (markedMulti M (c 0)).curve i ∈ (markedMulti M (c 0)).curve '' T ↔
      (markedMulti M (c (F.time a))).curve i ∈ (markedMulti M (c (F.time a))).curve '' T := fun i =>
    (injective_curve _).mem_set_image.trans (injective_curve _).mem_set_image.symm
  exact ⟨P, hP, fun x hx y hy => ha P hP.path hPO _ _ x hx y hy
    (disc_classTwist_imageClass F a W (hi i) (hi j)) m⟩

/-- **Hat tops over all marked surfaces** for all regular paths. -/
theorem hasHatTop_of_marked {P : MarkedPath (M := M) X} {Q : MarkedPath (M := M) Y}
    (hP : (markedMultiData X Δ).IsRegularPath 3 i j hij P)
    (hQ : (markedMultiData Y Δ').IsRegularPath 3 i j hij Q)
    (h : SignRule.HasHatTop (D := markedMulti M X) (sideRule W T X) m i j P) :
    SignRule.HasHatTop (D := markedMulti M Y) (sideRule W T Y) m i j Q := by
  have hS' : ∀ X : MarkedSurface M.Surface, IsDiscSetting ((markedMulti M X).pair i j hij) f
      (torsionGenerators (markedMulti M X) m i j) := fun X =>
    image_markedPoint_torsionGenerators m hij X ▸ isDiscSetting_marked (D := M.pair i j hij) X hS
  have step : ∀ {X Δ Δ'} {P Q : MarkedPath (M := M) X},
      (markedMultiData X Δ).IsRegularPath 3 i j hij P →
      (markedMultiData X Δ').IsRegularPath 3 i j hij Q →
      SignRule.HasHatTop (D := markedMulti M X) (sideRule W T X) m i j P →
      SignRule.HasHatTop (D := markedMulti M X) (sideRule W T X) m i j Q := fun hP hQ h =>
    SignRule.HasHatTop.of_isRegularPath (D := markedMulti M _) hk (hS' _) hP hQ h
  let R : MarkedSurface M.Surface → Prop := fun X => ∃ P : MarkedPath (M := M) X,
    (markedMultiData X Δ).IsRegularPath 3 i j hij P ∧
      SignRule.HasHatTop (D := markedMulti M X) (sideRule W T X) m i j P
  have key : ∀ {c : ℝ → MarkedSurface M.Surface}, (IsSurfaceFamily univ fun t => (c t).map) →
      ∀ t t' : ℝ, R (c t) → R (c t') := fun {c} hc t t' h => by
    have hloc : IsLocallyConstant fun t => R (c t) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
      obtain ⟨P₀, hP₀⟩ := exists_regularPath (markedMultiData (c (t₀ + 0)) Δ) hij
      have hev : ∀ᶠ t in 𝓝 0, R (c (t₀ + t)) = R (c (t₀ + 0)) := by
        filter_upwards [eventually_exists_discs W T hk hS (c := fun t => c (t₀ + t))
          (hc.comp (c := fun t => t₀ + t) (by fun_prop) fun _ _ => mem_univ _)
          (isLowPath_of_isRegularPath hP₀ _)] with t ⟨P, hP, e⟩
        exact propext ⟨fun ⟨_, hQ, h⟩ => ⟨P₀, hP₀, hasHatTop_surface W T hk hij
          (fun x hx y hy => (e x hx y hy).symm) (step hQ hP h)⟩, fun ⟨_, hQ, h⟩ => ⟨P, hP,
            hasHatTop_surface W T hk hij e (step hQ hP₀ h)⟩⟩
      exact (((continuous_sub_right t₀).tendsto' _ _ (sub_self t₀)).eventually hev).mono
        fun y hy => by rwa [add_sub_cancel, add_zero] at hy
    exact (hloc.apply_eq_of_preconnectedSpace t t').mp h
  have cone : ∀ (Z : MarkedSurface M.Surface) (t t' : ℝ), R (Z.cone t) → R (Z.cone t') := fun Z =>
    key ((MarkedSurface.isSurfaceFamily_cone (X := fun _ : ℝ => Z)
      (Z.isSurfaceFamily_const univ)).comp (c := fun t : ℝ => ((0 : ℝ), t))
        (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  have h₁ := cone X 1 0
  have h₂ := cone Y 0 1
  rw [MarkedSurface.cone_one, MarkedSurface.cone_zero] at h₁ h₂
  obtain ⟨_, hR, hr⟩ := h₂ (h₁ ⟨P, hP, h⟩)
  exact step hR hQ hr

end Marked

/-- **Integral tops** are hat tops over all marked surfaces, for all paths. -/
theorem HasIntegralTop.hasHatTop {E : PointedDiagram} {m : Fin E.k} {f : Flavour} (hk : E.k = 1)
    (hS : IsDiscSetting E f (diagramTorsion E m)) (ht : HasIntegralTop E m)
    {X : MarkedSurface E.Surface} (r : PathDatum (diagramTorsion E m) X) :
    (absoluteRule _ _).HasHatTop (D := twoFamilies (markedDiagram E X)) m 0 1 r.2.1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have key : ∀ {X : MarkedSurface E.Surface} (r : PathDatum (diagramTorsion E m) X),
      ∃ Q : MarkedPath (M := twoFamilies E) X, MultiAnalyticData.IsRegularPath
        (D := markedMulti (twoFamilies E) X) (markedMultiData X (twoFamiliesData r.1)) 3 0 1 h01 Q ∧
        (SignRule.HasHatTop (D := markedMulti (twoFamilies E) X)
          (sideRule (M := twoFamilies E) 1 ∅ X) m 0 1 Q ↔
          (absoluteRule _ _).HasHatTop (D := twoFamilies (markedDiagram E X)) m 0 1 r.2.1) := by
    rintro X ⟨A, P, hP, hlow⟩
    rw [image_markedGenerator_torsion] at hlow
    obtain ⟨Q, hQ, e⟩ := (eventually_exists_discs (M := twoFamilies E) 1 ∅ hk (hij := h01) hS
      (Δ := twoFamiliesData A) (c := fun _ => X) (X.isSurfaceFamily_const univ) (P₀ := P)
      ⟨(isNearlySymmetricPathFor_markedMultiData (M := twoFamilies E) X (twoFamiliesData A) h01).2
        hP, hlow⟩).self_of_nhds
    refine ⟨Q, hQ, ⟨fun h => ?_, fun ⟨θ, hθ⟩ => hasHatTop_surface (M := twoFamilies E) 1 ∅ hk h01 e
      ⟨θ, (isHatTop_twist_iff (by simp)).2 ⟨hθ.1, hθ.2⟩⟩⟩⟩
    obtain ⟨θ, hθ⟩ := hasHatTop_surface (M := twoFamilies E) 1 ∅ hk h01
      (fun x hx y hy => (e x hx y hy).symm) h
    replace hθ := (isHatTop_twist_iff (D := markedMulti (twoFamilies E) X) (by simp)).1 hθ
    exact ⟨θ, hθ.1, hθ.2⟩
  obtain ⟨Z, q, hq⟩ := ht
  obtain ⟨Q, hQ, e⟩ := key q
  obtain ⟨R, hR, e'⟩ := key r
  exact e'.1 (hasHatTop_of_marked (M := twoFamilies E) 1 ∅ hk (hij := h01) hS hQ hR (e.2 hq))

/-- **Integral tops** are hat tops of all regular paths. -/
theorem HasIntegralTop.hasHatTop_of_isRegularPath {D : MultiDiagram N} {m : Fin D.k} {f : Flavour}
    (hk : D.k = 1) (hS : IsDiscSetting (D.pair i j hij) f (torsionGenerators D m i j))
    (ht : HasIntegralTop (D.pair i j hij) m) {Δ : MultiAnalyticData D} {P : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) : (absoluteRule _ _).HasHatTop m i j P := by
  obtain ⟨Δ₀, rfl⟩ := exists_markedMultiData_eq (MarkedSurface.refl D.Surface) Δ
  obtain ⟨θ, h₁, h₂⟩ := ht.hasHatTop (E := D.pair i j hij) hk hS
    ⟨Δ₀.pairData i j hij, lowPathOf _ hP⟩
  exact ⟨θ, h₁, h₂⟩

end RefinedNotions.SignedNaturality
