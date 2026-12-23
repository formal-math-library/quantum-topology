/-
Auxiliary data for twisted instanton homology under the non-integral condition.
-/
import Canon.Lemmas.TopologicalTheories.Excision.CollarClasses
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Proofs.FieldExists
import Canon.Lemmas.GaugeAnalysis.WebValueGauge
import Canon.Lemmas.InstantonFloer.SurfaceComponent
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatCritical
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CriticalCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FreeAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GoodPerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Official.InnerRegion
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OddSurface
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SlightLocus

/-!
# Twisted instanton homology under the non-integral condition

Let `φ` be a group of mod 2 classes of a closed oriented three-manifold with a link and a curve
dual to `w₂`.  The `φ`-non-integral condition asks for a non-integral surface on which the classes
of `φ` are zero.  Then every metric has perturbations which `φ` keeps, with regular critical
points and trajectories, and `φ` acts freely on the critical points.  It does so for all small
perturbations.

## Main results

* `FarTopology.Excision.exists_invariantPerturbation`
* `FarTopology.Excision.exists_forall_actsFreely`
* `FarTopology.Excision.nonempty_twistedFloerData`
* `FarTopology.Excision.exists_twistedFloerData_eq_iff`
-/

open scoped Quaternion
open Set InstantonWeb InstantonFloer
open FurtherProofs.Orbifold (SliceTerm dense_of_isSlight isPreconnected_of_isSlight)
open FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}

/-- A connected open set around a non-integral surface on which `φ` is zero. -/
private theorem exists_part {y : X.Y}
    (h : ∃ S ⊆ connectedComponent y, (∀ s ∈ φ, VanishesOn s S) ∧
      ((∃ F, IsTransverseSurface X.link S F ∧ Odd F.card) ∨
        Disjoint S X.link ∧ ∃ G, IsTransverseSurface X.curve S G ∧ Odd G.card)) :
    ∃ U ⊆ connectedComponent y, IsOpen U ∧ IsConnected U ∧ (∀ s ∈ φ, VanishesOn s U) ∧ ∃ T ⊆ U,
      (∃ F, IsTransverseSurface X.link T F ∧ Odd F.card) ∨
        Disjoint T X.link ∧ ∃ G, IsTransverseSurface X.curve T G ∧ Odd G.card := by
  obtain ⟨S, hSy, hS, h⟩ := h
  have key {K T : Set X.Y} {G : Finset T} (hTS : T ⊆ S) (hT : IsConnected T)
      (hG : IsTransverseSurface K T G) : ∃ U ⊆ connectedComponent y,
        IsOpen U ∧ IsConnected U ∧ (∀ s ∈ φ, VanishesOn s U) ∧ T ⊆ U := by
    obtain ⟨-, -, -, c, hc, hc0, -⟩ := hG
    have : ConnectedSpace T := isConnected_iff_connectedSpace.1 hT
    have h1 : T ⊆ range c := fun x hx => ⟨(⟨x, hx⟩, 0), hc0 _⟩
    have h2 := isConnected_range hc.continuous
    obtain ⟨x, hx⟩ := hT.nonempty
    refine ⟨_, ?_, hc.isOpen_range, h2, fun s hs => VanishesOn.range_collar
      (fun x γ hγ => hS s hs x γ (hγ.trans hTS)) hc hc0, h1⟩
    rw [connectedComponent_eq (hSy (hTS hx))]
    exact h2.isPreconnected.subset_connectedComponent (h1 hx)
  rcases h with ⟨F, hF, hodd⟩ | ⟨hd, F, hF, hodd⟩
  · obtain ⟨T, hTS, hT, G, hG, hodd⟩ := hF.exists_isConnected hodd
    obtain ⟨U, h1, h2, h3, h4, h5⟩ := key hTS hT hG
    exact ⟨U, h1, h2, h3, h4, T, h5, .inl ⟨G, hG, hodd⟩⟩
  · obtain ⟨T, hTS, hT, G, hG, hodd⟩ := hF.exists_isConnected hodd
    obtain ⟨U, h1, h2, h3, h4, h5⟩ := key hTS hT hG
    exact ⟨U, h1, h2, h3, h4, T, h5, .inr ⟨hd.mono_left hTS, G, hG, hodd⟩⟩

/-- Flat connections are irreducible over a region on which `φ` is zero. -/
private theorem exists_region
    (h : ∀ y : X.Y, ∃ S ⊆ connectedComponent y, (∀ s ∈ φ, VanishesOn s S) ∧
      ((∃ F, IsTransverseSurface X.link S F ∧ Odd F.card) ∨
        Disjoint S X.link ∧ ∃ G, IsTransverseSurface X.curve S G ∧ Odd G.card))
    (p : PositiveAtlas X.orientation X.link) (hp : ∀ i, Convex ℝ (p.atlas.domain i))
    (g : BifoldMetric p.atlas) [MeasurableSpace X.Y] [BorelSpace X.Y] :
    ∃ Ω, IsOpen Ω ∧ Disjoint Ω (X.link ∪ X.curve) ∧ (∀ s ∈ φ, VanishesOn s Ω) ∧
      (∀ x, IsPreconnected (Ω ∩ connectedComponent x)) ∧
      (∀ x, (Ω ∩ connectedComponent x).Nonempty) ∧
      ∀ c : MarkedConnection p.atlas univ X.curve,
        (0 : SliceTerm (quaternionBundle g p.isOriented hp c.isConnection)).IsCritical 0 →
          (quaternionBundle g p.isOriented hp c.isConnection).IsIrreducibleOver Ω 0 := by
  have hK : IsClosed X.link := by
    obtain ⟨n, e, he, -, h⟩ := X.isSmoothLink
    exact h ▸ isClosed_iUnion_of_finite fun i =>
      (isCompact_range (he i).isEmbedding.continuous).isClosed
  have hD := isSlight_of_isLinkLocus p.atlas X.isLinkLocus
  -- one part of each component
  choose U hUq hU hUc hUφ S hSU hS using fun q : ConnectedComponents X.Y => exists_part (h q.out)
  let Ω : Set X.Y := (⋃ q, U q) \ (X.link ∪ X.curve)
  have hq {q : ConnectedComponents X.Y} {y : X.Y} (hy : y ∈ U q) :
      (y : ConnectedComponents X.Y) = q :=
    (ConnectedComponents.coe_eq_coe'.2 (hUq q hy)).trans (Quotient.out_eq q)
  have hΩ (x : X.Y) : Ω ∩ connectedComponent x = U x ∩ (X.link ∪ X.curve)ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨hy, hyK⟩, hyx⟩
      obtain ⟨q, hy⟩ := mem_iUnion.1 hy
      exact ⟨((hq hy).symm.trans (ConnectedComponents.coe_eq_coe'.2 hyx)) ▸ hy, hyK⟩
    · exact fun hy => ⟨⟨mem_iUnion.2 ⟨x, hy.1⟩, hy.2⟩, ConnectedComponents.coe_eq_coe'.1 (hq hy.1)⟩
  refine ⟨Ω, (isOpen_iUnion fun x => hU _).sdiff (hK.union X.isLinkLocus.1), disjoint_sdiff_left,
    fun s hs x γ hγ => hUφ x s hs x γ fun y hy => ?_, fun x => ?_, fun x => ?_,
    fun c hc f hf x hx => ?_⟩
  · refine ((hΩ x).subset ⟨hγ hy, ?_⟩).1
    exact (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩ hy
  · rw [hΩ]
    exact isPreconnected_of_isSlight (X := Bifold p.atlas) hD (hU _) (hUc _).isPreconnected
  · rw [hΩ]
    exact (dense_of_isSlight (X := Bifold p.atlas) hD).inter_open_nonempty _ (hU _) (hUc _).nonempty
  · have h1 := (hΩ x).subset ⟨hx, mem_connectedComponent⟩
    exact eq_zero_of_odd g p.isOriented hp hK hD (hU _) (hUc _).isPreconnected (hSU _) hc.1
      (fun y _ i j => hc.curvature_eq_zero i j y) (hS _)
      (fun y hy => hf y ((hΩ x).superset hy).1) h1

/-- **Perturbations exist** which `φ` keeps and for which it acts freely on the critical points, if
each component contains a closed oriented surface on which the classes of `φ` are zero and which
meets the link transversely in an odd number of points, or misses it and meets the curve dual to
`w₂` in an odd number. -/
theorem exists_invariantPerturbation [Nonempty X.Y]
    (h : ∀ y : X.Y, ∃ S ⊆ connectedComponent y, (∀ s ∈ φ, VanishesOn s S) ∧
      ((∃ F, IsTransverseSurface X.link S F ∧ Odd F.card) ∨
        Disjoint S X.link ∧ ∃ G, IsTransverseSurface X.curve S G ∧ Odd G.card))
    (p : PositiveAtlas X.orientation X.link)
    (hp : ∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (p.atlas.domain i))
    (g : BifoldMetric p.atlas) (k : ℤ) :
    ∃ π : Perturbation p.atlas univ X.curve, IsInvariantPerturbation φ π ∧ IsGoodUpTo g π k ∧
      ActsFreely φ g π := by
  let _ : MeasurableSpace X.Y := borel _
  have : BorelSpace X.Y := ⟨rfl⟩
  obtain ⟨Ω, hΩ, hd, hφ, hΩ', hΩ0, hirr⟩ := exists_region h p hp g
  obtain ⟨R, hR, hRΩ, hR', hR0, hR1⟩ := exists_inner_region g p.isOriented hp hΩ hΩ' hΩ0 hirr
  have hΩK : Ω ⊆ univ \ (X.link ∪ X.curve) := fun x hx => ⟨trivial, disjoint_left.1 hd hx⟩
  have hRΩ' := subset_closure.trans hRΩ
  obtain ⟨π, hπ, hm, hc⟩ := exists_isGoodUpTo_of_components g p.isOriented hp hR1 hR hR' hR0
    (hRΩ.trans hΩK) k
  have key {c c' : MarkedConnection p.atlas univ X.curve} {τ} (hτ : IsTwistedIso φ c c' τ) :
      c.spin.IsCompatible c'.spin Ω τ :=
    have ⟨s, hs, hs'⟩ := hτ.2.2
    (hs' Ω hΩ hΩK).2 (hφ s hs)
  exact ⟨π, fun c c' τ hτ => congrArg List.sum (List.map_congr_left fun t ht =>
    congrArg (t.1 * ·) (GaugeAnalysis.eval_eq_of_isBundleIso hτ.1 hτ.2.1 c.isConnection
      c'.isConnection hΩ (key hτ) fun k hk r y hy => hRΩ' (hm t ht k hk r y hy))), hπ,
    fun c τ hcrit hτ i x hx => eq_one_of_isCompatible g p.isOriented hp c.isConnection hτ.1 hτ.2.1
      (key hτ) hΩ (fun y hy => ⟨hRΩ' hy, hΩK (hRΩ' hy)⟩) hR0 (hc c hcrit) hx⟩

/-- **`φ` acts freely on the critical points** of every small perturbation, if each component
contains a surface as in `exists_invariantPerturbation`.  The size of a perturbation is the sum of
the sizes `N` of its terms. -/
theorem exists_forall_actsFreely [Nonempty X.Y]
    (h : ∀ y : X.Y, ∃ S ⊆ connectedComponent y, (∀ s ∈ φ, VanishesOn s S) ∧
      ((∃ F, IsTransverseSurface X.link S F ∧ Odd F.card) ∨
        Disjoint S X.link ∧ ∃ G, IsTransverseSurface X.curve S G ∧ Odd G.card))
    (p : PositiveAtlas X.orientation X.link)
    (hp : ∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (p.atlas.domain i))
    (g : BifoldMetric p.atlas) :
    ∃ N : CylinderDatum p.atlas univ X.curve → ℝ, ∀ π : Perturbation p.atlas univ X.curve,
      (π.map fun t => |t.1| * N t.2).sum ≤ 1 → ActsFreely φ g π := by
  let _ : MeasurableSpace X.Y := borel _
  have : BorelSpace X.Y := ⟨rfl⟩
  obtain ⟨Ω, hΩ, hd, hφ, hΩ', hΩ0, hirr⟩ := exists_region h p hp g
  obtain ⟨r, hr, hr'⟩ := exists_forall_isIrreducibleOver g p.isOriented hp hΩ hΩ' hΩ0 hirr
  obtain ⟨N, hN⟩ := exists_forall_isCritical (U := univ) (w := X.curve) g p.isOriented hp
  have hΩK : Ω ⊆ univ \ (X.link ∪ X.curve) := fun x hx => ⟨trivial, disjoint_left.1 hd hx⟩
  refine ⟨fun D => r⁻¹ * N D, fun π hπ c τ hcrit hτ i x hx => ?_⟩
  obtain ⟨s, hs, hs'⟩ := hτ.2.2
  obtain ⟨S, hS, hSπ⟩ := hN π c hcrit
  refine eq_one_of_isCompatible g p.isOriented hp c.isConnection hτ.1 hτ.2.1
    ((hs' Ω hΩ hΩK).2 (hφ s hs)) hΩ (fun y hy => ⟨hy, hΩK hy⟩) hΩ0
      (hr' c S hS fun y => (hSπ y).trans ?_) hx
  have h1 : (π.map fun t => |t.1| * (r⁻¹ * N t.2)).sum = r⁻¹ * (π.map fun t => |t.1| * N t.2).sum :=
    (congrArg List.sum (List.map_congr_left fun t _ => mul_left_comm ..)).trans
      (List.sum_map_mul_left π _ _)
  rwa [h1, inv_mul_le_one₀ hr] at hπ

/-- **The `φ`-non-integral condition** gives auxiliary data for the twisted instanton homology. -/
theorem nonempty_twistedFloerData [Nonempty X.Y]
    (h : ∀ y : X.Y, ∃ S ⊆ connectedComponent y, (∀ s ∈ φ, VanishesOn s S) ∧
      ((∃ F, IsTransverseSurface X.link S F ∧ Odd F.card) ∨
        Disjoint S X.link ∧ ∃ G, IsTransverseSurface X.curve S G ∧ Odd G.card)) :
    Nonempty (TwistedFloerData X φ) := by
  obtain ⟨p, hp, ⟨g⟩, hξ⟩ := GaugeAnalysis.TwistedLinkAtlas.exists_positiveAtlas_field X
  obtain ⟨ξ⟩ := hξ g
  obtain ⟨π, hi, hg, hf⟩ := exists_invariantPerturbation h p hp g 2
  exact ⟨⟨p, hp, g, ⟨π, hi⟩, hg, hf, ξ⟩⟩

/-- **The auxiliary data with small perturbations** are those whose perturbation is kept by `φ` and
regular, if the `φ`-non-integral condition holds. -/
theorem exists_twistedFloerData_eq_iff [Nonempty X.Y]
    (h : ∀ y : X.Y, ∃ S ⊆ connectedComponent y, (∀ s ∈ φ, VanishesOn s S) ∧
      ((∃ F, IsTransverseSurface X.link S F ∧ Odd F.card) ∨
        Disjoint S X.link ∧ ∃ G, IsTransverseSurface X.curve S G ∧ Odd G.card))
    (p : PositiveAtlas X.orientation X.link)
    (hp : ∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (p.atlas.domain i))
    (g : BifoldMetric p.atlas) (ξ : OrbifoldField g) :
    ∃ N : CylinderDatum p.atlas univ X.curve → ℝ, ∀ π : Perturbation p.atlas univ X.curve,
      (π.map fun t => |t.1| * N t.2).sum ≤ 1 →
        ((∃ a : TwistedFloerData X φ, (⟨a.bifold, a.metric, a.perturbation, a.field⟩ :
            Σ (p : PositiveAtlas X.orientation X.link) (g : BifoldMetric p.atlas),
              Perturbation p.atlas univ X.curve × OrbifoldField g) = ⟨p, g, π, ξ⟩) ↔
          IsInvariantPerturbation φ π ∧ IsGoodUpTo g π 2) := by
  obtain ⟨N, hN⟩ := exists_forall_actsFreely h p hp g
  refine ⟨N, fun π hπ => ⟨?_, fun h => ⟨⟨p, hp, g, ⟨π, h.1⟩, h.2, hN π hπ, ξ⟩, rfl⟩⟩⟩
  rintro ⟨⟨p, _, g, ⟨π, hi⟩, hg, _, ξ⟩, h⟩
  cases h
  exact ⟨hi, hg⟩

end FarTopology.Excision
