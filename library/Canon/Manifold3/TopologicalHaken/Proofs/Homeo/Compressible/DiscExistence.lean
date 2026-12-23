/-
Systems of discs that leave injective boundary.
-/
import Canon.Manifold3.Hierarchy.Proofs.Bounded.Induction
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscMerge
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel

/-!
# Systems of discs that leave injective boundary

A compact orientable irreducible manifold with boundary has a system of discs in whose core every
closed curve of the boundary that is null-homotopic in the core is null-homotopic in the boundary:
cut along essential discs of the side model until the edge is injective, and append.

## Main definitions and results

* `LowDimensionalTopology.HasInjectiveBoundary`.
* `LowDimensionalTopology.exists_discSystem_injective`.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Metric Function Topology
open Canon Canon.Chartwise
open scoped Manifold ContDiff

namespace LowDimensionalTopology

open CylinderPush (Disc)

/-- A closed curve of the boundary that is null-homotopic in the space is so in the boundary. -/
def HasInjectiveBoundary (X : Type) [TopologicalSpace X] : Prop :=
  ∀ γ : C(Circle, manifoldBoundary 3 X),
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)).comp γ).Nullhomotopic →
      γ.Nullhomotopic

/-- A homeomorphism carries an injective boundary. -/
theorem HasInjectiveBoundary.of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : HasInjectiveBoundary X) (e : X ≃ₜ Y) : HasInjectiveBoundary Y := by
  intro γ hγ
  have hb : ∀ y : Y, y ∈ manifoldBoundary 3 Y → e.symm y ∈ manifoldBoundary 3 X := fun y hy => by
    rw [← Canon.image_manifoldBoundary e.symm]
    exact mem_image_of_mem _ hy
  have hb' : ∀ x : X, x ∈ manifoldBoundary 3 X → e x ∈ manifoldBoundary 3 Y := fun x hx => by
    rw [← Canon.image_manifoldBoundary e]
    exact mem_image_of_mem _ hx
  let p : C(manifoldBoundary 3 Y, manifoldBoundary 3 X) :=
    ⟨fun y => ⟨e.symm y, hb y y.2⟩, by fun_prop⟩
  let q : C(manifoldBoundary 3 X, manifoldBoundary 3 Y) :=
    ⟨fun x => ⟨e x, hb' x x.2⟩, by fun_prop⟩
  have h := hX (p.comp γ) (hγ.comp_right (e.symm : C(Y, X)))
  rw [show γ = q.comp (p.comp γ) from
    ContinuousMap.ext fun t => Subtype.ext (e.apply_symm_apply _).symm]
  exact h.comp_right q

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [SigmaCompactSpace N] in
/-- The meridian disc of a handle cut is a system of one disc with the cut side as its core. -/
theorem exists_discSystem_of_handleCut {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    {τ : ℝ} (hh : IsCompactSide h) (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) :
    ∃ E : DiscSystem {x // 0 ≤ h x}, Nonempty (E.core ≃ₜ {x // 0 ≤ h₁ x}) := by
  obtain ⟨cs, hM, -, hbd, -⟩ := hh.exists_sideManifold
  have hτ := hc.pos
  obtain ⟨k₀, hk, hkm, hkr, hk1, hk2, -⟩ := exists_levelRange (r := 2) one_lt_two
  let k : ℝ → ℝ := fun u => τ / 2 * k₀ u
  have hkτ : ∀ u, |k u| < τ := fun u => by
    rw [abs_mul, abs_of_pos (half_pos hτ)]
    calc τ / 2 * |k₀ u| < τ / 2 * 2 := mul_lt_mul_of_pos_left (hkr u) (half_pos hτ)
      _ = τ := by ring
  have hsrc : ∀ (z : Disc) (t : ℝ), |t| ≤ τ → ((z : ℂ), t) ∈ e.source := fun z t ht =>
    hc.slab_subset ⟨mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 z.2).trans (by linarith)),
      abs_le.1 ht⟩
  have hside : ∀ q : Fin 1 × Disc × ℝ, 0 ≤ h (e ((q.2.1 : ℂ), k q.2.2)) := fun q =>
    (he.nonneg_iff (hsrc _ _ (hkτ _).le)).2 (mem_closedBall_zero_iff.1 q.2.1.2)
  let b : Fin 1 × Disc × ℝ → {x // 0 ≤ h x} := fun q => ⟨_, hside q⟩
  have hkemb : IsOpenEmbedding k :=
    (Homeomorph.mulLeft₀ (τ / 2) (half_pos hτ).ne').isOpenEmbedding.comp hk
  have hb : IsEmbedding b := by
    refine IsEmbedding.of_comp (Continuous.subtype_mk (e.continuousOn.comp_continuous
      (by fun_prop) fun q : Fin 1 × Disc × ℝ => hsrc q.2.1 _ (hkτ _).le) hside)
      continuous_subtype_val ?_
    let d : Fin 1 × Disc × ℝ → e.source := fun q =>
      ⟨((q.2.1 : ℂ), k q.2.2), hsrc _ _ (hkτ _).le⟩
    have hd : IsEmbedding d := IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      ((IsEmbedding.subtypeVal.prodMap hkemb.isEmbedding).comp
        (Homeomorph.uniqueProd (Fin 1) (Disc × ℝ)).isEmbedding)
    exact (IsEmbedding.subtypeVal.comp (e.toHomeomorphSourceTarget.isEmbedding)).comp hd
  have hopen : IsOpen (range b) := by
    have : range b = Subtype.val ⁻¹' (e '' (e.source ∩ univ ×ˢ range k)) := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨_, ⟨hsrc _ _ (hkτ _).le, trivial, mem_range_self _⟩, rfl⟩
      · rintro ⟨p, ⟨hp, -, u, hu⟩, hpx⟩
        refine ⟨(0, ⟨p.1, mem_closedBall_zero_iff.2
          ((he.nonneg_iff hp).1 (hpx ▸ x.2))⟩, u), Subtype.ext ?_⟩
        show e (p.1, k u) = x.1
        rw [hu, ← hpx]
    rw [this]
    exact (e.isOpen_image_of_subset_source (e.open_source.inter
      (isOpen_univ.prod hkemb.isOpen_range)) inter_subset_left).preimage continuous_subtype_val
  let E : DiscSystem {x // 0 ≤ h x} :=
    { num := 1
      band := b
      isOpenEmbedding := ⟨hb, hopen⟩
      band_mem_boundary := fun q => by
        rw [hbd]
        exact he.eq_zero_iff _ (hsrc _ _ (hkτ _).le) }
  refine ⟨E, ?_⟩
  have hX : IsClosed {x | 0 ≤ h x} := isClosed_le continuous_const hh.contMDiff.continuous
  obtain ⟨g⟩ := hc.nonempty_homeomorph_diff he hX subset_rfl
    ⟨univ, isOpen_univ, univ_inter _⟩
    ((he.nonneg_iff (he.disc_subset ⟨mem_closedBall_self zero_le_one, mem_singleton _⟩)).2
      (by simp)) (half_pos hτ) (half_le_self hτ.le)
  have hlev : ∀ u, |k u| < τ / 2 ↔ |u| < 1 := fun u => by
    refine (abs_lt_iff_of_strictMono (fun x y hxy => ?_) ?_ ?_ u).1
    · exact mul_lt_mul_of_pos_left (hkm hxy) (half_pos hτ)
    · show τ / 2 * k₀ 1 = τ / 2
      rw [hk1, mul_one]
    · show τ / 2 * k₀ (-1) = -(τ / 2)
      rw [hk2, mul_neg, mul_one]
  have himage : Subtype.val '' E.core =
      {x | 0 ≤ h x} \ e '' (closedBall 0 1 ×ˢ Ioo (-(τ / 2)) (τ / 2)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      rintro ⟨p, ⟨hp1, hp2⟩, hpy⟩
      obtain ⟨u, hu⟩ : p.2 ∈ range k := by
        have hI : Icc (k (-1)) (k 1) ⊆ range k :=
          (isPreconnected_range hkemb.continuous).ordConnected.out ⟨-1, rfl⟩ ⟨1, rfl⟩
        refine hI ⟨?_, ?_⟩
        · show τ / 2 * k₀ (-1) ≤ p.2
          rw [hk2]
          linarith [hp2.1]
        · show p.2 ≤ τ / 2 * k₀ 1
          rw [hk1]
          linarith [hp2.2]
      refine hy ⟨(0, ⟨p.1, hp1⟩, u), (hlev u).1 (hu ▸ abs_lt.2 hp2), Subtype.ext ?_⟩
      show e (p.1, k u) = y.1
      rw [hu, ← hpy]
    · rintro ⟨hx, hno⟩
      refine ⟨⟨x, hx⟩, fun ⟨q, hq, hqx⟩ => hno ⟨((q.2.1 : ℂ), k q.2.2), ⟨q.2.1.2,
        abs_lt.1 ((hlev _).2 hq)⟩, congrArg Subtype.val hqx⟩, rfl⟩
  exact ⟨((IsEmbedding.subtypeVal.homeomorphImage E.core).trans
    (Homeomorph.setCongr himage)).trans (g.trans (Homeomorph.setCongr
      (inter_eq_left.2 fun x hx => hc.nonneg_of_nonneg he hx)))⟩

/-- A compact side whose spheres bound balls has a system of discs leaving injective boundary. -/
theorem exists_discSystem_injective_side {h : N → ℝ} (hh : IsCompactSide h)
    (hb : SpheresBoundBalls {x | 0 < h x}) :
    ∃ D : DiscSystem {x // 0 ≤ h x}, HasInjectiveBoundary D.core := by
  refine IsCompactSide.induction_disc
    (Q := fun h => ∃ D : DiscSystem {x // 0 ≤ h x}, HasInjectiveBoundary D.core)
    (R := fun h ε => IsShrinkHeight h ε) (fun h hh => hh.exists_shrink) ?_ ?_ hh hb
  · intro h hh _ hi
    obtain ⟨cs, hM, -, hbd, -⟩ := hh.exists_sideManifold
    let D : DiscSystem {x // 0 ≤ h x} :=
      { num := 0
        band := fun p => p.1.elim0
        isOpenEmbedding :=
          ⟨⟨⟨Subsingleton.elim _ _⟩, fun p => p.1.elim0⟩, by simp [range_eq_empty]⟩
        band_mem_boundary := fun p => p.1.elim0 }
    have hcore : D.core = univ := eq_univ_of_forall fun x ⟨p, _⟩ => p.1.elim0
    have hside : HasInjectiveBoundary {x // 0 ≤ h x} := by
      intro γ hγ
      have h0 : ∀ x : {x // 0 ≤ h x}, x ∈ manifoldBoundary 3 {x // 0 ≤ h x} ↔ h x.1 = 0 := fun x =>
        iff_of_eq (congrArg (fun s : Set {x // 0 ≤ h x} => x ∈ s) hbd)
      let p : C(manifoldBoundary 3 {x // 0 ≤ h x}, {x | h x = 0}) :=
        ⟨fun x => ⟨x.1.1, (h0 x.1).1 x.2⟩, by fun_prop⟩
      let q : C({x | h x = 0}, manifoldBoundary 3 {x // 0 ≤ h x}) :=
        ⟨fun x => ⟨⟨x.1, (show h x.1 = 0 from x.2).ge⟩, (h0 _).2 x.2⟩, by fun_prop⟩
      have hn := hi.discsRetreat.nullhomotopic (p.comp γ)
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 {x // 0 ≤ h x}, _)).comp γ)
        (fun z => rfl) hγ
      rw [show γ = q.comp (p.comp γ) from ContinuousMap.ext fun z => rfl]
      exact hn.comp_right q
    exact ⟨D, hside.of_homeomorph
      ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hcore.symm))⟩
  · intro h ε e τ h₁ _ _ _ hs hhε _ he _ hc _ ⟨D₁, hD₁⟩
    obtain ⟨E, ⟨g⟩⟩ := exists_discSystem_of_handleCut hhε he hc
    obtain ⟨cs, hM, -, -, -⟩ := hhε.exists_sideManifold
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
    have : SecondCountableTopology {x // 0 ≤ h x - ε} :=
      IsEmbedding.subtypeVal.secondCountableTopology
    have : CompactSpace {x // 0 ≤ h x - ε} := isCompact_iff_compactSpace.1 hhε.isCompact
    obtain ⟨F, u, -⟩ := E.exists_append
      isTopologicalManifoldWithBoundary_of_chartedSpace (D₁.map g.symm)
    obtain ⟨Φ⟩ := hs.nonempty_homeomorph
    refine ⟨F.map Φ, ?_⟩
    have e₁ : D₁.core ≃ₜ (D₁.map g.symm).core :=
      (g.symm.image D₁.core).trans (Homeomorph.setCongr (D₁.image_core _))
    have e₂ : F.core ≃ₜ (F.map Φ).core :=
      (Homeomorph.image Φ F.core).trans (Homeomorph.setCongr (F.image_core _))
    exact hD₁.of_homeomorph ((e₁.trans u).trans e₂)

/-- **A compact orientable irreducible manifold with boundary has a system of discs that leaves
injective boundary.** -/
theorem exists_discSystem_injective {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hM : IsOrientableManifold 3 M) (hi : Canon.IsIrreducible M)
    (hbd : (manifoldBoundary 3 M).Nonempty) :
    ∃ D : DiscSystem M, HasInjectiveBoundary D.core := by
  obtain ⟨P, _, _, _, _, _, _, _, h, hh, hb, -, -, -, e, -⟩ := hi.exists_sideModel hM hbd
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) P
  obtain ⟨D, hD⟩ := exists_discSystem_injective_side hh hb
  refine ⟨D.map e.symm, hD.of_homeomorph ?_⟩
  exact (Homeomorph.image e.symm D.core).trans (Homeomorph.setCongr (D.image_core _))

end LowDimensionalTopology

end
