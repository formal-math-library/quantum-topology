/-
The monopoles of a cut manifold on long necks are listed by the tuples of monopoles of its pieces.
-/
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.SeibergWitten.Cylinder.GluedModuli
import Canon.Lemmas.SeibergWitten.Cylinder.GluedModuli.Nearby
import Canon.Lemmas.SeibergWitten.Cylinder.GluedModuli.Separation
import Canon.Lemmas.SeibergWitten.Cylinder.GluedModuli.Transport
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CutSeries
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Glued
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Separation

/-!
# The tuples list the monopoles of long necks

Let every tuple of monopoles of the pieces of a cut manifold with necks have a glued field and
configurations glued on long necks.  Take a field with the direction of the necks on the collars.
If sequences of its monopoles on growing necks have subsequences which approach, after conjugation
and gauge, the configurations of one of the tuples in its structure, then on long necks its
monopoles are, up to gauge, one near the configurations of each such tuple, without kernel and
with their signs: monopoles near those of different tuples are not gauge equivalent.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.eq_of_glued_tuples`: separation.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_bounds_of_tuples`: one bound for finitely many.
* `SeibergWitten.TorsionSide.TorusCut.Neck.hasTupleLists_of_glued`: the lists.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal
open Set Filter Function Module Manifold Quaternion MeasureTheory TopologicalSpace

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)
private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {M : TorusManifold} {ι : Type} [Fintype ι] {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  [∀ a, ConnectedSpace (P a).carrier] [CompactSpace M.carrier] [ConnectedSpace M.carrier]
  (N : C.Neck d) (h : C.IsMatched d r)
  {κ : M.carrier → Fin 3 → ℝ} (hκ : κ ∈ coclosedForms N.isFrame)
  (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z)
  {R : M.carrier → C₇} (hR : ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ R)
  {v : (∀ a, (d a).Zero) → M.Field}
  (hv : ∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, v z x ≠ 0)
  (hvU : ∀ z, ∀ x ∈ C.seamRegion d 1,
    direction N.isFrame (v z) x = direction N.isFrame N.field x)
  {F : (∀ a, (d a).Zero) → endPiece (N.isCollar h) → C₇}
  (hF : ∀ z, ContMDiff (𝓡 3) 𝓘(ℝ, C₇) ∞ (F z))
  {D : (∀ a, (d a).Zero) → Configuration (N.isCollar h).isLocalFrameOn_endFrame}
  (hD : ∀ z, ∀ᵐ x : endPiece (N.isCollar h) ∂frameVolume (endFrame (N.isCollar h)),
    (D z).1 x = (F z x - R (x : M.carrier),
      fun i => frameDeriv (endFrame (N.isCollar h)) i (fun y => F z y - R (y : M.carrier)) x))
  {N₀ : ℝ} {j : ℝ → OpenPartialHomeomorph (endPiece (N.isCollar h)) M.carrier} {δ : ℝ → ℝ}
  {χ : ℝ → endPiece (N.isCollar h) → ℝ} {χ' ψ : ℝ → M.carrier → ℝ}
  (hdata : ∀ a, N₀ ≤ a → ⇑(j a) = Subtype.val ∧
    IsFrameIdentification (endFrame (N.isCollar h))
      (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame) (j a) ∧
    IsSharedCutoff (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)
      (j a) (δ a) (χ a) (χ' a) ∧
    IsSharedCutoff (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)
      (OpenPartialHomeomorph.ofSet (C.seamRegion d 1) (N.isCollar h).isOpen) (δ a) (ψ a) (ψ a) ∧
    (∀ y, χ' a y ^ 2 + ψ a y ^ 2 = 1) ∧
    ∀ y, (y ∈ C.seamRegion d 1 → 1 / 4 ≤ |C.seamHeight d y|) → χ' a y = 1)
  (hone : ∀ K, IsCompact K → ∀ᶠ a in atTop, ∀ x ∈ K, χ a =ᶠ[𝓝 x] fun _ => 1)
  {c : (∀ a, (d a).Zero) →
    ∀ a, Configuration ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))}
  (hc : ∀ z a, N₀ ≤ a → IsGlued (j a) (χ' a) (Manifold.FrameHodge.smoothJet
    ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) hR) (D z)
      (c z a))
  (p : ∀ a, (d a).Zero → EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
  (hp : ∀ a z, Quot.mk _ (p a z) = z)
  (hvdir : ∀ z a x, direction N.isFrame (v z) (C.pushed d a x) =
    direction (N.isFrame_piece a) (p a (z a)).1.1 x)
  (hFp : ∀ z a x (hx : C.pushed d a x ∈ endPiece (N.isCollar h)), F z ⟨C.pushed d a x, hx⟩ =
    rotatedConfiguration (d a).isFrame (N.pieceFrame a) (p a (z a)).1.1
      (fun y => ((p a (z a)).1.2 y).1) (fun y => ((p a (z a)).1.2 y).2) x)

omit [Fintype ι] [∀ a, ConnectedSpace (P a).carrier] [ConnectedSpace M.carrier] in
include hκ hκU hR hv hvU hvdir hF hFp hD hdata hone hc hp in
/-- **Separation**: monopoles near the glued configurations of two tuples on growing necks are not
gauge equivalent as monopoles of one field, unless the tuples are equal. -/
theorem eq_of_glued_tuples {u : M.Field}
    (hu : (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, u x ≠ 0)
    {J : Type*} {e : J → ∀ a, (d a).Zero} (he : Injective e) {g : J → M.carrier → ℍ[ℝ]}
    (hg : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (g i)) (hg1 : ∀ i x, normSq (g i x) = 1)
    (hgc : ∀ a i x,
      imQ (direction ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
          (v (e i)) x) =
        star (g i x) * imQ (direction
          ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u x) * g i x)
    {Q : ∀ a, J → (Configuration
        ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) ≃
      Configuration ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)))}
    (hQ : ∀ a i m, (∀ᵐ x ∂frameVolume
        (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame),
        ((Q a i m).1 x).1 = ((m.1 x).1.1 * g i x, (m.1 x).1.2 + conjugationForm
          ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u (g i) x)) ∧
      ∀ η, IsMonopole ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
          u η m ↔
        IsMonopole ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
          (v (e i)) η (Q a i m))
    (φ : ℕ → ℝ) (i i' : J)
    (k k' : ∀ m, Configuration
      ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ m))))
    (hφ : Tendsto φ atTop atTop) (hk : Tendsto (fun m => ‖k m‖) atTop (𝓝 0))
    (hk' : Tendsto (fun m => ‖k' m‖) atTop (𝓝 0))
    (hkk : ∀ m,
      IsMonopole ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ m)))
          (v (e i)) (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
            (frameTwoForm N.isFrame κ) κ (cappedProfile (φ m))) (c (e i) (φ m) + k m) ∧
      IsMonopole ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ m)))
          (v (e i')) (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
            (frameTwoForm N.isFrame κ) κ (cappedProfile (φ m))) (c (e i') (φ m) + k' m) ∧
      GaugeEquivalent
        ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ m))) u
        ((Q (φ m) i).symm (c (e i) (φ m) + k m)) ((Q (φ m) i').symm (c (e i') (φ m) + k' m))) :
    i = i' := by
  have hρ := fun a => isNeckProfile_cappedProfile a
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact E₃ M.carrier
  have : LocallyCompactSpace (endPiece (N.isCollar h)) :=
    (endPiece (N.isCollar h)).isOpen.locallyCompactSpace
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hφ.eventually (eventually_ge_atTop N₀))
  let G := {a : ℝ // N₀ ≤ a}
  let φ' : ℕ → G := fun m => ⟨φ (m + m₀), hm₀ _ (Nat.le_add_left _ _)⟩
  have hshift := tendsto_add_atTop_nat m₀
  have hG : ∀ (a : G) (i : J), IsGlueing
      ((N.isCollar h).isLocalFrameOn_stretchFrame (hρ a.1))
      (N.isCollar h).isLocalFrameOn_endFrame (v (e i))
      (fun y : endPiece (N.isCollar h) => (v (e i) (y : M.carrier) : E₃))
      (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
        (cappedProfile a.1))
      (frameTwoForm (N.isCollar h).isLocalFrameOn_endFrame fun y => κ (y : M.carrier))
      (j a.1) (δ a.1) (χ a.1) (χ' a.1) (interior {x | χ a.1 x = 1})ᶜ := fun a i => by
    obtain ⟨hj0, hid, hcut, -⟩ := hdata _ a.2
    have hUi := N.isCollar_of_direction_eq h (hvU (e i))
    refine ⟨hid, hcut, hv _, fun x _ => ?_, fun x _ k => ?_, isOpen_interior.measurableSet.compl,
      fun x _ hx => ?_⟩
    · rw [hj0]
      exact (hUi.direction_endFrame x).trans
        (congrFun (hUi.direction_stretchFrame (hρ a.1)) (x : M.carrier)).symm
    · rw [frameTwoForm_apply_succ, hj0]
      exact (N.stretchedForm_apply_eq h hκU (hρ a.1) _ k).symm
    · have hev : χ a.1 =ᶠ[𝓝 x] fun _ => (1 : ℝ) := mem_interior_iff_mem_nhds.1 (not_not.1 hx)
      refine ⟨hev.self_of_nhds, fun i => ?_⟩
      unfold frameDeriv
      rw [hev.mfderiv_eq, mfderiv_const]
      rfl
  have hl : Tendsto (Subtype.val : G → ℝ) (comap Subtype.val atTop) atTop := tendsto_comap
  refine eq_of_glued_gaugeEquivalent finrank_euclideanSpace_fin (u := fun _ : G => u) (fun _ => hu)
    (η := fun a : G => stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
      (frameTwoForm N.isFrame κ) κ (cappedProfile a.1))
    (fun a => N.contMDiff_stretchedForm_apply h hκU hκ (hρ a.1))
    (v := fun _ i => v (e i)) (g := fun _ i => g i) (fun _ i => hg i) (fun _ i => hg1 i)
    (fun a i => hgc a.1 i) (Q := fun a : G => Q a.1) (fun a i m => (hQ a.1 i m).1)
    (fun a i m => (hQ a.1 i m).2 _) hG (l := comap Subtype.val atTop)
    (fun x => (hl.eventually (hone {x} isCompact_singleton)).mono fun a ha hx =>
      hx (mem_interior_iff_mem_nhds.2 (ha x (mem_singleton x))))
    (fun K hK => (hl.eventually (hone K hK)).mono fun a ha x hx => ?_)
    (fun i => (N.isCollar_of_direction_eq h (hvU (e i))).contMDiff_endField (hv _))
    (c := fun (a : G) i => c (e i) a.1) (fun a i => hc (e i) a.1 a.2) (F := fun i => F (e i))
    (fun i => hF _) (fun a i => ?_)
    (fun i i' hii => he (N.eq_of_isConjugate_tuples h hp hvU hvdir hFp _ _ hii)) φ' i i'
    (fun m => k (m + m₀)) (fun m => k' (m + m₀))
    (tendsto_comap_iff.2 (hφ.comp hshift)) (hk.comp hshift) (hk'.comp hshift) fun m => hkk _
  · refine (hdata _ a.2).2.2.1.tsupport_subset (subset_tsupport _ ?_)
    rw [mem_support, (ha x hx).self_of_nhds]
    exact one_ne_zero
  · obtain ⟨hj0, hid, -⟩ := hdata _ a.2
    filter_upwards [ae_smoothJet_comp hid
      ((N.isCollar h).isLocalFrameOn_stretchFrame (hρ a.1)) hR, hD (e i)] with x h1 h2 hx
    rw [h1 hx, h2, hj0]
    exact (add_sub_cancel _ _).symm

variable (hr : 0 < r) (hκp : ∀ a z, κ (C.pushed d a z) = N.pieceForm a z)
  (hRU : ∀ x ∈ C.seamRegion d 1, R x = (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0))
  (hpdir : ∀ a z x, 1 < (d a).exhaustion x →
    direction (d a).isFrame (p a z).1.1 x = direction (d a).isFrame (d a).endField x)
  (hplim : ∀ a z, Tendsto (fun x => (p a z).1.2 x - (d a).reference x)
    (comap (d a).exhaustion atTop) (𝓝 0))
  (hform : ∀ a z, (d a).form (p a z).1.1 = (d a).form (d a).endField)
  (hfinite : ∀ u : M.Field, {z | SmoothEulerStructure.Homologous (𝓡 3) (v z) u}.Finite)
  (hδ : Tendsto δ atTop (𝓝 0)) (sgn : ∀ a, (d a).Zero → ℤ) (σ : ℤ)
  (hlim : ∀ u : M.Field,
    (ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier)) →
    (∀ x, u x ≠ 0) →
    (∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x) →
    ∀ (φ : ℕ → ℝ) (m : ∀ k, Configuration
      ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ k)))),
      Tendsto φ atTop atTop →
      (∀ k, IsMonopole
        ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ k))) u
        (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
          (cappedProfile (φ k))) (m k)) →
      ∃ (θ : ℕ → ℕ) (z : ∀ a, (d a).Zero) (g : ℕ → M.carrier → ℍ[ℝ])
        (q l : ∀ k, Configuration
          ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (θ k))))),
        StrictMono θ ∧ SmoothEulerStructure.Homologous (𝓡 3) (v z) u ∧
        (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (g k) ∧ (∀ x, normSq (g k x) = 1) ∧
          (∀ x, imQ (direction N.isFrame (v z) x) =
            star (g k x) * imQ (direction N.isFrame u x) * g k x) ∧
          (∀ᵐ x ∂frameVolume
            (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile (φ (θ k))) N.frame),
            ((q k).1 x).1 = (((m (θ k)).1 x).1.1 * g k x, ((m (θ k)).1 x).1.2 + conjugationForm
              ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (θ k))))
              u (g k) x)) ∧
          GaugeEquivalent
            ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (φ (θ k))))
            (v z) (q k) (l k)) ∧
        Tendsto (fun k => ‖l k - c z (φ (θ k))‖) atTop (𝓝 0))
  (hsign : ∀ z, ∀ᶠ a in atTop, monopoleSign
    ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) (v z) (c z a) =
      σ * ∏ i, sgn i (z i))

omit [∀ a, ConnectedSpace (P a).carrier] in
include hκ hκU hκp hR hRU hr hv hvU hpdir hplim hform hvdir hF hFp hD hδ hdata hone hc in
/-- **The bounds for finitely many tuples**: the glued configurations are approximate monopoles
with one bound on the inverses, and monopoles near them move into their slices. -/
theorem exists_bounds_of_tuples {J : Type*} [Finite J] (e : J → ∀ a, (d a).Zero) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧
      (∀ i, Tendsto (fun a => eLpNorm (fun y => seibergWittenAt
        ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) (v (e i))
        (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d) (frameTwoForm N.isFrame κ) κ
          (cappedProfile a)) y ((c (e i) a).1 y)) 2 (frameVolume
            (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)))
        atTop (𝓝 0)) ∧
      (∀ i, ∀ᶠ a in atTop, ∀ T : ↥(frameSobolevJets V₈
            ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))) →L[ℝ]
          Lp TripleSpace 2 (frameVolume
            (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)),
        (∀ K, T K =ᵐ[frameVolume
            (stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)]
          fun y => tripleEquiv (linearizationSymbol
            ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) (v (e i)) y
              ((c (e i) a).1 y).1.1 ((c (e i) a).1 y).1.2 (K.1 y))) →
        Function.Bijective T ∧ ∀ K, ‖K‖ ≤ c₀ * ‖T K‖) ∧
      ∀ ρ > 0, ∃ ε > 0, ∀ᶠ a in atTop, ∀ i m,
        IsMonopole ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
            (v (e i)) (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
              (frameTwoForm N.isFrame κ) κ (cappedProfile a)) m →
        ‖m - c (e i) a‖ ≤ ε → ∃ k, ‖k‖ ≤ ρ ∧
          IsInSlice ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
            (v (e i)) (c (e i) a) k ∧
          GaugeEquivalent ((N.isCollar h).isLocalFrameOn_stretchFrame
            (isNeckProfile_cappedProfile a)) (v (e i)) m (c (e i) a + k) := by
  have hflim : ∀ a z, Tendsto (p a z).1.2 (comap (d a).exhaustion atTop)
      (𝓝 (((2 * Real.sqrt r : ℝ) : ℍ[ℝ]), 0)) := fun a z => by
    refine tendsto_sub_nhds_zero_iff.1 ((hplim a z).congr' ?_)
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).comap (d a).exhaustion] with x hx
    rw [(d a).reference_eq hx, h.strength_eq a]
  have hb := fun i : J => N.exists_glued_bounds h (N.isCollar_of_direction_eq h (hvU (e i)))
    (hv (e i)) hr (hvU (e i)) hκ hκU hκp hR hRU (w := fun a => (p a (e i a)).1.1)
    (fun a => (p a (e i a)).2.1) (hvdir (e i)) (fun a => hpdir a _) (fun a => hform a _)
    (f := fun a => (p a (e i a)).1.2) (fun a => (p a (e i a)).2.2) (fun a => hflim a _)
    (hF (e i)) (hFp (e i)) (hD (e i)) hδ hdata hone (hc (e i))
  choose hres c₁ hc₁ hinv₁ hslice₁ using hb
  obtain ⟨B, hB⟩ := Finite.exists_le c₁
  refine ⟨max B 0, le_max_right _ _, hres, fun i => (hinv₁ i).mono fun a ha T hT =>
    ⟨(ha T hT).1, fun K => ((ha T hT).2 K).trans
      (mul_le_mul_of_nonneg_right ((hB i).trans (le_max_left _ _)) (norm_nonneg _))⟩,
    fun ρ hρ0 => ?_⟩
  choose ε hε hev using fun i => hslice₁ i ρ hρ0
  obtain ⟨ε₀, hε₀, hpos⟩ := ((eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (hε i))).and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨ε₀, hpos, (eventually_all.2 hev).mono fun a ha i m hm hd =>
    ha i m hm (hd.trans (hε₀ i))⟩

omit [∀ a, ConnectedSpace (P a).carrier] in
include hκ hκU hκp hR hRU hr hv hvU hpdir hplim hform hvdir hfinite hF hFp hD hδ hdata hone hc
  hp hlim hsign in
/-- **The tuples list the monopoles of long necks.** -/
theorem hasTupleLists_of_glued : N.HasTupleLists h κ v sgn σ := by
  intro u hu hu0 hud
  have hρ := fun a => isNeckProfile_cappedProfile a
  have hU := N.isCollar_of_direction_eq h hud
  set he := fun a : ℝ => (N.isCollar h).isLocalFrameOn_stretchFrame (hρ a)
  set η := fun a : ℝ => stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
    (frameTwoForm N.isFrame κ) κ (cappedProfile a)
  let J := {z : ∀ a, (d a).Zero // SmoothEulerStructure.Homologous (𝓡 3) (v z) u}
  have : Finite J := (hfinite u).to_subtype
  have hdu : ∀ a, direction (he a) u = direction N.isFrame u := fun a =>
    hU.direction_stretchFrame (hρ a)
  have hdv : ∀ a z, direction (he a) (v z) = direction N.isFrame (v z) := fun a z =>
    (N.isCollar_of_direction_eq h (hvU z)).direction_stretchFrame (hρ a)
  choose g hg hg1 hgN using fun i : J => exists_conjugating_of_homologous N.isFrame hu hu0
    (hv i.1).1 (hv i.1).2 i.2.symm
  have hgc : ∀ a (i : J) x, imQ (direction (he a) (v i.1) x) =
      star (g i x) * imQ (direction (he a) u x) * g i x := fun a i x => by
    rw [hdu, hdv, hgN]
  choose Q hQ using fun a (i : J) => exists_configurationEquiv_of_conjugation (he := he a)
    (SeibergWitten.contMDiff_direction (he a) u hu hu0)
    (fun x => dotProduct_direction_self (he a) u (hu0 x)) (hg i) (hg1 i) (hgc a i)
  obtain ⟨c₀, hc₀, hres, hinv, hslice⟩ := N.exists_bounds_of_tuples h hκ hκU hR hv hvU hF hD
    hdata hone hc p hvdir hFp hr hκp hRU hpdir hplim hform hδ (fun i : J => i.1)
  -- the constants of the embeddings
  obtain ⟨S₁, hS₁, h8⟩ := hU.exists_eLpNorm_four_le_stretchFrame (V := V₈)
    finrank_euclideanSpace_fin
  obtain ⟨S₂, -, h7⟩ := hU.exists_eLpNorm_four_le_stretchFrame (V := C₇)
    finrank_euclideanSpace_fin
  have hS : ∀ x y : ℝ, 0 ≤ y → x ≤ max S₁ S₂ →
      ENNReal.ofReal (x * y) ≤ ENNReal.ofReal (max S₁ S₂ * y) := fun x y hy hx =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx hy)
  have hS0 : 0 ≤ max S₁ S₂ := hS₁.trans (le_max_left _ _)
  obtain ⟨ε, hε, hnear⟩ := exists_injective_and_monopoleSign_eq_of_near (I := 𝓡 3)
    (M := M.carrier) finrank_euclideanSpace_fin hc₀ hS0
  have hmain := eventually_exists_moduliList_of_seq (α := ℝ) (ι := J) (l := atTop) (he := he)
    (u := fun _ => u) (v := fun _ i => v i.1) (η := η) (Q := Q) (c := fun a i => c i.1 a)
    finrank_euclideanSpace_fin (fun _ i => hv i.1)
    (fun a => by
      have := isLocallyFiniteMeasure_frameVolume (he a)
      refine (hκ.1.continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).ae_eq (ae_of_all _ fun x => funext fun k => ?_)
      exact (N.stretchedForm_apply_eq h hκU (hρ a) x k).symm)
    (fun a => N.isWeaklyClosed_stretchedForm h hκU hκ (hρ a))
    (fun a i m => (hQ a i m).2 _)
    (fun a i m m' => gaugeEquivalent_iff_of_conjugation ⟨hu, hu0⟩ (hv i.1) (hg1 i) (hgc a i)
      (hQ a i m).1 (hQ a i m').1)
    (c₀ := c₀) hc₀ hS0
    (fun a K => (h8 _ (hρ a) K).trans (hS _ _ (norm_nonneg _) (le_max_left _ _)))
    (fun a i => ⟨continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (c i.1 a).1),
      (h7 _ (hρ a) _).trans_lt ENNReal.ofReal_lt_top⟩)
    hinv hres
    (fun φ m hφ hm => by
      obtain ⟨θ, z, g', q, l, hθ, hz, hk, hlt⟩ := hlim u hu hu0 hud φ m hφ hm
      refine ⟨θ, ⟨z, hz⟩, l, hθ, fun k => ?_, hlt⟩
      obtain ⟨hg', hg1', hgc', hq, hgl⟩ := hk k
      exact (gaugeEquivalent_of_conjugations (hv z) (hg ⟨z, hz⟩) (hg1 _) (hgc _ ⟨z, hz⟩) hg' hg1'
        (fun x => by rw [hdu, hdv, hgc']) (hQ _ ⟨z, hz⟩ _).1 hq).trans
          finrank_euclideanSpace_fin hgl)
    hslice
    (fun φ i i' k k' hφ hk hk' hkk => N.eq_of_glued_tuples h hκ hκU hR hv hvU hF hD hdata hone hc
      p hp hvdir hFp ⟨hu, hu0⟩ Subtype.val_injective hg hg1 hgc hQ φ i i' k k' hφ hk hk' hkk)
    hε
  filter_upwards [hmain, eventually_all.2 hinv, eventually_all.2 fun i : J => hsign i.1]
    with a ⟨q, hq, huniq⟩ hT hs
  refine ⟨q, fun i => ⟨(hq i).2.1, ?_⟩, huniq⟩
  obtain ⟨hinjv, hsv⟩ := hnear _ (he a) (v i.1) (hv i.1)
    (fun K => (h7 _ (hρ a) K).trans (hS _ _ (norm_nonneg _) (le_max_right _ _)))
    (fun K => (h8 _ (hρ a) K).trans (hS _ _ (norm_nonneg _) (le_max_left _ _)))
    (c i.1 a) (Q a i (q i)) (hT i) (hq i).1
  obtain ⟨hiff, hsu⟩ := injective_iff_and_monopoleSign_eq_of_conjugation
    finrank_euclideanSpace_fin ⟨hu, hu0⟩ (hv i.1) (hg i) (hg1 i) (hgc a i) (hQ a i (q i)).1
  exact ⟨hiff.2 hinjv, hsu.symm.trans (hsv.trans (hs i))⟩

end SeibergWitten.TorsionSide.TorusCut.Neck

end
