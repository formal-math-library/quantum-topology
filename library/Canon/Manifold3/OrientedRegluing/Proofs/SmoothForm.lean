import Canon.Lemmas.FurtherTheory.OrientedRegluing.CutSurgery
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Surface.PlaneChartsDomain
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# An oriented regluing along a smooth surface is a smooth surgery

The two pieces of an oriented regluing are embedded smoothly off the surface only.  When the
surface is smooth and the gluing map is a diffeomorphism, the embeddings can be changed near the
surface so that they fit together smoothly across it: the reglued manifold, with the smooth
structure that it has, is the result of smooth surgery.

## Main results

* `FurtherTheory.exists_isLocalDiffeomorphAt_eq`: an open embedding of 3-manifolds is made smooth
  without change on a closed set where it is smooth already.
* `FurtherTheory.exists_isCutSurgery_of_isOrientedRegluing`: an oriented regluing of the two sides
  of a smooth surface by a diffeomorphism is surgery along the surface.
* `FurtherTheory.isOrientedRegluing_iff_isCutSurgery`: the two notions agree there.
-/

open Set Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

open Classical in
/-- Smoothing relative to a closed set: a continuous injective map `F` of an open set `W` of a
smooth 3-manifold into another, which is a local diffeomorphism at the points of `W` in a closed
set `C`, agrees there with a smooth open embedding of `W` with the same image. -/
theorem exists_isLocalDiffeomorphAt_eq [T2Space M] [SecondCountableTopology M] {W C : Set M}
    (hW : IsOpen W) (hC : IsClosed C) {F : M → N} (hF : ContinuousOn F W) (hi : InjOn F W)
    (hr : ∀ x ∈ W, x ∈ C → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x) :
    ∃ G : M → N, (∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) ∧ InjOn G W ∧
      G '' W = F '' W ∧ ∀ x ∈ W, x ∈ C → G x = F x := by
  have hopen : ∀ U ⊆ W, IsOpen U → IsOpen (F '' U) := fun U hUW hU =>
    Brouwer.isOpen_image_of_injOn_of_charts (E := EuclideanSpace ℝ (Fin 3))
      (F := EuclideanSpace ℝ (Fin 3)) rfl (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩)
      (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩) hU (hF.mono hUW) (hi.mono hUW)
  let W' : Opens M := ⟨W, hW⟩
  let V : Opens N := ⟨F '' W, hopen W Subset.rfl hW⟩
  let b : W' ≃ V := (Equiv.Set.imageOfInjOn F W hi)
  have hb : ∀ x : W', (b x : N) = F x := fun _ => rfl
  have hbc : Continuous b := (continuousOn_iff_continuous_domRestrict.1 hF).subtype_mk _
  have hbo : IsOpenMap b := fun U hU => by
    refine isOpen_induced_iff.2 ⟨F '' (Subtype.val '' U), hopen _ ?_ ?_, ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact x.2
    · exact hW.isOpenMap_subtype_val U hU
    · ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩
        exact ⟨x, hx, Subtype.ext hxy⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
  let e : W' ≃ₜ V := b.toHomeomorphOfContinuousOpen hbc hbo
  have hval : ∀ x : W', IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (Subtype.val : W' → M) x :=
    Manifold.isLocalDiffeomorph_subtype_val W'
  have hval' : ∀ y : V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (Subtype.val : V → N) y :=
    Manifold.isLocalDiffeomorph_subtype_val V
  obtain ⟨Φ, hΦ⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn e
    (hC.preimage continuous_subtype_val) fun x hx =>
      IsLocalDiffeomorphAt.of_comp_left (I₁ := 𝓡 3) (I₂ := 𝓡 3) (I₃ := 𝓡 3)
        e.continuous.continuousAt (hval' (e x))
        (IsLocalDiffeomorphAt.comp (𝓡 3) N (hval x) (g := F) (hr x x.2 hx))
  refine ⟨fun x => if h : x ∈ W then Φ ⟨x, h⟩ else F x, fun x hx => ?_, fun x hx y hy h => ?_, ?_,
    fun x hx hxC => ?_⟩
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hval ⟨x, hx⟩)
      (IsLocalDiffeomorphAt.comp (𝓡 3) N (Φ.isLocalDiffeomorph ⟨x, hx⟩) (hval' _))
      (Eventually.of_forall fun u => dif_pos u.2)
  · simp only [dif_pos hx, dif_pos hy] at h
    exact congrArg Subtype.val (Φ.injective (Subtype.ext h))
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [dif_pos hx]
      exact (Φ ⟨x, hx⟩).2
    · intro hy
      obtain ⟨x, hx⟩ := Φ.surjective ⟨y, hy⟩
      exact ⟨x, x.2, (dif_pos (show (x : M) ∈ W from x.2)).trans (congrArg Subtype.val hx)⟩
  · simp only [dif_pos hx]
    exact congrArg Subtype.val (hΦ (show (⟨x, hx⟩ : W') ∈ Subtype.val ⁻¹' C from hxC))

variable {E : Type*} [TopologicalSpace E] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) E]
  [IsManifold (𝓡 2) ∞ E]

open Classical in
/-- **Every oriented regluing along a smooth surface is a smooth surgery.**  Let `E` be a closed
surface with bicollar `c` which separates the compact manifold `M` into the closed pieces `H₁`,
with the negative levels, and `H₂`, with the positive ones.  If `N` is reglued from the two pieces
by the diffeomorphism `f` of `E`, then `N`, with the smooth structure that it has, is the result of
surgery along `E` by `f`, and its orientation is that of `M` off the cut. -/
theorem exists_isCutSurgery_of_isOrientedRegluing [CompactSpace E] [CompactSpace M] [T2Space M]
    {c : E × ℝ → M} (hc : Manifold.IsBicollar (𝓡 3) (𝓡 2) c) (f : Diffeomorph (𝓡 2) (𝓡 2) E E ∞)
    {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {H₁ H₂ : Set M}
    {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} (h : Manifold3.IsOrientedRegluing oM H₁ H₂ ψ oN)
    (hE : H₁ ∩ H₂ = c '' ((univ : Set E) ×ˢ {0}))
    (hneg : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 0, c (x, t) ∈ H₁)
    (hpos : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, c (x, t) ∈ H₂)
    (hψ : ∀ (x : ↥(H₁ ∩ H₂)) (y : E), (x : M) = c (y, 0) → (ψ x : M) = c (f y, 0)) :
    ∃ (ι : M → N) (φ : E × ℝ → N), Manifold.IsCutSurgery (𝓡 3) (𝓡 2) c f ι φ ∧
      ∀ y ∉ c '' ((univ : Set E) ×ˢ {0}), oM.PreservesAt oN ι y := by
  obtain ⟨⟨h₁, h₂, hu, -⟩, -, j₁, j₂, e₁, e₂, hju, hji, hg, hr, hl⟩ := h
  have hint : (𝓡 2).interior E = univ := ModelWithCorners.interior_eq_univ
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  set D : Set (E × ℝ) := (univ : Set E) ×ˢ Ioo (-1 : ℝ) 1 with hD
  have hDo : IsOpen D := isOpen_univ.prod isOpen_Ioo
  have hcD : ∀ p ∈ D, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c p := fun p hp => by
    have h := hc.2.2.2
    rw [hint] at h
    exact h ⟨p, hp⟩
  have hci : InjOn c D := (injOn_iff_injective.2 hc.2.2.1.injective).mono
    (prod_mono_right Ioo_subset_Icc_self)
  have hnhds : ∀ p ∈ D, map c (𝓝 p) = 𝓝 (c p) := fun p hp => by
    obtain ⟨Φ, hΦ, he⟩ := hcD p hp
    rw [Filter.map_congr (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ)), he hΦ]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ
  have hmem0 : ∀ x : E, (x, (0 : ℝ)) ∈ D := fun x => ⟨trivial, by norm_num⟩
  have hinj₁ := injOn_iff_injective.2 e₁.injective
  have hinj₂ := injOn_iff_injective.2 e₂.injective
  set Y := c '' ((univ : Set E) ×ˢ {(0 : ℝ)}) with hY
  have hmemY : ∀ x, c (x, 0) ∈ Y := fun x => ⟨(x, 0), ⟨trivial, rfl⟩, rfl⟩
  have honY : ∀ {p}, p ∈ D → c p ∈ Y → p.2 = 0 := by
    rintro p hp ⟨⟨z, u⟩, ⟨-, rfl : u = 0⟩, e⟩
    exact (congrArg Prod.snd (hci (hmem0 z) hp e)).symm
  have hiff₁ : ∀ {p}, p ∈ D → (c p ∈ H₁ ↔ p.2 ≤ 0) := fun {p} hp => by
    refine ⟨fun h => le_of_not_gt fun ht => ?_, fun ht => hneg p.1 p.2 ⟨hp.2.1.le, ht⟩⟩
    exact ht.ne' (honY hp (hE ▸ ⟨h, hpos p.1 p.2 ⟨ht.le, hp.2.2.le⟩⟩))
  have hiff₂ : ∀ {p}, p ∈ D → (c p ∈ H₂ ↔ 0 ≤ p.2) := fun {p} hp => by
    refine ⟨fun h => le_of_not_gt fun ht => ?_, fun ht => hpos p.1 p.2 ⟨ht, hp.2.2.le⟩⟩
    exact ht.ne (honY hp (hE ▸ ⟨hneg p.1 p.2 ⟨hp.2.1.le, ht.le⟩, h⟩))
  -- the image of the bicollar, and the twists of it by self-maps of the surface
  set W := c '' D with hWdef
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    rw [← hnhds p hp]
    exact mem_map.2 (mem_of_superset (hDo.mem_nhds hp) (subset_preimage_image c D))
  have hYW : Y ⊆ W := image_mono (prod_mono_right (singleton_subset_iff.2 (by norm_num)))
  let θ (g : E → E) : M → M := fun y => if h : y ∈ W then c (g h.choose.1, h.choose.2) else y
  have hθ : ∀ g, ∀ p ∈ D, θ g (c p) = c (g p.1, p.2) := fun g p hp => by
    have h : c p ∈ W := ⟨p, hp, rfl⟩
    have e : h.choose = p := hci h.choose_spec.1 hp h.choose_spec.2
    simp only [θ, dif_pos h, e]
  have hθd : ∀ (g : Diffeomorph (𝓡 2) (𝓡 2) E E ∞), ∀ p ∈ D,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (θ g) (c p) := fun g p hp =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hcD p hp)
      (IsLocalDiffeomorphAt.comp (𝓡 3) M
        ((g.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph p)
        (hcD (g p.1, p.2) ⟨trivial, hp.2⟩)) (eventually_of_mem (hDo.mem_nhds hp) (hθ g))
  -- the two embeddings glued over the image of the bicollar
  let F : M → N := fun y => if y ∈ H₁ then j₁ y else j₂ (θ f y)
  have hF₁ : ∀ y ∈ H₁, F y = j₁ y := fun y hy => if_pos hy
  have hF₂ : ∀ y ∈ W, y ∈ H₂ → F y = j₂ (θ f y) := by
    rintro _ ⟨p, hp, rfl⟩ h
    by_cases h' : c p ∈ H₁
    · obtain ⟨x, t⟩ := p
      obtain rfl : t = 0 := le_antisymm ((hiff₁ hp).1 h') ((hiff₂ hp).1 h)
      rw [hF₁ _ h', hθ f _ hp, ← hψ ⟨c (x, 0), h', h⟩ x rfl]
      exact hg ⟨c (x, 0), h', h⟩
    · exact if_neg h'
  have hθ₂ : ∀ (g : E → E) {y}, y ∈ W → y ∈ H₂ → θ g y ∈ H₂ := by
    rintro g _ ⟨p, hp, rfl⟩ h
    rw [hθ g p hp]
    exact (hiff₂ (p := (g p.1, p.2)) ⟨trivial, hp.2⟩).2 ((hiff₂ hp).1 h)
  have hFc : ContinuousOn F W := fun y hy => by
    have hsub : W ⊆ (W ∩ H₁) ∪ (W ∩ H₂) := fun z hz =>
      (hu ▸ mem_univ z : z ∈ H₁ ∪ H₂).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
    refine (ContinuousWithinAt.union ?_ ?_).mono hsub
    · by_cases hy₁ : y ∈ H₁
      · exact ((continuousOn_iff_continuous_domRestrict.2 e₁.continuous y hy₁).mono
          inter_subset_right).congr (fun z hz => hF₁ z hz.2) (hF₁ y hy₁)
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hy₁ (h₁.closure_subset_iff.2 inter_subset_right h)
    · by_cases hy₂ : y ∈ H₂
      · obtain ⟨p, hp, rfl⟩ := hy
        exact ((continuousOn_iff_continuous_domRestrict.2 e₂.continuous _
          (hθ₂ f ⟨p, hp, rfl⟩ hy₂)).comp
          (hθd f p hp).contMDiffAt.continuousAt.continuousWithinAt
          fun z hz => hθ₂ f hz.1 hz.2).congr (fun z hz => hF₂ z hz.1 hz.2)
          (hF₂ _ ⟨p, hp, rfl⟩ hy₂)
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hy₂ (h₂.closure_subset_iff.2 inter_subset_right h)
  have hθ₁ : ∀ (g : E → E) {y}, y ∈ W → (θ g y ∈ H₁ ↔ y ∈ H₁) := by
    rintro g _ ⟨p, hp, rfl⟩
    rw [hθ g p hp, hiff₁ hp]
    exact hiff₁ (p := (g p.1, p.2)) ⟨trivial, hp.2⟩
  have hθW : ∀ (g : E → E) {y}, y ∈ W → θ g y ∈ W := by
    rintro g _ ⟨p, hp, rfl⟩
    rw [hθ g p hp]
    exact ⟨(g p.1, p.2), ⟨trivial, hp.2⟩, rfl⟩
  have hθi : InjOn (θ f) W := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [hθ f p hp, hθ f q hq] at h
    have h' := hci (show (f p.1, p.2) ∈ D from ⟨trivial, hp.2⟩)
      (show (f q.1, q.2) ∈ D from ⟨trivial, hq.2⟩) h
    rw [show p = q from Prod.ext (f.injective (Prod.mk.inj h').1) (Prod.mk.inj h').2]
  have hmix : ∀ a ∈ H₁, ∀ b ∈ H₂, j₁ a = j₂ b → a ∈ H₂ ∧ b ∈ H₁ := fun a ha b hb hab => by
    obtain ⟨w, hw, hwa⟩ : j₁ a ∈ j₁ '' (H₁ ∩ H₂) := hji ▸ ⟨⟨a, ha, rfl⟩, b, hb, hab.symm⟩
    obtain rfl : w = a := hinj₁ hw.1 ha hwa
    have hb' : b = ψ ⟨w, hw⟩ := hinj₂ hb (ψ ⟨w, hw⟩).2.2 (hab.symm.trans (hg ⟨w, hw⟩))
    exact ⟨hw.2, hb' ▸ (ψ ⟨w, hw⟩).2.1⟩
  have hFi : InjOn F W := fun y hy z hz h => by
    by_cases hy₁ : y ∈ H₁ <;> by_cases hz₁ : z ∈ H₁
    · exact hinj₁ hy₁ hz₁ (by rwa [hF₁ y hy₁, hF₁ z hz₁] at h)
    · have hz₂ : z ∈ H₂ := (hu ▸ mem_univ z : z ∈ H₁ ∪ H₂).resolve_left hz₁
      rw [hF₁ y hy₁, hF₂ z hz hz₂] at h
      exact absurd ((hθ₁ f hz).1 (hmix y hy₁ _ (hθ₂ f hz hz₂) h).2) hz₁
    · have hy₂ : y ∈ H₂ := (hu ▸ mem_univ y : y ∈ H₁ ∪ H₂).resolve_left hy₁
      rw [hF₁ z hz₁, hF₂ y hy hy₂] at h
      exact absurd ((hθ₁ f hy).1 (hmix z hz₁ _ (hθ₂ f hy hy₂) h.symm).2) hy₁
    · have hy₂ : y ∈ H₂ := (hu ▸ mem_univ y : y ∈ H₁ ∪ H₂).resolve_left hy₁
      have hz₂ : z ∈ H₂ := (hu ▸ mem_univ z : z ∈ H₁ ∪ H₂).resolve_left hz₁
      rw [hF₂ y hy hy₂, hF₂ z hz hz₂] at h
      exact hθi hy hz (hinj₂ (hθ₂ f hy hy₂) (hθ₂ f hz hz₂) h)
  -- the embeddings are local diffeomorphisms off the surface
  have hloc : ∀ (A : Set M) (j : M → N), (∀ x ∈ interior A, ContMDiffAt (𝓡 3) (𝓡 3) ∞ j x ∧
      oM.PreservesAt oN j x) → ∀ x ∈ interior A, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j x :=
    fun A j hj x hx => by
      obtain ⟨L, hL, -⟩ := (hj x hx).2
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (eventually_of_mem (isOpen_interior.mem_nhds hx) fun y hy => (hj y hy).1) ?_
      rw [show (mfderiv (𝓡 3) (𝓡 3) j x : _ → _) = L from funext fun v => (hL v).symm]
      exact L.bijective
  have hin₁ : ∀ p ∈ D, p.2 < 0 → c p ∈ interior H₁ := fun p hp h => by
    rw [mem_interior_iff_mem_nhds, ← hnhds p hp, mem_map]
    filter_upwards [hDo.mem_nhds hp, (isOpen_Iio.preimage continuous_snd).mem_nhds h] with q hq hq'
    exact (hiff₁ hq).2 (le_of_lt hq')
  have hin₂ : ∀ p ∈ D, 0 < p.2 → c p ∈ interior H₂ := fun p hp h => by
    rw [mem_interior_iff_mem_nhds, ← hnhds p hp, mem_map]
    filter_upwards [hDo.mem_nhds hp, (isOpen_Ioi.preimage continuous_snd).mem_nhds h] with q hq hq'
    exact (hiff₂ hq).2 (le_of_lt hq')
  -- smoothing over the middle of the bicollar
  set C := (c '' ((univ : Set E) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)))ᶜ with hC
  have hCc : IsClosed C := by
    refine isClosed_compl_iff.2 (isOpen_iff_mem_nhds.2 ?_)
    rintro _ ⟨p, hp, rfl⟩
    have hpD : p ∈ D := ⟨trivial, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
    rw [← hnhds p hpD, mem_map]
    exact mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp) (subset_preimage_image c _)
  have hCD : ∀ p ∈ D, c p ∈ C → p.2 ≠ 0 := fun p hp h h0 =>
    h ⟨p, ⟨trivial, by rw [h0]; norm_num⟩, rfl⟩
  obtain ⟨G, hGd, hGi, hGW, hGC⟩ := exists_isLocalDiffeomorphAt_eq hW hCc hFc hFi <| by
    rintro _ ⟨p, hp, rfl⟩ hpC
    rcases (hCD p hp hpC).lt_or_gt with h | h
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hloc H₁ j₁ hl _ (hin₁ p hp h))
        (eventually_of_mem (mem_interior_iff_mem_nhds.1 (hin₁ p hp h)) fun z hz => (hF₁ z hz).symm)
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓡 3) N (hθd f p hp) (hloc H₂ j₂ hr _ ?_))
        (eventually_of_mem (inter_mem (hW.mem_nhds ⟨p, hp, rfl⟩)
          (mem_interior_iff_mem_nhds.1 (hin₂ p hp h))) fun z hz => (hF₂ z hz.1 hz.2).symm)
      rw [hθ f p hp]
      exact hin₂ (f p.1, p.2) ⟨trivial, hp.2⟩ h
  let ι : M → N := fun y => if y ∈ W then if y ∈ H₁ then G y else G (θ f.symm y)
    else if y ∈ H₁ then j₁ y else j₂ y
  have hι₁ : ∀ p ∈ D, p.2 ≤ 0 → ι (c p) = G (c p) := fun p hp h =>
    (if_pos ⟨p, hp, rfl⟩).trans (if_pos ((hiff₁ hp).2 h))
  have hι₂ : ∀ p ∈ D, 0 < p.2 → ι (c p) = G (c (f.symm p.1, p.2)) := fun p hp h => by
    rw [← hθ f.symm p hp]
    exact (if_pos ⟨p, hp, rfl⟩).trans (if_neg fun h' => h.not_ge ((hiff₁ hp).1 h'))
  have hι₃ : ∀ y ∉ W, y ∈ H₁ → ι y = j₁ y := fun y hy h => (if_neg hy).trans (if_pos h)
  have hι₄ : ∀ y ∉ W, y ∉ H₁ → ι y = j₂ y := fun y hy h => (if_neg hy).trans (if_neg h)
  -- away from the middle of the bicollar the inclusion is one of the two embeddings
  set B := c '' ((univ : Set E) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) with hB
  have hBc : IsClosed B := hc.isClosed_image (isClosed_univ.prod isClosed_Icc)
    (prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hYB : Y ⊆ B := image_mono (prod_mono_right (singleton_subset_iff.2 (by norm_num)))
  have hBW : B ⊆ W := image_mono (prod_mono_right fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hBC : ∀ p ∈ D, c p ∉ B → c p ∈ C := fun p hp h h' =>
    h (image_mono (prod_mono_right Ioo_subset_Icc_self) h')
  have hfar₁ : ∀ y ∈ H₁, y ∉ B → y ∈ interior H₁ ∧ j₁ =ᶠ[𝓝 y] ι := fun y hy hyB => by
    have hn : (B ∪ H₂)ᶜ ∈ 𝓝 y := (hBc.union h₂).isOpen_compl.mem_nhds fun h =>
      h.elim hyB fun h => hyB (hYB (hE ▸ ⟨hy, h⟩))
    have hsub : ∀ z ∈ (B ∪ H₂)ᶜ, z ∈ H₁ := fun z hz =>
      (hu ▸ mem_univ z : z ∈ H₁ ∪ H₂).resolve_right fun h => hz (Or.inr h)
    refine ⟨mem_interior_iff_mem_nhds.2 (mem_of_superset hn hsub), eventually_of_mem hn ?_⟩
    intro z hz
    by_cases hzW : z ∈ W
    · obtain ⟨p, hp, rfl⟩ := hzW
      have hz₁ := hsub _ hz
      rw [hι₁ p hp ((hiff₁ hp).1 hz₁), hGC _ ⟨p, hp, rfl⟩ (hBC p hp fun h => hz (Or.inl h)),
        hF₁ _ hz₁]
    · exact (hι₃ z hzW (hsub z hz)).symm
  have hfar₂ : ∀ y ∈ H₂, y ∉ B → y ∈ interior H₂ ∧ j₂ =ᶠ[𝓝 y] ι := fun y hy hyB => by
    have hn : (B ∪ H₁)ᶜ ∈ 𝓝 y := (hBc.union h₁).isOpen_compl.mem_nhds fun h =>
      h.elim hyB fun h => hyB (hYB (hE ▸ ⟨h, hy⟩))
    have hsub : ∀ z ∈ (B ∪ H₁)ᶜ, z ∈ H₂ := fun z hz =>
      (hu ▸ mem_univ z : z ∈ H₁ ∪ H₂).resolve_left fun h => hz (Or.inr h)
    refine ⟨mem_interior_iff_mem_nhds.2 (mem_of_superset hn hsub), eventually_of_mem hn ?_⟩
    intro z hz
    have hz₁ : z ∉ H₁ := fun h => hz (Or.inr h)
    by_cases hzW : z ∈ W
    · obtain ⟨⟨x, t⟩, hp, rfl⟩ := hzW
      have ht : 0 < t := lt_of_not_ge fun h => hz₁ ((hiff₁ hp).2 h)
      have hq : (f.symm x, t) ∈ D := ⟨trivial, hp.2⟩
      have hqB : c (f.symm x, t) ∉ B := by
        rintro ⟨⟨x', t'⟩, h, e⟩
        obtain rfl : t' = t := (Prod.mk.inj (hci (show (x', t') ∈ D from
          ⟨trivial, by linarith [h.2.1], by linarith [h.2.2]⟩) hq e)).2
        exact hz (Or.inl ⟨(x, t'), ⟨trivial, h.2⟩, rfl⟩)
      rw [hι₂ _ hp ht, hGC _ ⟨_, hq, rfl⟩ (hBC _ hq hqB), hF₂ _ ⟨_, hq, rfl⟩ ((hiff₂ hq).2 ht.le),
        hθ f _ hq, f.apply_symm_apply]
    · exact (hι₄ z hzW hz₁).symm
  have hιW : ∀ y ∉ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι y := fun y hy => by
    rcases (hu ▸ mem_univ y : y ∈ H₁ ∪ H₂) with h | h
    · obtain ⟨hy', he⟩ := hfar₁ y h fun h => hy (hBW h)
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hloc H₁ j₁ hl y hy') he
    · obtain ⟨hy', he⟩ := hfar₂ y h fun h => hy (hBW h)
      exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hloc H₂ j₂ hr y hy') he
  have hφ : ∀ p ∈ D, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (fun p => G (c p)) p :=
    fun p hp => IsLocalDiffeomorphAt.comp (𝓡 3) N (hcD p hp) (hGd _ ⟨p, hp, rfl⟩)
  have hφ' : ∀ p ∈ D, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      (fun p => G (c (f.symm p.1, p.2))) p := fun p hp =>
    IsLocalDiffeomorphAt.comp (𝓡 3) N
      ((f.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph p)
      (hφ (f.symm p.1, p.2) ⟨trivial, hp.2⟩)
  have hιD : ∀ p ∈ D, p.2 ≠ 0 ∨ p.1 ∉ Manifold.movedSupport f →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι (c p) := fun p hp h => by
    rcases lt_trichotomy p.2 0 with ht | ht | ht
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hcD p hp) (hφ p hp) ?_
      filter_upwards [hDo.mem_nhds hp, (isOpen_Iio.preimage continuous_snd).mem_nhds ht]
        with q hq hq'
      exact hι₁ q hq (le_of_lt hq')
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hcD p hp) (hφ p hp) ?_
      filter_upwards [hDo.mem_nhds hp, ((Manifold.isClosed_movedSupport f).isOpen_compl.preimage
        continuous_fst).mem_nhds (h.resolve_left (not_not_intro ht))] with q hq hq'
      have hfix : f q.1 = q.1 := by
        by_contra h'
        exact hq' (subset_closure h')
      rcases le_or_gt q.2 0 with hq0 | hq0
      · exact hι₁ q hq hq0
      · rw [hι₂ q hq hq0]
        congr 3
        rw [← hfix, f.symm_apply_apply, hfix]
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hcD p hp) (hφ' p hp) ?_
      filter_upwards [hDo.mem_nhds hp, (isOpen_Ioi.preimage continuous_snd).mem_nhds ht]
        with q hq hq'
      exact hι₂ q hq hq'
  -- the inclusion is injective, and its values over the bicollar are those of the collar map
  have hout : ∀ y ∉ W, ι y ∉ F '' W := by
    rintro y hy ⟨z, hz, h⟩
    by_cases hy₁ : y ∈ H₁ <;> by_cases hz₁ : z ∈ H₁
    · rw [hι₃ y hy hy₁, hF₁ z hz₁] at h
      exact hy (hinj₁ hz₁ hy₁ h ▸ hz)
    · have hz₂ : z ∈ H₂ := (hu ▸ mem_univ z : z ∈ H₁ ∪ H₂).resolve_left hz₁
      rw [hι₃ y hy hy₁, hF₂ z hz hz₂] at h
      exact hy (hYW (hE ▸ ⟨hy₁, (hmix y hy₁ _ (hθ₂ f hz hz₂) h.symm).1⟩))
    · have hy₂ : y ∈ H₂ := (hu ▸ mem_univ y : y ∈ H₁ ∪ H₂).resolve_left hy₁
      rw [hι₄ y hy hy₁, hF₁ z hz₁] at h
      exact hy₁ (hmix z hz₁ y hy₂ h).2
    · have hy₂ : y ∈ H₂ := (hu ▸ mem_univ y : y ∈ H₁ ∪ H₂).resolve_left hy₁
      have hz₂ : z ∈ H₂ := (hu ▸ mem_univ z : z ∈ H₁ ∪ H₂).resolve_left hz₁
      rw [hι₄ y hy hy₁, hF₂ z hz hz₂] at h
      exact hy (hinj₂ (hθ₂ f hz hz₂) hy₂ h ▸ hθW f hz)
  have hφi : InjOn (fun p => G (c p)) D := fun p hp q hq h =>
    hci hp hq (hGi ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ h)
  let σ : E × ℝ → E × ℝ := fun p => if p.2 ≤ 0 then p else (f.symm p.1, p.2)
  have hσ₂ : ∀ p, (σ p).2 = p.2 := fun p => by
    simp only [σ]
    split_ifs <;> rfl
  have hσD : ∀ p ∈ D, σ p ∈ D := fun p hp => ⟨trivial, (hσ₂ p).symm ▸ hp.2⟩
  have hσ : ∀ p ∈ D, ι (c p) = G (c (σ p)) := fun p hp => by
    by_cases h : p.2 ≤ 0
    · rw [hι₁ p hp h, show σ p = p from if_pos h]
    · rw [hι₂ p hp (not_le.1 h), show σ p = (f.symm p.1, p.2) from if_neg h]
  have hσi : Injective σ := fun p q h => by
    have h₂ : p.2 = q.2 := by rw [← hσ₂ p, h, hσ₂ q]
    by_cases hp : p.2 ≤ 0
    · rwa [show σ p = p from if_pos hp, show σ q = q from if_pos (h₂ ▸ hp)] at h
    · rw [show σ p = (f.symm p.1, p.2) from if_neg hp,
        show σ q = (f.symm q.1, q.2) from if_neg (h₂ ▸ hp)] at h
      exact Prod.ext (f.symm.injective (Prod.mk.inj h).1) h₂
  have hιi : Injective ι := fun y z h => by
    by_cases hy : y ∈ W <;> by_cases hz : z ∈ W
    · obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨q, hq, rfl⟩ := hz
      rw [hσ p hp, hσ q hq] at h
      rw [hσi (hφi (hσD p hp) (hσD q hq) h)]
    · obtain ⟨p, hp, rfl⟩ := hy
      exact absurd (hGW ▸ ⟨c (σ p), ⟨_, hσD p hp, rfl⟩, (hσ p hp).symm.trans h⟩) (hout z hz)
    · obtain ⟨q, hq, rfl⟩ := hz
      exact absurd (hGW ▸ ⟨c (σ q), ⟨_, hσD q hq, rfl⟩, (hσ q hq).symm.trans h.symm⟩) (hout y hy)
    · by_cases hy₁ : y ∈ H₁ <;> by_cases hz₁ : z ∈ H₁
      · exact hinj₁ hy₁ hz₁ (by rwa [hι₃ y hy hy₁, hι₃ z hz hz₁] at h)
      · have hz₂ : z ∈ H₂ := (hu ▸ mem_univ z : z ∈ H₁ ∪ H₂).resolve_left hz₁
        rw [hι₃ y hy hy₁, hι₄ z hz hz₁] at h
        exact absurd (hmix y hy₁ z hz₂ h).2 hz₁
      · have hy₂ : y ∈ H₂ := (hu ▸ mem_univ y : y ∈ H₁ ∪ H₂).resolve_left hy₁
        rw [hι₄ y hy hy₁, hι₃ z hz hz₁] at h
        exact absurd (hmix z hz₁ y hy₂ h.symm).2 hy₁
      · have hy₂ : y ∈ H₂ := (hu ▸ mem_univ y : y ∈ H₁ ∪ H₂).resolve_left hy₁
        have hz₂ : z ∈ H₂ := (hu ▸ mem_univ z : z ∈ H₁ ∪ H₂).resolve_left hz₁
        exact hinj₂ hy₂ hz₂ (by rwa [hι₄ y hy hy₁, hι₄ z hz hz₁] at h)
  have hD' : (𝓡 2).interior E ×ˢ Ioo (-1 : ℝ) 1 = D := by rw [hint]
  have hK : ∀ p ∈ D, c p ∈ c '' (Manifold.movedSupport f ×ˢ {(0 : ℝ)}) →
      p.1 ∈ Manifold.movedSupport f ∧ p.2 = 0 := by
    rintro p hp ⟨⟨x, t⟩, ⟨hx, rfl : t = 0⟩, e⟩
    exact hci (hmem0 x) hp e ▸ ⟨hx, rfl⟩
  refine ⟨ι, fun p => G (c p), ⟨hc, ?_, ?_, hιi.injOn, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  · rintro ⟨y, hy⟩
    by_cases hyW : y ∈ W
    · obtain ⟨p, hp, rfl⟩ := hyW
      refine hιD p hp (Classical.or_iff_not_imp_left.2 fun h0 hx => hy ⟨p, ⟨hx, not_not.1 h0⟩, rfl⟩)
    · exact hιW y hyW
  · rw [hD']
    exact fun p => hφ p p.2
  · rw [hD']
    exact hφi
  · exact fun x _ t ht => (hι₁ (x, t) ⟨trivial, ht.1, ht.2.trans one_pos⟩ ht.2.le).symm
  · exact fun x _ _ => (hι₁ (x, 0) (hmem0 x) le_rfl).symm
  · intro x _ t ht
    have := hι₂ (f x, t) ⟨trivial, by linarith [ht.1], ht.2⟩ ht.1
    rw [f.symm_apply_apply] at this
    exact this.symm
  · refine ⟨disjoint_left.2 ?_, codisjoint_iff_le_sup.2 fun m _ => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩ ⟨⟨x, t⟩, ⟨hx, rfl : t = 0⟩, e⟩
      refine hy ⟨(x, 0), ⟨hx, rfl⟩, hιi ?_⟩
      rw [hι₁ _ (hmem0 x) le_rfl]
      exact e
    · by_cases hm : m ∈ F '' W
      · obtain ⟨_, ⟨⟨x, t⟩, hp, rfl⟩, rfl⟩ := hGW ▸ hm
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · exact Or.inl ⟨c (x, t), fun h => ht.ne (hK _ hp h).2, hι₁ _ hp ht.le⟩
        · by_cases hx : x ∈ Manifold.movedSupport f
          · exact Or.inr ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
          · exact Or.inl ⟨c (x, 0), fun h => hx (hK _ hp h).1, hι₁ _ hp le_rfl⟩
        · have hq : (f x, t) ∈ D := ⟨trivial, hp.2⟩
          refine Or.inl ⟨c (f x, t), fun h => ht.ne' (hK _ hq h).2, ?_⟩
          rw [hι₂ _ hq ht, f.symm_apply_apply]
      · have hKW : c '' (Manifold.movedSupport f ×ˢ {(0 : ℝ)}) ⊆ W :=
          (image_mono (prod_mono_left (subset_univ _))).trans hYW
        rcases (hju ▸ mem_univ m : m ∈ j₁ '' H₁ ∪ j₂ '' H₂) with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
        · have haW : a ∉ W := fun h => hm ⟨a, h, hF₁ a ha⟩
          exact Or.inl ⟨a, fun h => haW (hKW h), hι₃ a haW ha⟩
        · have haW : a ∉ W := by
            rintro ⟨p, hp, rfl⟩
            have hq : (f.symm p.1, p.2) ∈ D := ⟨trivial, hp.2⟩
            refine hm ⟨c (f.symm p.1, p.2), ⟨_, hq, rfl⟩, ?_⟩
            rw [hF₂ _ ⟨_, hq, rfl⟩ ((hiff₂ hq).2 ((hiff₂ hp).1 ha)), hθ f _ hq, f.apply_symm_apply]
          exact Or.inl ⟨a, fun h => haW (hKW h), hι₄ a haW fun h => haW (hYW (hE ▸ ⟨h, ha⟩))⟩
  · have hstep : ∀ (x : E) (I : Set ℝ) (s : ℝ), IsPreconnected I → I ⊆ Ioo (-1) 1 → (0 : ℝ) ∉ I →
        s ∈ I → oM.PreservesAt oN ι (c (x, s)) → ∀ t ∈ I, oM.PreservesAt oN ι (c (x, t)) := by
      intro x I s hI hI' h0 hs hps t ht
      refine hps.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        (U := (fun t => c (x, t)) '' I) (hI.image _ fun u hu => ?_) ?_ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
      · exact ((hcD (x, u) ⟨trivial, hI' hu⟩).contMDiffAt.continuousAt.comp
          (f := fun t : ℝ => (x, t)) (by fun_prop)).continuousWithinAt
      · rintro _ ⟨u, hu, rfl⟩
        exact hιD (x, u) ⟨trivial, hI' hu⟩ (Or.inl fun h => h0 (h ▸ hu))
    have hfar : ∀ y ∉ B, oM.PreservesAt oN ι y := fun y hyB => by
      rcases (hu ▸ mem_univ y : y ∈ H₁ ∪ H₂) with h | h
      · exact (hl y (hfar₁ y h hyB).1).2.congr_of_eventuallyEq (hfar₁ y h hyB).2
      · exact (hr y (hfar₂ y h hyB).1).2.congr_of_eventuallyEq (hfar₂ y h hyB).2
    intro y hy
    by_cases hyB : y ∈ B
    · obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hyB
      have hne : t ≠ 0 := fun h => hy (h ▸ hmemY x)
      have hB' : ∀ s ∈ Ioo (-1 : ℝ) 1, s ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → c (x, s) ∉ B := by
        rintro s hs hs' ⟨⟨x', s'⟩, h, e⟩
        have := hci (show (x', s') ∈ D from ⟨trivial, by linarith [h.2.1], by linarith [h.2.2]⟩)
          (show (x, s) ∈ D from ⟨trivial, hs⟩) e
        exact hs' ((Prod.mk.inj this).2 ▸ h.2)
      rcases hne.lt_or_gt with h | h
      · exact hstep x (Ioo (-1) 0) (-(3 / 4)) isPreconnected_Ioo
          (Ioo_subset_Ioo_right zero_le_one) (by simp) (by norm_num)
          (hfar _ (hB' _ (by norm_num) (by norm_num))) t ⟨by linarith [ht.1], h⟩
      · exact hstep x (Ioo 0 1) (3 / 4) isPreconnected_Ioo
          (Ioo_subset_Ioo_left (by norm_num)) (by simp) (by norm_num)
          (hfar _ (hB' _ (by norm_num) (by norm_num))) t ⟨h, by linarith [ht.2]⟩
    · exact hfar y hyB

/-- For a smooth surface and a diffeomorphism of it, **oriented regluing is smooth surgery**: the
oriented manifolds reglued by `f` from the two sides of the surface are exactly those which, with
the smooth structure that they have, result from surgery along the surface by `f` and have the
orientation of `M` off the cut. -/
theorem isOrientedRegluing_iff_isCutSurgery [CompactSpace E] [CompactSpace M] [T2Space M]
    [T2Space N] {c : E × ℝ → M} (hc : Manifold.IsBicollar (𝓡 3) (𝓡 2) c)
    (f : Diffeomorph (𝓡 2) (𝓡 2) E E ∞) {oM : Manifold.Orientation (𝓡 3) M}
    {oN : Manifold.Orientation (𝓡 3) N} {H₁ H₂ : Set M} (h₁ : IsClosed H₁) (h₂ : IsClosed H₂)
    (hu : H₁ ∪ H₂ = univ) (hE : H₁ ∩ H₂ = c '' ((univ : Set E) ×ˢ {0}))
    (hneg : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 0, c (x, t) ∈ H₁)
    (hpos : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, c (x, t) ∈ H₂) {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}
    (hψ : ∀ (x : ↥(H₁ ∩ H₂)) (y : E), (x : M) = c (y, 0) → (ψ x : M) = c (f y, 0)) :
    Manifold3.IsOrientedRegluing oM H₁ H₂ ψ oN ↔
      ∃ (ι : M → N) (φ : E × ℝ → N), Manifold.IsCutSurgery (𝓡 3) (𝓡 2) c f ι φ ∧
        ∀ y ∉ c '' ((univ : Set E) ×ˢ {0}), oM.PreservesAt oN ι y :=
  ⟨fun h => exists_isCutSurgery_of_isOrientedRegluing hc f h hE hneg hpos hψ,
    fun ⟨_, _, hs, ho⟩ =>
      isOrientedRegluing_of_isCutSurgery hs h₁ h₂ hu hE hneg hpos ho hψ⟩

end FurtherTheory
