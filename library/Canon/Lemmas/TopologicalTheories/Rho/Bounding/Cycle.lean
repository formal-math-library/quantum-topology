/-
The boundaries of relative fundamental cycles of compact oriented 4-manifolds.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.FundamentalCycle
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.LocalClass
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Prism
import Canon.Lemmas.FiniteGauge.CylinderPhase
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.TopManifold.RhoInvariant

/-!
# Relative fundamental cycles

When the boundary of a compact connected oriented 4-manifold is a
closed connected 3-manifold `M`, the boundary of a relative fundamental cycle is, up to a
boundary in the boundary, a unit multiple of any fundamental cycle of `M`: squeezing the cycle
into the upper half of the collar and adding the prism over the lower half gives a chain which
generates everywhere in the interior, and below the middle height only the prism counts.

## Main results

* `FarTopology.Rho.exists_isUnit_boundary_eq`: the boundary of a relative fundamental cycle.
* `FarTopology.Rho.exists_boundingCycle`: a relative fundamental cycle bounded by a given
  fundamental cycle of the boundary.
-/

open CategoryTheory Simplicial Opposite Set Topology AlgebraicTopology
open TopManifold TopManifold.IsRhoInvariant
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FarTopology.Rho

variable {W : Type} [TopologicalSpace W]

/-- A relative fundamental cycle is a chain with boundary in the boundary that generates the
local homology at every interior point. -/
theorem isRelativeFundamentalCycle_iff {z : singularChain W 4} :
    IsRelativeFundamentalCycle z ↔
      singularChainBoundary W 4 z ∈ singularChainsIn W (boundary 4 W) 3 ∧
        ∀ x ∉ boundary 4 W, GeneratesAt z x := by
  refine ⟨fun h => ⟨h.1, fun x hx => ⟨singularChainsIn_mono (fun p hp => ?_) _ h.1,
    fun c hc => ?_⟩⟩,
    fun h => ⟨h.1, fun x hx c hc => ?_⟩⟩
  · exact fun hpx => hx ((show p = x from hpx) ▸ hp)
  · obtain ⟨m, w, u, hu, hw⟩ := h.2 x hx c hc
    exact ⟨m, HomologousRel.symm ⟨w, u, hu, hw⟩⟩
  · obtain ⟨m, hm⟩ := (h.2 x hx).2 c hc
    obtain ⟨w, u, hu, hw⟩ := hm.symm
    exact ⟨m, w, u, hu, hw⟩

variable [T2Space W]

section Collar

variable {k : C(boundary 4 W × I, W)}

/-- **A change of height keeps generation**: let `g` change only the heights of the points of a
collar, by a map with a continuous inverse near a height `a`, and let `a` be the only height
over its image. -/
theorem GeneratesAt.push_collar (hW : IsTopologicalManifold 4 W) (hk : IsClosedEmbedding k)
    (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1})) {g : C(W, W)} {φ ψ : C(I, I)}
    (hg : ∀ q s, g (k (q, s)) = k (q, φ s)) (hout : ∀ x, x ∉ range k → g x = x)
    {J : Set I} (hJ : IsOpen J) (hJ1 : ∀ s ∈ J, (s : ℝ) < 1 ∧ (φ s : ℝ) < 1)
    (hψ : ∀ s ∈ J, ψ (φ s) = s) (hφ : ∀ s, ψ s ∈ J → φ (ψ s) = s) {a : I} (haJ : a ∈ J)
    (ha : ∀ s, φ s = φ a → s = a) {q : boundary 4 W} (hx : k (q, a) ∉ boundary 4 W)
    {z : singularChain W 4} (hz : GeneratesAt z (k (q, a))) :
    GeneratesAt (singularChainPush 4 g z) (k (q, φ a)) := by
  have hΩ : IsOpen (k '' {p | p.2 ∈ J}) :=
    Rank.isOpen_image_collar hk hop (hJ.preimage continuous_snd) fun p hp => (hJ1 _ hp).1
  obtain ⟨e, he⟩ := Rank.exists_chart_of_notMem_boundary hW hx
  set e' := e.restrOpen _ hΩ with he'
  have hsrc : e'.source ⊆ k '' {p | p.2 ∈ J} := fun p hp => hp.2
  rw [← hg]
  refine GeneratesAt.push (e := e') ⟨he, mem_image_of_mem k (show (q, a) ∈ {p | p.2 ∈ J} from haJ)⟩
    ?_ (fun p hp => ?_) hz
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (g.continuous.comp continuous_subtype_val) (fun p p' hpp => ?_) fun U hU => ?_
    · obtain ⟨⟨r, s⟩, hs, hp⟩ := hsrc p.2
      obtain ⟨⟨r', s'⟩, hs', hp'⟩ := hsrc p'.2
      have h : k (r, φ s) = k (r', φ s') := by
        rw [← hg, ← hg, hp, hp']
        exact hpp
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hk.injective h)
      refine Subtype.ext ?_
      rw [← hp, ← hp', h1, ← hψ s hs, ← hψ s' hs', h2]
    · have hU' : IsOpen (Subtype.val '' U) := e'.open_source.isOpenMap_subtype_val U hU
      have hmem : ∀ {p : boundary 4 W × I}, k p ∈ Subtype.val '' U → p.2 ∈ J := by
        rintro p ⟨p', -, hp'⟩
        exact hk.injective.mem_set_image.1 (hp' ▸ hsrc p'.2)
      have him : e'.source.domRestrict g '' U =
          k '' {p | k (p.1, ψ p.2) ∈ Subtype.val '' U} := by
        ext y
        constructor
        · rintro ⟨p, hpU, rfl⟩
          obtain ⟨⟨r, s⟩, hs, hp⟩ := hsrc p.2
          refine ⟨(r, φ s), ⟨p, hpU, ?_⟩, ?_⟩
          · rw [hψ s hs, hp]
          · rw [← hg, hp]
            rfl
        · rintro ⟨⟨r, s⟩, ⟨p, hpU, hp⟩, rfl⟩
          refine ⟨p, hpU, ?_⟩
          have hs : ψ s ∈ J := hmem ⟨p, hpU, hp⟩
          change g p.1 = _
          rw [hp, hg, hφ s hs]
      rw [him]
      refine Rank.isOpen_image_collar hk hop (hU'.preimage (by fun_prop)) fun p hp => ?_
      have hs : ψ p.2 ∈ J := hmem (p := (p.1, ψ p.2)) hp
      have h1 := (hJ1 _ hs).2
      rwa [hφ p.2 hs] at h1
  · rw [mem_preimage, mem_singleton_iff, hg] at hp
    by_cases hpr : p ∈ range k
    · obtain ⟨⟨r, s⟩, rfl⟩ := hpr
      rw [hg] at hp
      obtain ⟨rfl, hs⟩ := Prod.mk.inj (hk.injective hp)
      rw [ha s hs]
      exact mem_singleton _
    · rw [hout p hpr] at hp
      exact absurd ⟨_, hp.symm⟩ hpr

end Collar

/-- Raise a height half way to one. -/
def raiseHeight : C(I, I) :=
  ⟨fun s => ⟨((s : ℝ) + 1) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩, by fun_prop⟩

/-- Lower the upper half of the heights onto all of them. -/
def lowerHeight : C(I, I) :=
  ⟨fun s => ⟨max 0 (2 * (s : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩,
    by fun_prop⟩

/-- Lowering undoes raising. -/
theorem lowerHeight_raiseHeight (s : I) : lowerHeight (raiseHeight s) = s :=
  Subtype.ext ((congrArg (max (0 : ℝ)) (by
    change 2 * (((s : ℝ) + 1) / 2) - 1 = s
    ring)).trans (max_eq_right s.2.1))

/-- Raising undoes lowering above one half. -/
theorem raiseHeight_lowerHeight {s : I} (hs : 1 / 2 ≤ (s : ℝ)) :
    raiseHeight (lowerHeight s) = s :=
  Subtype.ext (by
    change (max 0 (2 * (s : ℝ) - 1) + 1) / 2 = s
    rw [max_eq_right (by linarith)]
    ring)

variable {M : Type} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **The boundary of a relative fundamental cycle.**  If the boundary of the compact connected
4-manifold `W` is the image of the closed connected 3-manifold `M`, the boundary of a relative
fundamental cycle is, up to a boundary in `∂W`, a unit multiple of a fundamental cycle of `M`. -/
theorem exists_isUnit_boundary_eq [CompactSpace W] [ConnectedSpace W]
    (hW : IsTopologicalManifold 4 W) {i : C(M, W)} (hi : IsEmbedding i)
    (hrange : range i = boundary 4 W) {o : Manifold.Orientation (𝓡 3) M}
    {zM : singularChain M 3} (hzM : Manifold.IsFundamentalCycle o zM) {z : singularChain W 4}
    (hz : IsRelativeFundamentalCycle z) :
    ∃ (m : ℤ) (b : singularChain W 4), IsUnit m ∧ b ∈ singularChainsIn W (boundary 4 W) 4 ∧
      singularChainBoundary W 4 z =
        m • singularChainPush 3 i zM + singularChainBoundary W 4 b := by
  have : T2Space M := hi.t2Space
  let j : M ≃ₜ boundary 4 W := hi.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have : CompactSpace (boundary 4 W) :=
    isCompact_iff_compactSpace.1
      (isClosed_boundary_of_forall_exists_chart fun x => hW.exists_halfSpace_chart x).isCompact
  have : CompactSpace M := j.symm.compactSpace
  obtain ⟨hzb, hzgen⟩ := isRelativeFundamentalCycle_iff.1 hz
  obtain ⟨c, hc⟩ := exists_singularChainPush_eq_of_isEmbedding hi (hrange ▸ hzb)
  have hc0 : singularChainBoundary M 3 c = 0 := by
    apply singularChainPush_injective 2 (f := i) hi.injective
    rw [map_zero]
    refine (singularChainBoundary_singularChainPush 3 i c).symm.trans ?_
    rw [hc]
    exact singularChainBoundary_singularChainBoundary 2 z
  obtain ⟨m, w, hw⟩ := hzM.exists_boundary_eq_sub_zsmul hc0
  set b := singularChainPush 4 i w
  have hb : b ∈ singularChainsIn W (boundary 4 W) 4 :=
    singularChainPush_mem_singularChainsIn_of_forall _ _ (fun y => hrange ▸ mem_range_self y) w
  have hzeq : singularChainBoundary W 4 z =
      m • singularChainPush 3 i zM + singularChainBoundary W 4 b := by
    rw [← hc, singularChainBoundary_singularChainPush, hw, map_sub, map_zsmul]
    abel
  refine ⟨m, b, ?_, hb, hzeq⟩
  -- squeeze `z - b` into the upper half of the collar and add the prism over the lower half
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hW
  obtain ⟨G, hGk, hGout⟩ := exists_collarPush_map hk hop
    (raiseHeight.comp ⟨Prod.fst, continuous_fst⟩) (fun _ => Subtype.ext (by
      change ((1 : ℝ) + 1) / 2 = 1
      norm_num))
  set g : C(W, W) := G.comp ⟨fun p => (p, 1), by fun_prop⟩
  have hgk : ∀ q s, g (k (q, s)) = k (q, raiseHeight s) := fun q s => hGk q s 1
  have hgout : ∀ p, p ∉ range k → g p = p := fun p hp => hGout p hp 1
  have hki : ∀ y, k (j y, 0) = i y := fun y => hk0 _
  set f : C(ℝ × M, W) := k.comp ⟨fun p => (j p.2, projIcc 0 1 zero_le_one (p.1 / 2)),
    (j.continuous.comp continuous_snd).prodMk
      (continuous_projIcc.comp (continuous_fst.div_const 2))⟩
  set P := singularChainPush 4 f (prismOperator (cylinderMap M) 3 zM) with hPdef
  have hbP : singularChainBoundary W 4 P =
      singularChainPush 3 (g.comp i) zM - singularChainPush 3 i zM := by
    obtain ⟨r, hr, hr0, -⟩ :=
      exists_singularChainBoundary_prismOperator (f.comp (cylinderMap M)) 3 zM
    rw [hPdef, ← prismOperator_comp, hr, hr0 hzM.boundary_eq_zero, sub_zero]
    congr 2
    · congr 1
      ext y
      change k (j y, projIcc 0 1 zero_le_one ((1 : ℝ) / 2)) = g (i y)
      rw [← hki, hgk, projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
      exact congrArg (fun s => k (j y, s)) (Subtype.ext (by
        change (1 : ℝ) / 2 = (0 + 1) / 2
        norm_num))
    · congr 1
      ext y
      change k (j y, projIcc 0 1 zero_le_one ((0 : ℝ) / 2)) = i y
      rw [zero_div, projIcc_left]
      exact hki y
  have hflow : ∀ p : unitInterval × M, ∃ q s, f (cylinderMap M p) = k (q, s) ∧
      (s : ℝ) ≤ 1 / 2 := fun p => by
    refine ⟨j p.2, _, rfl, ?_⟩
    change ((projIcc 0 1 zero_le_one ((p.1 : ℝ) / 2) : I) : ℝ) ≤ 1 / 2
    rw [projIcc_of_mem _ ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩]
    linarith [p.1.2.2]
  have hPin : P ∈ singularChainsIn W (k '' {p | (p.2 : ℝ) ≤ 1 / 2}) 4 := by
    rw [hPdef, ← prismOperator_comp]
    refine prismOperator_mem_singularChainsIn _ 3 (S := univ) (fun x _ t => ?_)
      ((mem_singularChainsIn_iff zM).2 fun _ _ _ => mem_univ _)
    obtain ⟨q, s, hqs, hs⟩ := hflow (t, x)
    exact ⟨(q, s), hs, hqs.symm⟩
  set z₃ := singularChainPush 4 g (z - b) - m • P
  have hb₃ : singularChainBoundary W 4 z₃ ∈ singularChainsIn W (boundary 4 W) 3 := by
    rw [map_sub, map_zsmul, singularChainBoundary_singularChainPush, map_sub, hzeq,
      add_sub_cancel_right, map_zsmul, ← singularChainPush_comp, hbP, smul_sub, sub_sub_cancel]
    exact zsmul_mem (singularChainPush_mem_singularChainsIn_of_forall _ _
      (fun y => hrange ▸ mem_range_self y) _) m
  obtain ⟨y₀⟩ := (inferInstance : Nonempty M)
  set q := j y₀
  set a : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hnb : ∀ s : I, (s : ℝ) ≠ 0 → k (q, s) ∉ boundary 4 W := fun s hs h =>
    hs (congrArg Subtype.val (hkY _ _ h))
  have hqa : GeneratesAt (z - b) (k (q, a)) := by
    have hq := hnb a (by norm_num [a])
    have hsub : boundary 4 W ⊆ ({k (q, a)}ᶜ : Set W) := fun p hp h =>
      hq ((show p = k (q, a) from h) ▸ hp)
    refine (hzgen _ hq).of_homologousRel (HomologousRel.of_sub (HomologousRel.of_mem ?_)) ?_
    · rw [sub_sub_cancel_left]
      exact neg_mem (singularChainsIn_mono hsub _ hb)
    · rw [map_sub, hzeq, add_sub_cancel_right]
      exact zsmul_mem (singularChainPush_mem_singularChainsIn_of_forall _ _
        (fun y => hsub (hrange ▸ mem_range_self y)) _) m
  have hraise : (raiseHeight a : ℝ) = 3 / 4 := by
    change ((1 : ℝ) / 2 + 1) / 2 = 3 / 4
    norm_num
  have htop : GeneratesAt z₃ (k (q, raiseHeight a)) := by
    have h := GeneratesAt.push_collar hW hk hop hgk hgout
      (J := {s | 0 < (s : ℝ) ∧ (s : ℝ) < 1}) (ψ := lowerHeight)
      ((isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const))
      (fun s hs => ⟨hs.2, by
        change ((s : ℝ) + 1) / 2 < 1
        linarith [hs.2]⟩)
      (fun s _ => lowerHeight_raiseHeight s)
      (fun s hs => raiseHeight_lowerHeight (by
        have h1 : 0 < max (0 : ℝ) (2 * s - 1) := hs.1
        rcases max_cases (0 : ℝ) (2 * s - 1) with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> linarith))
      (a := a) ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
      (fun s hs => by rw [← lowerHeight_raiseHeight s, hs, lowerHeight_raiseHeight])
      (hnb a (by norm_num [a])) hqa
    refine h.of_homologousRel (HomologousRel.of_sub (HomologousRel.of_mem ?_))
      (singularChainsIn_mono (fun p hp h => hnb (raiseHeight a) (by rw [hraise]; norm_num)
        ((show p = k (q, raiseHeight a) from h) ▸ hp)) _ hb₃)
    rw [sub_sub_cancel_left]
    refine neg_mem (zsmul_mem (singularChainsIn_mono ?_ _ hPin) m)
    rintro _ ⟨p, hp, rfl⟩ h
    have h' := congrArg (fun p => (p.2 : ℝ)) (hk.injective h)
    rw [hraise] at h'
    linarith [show (p.2 : ℝ) ≤ 1 / 2 from hp]
  -- at the height one quarter only the prism counts
  set x := f ((1 / 2 : ℝ), y₀)
  set s₀ : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have hxs : x = k (q, s₀) := by
    change k (j y₀, projIcc 0 1 zero_le_one ((1 / 2 : ℝ) / 2)) = _
    rw [projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
    exact congrArg (fun s => k (q, s)) (Subtype.ext (by norm_num [s₀]))
  have hxb : x ∉ boundary 4 W := by
    rw [hxs]
    exact hnb _ (by norm_num [s₀])
  have hPgen : GeneratesAt P x := by
    have hmid : ((1 / 2 : ℝ), y₀) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set M) :=
      ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩
    let L : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
    set e := (((OpenPartialHomeomorph.refl ℝ).prod
      (chartAt (EuclideanSpace ℝ (Fin 3)) y₀)).trans
        L.toHomeomorph.toOpenPartialHomeomorph).restrOpen
          (Ioo (0 : ℝ) 1 ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)
    have hsrc : ∀ p ∈ e.source, p.1 ∈ Ioo (0 : ℝ) 1 := fun p hp => hp.2.1
    have hf : ∀ (p : ℝ × M) (hp : p.1 ∈ Ioo (0 : ℝ) 1),
        f p = k (j p.2, ⟨p.1 / 2, by linarith [hp.1], by linarith [hp.2]⟩) := fun p hp => by
      change k (_, projIcc 0 1 zero_le_one (p.1 / 2)) = _
      rw [projIcc_of_mem _ ⟨by linarith [hp.1], by linarith [hp.2]⟩]
    refine GeneratesAt.push (e := e) ⟨by simp, hmid⟩ ?_ ?_
      (generatesAt_prismOperator hzM hmid.1 y₀)
    · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (f.continuous.comp continuous_subtype_val) (fun p p' hpp => ?_) fun U hU => ?_
      · change f p.1 = f p'.1 at hpp
        rw [hf _ (hsrc _ p.2), hf _ (hsrc _ p'.2)] at hpp
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hk.injective hpp)
        have h3 := congrArg Subtype.val h2
        exact Subtype.ext (Prod.ext (by simpa using h3) (j.injective h1))
      · have hU' : IsOpen (Subtype.val '' U) := e.open_source.isOpenMap_subtype_val U hU
        have him : e.source.domRestrict f '' U =
            k '' {p | (2 * (p.2 : ℝ), j.symm p.1) ∈ Subtype.val '' U} := by
          ext y
          constructor
          · rintro ⟨p, hpU, rfl⟩
            refine ⟨_, ⟨p, hpU, Prod.ext ?_ ?_⟩, (hf _ (hsrc _ p.2)).symm⟩
            · change p.1.1 = 2 * (p.1.1 / 2)
              ring
            · exact (j.symm_apply_apply _).symm
          · rintro ⟨⟨r, s⟩, ⟨p, hpU, hp⟩, rfl⟩
            refine ⟨p, hpU, ?_⟩
            change f p.1 = k (r, s)
            rw [hf _ (hsrc _ p.2)]
            refine congrArg k (Prod.ext ?_ (Subtype.ext ?_))
            · change j p.1.2 = r
              rw [hp]
              exact j.apply_symm_apply r
            · change p.1.1 / 2 = (s : ℝ)
              rw [hp]
              ring
        rw [him]
        refine Rank.isOpen_image_collar hk hop (hU'.preimage (((continuous_subtype_val.comp
          continuous_snd).const_mul 2).prodMk (j.symm.continuous.comp continuous_fst))) ?_
        rintro p ⟨p', -, hp⟩
        have h1 := (hsrc _ p'.2).2
        rw [hp] at h1
        change (p.2 : ℝ) < 1
        change 2 * (p.2 : ℝ) < 1 at h1
        linarith [p.2.2.1]
    · rintro ⟨t, y⟩ hp
      have h : k (j y, projIcc 0 1 zero_le_one (t / 2)) = k (q, s₀) :=
        (mem_singleton_iff.1 hp).trans hxs
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hk.injective h)
      have h3 : max 0 (min 1 (t / 2)) = (1 / 4 : ℝ) := congrArg Subtype.val h2
      refine Prod.ext ?_ (j.injective h1)
      change t = 1 / 2
      rcases max_cases (0 : ℝ) (min 1 (t / 2)) with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
        rcases min_cases (1 : ℝ) (t / 2) with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> linarith
  have hx₃ : GeneratesAt z₃ x := by
    refine GeneratesAt.of_isPreconnected (isPreconnected_compl_boundary hW)
      (fun y hy => Rank.exists_chart_of_notMem_boundary hW hy) ?_
      (hnb (raiseHeight a) (by rw [hraise]; norm_num)) htop hxb
    rwa [compl_compl]
  have hoff : ∀ p, g p ∈ ({x}ᶜ : Set W) := fun p h => by
    rw [mem_singleton_iff, hxs] at h
    by_cases hp : p ∈ range k
    · obtain ⟨⟨r, s⟩, rfl⟩ := hp
      rw [hgk] at h
      have h' : ((s : ℝ) + 1) / 2 = 1 / 4 :=
        congrArg (fun p => (p.2 : ℝ)) (hk.injective h)
      linarith [s.2.1]
    · rw [hgout p hp] at h
      exact hp ⟨_, h.symm⟩
  have hrel : HomologousRel {x}ᶜ z₃ ((-m) • P) := by
    refine HomologousRel.of_sub (HomologousRel.of_mem ?_)
    rw [neg_smul, show -(m • P) - z₃ = -singularChainPush 4 g (z - b) by
      simp only [z₃]
      abel]
    exact neg_mem (singularChainPush_mem_singularChainsIn_of_forall _ _ hoff _)
  have hm := (generatesAt_iff_isUnit hPgen
    (fun l hl => hPgen.eq_zero_of_homologousRel (Rank.exists_chart_of_notMem_boundary hW hxb) hl)
    hx₃.1 hrel).1 hx₃
  simpa using hm.neg

/-- **A relative fundamental cycle with given boundary.**  A compact connected oriented
4-manifold with boundary a closed connected 3-manifold `M` has, for every fundamental cycle of
`M`, a relative fundamental cycle whose boundary is this cycle up to a boundary in `∂W`. -/
theorem exists_boundingCycle [CompactSpace W] [ConnectedSpace W]
    (hW : IsTopologicalManifold 4 W) (μ : TopManifold.Orientation 4 W) {i : C(M, W)}
    (hi : IsEmbedding i) (hrange : range i = boundary 4 W)
    {o : Manifold.Orientation (𝓡 3) M} {zM : singularChain M 3}
    (hzM : Manifold.IsFundamentalCycle o zM) :
    ∃ (z b : singularChain W 4), IsRelativeFundamentalCycle z ∧
      b ∈ singularChainsIn W (boundary 4 W) 4 ∧
      singularChainBoundary W 4 z = singularChainPush 3 i zM + singularChainBoundary W 4 b := by
  obtain ⟨z, hz⟩ := Rank.exists_isRelativeFundamentalCycle hW μ
  obtain ⟨m, b, hm, hb, hzb⟩ := exists_isUnit_boundary_eq hW hi hrange hzM hz
  obtain ⟨h1, h2⟩ := isRelativeFundamentalCycle_iff.1 hz
  refine ⟨m • z, m • b, isRelativeFundamentalCycle_iff.2 ⟨?_, fun x hx => (h2 x hx).zsmul hm⟩,
    zsmul_mem hb m, ?_⟩
  · rw [map_zsmul]
    exact zsmul_mem h1 m
  · rw [map_zsmul, map_zsmul, hzb, smul_add, smul_smul, Int.isUnit_mul_self hm, one_smul]

end FarTopology.Rho
