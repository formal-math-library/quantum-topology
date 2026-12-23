import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SmoothBalls
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.SphereCollar
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension
import Canon.Other.Proofs.Lemmas.Topology.Schoenflies
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Bicollared spheres bound balls where smooth spheres do

A bicollar of a topological sphere carries a smooth sphere that separates its two ends. If that
one bounds a ball, the ball and the part of the bicollar beyond it make an open set homeomorphic
to space that contains the first sphere with its bicollar, so by Brown's theorem that sphere bounds
a ball as well.

## Main results

* `Canon.Chartwise.SpheresBoundBalls.exists_ball_of_bicollar`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N]

private theorem one_lt_rank : 1 < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

omit [T2Space N] [ChartedSpace E3 N] in
/-- The rim of the closed ball is in the closure of the inside of an image of it. -/
theorem mem_closure_image_norm_lt {f : closedBall (0 : E3) 1 → N} (hf : Continuous f)
    (p : closedBall (0 : E3) 1) : f p ∈ closure (f '' {q | ‖(q : E3)‖ < 1}) := by
  refine image_closure_subset_closure_image hf ⟨p, ?_, rfl⟩
  rw [closure_subtype]
  have : Subtype.val '' {q : closedBall (0 : E3) 1 | ‖(q : E3)‖ < 1} = ball 0 1 := by
    ext v
    exact ⟨fun ⟨q, hq, hqv⟩ => hqv ▸ mem_ball_zero_iff.2 hq,
      fun hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩⟩
  rw [this, closure_ball 0 one_ne_zero]
  exact p.2

omit [ChartedSpace E3 N] in
/-- An embedding of the frontier of a ball of space onto the rim of a ball extends to a map of the
one ball onto the other. -/
theorem exists_ballMap {B : Set E3} (hB : IsCompact B) (φ : B ≃ₜ closedBall (0 : E3) 1)
    (hφ : ∀ x : B, ‖(φ x : E3)‖ = 1 ↔ (x : E3) ∈ frontier B) {β : E3 → N}
    (hβ : ContinuousOn β (frontier B)) (hβi : InjOn β (frontier B))
    {f : closedBall (0 : E3) 1 → N} (hf : IsEmbedding f)
    (hfr : f '' {p | ‖(p : E3)‖ = 1} = β '' frontier B) :
    ∃ H : E3 → N, ContinuousOn H B ∧ InjOn H B ∧ H '' B = range f ∧ EqOn H β (frontier B) := by
  classical
  have hfrB : frontier B ⊆ B := hB.isClosed.frontier_subset
  let inv : sphere (0 : E3) 1 → closedBall (0 : E3) 1 := inclusion sphere_subset_closedBall
  have hin : IsEmbedding inv := IsEmbedding.inclusion _
  let a : sphere (0 : E3) 1 → N := fun v => β (φ.symm (inv v))
  have hav : ∀ v, (φ.symm (inv v) : E3) ∈ frontier B := fun v => (hφ _).1 (by
    rw [φ.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 v.2)
  have hac : Continuous a := hβ.comp_continuous (continuous_subtype_val.comp
    (φ.symm.continuous.comp hin.continuous)) hav
  have hai : Injective a := fun v w h => hin.injective (φ.symm.injective
    (Subtype.ext (hβi (hav v) (hav w) h)))
  have har : range a = range (f ∘ inv) := by
    have hinv : range inv = {p : closedBall (0 : E3) 1 | ‖(p : E3)‖ = 1} := by
      ext p
      exact ⟨fun ⟨u, hu⟩ => hu ▸ mem_sphere_zero_iff_norm.1 u.2,
        fun hp => ⟨⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩, rfl⟩⟩
    rw [range_comp, hinv, hfr]
    refine Subset.antisymm (range_subset_iff.2 fun v => mem_image_of_mem β (hav v)) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨φ ⟨x, hfrB hx⟩, mem_sphere_zero_iff_norm.2 ((hφ _).2 hx)⟩, ?_⟩
    show β (φ.symm (φ ⟨x, hfrB hx⟩)) = β x
    rw [φ.symm_apply_apply]
  let ψ : sphere (0 : E3) 1 ≃ₜ sphere (0 : E3) 1 :=
    ((hac.isClosedEmbedding hai).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr har)).trans
      (hf.comp hin).toHomeomorph.symm
  have hψ : ∀ v, f (inv (ψ v)) = a v := fun v =>
    congrArg Subtype.val ((hf.comp hin).toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr har ((hac.isClosedEmbedding hai).isEmbedding.toHomeomorph v)))
  let r : closedBall (0 : E3) 1 ≃ₜ closedBall (0 : E3) 1 :=
    (radialHomeomorph ψ).subtype fun x => by simp
  let H : E3 → N := fun x => if h : x ∈ B then f (r (φ ⟨x, h⟩)) else β x
  have hH : ∀ x (h : x ∈ B), H x = f (r (φ ⟨x, h⟩)) := fun x h => dif_pos h
  refine ⟨H, continuousOn_iff_continuous_domRestrict.2
      ((hf.continuous.comp (r.continuous.comp φ.continuous)).congr fun x => (hH x x.2).symm),
    fun x hx y hy h => ?_, ?_, fun x hxf => ?_⟩
  · rw [hH x hx, hH y hy] at h
    exact congrArg Subtype.val (φ.injective (r.injective (hf.injective h)))
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, (hH x hx).symm⟩
    · rintro _ ⟨p, rfl⟩
      refine ⟨φ.symm (r.symm p), (φ.symm (r.symm p)).2, ?_⟩
      rw [hH _ (φ.symm (r.symm p)).2]
      simp
  · have hn : ‖(φ ⟨x, hfrB hxf⟩ : E3)‖ = 1 := (hφ _).2 hxf
    have : r (φ ⟨x, hfrB hxf⟩) = inv (ψ ⟨_, mem_sphere_zero_iff_norm.2 hn⟩) :=
      Subtype.ext (radialHomeomorph_coe ψ ⟨_, mem_sphere_zero_iff_norm.2 hn⟩)
    rw [hH x (hfrB hxf), this, hψ]
    show β (φ.symm (φ ⟨x, hfrB hxf⟩)) = β x
    rw [φ.symm_apply_apply]

/-- A continuous injection of space without the origin extends over a ball about the origin by
any ball with the same boundary that avoids the outside. -/
theorem exists_isOpenEmbedding_of_ball {g : E3 → N} (hg : ContinuousOn g {0}ᶜ)
    (hgi : InjOn g {0}ᶜ) {B : Set E3} (hB : IsCompact B) (hB0 : (0 : E3) ∈ interior B)
    (φ : B ≃ₜ closedBall (0 : E3) 1) (hφ : ∀ x : B, ‖(φ x : E3)‖ = 1 ↔ (x : E3) ∈ frontier B)
    {f : closedBall (0 : E3) 1 → N} (hf : IsEmbedding f)
    (hfr : f '' {p | ‖(p : E3)‖ = 1} = g '' frontier B) (hout : ∀ x ∉ B, g x ∉ range f) :
    ∃ G : E3 → N, IsOpenEmbedding G ∧ G '' B = range f ∧ ∀ x ∉ B, G x = g x := by
  classical
  have hne0 : ∀ x, x ∉ interior B → x ∈ ({0}ᶜ : Set E3) := fun x hx h =>
    hx ((mem_singleton_iff.1 h).symm ▸ hB0)
  have hfr0 : frontier B ⊆ ({0}ᶜ : Set E3) := fun x hx => hne0 x hx.2
  obtain ⟨H, hHc, hHi, hHr, hHg⟩ := exists_ballMap hB φ hφ (hg.mono hfr0) (hgi.mono hfr0) hf hfr
  let G : E3 → N := fun x => if x ∈ B then H x else g x
  have hGH : EqOn G H B := fun x hx => if_pos hx
  have hGg : ∀ x ∉ interior B, G x = g x := fun x hx => by
    by_cases h : x ∈ B
    · exact (hGH h).trans (hHg ⟨subset_closure h, hx⟩)
    · exact if_neg h
  have hout' : ∀ x, x ∉ B → x ∉ interior B := fun x hx hi => hx (interior_subset hi)
  have hGc : Continuous G := by
    rw [← continuousOn_univ, show (univ : Set E3) = B ∪ (interior B)ᶜ from
      (eq_univ_of_forall fun x => (em (x ∈ B)).imp_right (hout' x)).symm]
    exact (hHc.congr hGH).union_of_isClosed ((hg.mono hne0).congr hGg) hB.isClosed
      isOpen_interior.isClosed_compl
  have hGi : Injective G := fun x y h => by
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · exact hHi hx hy (by rwa [hGH hx, hGH hy] at h)
    · rw [hGH hx, hGg y (hout' y hy)] at h
      exact absurd (h ▸ hHr.le (mem_image_of_mem H hx)) (hout y hy)
    · rw [hGH hy, hGg x (hout' x hx)] at h
      exact absurd (h.symm ▸ hHr.le (mem_image_of_mem H hy)) (hout x hx)
    · rw [hGg x (hout' x hx), hGg y (hout' y hy)] at h
      exact hgi (hne0 x (hout' x hx)) (hne0 y (hout' y hy)) h
  exact ⟨G, .of_continuous_injective_isOpenMap hGc hGi (isOpenMap_of_injective_interior (n := 3)
    (fun x => (manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := E3)).symm ▸ mem_univ x)
    (fun y => (manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := N)).symm ▸ mem_univ y)
    hGc hGi), hGH.image_eq.trans hHr, fun x hx => hGg x (hout' x hx)⟩

omit [T2Space N] in
/-- The inside of an embedded ball is open. -/
theorem isOpen_range_sdiff_of_ball {f : closedBall (0 : E3) 1 → N} (hf : IsEmbedding f) :
    IsOpen (range f \ f '' {p | ‖(p : E3)‖ = 1}) := by
  let f₀ : E3 → N := fun x =>
    if h : ‖x‖ ≤ 1 then f ⟨x, mem_closedBall_zero_iff.2 h⟩ else f ⟨0, by simp⟩
  have hf₀ : ∀ q : closedBall (0 : E3) 1, f₀ q = f q := fun q =>
    dif_pos (mem_closedBall_zero_iff.1 q.2)
  have h : IsOpen (f₀ '' ball 0 1) := by
    refine isOpen_image_of_injOn_of_chartedSpace (n := 3) finrank_euclideanSpace_fin isOpen_ball
      ?_ ?_
    · have h' : ContinuousOn f₀ (closedBall 0 1) := continuousOn_iff_continuous_domRestrict.2
        (hf.continuous.congr fun q => (hf₀ q).symm)
      exact h'.mono ball_subset_closedBall
    · intro x hx y hy e
      rw [hf₀ ⟨x, ball_subset_closedBall hx⟩, hf₀ ⟨y, ball_subset_closedBall hy⟩] at e
      exact congrArg Subtype.val (hf.injective e)
  convert h using 1
  ext y
  constructor
  · rintro ⟨⟨q, rfl⟩, hq⟩
    exact ⟨q, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 q.2).lt_of_ne fun h =>
      hq (mem_image_of_mem f h)), hf₀ q⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hf₀ ⟨x, ball_subset_closedBall hx⟩]
    exact ⟨mem_range_self _, fun ⟨q, hq, e⟩ => (mem_ball_zero_iff.1 hx).ne
      (hf.injective e ▸ hq :)⟩

/-- A collar of the rim of an embedded ball has one side inside the ball and the other off it. -/
theorem exists_sides_of_ball {c : sphere (0 : E3) 1 × ℝ → N} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn c (univ ×ˢ Ioo (-r) r)) (hci : InjOn c (univ ×ˢ Ioo (-r) r))
    (hco : IsOpen (c '' univ ×ˢ Ioo (-r) r)) {f : closedBall (0 : E3) 1 → N} (hf : IsEmbedding f)
    (hfc : f '' {p | ‖(p : E3)‖ = 1} = range fun u => c (u, 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (∀ u t, |t| < r → 0 < σ * t → c (u, t) ∉ range f) ∧
      ∀ u t, |t| < r → σ * t < 0 → c (u, t) ∈ range f := by
  classical
  have hN : manifoldBoundary 3 N = ∅ :=
    manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hFc : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hio := isOpen_range_sdiff_of_ball hf
  have hmem : ∀ {t : ℝ}, |t| < r → ∀ u, (u, t) ∈ (univ : Set (sphere (0 : E3) 1)) ×ˢ Ioo (-r) r :=
    fun ht u => ⟨mem_univ u, abs_lt.1 ht⟩
  have h0 : |(0 : ℝ)| < r := by rwa [abs_zero]
  have hoff : ∀ u t, |t| < r → t ≠ (0 : ℝ) → c (u, t) ∉ f '' {p | ‖(p : E3)‖ = 1} :=
    fun u t htr ht h => by
      rw [hfc] at h
      obtain ⟨v, hv⟩ := h
      exact ht (congrArg Prod.snd (hci (hmem h0 v) (hmem htr u) hv)).symm
  have hside : ∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, |t| < r ∧ t ≠ 0) →
      (∀ u, ∀ t ∈ J, c (u, t) ∈ range f) ∨ ∀ u, ∀ t ∈ J, c (u, t) ∉ range f := by
    intro J hJ hJ0
    have : PreconnectedSpace (sphere (0 : E3) 1) :=
      Subtype.preconnectedSpace (isConnected_sphere one_lt_rank 0 zero_le_one).isPreconnected
    rcases ((isPreconnected_univ (α := sphere (0 : E3) 1)).prod hJ |>.image c
      (hc.mono fun q hq => hmem (hJ0 q.2 hq.2).1 q.1)).subset_or_subset hio hFc.isOpen_compl
      (disjoint_compl_right.mono_left sdiff_subset) (by
        rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
        exact (em (c (u, t) ∈ range f)).imp
          (fun h => ⟨h, hoff u t (hJ0 t ht).1 (hJ0 t ht).2⟩) id) with h | h
    · exact .inl fun u t ht => (h ⟨(u, t), ⟨trivial, ht⟩, rfl⟩).1
    · exact .inr fun u t ht => h ⟨(u, t), ⟨trivial, ht⟩, rfl⟩
  obtain ⟨u₀⟩ : Nonempty (sphere (0 : E3) 1) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨p₀, hp₀, hp₀u⟩ := hfc.ge (mem_range_self u₀)
  have hnhd : c '' univ ×ˢ Ioo (-r) r ∈ 𝓝 (f p₀) :=
    hco.mem_nhds ⟨(u₀, 0), hmem h0 u₀, hp₀u.symm⟩
  have hpos : ∀ t ∈ Ioo (0 : ℝ) r, |t| < r ∧ t ≠ 0 := fun t ht =>
    ⟨(abs_of_pos ht.1).trans_lt ht.2, ht.1.ne'⟩
  have hneg : ∀ t ∈ Ioo (-r) 0, |t| < r ∧ t ≠ 0 := fun t ht =>
    ⟨(abs_of_neg ht.2).trans_lt (by linarith [ht.1]), ht.2.ne⟩
  rcases hside _ isPreconnected_Ioo hpos with hp | hp <;>
    rcases hside _ isPreconnected_Ioo hneg with hn | hn
  · refine absurd (Filter.mem_of_superset hnhd ?_) (range_notMem_nhds_of_norm_eq_one hN hf hp₀)
    rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact hn u t ⟨ht.1, h⟩
    · exact image_subset_range _ _ (hfc.ge ⟨u, rfl⟩)
    · exact hp u t ⟨h, ht.2⟩
  · exact ⟨-1, .inr rfl, fun u t ht h => hn u t ⟨(abs_lt.1 ht).1, by linarith⟩,
      fun u t ht h => hp u t ⟨by linarith, (abs_lt.1 ht).2⟩⟩
  · exact ⟨1, .inl rfl, fun u t ht h => hp u t ⟨by linarith, (abs_lt.1 ht).2⟩,
      fun u t ht h => hn u t ⟨(abs_lt.1 ht).1, by linarith⟩⟩
  · obtain ⟨_, ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩, q, hq, hqy⟩ := mem_closure_iff_nhds.1
      (mem_closure_image_norm_lt hf.continuous p₀) _ hnhd
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact absurd ⟨q, hqy⟩ (hn u t ⟨ht.1, h⟩)
    · obtain ⟨q', hq', e'⟩ := hfc.ge ⟨u, rfl⟩
      exact absurd (hf.injective (e'.trans hqy.symm) ▸ hq') (ne_of_lt hq)
    · exact absurd ⟨q, hqy⟩ (hp u t ⟨h, ht.2⟩)

namespace Chartwise

variable [IsManifold (𝓡 3) ∞ N]

/-- Where smooth spheres bound smooth balls, spheres with bicollars bound balls. -/
theorem SpheresBoundBalls.exists_ball_of_bicollar (o : ManifoldOrientation (𝓡 3) N) {O : Set N}
    (hb : SpheresBoundBalls O) {e : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → N}
    (he : IsOpenEmbedding e) (hO : range e ⊆ O) :
    ∃ f : closedBall (0 : E3) 1 → N, IsEmbedding f ∧ range f ⊆ O ∧
      f '' {p | ‖(p : E3)‖ = 1} = range fun u => e (u, ⟨0, by simp⟩) := by
  classical
  have hint : manifoldInterior 3 N = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hN : manifoldBoundary 3 N = ∅ := manifoldBoundary_eq_empty_iff.2 hint
  let line : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    Homeomorph.unitBall.trans (Homeomorph.setCongr (by simp [Real.ball_eq_Ioo]))
  let eL : sphere (0 : E3) 1 × ℝ → N := e ∘ (Homeomorph.refl _).prodCongr line
  have heL : IsOpenEmbedding eL := he.comp (Homeomorph.isOpenEmbedding _)
  let U : TopologicalSpace.Opens N := ⟨range eL, heL.isOpen_range⟩
  have hUO : (U : Set N) ⊆ O := fun y hy => hO <| by
    obtain ⟨q, rfl⟩ := hy
    exact mem_range_self _
  let eU : sphere (0 : E3) 1 × ℝ ≃ₜ U := heL.isEmbedding.toHomeomorph
  have : SigmaCompactSpace U := eU.symm.isClosedEmbedding.sigmaCompactSpace
  obtain ⟨H, c₀, R, hH, hend, hcl, hci, hzero, hpos, hc0⟩ :=
    Smoothing.exists_sphereCollar (o.restrict U) eU
  have hc₀ : IsOpenEmbedding c₀ :=
    IsLocalHomeomorph.isOpenEmbedding_of_injective hcl.isLocalHomeomorph hci
  let c : sphere (0 : E3) 1 × ℝ → N := fun q => (c₀ q : N)
  have hc : IsOpenEmbedding c := U.isOpen.isOpenEmbedding_subtypeVal.comp hc₀
  have hcd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c := fun q =>
    (hcl q).comp (K := 𝓡 3) (P := N) (U.isLocalDiffeomorph_val _)
  -- the smooth sphere bounds a ball
  let Ψ := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn
    (hcd.isLocalDiffeomorphOn univ) hc.injective.injOn isOpen_univ
  let f₂ : N → ℝ := fun y => (Ψ.invFun y).2
  have hf₂ : ∀ q, f₂ (c q) = q.2 := fun q => congrArg Prod.snd (Ψ.left_inv' (mem_univ q))
  have hU₂ : Ψ.target = range c := image_univ
  have hsm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₂ (range c) := by
    rw [← hU₂]
    exact contMDiff_snd.comp_contMDiffOn Ψ.contMDiffOn_invFun
  have hset : {x | x ∈ range c ∧ f₂ x = 0} = range fun u => c (u, 0) := by
    ext x
    constructor
    · rintro ⟨⟨⟨u, t⟩, rfl⟩, ht⟩
      rw [hf₂] at ht
      obtain rfl : t = 0 := ht
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨mem_range_self _, hf₂ _⟩
  have hreg : ∀ x ∈ range c, f₂ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₂ x ≠ 0 := by
    rintro _ ⟨q, rfl⟩ - h0
    have h1 := mfderiv_comp q
      ((hsm.contMDiffAt (hc.isOpen_range.mem_nhds (mem_range_self q))).mdifferentiableAt (by simp))
      ((hcd.contMDiff q).mdifferentiableAt (by simp))
    rw [show f₂ ∘ c = Prod.snd from funext hf₂, h0, mfderiv_snd] at h1
    have h2 : (1 : ℝ) = 0 := DFunLike.congr_fun h1 (0, (1 : ℝ))
    exact one_ne_zero h2
  have hZ : Nonempty ({x | x ∈ range c ∧ f₂ x = 0} ≃ₜ sphere (0 : E3) 1) :=
    ⟨(Homeomorph.setCongr hset).trans
      (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.symm⟩
  obtain ⟨Φ, -, -, hΦt, hΦS, hΦO⟩ := hb (range c) f₂ hc.isOpen_range hsm hreg
    (fun x hx => by
      obtain ⟨q, rfl⟩ := hx.1
      exact hUO (c₀ q).2) hZ
  let fB : closedBall (0 : E3) 1 → N := fun p => Φ.symm p
  have hfc : Continuous fB := Φ.continuousOn_symm.comp_continuous continuous_subtype_val
    fun p => hΦt.symm ▸ mem_univ _
  have hfi : Injective fB := fun p q h => Subtype.ext (Φ.symm.injOn
    (show (p : E3) ∈ Φ.symm.source by rw [Φ.symm_source, hΦt]; trivial)
    (show (q : E3) ∈ Φ.symm.source by rw [Φ.symm_source, hΦt]; trivial) h)
  have hfB : IsEmbedding fB := (hfc.isClosedEmbedding hfi).isEmbedding
  have hfO : range fB ⊆ O := range_subset_iff.2 fun p => hΦO (mem_image_of_mem _ p.2)
  have hfS : fB '' {p | ‖(p : E3)‖ = 1} = range fun u => c (u, 0) := by
    rw [← hset, hΦS]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, mem_sphere_zero_iff_norm.2 hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, sphere_subset_closedBall hp⟩, mem_sphere_zero_iff_norm.1 hp, rfl⟩
  have hFc : IsClosed (range fB) := (isCompact_range hfc).isClosed
  -- each side of the collar is inside the ball or off it
  have hio : IsOpen (range fB \ range fun u => c (u, 0)) := by
    have : range fB \ range (fun u => c (u, 0)) = Φ.symm '' ball 0 1 := by
      rw [← hfS, ← image_univ, ← image_sdiff hfi]
      ext y
      constructor
      · rintro ⟨p, ⟨-, hp⟩, rfl⟩
        exact ⟨p, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 p.2).lt_of_ne hp), rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, ball_subset_closedBall hv⟩,
          ⟨mem_univ _, (mem_ball_zero_iff.1 hv).ne⟩, rfl⟩
    rw [this]
    exact Φ.isOpen_image_symm_of_subset_target isOpen_ball (hΦt ▸ subset_univ _)
  have hoff : ∀ u t, t ≠ (0 : ℝ) → c (u, t) ∉ range fun u => c (u, 0) := fun u t ht ⟨v, hv⟩ =>
    ht (congrArg Prod.snd (hc.injective hv)).symm
  -- one side is off the ball, the other inside it
  obtain ⟨σ, hσ, houtσ, hinσ⟩ := exists_sides_of_ball one_pos hc.continuous.continuousOn
    hc.injective.injOn (hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)) hfB hfS
  obtain ⟨u₀⟩ : Nonempty (sphere (0 : E3) 1) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- coordinates in which the far end of that side is at infinity
  let P₀ : sphere (0 : E3) 1 × ℝ ≃ₜ ({0}ᶜ : Set E3) :=
    ((Homeomorph.refl _).prodCongr
      ((Homeomorph.mulLeft₀ σ hσ0).trans Real.expOrderIso.toHomeomorph)).trans
      (homeomorphUnitSphereProd E3).symm
  let P : sphere (0 : E3) 1 × ℝ → E3 := fun q => P₀ q
  have hP : IsOpenEmbedding P :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp P₀.isOpenEmbedding
  have hPn : ∀ q, ‖P q‖ = Real.exp (σ * q.2) := fun q => by
    show ‖Real.exp (σ * q.2) • (q.1 : E3)‖ = _
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hP0 : ∀ q, P q ≠ 0 := fun q => (P₀ q).2
  have hPsurj : ∀ x : E3, x ≠ 0 → ∃ q, P q = x := fun x hx =>
    ⟨P₀.symm ⟨x, hx⟩, congrArg Subtype.val (P₀.apply_symm_apply ⟨x, hx⟩)⟩
  let g : E3 → N := fun x => eL (invFun P x)
  have hgP : ∀ q, g (P q) = eL q := fun q => congrArg eL (leftInverse_invFun hP.injective q)
  have hgc : ContinuousOn g {0}ᶜ := continuousOn_iff_continuous_domRestrict.2
    ((heL.continuous.comp P₀.symm.continuous).congr fun x => by
      conv_rhs => rw [← P₀.apply_symm_apply x]
      exact (hgP _).symm)
  have hgi : InjOn g {0}ᶜ := fun x hx y hy h => by
    obtain ⟨q, rfl⟩ := hPsurj x hx
    obtain ⟨q', rfl⟩ := hPsurj y hy
    rw [hgP, hgP] at h
    rw [heL.injective h]
  let κ : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → E3 := fun q => P (eU.symm (c₀ (q.1, (q.2 : ℝ))))
  have hκ : IsOpenEmbedding κ := hP.comp (eU.symm.isOpenEmbedding.comp (hc₀.comp
    ((IsOpenEmbedding.id).prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)))
  have hgκ : ∀ q, g (κ q) = c (q.1, (q.2 : ℝ)) := fun q => by
    show g (P _) = (c₀ _ : N)
    rw [hgP]
    exact congrArg Subtype.val (eU.apply_symm_apply (c₀ (q.1, (q.2 : ℝ))))
  obtain ⟨B, hBc, hBfr, hBi, hBo, -, φ, hφ⟩ := exists_ball_of_collar one_lt_rank hκ
  -- the height on space
  let G₀ : E3 → ℝ := fun x => if x = 0 then -1 else σ * H (eU (invFun P x))
  have hG₀P : ∀ q, G₀ (P q) = σ * H (eU q) := fun q => by
    simp [G₀, hP0, leftInverse_invFun hP.injective q]
  have hG₀near : ∀ x, ‖x‖ < Real.exp (-R) → G₀ x = -1 := fun x hx => by
    by_cases h : x = 0
    · simp [G₀, h]
    obtain ⟨⟨u, t⟩, rfl⟩ := hPsurj x h
    rw [hPn, Real.exp_lt_exp] at hx
    rw [hG₀P]
    rcases hσ with rfl | rfl
    · rw [(hend u t).1 (by linarith)]; norm_num
    · rw [(hend u t).2 (by linarith)]; norm_num
  have hG₀far : ∀ x, Real.exp R ≤ ‖x‖ → G₀ x = 1 := fun x hx => by
    obtain ⟨⟨u, t⟩, rfl⟩ := hPsurj x fun h => by
      rw [h, norm_zero] at hx
      exact absurd hx (Real.exp_pos R).not_ge
    rw [hPn, Real.exp_le_exp] at hx
    rw [hG₀P]
    rcases hσ with rfl | rfl
    · rw [(hend u t).2 (by linarith)]; norm_num
    · rw [(hend u t).1 (by linarith)]; norm_num
  have hG₀c : Continuous G₀ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : ‖x‖ < Real.exp (-R)
    · exact (continuousAt_const (y := (-1 : ℝ))).congr (Filter.EventuallyEq.symm
        (Filter.eventually_of_mem
          ((isOpen_lt continuous_norm continuous_const).mem_nhds hx) hG₀near))
    · obtain ⟨q, rfl⟩ := hPsurj x fun h => hx (h ▸ by simpa using Real.exp_pos (-R))
      refine hP.continuousAt_iff.1 ?_
      rw [show G₀ ∘ P = fun q => σ * H (eU q) from funext hG₀P]
      exact (continuous_const.mul (hH.comp eU.continuous)).continuousAt
  have hfr0 : ∀ x, G₀ x = 0 ↔ x ∈ frontier B := fun x => by
    rw [hBfr]
    constructor
    · intro hx
      obtain ⟨q, rfl⟩ := hPsurj x fun h => by simp [G₀, h] at hx
      rw [hG₀P, mul_eq_zero, or_iff_right hσ0] at hx
      obtain ⟨u, hu⟩ := hzero.le hx
      exact ⟨u, congrArg P ((eU.symm_apply_eq).2 hu)⟩
    · rintro ⟨u, rfl⟩
      rw [hG₀P]
      simp [(hc0 u 0).2 rfl]
  obtain ⟨M, hM⟩ := hBc.isBounded.subset_closedBall 0
  obtain ⟨x₁, hx₁⟩ : ∃ x : E3, ‖x‖ = |M| + Real.exp R + 1 :=
    ⟨EuclideanSpace.single 0 (|M| + Real.exp R + 1), by
      rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]⟩
  have hx₁B : x₁ ∉ B := fun h => by
    linarith [mem_closedBall_zero_iff.1 (hM h), le_abs_self M, Real.exp_pos R]
  have hx₁G : G₀ x₁ = 1 := hG₀far x₁ (by linarith [abs_nonneg M, Real.exp_pos R])
  have hposB : ∀ x ∉ B, 0 < G₀ x := fun x hx => by
    by_contra hle
    obtain ⟨y, hy, hy0⟩ := hBo.intermediate_value hx hx₁B hG₀c.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hle, hx₁G ▸ zero_le_one⟩)
    exact hy (hBc.isClosed.frontier_subset ((hfr0 y).1 hy0))
  have h0B : (0 : E3) ∈ interior B := by
    by_contra h
    have h0 : G₀ 0 = -1 := by simp [G₀]
    by_cases h' : (0 : E3) ∈ B
    · have := (hfr0 0).2 ⟨subset_closure h', h⟩
      rw [h0] at this
      norm_num at this
    · have := hposB 0 h'
      rw [h0] at this
      norm_num at this
  have hfB' : fB '' {p | ‖(p : E3)‖ = 1} = g '' frontier B := by
    rw [hfS, hBfr, ← range_comp]
    exact congrArg range (funext fun u => (hgκ (u, ⟨0, by simp⟩)).symm)
  -- a point on each side of the frontier near the collar
  have hnear : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∃ (v : sphere (0 : E3) 1) (t : Ioo (-1 : ℝ) 1),
        0 < s * (t : ℝ) ∧ 0 < s * σ * G₀ (κ (v, t)) := fun s hs => by
    refine ⟨u₀, ⟨s / 2, by rcases hs with rfl | rfl <;> norm_num⟩, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> norm_num
    · rw [hG₀P, eU.apply_symm_apply, show s * σ * (σ * H (c₀ (u₀, s / 2))) =
        s * H (c₀ (u₀, s / 2)) by rw [mul_assoc, ← mul_assoc σ, hσσ, one_mul]]
      rcases hs with rfl | rfl
      · simpa using (hpos u₀ (1 / 2)).2 (by norm_num)
      · rcases lt_trichotomy (H (c₀ (u₀, -1 / 2))) 0 with h | h | h
        · linarith
        · exact absurd ((hc0 _ _).1 h) (by norm_num)
        · exact absurd ((hpos _ _).1 h) (by norm_num)
  obtain ⟨v, t, ht, hvt⟩ := hnear σ hσ
  obtain ⟨w, s, hs, hws⟩ := hnear (-σ) (by rcases hσ with rfl | rfl <;> norm_num)
  rw [hσσ, one_mul] at hvt
  rw [neg_mul, hσσ, neg_one_mul, neg_pos] at hws
  have hgo : ∀ x, x ≠ 0 → g x ∈ range (fun u => c (u, 0)) → x ∈ frontier B := fun x hx h => by
    rw [← hfS, hfB'] at h
    obtain ⟨y, hy, e'⟩ := h
    have hy0 : y ≠ 0 := fun e'' => hy.2 (e''.symm ▸ h0B)
    exact hgi hy0 hx e' ▸ hy
  have hne : ∀ x ∉ B, x ≠ 0 := fun x hx h => hx (h ▸ interior_subset h0B)
  have hout : ∀ x ∉ B, g x ∉ range fB := by
    have hB' : IsPreconnected (g '' Bᶜ) := hBo.image g (hgc.mono fun x hx => hne x hx)
    rcases hB'.subset_or_subset hio hFc.isOpen_compl (disjoint_compl_right.mono_left sdiff_subset)
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact (em (g x ∈ range fB)).imp
          (fun h => ⟨h, fun h' => hx (hBc.isClosed.frontier_subset (hgo x (hne x hx) h'))⟩) id)
      with h | h
    · exfalso
      have hvB : κ (v, t) ∉ interior B := fun hi => by
        have hconn : G₀ (κ (v, t)) ≤ 0 := by
          by_contra hlt
          obtain ⟨y, hy, hy0⟩ := hBi.intermediate_value
            h0B hi hG₀c.continuousOn (show (0 : ℝ) ∈ Icc (G₀ 0) _ from
              ⟨by simp [G₀], (not_le.1 hlt).le⟩)
          exact ((hfr0 y).1 hy0).2 hy
        linarith
      have hvB' : κ (v, t) ∉ B := fun hB => by
        have := (hfr0 _).2 ⟨subset_closure hB, hvB⟩
        linarith
      have := (h ⟨κ (v, t), hvB', rfl⟩).1
      rw [hgκ] at this
      exact houtσ v t (abs_lt.2 t.2) ht this
    · exact fun x hx => h ⟨x, hx, rfl⟩
  obtain ⟨G, hG, hGB, hGg⟩ := exists_isOpenEmbedding_of_ball hgc hgi hBc h0B φ hφ hfB hfB' hout
  -- the ball and the outside cover the bicollar
  have hin : ∀ x ∈ interior B, x ≠ 0 → g x ∈ range fB := by
    have hW : IsPreconnected (interior B \ {0}) := by
      let k : E3 → E3 := fun x => (φ.symm ⟨(Homeomorph.unitBall x : E3),
        ball_subset_closedBall (Homeomorph.unitBall x).2⟩ : E3)
      have hkc : Continuous k := by fun_prop
      have hki : Injective k := fun x y h => Homeomorph.unitBall.injective (Subtype.ext
        (Subtype.mk.inj (φ.symm.injective (Subtype.ext h))))
      have hkr : range k = interior B := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          by_contra hi
          have hmem := (φ.symm ⟨(Homeomorph.unitBall y : E3),
            ball_subset_closedBall (Homeomorph.unitBall y).2⟩).2
          have h1 := (hφ _).2 (show k y ∈ frontier B from ⟨subset_closure hmem, hi⟩)
          rw [show φ ⟨k y, hmem⟩ = _ from φ.apply_symm_apply _] at h1
          exact (mem_ball_zero_iff.1 (Homeomorph.unitBall y).2).ne h1
        · intro hx
          have hlt : ‖(φ ⟨x, interior_subset hx⟩ : E3)‖ < 1 :=
            (mem_closedBall_zero_iff.1 (φ _).2).lt_of_ne fun h => ((hφ _).1 h).2 hx
          refine ⟨Homeomorph.unitBall.symm ⟨_, mem_ball_zero_iff.2 hlt⟩, ?_⟩
          simp [k]
      obtain ⟨y, hy⟩ := hkr.ge h0B
      have : k '' {y}ᶜ = interior B \ {0} := by
        rw [image_compl_eq_range_sdiff_image hki, hkr, image_singleton, hy]
      rw [← this]
      exact (isConnected_compl_singleton_of_one_lt_rank one_lt_rank y).isPreconnected.image k
        hkc.continuousOn
    have hwB : κ (w, s) ∈ interior B \ {0} := by
      refine ⟨?_, hP0 _⟩
      have hwB' : κ (w, s) ∈ B := by
        by_contra h
        linarith [hposB _ h]
      by_contra hi
      have := (hfr0 _).2 ⟨subset_closure hwB', hi⟩
      linarith
    intro x hx hx0
    refine ((hW.image g (hgc.mono fun y hy => hy.2)).subset_left_of_subset_union hio
      hFc.isOpen_compl (disjoint_compl_right.mono_left sdiff_subset) ?_
      ⟨_, mem_image_of_mem g hwB, ?_⟩ (mem_image_of_mem g ⟨hx, hx0⟩)).1
    · rintro _ ⟨y, hy, rfl⟩
      exact (em (g y ∈ range fB)).imp (fun h => ⟨h, fun h' => (hgo y hy.2 h').2 hy.1⟩) id
    · rw [hgκ]
      refine ⟨hinσ w s (abs_lt.2 s.2) (by linarith), hoff _ _ fun h0 => ?_⟩
      simp only at h0
      rw [h0, mul_zero] at hs
      exact lt_irrefl _ hs
  have hGO : range G ⊆ O := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ B
    · exact hfO (hGB.le (mem_image_of_mem G hx))
    · obtain ⟨q, rfl⟩ := hPsurj x (hne x hx)
      rw [hGg _ hx, hgP]
      exact hUO (mem_range_self q)
  have heG : range e ⊆ range G := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨q', hq'⟩ := ((Homeomorph.refl _).prodCongr line).surjective q
    have heq : e q = g (P q') := by rw [hgP, ← hq']; rfl
    rw [heq]
    by_cases hx : P q' ∈ B
    · refine image_subset_range _ _ (hGB.ge ?_)
      by_cases hi : P q' ∈ interior B
      · exact hin _ hi (hP0 _)
      · exact image_subset_range _ _ (hfB'.ge (mem_image_of_mem g ⟨subset_closure hx, hi⟩))
    · exact ⟨_, hGg _ hx⟩
  -- Brown's theorem in those coordinates
  let κ₂ : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → E3 := fun q =>
    hG.isEmbedding.toHomeomorph.symm ⟨e q, heG (mem_range_self q)⟩
  have hκ₂ : IsOpenEmbedding κ₂ := hG.isEmbedding.toHomeomorph.symm.isOpenEmbedding.comp
    ⟨he.isEmbedding.codRestrict _ _, by
      have : range (Set.codRestrict e (range G) fun q => heG (mem_range_self q)) =
          Subtype.val ⁻¹' range e := range_codRestrict _
      exact this ▸ he.isOpen_range.preimage continuous_subtype_val⟩
  have hGκ₂ : ∀ q, G (κ₂ q) = e q := fun q => congrArg Subtype.val
    (hG.isEmbedding.toHomeomorph.apply_symm_apply ⟨e q, heG (mem_range_self q)⟩)
  obtain ⟨A, hAc, hAfr, -, -, -, ψA, hψA⟩ := exists_ball_of_collar one_lt_rank hκ₂
  refine ⟨fun p => G (ψA.symm p), hG.isEmbedding.comp
    (IsEmbedding.subtypeVal.comp ψA.symm.isEmbedding),
    (range_subset_iff.2 fun p => hGO (mem_range_self _)), ?_⟩
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    have := (hψA (ψA.symm p)).1 (by rw [ψA.apply_symm_apply]; exact hp)
    obtain ⟨u, hu⟩ := hAfr.le this
    exact ⟨u, (hGκ₂ _).symm.trans (congrArg G hu)⟩
  · rintro ⟨u, rfl⟩
    have hmem := hAfr.ge (mem_range_self u)
    refine ⟨ψA ⟨_, hAc.isClosed.frontier_subset hmem⟩, (hψA _).2 hmem, ?_⟩
    simp only [ψA.symm_apply_apply, hGκ₂]

end Chartwise

end Canon

end
