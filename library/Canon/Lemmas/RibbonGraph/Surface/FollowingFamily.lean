/-
Families of maps of space that follow, near a time, a smooth family of maps of a diagram.
-/
import Canon.Lemmas.Manifold.ImmersionExtension
import Canon.Lemmas.RibbonGraph.Surface.FigureFrame
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch
import Canon.Lemmas.RibbonGraph.Surface.Motion

/-!
# Following a family of maps of a diagram

Let `F t` be a smooth family of maps of a neighbourhood of a diagram `S`, which at a time `a`
carries `S`, injectively, onto a diagram; the differential of `F a` need not be invertible. A
family `G t` of maps of `M × ℝ` follows `F` from the time `a` when `G a` is the identity and `G t`
carries the image of each point of `S` under `F a`, with the vectors of the figure there, to
those under `F t`. Near each image point such a family exists: where `F a` is a local
diffeomorphism it is `F t` after the inverse of `F a`, and elsewhere the patch of a ribbon or of
a coupon is immersed by `F a` and its motion extends.

## Main definitions

* `RibbonGraphB.SurfaceDiagram.Follows`: a family follows another from a time.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_follows_at`: local existence.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

/-- On the open set `D` of times and points the smooth family `G` follows the family `F` of maps
of the diagram `S` from the time `a`: it is the identity at the time `a`, and at a time `t` it
carries the image under `F a` of each point of `S`, and of the two vectors of the figure there,
to the image under `F t`. -/
structure Follows (S : SurfaceDiagram U A B) (F : ℝ → M × ℝ → M × ℝ) (a : ℝ)
    (D : Set (ℝ × M × ℝ)) (G : ℝ → M × ℝ → M × ℝ) : Prop where
  isOpen : IsOpen D
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
    (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => G z.1 z.2) D
  apply_self : ∀ y, (a, y) ∈ D → G a y = y
  apply_point : ∀ t, ∀ x ∈ S.support, (t, F a x) ∈ D → G t (F a x) = F t x
  apply_vectors : ∀ t, ∀ z ∈ S.figure.1, (t, F a z.1) ∈ D →
    spaceMapDeriv (G t) (F a z.1) (spaceMapDeriv (F a) z.1 z.2.1) =
        spaceMapDeriv (F t) z.1 z.2.1 ∧
      spaceMapDeriv (G t) (F a z.1) (spaceMapDeriv (F a) z.1 z.2.2.1) =
        spaceMapDeriv (F t) z.1 z.2.2.1

/-- Each map of a following family is differentiable at the points of its domain. -/
theorem Follows.mdifferentiableAt {S : SurfaceDiagram U A B} {F G : ℝ → M × ℝ → M × ℝ} {a : ℝ}
    {D : Set (ℝ × M × ℝ)} (h : S.Follows F a D G) {t : ℝ} {y : M × ℝ} (hy : (t, y) ∈ D) :
    MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (G t) y :=
  (contMDiffAt_family h.isOpen h.contMDiffOn hy).self_of_nhds.mdifferentiableAt (by simp)

variable [T2Space M] (S : SurfaceDiagram U A B) {F : ℝ → M × ℝ → M × ℝ} {W : Set (M × ℝ)}
  {a : ℝ}

omit [T2Space M] in
/-- Every point of a ribbon is a point of the figure. -/
theorem exists_mem_figure_of_strand (r : Fin S.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ z ∈ S.figure.1, z.1 = S.strand r s :=
  ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- A map that is injective on a diagram sends only nearby points of it near a given image. -/
theorem exists_nhds_image {Φ : M × ℝ → M × ℝ} (hc : ContinuousOn Φ S.support)
    (hinj : InjOn Φ S.support) {x₀ : M × ℝ} (hx₀ : x₀ ∈ S.support) {O : Set (M × ℝ)}
    (hO : O ∈ 𝓝 x₀) :
    ∃ O' : Set (M × ℝ), IsOpen O' ∧ Φ x₀ ∈ O' ∧ ∀ x ∈ S.support, Φ x ∈ O' → x ∈ O := by
  have hK : IsClosed (Φ '' (S.support \ interior O)) :=
    ((S.isCompact_support.diff isOpen_interior).image_of_continuousOn
      (hc.mono sdiff_subset)).isClosed
  refine ⟨(Φ '' (S.support \ interior O))ᶜ, hK.isOpen_compl, ?_, fun x hx hxO => ?_⟩
  · rintro ⟨x, hx, hxx⟩
    exact hx.2 (hinj hx.1 hx₀ hxx ▸ mem_interior_iff_mem_nhds.2 hO)
  · by_contra hxn
    exact hxO ⟨x, ⟨hx, fun h => hxn (interior_subset h)⟩, rfl⟩

section

variable (hW : IsOpen W) (hSW : S.support ⊆ W)
  (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
    (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => F z.1 z.2) (univ ×ˢ W))
  (hinj : InjOn (F a) S.support)

include hW hSW hF hinj

/-- Where the map at the time `a` is a local diffeomorphism, the family after its inverse
follows. -/
theorem exists_follows_of_det3_pos {x₀ : M × ℝ} (hx₀ : x₀ ∈ S.support)
    (hdet : 0 < det3 (spaceMapCLM (F a) x₀ (1, 0, 0)) (spaceMapCLM (F a) x₀ (0, 1, 0))
      (spaceMapCLM (F a) x₀ (0, 0, 1))) :
    ∃ D G, S.Follows F a D G ∧ (a, F a x₀) ∈ D := by
  have hO := isOpen_univ.prod hW (s := (univ : Set ℝ))
  have hsm := contMDiffAt_family hO hF (p := a) (q := x₀) ⟨mem_univ _, hSW hx₀⟩
  have hloc : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (F a) x₀ :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hsm
      (bijective_mfderiv_of_det3_pos (hsm.self_of_nhds.mdifferentiableAt (by simp)) hdet)
  set inv := hloc.localInverse with hinv
  have hTo : IsOpen inv.target := inv.open_target
  obtain ⟨O', hO'o, hO'x, hO'⟩ := S.exists_nhds_image
    (hF.continuousOn.comp (Continuous.prodMk_right a).continuousOn
      fun x hx => ⟨mem_univ _, hSW hx⟩) hinj hx₀
    ((hTo.inter hW).mem_nhds ⟨hloc.localInverse_mem_target, hSW hx₀⟩)
  set Y : Set (M × ℝ) := inv.source ∩ inv ⁻¹' W ∩ O' with hY
  have hYo : IsOpen Y :=
    (hloc.localInverse_contMDiffOn.continuousOn.isOpen_inter_preimage
      hloc.localInverse_open_source hW).inter hO'o
  refine ⟨univ ×ˢ Y, fun t y => F t (inv y), ⟨isOpen_univ.prod hYo, ?_, ?_, ?_, ?_⟩,
    mem_univ _, ⟨hloc.localInverse_mem_source, ?_⟩, hO'x⟩
  · exact hF.comp (contMDiffOn_fst.prodMk (hloc.localInverse_contMDiffOn.comp contMDiffOn_snd
      fun z hz => hz.2.1.1)) fun z hz => ⟨mem_univ _, hz.2.1.2⟩
  · exact fun y hy => hloc.localInverse_right_inv hy.2.1.1
  · intro t x hx hy
    show F t (inv (F a x)) = F t x
    rw [hloc.localInverse_left_inv (hO' x hx hy.2.2).1]
  · intro t z hz hy
    obtain ⟨hzT, hzW⟩ := hO' _ (S.fst_mem_support_of_mem_figure hz) hy.2.2
    have key : ∀ v, spaceMapDeriv (fun y => F t (inv y)) (F a z.1) (spaceMapDeriv (F a) z.1 v) =
        spaceMapDeriv (F t) z.1 v := by
      intro v
      have h1 : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
          (fun y => F t (inv y)) (F a z.1) :=
        (((contMDiffAt_family hO hF (p := t) (q := inv (F a z.1))
          ⟨mem_univ _, hy.2.1.2⟩).self_of_nhds.comp _
          (hloc.localInverse_contMDiffOn.contMDiffAt
            (hloc.localInverse_open_source.mem_nhds hy.2.1.1)))).mdifferentiableAt (by simp)
      rw [← spaceMapDeriv_comp h1
        ((contMDiffAt_family hO hF (p := a) (q := z.1) ⟨mem_univ _, hzW⟩).self_of_nhds.mdifferentiableAt
          (by simp))]
      exact spaceMapDeriv_congr ((hTo.eventually_mem hzT).mono fun y hy =>
        congrArg (F t) (hloc.localInverse_left_inv hy)) v
    exact ⟨key _, key _⟩
  · show inv (F a x₀) ∈ W
    rw [hloc.localInverse_left_inv hloc.localInverse_mem_target]
    exact hSW hx₀

/-- Where a patch through a point of the diagram carries the nearby points of the diagram and
their vectors and is immersed by the map at the time `a`, the extension of its motion follows. -/
theorem exists_follows_of_patch {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] {P : Q → M × ℝ} {OP : Set Q} (hOP : IsOpen OP)
    (hP : ContMDiffOn 𝓘(ℝ, Q) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ P OP) {p₀ : Q} (hp₀ : p₀ ∈ OP)
    (hx₀ : P p₀ ∈ S.support)
    (hinjd : Injective (spaceDeriv (fun p => F a (P p)) p₀))
    (hcover : ∀ Q₀ : Set Q, IsOpen Q₀ → p₀ ∈ Q₀ → ∀ᶠ x in 𝓝 (P p₀),
      (x ∈ S.support → ∃ p ∈ Q₀, P p = x) ∧
        ∀ z ∈ S.figure.1, z.1 = x → ∃ p ∈ Q₀, P p = x ∧
          z.2.1 ∈ range (spaceDeriv P p) ∧ z.2.2.1 ∈ range (spaceDeriv P p)) :
    ∃ D G, S.Follows F a D G ∧ (a, F a (P p₀)) ∈ D := by
  set O : Set (ℝ × Q) := univ ×ˢ OP ∩ (fun z => P z.2) ⁻¹' W with hOdef
  have hPc : ContinuousOn (fun z : ℝ × Q => P z.2) (univ ×ˢ OP) :=
    hP.continuousOn.comp continuous_snd.continuousOn fun z hz => hz.2
  have hO : IsOpen O := hPc.isOpen_inter_preimage (isOpen_univ.prod hOP) hW
  have hR : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Q)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × Q => F z.1 (P z.2)) O :=
    hF.comp (contMDiffOn_fst.prodMk (hP.comp contMDiffOn_snd fun z hz => hz.1.2))
      fun z hz => ⟨mem_univ _, hz.2⟩
  have hOW := isOpen_univ.prod hW (s := (univ : Set ℝ))
  have hPd : ∀ p ∈ OP, MDifferentiableAt 𝓘(ℝ, Q) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) P p := fun p hp =>
    (hP.contMDiffAt (hOP.mem_nhds hp)).mdifferentiableAt (by simp)
  have hFd : ∀ t, ∀ x ∈ W, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (F t) x := fun t x hx =>
    (contMDiffAt_family hOW hF (p := t) (q := x) ⟨mem_univ _, hx⟩).self_of_nhds.mdifferentiableAt
      (by simp)
  obtain ⟨D₀, G, Q₀, hD₀, hy₀, hQ₀, hpQ, hG, hGa, hGe⟩ :=
    Manifold.exists_family_extending_immersion (R := fun t p => F t (P p)) hO hR (a := a)
      (p₀ := p₀) ⟨⟨mem_univ _, hp₀⟩, hSW hx₀⟩ (fun u v huv => hinjd (by
        have hd : MDifferentiableAt 𝓘(ℝ, Q) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
            (fun p => F a (P p)) p₀ := (hFd a _ (hSW hx₀)).comp p₀ (hPd _ hp₀)
        exact (spaceDeriv_eq_mfderiv hd u).trans ((congrArg
          (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ) huv).trans (spaceDeriv_eq_mfderiv hd v).symm)))
  obtain ⟨O', hO'o, hO'x, hO'⟩ := S.exists_nhds_image
    (hF.continuousOn.comp (Continuous.prodMk_right a).continuousOn
      fun x hx => ⟨mem_univ _, hSW hx⟩) hinj hx₀ (hcover Q₀ hQ₀ hpQ)
  refine ⟨D₀ ∩ univ ×ˢ O', G, ⟨hD₀.inter (isOpen_univ.prod hO'o), hG.mono inter_subset_left,
    fun y hy => hGa y hy.1, ?_, ?_⟩, hy₀, mem_univ _, hO'x⟩
  · intro t x hx hy
    obtain ⟨p, hp, rfl⟩ := (hO' x hx hy.2.2).1 hx
    exact ((hGe p hp).2 t hy.1).2
  · intro t z hz hy
    obtain ⟨p, hp, hpx, ⟨w, hw⟩, w', hw'⟩ :=
      (hO' _ (S.fst_mem_support_of_mem_figure hz) hy.2.2).2 z hz rfl
    obtain ⟨hpO, hpe⟩ := hGe p hp
    have key : ∀ w, spaceMapDeriv (G t) (F a z.1) (spaceMapDeriv (F a) z.1 (spaceDeriv P p w)) =
        spaceMapDeriv (F t) z.1 (spaceDeriv P p w) := by
      intro w
      have hev : ∀ᶠ q in 𝓝 p, G t (F a (P q)) = F t (P q) := by
        have hcO : ContinuousAt (fun q => F a (P q)) p :=
          (hFd a _ hpO.2).continuousAt.comp (hPd _ hpO.1.2).continuousAt
        have h2 : Filter.Tendsto (fun q => (t, F a (P q))) (𝓝 p) (𝓝 (t, F a (P p))) :=
          ((continuous_const.prodMk continuous_id).tendsto _).comp hcO
        filter_upwards [hQ₀.eventually_mem hp,
          h2.eventually (hD₀.mem_nhds (hpx.symm ▸ hy.1))] with q hq hqD
        exact ((hGe q hq).2 t hqD).2
      have hg : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
          (G t) (F a (P p)) :=
        (contMDiffAt_family hD₀ hG (hpx.symm ▸ hy.1)).self_of_nhds.mdifferentiableAt (by simp)
      rw [← hpx]
      simp only [← spaceMapCLM_apply]
      rw [← spaceDeriv_comp_space (hFd a _ hpO.2) (hPd _ hpO.1.2),
        ← spaceDeriv_comp_space (hFd t _ ((hpe t (hpx.symm ▸ hy.1)).1.2)) (hPd _ hpO.1.2),
        ← spaceDeriv_comp_space (g := fun q => F a (P q)) hg ((hFd a _ hpO.2).comp p (hPd _ hpO.1.2))]
      exact spaceDeriv_congr hev w
    exact ⟨hw ▸ key w, hw' ▸ key w'⟩

/-- At a point of the coupons that lies on no ribbon the motion of the coupon is followed. -/
theorem exists_follows_of_plaque {E : SurfaceDiagram U A B}
    (hE : E.figure = S.figure.mapSpace (F a)) {c : Fin S.graph.coupons} {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ unitSquare) (hz₀ : ∀ z ∈ S.figure.1, z.1 ≠ S.plaque c q₀) :
    ∃ D G, S.Follows F a D G ∧ (a, F a (S.plaque c q₀)) ∈ D := by
  have hmem : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ∈ S.support := fun c q hq =>
    Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  have hFd : ∀ c, ∀ q ∈ unitSquare, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (F a) (S.plaque c q) := fun c q hq =>
    (contMDiffAt_family (isOpen_univ.prod hW) hF (p := a)
      (show (a, S.plaque c q) ∈ (univ : Set ℝ) ×ˢ W from
        ⟨mem_univ _, hSW (hmem c q hq)⟩)).self_of_nhds.mdifferentiableAt (by simp)
  refine S.exists_follows_of_patch hW hSW hF hinj isOpen_univ
    (S.contMDiff_plaque c).contMDiffOn (mem_univ q₀) (hmem c q₀ hq₀) ?_ fun Q₀ hQ₀ hqQ => ?_
  · obtain ⟨c', hc'⟩ := exists_plaque_map_of_figure_eq hE c fun q hq => hFd c q hq
    have e : spaceDeriv (fun q => F a (S.plaque c q)) q₀ = spaceDeriv (E.plaque c') q₀ :=
      funext fun v => (spaceDeriv_comp_space (hFd c q₀ hq₀)
        ((S.contMDiff_plaque c).mdifferentiableAt (by simp)) v).trans ((hc' q₀ hq₀).2 v).symm
    rw [e]
    exact E.plaque_immersion c' q₀ hq₀
  · -- the ribbons and the other squares keep away
    have hZ : IsClosed ((⋃ r, S.strand r '' Icc 0 1) ∪ (⋃ c' ∈ {c' | c' ≠ c}, S.plaque c' ''
        unitSquare) ∪ S.plaque c '' (unitSquare \ Q₀)) :=
      ((isClosed_iUnion_of_finite fun r =>
        (isCompact_Icc.image (S.contMDiff_strand r).continuous).isClosed).union
        ((Set.toFinite _).isClosed_biUnion fun c' _ =>
          ((isCompact_Icc.prod isCompact_Icc).image
            (S.contMDiff_plaque c').continuous).isClosed)).union
        (((isCompact_Icc.prod isCompact_Icc).diff hQ₀).image
          (S.contMDiff_plaque c).continuous).isClosed
    have hnot : S.plaque c q₀ ∉ ((⋃ r, S.strand r '' Icc 0 1) ∪ (⋃ c' ∈ {c' | c' ≠ c},
        S.plaque c' '' unitSquare) ∪ S.plaque c '' (unitSquare \ Q₀)) := by
      rintro ((h | h) | ⟨q, hq, h⟩)
      · obtain ⟨r, s, hs, h⟩ := mem_iUnion.1 h
        obtain ⟨z, hz, hzs⟩ := S.exists_mem_figure_of_strand r hs
        exact hz₀ z hz (hzs.trans h)
      · obtain ⟨c', hc', q, hq, h⟩ := mem_iUnion₂.1 h
        exact hc' (S.plaque_injective c' c q q₀ hq hq₀ h).1
      · exact hq.2 ((S.plaque_injective c c q q₀ hq.1 hq₀ h).2.symm ▸ hqQ)
    filter_upwards [hZ.isOpen_compl.mem_nhds hnot] with x hx
    refine ⟨?_, fun z hz hzx => ?_⟩
    · rintro (h | h)
      · exact absurd (Or.inl (Or.inl h)) hx
      · obtain ⟨c', q, hq, rfl⟩ := mem_iUnion.1 h
        by_cases hcc : c' = c
        · subst hcc
          exact ⟨q, by_contra fun h' => hx (Or.inr ⟨q, ⟨hq, h'⟩, rfl⟩), rfl⟩
        · exact (hx (Or.inl (Or.inr (mem_iUnion₂.2 ⟨c', hcc, q, hq, rfl⟩)))).elim
    · obtain ⟨r, s, hs, α, hα, β, hβ, w, rfl⟩ := hz
      exact (hx (Or.inl (Or.inl (mem_iUnion.2 ⟨r, s, hs, hzx⟩)))).elim

/-- At a point of a ribbon that lies on no coupon the motion of the ribbon is followed. -/
theorem exists_follows_of_strand {E : SurfaceDiagram U A B}
    (hE : E.figure = S.figure.mapSpace (F a)) {r : Fin S.graph.ribbons} {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hc₀ : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ≠ S.strand r s₀) :
    ∃ D G, S.Follows F a D G ∧ (a, F a (S.strand r s₀)) ∈ D := by
  obtain ⟨O, P, hO, hmem, hP, hPc⟩ := exists_ribbon_patch (S.contMDiff_strand r)
    (S.framing_contMDiff r).1 (S.framing_contMDiff r).2 s₀
  have hx₀ : S.strand r s₀ ∈ S.support := Or.inl (mem_iUnion.2 ⟨r, s₀, hs₀, rfl⟩)
  obtain ⟨hP₀, hD₀⟩ := hPc s₀ hmem
  have hFd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (F a) (P (s₀, 0)) := by
    rw [hP₀]
    exact (contMDiffAt_family (isOpen_univ.prod hW) hF (p := a)
      (show (a, S.strand r s₀) ∈ (univ : Set ℝ) ×ˢ W from
        ⟨mem_univ _, hSW hx₀⟩)).self_of_nhds.mdifferentiableAt (by simp)
  rw [← hP₀]
  refine S.exists_follows_of_patch hW hSW hF hinj hO hP hmem (hP₀.symm ▸ hx₀) ?_
    fun Q₀ hQ₀ hpQ => ?_
  · -- the velocity and the framing are carried to independent vectors
    have hli := linearIndependent_map_of_figure_eq hE
      (z := (S.strand r s₀, ((1 : ℝ) * outward (S.graph.dir r)) • spaceDeriv (S.strand r) s₀ 1,
        (1 : ℝ) • S.framing r s₀ + (0 : ℝ) • spaceDeriv (S.strand r) s₀ 1, S.colouring.ribbon r))
      ⟨r, s₀, hs₀, 1, one_pos, 1, one_pos, 0, rfl⟩
    simp only [one_mul, one_smul, zero_smul, add_zero, spaceMapDeriv_smul] at hli
    rw [LinearIndependent.pair_iff] at hli
    have ho : outward (S.graph.dir r) ≠ 0 := by cases S.graph.dir r <;> norm_num [outward]
    intro u v huv
    have hPd := (hP.contMDiffAt (hO.mem_nhds hmem)).mdifferentiableAt (n := ∞) (by simp)
    rw [spaceDeriv_comp_space hFd hPd, spaceDeriv_comp_space hFd hPd, hD₀ u.1 u.2, hD₀ v.1 v.2,
      hP₀, map_add, map_add, map_smul, map_smul, map_smul, map_smul] at huv
    obtain ⟨h1, h2⟩ := hli ((u.1 - v.1) / outward (S.graph.dir r)) (u.2 - v.2) (by
      rw [smul_smul, div_mul_cancel₀ _ ho]
      simp only [← spaceMapCLM_apply, sub_smul]
      rw [sub_add_sub_comm, huv, sub_self])
    exact Prod.ext (sub_eq_zero.1 ((div_eq_zero_iff.1 h1).resolve_right ho)) (sub_eq_zero.1 h2)
  · set N₁ : Set ℝ := (fun s => (s, (0 : ℝ))) ⁻¹' (Q₀ ∩ O) with hN₁
    have hN₁o : IsOpen N₁ := (hQ₀.inter hO).preimage (continuous_id.prodMk continuous_const)
    set N₂ : Set ℝ := N₁ ∪ {s | S.graph.annular r = true ∧ (s + 1 ∈ N₁ ∨ s - 1 ∈ N₁)} with hN₂
    have hN₂o : IsOpen N₂ := by
      by_cases han : S.graph.annular r = true
      · have e : N₂ = N₁ ∪ ((fun s => s + 1) ⁻¹' N₁ ∪ (fun s => s - 1) ⁻¹' N₁) := by
          ext s
          simp [hN₂, han]
        rw [e]
        exact hN₁o.union ((hN₁o.preimage (continuous_id.add continuous_const)).union
          (hN₁o.preimage (continuous_id.sub continuous_const)))
      · have e : N₂ = N₁ := by
          ext s
          simp [hN₂, han]
        rw [e]
        exact hN₁o
    set Z : Set (M × ℝ) := (⋃ c, S.plaque c '' unitSquare) ∪
      (⋃ r' ∈ {r' | r' ≠ r}, S.strand r' '' Icc 0 1) ∪ S.strand r '' (Icc 0 1 \ N₂) with hZdef
    have hZ : IsClosed Z :=
      ((isClosed_iUnion_of_finite fun c => ((isCompact_Icc.prod isCompact_Icc).image
        (S.contMDiff_plaque c).continuous).isClosed).union
        ((Set.toFinite _).isClosed_biUnion fun r' _ =>
          (isCompact_Icc.image (S.contMDiff_strand r').continuous).isClosed)).union
        ((isCompact_Icc.diff hN₂o).image (S.contMDiff_strand r).continuous).isClosed
    have hnot : P (s₀, 0) ∉ Z := by
      rw [hP₀]
      rintro ((h | h) | ⟨s, hs, h⟩)
      · obtain ⟨c, q, hq, h⟩ := mem_iUnion.1 h
        exact hc₀ c q hq h
      · obtain ⟨r', hr', s, hs, h⟩ := mem_iUnion₂.1 h
        exact hr' (S.strand_injective r' r s s₀ hs hs₀ h).1
      · rcases (S.strand_injective r r s s₀ hs.1 hs₀ h).2 with rfl | ⟨han, habs⟩
        · exact hs.2 (Or.inl ⟨hpQ, hmem⟩)
        · refine hs.2 (Or.inr ⟨han, ?_⟩)
          rcases (abs_eq zero_le_one).1 habs with h' | h'
          · right
            rw [show s - 1 = s₀ by linarith]
            exact ⟨hpQ, hmem⟩
          · left
            rw [show s + 1 = s₀ by linarith]
            exact ⟨hpQ, hmem⟩
    -- the parameter of a point near the given one
    have hpar : ∀ r' s, s ∈ Icc (0 : ℝ) 1 → S.strand r' s ∉ Z → r' = r ∧
        ∃ s', (s', (0 : ℝ)) ∈ Q₀ ∩ O ∧ S.strand r s' = S.strand r' s ∧
          S.framing r s' = S.framing r' s ∧
          spaceDeriv (S.strand r) s' 1 = spaceDeriv (S.strand r') s 1 := by
      intro r' s hs hx
      obtain rfl : r' = r := by_contra fun h =>
        hx (Or.inl (Or.inr (mem_iUnion₂.2 ⟨r', h, s, hs, rfl⟩)))
      refine ⟨rfl, ?_⟩
      have hsN : s ∈ N₂ := by_contra fun h => hx (Or.inr ⟨s, ⟨hs, h⟩, rfl⟩)
      have hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (S.strand r') :=
        (S.contMDiff_strand r').mdifferentiable (by simp)
      rcases hsN with h | ⟨han, h | h⟩
      · exact ⟨s, h, rfl, rfl, rfl⟩
      · obtain ⟨hp1, hp2⟩ := S.annular_periodic r' han
        exact ⟨s + 1, h, hp1 s, hp2 s, spaceDeriv_periodic hd hp1 s 1⟩
      · obtain ⟨hp1, hp2⟩ := S.annular_periodic r' han
        exact ⟨s - 1, h, hp1.sub_eq s, hp2.sub_eq s, by
          simpa using (spaceDeriv_periodic hd hp1 (s - 1) 1).symm⟩
    filter_upwards [hZ.isOpen_compl.mem_nhds hnot] with x hx
    refine ⟨?_, fun z hz hzx => ?_⟩
    · rintro (h | h)
      · obtain ⟨r', s, hs, rfl⟩ := mem_iUnion.1 h
        obtain ⟨-, s', hs', e, -, -⟩ := hpar r' s hs hx
        exact ⟨_, hs'.1, (hPc s' hs'.2).1.trans e⟩
      · exact absurd (Or.inl (Or.inl h)) hx
    · obtain ⟨r', s, hs, α, -, β, -, w, rfl⟩ := hz
      obtain ⟨rfl, s', hs', e, e', e''⟩ := hpar r' s hs ((show S.strand r' s = x from hzx).symm ▸ hx)
      obtain ⟨hv, hd⟩ := hPc s' hs'.2
      refine ⟨_, hs'.1, (hv.trans e).trans hzx, ⟨(α * outward (S.graph.dir r'), 0), ?_⟩,
        (w, β), ?_⟩
      · rw [hd, zero_smul, add_zero, e'']
      · rw [hd, e', e'']
        exact add_comm _ _

/-- **Local existence.** Near the image of every point of the diagram some family follows the
given one from the time `a`. -/
theorem exists_follows_at {E : SurfaceDiagram U A B} (hE : E.figure = S.figure.mapSpace (F a))
    {x₀ : M × ℝ} (hx₀ : x₀ ∈ S.support) :
    ∃ D G, S.Follows F a D G ∧ (a, F a x₀) ∈ D := by
  by_cases hz : ∃ z ∈ S.figure.1, z.1 = x₀
  · obtain ⟨z, hz, rfl⟩ := hz
    by_cases hc : ∃ c, ∃ q ∈ unitSquare, S.plaque c q = z.1
    · obtain ⟨c, q, hq, h⟩ := hc
      refine S.exists_follows_of_det3_pos hW hSW hF hinj hx₀
        (det3_spaceMapCLM_pos_of_meet hE hz hq h fun q hq => ?_)
      exact (contMDiffAt_family (isOpen_univ.prod hW) hF (p := a)
        (show (a, S.plaque c q) ∈ (univ : Set ℝ) ×ˢ W from ⟨mem_univ _,
          hSW (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))⟩)).self_of_nhds.mdifferentiableAt (by simp)
    · obtain ⟨r, s, hs, α, hα, β, hβ, w, rfl⟩ := hz
      exact S.exists_follows_of_strand hW hSW hF hinj hE hs
        fun c q hq h => hc ⟨c, q, hq, h⟩
  · rcases hx₀ with h | h
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 h
      exact absurd (S.exists_mem_figure_of_strand r hs) hz
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
      exact S.exists_follows_of_plaque hW hSW hF hinj hE hq fun z hz' h => hz ⟨z, hz', h⟩

end

end SurfaceDiagram

end RibbonGraphB

end
