import Canon.Lemmas.BordismPresentation.StringNet.Cells.LoopAddition
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.BoundaryEquiv
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Capped
import Canon.Lemmas.Links5.Proofs.StringNet.CommonDisc
import Canon.Lemmas.RefinedNotions.StringNet.BoxTransport
import Canon.Lemmas.RefinedNotions.StringNet.DiscComplement
import Canon.Lemmas.RefinedNotions.StringNet.FillingExists
import Canon.Lemmas.RefinedNotions.StringNet.OneCircle
import Canon.Lemmas.RefinedNotions.StringNet.Proofs.HoledSurface
import Canon.Lemmas.StringNet.ExtendedGroundStates

/-!
# String nets on a surface with holes, with arbitrary boundary circles

A closed surface without finitely many points is a surface with boundary circles, one round each of
these points. The string-net space with given objects on the circles depends neither on the circles
nor on their parametrisations: finitely many disjoint discs in a closed surface are carried to any
others in the same components by a homeomorphism that preserves the orientation. So Kirillov's
Theorem 7.2, which compares the string nets on a surface with holes with those on the closed surface
with marked points, holds for all boundary circles if it holds for one choice.

## Main definitions

* `RefinedNotions.StringNet.IsMotion`: homeomorphisms that preserve the orientation and the components.
* `RefinedNotions.StringNet.IsPositivePlane`: open embeddings of the plane that preserve the
  orientation.
* `RefinedNotions.StringNet.AreJoined`: two maps of the plane correspond on a disc by a homeomorphism
  of the surface.
* `RefinedNotions.StringNet.capDisc`: the disc round a missing point, in the coordinates of the collar.
* `RefinedNotions.StringNet.IsCapping`: a surface with boundary circles in a closed surface.

## Main results

* `RefinedNotions.StringNet.exists_isMotion_eq`: finitely many discs can be carried to others.
* `RefinedNotions.StringNet.IsCapping.nonempty_boundarySpace_equiv`: the string-net space does not
  depend on the collars.
* `RefinedNotions.StringNet.exists_equivalence_boundarySpace_equiv`: Theorem 7.2 for arbitrary boundary
  circles.
* `RefinedNotions.StringNet.exists_equivalence_boundarySpace_equiv_turaevViroSpace`: Theorem 7.3 on the
  surface with holes.
* `RefinedNotions.StringNet.exists_equivalence_boundarySpace_equiv_of_unit`: Theorem 7.2 for one circle.

## See more

* A. Kirillov Jr., *String-net model of Turaev-Viro invariants*, Theorems 7.2 and 7.3.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Metric Function TensorCat Idempotents
open BordismPresentation.StringNet (SurfaceOrientation)
open BordismPresentation.StringNets (exists_puncture_disc openUnitSquare_subset squareCentre_mem)
open FurtherTheorems.AnnularNets (Cylinder)
open Published5.StringNet
open Links5.StringNet
open scoped Manifold

noncomputable section

namespace RefinedNotions.StringNet

universe w s t t' r v u

section Planes

variable {S : Type s} [TopologicalSpace S] (o : Canon.SurfaceOrientation S)

/-- A homeomorphism of the surface that keeps positive maps positive, carries every component to
itself and fixes the points of `K`. -/
structure IsMotion (K : Set S) (P : S ≃ₜ S) : Prop where
  positive : ∀ (f : ℂ → S) z, o.IsPositiveAt f z → o.IsPositiveAt (P ∘ f) z
  eq_self : ∀ x ∈ K, P x = x
  mem : ∀ x, P x ∈ connectedComponent x

/-- Two maps of the plane into the surface correspond, on the disc of radius `3/2`, by such a
homeomorphism. -/
def AreJoined (K : Set S) (E E' : ℂ → S) : Prop :=
  ∃ P : S ≃ₜ S, IsMotion o K P ∧ ∀ w ∈ closedBall (0 : ℂ) (3 / 2), P (E w) = E' w

/-- A positive plane in the surface. -/
structure IsPositivePlane (E : ℂ → S) : Prop where
  isOpenEmbedding : IsOpenEmbedding E
  positive : ∀ z, o.IsPositiveAt E z

variable {o} {K : Set S} {E E' E'' : ℂ → S}

theorem IsMotion.trans {P P' : S ≃ₜ S} (h : IsMotion o K P) (h' : IsMotion o K P') :
    IsMotion o K (P.trans P') where
  positive f z hf := h'.positive _ _ (h.positive f z hf)
  eq_self x hx := (congrArg P' (h.eq_self x hx)).trans (h'.eq_self x hx)
  mem x := connectedComponent_eq (h.mem x) ▸ h'.mem (P x)

theorem AreJoined.trans (h : AreJoined o K E E') (h' : AreJoined o K E' E'') :
    AreJoined o K E E'' := by
  obtain ⟨P, hP, e⟩ := h
  obtain ⟨P', hP', e'⟩ := h'
  exact ⟨P.trans P', hP.trans hP', fun w hw => (congrArg P' (e w hw)).trans (e' w hw)⟩

/-- A plane in other coordinates. -/
theorem IsPositivePlane.affine (h : IsPositivePlane o E) {ε : ℂ} (hε : ε ≠ 0) (a : ℂ) :
    IsPositivePlane o fun w => E (ε * w + a) where
  isOpenEmbedding := h.isOpenEmbedding.comp
    ((Homeomorph.mulLeft₀ ε hε).trans (Homeomorph.addRight a)).isOpenEmbedding
  positive w := (h.positive _).comp (f := fun w : ℂ => ε * w + a)
    (Canon.isPlaneOrientationPreservingAt_affine hε a w) (by fun_prop) univ_mem
    h.isOpenEmbedding.continuous.continuousOn h.isOpenEmbedding.injective.injOn

variable [T2Space S] [CompactSpace S]

/-- Two embedded discs in one plane are joined. -/
theorem IsPositivePlane.areJoined_comp (h : IsPositivePlane o E) (hK : range E ⊆ Kᶜ) {e e' : ℂ → ℂ}
    (hc : ContinuousOn e (closedBall 0 2)) (hi : InjOn e (closedBall 0 2))
    (hp : ∀ w ∈ ball (0 : ℂ) 2, Canon.IsPlaneOrientationPreservingAt e w)
    (hc' : ContinuousOn e' (closedBall 0 2)) (hi' : InjOn e' (closedBall 0 2))
    (hp' : ∀ w ∈ ball (0 : ℂ) 2, Canon.IsPlaneOrientationPreservingAt e' w) :
    AreJoined o K (E ∘ e) (E ∘ e') := by
  obtain ⟨τ, hτ, he⟩ := Canon.exists_planeMotion_discs hc hi hp hc' hi' hp'
  set Q := h.isOpenEmbedding.toOpenPartialHomeomorph
  have hm := (isMoveFamily_of_isPlaneMotion (P := Q) rfl h.positive (subset_univ _) hτ).isMove 1
  rw [projIcc_right] at hm
  have hQ : ∀ z, Canon.StringNet.chartTransfer Q (τ 1) (E z) = E (τ 1 z) := fun z =>
    Canon.StringNet.chartTransfer_apply Q (mem_univ z)
  have hn : ∀ x ∉ range E, Canon.StringNet.chartTransfer Q (τ 1) x = x := fun x hx =>
    if_neg (show x ∉ Q.target by simpa [Q] using hx)
  have hs : Surjective (Canon.StringNet.chartTransfer Q (τ 1)) := fun x => by
    by_cases hx : x ∈ range E
    · obtain ⟨w, rfl⟩ := hx
      obtain ⟨z, rfl⟩ := (hτ.bijective 1).2 w
      exact ⟨E z, hQ z⟩
    · exact ⟨x, hn x hx⟩
  refine ⟨hm.continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ ⟨hm.injective, hs⟩),
    ⟨hm.positive, fun x hx => hn x fun h => hK h hx, fun x => ?_⟩,
    fun w hw => (hQ _).trans (congrArg E (he w hw))⟩
  by_cases hx : x ∈ range E
  · obtain ⟨z, rfl⟩ := hx
    exact (isPreconnected_range h.isOpenEmbedding.continuous).subset_connectedComponent
      (mem_range_self z) ⟨_, (hQ z).symm⟩
  · exact mem_of_eq_of_mem (hn x hx) mem_connectedComponent

/-- Planes that meet are joined. -/
theorem IsPositivePlane.areJoined (h : IsPositivePlane o E) (hK : range E ⊆ Kᶜ)
    (h' : IsPositivePlane o E') (hK' : range E' ⊆ Kᶜ) {a b : ℂ} (hab : E a = E' b) :
    AreJoined o K E E' := by
  set Q := h'.isOpenEmbedding.toOpenPartialHomeomorph
  -- a small disc in both planes
  obtain ⟨ε, hε, hεE⟩ : ∃ ε > (0 : ℝ), ∀ w ∈ closedBall (0 : ℂ) 2, E (ε * w + a) ∈ range E' := by
    obtain ⟨r, hr, hrE⟩ := nhds_basis_closedBall.mem_iff.1
      ((h'.isOpenEmbedding.isOpen_range.preimage h.isOpenEmbedding.continuous).mem_nhds
        (show a ∈ E ⁻¹' range E' from ⟨b, hab.symm⟩))
    refine ⟨r / 2, half_pos hr, fun w hw => hrE ?_⟩
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_closedBall_iff_norm, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hr).le]
    nlinarith
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have hE := h.affine hε' a
  have hT : ∀ w ∈ closedBall (0 : ℂ) 2, E (ε * w + a) ∈ Q.target := fun w hw => by
    simpa [Q] using hεE w hw
  have hQ : ∀ w ∈ closedBall (0 : ℂ) 2, E' (Q.symm (E (ε * w + a))) = E (ε * w + a) := fun w hw =>
    Q.right_inv (hT w hw)
  -- it is carried from the centre of the first plane to that of the second one
  obtain ⟨P, hP, e⟩ := h.areJoined_comp hK (e := id) (e' := fun w => ε * w + a) continuousOn_id
    (injOn_id _) (fun w _ => Canon.isPlaneOrientationPreservingAt_id w) (by fun_prop)
    (fun w _ z _ e => mul_left_cancel₀ hε' (add_right_cancel e))
    (fun w _ => Canon.isPlaneOrientationPreservingAt_affine hε' a w)
  obtain ⟨P', hP', e'⟩ := h'.areJoined_comp hK' (e := fun w => Q.symm (E (ε * w + a))) (e' := id)
    (Q.continuousOn_symm.comp hE.isOpenEmbedding.continuous.continuousOn hT)
    (fun w hw z hz e => hE.isOpenEmbedding.injective
      ((hQ w hw).symm.trans ((congrArg E' e).trans (hQ z hz))))
    (fun w hw => Canon.SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp (e := Q.symm)
      (h'.positive _) (hE.positive w) (hT w (ball_subset_closedBall hw)))
    continuousOn_id (injOn_id _) (fun w _ => Canon.isPlaneOrientationPreservingAt_id w)
  refine ⟨P.trans P', hP.trans hP', fun w hw => ?_⟩
  have hw2 : w ∈ closedBall (0 : ℂ) 2 := closedBall_subset_closedBall (by norm_num) hw
  exact (congrArg P' ((e w hw).trans (hQ w hw2).symm)).trans (e' w hw)

end Planes

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {σ : SurfaceOrientation S}

section Discs

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- There is a small positive plane through every point. -/
theorem exists_isPositivePlane {U : Set S} (hU : IsOpen U) {x : S} (hx : x ∈ U) :
    ∃ E, IsPositivePlane (topOrientation σ) E ∧ x ∈ range E ∧ range E ⊆ U := by
  have := σ.t2Space
  obtain ⟨g, hg, e, -, hgU⟩ := exists_puncture_disc (σ := σ)
    (finite_singleton x) (mem_singleton x) (hU.mem_nhds hx)
  obtain ⟨E, hE, he, hEU, hp⟩ := exists_isOpenEmbedding_isPositiveAt hU
    (Links5.StringNet.isEmbeddedSquare { hg with mapsTo := hgU })
  exact ⟨E, ⟨hE, hp⟩, ⟨_, (he (openUnitSquare_subset squareCentre_mem)).trans e⟩, hEU⟩

variable [T2Space S] [CompactSpace S]

/-- Planes in one component of the complement of a closed set are joined. -/
theorem IsPositivePlane.areJoined_of_mem {K : Set S} (hK : IsClosed K) {E E' : ℂ → S}
    (h : IsPositivePlane (topOrientation σ) E) (hE : range E ⊆ Kᶜ)
    (h' : IsPositivePlane (topOrientation σ) E') (hE' : range E' ⊆ Kᶜ)
    (hm : E' 0 ∈ connectedComponentIn Kᶜ (E 0)) : AreJoined (topOrientation σ) K E E' := by
  let O : Set S := {x | ∃ F, IsPositivePlane (topOrientation σ) F ∧ range F ⊆ Kᶜ ∧
    AreJoined (topOrientation σ) K E F ∧ x ∈ range F}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun x ⟨F, hF, hFK, hEF, hxF⟩ =>
    mem_of_superset (hF.isOpenEmbedding.isOpen_range.mem_nhds hxF) fun y hy => ⟨F, hF, hFK, hEF, hy⟩
  have hcl : closure O ∩ connectedComponentIn Kᶜ (E 0) ⊆ O := fun x ⟨hx, hxK⟩ => by
    obtain ⟨F, hF, hxF, hFK⟩ := exists_isPositivePlane (σ := σ) hK.isOpen_compl
      (connectedComponentIn_subset _ _ hxK)
    obtain ⟨_, ⟨b, rfl⟩, G, hG, hGK, hEG, a, e⟩ :=
      mem_closure_iff.1 hx _ hF.isOpenEmbedding.isOpen_range hxF
    exact ⟨F, hF, hFK, hEG.trans (hG.areJoined hGK hF hFK e), hxF⟩
  have h0 : E 0 ∈ O := ⟨E, h, hE, h.areJoined hE h hE (a := 0) rfl, mem_range_self 0⟩
  obtain ⟨F, hF, hFK, hEF, a, e⟩ :=
    isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hO
      ⟨E 0, mem_connectedComponentIn (hE (mem_range_self 0)), h0⟩ hcl hm
  exact hEF.trans (hF.areJoined hFK h' hE' e)

/-- **Finitely many discs can be carried to others** in the same components. -/
theorem exists_isMotion_eq {A : Type*} [Finite A] {E E' : A → ℂ → S}
    (h : ∀ a, IsPositivePlane (topOrientation σ) (E a))
    (hd : Pairwise fun a b => Disjoint (range (E a)) (range (E b)))
    (h' : ∀ a, IsPositivePlane (topOrientation σ) (E' a))
    (hd' : Pairwise fun a b => Disjoint (range (E' a)) (range (E' b)))
    (hE : ∀ a, E' a 0 ∈ connectedComponent (E a 0)) :
    ∃ P : S ≃ₜ S, IsMotion (topOrientation σ) ∅ P ∧
      ∀ a, ∀ w ∈ closedBall (0 : ℂ) (3 / 2), P (E a w) = E' a w := by
  classical
  have := Fintype.ofFinite A
  suffices H : ∀ B : Finset A, ∃ P : S ≃ₜ S, IsMotion (topOrientation σ) ∅ P ∧
      ∀ a ∈ B, ∀ w ∈ closedBall (0 : ℂ) (3 / 2), P (E a w) = E' a w by
    obtain ⟨P, hP, e⟩ := H Finset.univ
    exact ⟨P, hP, fun a => e a (Finset.mem_univ a)⟩
  intro B
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨.refl S, ⟨fun _ _ h => h, fun _ _ => rfl, fun _ => mem_connectedComponent⟩, by simp⟩
  | insert a B ha IH =>
    obtain ⟨P, hP, e⟩ := IH
    set K := ⋃ b ∈ B, E' b '' closedBall 0 (3 / 2)
    have hK : IsClosed K := (B.finite_toSet.isCompact_biUnion fun b _ =>
      (isCompact_closedBall 0 (3 / 2)).image (h' b).isOpenEmbedding.continuous).isClosed
    have hPE : IsPositivePlane (topOrientation σ) (P ∘ E a) :=
      ⟨P.isOpenEmbedding.comp (h a).isOpenEmbedding, fun z => hP.positive _ z ((h a).positive z)⟩
    have hPK : range (P ∘ E a) ⊆ Kᶜ := by
      rintro _ ⟨z, rfl⟩ hz
      obtain ⟨b, hb, w, hw, hwz⟩ := mem_iUnion₂.1 hz
      refine disjoint_left.1 (hd fun h : a = b => ha (h ▸ hb)) (mem_range_self z) ⟨w, ?_⟩
      exact P.injective ((e b hb w hw).trans hwz)
    have hK' : range (E' a) ⊆ Kᶜ := by
      rintro _ ⟨z, rfl⟩ hz
      obtain ⟨b, hb, w, hw, hwz⟩ := mem_iUnion₂.1 hz
      exact disjoint_left.1 (hd' fun h : a = b => ha (h ▸ hb)) (mem_range_self z) ⟨w, hwz⟩
    obtain ⟨P', hP', e'⟩ := hPE.areJoined_of_mem hK hPK (h' a) hK'
      (mem_connectedComponentIn_compl_discs (fun a => (h' a).isOpenEmbedding.continuous)
        (fun a => (h' a).isOpenEmbedding.injective) (by norm_num) (fun b b' hb =>
          (hd' hb).mono (image_subset_range _ _) (image_subset_range _ _)) B
        (hPK (mem_range_self 0)) (hK' (mem_range_self 0))
        (connectedComponent_eq (hP.mem (E a 0)) ▸ hE a))
    refine ⟨P.trans P', hP.trans ⟨hP'.positive, fun _ h => h.elim, hP'.mem⟩, fun b hb w hw => ?_⟩
    obtain rfl | hb := Finset.mem_insert.1 hb
    · exact e' w hw
    · exact (congrArg P' (e b hb w hw)).trans (hP'.eq_self _ (mem_iUnion₂.2 ⟨b, hb, w, hw, rfl⟩))

end Discs

/-- An injective continuous map of the plane into a surface is an open embedding. -/
theorem isOpenEmbedding_of_injective {f : ℂ → S} (hc : Continuous f) (hi : Injective f) :
    IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hc hi fun U hU => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  set e := chartAt ℂ (f z)
  have hV := Canon.isOpen_image_of_continuousOn_injOn (hU.inter (e.open_source.preimage hc))
    (e.continuousOn.comp hc.continuousOn fun w hw => hw.2)
    (e.injOn.comp hi.injOn fun w hw => hw.2)
  refine mem_of_superset ((e.isOpen_inter_preimage hV).mem_nhds ⟨mem_chart_source ℂ (f z), z,
    ⟨hz, mem_chart_source ℂ (f z)⟩, rfl⟩) ?_
  rintro y ⟨hy, w, hw, hwy⟩
  exact ⟨w, hw.1, e.injOn hw.2 hy hwy⟩

variable {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T] {τ : SurfaceOrientation T}
  {A : Type}

/-- An embedding of surfaces keeps positive maps positive, in the topological sense. -/
theorem isPositiveAt_top_comp {φ : T → S} (hφ : IsSurfaceEmbedding τ σ φ)
    {g : ℂ → T} {z : ℂ} (hg : (topOrientation τ).IsPositiveAt g z) :
    (topOrientation σ).IsPositiveAt (φ ∘ g) z := by
  obtain ⟨e, he, hx⟩ := τ.exists_chart (g z)
  have hc := hφ.continuous.comp_continuousOn e.continuousOn_symm
  have hi := hφ.injective.comp_injOn e.symm.injOn
  have ht : e.target ∈ 𝓝 (e (g z)) := e.open_target.mem_nhds (e.map_source hx)
  have h1 : (topOrientation σ).IsPositiveAt (φ ∘ e.symm) (e (g z)) := by
    refine isPositiveAt_topOrientation e.open_target hc hi (e.map_source hx) fun e' he' hx' => ?_
    rw [comp_apply, e.left_inv hx] at hx'
    obtain ⟨u, hu, A, hA, hs⟩ := hφ.positive e he e' he' (g z) hx hx'
    refine ⟨e.target ∩ e.symm ⁻¹' u, inter_mem ht ((e.continuousAt_symm
      (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx])), A, hA, fun y hy => ?_⟩
    obtain ⟨a, ha, ea⟩ := hs _ hy.2
    exact ⟨a, ha, ea.trans (congrArg a (e.right_inv hy.1))⟩
  refine (Canon.SurfaceOrientation.IsPositiveAt.comp (f := e ∘ g) h1 (hg.2.2 e he hx)
    ((e.continuousAt hx).comp hg.2.1) ht hc hi).congr ?_
  filter_upwards [hg.2.1.eventually (e.open_source.eventually_mem hx)] with w hw
  exact congrArg φ (e.left_inv hw)

theorem isOpenEmbedding [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
    [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {φ : T → S} (hφ : IsSurfaceEmbedding τ σ φ) :
    IsOpenEmbedding φ :=
  .of_continuous_injective_isOpenMap hφ.continuous hφ.injective hφ.isOpenMap

open Classical in
/-- The disc round a missing point, in the coordinates of the collar. -/
def capDisc (c : Collars τ A) (φ : T → S) (p : A → S) (a : A) (w : ℂ) : S :=
  if w = 0 then p a else φ (c.map a (polarPoint w))

/-- The surface with the boundary circles `c` lies in a closed surface so that only the points `p a`
are missing, and the collar of the circle `a` runs into the point `p a`. -/
structure IsCapping (c : Collars τ A) (σ : SurfaceOrientation S) (φ : T → S) (p : A → S) :
    Prop where
  isSurfaceEmbedding : IsSurfaceEmbedding τ σ φ
  range_eq : range φ = (range p)ᶜ
  injective : Injective p
  tendsto : ∀ a, Tendsto (fun x => φ (c.map a x)) (comap Prod.snd atBot) (𝓝 (p a))

variable {c : Collars τ A} {φ : T → S} {p : A → S} {a : A}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
theorem capDisc_zero : capDisc c φ p a 0 = p a :=
  if_pos rfl

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
theorem capDisc_of_ne {w : ℂ} (hw : w ≠ 0) : capDisc c φ p a w = φ (c.map a (polarPoint w)) :=
  if_neg hw

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
theorem capDisc_planeMap {x : Cylinder} (hx : x.2 < 5) :
    capDisc c φ p a (2 / planeMap x) = φ (c.map a x) := by
  rw [capDisc_of_ne (div_ne_zero two_ne_zero (planeMap_ne_zero hx)), polarPoint_planeMap hx]

namespace IsCapping

variable (h : IsCapping c σ φ p)

include h

theorem apply_ne (x : T) (a : A) : φ x ≠ p a := fun e =>
  (h.range_eq ▸ mem_range_self x : φ x ∈ (range p)ᶜ) ⟨a, e.symm⟩

theorem continuous_capDisc (a : A) : Continuous (capDisc c φ p a) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · refine continuousAt_iff_punctured_nhds.2 ?_
    rw [capDisc_zero]
    have hp : Tendsto polarPoint (𝓝[≠] 0) (comap Prod.snd atBot) := by
      refine tendsto_comap_iff.2 ?_
      change Tendsto (fun w : ℂ => 5 - 6 / ‖w‖) _ _
      refine tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp ?_)
      exact (tendsto_norm_nhdsNE_zero.inv_tendsto_nhdsGT_zero).const_mul_atTop (by norm_num)
    refine ((h.tendsto a).comp hp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (capDisc_of_ne hw).symm
  · refine (h.isSurfaceEmbedding.continuous.continuousAt.comp
      ((c.isSurfaceEmbedding a).continuous.continuousAt.comp (continuousAt_polarPoint hw))).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    exact (capDisc_of_ne hz).symm

theorem eq_of_capDisc_eq {a b : A} {w z : ℂ} (e : capDisc c φ p a w = capDisc c φ p b z) :
    a = b ∧ w = z := by
  rcases eq_or_ne w 0 with rfl | hw <;> rcases eq_or_ne z 0 with rfl | hz
  · rw [capDisc_zero, capDisc_zero] at e
    exact ⟨h.injective e, rfl⟩
  · rw [capDisc_zero, capDisc_of_ne hz] at e
    exact (h.apply_ne _ _ e.symm).elim
  · rw [capDisc_zero, capDisc_of_ne hw] at e
    exact (h.apply_ne _ _ e).elim
  · rw [capDisc_of_ne hw, capDisc_of_ne hz] at e
    obtain ⟨rfl, e'⟩ := c.eq_of_map_eq (h.isSurfaceEmbedding.injective e)
    have := congrArg planeMap e'
    rw [planeMap_polarPoint hw, planeMap_polarPoint hz, div_eq_mul_inv, div_eq_mul_inv] at this
    exact ⟨rfl, inv_injective (mul_left_cancel₀ two_ne_zero this)⟩

theorem disjoint_range : Pairwise fun a b =>
    Disjoint (range (capDisc c φ p a)) (range (capDisc c φ p b)) := fun _ _ hab =>
  disjoint_left.2 fun _ ⟨_, e⟩ ⟨_, e'⟩ => hab (h.eq_of_capDisc_eq (e.trans e'.symm)).1

/-- The surface with its collars is what is left when the discs are removed. -/
theorem image_withCollars :
    φ '' withCollars c = (⋃ a, capDisc c φ p a '' closedBall 0 1)ᶜ := by
  ext y
  by_cases hy : y ∈ range p
  · obtain ⟨a, rfl⟩ := hy
    exact iff_of_false (fun ⟨x, _, e⟩ => h.apply_ne x a e) fun hn => hn (mem_iUnion.2
      ⟨a, 0, mem_closedBall_self zero_le_one, capDisc_zero⟩)
  · obtain ⟨x, rfl⟩ : y ∈ range φ := h.range_eq ▸ hy
    rw [h.isSurfaceEmbedding.injective.mem_set_image]
    refine not_congr ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 hx
      have hz : z.2 ≤ -1 := hz
      have hz5 : z.2 < 5 := by linarith
      refine mem_iUnion.2 ⟨a, 2 / planeMap z, mem_closedBall_zero_iff.2 ?_, capDisc_planeMap hz5⟩
      rw [norm_div, norm_planeMap hz5, Complex.norm_ofNat, div_div_eq_mul_div,
        div_le_one (by linarith)]
      linarith
    · obtain ⟨a, w, hw, e⟩ := mem_iUnion.1 hx
      rcases eq_or_ne w 0 with rfl | hw0
      · exact (h.apply_ne x a (capDisc_zero.symm.trans e).symm).elim
      · refine mem_iUnion.2 ⟨a, polarPoint w, ?_,
          h.isSurfaceEmbedding.injective ((capDisc_of_ne hw0).symm.trans e)⟩
        have := (le_div_iff₀ (norm_pos_iff.2 hw0)).2
          ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) (by norm_num : (0 : ℝ) ≤ 6)))
        change 5 - 6 / ‖w‖ ≤ -1
        linarith

/-- The discs are positive planes. -/
theorem isPositivePlane (a : A) : IsPositivePlane (topOrientation σ) (capDisc c φ p a) := by
  have h1 : (topOrientation σ).IsPositiveAt (capDisc c φ p a) 1 := by
    refine (isPositiveAt_top_comp h.isSurfaceEmbedding
      (Capped.isPositiveAt_polarPoint c a one_ne_zero)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with z hz
    exact (capDisc_of_ne hz).symm
  have hi : Injective (capDisc c φ p a) := fun _ _ e => (h.eq_of_capDisc_eq e).2
  exact ⟨isOpenEmbedding_of_injective (h.continuous_capDisc a) hi, fun w =>
    h1.of_isPreconnected isOpen_univ isPreconnected_univ (h.continuous_capDisc a).continuousOn
      hi.injOn (fun _ _ => mem_manifoldInterior _) (mem_univ _) (mem_univ _)⟩

/-- The surface is what is left when the discs are removed, also after a homeomorphism. -/
theorem isHoled [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
    {P : S ≃ₜ S}
    (hP : ∀ f z, (topOrientation σ).IsPositiveAt f z → (topOrientation σ).IsPositiveAt (P ∘ f) z)
    {d : Canon.StringNet.DiscFamily (topOrientation σ) A}
    (hd : ∀ a, ∀ w ∈ closedBall (0 : ℂ) 2, P (capDisc c φ p a w) = d.disc a w) :
    IsHoled c d (P ∘ φ) where
  isEmbedding :=
    P.isEmbedding.comp ((isOpenEmbedding h.isSurfaceEmbedding).isEmbedding.comp .subtypeVal)
  image := by
    rw [image_comp, h.image_withCollars, image_compl_eq P.bijective, image_iUnion]
    exact congrArg _ (iUnion_congr fun a => (image_image ..).trans (image_congr fun w hw =>
      hd a w (closedBall_subset_closedBall one_le_two hw)))
  positive g z _ hg := hP _ _ (isPositiveAt_top_comp h.isSurfaceEmbedding hg)
  collar a x hx := by
    have hx5 : x.2 < 5 := hx.2.trans_lt (by norm_num)
    refine (congrArg P (capDisc_planeMap hx5).symm).trans (hd a _ (mem_closedBall_zero_iff.2 ?_))
    rw [norm_div, norm_planeMap hx5, Complex.norm_ofNat, div_div_eq_mul_div,
      div_le_iff₀ (by linarith)]
    linarith [hx.2]

end IsCapping

section

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- Each collar runs into the point with which it lies in one of disjoint open sets. -/
theorem isCapping_of_subset [CompactSpace S] (hφ : IsSurfaceEmbedding τ σ φ)
    (hr : range φ = (range p)ᶜ) {V : A → Set S} (hV : ∀ a, IsOpen (V a)) (hp : ∀ a, p a ∈ V a)
    (hd : Pairwise fun a b => Disjoint (V a) (V b))
    (hc : ∀ a, φ '' (c.map a '' {x | x.2 ≤ 0}) ⊆ V a) : IsCapping c σ φ p where
  isSurfaceEmbedding := hφ
  range_eq := hr
  injective a b e := by
    by_contra hab
    exact disjoint_left.1 (hd hab) (hp a) (e ▸ hp b)
  tendsto a := by
    refine (nhds_basis_opens (p a)).tendsto_right_iff.2 fun O ⟨hpO, hO⟩ => ?_
    -- what lies off these open sets is compact in the surface without the points
    set K : Set S := (O ∪ ⋃ b : {b // b ≠ a}, V b)ᶜ
    have hKφ : K ⊆ range φ := fun x hx => by
      rw [hr]
      rintro ⟨b, rfl⟩
      by_cases hb : b = a
      · exact hx (.inl (hb ▸ hpO))
      · exact hx (.inr (mem_iUnion.2 ⟨⟨b, hb⟩, hp b⟩))
    have hK : IsCompact (φ ⁻¹' K) := ((isOpenEmbedding hφ).isInducing.isCompact_preimage_iff hKφ).2
      (hO.union (isOpen_iUnion fun b : {b // b ≠ a} => hV b)).isClosed_compl.isCompact
    -- so it meets the collar above some height
    have ho : IsOpen (⋃ b : {b // b ≠ a}, range (c.map b)) :=
      isOpen_iUnion fun b => (isOpenEmbedding (c.isSurfaceEmbedding b)).isOpen_range
    have hM := (hK.inter_right c.isClosed).inter_right ho.isClosed_compl
    have hL := ((isOpenEmbedding (c.isSurfaceEmbedding a)).isInducing.isCompact_preimage_iff (by
      rintro x ⟨⟨-, hx⟩, hx'⟩
      obtain ⟨b, hb⟩ := mem_iUnion.1 hx
      obtain rfl : b = a := by_contra fun h => hx' (mem_iUnion.2
        ⟨⟨b, h⟩, image_subset_range _ _ hb⟩)
      exact image_subset_range _ _ hb)).2 hM
    obtain ⟨m, hm⟩ := (hL.image continuous_snd).bddBelow
    refine mem_comap.2 ⟨_, Iio_mem_atBot (min m 0), fun x hx => by_contra fun hxO => ?_⟩
    have hx' : x.2 < min m 0 := hx
    have hx0 : x.2 ≤ 0 := (hx'.trans_le (min_le_right _ _)).le
    refine (hx'.trans_le (min_le_left _ _)).not_ge (hm (mem_image_of_mem _ ⟨⟨fun h => h.elim hxO
      fun h => ?_, mem_iUnion.2 ⟨a, x, hx0, rfl⟩⟩, fun h => ?_⟩))
    · obtain ⟨b, hb⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hd b.2) hb (hc a ⟨_, ⟨x, hx0, rfl⟩, rfl⟩)
    · obtain ⟨b, hb⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (c.disjoint b.2) hb (mem_range_self x)

end

section Collars

attribute [local instance] PivotalCategoryB.toOther

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]

/-- Every object of the completed category of boundary values on the circle comes from the
topological one. -/
instance : (completionFunctor k C).EssSurj :=
  have := isEquivalence_matrixFunctor (circleFunctor k C)
  functorExtension₂_obj_essSurj _ fun M => ⟨_, (Functor.objObjPreimageIso _ M).inv,
    (Functor.objObjPreimageIso _ M).hom, Iso.inv_hom_id _⟩

variable [CompactSpace S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] [Fintype A]
  {T' : Type t'} [TopologicalSpace T'] [ChartedSpace ℂ T']
  [HasGroupoid T' (PL.plGroupoid 𝓘(ℝ, ℂ))] {τ' : SurfaceOrientation T'} {c' : Collars τ' A}
  {φ' : T' → S} {p' : A → S}

/-- **The string-net space does not depend on the collars**: if two surfaces with boundary circles
are a closed surface without finitely many points, and these points lie in the same components, then
the string-net spaces with the same objects on the circles are isomorphic. -/
theorem IsCapping.nonempty_boundarySpace_equiv (h : IsCapping c σ φ p) (h' : IsCapping c' σ φ' p')
    (hp : ∀ a, p' a ∈ connectedComponent (p a)) (Y : A → Karoubi (Mat_ (CircleCat k C))) :
    Nonempty (BoundarySpace k c (boxProduct k Y) ≃ₗ[k] BoundarySpace k c' (boxProduct k Y)) := by
  have := σ.t2Space
  have h0 : (4 / 3 : ℂ) ≠ 0 := by norm_num
  have hr : ∀ E : ℂ → S, range (fun w => E (4 / 3 * w + 0)) ⊆ range E := fun E => by
    rintro _ ⟨w, rfl⟩
    exact mem_range_self _
  obtain ⟨P, hP, e⟩ := exists_isMotion_eq (σ := σ)
    (fun a => (h.isPositivePlane a).affine h0 0)
    (fun a b hab => (h.disjoint_range hab).mono (hr _) (hr _))
    (fun a => (h'.isPositivePlane a).affine h0 0)
    (fun a b hab => (h'.disjoint_range hab).mono (hr _) (hr _))
    (fun a => by simpa [capDisc_zero] using hp a)
  let d : Canon.StringNet.DiscFamily (topOrientation σ) A :=
    { disc := capDisc c' φ' p'
      continuousOn := fun a => (h'.continuous_capDisc a).continuousOn
      injOn := fun _ _ _ _ e => Prod.ext_iff.2 (h'.eq_of_capDisc_eq e)
      positive := fun a _ _ => (h'.isPositivePlane a).positive _ }
  have hf : IsHoled c d (P ∘ φ) := h.isHoled hP.positive fun a w hw => by
    have hw' : 4 / 3 * (3 / 4 * w) + 0 = w := by ring
    have := e a (3 / 4 * w) (by
      rw [mem_closedBall_zero_iff] at hw ⊢
      rw [norm_mul]
      norm_num
      linarith)
    beta_reduce at this
    rwa [hw'] at this
  have hf' : IsHoled c' d φ' := h'.isHoled (P := .refl S) (fun _ _ h => h) fun _ _ _ => rfl
  let i a := (completionFunctor k C).objObjPreimageIso (Y a)
  obtain ⟨e₁⟩ := nonempty_boundarySpace_congr k c fun a => ⟨(i a).symm⟩
  obtain ⟨e₂⟩ := Links5.StringNet.nonempty_boundarySpace_equiv k hf fun a =>
    (completionFunctor k C).objPreimage (Y a)
  obtain ⟨e₃⟩ := Links5.StringNet.nonempty_boundarySpace_equiv k hf' fun a =>
    (completionFunctor k C).objPreimage (Y a)
  obtain ⟨e₄⟩ := nonempty_boundarySpace_congr k c' fun a => ⟨i a⟩
  exact ⟨e₁.trans (e₂.symm.trans (e₃.trans e₄))⟩

end Collars

section Comparison

open BordismPresentation.StringNet BordismPresentation.StringNets
open _root_.StringNet (extendedClosedSpace extendedTuraevViroSpace)

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- **String nets on a surface with holes.** Kirillov's Theorem 7.2: with one equivalence `E` of the
Drinfeld centre and the completed category of boundary values on the circle, the string nets on a
closed surface without discs in some of its faces, with the boundary values `E (Y f)` on the circles
round these discs, form the space of the closed surface with `Y f` in these faces. The boundary
circles and their parametrisations are arbitrary. -/
theorem exists_equivalence_boundarySpace_equiv :
    ∃ E : DrinfeldCenter C ≌ Karoubi (Mat_ (CircleCat k C)),
      ∀ {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
        [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
        {D V B F : Type r} [Finite D] {M : CombinatorialMapB D V B F}
        (o : _root_.StringNet.Orientation M) {base : {b : F → D // ∀ f, M.face (b f) = f}}
        (Δ : CellDecomposition σ M base) (Y : F → Option (DrinfeldCenter C))
        (_ : Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f)) {A : Type} [Fintype A]
        (e : A ≃ {f | (Y f).isSome}) {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
        [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {τ : SurfaceOrientation T} {φ : T → S}
        (c : Collars τ A), IsSurfaceEmbedding τ σ φ →
        range φ = (range fun a => Δ.cell (e a) squareCentre)ᶜ →
        (∀ a, φ '' (c.map a '' {x | x.2 ≤ 0}) ⊆ Δ.cell (e a) '' openUnitSquare) →
        Nonempty (BoundarySpace k c (boxProduct k fun a => E.functor.obj ((Y (e a)).get (e a).2))
          ≃ₗ[k] extendedClosedSpace k C M o base Y) := by
  obtain ⟨K, hK⟩ := exists_boundarySpace_equiv_extendedClosedSpace k C
  refine ⟨K, fun {S} _ _ _ {σ D V B F} _ {M} o {base} Δ Y hY {A} _ e {T} _ _ _ {τ φ} c hφ hr hc =>
    ?_⟩
  have := σ.t2Space
  have : CompactSpace S := by
    have : Finite F := Finite.of_surjective M.face M.face_surjective
    refine ⟨(isCompact_iUnion fun f => isCompact_unitSquare.image_of_continuousOn
      (continuousOn_cell Δ f)).of_isClosed_subset isClosed_univ fun x _ => ?_⟩
    obtain ⟨f, z, hz, rfl⟩ := exists_cell_eq Δ x
    exact mem_iUnion.2 ⟨f, z, hz, rfl⟩
  have hφ' := isCapping_of_subset hφ hr (fun a => isOpen_image_of_isPlaneChart
    (isPlaneChart_cell Δ (e a)) isOpen_openUnitSquare Subset.rfl)
    (fun a => mem_image_of_mem _ squareCentre_mem) (fun a b hab => disjoint_left.2 (by
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
      exact Δ.cell_disjoint _ _ (fun h => hab (e.injective (Subtype.ext h))) z hz w hw h.symm)) hc
  obtain ⟨h, W, c', H, hΔ⟩ := exists_filling Δ e (hY.comp e.injective)
  obtain ⟨e₁⟩ := hφ'.nonempty_boundarySpace_equiv k
    ⟨H.isSurfaceEmbedding, H.range_eq, H.injective, H.tendsto⟩ (fun a => by
      -- the marked vertex lies in the component of the missing point
      obtain ⟨time, place, q, hq⟩ := hΔ a
      rw [hq.centre, ← markedArc_zero Δ (e a)]
      exact (isPiece_unitSquare.convex.isPreconnected.image _
        (continuousOn_cell Δ (e a))).subset_connectedComponent
          (mem_image_of_mem _ (openUnitSquare_subset squareCentre_mem))
            (mem_image_of_mem _ (by simp [unitSquare, Complex.mem_reProdIm])))
    fun a => K.functor.obj ((Y (e a)).get (e a).2)
  obtain ⟨e₂⟩ := hK H o Δ Y e hΔ
  exact ⟨e₁.trans e₂⟩

/-- **Excitations and the Turaev–Viro space of a surface with holes** (Kirillov, Theorems 6.4 and
7.3). With one equivalence `E` of the Drinfeld centre and the completed category of coloured points
on the circle, the string nets on a closed surface without discs in some of its faces, with the
boundary values `E (Y f)` on the circles round these discs, form the Turaev–Viro space of the surface
whose discs are labelled by the duals of the `Y f`. -/
theorem exists_equivalence_boundarySpace_equiv_turaevViroSpace :
    ∃ E : DrinfeldCenter C ≌ Karoubi (Mat_ (CircleCat k C)),
      ∀ {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
        [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
        {D V B F : Type r} [Finite D] {M : CombinatorialMapB D V B F}
        (o : _root_.StringNet.Orientation M) {base : {b : F → D // ∀ f, M.face (b f) = f}}
        (Δ : CellDecomposition σ M base) (Y : F → Option (DrinfeldCenter C))
        (_ : Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f)) {A : Type} [Fintype A]
        (e : A ≃ {f | (Y f).isSome}) {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
        [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {τ : SurfaceOrientation T} {φ : T → S}
        (c : Collars τ A)
        (q : {q : SimpleClass C → k // ∀ i, q i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}),
        IsSurfaceEmbedding τ σ φ → range φ = (range fun a => Δ.cell (e a) squareCentre)ᶜ →
        (∀ a, φ '' (c.map a '' {x | x.2 ≤ 0}) ⊆ Δ.cell (e a) '' openUnitSquare) →
        Nonempty (BoundarySpace k c (boxProduct k fun a => E.functor.obj ((Y (e a)).get (e a).2))
          ≃ₗ[k] extendedTuraevViroSpace k M o base
            (fun f => (Y f).map fun X => (Xᘁ : DrinfeldCenter C)) q) := by
  obtain ⟨E, hE⟩ := exists_equivalence_boundarySpace_equiv k C
  refine ⟨E, fun {S} _ _ _ {σ D V B F} _ {M} o {base} Δ Y hY {A} _ e {T} _ _ _ {τ φ} c q hφ hr hc =>
    ?_⟩
  obtain ⟨e₁⟩ := hE o Δ Y hY e c hφ hr hc
  obtain ⟨e₂⟩ := _root_.StringNet.nonempty_extendedClosedSpace_linearEquiv_extendedTuraevViroSpace
    k M o base Y q
  exact ⟨e₁.trans e₂⟩

/-- **String nets on a surface with one hole.** The same for a single disc `f₀`, with the boundary
values on a family of one circle. -/
theorem exists_equivalence_boundarySpace_equiv_of_unit :
    ∃ E : DrinfeldCenter C ≌ Karoubi (Mat_ (CirclesCat k C Unit)),
      ∀ {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
        [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
        {D V B F : Type r} [Finite D] [DecidableEq F] {M : CombinatorialMapB D V B F}
        (o : _root_.StringNet.Orientation M) {base : {b : F → D // ∀ f, M.face (b f) = f}}
        (Δ : CellDecomposition σ M base) (f₀ : F) (X : DrinfeldCenter C)
        {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
        [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {τ : SurfaceOrientation T} {φ : T → S}
        (c : Collars τ Unit), IsSurfaceEmbedding τ σ φ → range φ = {Δ.cell f₀ squareCentre}ᶜ →
        φ '' c.interiorᶜ ⊆ Δ.cell f₀ '' openUnitSquare →
        Nonempty (BoundarySpace k c (E.functor.obj X) ≃ₗ[k]
          extendedClosedSpace k C M o base fun f => if f = f₀ then some X else none) := by
  obtain ⟨K, hK⟩ := exists_equivalence_boundarySpace_equiv k C
  obtain ⟨U, hU⟩ := exists_oneCircleEquivalence k C
  refine ⟨K.trans U, fun {S} _ _ _ {σ D V B F} _ _ {M} o {base} Δ f₀ X {T} _ _ _ {τ φ} c hφ hr hc =>
    ?_⟩
  set Y : F → Option (DrinfeldCenter C) := fun f => if f = f₀ then some X else none
  have hY₀ : Y f₀ = some X := if_pos rfl
  let a₀ : {f | (Y f).isSome} := ⟨f₀, show (Y f₀).isSome from hY₀ ▸ rfl⟩
  have hs : ∀ a : {f | (Y f).isSome}, a₀ = a := fun ⟨f, (hf : (Y f).isSome)⟩ =>
    Subtype.ext (show f₀ = f from .symm (by simpa [Y] using hf))
  let e : Unit ≃ {f | (Y f).isSome} := ⟨fun _ => a₀, fun _ => (), fun _ => rfl, hs⟩
  have hX : (fun a => K.functor.obj ((Y (e a)).get (e a).2)) = fun _ => K.functor.obj X :=
    funext fun _ => congrArg _ (Option.get_of_eq_some _ hY₀)
  obtain ⟨e₁⟩ := (congrArg (fun Z => Nonempty (BoundarySpace k c (boxProduct k Z) ≃ₗ[k]
    extendedClosedSpace k C M o base Y)) hX).mp (hK o Δ Y
      (fun a b _ => (hs a).symm.trans (hs b)) e c hφ (hr.trans (by rw [range_unique]; rfl))
        fun a => (image_mono (by
          rw [Collars.interior, compl_compl]
          exact subset_iUnion (fun a => c.map a '' {x | x.2 ≤ 0}) a)).trans hc)
  exact ⟨(boundarySpaceCongr k c (hU (K.functor.obj X)).some).trans e₁⟩

end Comparison

end RefinedNotions.StringNet
