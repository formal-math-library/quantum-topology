/-
Two open pieces of the complement of the flat sphere in the trace.
-/
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftedKnot
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.TraceSphere
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris

/-!
# The complement of the flat sphere in the trace, in two pieces

Off the sphere the trace is the union of an outer piece, the points off the cocore, which retracts
onto the complement of the disc, and of the open handle off its core, which has the coordinate of
the core circle.  They meet in a path connected set, and there both are read through the boundary
torus of the tube.

## Main results

* `FarTopology.CG.inlMap_mem_traceSphere_iff`, `FarTopology.CG.inrMap_mem_traceSphere_iff`: the
  sphere in either piece.
* `FarTopology.CG.exists_traceCover`: the two open pieces, the retraction and the coordinate.
* `FarTopology.CG.pathConnectedSpace_compl_traceSphere`: the complement of the sphere is path
  connected when that of the disc is.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing SingularHomology
open scoped Manifold unitInterval

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q}

/-- The sphere of the boundary meets the disc in the knot. -/
theorem mem_disc_iff (he : IsEmbedding e) (heb : range e = boundary 4 Q)
    (hD : IsSliceDisc D (e '' L.carrier)) (x : Sphere₃) : e x ∈ D ↔ x ∈ L.carrier :=
  ⟨fun h => by
    obtain ⟨a, ha, hae⟩ := hD.boundary_eq_inter_boundary.superset ⟨h, heb.subset (mem_range_self x)⟩
    exact he.injective hae ▸ ha,
  fun h => hD.subset ⟨x, h, rfl⟩⟩

/-- A point of the tube lies on the disc exactly on the core. -/
theorem circleTubeMap_mem_disc_iff (he : IsEmbedding e) (heb : range e = boundary 4 Q)
    (hD : IsSliceDisc D (e '' L.carrier)) (q : Circle × ℂ) :
    e (T.circleTubeMap q) ∈ D ↔ q.2 = 0 := by
  rw [mem_disc_iff he heb hD, ← not_iff_not]
  exact T.circleTubeMap_notMem_carrier_iff q

/-- The sphere seen in the filling is the disc. -/
theorem inlMap_mem_traceSphere_iff (he : IsEmbedding e) (heb : range e = boundary 4 Q)
    (hD : IsSliceDisc D (e '' L.carrier)) (x : Q) :
    inlMap (e ∘ T.circleTubeMap) handleTorus x ∈ traceSphere T e D ↔ x ∈ D := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
  rintro (⟨y, hy, h⟩ | ⟨p, hp, h⟩)
  · exact GluedSpace.inl_injective (seam_injective hj.injective)
      (seam_injective isEmbedding_handleTorus.injective) h ▸ hy
  · obtain ⟨q, hq, rfl, rfl⟩ :=
      (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 h.symm
    exact (circleTubeMap_mem_disc_iff he heb hD q).2 (by
      simpa [handleTorus_of_norm_le hq] using hp)

/-- The sphere seen in the handle is the core. -/
theorem inrMap_mem_traceSphere_iff (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier)) (p : Handle) :
    inrMap (e ∘ T.circleTubeMap) handleTorus p ∈ traceSphere T e D ↔ p.1.1 = 0 := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  refine ⟨?_, fun h => Or.inr ⟨p, h, rfl⟩⟩
  rintro (⟨y, hy, h⟩ | ⟨p', hp, h⟩)
  · obtain ⟨q, hq, rfl, rfl⟩ :=
      (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 h
    rw [handleTorus_of_norm_le hq]
    exact (circleTubeMap_mem_disc_iff he heb hD q).1 hy
  · exact (isClosedEmbedding_inrMap hQ hj isTopologicalManifold_handle
      isEmbedding_handleTorus).injective h ▸ hp

/-- A positive radius times a direction is not zero. -/
private theorem radius_ne_zero {z : ℂ} (hz : z ≠ 0) (s : I) :
    (((1 - (s : ℝ)) * ‖z‖ + s : ℝ) : ℂ) * (Complex.circleArg z : ℂ) ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) (Circle.coe_ne_zero _)
  rcases s.2.1.lt_or_eq with hs | hs
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) (norm_nonneg z)) hs
  · simpa [← hs] using hz

/-- **The complement of the sphere in two pieces.** -/
theorem exists_traceCover (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier)) :
    ∃ A B : Set (Glued (e ∘ T.circleTubeMap) handleTorus),
      IsCoverSquare (A ∩ B) A B (traceSphere T e D)ᶜ ∧ IsPathConnected (A ∩ B) ∧
      (∀ x, x ∉ D → inlMap _ _ x ∈ A) ∧
      (∀ p : Handle, p.1.1 ≠ 0 → ‖p.1.2‖ < 1 → inrMap _ _ p ∈ B) ∧
      ∃ (ρ : C(↥A, ↥Dᶜ)) (w : C(↥B, Circle)) (φ : C(↥(A ∩ B), T.exterior)),
        (∀ (x : ↥Dᶜ) (h : inlMap _ _ x.1 ∈ A), ρ ⟨inlMap _ _ x.1, h⟩ = x) ∧
        (∀ (p : Handle) (h : inrMap _ _ p ∈ B), w ⟨inrMap _ _ p, h⟩ = Complex.circleArg p.1.1) ∧
        (∀ o : ↥(A ∩ B), ∃ q, T.toSurgery (φ o) = T.newTorus q ∧ q.2 = w ⟨o.1, o.2.2⟩) ∧
        ∀ κ : C(T.exterior, ↥Dᶜ), (∀ x, (κ x : Q) = e x) →
          (ρ.comp (ContinuousMap.inclusion inter_subset_left)).Homotopic (κ.comp φ) := by
  have := hQ.t2Space
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  set l := inlMap (e ∘ T.circleTubeMap) handleTorus
  set r := inrMap (e ∘ T.circleTubeMap) handleTorus
  have hl : IsClosedEmbedding l :=
    isClosedEmbedding_inlMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  have hr : IsClosedEmbedding r :=
    isClosedEmbedding_inrMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  have hcov : ∀ x, (∃ y, l y = x) ∨ ∃ p, r p = x := fun x =>
    (GluedSpace.exists_inl_or_inr x).imp (fun ⟨y, h⟩ => ⟨y, h.symm⟩) fun ⟨p, h⟩ => ⟨p, h.symm⟩
  have hlr : ∀ {x p}, l x = r p ↔
      ∃ q, ‖q.2‖ ≤ 1 ∧ e (T.circleTubeMap q) = x ∧ handleTorus q = p := fun {x p} =>
    inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective
  have hlS : ∀ x, l x ∈ traceSphere T e D ↔ x ∈ D := inlMap_mem_traceSphere_iff he heb hD
  have hrS : ∀ p, r p ∈ traceSphere T e D ↔ p.1.1 = 0 := inrMap_mem_traceSphere_iff hQ he heb hD
  have hrl : ∀ p : Handle, r p ∈ range l ↔ ‖p.1.2‖ = 1 := fun p => by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨q, hq, -, rfl⟩ := hlr.1 hx
      rw [handleTorus_of_norm_le hq]
      exact Circle.norm_coe q.1
    · intro h1
      let u : Circle := ⟨p.1.2, mem_sphere_zero_iff_norm.2 h1⟩
      have hq : ‖p.1.1‖ ≤ 1 := (norm_fst_le p.1).trans (mem_closedBall_zero_iff.1 p.2)
      exact ⟨e (T.circleTubeMap (u, p.1.1)), hlr.2 ⟨(u, p.1.1), hq, rfl, Subtype.ext (by
        rw [handleTorus_of_norm_le hq])⟩⟩
  set S := traceSphere T e D
  have hS : IsClosed S := (hl.isClosedMap _ hD.isProperSubmanifold.2.1).union
    (hr.isClosedMap _ (isClosed_eq (by fun_prop) continuous_const))
  set A := Sᶜ ∩ (r '' {p | p.1.2 = 0})ᶜ with hA
  set B := (range l)ᶜ ∩ Sᶜ with hB
  have hAo : IsOpen A := hS.isOpen_compl.inter
    (hr.isClosedMap _ (isClosed_eq (by fun_prop) continuous_const)).isOpen_compl
  have hrA : ∀ p, r p ∈ A ↔ p.1.1 ≠ 0 ∧ p.1.2 ≠ 0 := fun p => by
    simp [hA, hrS, hr.injective.mem_set_image]
  have hrB : ∀ p, r p ∈ B ↔ p.1.1 ≠ 0 ∧ ‖p.1.2‖ < 1 := fun p => by
    simp only [hB, mem_inter_iff, mem_compl_iff, hrS, hrl]
    exact ⟨fun h => ⟨h.2, (norm_snd_handle p).lt_of_ne h.1⟩, fun h => ⟨h.2.ne, h.1⟩⟩
  have hlA : ∀ x, x ∉ D → l x ∈ A := fun x hx => ⟨mt (hlS x).1 hx, by
    rintro ⟨p, hp : p.1.2 = 0, h⟩
    obtain ⟨q, hq, -, rfl⟩ := hlr.1 h.symm
    simp [handleTorus_of_norm_le hq, Circle.coe_ne_zero] at hp⟩
  have hBr : ∀ x : ↥B, (x : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ range r := fun x =>
    (hcov x).resolve_left fun ⟨y, hy⟩ => x.2.1 ⟨y, hy⟩
  let pB : C(↥B, Handle) := ⟨fun x => hr.isEmbedding.toHomeomorph.symm ⟨x.1, hBr x⟩,
    hr.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hpB : ∀ x, r (pB x) = x.1 := fun x =>
    congrArg Subtype.val (hr.isEmbedding.toHomeomorph.apply_symm_apply ⟨x.1, hBr x⟩)
  have hpB' : ∀ x, (pB x).1.1 ≠ 0 ∧ ‖(pB x).1.2‖ < 1 := fun x =>
    (hrB _).1 (by rw [hpB]; exact x.2)
  let w : C(↥B, Circle) := ⟨fun x => Complex.circleArg (pB x).1.1,
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := Complex.circleArg)
      (Complex.continuousAt_circleArg (hpB' x).1) (by fun_prop)⟩
  -- the overlap
  have hO : ∀ o : ↥(A ∩ B), (pB ⟨o.1, o.2.2⟩).1.1 ≠ 0 ∧ (pB ⟨o.1, o.2.2⟩).1.2 ≠ 0 := fun o =>
    (hrA _).1 (by rw [hpB]; exact o.2.1)
  let pO : C(↥(A ∩ B), Handle) := pB.comp (ContinuousMap.inclusion inter_subset_right)
  let vO : C(↥(A ∩ B), Circle) := w.comp (ContinuousMap.inclusion inter_subset_right)
  let uO : C(↥(A ∩ B), Circle) := ⟨fun o => Complex.circleArg (pO o).1.2,
    continuous_iff_continuousAt.2 fun o => ContinuousAt.comp (g := Complex.circleArg)
      (Complex.continuousAt_circleArg (hO o).2) (by fun_prop)⟩
  let φ : C(↥(A ∩ B), T.exterior) := ⟨fun o => T.framingTorus (uO o, vO o),
    T.isClosedEmbedding_framingTorus.continuous.comp (uO.continuous.prodMk vO.continuous)⟩
  -- the retraction
  have hglue : ∀ y, (id : Q → Q) (seam (e ∘ T.circleTubeMap) y) =
      (fun p : Handle => e (T.circleTubeMap (Complex.circleArg p.1.2, p.1.1)))
        (seam handleTorus y) := fun y => by
    have h : (handleTorus (y.1, (y.2 : ℂ))).1 = ((y.2 : ℂ), (y.1 : ℂ)) :=
      handleTorus_of_norm_le (mem_closedBall_zero_iff.1 y.2.2)
    simp [seam, h, Complex.circleArg_coe]
  let F : Glued (e ∘ T.circleTubeMap) handleTorus → Q := GluedSpace.desc id
    (fun p : Handle => e (T.circleTubeMap (Complex.circleArg p.1.2, p.1.1))) hglue
  have hFl : ∀ x, F (l x) = x := fun x => rfl
  have hFr : ∀ p, F (r p) = e (T.circleTubeMap (Complex.circleArg p.1.2, p.1.1)) := fun p => rfl
  have hFlc : ContinuousOn F (range l) := by
    rw [← image_univ, hl.isInducing.continuousOn_image_iff]
    exact continuousOn_id
  have hFrc : ContinuousOn F (r '' {p | p.1.2 ≠ 0}) := by
    rw [hr.isInducing.continuousOn_image_iff]
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    exact (e.continuous.comp T.circleTubeMap.continuous).continuousAt.comp
      (f := fun p : Handle => (Complex.circleArg p.1.2, p.1.1))
      ((ContinuousAt.comp (g := Complex.circleArg) (f := fun p : Handle => p.1.2)
        (Complex.continuousAt_circleArg hp) (by fun_prop)).prodMk (by fun_prop))
  have hFc : Continuous fun x : ↥A => F x.1 := by
    rw [← continuousOn_univ]
    refine ContinuousOn.mono ?_ (show (univ : Set ↥A) ⊆
      Subtype.val ⁻¹' range l ∪ Subtype.val ⁻¹' range r from
      fun x _ => (hcov x.1).imp id id)
    refine ContinuousOn.union_of_isClosed (hFlc.comp continuous_subtype_val.continuousOn
        fun x hx => hx) (hFrc.comp continuous_subtype_val.continuousOn ?_)
      (hl.isClosed_range.preimage continuous_subtype_val)
      (hr.isClosed_range.preimage continuous_subtype_val)
    rintro x ⟨p, hp⟩
    exact ⟨p, ((hrA p).1 (hp ▸ x.2)).2, hp⟩
  have hFD : ∀ x : ↥A, F x.1 ∉ D := by
    rintro ⟨x, hx⟩
    rcases hcov x with ⟨y, rfl⟩ | ⟨p, rfl⟩
    · rw [hFl]
      exact fun h => hx.1 ((hlS y).2 h)
    · rw [hFr, circleTubeMap_mem_disc_iff he heb hD]
      exact ((hrA p).1 hx).1
  let ρ : C(↥A, ↥Dᶜ) := ⟨fun x => ⟨F x.1, hFD x⟩, hFc.subtype_mk _⟩
  refine ⟨A, B, ⟨hAo, hl.isClosed_range.isOpen_compl.inter hS.isOpen_compl, rfl, ?_⟩, ?_, hlA,
    fun p h1 h2 => (hrB p).2 ⟨h1, h2⟩, ρ, w, φ, fun x h => Subtype.ext (hFl x.1), fun p h => ?_,
    fun o => ?_, fun κ hκ => ?_⟩
  · refine Subset.antisymm (union_subset inter_subset_left inter_subset_right) fun x hx => ?_
    by_cases h : x ∈ r '' {p | p.1.2 = 0}
    · obtain ⟨p, hp : p.1.2 = 0, rfl⟩ := h
      exact Or.inr ((hrB p).2 ⟨mt (hrS p).2 hx, by simp [hp]⟩)
    · exact Or.inl ⟨hx, h⟩
  · have h01 : PathConnectedSpace ↥(Ioc (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Ioc (0 : ℝ) 1).isPathConnected (nonempty_Ioc.2 one_pos))
    have h01' : PathConnectedSpace ↥(Ioo (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Ioo (0 : ℝ) 1).isPathConnected (nonempty_Ioo.2 one_pos))
    let Ψ : (↥(Ioc (0 : ℝ) 1) × Circle) × (↥(Ioo (0 : ℝ) 1) × Circle) → Handle := fun q =>
      ⟨(((q.1.1 : ℝ) : ℂ) * (q.1.2 : ℂ), ((q.2.1 : ℝ) : ℂ) * (q.2.2 : ℂ)), by
        simp [Prod.norm_def, abs_of_pos q.1.1.2.1, abs_of_pos q.2.1.2.1, Circle.norm_coe,
          q.1.1.2.2, q.2.1.2.2.le]⟩
    have hΨ : Continuous Ψ := Continuous.subtype_mk (by fun_prop) _
    have hrange : range (r ∘ Ψ) = A ∩ B := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨q, rfl⟩
        refine ⟨(hrA _).2 ⟨?_, ?_⟩, (hrB _).2 ⟨?_, ?_⟩⟩
        all_goals simp [Ψ, q.1.1.2.1.ne', q.2.1.2.1.ne', abs_of_pos q.2.1.2.1, Circle.norm_coe,
          q.2.1.2.2]
      · obtain ⟨p, rfl⟩ := hBr ⟨x, hx.2⟩
        obtain ⟨h1, h2⟩ := (hrA p).1 hx.1
        refine ⟨((⟨‖p.1.1‖, norm_pos_iff.2 h1,
            (norm_fst_le p.1).trans (mem_closedBall_zero_iff.1 p.2)⟩, Complex.circleArg p.1.1),
          (⟨‖p.1.2‖, norm_pos_iff.2 h2, ((hrB p).1 hx.2).2⟩, Complex.circleArg p.1.2)), ?_⟩
        refine congrArg r (Subtype.ext (Prod.ext ?_ ?_)) <;> exact Complex.norm_mul_circleArg _
    rw [← hrange]
    exact isPathConnected_range (r.continuous.comp hΨ)
  · exact congrArg (fun q : Handle => Complex.circleArg q.1.1) (hr.injective (hpB ⟨r p, h⟩))
  · obtain ⟨t, ht⟩ := Circle.exp_surjective (uO o)
    refine ⟨(SolidTorusExtension.circleToDisc (uO o), vO o),
      T.toSurgery_eq_newTorus_iff.2 ⟨t, ?_, ?_⟩, rfl⟩
    · show (T.framingTorus (uO o, vO o) : Sphere₃) = _
      rw [← ht, T.framingTorus_exp]
    · show (uO o : ℂ) = _
      rw [← ht, Circle.coe_exp]
  · let z : I × ↥(A ∩ B) → ℂ := fun q =>
      (((1 - (q.1 : ℝ)) * ‖(pO q.2).1.1‖ + q.1 : ℝ) : ℂ) * (vO q.2 : ℂ)
    have hz : Continuous z := by fun_prop
    have hzD : ∀ q, e (T.circleTubeMap (uO q.2, z q)) ∉ D := fun q h =>
      radius_ne_zero (hO q.2).1 q.1 ((circleTubeMap_mem_disc_iff he heb hD _).1 h)
    refine ⟨{ toFun := fun q => ⟨_, hzD q⟩
              continuous_toFun := ((e.continuous.comp T.circleTubeMap.continuous).comp
                ((uO.continuous.comp continuous_snd).prodMk hz)).subtype_mk _
              map_zero_left := fun o => Subtype.ext ?_
              map_one_left := fun o => Subtype.ext ?_ }⟩
    · show e (T.circleTubeMap (uO o, z (0, o))) = F o.1
      rw [← hpB ⟨o.1, o.2.2⟩, hFr]
      simp [z, vO, w, pO, uO, Complex.norm_mul_circleArg]
      rfl
    · show e (T.circleTubeMap (uO o, z (1, o))) = (κ (φ o) : Q)
      obtain ⟨t, ht⟩ := Circle.exp_surjective (uO o)
      rw [hκ, show z (1, o) = (vO o : ℂ) by simp [z], ← ht, T.circleTubeMap_exp]
      show _ = e (T.framingTorus (uO o, vO o) : Sphere₃)
      rw [← ht, T.framingTorus_exp]

/-- **The complement of the sphere is path connected** when that of the disc is. -/
theorem pathConnectedSpace_compl_traceSphere (hQ : IsTopologicalManifold 4 Q)
    (he : IsEmbedding e) (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier))
    [PathConnectedSpace ↥Dᶜ] : PathConnectedSpace ↥(traceSphere T e D)ᶜ := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  set l := inlMap (e ∘ T.circleTubeMap) handleTorus
  set r := inrMap (e ∘ T.circleTubeMap) handleTorus
  let j : C(↥Dᶜ, ↥(traceSphere T e D)ᶜ) :=
    ⟨fun x => ⟨l x.1, mt (inlMap_mem_traceSphere_iff he heb hD x.1).1 x.2⟩,
      (l.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hjoin : ∀ x : ↥(traceSphere T e D)ᶜ, ∃ y, Joined x (j y) := by
    rintro ⟨x, hx⟩
    rcases GluedSpace.exists_inl_or_inr x with ⟨y, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨⟨y, mt (inlMap_mem_traceSphere_iff he heb hD y).2 hx⟩, Joined.refl _⟩
    have hp : p.1.1 ≠ 0 := mt (inrMap_mem_traceSphere_iff hQ he heb hD p).2 hx
    have hmem : ∀ t : I, ((p.1.1, (1 - (t : ℝ)) • p.1.2 + (t : ℝ) • (1 : ℂ)) : ℂ × ℂ) ∈
        closedBall (0 : ℂ × ℂ) 1 := fun t => by
      have h := mem_closedBall_zero_iff.1 p.2
      rw [mem_closedBall_zero_iff, Prod.norm_mk]
      refine max_le ((norm_fst_le p.1).trans h) (mem_closedBall_zero_iff.1 ?_)
      exact (convex_closedBall (0 : ℂ) 1) (mem_closedBall_zero_iff.2 (norm_snd_handle p))
        (by simp) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
    let c : C(I, Handle) := ⟨fun t => ⟨_, hmem t⟩, (by fun_prop : Continuous fun t : I =>
      ((p.1.1, (1 - (t : ℝ)) • p.1.2 + (t : ℝ) • (1 : ℂ)) : ℂ × ℂ)).subtype_mk hmem⟩
    have hc : ∀ t, r (c t) ∈ (traceSphere T e D)ᶜ := fun t =>
      mt (inrMap_mem_traceSphere_iff hQ he heb hD (c t)).1 hp
    have hy : e (T.circleTubeMap (1, p.1.1)) ∉ D :=
      mt (circleTubeMap_mem_disc_iff he heb hD _).1 hp
    have hq : ‖p.1.1‖ ≤ 1 := (norm_fst_le p.1).trans (mem_closedBall_zero_iff.1 p.2)
    refine ⟨⟨_, hy⟩, ⟨{ toFun := fun t => ⟨r (c t), hc t⟩
                        continuous_toFun := (r.continuous.comp c.continuous).subtype_mk _
                        source' := ?_
                        target' := ?_ }⟩⟩
    · exact Subtype.ext (congrArg r (Subtype.ext (by simp [c])))
    · refine Subtype.ext ((inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).2
        ⟨(1, p.1.1), hq, rfl, Subtype.ext ?_⟩).symm
      simp [c, handleTorus_of_norm_le (q := ((1 : Circle), p.1.1)) hq]
  obtain ⟨y₀⟩ : Nonempty ↥Dᶜ := PathConnectedSpace.nonempty
  refine ⟨⟨j y₀⟩, fun a b => ?_⟩
  obtain ⟨y, hy⟩ := hjoin a
  obtain ⟨z, hz⟩ := hjoin b
  exact hy.trans ((Joined.trans ⟨(PathConnectedSpace.somePath y z).map j.continuous⟩ hz.symm))

end FarTopology.CG
