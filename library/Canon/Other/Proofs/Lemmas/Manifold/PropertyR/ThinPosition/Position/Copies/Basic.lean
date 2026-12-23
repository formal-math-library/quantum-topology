import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport

/-!
# Parallel copies of a surgery sphere

A surgery sphere in position is pushed off itself in the surgered manifold by a flow that, in the
new solid torus, only turns the core. Read in the three-sphere the flow fixes the knot and turns
each half open annulus of the planar piece about it, so the copies are surgery sphere data with
the same tube and their pieces are disjoint for small distinct times.

## Main definitions

* `Canon.PropertyR.SurgerySphere.ParallelCopies`, with `copy`, `push` and `family`

## Main results

* `Canon.PropertyR.SurgerySphere.ParallelCopies.planar_copy`
* `Canon.PropertyR.SurgerySphere.ParallelCopies.exists_disjoint`
* `Canon.PropertyR.SurgerySphere.IsInPosition.exists_parallelCopies`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere

local instance : Nonempty SphereThree := ⟨toSphereThree 0⟩

local instance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

variable {K : Knot}

/-- A flow of the surgered manifold that pushes the sphere off itself and in the new solid torus
only turns the core. -/
structure ParallelCopies (S : SurgerySphere K) where
  /-- The flow. -/
  flow : ℝ → S.surgered.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ S.surgered.carrier
  /-- Its effect on the core. -/
  turn : ℝ → Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle
  contMDiff_flow : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun p : ℝ × S.surgered.carrier => flow p.1 p.2
  contMDiff_turn : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞ fun p : ℝ × Circle => turn p.1 p.2
  flow_zero : ∀ x, flow 0 x = x
  flow_add : ∀ s t x, flow (s + t) x = flow s (flow t x)
  turn_zero : ∀ z, turn 0 z = z
  flow_newTube : ∀ t z w, flow t (S.newTube (z, w)) = S.newTube (turn t z, w)
  speed_pos : ∀ y, 0 < deriv (fun t => (invFun S.collar (flow t (S.collar (y, 0)))).2) 0
  eventually_disjoint : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Disjoint (flow t '' S.carrier) S.carrier

variable {S : SurgerySphere K}

/-- A sphere in position has parallel copies. -/
theorem IsInPosition.exists_parallelCopies (h : S.IsInPosition) : Nonempty S.ParallelCopies := by
  obtain ⟨σ, hσe, hσ, hnew, hmem⟩ := h.room
  obtain ⟨φ, ζ, hφ, hφ0, hφa, hζ, hζ0, htube, hspeed, hdisj⟩ :=
    exists_straight_flow hσ hσe.injective S.collar_isLocalDiffeomorph
      S.collar_isOpenEmbedding.injective S.marks hmem
  refine ⟨⟨φ, ζ, hφ, hζ, hφ0, hφa, hζ0, fun t z w => ?_, hspeed, hdisj⟩⟩
  rw [hnew, hnew, htube t z _ (BorromeanTubes.norm_squeeze_lt one_pos w).le]

namespace ParallelCopies

variable (C : S.ParallelCopies)

theorem turn_add (s t : ℝ) (z : Circle) : C.turn (s + t) z = C.turn s (C.turn t z) := by
  refine congrArg Prod.fst ((S.gluing.newTube_isOpenEmbedding ()).injective
    (a₁ := (C.turn (s + t) z, (0 : ℂ))) (a₂ := (C.turn s (C.turn t z), (0 : ℂ))) ?_)
  rw [← C.flow_newTube, ← C.flow_newTube, ← C.flow_newTube, C.flow_add]

theorem flow_neg_flow (t : ℝ) (x : S.surgered.carrier) : C.flow (-t) (C.flow t x) = x := by
  rw [← C.flow_add, neg_add_cancel, C.flow_zero]

theorem flow_flow_neg (t : ℝ) (x : S.surgered.carrier) : C.flow t (C.flow (-t) x) = x := by
  rw [← C.flow_add, add_neg_cancel, C.flow_zero]

/-- The flow keeps the new core. -/
theorem flow_mem_core_iff (t : ℝ) (x : S.surgered.carrier) :
    C.flow t x ∈ coreCircle S.newTube ↔ x ∈ coreCircle S.newTube := by
  refine ⟨fun ⟨z, hz⟩ => ⟨C.turn (-t) z, ?_⟩, fun ⟨z, hz⟩ => ⟨C.turn t z, ?_⟩⟩
  · show S.newTube (C.turn (-t) z, 0) = x
    rw [← C.flow_newTube, show S.newTube (z, 0) = C.flow t x from hz, C.flow_neg_flow]
  · show S.newTube (C.turn t z, 0) = C.flow t x
    rw [← C.flow_newTube, show S.newTube (z, 0) = x from hz]

theorem image_flow_carrier (t : ℝ) :
    C.flow t '' S.carrier = range fun x => C.flow t (S.collar (x, 0)) :=
  (range_comp _ _).symm

/-- The copy at time `t`. -/
def copy (t : ℝ) : SurgerySphere K where
  surgered := S.surgered
  tube := S.tube
  newTube := S.newTube
  map := S.map
  seifert := S.seifert
  gluing := S.gluing
  collar := C.flow t ∘ S.collar
  collar_isOpenEmbedding :=
    (C.flow t).toHomeomorph.isOpenEmbedding.comp S.collar_isOpenEmbedding
  collar_isLocalDiffeomorph := fun q =>
    (S.collar_isLocalDiffeomorph q).comp (g := C.flow t) _ _ ((C.flow t).isLocalDiffeomorph _)
  marks := S.marks.map (C.turn t).toEquiv.toEmbedding
  newTube_mem_iff := fun z w => by
    have hz : C.turn t (C.turn (-t) z) = z := by rw [← C.turn_add, add_neg_cancel, C.turn_zero]
    have e : S.newTube (z, w) = C.flow t (S.newTube (C.turn (-t) z, w)) := by
      rw [C.flow_newTube, hz]
    rw [show (range fun x => (C.flow t ∘ S.collar) (x, 0)) = C.flow t '' S.carrier from
      (C.image_flow_carrier t).symm, e, Injective.mem_set_image (f := ⇑(C.flow t))
        (C.flow t).injective, Finset.mem_map]
    refine (S.newTube_mem_iff _ w).trans ⟨fun h => ⟨_, h, hz⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩
    show C.turn (-t) (C.turn t u) ∈ S.marks
    rwa [← C.turn_add, neg_add_cancel, C.turn_zero]

theorem card_marks_copy (t : ℝ) : (C.copy t).marks.card = S.marks.card :=
  Finset.card_map _

theorem isMinimal_copy (hS : S.IsMinimal) (t : ℝ) : (C.copy t).IsMinimal :=
  ⟨fun h => hS.1 (by
      have h' := h.image (C.flow t).symm.toHomeomorph
      rw [carrier, ← range_comp] at h'
      rw [carrier]
      convert h' using 2
      funext x
      exact ((C.flow t).symm_apply_apply _).symm),
    fun S' hS' => (C.card_marks_copy t).trans_le (hS.2 S' hS')⟩

/-- The flow read in the three-sphere, fixing the knot. -/
def push (t : ℝ) (p : SphereThree) : SphereThree := by
  classical
  exact if p ∈ coreCircle S.tube then p
    else invFunOn S.map (coreCircle S.tube)ᶜ (C.flow t (S.map p))

theorem push_of_mem {p : SphereThree} (hp : p ∈ coreCircle S.tube) (t : ℝ) : C.push t p = p :=
  if_pos hp

theorem push_notMem_and_map_push {p : SphereThree} (hp : p ∉ coreCircle S.tube) (t : ℝ) :
    C.push t p ∉ coreCircle S.tube ∧ S.map (C.push t p) = C.flow t (S.map p) := by
  have hm : C.flow t (S.map p) ∈ S.map '' (coreCircle S.tube)ᶜ := by
    rw [S.image_map, mem_compl_iff, C.flow_mem_core_iff]
    exact S.image_map.subset (mem_image_of_mem _ hp)
  rw [push, if_neg hp]
  exact ⟨invFunOn_mem hm, invFunOn_eq hm⟩

theorem push_notMem {p : SphereThree} (hp : p ∉ coreCircle S.tube) (t : ℝ) :
    C.push t p ∉ coreCircle S.tube :=
  (C.push_notMem_and_map_push hp t).1

theorem map_push {p : SphereThree} (hp : p ∉ coreCircle S.tube) (t : ℝ) :
    S.map (C.push t p) = C.flow t (S.map p) :=
  (C.push_notMem_and_map_push hp t).2

theorem push_eq_of_map_eq {p q : SphereThree} {t : ℝ} (hp : p ∉ coreCircle S.tube)
    (hq : q ∉ coreCircle S.tube) (h : S.map q = C.flow t (S.map p)) : C.push t p = q :=
  S.injOn_map (C.push_notMem hp t) hq ((C.map_push hp t).trans h.symm)

theorem push_zero (p : SphereThree) : C.push 0 p = p := by
  by_cases hp : p ∈ coreCircle S.tube
  · exact C.push_of_mem hp 0
  · exact C.push_eq_of_map_eq hp hp (C.flow_zero _).symm

theorem push_add (s t : ℝ) (p : SphereThree) : C.push (s + t) p = C.push s (C.push t p) := by
  by_cases hp : p ∈ coreCircle S.tube
  · rw [C.push_of_mem hp, C.push_of_mem hp, C.push_of_mem hp]
  · refine C.push_eq_of_map_eq hp (C.push_notMem (C.push_notMem hp t) s) ?_
    rw [C.map_push (C.push_notMem hp t), C.map_push hp, C.flow_add]

/-- In the tube the push only turns the normal discs. -/
theorem push_tube (t : ℝ) (z : Circle) (w : ℂ) :
    C.push t (S.tube (z, w)) = S.tube (z, ‖w‖ * C.turn t (Circle.exp w.arg)) := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [C.push_of_mem ⟨z, rfl⟩]
    simp
  have hout : ∀ v : ℂ, v ≠ 0 → S.tube (z, v) ∉ coreCircle S.tube := fun v hv ⟨z', he⟩ =>
    hv (congrArg Prod.snd (S.seifert.1.isOpenEmbedding.injective he)).symm
  have hw' : (‖w‖ : ℂ) * (C.turn t (Circle.exp w.arg) : Circle) ≠ 0 :=
    mul_ne_zero (mod_cast norm_ne_zero_iff.2 hw) (Circle.coe_ne_zero _)
  refine C.push_eq_of_map_eq (hout w hw) (hout _ hw') ?_
  rw [S.gluing.gluing () z w hw, S.gluing.gluing () z _ hw', exchangeCircles, exchangeCircles,
    C.flow_newTube]
  congr 2
  · rw [Complex.arg_real_mul _ (norm_pos_iff.2 hw), Circle.exp_arg]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg w),
      Circle.norm_coe, mul_one]

theorem push_tube_ray (t : ℝ) (z u : Circle) {r : ℝ} (hr : 0 ≤ r) :
    C.push t (S.tube (z, r * u)) = S.tube (z, r * C.turn t u) := by
  rw [C.push_tube]
  rcases hr.eq_or_lt with rfl | hr
  · simp
  · simp [Complex.arg_real_mul _ hr, Circle.exp_arg, Circle.norm_coe, abs_of_pos hr]

theorem contMDiffAt_push {q : ℝ × SphereThree} (hq : q.2 ∉ coreCircle S.tube) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × SphereThree => C.push q.1 q.2) q := by
  have h := (contMDiffAt_invFunOn_of_injOn S.isOpen_compl_core S.injOn_map (C.push_notMem hq q.1)
    (S.isLocalDiffeomorphAt_map (C.push_notMem hq q.1))).1
  rw [C.map_push hq] at h
  have h' : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun q : ℝ × SphereThree => C.flow q.1 (S.map q.2)) q :=
    C.contMDiff_flow.contMDiffAt.comp q (contMDiffAt_fst.prodMk
      ((S.isLocalDiffeomorphAt_map hq).contMDiffAt.comp q contMDiffAt_snd))
  refine (h.comp q h').congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds (S.isOpen_compl_core.mem_nhds hq)] with p hp
  exact if_neg hp

theorem injective_push (t : ℝ) : Injective (C.push t) :=
  LeftInverse.injective (g := C.push (-t)) fun p => by
    rw [← C.push_add, neg_add_cancel, C.push_zero]

/-- Off the knot the push is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_push (t : ℝ) {p : SphereThree} (hp : p ∉ coreCircle S.tube) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (C.push t) p := by
  have hs : ∀ s, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (C.push s) (coreCircle S.tube)ᶜ := fun s q hq =>
    ((C.contMDiffAt_push (q := (s, q)) hq).comp q (f := fun q : SphereThree => (s, q))
      (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt
  exact ⟨{ toFun := C.push t
           invFun := C.push (-t)
           source := (coreCircle S.tube)ᶜ
           target := (coreCircle S.tube)ᶜ
           map_source' := fun _ hq => C.push_notMem hq t
           map_target' := fun _ hq => C.push_notMem hq _
           left_inv' := fun q _ => by rw [← C.push_add, neg_add_cancel, C.push_zero]
           right_inv' := fun q _ => by rw [← C.push_add, add_neg_cancel, C.push_zero]
           open_source := S.isOpen_compl_core
           open_target := S.isOpen_compl_core
           contMDiffOn_toFun := hs t
           contMDiffOn_invFun := hs (-t) }, hp, fun _ _ => rfl⟩

theorem continuous_push : Continuous fun q : ℝ × SphereThree => C.push q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q.2 ∈ coreCircle S.tube
  swap
  · exact (C.contMDiffAt_push hq).continuousAt
  obtain ⟨t, p⟩ := q
  obtain ⟨z, rfl⟩ := hq
  have he : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) S.tube) :=
    IsOpenEmbedding.id.prodMap S.seifert.1.isOpenEmbedding
  refine (he.continuousAt_iff (x := (t, (z, (0 : ℂ))))).1 ?_
  rw [show (fun q : ℝ × SphereThree => C.push q.1 q.2) ∘ Prod.map (id : ℝ → ℝ) S.tube =
      fun q => S.tube (q.2.1, ‖q.2.2‖ * C.turn q.1 (Circle.exp q.2.2.arg)) from
    funext fun q => C.push_tube q.1 q.2.1 q.2.2]
  refine S.seifert.1.isOpenEmbedding.continuous.continuousAt.comp
    (continuousAt_snd.fst.prodMk ?_)
  rw [ContinuousAt,
    show ((‖(0 : ℂ)‖ : ℂ) * (C.turn t (Circle.exp (0 : ℂ).arg) : Circle)) = 0 by simp]
  refine squeeze_zero_norm (fun q => le_of_eq ?_)
    ((continuous_snd.snd.norm).tendsto' (t, (z, (0 : ℂ))) 0 (by simp))
  simp [Circle.norm_coe]

theorem continuous_push_apply (t : ℝ) : Continuous (C.push t) :=
  C.continuous_push.comp (continuous_const.prodMk continuous_id)

/-- The piece of the copy is the pushed piece. -/
theorem planar_copy (t : ℝ) : (C.copy t).planar = C.push t '' S.planar := by
  refine Subset.antisymm (fun p hp => ?_) ?_
  · obtain ⟨hp1, x, hx⟩ := hp
    refine ⟨C.push (-t) p, ⟨C.push_notMem hp1 _, x, ?_⟩, by
      rw [← C.push_add, add_neg_cancel, C.push_zero]⟩
    show S.collar (x, 0) = S.map _
    rw [C.map_push hp1, show S.map p = C.flow t (S.collar (x, 0)) from hx.symm, C.flow_neg_flow]
  · rintro _ ⟨p, ⟨hp1, x, hx⟩, rfl⟩
    refine ⟨C.push_notMem hp1 t, x, ?_⟩
    show C.flow t (S.collar (x, 0)) = S.map _
    rw [C.map_push hp1, show S.map p = S.collar (x, 0) from hx.symm]

/-- For small distinct times the pieces of the copies are disjoint. -/
theorem exists_disjoint : ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) η, ∀ t' ∈ Icc (0 : ℝ) η, t ≠ t' →
    Disjoint (C.copy t).planar (C.copy t').planar := by
  obtain ⟨δ, hδ, hd⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 C.eventually_disjoint)
  refine ⟨δ / 2, half_pos hδ, fun t ht t' ht' hne => disjoint_left.2 fun p hp hp' => ?_⟩
  obtain ⟨-, x, hx⟩ := hp
  obtain ⟨-, x', hx'⟩ := hp'
  have h : Disjoint (C.flow (t' - t) '' S.carrier) S.carrier := hd (y := t' - t) (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.2, ht'.1], by linarith [ht'.2, ht.1]⟩) (sub_ne_zero.2 hne.symm)
  refine disjoint_left.1 h
    (show S.collar (x, 0) ∈ C.flow (t' - t) '' S.carrier from ⟨S.collar (x', 0), ⟨x', rfl⟩, ?_⟩)
    ⟨x, rfl⟩
  refine (C.flow t).injective ?_
  show C.flow t (C.flow (t' - t) (S.collar (x', 0))) = C.flow t (S.collar (x, 0))
  rw [← C.flow_add, add_sub_cancel]
  exact (hx'.trans hx.symm :)

/-- The height on the copy at time `t`, on the domain of the sphere itself. -/
def family (t : ℝ) (x : S.domain) : ℝ := (C.push t (S.param x)).1 3

theorem family_zero : C.family 0 = S.paramHeight :=
  funext fun x => by rw [family, C.push_zero]; rfl

theorem contMDiff_family :
    ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (uncurry C.family) := fun q =>
  contMDiff_sphereHeight.contMDiffAt.comp q
    ((C.contMDiffAt_push (q := (q.1, S.param q.2)) (S.param_notMem q.2)).comp q
      (f := fun q : ℝ × S.domain => (q.1, S.param q.2))
      (contMDiffAt_fst.prodMk (S.contMDiff_param.contMDiffAt.comp q contMDiffAt_snd)))

/-- The copy has the same domain. -/
theorem domain_copy (t : ℝ) : (C.copy t).domain = S.domain := by
  ext x
  exact not_congr (C.flow_mem_core_iff t _)

theorem param_copy (t : ℝ) (x : (C.copy t).domain) :
    (C.copy t).param x = C.push t (S.param ⟨x.1, (C.domain_copy t).le x.2⟩) :=
  (C.push_eq_of_map_eq (S.param_notMem _) ((C.copy t).param_notMem x) (by
    rw [S.map_param]
    exact (C.copy t).map_param x)).symm

/-- The level is regular for the copy at time `t` and for the knot. -/
def IsRegular (t r : ℝ) : Prop :=
  (∀ x, IsCriticalPoint (𝓡 2) (C.family t) x → C.family t x ≠ r) ∧
    r ∉ ThinPosition.height K '' ThinPosition.critical K

end ParallelCopies

end Canon.PropertyR.SurgerySphere
