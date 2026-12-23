/-
Readings of stated webs of the thickened half-plane.
-/
import Canon.Lemmas.Skein.SLnCounit.CubeMap
import Canon.Lemmas.Skein.SLnCounit.Drawing
import Canon.Lemmas.Skein.SLnCut.FramingTurn
import Canon.Lemmas.Skein.SLnCut.FramedPoints

/-!
# Readings of stated webs of the half-plane

Parametrised circles and edges of a web of the thickened half-plane are read in cube coordinates.
When the incidences and the height order of a net are those of the ends of the edges, this gives
a reading of a web, and every stated web is presented in this way.

## Main definitions

* `Skein.SLnCounit.Net.Fits`: a net has the incidences of given edges.
* `Skein.SLnCounit.Reading.Reads`: a reading is that of given circles and edges.
* `Skein.SLnCounit.Reading.Presents`: a reading with states presents a stated web.

## Main results

* `Skein.SLnCounit.Reading.Reads.isWeb`: such a reading is a reading of a web.
* `Skein.SLnCounit.exists_presents`: every stated web is presented.
-/

open scoped Manifold ContDiff Topology
open Set Bundle

noncomputable section

namespace Skein.SLnCounit

/-- The tangent vectors of the thickened half-plane. -/
abbrev HalfPlaneTangent : Type :=
  TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)

/-- A tangent vector in cube coordinates: its base point with the vector there. -/
def cubeTangent (X : HalfPlaneTangent) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (cubeCoord X.proj, cubeDeriv X.proj X.2)

/-- The velocity of the base curve in cube coordinates. -/
def cubeVelocity (F : ℝ → HalfPlaneTangent) (s : Set ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  cubeDeriv (F t).proj (curveVelocity F s t)

/-- Cube coordinates of tangent vectors are continuous. -/
theorem continuous_cubeTangent : Continuous cubeTangent := by
  have h := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ)).continuous.comp
    (contMDiff_cubeCoord.continuous_tangentMap (by simp))
  refine Continuous.congr (f := fun X => ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ))
    (tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) cubeCoord X) :
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) h fun X => ?_
  exact Prod.ext rfl (congrArg (fun L : _ →L[ℝ] ℝ × ℝ × ℝ => L X.2)
    (hasMFDerivAt_cubeCoord X.proj).mfderiv)

/-- The derivative of the cube coordinates is injective. -/
theorem injective_cubeDeriv (p : EuclideanHalfSpace 2 × ℝ) : Function.Injective (cubeDeriv p) :=
  injective_cubeMapDeriv _

/-- The velocity in cube coordinates is the derivative of the base curve there. -/
theorem hasDerivWithinAt_cubeVelocity {F : ℝ → HalfPlaneTangent} {s : Set ℝ}
    (hF : IsFramedCurve F s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r => cubeCoord (F r).proj) (cubeVelocity F s t) s t := by
  have h := (hasMFDerivAt_cubeCoord (F t).proj).comp_hasMFDerivWithinAt t
    ((hF.1 t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  obtain ⟨L, h', hL⟩ : ∃ L : ℝ →L[ℝ] ℝ × ℝ × ℝ,
      HasFDerivWithinAt (fun r => cubeCoord (F r).proj) L s t ∧ L 1 = cubeVelocity F s t :=
    ⟨_, hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h, rfl⟩
  exact hL ▸ h'.hasDerivWithinAt

/-- The velocity and the framing stay independent in cube coordinates. -/
theorem linearIndependent_cubeVelocity {F : ℝ → HalfPlaneTangent} {s : Set ℝ}
    (hF : IsFramedCurve F s) {t : ℝ} (ht : t ∈ s) :
    LinearIndependent ℝ ![cubeVelocity F s t, (cubeTangent (F t)).2] := by
  have h := hF.2.2 t ht
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b hab
  refine h a b (injective_cubeDeriv (F t).proj ?_)
  have e : ∀ (L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ × ℝ × ℝ) (v w), a • L v + b • L w = 0 →
      L (a • v + b • w) = L 0 := fun L v w h => by
    rw [map_zero, map_add, map_smul, map_smul, h]
  exact e _ _ _ hab

/-- The velocities of a smooth family of curves depend continuously, in cube coordinates, on the
parameter and the time. -/
theorem continuousOn_cubeVelocity {F : ℝ → ℝ → HalfPlaneTangent} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (F p.1 p.2).proj)
      (univ ×ˢ s)) :
    ContinuousOn (fun p : ℝ × ℝ => cubeVelocity (F p.1) s p.2) (univ ×ˢ s) :=
  (continuous_snd.comp continuous_cubeTangent).comp_continuousOn
    (continuousOn_curveVelocity_family hs hF)

/-- The velocity of a framed curve is continuous in cube coordinates. -/
theorem continuousOn_cubeVelocity_curve {F : ℝ → HalfPlaneTangent} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hF : IsFramedCurve F s) : ContinuousOn (cubeVelocity F s) s :=
  (continuousOn_cubeVelocity (F := fun _ => F) hs
    (hF.1.comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2)).comp
      (f := fun t : ℝ => ((0 : ℝ), t)) (continuousOn_const.prodMk continuousOn_id)
      fun _ ht => ⟨mem_univ _, ht⟩

/-- The velocity of a periodic curve is periodic in cube coordinates. -/
theorem cubeVelocity_add_one {F : ℝ → HalfPlaneTangent} (hF : IsFramedCurve F univ)
    (hper : ∀ t, F (t + 1) = F t) (t : ℝ) :
    cubeVelocity F univ (t + 1) = cubeVelocity F univ t := by
  unfold cubeVelocity
  rw [hper t]
  exact congrArg (cubeDeriv (F t).proj) (curveVelocity_add_one hF hper t)

/-- The boundary line of the half-plane is connected. -/
theorem isPreconnected_boundary_halfPlane :
    IsPreconnected ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
  let f : ℝ → EuclideanHalfSpace 2 := fun y => ⟨!₂[0, y], by simp⟩
  have hc : Continuous f := Continuous.subtype_mk (by fun_prop) _
  suffices (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = range f from this ▸ isPreconnected_range hc
  refine Set.ext fun x => ?_
  rw [Manifold.mem_boundary_euclideanHalfSpace_iff]
  constructor
  · exact fun h => ⟨x.1 1, Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [f, h])⟩
  · rintro ⟨y, rfl⟩
    simp [f]

/-- A point is inner exactly when it is off the boundary line. -/
theorem mem_interior_halfPlane_iff (x : EuclideanHalfSpace 2) :
    x ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) ↔
      x ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, not_not]

variable {n : ℕ}

/-- Ends on the wall at one height are the same end. -/
theorem IsWebParam.eq_of_height_eq {nC nE : ℕ} {c : Fin nC → ℝ → HalfPlaneTangent}
    {e : Fin nE → ℝ → HalfPlaneTangent} (h : IsWebParam n c e) {x y : Fin nE × Bool}
    (hx : (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hy : (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
    (hh : (endFrame e x).proj.2 = (endFrame e y).proj.2) : x = y :=
  h.2.2.2.2.2.2.1 x y hx hy
    ((isPreconnected_boundary_halfPlane.connectedComponentIn hx).trans
      (isPreconnected_boundary_halfPlane.connectedComponentIn hy).symm) hh

/-- The net has the incidences and the height order of the ends of the edges. -/
structure Net.Fits (N : Net n) (e : Fin N.edges → ℝ → HalfPlaneTangent) : Prop where
  /-- End points are on the wall. -/
  mem_boundary : ∀ x i, N.attach x = .inl i →
    (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)
  /-- Vertices are inner points. -/
  mem_interior : ∀ x v, N.attach x = .inr v →
    (endFrame e x).proj.1 ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2)
  /-- The ends at a vertex are those at its point. -/
  vertex_iff : ∀ x y v, N.attach x = .inr v →
    (N.attach y = .inr v ↔ (endFrame e y).proj = (endFrame e x).proj)
  /-- The end points are numbered by increasing height. -/
  strictMono_height : StrictMono fun i => (endFrame e (N.freeEnd i)).proj.2

/-- Every edge system of a web has a net with its incidences. -/
theorem exists_net_fits {nC nE : ℕ} {c : Fin nC → ℝ → HalfPlaneTangent}
    {e : Fin nE → ℝ → HalfPlaneTangent} (h : IsWebParam n c e) :
    ∃ (V E : ℕ) (attach : Fin nE × Bool → Fin E ⊕ Fin V) (freeEnd : Fin E → Fin nE × Bool)
      (kind : Fin V → Bool) (h₁ : ∀ x i, attach x = .inl i ↔ freeEnd i = x)
      (h₂ : ∀ x v, attach x = .inr v → x.2 = kind v)
      (h₃ : ∀ v, {x | attach x = .inr v}.ncard = n),
      ({ loops := nC, edges := nE, vertices := V, ends := E, attach := attach,
         freeEnd := freeEnd, attach_eq_inl := h₁, kind := kind, side_eq := h₂,
         card_legs := h₃ } : Net n).Fits e := by
  classical
  set B : Set (Fin nE × Bool) :=
    {x | (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)} with hB
  set Q : Finset ℝ := B.toFinset.image fun x => (endFrame e x).proj.2 with hQ
  set P : Finset (EuclideanHalfSpace 2 × ℝ) := Bᶜ.toFinset.image fun x => (endFrame e x).proj
    with hP
  have hmemQ : ∀ x ∈ B, (endFrame e x).proj.2 ∈ Q := fun x hx =>
    Finset.mem_image.2 ⟨x, Set.mem_toFinset.2 hx, rfl⟩
  have hmemP : ∀ x, x ∉ B → (endFrame e x).proj ∈ P := fun x hx =>
    Finset.mem_image.2 ⟨x, Set.mem_toFinset.2 hx, rfl⟩
  have hQx : ∀ i : Fin Q.card, ∃ x ∈ B, (endFrame e x).proj.2 = Q.orderEmbOfFin rfl i := by
    intro i
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (Q.orderEmbOfFin_mem rfl i)
    exact ⟨x, Set.mem_toFinset.1 hx, hxe⟩
  choose fe hfeB hfe using hQx
  have hPx : ∀ v : Fin P.card, ∃ x, x ∉ B ∧ (endFrame e x).proj = (P.equivFin.symm v).1 := by
    intro v
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 (P.equivFin.symm v).2
    exact ⟨x, Set.mem_toFinset.1 hx, hxe⟩
  choose leg hlegB hleg using hPx
  set att : Fin nE × Bool → Fin Q.card ⊕ Fin P.card := fun x =>
    if hx : x ∈ B then .inl ((Q.orderIsoOfFin rfl).symm ⟨_, hmemQ x hx⟩)
    else .inr (P.equivFin ⟨_, hmemP x hx⟩) with hatt
  have hinl : ∀ x i, att x = .inl i ↔ x ∈ B ∧ (endFrame e x).proj.2 = Q.orderEmbOfFin rfl i := by
    intro x i
    by_cases hx : x ∈ B
    · simp only [hatt, dif_pos hx, Sum.inl.injEq, OrderIso.symm_apply_eq, hx, true_and,
        Subtype.ext_iff, Finset.coe_orderIsoOfFin_apply]
    · simp [hatt, hx]
  have hinr : ∀ x v, att x = .inr v ↔
      x ∉ B ∧ (endFrame e x).proj = (P.equivFin.symm v).1 := by
    intro x v
    by_cases hx : x ∈ B
    · simp [hatt, hx]
    · simp only [hatt, dif_neg hx, Sum.inr.injEq, ← Equiv.eq_symm_apply, hx, not_false_eq_true,
        true_and, Subtype.ext_iff]
  refine ⟨P.card, Q.card, att, fe, fun v => (leg v).2, fun x i => ?_, fun x v hx => ?_,
    fun v => ?_, ?_⟩
  · rw [hinl]
    exact ⟨fun hx => IsWebParam.eq_of_height_eq h (hfeB i) hx.1 ((hfe i).trans hx.2.symm),
      fun hx => hx ▸ ⟨hfeB i, hfe i⟩⟩
  · obtain ⟨hxB, hxv⟩ := (hinr x v).1 hx
    exact ((h.2.2.2.2.2.2.2 (leg v) ((mem_interior_halfPlane_iff _).2 (hlegB v))).2 x
      (hxv.trans (hleg v).symm)).1
  · have hs : {x | att x = .inr v} = {y | (endFrame e y).proj = (endFrame e (leg v)).proj} := by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, hinr, hleg v]
      refine ⟨fun hx => hx.2, fun hx => ⟨fun hxB => hlegB v ?_, hx⟩⟩
      rw [hB, mem_ofPred_eq, hleg v, ← hx]
      exact hxB
    rw [hs]
    exact (h.2.2.2.2.2.2.2 (leg v) ((mem_interior_halfPlane_iff _).2 (hlegB v))).1
  · refine ⟨fun x i hx => ((hinl x i).1 hx).1,
      fun x v hx => (mem_interior_halfPlane_iff _).2 ((hinr x v).1 hx).1,
      fun x y v hx => ?_, fun i j hij => ?_⟩
    · obtain ⟨hxB, hxv⟩ := (hinr x v).1 hx
      refine (hinr y v).trans ⟨fun hy => hy.2.trans hxv.symm, fun hy => ⟨fun hyB => hxB ?_,
        hy.trans hxv⟩⟩
      rw [hB, mem_ofPred_eq, ← hy]
      exact hyB
    · simpa only [hfe] using (Q.orderEmbOfFin rfl).strictMono hij

variable {N : Net n}

/-- The reading is that of the circles `c` and the edges `e` in cube coordinates. -/
structure Reading.Reads (γ : Reading N) (c : Fin N.loops → ℝ → HalfPlaneTangent)
    (e : Fin N.edges → ℝ → HalfPlaneTangent) : Prop where
  /-- The loops are the circles. -/
  loop_eq : ∀ i t, γ.loop i t = cubeCoord (c i t).proj
  /-- The velocities of the loops. -/
  loopVel_eq : ∀ i t, γ.loopVel i t = cubeVelocity (c i) univ t
  /-- The framings of the loops. -/
  loopFraming_eq : ∀ i t, γ.loopFraming i t = (cubeTangent (c i t)).2
  /-- The edges are the edges on `[0, 1]`. -/
  edge_eq : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ.edge j t = cubeCoord (e j t).proj
  /-- The velocities of the edges. -/
  edgeVel_eq : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ.edgeVel j t = cubeVelocity (e j) (Icc 0 1) t
  /-- The framings of the edges. -/
  edgeFraming_eq : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ.edgeFraming j t = (cubeTangent (e j t)).2

/-- The reading in cube coordinates of circles and edges. -/
def readingOf (N : Net n) (c : Fin N.loops → ℝ → HalfPlaneTangent)
    (e : Fin N.edges → ℝ → HalfPlaneTangent) : Reading N where
  loop i t := cubeCoord (c i t).proj
  loopVel i t := cubeVelocity (c i) univ t
  loopFraming i t := (cubeTangent (c i t)).2
  edge j t := cubeCoord (e j t).proj
  edgeVel j t := cubeVelocity (e j) (Icc 0 1) t
  edgeFraming j t := (cubeTangent (e j t)).2

/-- The reading of circles and edges reads them. -/
theorem readingOf_reads (N : Net n) (c : Fin N.loops → ℝ → HalfPlaneTangent)
    (e : Fin N.edges → ℝ → HalfPlaneTangent) : (readingOf N c e).Reads c e :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩

/-- The end time lies in the unit interval. -/
theorem endTime_mem_Icc (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endTime]

namespace Reading.Reads

variable {γ : Reading N} {c : Fin N.loops → ℝ → HalfPlaneTangent}
  {e : Fin N.edges → ℝ → HalfPlaneTangent} (hr : γ.Reads c e)
include hr

/-- The point at an end. -/
theorem pos_eq (x : Fin N.edges × Bool) : γ.pos x = cubeCoord (endFrame e x).proj :=
  hr.edge_eq x.1 _ (endTime_mem_Icc _)

/-- The velocity at an end. -/
theorem vel_eq (x : Fin N.edges × Bool) :
    γ.vel x = cubeDeriv (endFrame e x).proj (endVelocity e x) :=
  hr.edgeVel_eq x.1 _ (endTime_mem_Icc _)

/-- The framing at an end. -/
theorem frame_eq (x : Fin N.edges × Bool) :
    γ.frame x = cubeDeriv (endFrame e x).proj (endFraming e x) :=
  hr.edgeFraming_eq x.1 _ (endTime_mem_Icc _)

/-- A reading of circles and edges of a web with the incidences of the net is a reading of a
web. -/
theorem isWeb (h : IsWebParam n c e) (hN : N.Fits e) : γ.IsWeb := by
  obtain ⟨hc, he, hcc, hce, hee, hwall, -, hvert⟩ := h
  have below : ∀ p : EuclideanHalfSpace 2 × ℝ,
      p.1 ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) → (cubeCoord p).2.2 < 1 / 2 := fun p hp =>
    (cubeCoord_level_le p).lt_of_ne fun he' =>
      (mem_interior_halfPlane_iff _).1 hp ((cubeCoord_level_eq_half_iff p).1 he')
  have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  refine
    { loop_mem := fun i s _ => by rw [hr.loop_eq]; exact cubeMap_mem_openCube _
      edge_mem := fun j s hs => by rw [hr.edge_eq j s hs]; exact cubeMap_mem_openCube _
      loop_independent := fun i s _ => by
        rw [hr.loopVel_eq, hr.loopFraming_eq]
        exact linearIndependent_cubeVelocity (hc i).1 (mem_univ s)
      edge_independent := fun j s hs => by
        rw [hr.edgeVel_eq j s hs, hr.edgeFraming_eq j s hs]
        exact linearIndependent_cubeVelocity (he j).1 hs
      loop_injective := fun i i' s hs s' hs' heq => ?_
      loop_edge := fun i j s _ s' hs' => by
        rw [hr.loop_eq, hr.edge_eq j s' hs']
        exact fun heq => hce i j s s' hs' (injective_cubeCoord heq)
      edge_injective := fun j j' s hs s' hs' heq => ?_
      generic := fun x y v hx hy hxy a r ha heq => ?_
      end_order := fun i j hij => ?_
      loop_periodic := fun i s => by rw [hr.loop_eq, hr.loop_eq, (hc i).2.1 s]
      loopVel_periodic := fun i s => by
        rw [hr.loopVel_eq, hr.loopVel_eq, cubeVelocity_add_one (hc i).1 (hc i).2.1]
      loopFraming_periodic := fun i s => by
        rw [hr.loopFraming_eq, hr.loopFraming_eq, (hc i).2.1 s]
      joined := fun x y v hx hy => ?_
      end_level := fun i => by
        rw [hr.pos_eq, cubeCoord_level_eq_half_iff]
        exact hN.mem_boundary _ i ((N.attach_eq_inl _ _).2 rfl)
      end_framing := fun i => ?_
      loop_below := fun i s _ => by rw [hr.loop_eq]; exact below _ ((hc i).2.2 s)
      edge_below := fun j s hs hne => ?_
      loop_continuous := fun i => ?_
      loopFraming_continuous := fun i => ?_
      loop_hasDeriv := fun i s => ?_
      edge_continuous := fun j => ?_
      edgeFraming_continuous := fun j => ?_
      edge_hasDeriv := fun j s hs => ?_ }
  · -- loops meet only in themselves
    rw [hr.loop_eq, hr.loop_eq] at heq
    obtain ⟨rfl, k, hk⟩ := hcc i i' s s' (injective_cubeCoord heq)
    refine ⟨rfl, ?_⟩
    have h1 : (k : ℝ) ≤ 1 := by linarith [hs.1, hs'.2]
    have h2 : (-1 : ℝ) ≤ k := by linarith [hs.2, hs'.1]
    have h1' : k ≤ 1 := by exact_mod_cast h1
    have h2' : -1 ≤ k := by exact_mod_cast h2
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    · right; rw [hk]; simp
    · left; rw [hk]; simp
    · right; rw [hk]; simp
  · rw [hr.edge_eq j s hs, hr.edge_eq j' s' hs'] at heq
    rcases hee j j' s hs s' hs' (injective_cubeCoord heq) with h1 | ⟨h1, h2, h3⟩
    · exact Or.inl h1
    · obtain ⟨a, rfl⟩ : ∃ a, s = endTime a := h1.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
      obtain ⟨b, rfl⟩ : ∃ b, s' = endTime b := h2.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
      cases hx : N.attach (j, a) with
      | inl i => exact absurd (hN.mem_boundary _ i hx) ((mem_interior_halfPlane_iff _).1 h3)
      | inr v =>
        exact Or.inr ⟨a, b, v, rfl, rfl, hx,
          (hN.vertex_iff _ (j', b) v hx).2 (injective_cubeCoord heq).symm⟩
  · have hp : (endFrame e y).proj = (endFrame e x).proj := (hN.vertex_iff x y v hx).1 hy
    rcases ((hvert x (hN.mem_interior x v hx)).2 y hp).2.2 with h1 | h1
    · exact hxy h1.symm
    · refine h1 a r ha (injective_cubeDeriv (endFrame e x).proj ?_)
      rw [map_add, map_smul, map_smul]
      rw [hr.vel_eq, hr.vel_eq, hr.frame_eq, hp] at heq
      exact heq
  · show (γ.pos (N.freeEnd i)).1 < (γ.pos (N.freeEnd j)).1
    rw [hr.pos_eq, hr.pos_eq]
    exact strictMono_squash (hN.strictMono_height hij)
  · have hp : (endFrame e y).proj = (endFrame e x).proj := (hN.vertex_iff x y v hx).1 hy
    refine ⟨by rw [hr.pos_eq, hr.pos_eq, hp], ?_⟩
    have hf := ((hvert x (hN.mem_interior x v hx)).2 y hp).2.1
    rw [hr.frame_eq, hr.frame_eq]
    exact (congrArg (fun X : HalfPlaneTangent => cubeDeriv X.proj X.2) hf).symm
  · obtain ⟨r, hr0, hf⟩ := hwall (N.freeEnd i)
      (hN.mem_boundary _ i ((N.attach_eq_inl _ _).2 rfl))
    refine ⟨squashDeriv (endFrame e (N.freeEnd i)).proj.2 * r,
      mul_pos (squashDeriv_pos _) hr0, ?_⟩
    rw [hr.frame_eq, hf, cubeDeriv_vertical]
  · rw [hr.edge_eq j s hs]
    refine below _ ?_
    by_cases h1 : s = 0 ∨ s = 1
    · obtain ⟨a, rfl⟩ : ∃ a, s = endTime a := h1.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
      cases hx : N.attach (j, a) with
      | inl i => exact absurd hx (hne a i rfl)
      | inr v => exact hN.mem_interior _ v hx
    · rw [not_or] at h1
      exact (he j).2 s ⟨lt_of_le_of_ne hs.1 (Ne.symm h1.1), lt_of_le_of_ne hs.2 h1.2⟩
  · refine Continuous.congr ?_ fun t => (hr.loopVel_eq i t).symm
    exact continuousOn_univ.1 (continuousOn_cubeVelocity_curve uniqueDiffOn_univ (hc i).1)
  · refine Continuous.congr ?_ fun t => (hr.loopFraming_eq i t).symm
    exact (continuous_snd.comp continuous_cubeTangent).comp (continuousOn_univ.1 (hc i).1.2.1)
  · rw [funext (hr.loop_eq i), hr.loopVel_eq, ← hasDerivWithinAt_univ]
    exact hasDerivWithinAt_cubeVelocity (hc i).1 (mem_univ s)
  · exact (continuousOn_cubeVelocity_curve hu (he j).1).congr (hr.edgeVel_eq j)
  · exact ((continuous_snd.comp continuous_cubeTangent).comp_continuousOn (he j).1.2.1).congr
      (hr.edgeFraming_eq j)
  · rw [hr.edgeVel_eq j s hs]
    exact (hasDerivWithinAt_cubeVelocity (he j).1 hs).congr (hr.edge_eq j) (hr.edge_eq j s hs)

end Reading.Reads

/-- **A reading with states at the end points presents a stated web**: it is the reading of
circles and edges of the web, with the incidences of the net and with the states of the web. -/
def Reading.Presents (γ : Reading N) (σ : Fin N.ends → Fin n)
    (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) : Prop :=
  ∃ (c : Fin N.loops → ℝ → HalfPlaneTangent) (e : Fin N.edges → ℝ → HalfPlaneTangent)
    (s : Fin N.edges → Bool → Fin n),
    IsWebParam n c e ∧ W.frames = webFrames c e ∧ W.vertices = webVertices e ∧
      W.states = webStates e s ∧ N.Fits e ∧ γ.Reads c e ∧
      ∀ i, σ i = s (N.freeEnd i).1 (N.freeEnd i).2

/-- A reading that presents a web is a reading of a web. -/
theorem Reading.Presents.isWeb {γ : Reading N} {σ : Fin N.ends → Fin n}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (h : γ.Presents σ W) : γ.IsWeb := by
  obtain ⟨c, e, s, hp, -, -, -, hN, hr, -⟩ := h
  exact hr.isWeb hp hN

/-- **Every stated web is presented by a reading of a web.** -/
theorem exists_presents (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) :
    ∃ (N : Net n) (γ : Reading N) (σ : Fin N.ends → Fin n), γ.IsWeb ∧ γ.Presents σ W := by
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs⟩ := W.exists_param
  obtain ⟨V, E, att, fe, kind, h₁, h₂, h₃, hN⟩ := exists_net_fits hp
  let N : Net n :=
    { loops := nC, edges := nE, vertices := V, ends := E, attach := att, freeEnd := fe,
      attach_eq_inl := h₁, kind := kind, side_eq := h₂, card_legs := h₃ }
  exact ⟨N, readingOf N c e, fun i => s (fe i).1 (fe i).2,
    (readingOf_reads N c e).isWeb hp hN, c, e, s, hp, hf, hv, hs, hN, readingOf_reads N c e,
    fun _ => rfl⟩

end Skein.SLnCounit

end
