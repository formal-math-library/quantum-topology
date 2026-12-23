import Canon.Lemmas.Skein.SLnCut.Crossings
import Canon.Lemmas.Skein.SLnCut.LiftsPieces
import Canon.Lemmas.Skein.SLnCut.TurnWeb
import Mathlib.Topology.UrysohnsLemma

/-!
# Turning a web into a position vertical at a wall

Functions `β`, `θ` with support in a compact set of a chart turn a web into vertical position
over `A` if the turned framing stays transversal and is upward at the crossings, near which
`β = 1`.  This is a property of the oriented framed points and the vertices alone, it is stable
in families of drawings, and such functions exist with any angle that is upward at the crossings.

## Main definitions

* `Skein.SLnCut.upPart`: the upward part of a turned framing in coordinates.
* `Skein.SLnCut.IsTurning A ψ K β θ F V`.

## Main results

* `Skein.SLnCut.IsTurning.isTurnableDrawing`: drawings can be turned.
* `Skein.SLnCut.eventually_isTurning`: stability in families.
* `Skein.SLnCut.exists_isTurning`: turnings exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

/-- The upward part of the framing `f` of a curve with velocity `v`, turned by `θ`. -/
def upPart (θ : ℝ) (v f : Coords) : ℝ :=
  (turnLin 1 θ (planePart v f)).2

/-- The upward part of a turned framing scales with the framed point. -/
theorem upPart_smul_add {v f : Coords} (hv : v 0 ≠ 0) {a : ℝ} (ha : a ≠ 0) (θ b c : ℝ) :
    upPart θ (a • v) (b • f + c • v) = b * upPart θ v f := by
  rw [upPart, upPart, planePart_smul_add hv ha, turnLin_smul]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {n nC nE : ℕ}

/-- The framed point `(x, v, f)` can be turned upward by `β` and `θ` on the set `K` of the
chart. -/
def IsUpright (ψ : Coords → S × ℝ) (K : Set Coords) (β θ : Coords → ℝ) (x : S × ℝ)
    (v f : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x) : Prop :=
  ∀ q ∈ K, ψ q = x → fibreCoord ψ x v 0 ≠ 0 ∧
    (β q = 1 → 0 < upPart (θ q) (fibreCoord ψ x v) (fibreCoord ψ x f))

/-- The functions `β` and `θ`, which vanish off the compact set `K` of the chart `ψ`, turn the
web with the oriented framed points `F` and the vertices `V` into vertical position over `A`. -/
structure IsTurning (A : Set S) (ψ : Coords → S × ℝ) (K : Set Coords) (β θ : Coords → ℝ)
    (F : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) (V : Set (S × ℝ)) : Prop where
  /-- The support is compact. -/
  isCompact : IsCompact K
  /-- The contraction is continuous. -/
  continuous_β : Continuous β
  /-- The angle is continuous. -/
  continuous_θ : Continuous θ
  /-- The contraction is between none and full. -/
  mem_Icc : ∀ q, β q ∈ Icc (0 : ℝ) 1
  /-- Off `K` nothing is turned. -/
  eq_zero : ∀ q ∉ K, β q = 0 ∧ θ q = 0
  /-- Vertices are not turned. -/
  notMem_vertices : ∀ q ∈ K, ψ q ∉ V
  /-- The framed points can be turned upward. -/
  frames : ∀ x ∈ F, IsUpright ψ K β θ x.1 x.2.1 x.2.2
  /-- Near the crossings the turning is full. -/
  one : ∀ p ∈ Sigma.fst '' F, p.1 ∈ A → ∃ q, ψ q = p ∧ ∀ᶠ q' in 𝓝 q, β q' = 1

variable {o : Manifold.Orientation I S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ} {K : Set Coords}
  {β θ : Coords → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- A chart of the thickened surface lies over the interior. -/
theorem fst_mem_interior (hψ : IsWallChart o A ch ψ) (q : Coords) : (ψ q).1 ∈ I.interior S := by
  have h1 : ψ q ∈ (I.prod 𝓘(ℝ, ℝ)).interior (S × ℝ) := hψ.isFibreChart.isInteriorPoint q
  rw [ModelWithCorners.interior_prod] at h1
  exact h1.1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Being upright is a property of the oriented framed point. -/
theorem IsUpright.smul_add {x : S × ℝ}
    {v f : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x} (h : IsUpright ψ K β θ x v f) {a b : ℝ} (ha : a ≠ 0)
    (hb : 0 < b) (c : ℝ) : IsUpright ψ K β θ x (a • v) (b • f + c • v) := by
  intro q hq hqx
  subst hqx
  obtain ⟨hv, hup⟩ := h q hq rfl
  have hsm : fibreCoord ψ (ψ q) (a • v) = a • fibreCoord ψ (ψ q) v := by
    simp [fibreCoord]; rfl
  have hlin : fibreCoord ψ (ψ q) (b • f + c • v) =
      b • fibreCoord ψ (ψ q) f + c • fibreCoord ψ (ψ q) v := by
    simp [fibreCoord]; rfl
  rw [hsm, hlin]
  refine ⟨by simp [ha, hv], fun h1 => ?_⟩
  rw [upPart_smul_add hv ha]
  exact mul_pos hb (hup h1)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The framed points of a drawing are upright if those of its parametrisation are. -/
theorem forall_isUpright_webFrames
    (hc : ∀ i t, IsUpright ψ K β θ (c i t).proj (curveVelocity (c i) univ t) (c i t).2)
    (he : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      IsUpright ψ K β θ (e j t).proj (curveVelocity (e j) (Icc 0 1) t) (e j t).2) :
    ∀ x ∈ webFrames c e, IsUpright ψ K β θ x.1 x.2.1 x.2.2 := by
  rintro x (hx | hx)
  · obtain ⟨i, t, -, a, b, d, ha, hb, rfl⟩ := mem_iUnion.1 hx
    exact (hc i t).smul_add ha.ne' hb d
  · obtain ⟨j, t, ht, a, b, d, ha, hb, rfl⟩ := mem_iUnion.1 hx
    exact (he j t ht).smul_add ha.ne' hb d

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The framed point of a circle is one of the web. -/
theorem mem_webFrames_circle (i : Fin nC) (t : ℝ) :
    (⟨(c i t).proj, curveVelocity (c i) univ t, (c i t).2⟩ :
      TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ webFrames c e :=
  .inl (mem_iUnion.2 ⟨i, t, trivial, 1, 1, 0, one_pos, one_pos, by simp⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The framed point of an edge is one of the web. -/
theorem mem_webFrames_edge (j : Fin nE) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (⟨(e j t).proj, curveVelocity (e j) (Icc 0 1) t, (e j t).2⟩ :
      TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ webFrames c e :=
  .inr (mem_iUnion.2 ⟨j, t, ht, 1, 1, 0, one_pos, one_pos, by simp⟩)

namespace IsTurning

variable (hψ : IsWallChart o A ch ψ) (h : IsTurning A ψ K β θ (webFrames c e) (webVertices e))
include hψ h

/-- A turning turns every drawing of the web. -/
theorem isTurnableDrawing : IsTurnableDrawing ψ β θ c e := by
  have key : ∀ x ∈ webFrames c e, IsTurnable ψ β θ x.1 x.2.1 x.2.2 := by
    intro x hx q hq hne
    have hqK : q ∈ K := by_contra fun hn => hne.elim (fun h1 => h1 (h.eq_zero q hn).1)
      fun h1 => h1 (h.eq_zero q hn).2
    obtain ⟨h1, h2⟩ := h.frames x hx q hqK hq
    exact ⟨h1, fun hb => by rw [hb]; exact h2 hb⟩
  refine ⟨fun i t => key _ (mem_webFrames_circle i t), fun j t ht =>
      key _ (mem_webFrames_edge j ht),
    fun x q hq => h.eq_zero q fun hqK => h.notMem_vertices q hqK ⟨?_, x, hq.symm⟩⟩
  exact fst_mem_interior hψ q

omit hψ [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Where a circle meets the support its velocity crosses the planes parallel to the wall. -/
theorem velocity_circle (i : Fin nC) (t : ℝ) (q : Coords) (hq : q ∈ K) (hqt : ψ q = (c i t).proj) :
    fibreCoord ψ (c i t).proj (curveVelocity (c i) univ t) 0 ≠ 0 :=
  (h.frames _ (mem_webFrames_circle i t) q hq hqt).1

omit hψ [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Where an edge meets the support its velocity crosses the planes parallel to the wall. -/
theorem velocity_edge (j : Fin nE) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (q : Coords) (hq : q ∈ K)
    (hqt : ψ q = (e j t).proj) :
    fibreCoord ψ (e j t).proj (curveVelocity (e j) (Icc 0 1) t) 0 ≠ 0 :=
  (h.frames _ (mem_webFrames_edge j ht) q hq hqt).1

/-- A drawing in transverse position becomes a transverse drawing. -/
theorem isTransverseDrawing (hT : IsTransversePosition A c e) :
    IsTransverseDrawing A (fun i => turnCurve ψ β θ (c i) univ)
      fun j => turnCurve ψ β θ (e j) (Icc 0 1) :=
  (h.isTurnableDrawing hψ).isTransverseDrawing hψ hT fun p hp hpA => by
    obtain ⟨q, hq, h1⟩ := h.one p hp hpA
    exact ⟨q, hq, h1.self_of_nhds⟩

/-- The turned drawing is a web. -/
theorem isWebParam [T2Space S] (hp : IsWebParam n c e) :
    IsWebParam n (fun i => turnCurve ψ β θ (c i) univ)
      fun j => turnCurve ψ β θ (e j) (Icc 0 1) :=
  (h.isTurnableDrawing hψ).isWebParam hψ hp h.continuous_β h.continuous_θ h.isCompact h.eq_zero
    h.velocity_circle h.velocity_edge

end IsTurning

/-- **A turned web exists and is deformed from the web.** -/
theorem IsTurning.exists_turned [T2Space S] (hψ : IsWallChart o A ch ψ) {W : FramedWeb I S n}
    (h : IsTurning A ψ K β θ W.frames W.vertices) :
    ∃ W' : FramedWeb I S n, W.Deformation W' ∧
      W'.frames = turnPair ψ β θ '' W.frames ∧ W'.vertices = W.vertices ∧ W'.states = W.states := by
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs⟩ := W.exists_param
  rw [hf, hv] at h
  exact deformation_turn_self hψ hp hf hv hs h.continuous_β h.continuous_θ h.mem_Icc h.isCompact
    h.eq_zero (h.isTurnableDrawing hψ) h.velocity_circle h.velocity_edge

/-- Being upright is stable: let the framed point, a point of `K` and the angle function be given,
and the framed point be upright there.  Then it is upright near. -/
theorem eventually_isUpright [T2Space S] (hψ : IsWallChart o A ch ψ) {Z : Type*}
    [TopologicalSpace Z] {P : Z → S × ℝ} {v f : ∀ z, TangentSpace (I.prod 𝓘(ℝ, ℝ)) (P z)}
    {s : Set Z} {z₀ : Z} (hK : IsCompact K) (hβ : Continuous β) (hθ : Continuous θ)
    (hv : ContinuousWithinAt
      (fun z => (⟨P z, v z⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) s z₀)
    (hf : ContinuousWithinAt
      (fun z => (⟨P z, f z⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) s z₀)
    (h : IsUpright ψ K β θ (P z₀) (v z₀) (f z₀)) :
    ∀ᶠ z in 𝓝[s] z₀, IsUpright ψ K β θ (P z) (v z) (f z) := by
  have hF := hψ.isFibreChart
  have hP : ContinuousWithinAt P s z₀ :=
    (FiberBundle.continuous_proj _ (TangentSpace (I.prod 𝓘(ℝ, ℝ)))).continuousAt
      |>.comp_continuousWithinAt hv
  by_cases hz : P z₀ ∈ ψ '' K
  swap
  · filter_upwards [hP.preimage_mem_nhdsWithin
      ((hK.image hF.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hz)] with z hz' q hq hqz
    exact absurd ⟨q, hq, hqz⟩ hz'
  obtain ⟨q₀, hq₀, hqz⟩ := hz
  obtain ⟨hv0, hup⟩ := h q₀ hq₀ hqz
  have hr : P z₀ ∈ range ψ := ⟨q₀, hqz⟩
  have hvc := continuousWithinAt_fibreCoord hF hv hr
  have hfc := continuousWithinAt_fibreCoord hF hf hr
  have hqc : ContinuousWithinAt (fun z => fibreInv ψ (P z)) s z₀ :=
    (hF.contMDiffAt_fibreInv hr).continuousAt.comp_continuousWithinAt hP
  have hq0 : fibreInv ψ (P z₀) = q₀ := by rw [← hqz, hF.fibreInv_apply]
  have happ : ∀ (i : Fin 3) {g : Z → Coords}, ContinuousWithinAt g s z₀ →
      ContinuousWithinAt (fun z => g z i) s z₀ := fun i g hg =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousAt.comp_continuousWithinAt hg
  have hne : ∀ᶠ z in 𝓝[s] z₀, fibreCoord ψ (P z) (v z) 0 ≠ 0 :=
    (happ 0 hvc).eventually_ne hv0
  have hor : ∀ᶠ z in 𝓝[s] z₀, β (fibreInv ψ (P z)) ≠ 1 ∨
      0 < upPart (θ (fibreInv ψ (P z))) (fibreCoord ψ (P z) (v z)) (fibreCoord ψ (P z) (f z)) := by
    by_cases hb : β q₀ = 1
    · have hg : ContinuousWithinAt (fun z => upPart (θ (fibreInv ψ (P z)))
          (fibreCoord ψ (P z) (v z)) (fibreCoord ψ (P z) (f z))) s z₀ := by
        have hθz := hθ.continuousAt.comp_continuousWithinAt hqc
        simp only [Function.comp_def] at hθz
        simp only [upPart, turnLin, planePart]
        exact ((Real.continuous_sin.continuousAt.comp_continuousWithinAt hθz).mul
            ((happ 1 hfc).sub (((happ 0 hfc).mul (happ 1 hvc)).div (happ 0 hvc) hv0))).add
          ((Real.continuous_cos.continuousAt.comp_continuousWithinAt hθz).mul
            ((happ 2 hfc).sub (((happ 0 hfc).mul (happ 2 hvc)).div (happ 0 hvc) hv0)))
      exact (hg.eventually_const_lt (by simp only [hq0]; exact hup hb)).mono fun z hz => Or.inr hz
    · exact ((hβ.continuousAt.comp_continuousWithinAt hqc).eventually_ne
        (by rw [Function.comp_apply, hq0]; exact hb)).mono fun z hz => Or.inl hz
  filter_upwards [hne, hor] with z h1 h2 q _ hqz'
  have hq' : fibreInv ψ (P z) = q := by rw [← hqz', hF.fibreInv_apply]
  rw [hq'] at h2
  exact ⟨h1, fun hb => h2.resolve_left fun hne' => hne' hb⟩

omit [FiniteDimensional ℝ E] in
/-- A property of periodic framed curves at all times follows from the one in `[0, 1]`. -/
theorem forall_of_Icc_periodic {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hF : IsFramedCurve F univ) (hper : ∀ t, F (t + 1) = F t)
    {P : ∀ x : S × ℝ, TangentSpace (I.prod 𝓘(ℝ, ℝ)) x → TangentSpace (I.prod 𝓘(ℝ, ℝ)) x → Prop}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, P (F t).proj (curveVelocity F univ t) (F t).2) (t : ℝ) :
    P (F t).proj (curveVelocity F univ t) (F t).2 := by
  have hv : Function.Periodic (fun t => (⟨(F t).proj, curveVelocity F univ t, (F t).2⟩ :
      TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) 1 := fun t => by
    refine tangentPair_ext (congrArg Bundle.TotalSpace.proj (hper t)) ?_ ?_
    · exact curveVelocity_add_period ((contMDiffOn_univ.1 hF.1).mdifferentiable (by simp)) hper t
    · exact congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) (hper t)
  have h2 := hv.sub_int_mul_eq (x := t) ⌊t⌋
  beta_reduce at h2
  rw [mul_one, Int.self_sub_floor] at h2
  have h3 := h (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  exact (congrArg (fun z : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => P z.1 z.2.1 z.2.2) h2) ▸ h3

/-- **Turnings are stable in families.** -/
theorem eventually_isTurning [T2Space S] (hψ : IsWallChart o A ch ψ) (hA : IsClosed A)
    {C : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {D : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (C p.1 i p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => C p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (D p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => D p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hp : ∀ u, IsWebParam n (C u) (D u)) {u₀ : ℝ}
    (h : IsTurning A ψ K β θ (webFrames (C u₀) (D u₀)) (webVertices (D u₀))) :
    ∀ᶠ u in 𝓝 u₀, IsTurning A ψ K β θ (webFrames (C u) (D u)) (webVertices (D u)) := by
  have hF := hψ.isFibreChart
  have hKc : IsClosed (ψ '' K) := (h.isCompact.image hF.contMDiff.continuous).isClosed
  -- upright circles and edges
  have hC : ∀ᶠ u in 𝓝 u₀, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, IsUpright ψ K β θ (C u i t).proj
      (curveVelocity (C u i) univ t) (C u i t).2 := by
    refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t _ => ?_
    rw [← nhdsWithin_univ (u₀, t)]
    refine eventually_isUpright hψ h.isCompact h.continuous_β h.continuous_θ
      (P := fun p : ℝ × ℝ => (C p.1 i p.2).proj) ?_ ((hc i).2.continuousWithinAt)
      (h.frames _ (mem_webFrames_circle i t))
    exact ((continuousOn_velocity (F := fun p : ℝ × ℝ => C p.1 i p.2) uniqueDiffOn_univ
      (hc i).1.contMDiffOn) (u₀, t) ⟨trivial, trivial⟩).mono_of_mem_nhdsWithin (by simp)
  have hD : ∀ᶠ u in 𝓝 u₀, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 →
      IsUpright ψ K β θ (D u j t).proj (curveVelocity (D u j) (Icc 0 1) t) (D u j t).2 := by
    refine eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t ht => ?_
    have := eventually_isUpright hψ h.isCompact h.continuous_β h.continuous_θ
      (P := fun p : ℝ × ℝ => (D p.1 j p.2).proj)
      ((continuousOn_velocity (F := fun p : ℝ × ℝ => D p.1 j p.2) (uniqueDiffOn_Icc zero_lt_one)
        (he j).1) (u₀, t) ⟨trivial, ht⟩) ((he j).2 (u₀, t) ⟨trivial, ht⟩)
      (h.frames _ (mem_webFrames_edge j ht))
    filter_upwards [eventually_nhdsWithin_iff.1 this] with z hz hz' using hz ⟨trivial, hz'⟩
  -- no vertex in the support
  have hV : ∀ᶠ u in 𝓝 u₀, ∀ x, (endFrame (D u) x).proj ∉ ψ '' K := by
    refine eventually_all.2 fun x => ?_
    have hx : endTime x.2 ∈ Icc (0 : ℝ) 1 := by cases x.2 <;> simp [endTime]
    have hcx : Continuous fun u => (endFrame (D u) x).proj :=
      (he x.1).1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun u => ⟨trivial, hx⟩
    refine hcx.continuousAt.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds ?_)
    rintro ⟨q, hq, hqx⟩
    refine h.notMem_vertices q hq ⟨fst_mem_interior hψ q, x, hqx.symm⟩
  -- crossings stay in the set of full turning
  set N : Set Coords := interior (β ⁻¹' {1})
  have hN : IsOpen (ψ '' N) := by
    have hU : ψ '' N = range ψ ∩ fibreInv ψ ⁻¹' N := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨mem_range_self q, by rw [mem_preimage, hF.fibreInv_apply]; exact hq⟩
      · rintro ⟨⟨q, rfl⟩, hq⟩
        rw [mem_preimage, hF.fibreInv_apply] at hq
        exact ⟨q, hq, rfl⟩
    rw [hU]
    exact ContinuousOn.isOpen_inter_preimage
      (fun x hx => (hF.contMDiffAt_fibreInv hx).continuousAt.continuousWithinAt) hF.isOpen_range
      isOpen_interior
  have hGo : IsOpen ((Prod.fst ⁻¹' A)ᶜ ∪ ψ '' N) :=
    ((hA.preimage continuous_fst).isOpen_compl).union hN
  have hGm : ∀ p ∈ Sigma.fst '' webFrames (C u₀) (D u₀), p ∈ (Prod.fst ⁻¹' A)ᶜ ∪ ψ '' N := by
    intro p hp
    by_cases hpA : p.1 ∈ A
    · obtain ⟨q, rfl, hq⟩ := h.one p hp hpA
      exact .inr ⟨q, mem_interior_iff_mem_nhds.2 hq, rfl⟩
    · exact .inl hpA
  have hGC : ∀ᶠ u in 𝓝 u₀, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (C u i t).proj ∈ (Prod.fst ⁻¹' A)ᶜ ∪ ψ '' N :=
    eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (hc i).1.continuous.continuousAt.preimage_mem_nhds
        (hGo.mem_nhds (hGm _ ⟨_, mem_webFrames_circle i t, rfl⟩))
  have hGD : ∀ᶠ u in 𝓝 u₀, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 →
      (D u j t).proj ∈ (Prod.fst ⁻¹' A)ᶜ ∪ ψ '' N :=
    eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => by
      have := ((he j).1.continuousOn (u₀, t) ⟨trivial, ht⟩).preimage_mem_nhdsWithin
        (hGo.mem_nhds (hGm _ ⟨_, mem_webFrames_edge j ht, rfl⟩))
      filter_upwards [eventually_nhdsWithin_iff.1 this] with z hz hz' using hz ⟨trivial, hz'⟩
  filter_upwards [hC, hD, hV, hGC, hGD] with u hCu hDu hVu hGCu hGDu
  refine ⟨h.isCompact, h.continuous_β, h.continuous_θ, h.mem_Icc, h.eq_zero, ?_, ?_, ?_⟩
  · rintro q hq ⟨-, x, hx⟩
    exact hVu x ⟨q, hq, hx.symm⟩
  · exact forall_isUpright_webFrames
      (fun i => forall_of_Icc_periodic ((hp u).1 i).1 ((hp u).1 i).2.1
        (P := fun x v f => IsUpright ψ K β θ x v f) (hCu i))
      fun j t ht => hDu j t ht ht
  · intro p hp' hpA
    have hmem : p ∈ (Prod.fst ⁻¹' A)ᶜ ∪ ψ '' N := by
      rcases mem_fst_webFrames_iff.1 hp' with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
      · exact forall_of_Icc_periodic ((hp u).1 i).1 ((hp u).1 i).2.1
          (P := fun x _ _ => x ∈ (Prod.fst ⁻¹' A)ᶜ ∪ ψ '' N) (hGCu i) t
      · exact hGDu j t ht ht
    obtain ⟨q, hq, rfl⟩ := hmem.resolve_left fun hn => hn hpA
    exact ⟨q, rfl, mem_interior_iff_mem_nhds.1 hq⟩

/-- **Turnings exist.**  Let the crossings of a drawing in transverse position lie in the chart,
let the continuous angle `α` be upward at them, and let the open set `N` contain them.  Then a
turning has full contraction near the crossings, and is supported in `N`, where its angle is `α`
wherever it contracts. -/
theorem exists_isTurning [T2Space S] (hψ : IsWallChart o A ch ψ) (hA : IsClosed A)
    (hp : IsWebParam n c e) (hT : IsTransversePosition A c e)
    (hran : ∀ p ∈ Sigma.fst '' webFrames c e, p.1 ∈ A → p ∈ range ψ) {α : Coords → ℝ}
    (hα : Continuous α)
    (hup : ∀ x ∈ webFrames c e, x.1.1 ∈ A → ∀ q, ψ q = x.1 →
      fibreCoord ψ x.1 x.2.1 0 ≠ 0 ∧
        0 < upPart (α q) (fibreCoord ψ x.1 x.2.1) (fibreCoord ψ x.1 x.2.2))
    {N : Set Coords} (hN : IsOpen N)
    (hNQ : ∀ q, ψ q ∈ Sigma.fst '' webFrames c e → (ψ q).1 ∈ A → q ∈ N) :
    ∃ K β θ, IsTurning A ψ K β θ (webFrames c e) (webVertices e) ∧ K ⊆ N ∧
      ∀ q, β q ≠ 0 → θ q = α q := by
  have hF := hψ.isFibreChart
  set P : Set (S × ℝ) := {p | p ∈ Sigma.fst '' webFrames c e ∧ p.1 ∈ A}
  have hPfin : P.Finite := finite_webPoints_over hA hp hT.circle fun j t ht htA => by
    have h0 : t ≠ 0 := fun h => hT.end_notMem (j, false) (by subst h; exact htA)
    have h1 : t ≠ 1 := fun h => hT.end_notMem (j, true) (by subst h; exact htA)
    have hio : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩
    exact ⟨hio, hT.edge j t hio htA⟩
  set Q : Set Coords := ψ ⁻¹' P
  have hQfin : Q.Finite := hPfin.preimage hF.injective.injOn
  set Φ : Coords → Prop := fun q => ψ q ∉ webVertices e ∧ q ∈ N ∧
    ∀ x ∈ webFrames c e, ψ q = x.1 → fibreCoord ψ x.1 x.2.1 0 ≠ 0 ∧
      0 < upPart (α q) (fibreCoord ψ x.1 x.2.1) (fibreCoord ψ x.1 x.2.2)
  have hΦ : ∀ q ∈ Q, ∀ᶠ q' in 𝓝 q, Φ q' := by
    intro q hq
    have hbase : ∀ (x : S × ℝ) (v f : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x),
        (⟨x, v, f⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ webFrames c e →
        IsUpright ψ {q} (fun _ => 1) α x v f := by
      rintro x v f hx q' rfl hqx
      subst hqx
      exact ⟨(hup _ hx hq.2 q' rfl).1, fun _ => (hup _ hx hq.2 q' rfl).2⟩
    have hVq : ∀ᶠ q' in 𝓝 q, ψ q' ∉ webVertices e := by
      have hfin : (webVertices e).Finite :=
        (finite_range fun x => (endFrame e x).proj).subset fun p hp => hp.2
      refine hF.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (hfin.isClosed.isOpen_compl.mem_nhds ?_)
      rintro ⟨-, x, hx⟩
      exact hT.end_notMem x (hx ▸ hq.2)
    -- a compact neighbourhood, and the times over it
    have key : ∀ {T : Set ℝ}, IsCompact T → ∀ {Pt : ℝ → S × ℝ}
        {v f : ∀ t, TangentSpace (I.prod 𝓘(ℝ, ℝ)) (Pt t)},
        ContinuousOn (fun t => (⟨Pt t, v t⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) T →
        ContinuousOn (fun t => (⟨Pt t, f t⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) T →
        (∀ t ∈ T, IsUpright ψ {q} (fun _ => 1) α (Pt t) (v t) (f t)) →
        ∀ᶠ q' in 𝓝 q, ∀ t ∈ T, t ∈ T → ψ q' = Pt t → fibreCoord ψ (Pt t) (v t) 0 ≠ 0 ∧
          0 < upPart (α q') (fibreCoord ψ (Pt t) (v t)) (fibreCoord ψ (Pt t) (f t)) := by
      intro T hTc Pt v f hv hf hU
      refine hTc.eventually_forall_of_forall_eventually fun t ht => ?_
      have hv' := hv t ht
      have hf' := hf t ht
      have hP : ContinuousWithinAt Pt T t :=
        (FiberBundle.continuous_proj _ (TangentSpace (I.prod 𝓘(ℝ, ℝ)))).continuousAt
          |>.comp_continuousWithinAt hv'
      have hsnd : ContinuousWithinAt (fun z : Coords × ℝ => z.2) (univ ×ˢ T) (q, t) :=
        continuous_snd.continuousWithinAt
      have hmaps : MapsTo (fun z : Coords × ℝ => z.2) (univ ×ˢ T) T := fun z hz => hz.2
      suffices h : ∀ᶠ z in 𝓝[univ ×ˢ T] (q, t), ψ z.1 = Pt z.2 →
          fibreCoord ψ (Pt z.2) (v z.2) 0 ≠ 0 ∧
            0 < upPart (α z.1) (fibreCoord ψ (Pt z.2) (v z.2)) (fibreCoord ψ (Pt z.2) (f z.2)) by
        filter_upwards [eventually_nhdsWithin_iff.1 h] with z hz hz' using hz ⟨trivial, hz'⟩
      by_cases hqt : ψ q = Pt t
      · obtain ⟨hv0, hup0⟩ := hU t ht q rfl hqt
        have hr : Pt t ∈ range ψ := ⟨q, hqt⟩
        have hvc : ContinuousWithinAt (fun z : Coords × ℝ => fibreCoord ψ (Pt z.2) (v z.2))
            (univ ×ˢ T) (q, t) :=
          ContinuousWithinAt.comp (x := (q, t)) (g := fun t => fibreCoord ψ (Pt t) (v t))
            (continuousWithinAt_fibreCoord hF hv' hr) hsnd hmaps
        have hfc : ContinuousWithinAt (fun z : Coords × ℝ => fibreCoord ψ (Pt z.2) (f z.2))
            (univ ×ˢ T) (q, t) :=
          ContinuousWithinAt.comp (x := (q, t)) (g := fun t => fibreCoord ψ (Pt t) (f t))
            (continuousWithinAt_fibreCoord hF hf' hr) hsnd hmaps
        have happ : ∀ (i : Fin 3) {g : Coords × ℝ → Coords},
            ContinuousWithinAt g (univ ×ˢ T) (q, t) →
            ContinuousWithinAt (fun z => g z i) (univ ×ˢ T) (q, t) := fun i g hg =>
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousAt.comp_continuousWithinAt hg
        have hαz : ContinuousWithinAt (fun z : Coords × ℝ => α z.1) (univ ×ˢ T) (q, t) :=
          (hα.comp continuous_fst).continuousWithinAt
        have hg : ContinuousWithinAt (fun z : Coords × ℝ => upPart (α z.1)
            (fibreCoord ψ (Pt z.2) (v z.2)) (fibreCoord ψ (Pt z.2) (f z.2)))
            (univ ×ˢ T) (q, t) := by
          simp only [upPart, turnLin, planePart]
          exact ((Real.continuous_sin.continuousAt.comp_continuousWithinAt hαz).mul
              ((happ 1 hfc).sub (((happ 0 hfc).mul (happ 1 hvc)).div (happ 0 hvc) hv0))).add
            ((Real.continuous_cos.continuousAt.comp_continuousWithinAt hαz).mul
              ((happ 2 hfc).sub (((happ 0 hfc).mul (happ 2 hvc)).div (happ 0 hvc) hv0)))
        filter_upwards [(happ 0 hvc).eventually_ne hv0, hg.eventually_const_lt (hup0 rfl)]
          with z h1 h2 _ using ⟨h1, h2⟩
      · have hcl : IsClosed {z : (S × ℝ) × (S × ℝ) | z.1 = z.2} :=
          isClosed_eq continuous_fst continuous_snd
        have hpair : ContinuousWithinAt (fun z : Coords × ℝ => (ψ z.1, Pt z.2))
            (univ ×ˢ T) (q, t) :=
          ((hF.contMDiff.continuous.comp continuous_fst).continuousWithinAt).prodMk
            (ContinuousWithinAt.comp (x := (q, t)) hP hsnd hmaps)
        filter_upwards [hpair.preimage_mem_nhdsWithin (hcl.isOpen_compl.mem_nhds hqt)] with z hz h
        exact absurd h hz
    have hC : ∀ᶠ q' in 𝓝 q, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 → ψ q' = (c i t).proj →
        fibreCoord ψ (c i t).proj (curveVelocity (c i) univ t) 0 ≠ 0 ∧
          0 < upPart (α q') (fibreCoord ψ (c i t).proj (curveVelocity (c i) univ t))
            (fibreCoord ψ (c i t).proj (c i t).2) := by
      refine eventually_all.2 fun i => key isCompact_Icc (Pt := fun t => (c i t).proj) ?_
        (((hp.1 i).1.2.1).mono (subset_univ _))
        fun t _ => hbase _ _ _ (mem_webFrames_circle i t)
      exact ((continuousOn_velocity (F := fun p : ℝ × ℝ => c i p.2) uniqueDiffOn_univ
        (((contMDiffOn_univ.1 (hp.1 i).1.1).comp contDiff_snd.contMDiff).contMDiffOn)).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun t _ => (⟨trivial, trivial⟩ : ((0 : ℝ), t) ∈ univ ×ˢ univ))
    have hE : ∀ᶠ q' in 𝓝 q, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 → ψ q' = (e j t).proj →
        fibreCoord ψ (e j t).proj (curveVelocity (e j) (Icc 0 1) t) 0 ≠ 0 ∧
          0 < upPart (α q') (fibreCoord ψ (e j t).proj (curveVelocity (e j) (Icc 0 1) t))
            (fibreCoord ψ (e j t).proj (e j t).2) := by
      refine eventually_all.2 fun j => key isCompact_Icc (Pt := fun t => (e j t).proj) ?_
        (hp.2.1 j).1.2.1 fun t ht => hbase _ _ _ (mem_webFrames_edge j ht)
      exact ((continuousOn_velocity (F := fun p : ℝ × ℝ => e j p.2) (uniqueDiffOn_Icc zero_lt_one)
        ((hp.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2)).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun t ht => (⟨trivial, ht⟩ : ((0 : ℝ), t) ∈ univ ×ˢ Icc (0 : ℝ) 1))
    filter_upwards [hVq, hN.mem_nhds (hNQ q hq.1 hq.2), hC, hE] with q' h1 h2 h3 h4
    refine ⟨h1, h2, fun x hx hqx => ?_⟩
    have hup' : ∀ x ∈ webFrames c e, IsUpright ψ {q'} (fun _ => 1) α x.1 x.2.1 x.2.2 :=
      forall_isUpright_webFrames
        (fun i => forall_of_Icc_periodic (hp.1 i).1 (hp.1 i).2.1
          (P := fun x v f => IsUpright ψ {q'} (fun _ => 1) α x v f) fun t ht a ha hax => by
            obtain rfl : a = q' := ha
            exact ⟨(h3 i t ht ht hax).1, fun _ => (h3 i t ht ht hax).2⟩)
        fun j t ht a ha hax => by
          obtain rfl : a = q' := ha
          exact ⟨(h4 j t ht ht hax).1, fun _ => (h4 j t ht ht hax).2⟩
    exact ⟨(hup' x hx q' rfl hqx).1, (hup' x hx q' rfl hqx).2 rfl⟩
  -- nested compact neighbourhoods of the crossings
  have hQG : Q ⊆ interior {q | Φ q} := fun q hq => mem_interior_iff_mem_nhds.2 (hΦ q hq)
  obtain ⟨L, hL, hQL, hLG⟩ := exists_compact_between hQfin.isCompact isOpen_interior hQG
  obtain ⟨L₁, hL₁, hQL₁, hL₁L⟩ := exists_compact_between hQfin.isCompact isOpen_interior hQL
  obtain ⟨L₂, hL₂, hQL₂, hL₂L₁⟩ := exists_compact_between hQfin.isCompact isOpen_interior hQL₁
  obtain ⟨β, hβ1, hβ0, -, hβI⟩ := exists_continuous_one_zero_of_isCompact hL₂
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hL₂L₁)
  obtain ⟨η, hη1, hη0, -, -⟩ := exists_continuous_one_zero_of_isCompact hL₁
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hL₁L)
  have hβL : ∀ q, β q ≠ 0 → q ∈ L₁ := fun q hq =>
    interior_subset (not_not.1 fun hn => hq (hβ0 hn))
  have hθ : ∀ q, β q ≠ 0 → η q * α q = α q := fun q hq => by rw [hη1 (hβL q hq)]; simp
  refine ⟨L, β, fun q => η q * α q, ⟨hL, β.continuous, η.continuous.mul hα, hβI,
    fun q hq => ⟨hβ0 fun h => hq (interior_subset (hL₁L (interior_subset h))), ?_⟩,
    fun q hq => (interior_subset (hLG hq)).1, ?_, ?_⟩,
    fun q hq => (interior_subset (hLG hq)).2.1, hθ⟩
  · rw [hη0 fun h => hq (interior_subset h)]
    simp
  · intro x hx q hq hqx
    obtain ⟨-, -, h3⟩ := interior_subset (hLG hq)
    refine ⟨(h3 x hx hqx).1, fun h1 => ?_⟩
    show 0 < upPart (η q * α q) _ _
    rw [hθ q (by rw [h1]; exact one_ne_zero)]
    exact (h3 x hx hqx).2
  · intro p hp' hpA
    obtain ⟨q, rfl⟩ := hran p hp' hpA
    refine ⟨q, rfl, ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.1 (hQL₂ (show q ∈ Q from ⟨hp', hpA⟩))]
      with q' hq' using hβ1 hq'

end Skein.SLnCut
