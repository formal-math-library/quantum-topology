import Canon.Lemmas.Skein.SLnCut.TurnUnique

/-!
# Webs turned by an angle given by cases

Let two turnings have one contraction and let the angle `θ` take at each point the value of one
of their angles, so that near every point of the web in the chart it is one of them or the two
agree there up to full turns.  The web turned by `θ` exists and has lifts.

## Main results

* `Skein.SLnCut.exists_states`: every drawing of a web carries its states.
* `Skein.SLnCut.turnFraming_congr`: turning sees the angle up to full turns.
* `Skein.SLnCut.exists_turned_of_cases`: the turned web.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {n nC nE : ℕ}
  {o : Manifold.Orientation I S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {β θ β' θ' : Coords → ℝ} {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

omit [FiniteDimensional ℝ E] in
/-- Every drawing of a web carries its states. -/
theorem exists_states {W : FramedWeb I S n} (hp : IsWebParam n c e)
    (hf : W.frames = webFrames c e) :
    ∃ s : Fin nE → Bool → Fin n, W.states = webStates e s := by
  have hx : ∀ x, ∃ k : Fin n, (endFrame e x).proj.1 ∈ I.boundary S →
      (endFrame e x).proj ∈ W.states k := fun x => by
    by_cases hb : (endFrame e x).proj.1 ∈ I.boundary S
    · exact ⟨_, fun _ =>
        (W.existsUnique_states (FramedWeb.endFrame_mem_carrier hf x) hb).exists.choose_spec⟩
    · obtain ⟨k⟩ := FramedWeb.nonempty_fin_of_end hp hb
      exact ⟨k, fun h => absurd h hb⟩
  choose k hk using hx
  refine ⟨fun j b => k (j, b), funext fun l => ext fun p => ⟨fun hp' => ?_, ?_⟩⟩
  · obtain ⟨hpW, hb⟩ := W.states_subset hp'
    obtain ⟨x, rfl⟩ := FramedWeb.exists_endFrame_eq hp hf hpW hb
    exact ⟨hb, x, rfl, (W.existsUnique_states hpW hb).unique (hk x hb) hp'⟩
  · rintro ⟨hb, x, rfl, rfl⟩
    exact hk x hb

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Turning sees the contraction and the angle up to full turns. -/
theorem turnFraming_congr {x : S × ℝ} {v f : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x}
    (hψ : Function.Injective ψ)
    (h : ∀ q, ψ q = x → β q = β' q ∧ Real.cos (θ q) = Real.cos (θ' q) ∧
      Real.sin (θ q) = Real.sin (θ' q)) :
    turnFraming ψ β θ x v f = turnFraming ψ β' θ' x v f := by
  by_cases hx : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hx
    have hq : fibreInv ψ (ψ q) = q := hψ.injOn.leftInvOn_invFunOn (mem_univ q)
    obtain ⟨h1, h2, h3⟩ := h q rfl
    refine (turnFraming_of_mem (β := β) (θ := θ) (mem_range_self q) v f).trans
      ((?_ : _ = _).trans (turnFraming_of_mem (β := β') (θ := θ') (mem_range_self q) v f).symm)
    rw [hq]
    simp only [turnCoord, turnLin, h1, h2, h3]
  · rw [turnFraming_of_notMem hx, turnFraming_of_notMem hx]

end General

section Surface

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S₀] [T2Space S] {n nC nE : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- **The web turned by cases.** -/
theorem exists_turned_of_cases (hj : IsCutMap pr A) (hn : 0 < n) (hψ : IsWallChart o A ch ψ)
    (hp : IsWebParam n c e) (hT : IsTransversePosition A c e) {W : FramedWeb (𝓡∂ 2) S n}
    (hf : W.frames = webFrames c e) (hv : W.vertices = webVertices e) {K : Set Coords}
    {β θa θb θ : Coords → ℝ} (ha : IsTurning A ψ K β θa W.frames W.vertices)
    (hb : IsTurning A ψ K β θb W.frames W.vertices) (hor : ∀ q, θ q = θa q ∨ θ q = θb q)
    (hsep : ∀ q, ψ q ∈ W.carrier →
      (Real.cos (θa q) = Real.cos (θb q) ∧ Real.sin (θa q) = Real.sin (θb q)) ∨
        θ =ᶠ[𝓝 q] θa ∨ θ =ᶠ[𝓝 q] θb) :
    ∃ W', IsTurned ψ β θ W W' ∧ (W'.lifts pr).Nonempty := by
  have hF := hψ.isFibreChart
  obtain ⟨s, hs⟩ := exists_states hp hf
  rw [hf, hv] at ha hb
  have hzero : ∀ q ∉ K, β q = 0 ∧ θ q = 0 := fun q hq =>
    ⟨(ha.eq_zero q hq).1, (hor q).elim (fun h => h.trans (ha.eq_zero q hq).2)
      fun h => h.trans (hb.eq_zero q hq).2⟩
  have hturn : IsTurnableDrawing ψ β θ c e := by
    have key : ∀ x ∈ webFrames c e, IsTurnable ψ β θ x.1 x.2.1 x.2.2 := by
      intro x hx q hq hne
      have hqK : q ∈ K := by_contra fun hn' => hne.elim (fun h1 => h1 (hzero q hn').1)
        fun h1 => h1 (hzero q hn').2
      refine ⟨(ha.frames x hx q hqK hq).1, fun h1 => ?_⟩
      rw [h1]
      rcases hor q with h | h <;> rw [h]
      exacts [(ha.frames x hx q hqK hq).2 h1, (hb.frames x hx q hqK hq).2 h1]
    refine ⟨fun i t => key _ (mem_webFrames_circle i t),
      fun j t ht => key _ (mem_webFrames_edge j ht),
      fun x q hq => hzero q fun hqK => ha.notMem_vertices q hqK ?_⟩
    exact ⟨fst_mem_interior hψ q, x, hq.symm⟩
  have hcurve : ∀ (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (D : Set ℝ),
      IsFramedCurve (turnCurve ψ β θa F D) D → IsFramedCurve (turnCurve ψ β θb F D) D →
      (∀ t ∈ D, (F t).proj ∈ W.carrier) → IsFramedCurve (turnCurve ψ β θ F D) D := by
    intro F D hFa hFb hcar
    set G := turnCurve ψ β θ F D
    set Ga := turnCurve ψ β θa F D
    set Gb := turnCurve ψ β θb F D
    have hcase : ∀ t, G t = Ga t ∨ G t = Gb t := by
      intro t
      by_cases hr : (F t).proj ∈ range ψ
      · obtain ⟨q, hq⟩ := hr
        refine (hor q).imp (fun h => ?_) fun h => ?_ <;>
          refine tangentBundle_ext rfl (turnFraming_congr hF.injective fun q' hq' => ?_) <;>
          · obtain rfl := hF.injective (hq'.trans hq.symm)
            simp [h]
      · exact Or.inl (tangentBundle_ext rfl
          ((turnFraming_of_notMem hr _ _).trans (turnFraming_of_notMem hr _ _).symm))
    refine ⟨hFa.1, fun t ht => ?_, fun t ht => ?_⟩
    · have hloc : Ga t = Gb t ∨ G =ᶠ[𝓝[D] t] Ga ∨ G =ᶠ[𝓝[D] t] Gb := by
        by_cases hr : (F t).proj ∈ range ψ
        swap
        · exact Or.inl (tangentBundle_ext rfl
            ((turnFraming_of_notMem hr _ _).trans (turnFraming_of_notMem hr _ _).symm))
        obtain ⟨q, hq⟩ := hr
        have hev : ∀ θ' : Coords → ℝ, θ =ᶠ[𝓝 q] θ' → G =ᶠ[𝓝[D] t] turnCurve ψ β θ' F D := by
          intro θ' hθ'
          have hP : ContinuousWithinAt (fun t => (F t).proj) D t := hFa.1.continuousOn t ht
          have hinv : Tendsto (fun t => fibreInv ψ (F t).proj) (𝓝[D] t) (𝓝 q) := by
            have h' : Tendsto (fun t => fibreInv ψ (F t).proj) (𝓝[D] t)
                (𝓝 (fibreInv ψ (F t).proj)) :=
              (hF.contMDiffAt_fibreInv (x := (F t).proj) ⟨q, hq⟩).continuousAt.tendsto.comp hP
            rwa [← hq, hF.fibreInv_apply] at h'
          filter_upwards [hinv.eventually hθ'] with r hr
          refine tangentBundle_ext rfl (turnFraming_congr hF.injective fun q' hq' => ?_)
          rw [← hq', hF.fibreInv_apply] at hr
          simp [hr]
        rcases hsep q (hq ▸ hcar t ht) with h | h | h
        · refine Or.inl (tangentBundle_ext rfl (turnFraming_congr hF.injective fun q' hq' => ?_))
          obtain rfl := hF.injective (hq'.trans hq.symm)
          exact ⟨rfl, h⟩
        · exact Or.inr (Or.inl (hev _ h))
        · exact Or.inr (Or.inr (hev _ h))
      rcases hloc with he | he | he
      · have hGt : G t = Ga t := (hcase t).elim id fun h => h.trans he.symm
        intro U hU
        rw [hGt] at hU
        rw [mem_map]
        filter_upwards [hFa.2.1 t ht hU, hFb.2.1 t ht (he ▸ hU)] with r h1 h2
        rcases hcase r with h | h <;> show G r ∈ U <;> rw [h]
        exacts [h1, h2]
      · exact (hFa.2.1 t ht).congr_of_eventuallyEq he (he.self_of_nhdsWithin ht)
      · exact (hFb.2.1 t ht).congr_of_eventuallyEq he (he.self_of_nhdsWithin ht)
    · have hv : ∀ θ' : Coords → ℝ, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity G D t)
          (curveVelocity (turnCurve ψ β θ' F D) D t) := fun θ' =>
        curveVelocity_congr ht fun r _ => rfl
      have key : ∀ v f v' f' : EuclideanSpace ℝ (Fin 2) × ℝ, v' = v → f' = f →
          LinearIndependent ℝ ![v, f] → LinearIndependent ℝ ![v', f'] := by
        rintro v f _ _ rfl rfl h
        exact h
      rcases hcase t with h | h
      · have h2 := congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
          (z.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) h
        exact key _ _ _ _ (hv θa) h2 (hFa.2.2 t ht)
      · have h2 := congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
          (z.2 : EuclideanSpace ℝ (Fin 2) × ℝ)) h
        exact key _ _ _ _ (hv θb) h2 (hFb.2.2 t ht)
  have hwa := ha.isWebParam hψ hp
  have hwb := hb.isWebParam hψ hp
  have hp' := hturn.isWebParam_of_isFramedCurve hψ hp
    (fun i => hcurve _ _ (hwa.1 i).1 (hwb.1 i).1 fun t _ =>
      (FramedWeb.mem_carrier_iff_of_frames_eq hf).2 (Or.inl ⟨i, t, rfl⟩))
    (fun j => hcurve _ _ (hwa.2.1 j).1 (hwb.2.1 j).1 fun t ht =>
      (FramedWeb.mem_carrier_iff_of_frames_eq hf).2 (Or.inr ⟨j, t, ht, rfl⟩))
  have hvx : webVertices (fun j => turnCurve ψ β θ (e j) (Icc 0 1)) = webVertices e := rfl
  have hst : webStates (fun j => turnCurve ψ β θ (e j) (Icc 0 1)) s = webStates e s := rfl
  refine ⟨⟨turnPair ψ β θ '' W.frames, W.vertices, W.states, nC, nE, _, _, s, hp',
    (congrArg (turnPair ψ β θ '' ·) hf).trans (hturn.webFrames_turn hψ).symm, hv.trans hvx.symm,
    hs.trans hst.symm⟩,
    ⟨rfl, rfl, rfl⟩, ?_⟩
  refine hj.lifts_nonempty_of_isTransverseDrawing hn hp'
    (hturn.isTransverseDrawing hψ hT fun p hp hpA => ?_) ((congrArg (turnPair ψ β θ '' ·) hf).trans
      (hturn.webFrames_turn hψ).symm) (hv.trans hvx.symm)
  obtain ⟨q, hq, h1⟩ := ha.one p hp hpA
  exact ⟨q, hq, h1.self_of_nhds⟩

end Surface

end Skein.SLnCut
