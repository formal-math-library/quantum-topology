/-
Knots with blackboard framing, described without parametrisations.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.VerticalWebs
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse
import Canon.Lemmas.Skein.SLnWebs.Parametrisation

/-!
# Knots with blackboard framing

A web lies as a vertically framed knot over some closed curve exactly if it is a framed knot, that
is, connected, without vertices and without end points, and its framing is everywhere the upward
vertical one.

## Main result

* `Skein.FramedWeb.exists_isVerticalKnot_iff`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.FramedWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {n : ℕ}

/-- A web without vertices and end points has no edges. -/
theorem isEmpty_of_vertices_eq_empty {nE : ℕ}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Fin nE → Bool → Fin n}
    (hv : webVertices e = ∅) (hs : ∀ k, webStates e s k = ∅) : IsEmpty (Fin nE) := by
  refine ⟨fun j => ?_⟩
  rcases I.isInteriorPoint_or_isBoundaryPoint (endFrame e (j, false)).proj.1 with h | h
  exacts [(hv.subset ⟨h, _, rfl⟩).elim, ((hs (s j false)).subset ⟨h, (j, false), rfl, rfl⟩).elim]

variable [IsManifold I ∞ S] [T2Space S] {W : FramedWeb I S n}

/-- **Knots with blackboard framing.** A web is a vertically framed knot over some curve exactly if
it is connected, has no vertices and no end points, and is framed by the upward vertical vector. -/
theorem exists_isVerticalKnot_iff : (∃ α, W.IsVerticalKnot α) ↔
    IsConnected W.carrier ∧ W.vertices = ∅ ∧ W.IsClosed ∧ ∀ p ∈ W.carrier, ∃ v,
      (⟨p, v, ((0 : E), (1 : ℝ))⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ W.frames := by
  constructor
  · rintro ⟨α, c, hp, hfr, hv, hst, hc⟩
    have hr : W.carrier = range fun t => (c t).proj := by
      ext p
      rw [mem_carrier_iff_of_frames_eq hfr]
      exact ⟨fun h => h.elim (fun ⟨_, t, h⟩ => ⟨t, h⟩) fun ⟨j, _⟩ => j.elim0,
        fun ⟨t, h⟩ => .inl ⟨0, t, h⟩⟩
    refine ⟨hr ▸ isConnected_range (continuousOn_univ.1 (hp.1 0).1.1.continuousOn), hv, hst,
      fun p hpW => ?_⟩
    obtain ⟨t, rfl⟩ := hr ▸ hpW
    obtain ⟨r, hr, hr2⟩ := (hc t).2
    refine ⟨curveVelocity c univ t, hfr ▸ Or.inl (mem_iUnion.2 ⟨0, t, mem_univ t, 1, r⁻¹, 0,
      one_pos, inv_pos.2 hr, tangentPair_ext rfl ?_ ?_⟩)⟩
    · exact (one_smul ℝ (show E × ℝ from curveVelocity c univ t)).symm
    · have h1 (v : E × ℝ) : ((0 : E), (1 : ℝ)) = r⁻¹ • ((0 : E), r) + (0 : ℝ) • v := by
        simp [hr.ne']
      rw [← hr2] at h1
      exact h1 _
  · rintro ⟨hcon, hv, hst, hfr⟩
    obtain ⟨nC, nE, c, e, s, h, hW, hve, hse⟩ := W.exists_param
    have hE := isEmpty_of_vertices_eq_empty (hve.symm.trans hv) fun k =>
      (congrFun hse k).symm.trans (hst k)
    have hmem : ∀ p, p ∈ W.carrier ↔ ∃ i t, (c i t).proj = p := fun p =>
      (mem_carrier_iff_of_frames_eq hW).trans (or_iff_left fun ⟨j, _⟩ => hE.elim j)
    have := isPreconnected_iff_preconnectedSpace.1 hcon.isPreconnected
    have := hcon.nonempty.to_subtype
    obtain ⟨i, hi⟩ : ∃ i, ∀ p : W.carrier, (p : S × ℝ) ∈ range fun t => (c i t).proj :=
      (h.exists_common_curve continuous_subtype_val fun p => .inl ((hmem _).1 p.2)).resolve_right
        fun ⟨j, _⟩ => hE.elim j
    have hi' : ∀ i', i' = i := fun i' => by
      obtain ⟨t, ht⟩ := hi ⟨(c i' 0).proj, (hmem _).2 ⟨i', 0, rfl⟩⟩
      exact (h.2.2.1 i i' t 0 ht).1.symm
    have hc : ∀ t, ∃ b a : ℝ, 0 < b ∧ @Eq (E × ℝ) (c i t).2
        (a • (show E × ℝ from curveVelocity (c i) univ t) + (0, b)) := fun t => by
      obtain ⟨v, hv⟩ := hfr (c i t).proj ((hmem _).2 ⟨i, t, rfl⟩)
      obtain ⟨_, b, a, -, hb, -, h2⟩ := h.frame_of_circle (hW ▸ hv) i t rfl
      have h3 (x y : E × ℝ) (hxy : ((0 : E), (1 : ℝ)) = b • x + a • y) :
          x = -(b⁻¹ * a) • y + (0, b⁻¹) := by
        rw [show ((0 : E), b⁻¹) = b⁻¹ • ((0 : E), (1 : ℝ)) by simp, hxy, smul_add, smul_smul,
          inv_mul_cancel₀ hb.ne']
        module
      exact ⟨b⁻¹, _, inv_pos.2 hb, h3 _ _ h2⟩
    choose b a hb hab using hc
    obtain ⟨⟨hcs, -, hci⟩, hcper, hcint⟩ := h.1 i
    have hs : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun t => (c i t).proj := contMDiffOn_univ.1 hcs
    let γ : ℝ → S := fun t => (c i t).proj.1
    let η : ℝ → ℝ := fun t => (c i t).proj.2
    have hγp : Periodic γ 1 := fun t => congrArg
      (fun x : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => x.proj.1) (hcper t)
    have hηp : Periodic η 1 := fun t => congrArg
      (fun x : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => x.proj.2) (hcper t)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := contMDiff_fst.comp hs
    have hp : IsWebParam n (fun _ : Fin 1 => verticalCurve I γ η) (Fin.elim0 : Fin 0 → _) :=
      isWebParam_verticalCurve hγ (contMDiff_iff_contDiff.1 (contMDiff_snd.comp hs)) hγp hηp
        (fun t h0 => ?_) hcint fun s s' e1 e2 => (h.2.2.1 i i s s' (Prod.ext e1 e2)).2
    · refine ⟨⟨hγp.lift, continuous_quot_lift _ hγ.continuous⟩,
        isVerticalKnot_of_verticalCurve (γ := γ) (fun t => rfl) hp ?_ hv hst⟩
      have h4 (t) : ((0 : E), b t) = b t • ((0 : E), (1 : ℝ)) := by simp
      have hF : framedPoints (c i) univ = framedPoints (verticalCurve I γ η) univ :=
        framedPoints_eq_of_framing (fun t _ => hb t) (fun t _ => rfl) fun t _ =>
          (hab t).trans ((add_comm _ _).trans (congrArg (· + _) (h4 t)))
      simp only [hW, webFrames, iUnion_of_empty, union_empty, iUnion_const, ← hF]
      exact subset_antisymm (iUnion_subset fun i' => hi' i' ▸ subset_rfl)
        (subset_iUnion_of_subset i subset_rfl)
    · refine fst_ne_zero_of_linearIndependent (hci t (mem_univ t)) (hab t) ?_
      rw [fst_curveVelocity hs, h0]
      rfl

end Skein.FramedWeb

end
