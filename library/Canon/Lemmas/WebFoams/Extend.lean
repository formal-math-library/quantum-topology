/-
Diffeomorphisms of the line times the 3-sphere from those of the line times space.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.InstantonFloer.Webs.SphereModel

/-!
# Extending diffeomorphisms over the point at infinity

A diffeomorphism of the line times space which is the identity far away in space extends by the
identity to the line times the 3-sphere.

## Main results

* `WebFoams.exists_extension`: the extension, through either chart of the 3-sphere.
-/

open scoped Manifold ContDiff
open Set Metric InstantonWeb SphereModel

noncomputable section

namespace WebFoams

attribute [local instance] fact_four

variable {ε : Fin 4 → ℤˣ} {h k : SpaceTime → SpaceTime} {R : ℝ}

/-- The map `h` read in a chart of the 3-sphere, and the identity at the point at infinity of that
chart. -/
private def extend (ε : Fin 4 → ℤˣ) (h : SpaceTime → SpaceTime) (p : CylinderSpace) :
    CylinderSpace :=
  open scoped Classical in
  if (p.2 : Four) ∈ half ε then
    ((h (p.1, coords ε p.2)).1, signedPoint ε (h (p.1, coords ε p.2)).2) else p

private theorem extend_apply (q : SpaceTime) :
    extend ε h (q.1, signedPoint ε q.2) = ((h q).1, signedPoint ε (h q).2) := by
  simp [extend, signedPoint_mem_half, coords_signedPoint]

private theorem extend_of_notMem {p : CylinderSpace} (hp : p.2 ∉ range (signedPoint ε)) :
    extend ε h p = p :=
  if_neg fun h' => hp ⟨_, signedPoint_coords ε h'⟩

private theorem extend_extend (hk : ∀ q, k (h q) = q) (p : CylinderSpace) :
    extend ε k (extend ε h p) = p := by
  by_cases hp : p.2 ∈ range (signedPoint ε)
  · obtain ⟨t, _⟩ := p
    obtain ⟨x, rfl⟩ := hp
    rw [extend_apply (t, x), extend_apply (h (t, x)), hk]
  · rw [extend_of_notMem hp, extend_of_notMem hp]

private theorem contMDiff_extend (hh : ContDiff ℝ ∞ h) (hR : ∀ q, R ≤ ‖q.2‖ → h q = q) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (extend ε h) := by
  intro p
  by_cases hp : (p.2 : Four) ∈ half ε
  · have ho : IsOpen {p : CylinderSpace | (p.2 : Four) ∈ half ε} :=
      (isOpen_half ε).preimage (continuous_subtype_val.comp continuous_snd)
    have hs : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Four) ∞
        (fun p : CylinderSpace => (p.2 : Four)) p :=
      ((contMDiff_coe_sphere (m := ∞) (n := 3) (E := Four)).comp contMDiff_snd).contMDiffAt
    have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Space) ∞
        (fun p : CylinderSpace => coords ε p.2) p :=
      ContMDiffAt.comp (g := coords ε) p
        ((contDiffOn_coords ε).contDiffAt ((isOpen_half ε).mem_nhds hp)).contMDiffAt hs
    have hq : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpaceTime) ∞
        (fun p : CylinderSpace => h (p.1, coords ε p.2)) p :=
      ContMDiffAt.comp (g := h) p hh.contMDiff.contMDiffAt (contMDiffAt_fst.prodMk_space hc)
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : CylinderSpace => (h (p.1, coords ε p.2)).1) p :=
      ContMDiffAt.comp (g := Prod.fst) p contDiff_fst.contMDiff.contMDiffAt hq
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Space) ∞
        (fun p : CylinderSpace => (h (p.1, coords ε p.2)).2) p :=
      ContMDiffAt.comp (g := Prod.snd) p contDiff_snd.contMDiff.contMDiffAt hq
    exact (h1.prodMk (ContMDiffAt.comp (g := signedPoint ε) p
      (contMDiff_signedPoint ε).contMDiffAt h2)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (ho.mem_nhds hp) fun p hp => if_pos hp)
  · have hc : IsClosed (signedPoint ε '' closedBall 0 R) :=
      ((isCompact_closedBall 0 R).image (continuous_signedPoint ε)).isClosed
    have hn : p ∈ {p : CylinderSpace | p.2 ∈ (signedPoint ε '' closedBall 0 R)ᶜ} := by
      rintro ⟨x, -, hx⟩
      exact hp (hx ▸ signedPoint_mem_half ε x)
    refine contMDiffAt_id.congr_of_eventuallyEq (Filter.eventually_of_mem
      ((hc.isOpen_compl.preimage continuous_snd).mem_nhds hn) ?_)
    rintro ⟨t, y⟩ hq
    by_cases hy : y ∈ range (signedPoint ε)
    · obtain ⟨x, rfl⟩ := hy
      have hx : R ≤ ‖x‖ := le_of_lt (lt_of_not_ge fun hx =>
        hq (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hx)))
      have := extend_apply (ε := ε) (h := h) (t, x)
      rwa [hR (t, x) hx] at this
    · exact extend_of_notMem hy

/-- **A diffeomorphism of the line times space which is the identity far away extends over the point
at infinity.** -/
theorem exists_extension (ε : Fin 4 → ℤˣ) (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k)
    (hkh : ∀ q, k (h q) = q) (hhk : ∀ q, h (k q) = q) (hR : ∀ q, R ≤ ‖q.2‖ → h q = q) :
    ∃ φ : CylinderSpace ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ CylinderSpace,
      (∀ q : SpaceTime, φ (q.1, signedPoint ε q.2) = ((h q).1, signedPoint ε (h q).2)) ∧
        ∀ p : CylinderSpace, p.2 ∉ range (signedPoint ε) → φ p = p :=
  ⟨{ toFun := extend ε h
     invFun := extend ε k
     left_inv := extend_extend hkh
     right_inv := extend_extend hhk
     contMDiff_toFun := contMDiff_extend hh hR
     contMDiff_invFun := contMDiff_extend hk fun q hq => by
       rw [← hR q hq, hkh, hR q hq] },
    extend_apply, fun _ => extend_of_notMem⟩

end WebFoams
