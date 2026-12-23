/-
Curves of the flat brane as curves for a form with a magnetic term.
-/
import Canon.Geometry.SkeinCount.Models
import Canon.Lemmas.SkeinCount.FlatBrane
import Canon.Lemmas.SkeinCount.Magnetic.Brane

/-!
# Curves outside the hole

A curve of the flat brane which misses the hole of a magnetic term is a curve of the brane of that
term.  It is as transverse as before, and charts stay the same.

## Main definitions and results

* `SkeinsOnBranes.MagneticTerm.lift`: the curve.
* `SkeinsOnBranes.MagneticTerm.isTransverseOff_lift`: its transversality.
* `SkeinsOnBranes.MagneticTerm.isAdaptedChart`: its charts.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace SkeinsOnBranes.MagneticTerm

variable (T : MagneticTerm)

/-- A map which misses the hole, as a map to the space. -/
def lift (u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)) (hu : ∀ p, u.toFun p ∈ T.space) :
    NodalMap (Fin 3 → ℂ) T.space :=
  { u with
    toFun := fun p => ⟨u.toFun p, hu p⟩
    contMDiff_toFun := Holed.contMDiff_of_val u.contMDiff_toFun
    isNodeSet := fun p q h => by
      obtain ⟨h1, h2⟩ := u.isNodeSet p q h
      exact ⟨Subtype.ext h1, h2⟩ }

variable {T} {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} {hu : ∀ p, u.toFun p ∈ T.space} {s : ℝ}

theorem mfderiv_lift (p : u.carrier) : mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (T.lift u hu).toFun p =
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u.toFun p :=
  (Holed.mfderiv_val_comp ((T.lift u hu).contMDiff_toFun.mdifferentiableAt (by simp))).symm

theorem partialDeriv_lift (p : u.carrier) (k : Fin 2) :
    (T.lift u hu).partialDeriv p k = u.partialDeriv p k :=
  congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ => L (EuclideanSpace.single k 1))
    (mfderiv_lift p)

theorem isomorphicWithNodes_lift_iff {v : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)}
    {hv : ∀ p, v.toFun p ∈ T.space} {N : Finset (Sym2 v.carrier)} :
    (T.lift u hu).IsomorphicWithNodes (T.lift v hv) N ↔ u.IsomorphicWithNodes v N :=
  ⟨fun ⟨e, he, h, hn⟩ => ⟨e, he, fun p => congrArg Subtype.val (h p), hn⟩,
    fun ⟨e, he, h, hn⟩ => ⟨e, he, fun p => Subtype.ext (h p), hn⟩⟩

theorem isEmbedded_lift (h : u.IsEmbedded) : (T.lift u hu).IsEmbedded := by
  refine ⟨h.1, fun p q hpq => h.2.1 (congrArg Subtype.val hpq), fun p => ?_⟩
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ => Function.Injective L)
    (mfderiv_lift p)).mpr (h.2.2 p)

theorem linearIndependent_lift_iff {p : u.carrier} {m : EuclideanSpace ℝ (Fin 3)} :
    LinearIndependent ℝ ![(T.lift u hu).partialDeriv p 1,
        (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) T.real m Flat.field)] ↔
      LinearIndependent ℝ ![u.partialDeriv p 1,
        (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) Flat.real m Flat.field)] :=
  iff_of_eq (congrArg₂ (fun a b : Fin 3 → ℂ => LinearIndependent ℝ ![a, b]) (partialDeriv_lift p 1)
    (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℂ => L Flat.field)
      (T.mfderiv_real m)))

theorem surjective_lift {p : u.carrier} {w : Flat.Chain} (h : Function.Surjective
      (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) u.toFun Flat.chainMap p w)) :
    Function.Surjective (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (T.lift u hu).toFun
      T.chainMap p w) :=
  (congrArg₂ (fun (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ)
    (L' : EuclideanSpace ℝ (Fin 4) →L[ℝ] Fin 3 → ℂ) => Function.Surjective
      (LinearMap.coprod L.toLinearMap L'.toLinearMap))
        (mfderiv_lift p) (T.mfderiv_chainMap w)).mpr h

/-- A curve that is symplectic at a real point stays so. -/
theorem symplectic_lift {p : u.carrier} (hp : u.toFun p ∈ range (Flat.brane.map s))
    (h : 0 < Flat.form ![(show Fin 3 → ℂ from u.partialDeriv p 1),
      (show Fin 3 → ℂ from u.partialDeriv p 0)]) :
    0 < T.form ((T.lift u hu).toFun p)
      ![(T.lift u hu).partialDeriv p 1, (T.lift u hu).partialDeriv p 0] := by
  obtain ⟨m, hm⟩ := hp
  refine (congrArg₂ (fun a b : Fin 3 → ℂ => 0 < T.form (u.toFun p) ![a, b])
    (partialDeriv_lift p 1) (partialDeriv_lift p 0)).mpr ?_
  rw [← hm]
  exact h.trans_eq (T.form_real m _ _).symm

/-- A curve that is transverse to the flat brane stays so. -/
theorem isTransverseOff_lift {Z : Set u.carrier}
    (h : u.IsTransverseOff Flat.brane.toBraneFamily s Z) :
    (T.lift u hu).IsTransverseOff T.brane.toBraneFamily s Z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine NodalMap.isTransverseOff_of_radial ⟨fun p hp => ?_, fun p hp => ⟨?_, fun m hm => ?_⟩,
    fun p hp => ⟨?_, fun w hw => ?_⟩⟩
  · obtain ⟨m, hm⟩ := h1 hp
    exact ⟨m, Subtype.ext hm⟩
  · exact symplectic_lift (h1 hp.1) (h2 p hp).1.1
  · exact linearIndependent_lift_iff.2 ((h2 p hp).2 m (congrArg Subtype.val hm))
  · rintro ⟨m, hm⟩
    exact (h3 p hp).1 ⟨m, congrArg Subtype.val hm⟩
  · exact surjective_lift ((h3 p hp).2 w (congrArg Subtype.val hw))

/-- Charts of the flat brane which miss the hole are charts. -/
theorem isAdaptedChart {U : Set (Fin 3 → ℂ)} {Φ : (Fin 3 → ℂ) → Fin 3 → ℂ}
    (h : Flat.brane.IsAdaptedChart s U Φ) (hU : U ⊆ T.space) :
    T.brane.IsAdaptedChart s (Subtype.val ⁻¹' U) (fun x => Φ x.1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hv (x : T.space) (hx : x.1 ∈ U) : mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ)
      (fun x : T.space => Φ x.1) x = mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) Φ x.1 := by
    have h := mfderiv_comp x ((h3.contMDiffAt (h1.mem_nhds hx)).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) (U := T.space)).mdifferentiableAt (by simp))
    rw [Manifold.mfderiv_opens_subtype_val] at h
    exact h.trans (ContinuousLinearMap.comp_id _)
  refine ⟨h1.preimage continuous_subtype_val, ⟨fun _ _ => trivial, fun x hx y hy hxy =>
    Subtype.ext (h2.injOn hx hy hxy), fun y _ => ?_⟩, h3.comp contMDiff_subtype_val.contMDiffOn
      fun x hx => hx, fun x hx => ?_, fun x hx => ?_, fun m hm => ?_, fun w hw => ?_,
      fun x hx hx' h0 h0' => ?_, fun w hw hw' => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h2.surjOn (mem_univ y)
    exact ⟨⟨x, hU hx⟩, hx, rfl⟩
  · obtain ⟨A, hA, ho⟩ := h4 x.1 hx
    exact ⟨A, fun v => (hA v).trans (DFunLike.congr_fun (hv x hx) v).symm, ho⟩
  · rw [← h5 x.1 hx]
    exact ⟨fun ⟨m, hm⟩ => ⟨m, congrArg Subtype.val hm⟩, fun ⟨m, hm⟩ => ⟨m, Subtype.ext hm⟩⟩
  · exact h6 m hm
  · obtain ⟨a, b, c, d⟩ := h7 w hw
    refine ⟨a, b, c, ?_⟩
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] Fin 3 → ℂ => Function.Injective L)
      (T.mfderiv_chainMap w)).mpr d
  · obtain ⟨w, hw, huniq⟩ := h8 x.1 hx (fun ⟨m, hm⟩ => hx' ⟨m, Subtype.ext hm⟩) h0 h0'
    exact ⟨w, Subtype.ext hw, fun w' hw' => huniq w' (congrArg Subtype.val hw')⟩
  · exact h9 w hw (fun ⟨m, hm⟩ => hw' ⟨m, Subtype.ext hm⟩)

end SkeinsOnBranes.MagneticTerm
