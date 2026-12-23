import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.Minimal
import Canon.Lemmas.Surface.TorusCircleMaps
import Canon.Models.TorusLoopHomology
import Canon.Surface.TorusCurve

/-!
# The slope of the trace of a surface on a torus

In the proof a subset of a manifold has the slope `±(a, b)` on a torus when every simple closed
curve of the torus in the subset is homotopic to the linear curve of class `(a, b)` or `(-a, -b)`.
Officially the slope of one simple closed curve is read from its class in the first homology of the
torus.
-/

namespace Published3.Links.TraceSlope

open Surface Topology

/-- The class of the linear curve is `p` times the meridian plus `q` times the longitude. -/
theorem homology_torusCurve (p q : ℤ) : torusLoopHomology (torusCurve p q) =
    p • torusLoopHomology (torusCurve 1 0) + q • torusLoopHomology (torusCurve 0 1) :=
  ModuleCat.hom_ext (FirstHomology.H1map_torusCurve p q)

/-- A loop of the torus has the class of the linear curve with its two degrees. -/
theorem homology_eq (γ : C(Circle, Circle × Circle)) : torusLoopHomology γ =
    torusLoopHomology (torusCurve (Torus.loopClass γ 0) (Torus.loopClass γ 1)) :=
  ModuleCat.hom_ext (FirstHomology.H1map_eq_torusCurve γ)

/-- The degrees of the linear curve. -/
theorem loopClass_torusCurve (p q : ℤ) : Torus.loopClass (torusCurve p q) = ![p, q] :=
  Torus.loopClass_slopeMap p q

/-- A loop of the torus is homotopic to the linear curve of the class `(p, q)` exactly when it
represents this class. -/
theorem homotopic_torusCurve_iff (γ : C(Circle, Circle × Circle)) (p q : ℤ) :
    γ.Homotopic (torusCurve p q) ↔ torusLoopHomology γ = torusLoopHomology (torusCurve p q) := by
  constructor
  · intro h
    rw [homology_eq γ, Torus.loopClass_eq_of_homotopic h, loopClass_torusCurve]
    rfl
  · intro h
    have h0 := (homology_eq γ).symm.trans (h.trans (homology_torusCurve p q))
    have h1 : Torus.loopClass γ 0 = p := by
      simpa using TorusCircle.coeff_eq (pr := ContinuousMap.fst) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) h0
    have h2 : Torus.loopClass γ 1 = q := by
      simpa using TorusCircle.coeff_eq (pr := ContinuousMap.snd) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) h0
    have e1 : (ContinuousMap.fst.comp γ).Homotopic (ContinuousMap.fst.comp (torusCurve p q)) :=
      Circle.homotopic_of_degree_eq (h1.trans (congrFun (loopClass_torusCurve p q) 0).symm)
    have e2 : (ContinuousMap.snd.comp γ).Homotopic (ContinuousMap.snd.comp (torusCurve p q)) :=
      Circle.homotopic_of_degree_eq (h2.trans (congrFun (loopClass_torusCurve p q) 1).symm)
    exact e1.prodMk e2

/-- Two pairs of coprime integers with the same slope agree up to a common sign. -/
theorem eq_or_eq_neg_of_ofPair_eq {p q a b : ℤ} (hpq : IsCoprime p q) (hab : IsCoprime a b)
    (h : Slope.ofPair p q = Slope.ofPair a b) : (p = a ∧ q = b) ∨ (p = -a ∧ q = -b) := by
  have hc : p * b = a * q := by
    unfold Slope.ofPair at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2, mul_zero, mul_zero]
    · exact absurd h (OnePoint.infty_ne_coe _)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have h3 := (div_eq_div_iff (Int.cast_ne_zero.2 h1) (Int.cast_ne_zero.2 h2)).1
        (OnePoint.coe_injective h)
      exact_mod_cast h3
  have hp : p.natAbs = a.natAbs := Int.natAbs_eq_of_dvd_dvd
    (hpq.dvd_of_dvd_mul_right ⟨b, hc.symm⟩) (hab.dvd_of_dvd_mul_right ⟨q, hc⟩)
  have hq : q.natAbs = b.natAbs := Int.natAbs_eq_of_dvd_dvd
    (hpq.symm.dvd_of_dvd_mul_left ⟨a, hc.trans (mul_comm _ _)⟩)
    (hab.symm.dvd_of_dvd_mul_left ⟨p, hc.symm.trans (mul_comm _ _)⟩)
  rcases Int.natAbs_eq_natAbs_iff.1 hp with rfl | rfl <;>
    rcases Int.natAbs_eq_natAbs_iff.1 hq with rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · rcases mul_eq_zero.1 (show p * b = 0 by linarith) with rfl | rfl
    · exact .inr ⟨neg_zero.symm, rfl⟩
    · exact .inl ⟨rfl, neg_zero⟩
  · rcases mul_eq_zero.1 (show a * q = 0 by linarith) with rfl | rfl
    · exact .inl ⟨neg_zero, rfl⟩
    · exact .inr ⟨rfl, neg_zero.symm⟩
  · exact .inr ⟨rfl, rfl⟩

/-- A subset has the slope `±(a, b)` on the torus exactly when all simple closed curves of the torus
in the subset have the official slope `a / b`. -/
theorem hasSlope_iff {M : Type*} [TopologicalSpace M] (τ : Circle × Circle → M) {a b : ℤ}
    (hab : IsCoprime a b) (G : Set M) : CyclicSurgery.HasSlope τ a b G ↔
      ∀ C ⊆ τ ⁻¹' G, IsSimpleClosedCurve C → HasTorusSlope C (Slope.ofPair a b) := by
  have key (γ : C(Circle, Circle × Circle)) (p q : ℤ) :
      (γ.Homotopic (torusCurve p q) ∨ γ.Homotopic (torusCurve (-p) (-q))) ↔
        torusLoopHomology γ =
          p • torusLoopHomology (torusCurve 1 0) + q • torusLoopHomology (torusCurve 0 1) ∨
        torusLoopHomology γ =
          -(p • torusLoopHomology (torusCurve 1 0) + q • torusLoopHomology (torusCurve 0 1)) := by
    rw [homotopic_torusCurve_iff, homotopic_torusCurve_iff, homology_torusCurve p q,
      homology_torusCurve (-p) (-q), neg_smul, neg_smul, ← neg_add]
  constructor
  · exact fun h C hC hs => ⟨hs, a, b, hab, rfl, fun γ hγ hr =>
      (key γ a b).1 (h γ hγ.injective fun z => hC (hr ▸ Set.mem_range_self z))⟩
  · intro h f hf hG
    have he : IsEmbedding f := (f.continuous.isClosedEmbedding hf).isEmbedding
    obtain ⟨-, p, q, hpq, hr, hC⟩ := h (Set.range f) (Set.range_subset_iff.2 hG) ⟨f, he, rfl⟩
    have h' := (key f p q).2 (hC f he rfl)
    rcases eq_or_eq_neg_of_ofPair_eq hpq hab hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h'
    · rw [neg_neg, neg_neg] at h'
      exact h'.symm

end Published3.Links.TraceSlope
