import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.RegularStretch

/-!
# Bends that change over a disc

Between two bends that differ only over a set of the plane, the links
agree outside the cylinder over the set, so do the links of the opposite bends, and the surface
that follows such bends is a local isotopy there.

## Main definitions

* `Link.FarArc.DiffersOver`.

## Main results

* `Link.FarArc.DiffersOver.image_eq`, `Link.FarArc.DiffersOver.curve_neg_eq`;
* `Link.FarArc.IsBend.isLocalIsotopyPiece`;
* `Link.FarArc.IsDrawnStretch.differsOver`.
-/

noncomputable section

open Set Function
open scoped ContDiff Real
open Real (sin cos)

namespace Canon

open LinkHomology

namespace Link.FarArc

variable {L : Link} (F : L.FarArc)

/-- Two bends differ only over `U`: each point is at the same place in both or has its projections
there in both. -/
def DiffersOver (θ θ' : ℝ) (d d' : ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ i t, F.bentCurve θ' d' i t = F.bentCurve θ d i t ∨
    (F.bentCurve θ' d' i t 0, F.bentCurve θ' d' i t 1) ∈ U ∧
      (F.bentCurve θ d i t 0, F.bentCurve θ d i t 1) ∈ U

/-- The bend with the opposite angle is the reflection of the bend. -/
theorem bentCurve_neg_congr {θ θ' : ℝ} {d d' : ℝ → ℝ} {i : Fin L.numComponents} {t : ℝ}
    (h : F.bentCurve θ' d' i t = F.bentCurve θ d i t) :
    F.bentCurve (-θ') d' i t = F.bentCurve (-θ) d i t := by
  classical
  unfold bentCurve at h ⊢
  split_ifs at h ⊢ with ha
  · have key := fun j => congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p j) h
    ext j
    fin_cases j
    · simp [bendPoint]
    · simpa [bendPoint] using key 1
    · simpa [bendPoint] using key 2
  · rfl

/-- The bend with the opposite angle has the same projection. -/
theorem shadow_bentCurve_neg (θ : ℝ) (d : ℝ → ℝ) (i : Fin L.numComponents) (t : ℝ) :
    (F.bentCurve (-θ) d i t 0, F.bentCurve (-θ) d i t 1) =
      (F.bentCurve θ d i t 0, F.bentCurve θ d i t 1) := by
  classical
  unfold bentCurve
  split_ifs <;> simp [bendPoint]

variable {F} {θ θ' : ℝ} {d d' : ℝ → ℝ} {U : Set (ℝ × ℝ)}

namespace DiffersOver

variable (h : F.DiffersOver θ θ' d d' U)

include h

theorem symm : F.DiffersOver θ' θ d' d U := fun i t => (h i t).imp Eq.symm And.symm

theorem neg : F.DiffersOver (-θ) (-θ') d d' U := fun i t =>
  (h i t).imp F.bentCurve_neg_congr fun h => by
    rwa [F.shadow_bentCurve_neg, F.shadow_bentCurve_neg]

variable {hd : ContDiff ℝ ∞ d} {hf : F.Fits θ d} {hd' : ContDiff ℝ ∞ d'} {hf' : F.Fits θ' d'}

/-- The two links agree outside the cylinder. -/
theorem image_eq :
    (F.bentLink θ' d' hd' hf').image \ cylinderOver U =
      (F.bentLink θ d hd hf).image \ cylinderOver U := by
  ext x
  simp only [Link.image, mem_sdiff, mem_iUnion, mem_range]
  refine and_congr_left fun hx => exists_congr fun i => exists_congr fun t => ?_
  constructor <;> rintro rfl
  · exact ((h i t).resolve_right fun e => hx e.1).symm
  · exact (h i t).resolve_right fun e => hx e.2

/-- Where the two links meet outside, the opposite bends meet. -/
theorem curve_neg_eq (hf : F.Fits θ d) {p q : Fin L.numComponents × ℝ}
    (hp : (F.bentCurve θ d p.1 p.2 0, F.bentCurve θ d p.1 p.2 1) ∉ U)
    (he : F.bentCurve θ d p.1 p.2 = F.bentCurve θ' d' q.1 q.2) :
    F.bentCurve (-θ) d p.1 p.2 = F.bentCurve (-θ') d' q.1 q.2 := by
  rcases h q.1 q.2 with hq | ⟨hq, -⟩
  · obtain ⟨hi, k, hk⟩ := F.bentCurve_eq_imp hf _ _ _ _ (he.trans hq)
    rw [F.bentCurve_neg_congr hq, hk, ← hi]
    exact ((F.periodic_bentCurve (-θ) d p.1).int_mul k _).symm.trans (by rw [mul_one])
  · exact absurd hq (he ▸ hp)

end DiffersOver

variable {β : ℝ} {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ}

/-- **A surface that follows bends differing only over a set is a local isotopy there**, when no
component lies wholly over it. -/
theorem IsBend.isLocalIsotopyPiece (h : F.IsBend β θ d) {A B : Link} {T : LinkCobordism A B}
    {φ : ℝ → ℝ} (hφ : Continuous φ) {t t' : ℝ} (htt : t ≤ t')
    (hs : ∀ τ ∈ Icc t t', T.IsSliceAt τ (h.stage (φ τ)))
    (hU : ∀ τ ∈ Icc t t', F.DiffersOver (θ (φ t)) (θ (φ τ)) (d (φ t)) (d (φ τ)) U)
    (hout : ∀ i, ∃ u, (h.stage (φ t)).shadow i u ∉ closure U) :
    T.IsLocalIsotopyPiece t t' (h.stage (φ t)) (h.stage (φ t')) U := by
  refine ⟨hout, h.sweep hφ htt hs, fun τ hτ => ?_⟩
  show (h.stage (φ (projIcc t t' htt τ))).image \ _ = _
  rw [projIcc_of_mem htt hτ]
  exact (hU τ hτ).image_eq

variable {D D' : LinkDiagram}

/-- In a drawn stretch the bend changes only over a disc, over which no component lies wholly. -/
theorem IsDrawnStretch.differsOver {h : F.IsBend β θ d} {c c' : ℝ} {σ : Bool}
    {P : ∀ {D D' : LinkDiagram} {K K' : Link}, D.Drawing K → D'.Drawing K' → Set (ℝ × ℝ) → Prop}
    (hS : F.IsDrawnStretch h c c' σ P) :
    ∃ (q : ℝ × ℝ) (r : ℝ),
      (∀ s ∈ Icc c c', F.DiffersOver (θ c) (θ s) (d c) (d s) (openRoundDisc q r)) ∧
      (∀ i, ∃ u, (h.stage c).shadow i u ∉ closure (openRoundDisc q r)) ∧
      (∀ i, ∃ u, (h.neg.stage c).shadow i u ∉ closure (openRoundDisc q r)) ∧
      ∃ (D D' : LinkDiagram) (V : D.Drawing ((cond σ h.neg.stage h.stage) c))
        (V' : D'.Drawing ((cond σ h.neg.stage h.stage) c')), P V V' (openRoundDisc q r) := by
  obtain ⟨-, q, r, -, hmove, hout, hP⟩ := hS
  refine ⟨q, r, hmove, hout, fun i => (hout i).imp fun u hu => ?_, hP⟩
  exact fun e => hu ((congrArg (· ∈ _) (F.shadow_bentCurve_neg (θ c) (d c) i u)).mp e)

end Link.FarArc

end Canon

end
