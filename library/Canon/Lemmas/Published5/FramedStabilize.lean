/-
Framed functions on bordisms embedded in one more dimension.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Tangle.Higher.Stabilize
import Canon.Published5.BordFramedFunction

/-!
# Framed functions and one more dimension of the ambient space

A bordism embedded in `ℝ^r × ℝ^d` is also embedded in `ℝ^(r+1) × ℝ^d`, and a framed function on it
remains one.

## Main definitions

* `Published5.BordFramedFunction.stabilize`: the framed function on the bordism in `ℝ^(r+1) × ℝ^d`.

## Main results

* `Published5.IsFramedFamily.stabilize`: smooth families of framed functions remain such families.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

open HigherBord HigherTangle

section Embedded

variable {r d m : ℕ}

/-- Forgetting the last coordinate is smooth. -/
theorem contDiff_dropLast : ContDiff ℝ ∞ (dropLast r d) := by
  rw [← show _ = dropLast r d from funext adjoint_inclLast]
  exact ContinuousLinearMap.contDiff _

theorem continuous_dropLast : Continuous (dropLast r d) := contDiff_dropLast.continuous

theorem dropLast_inclLast (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) :
    dropLast r d (inclLast r d v) = v := by
  ext i
  rcases i with i | j <;> simp [dropLast, inclLast]

/-- A vector with vanishing last coordinate comes from `ℝ^r × ℝ^d`. -/
theorem inclLast_dropLast {w : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin d)}
    (hw : w (Sum.inl (Fin.last r)) = 0) : inclLast r d (dropLast r d w) = w := by
  conv_rhs => rw [self_eq_inclLast_add w, hw, zero_smul, add_zero]

theorem inclLast_last (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) :
    inclLast r d v (Sum.inl (Fin.last r)) = 0 := by
  simp [inclLast]

theorem isSmoothEmbedding_inclLast {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r ⊕ Fin d)}
    (hφ : IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin d)) ∞ φ) :
    IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin d)) ∞ (inclLast r d ∘ φ) := by
  have hd := hφ.contMDiff.contDiff.differentiable (by simp)
  have hc : ContDiff ℝ ∞ (inclLast r d ∘ φ) :=
    (inclLast r d).toContinuousLinearMap.contDiff.comp hφ.contMDiff.contDiff
  refine ⟨(isImmersion_iff_injective_mfderiv (by simp)).2 ⟨hc.contMDiff, fun x => ?_⟩,
    (inclLast r d).isometry.isEmbedding.comp hφ.isEmbedding⟩
  have h := (isImmersion_iff_injective_mfderiv (by simp)).1 hφ.isImmersion
  have h1 := h.2 x
  rw [mfderiv_eq_fderiv] at h1 ⊢
  rw [show inclLast r d ∘ φ = (inclLast r d).toContinuousLinearMap ∘ φ from rfl,
    fderiv_comp x (ContinuousLinearMap.differentiableAt _) (hd x), ContinuousLinearMap.fderiv]
  exact (inclLast r d).injective.comp h1

variable {S : Set (EuclideanSpace ℝ (Fin r ⊕ Fin d))}

/-- The manifold `S` in `ℝ^r × ℝ^d`, regarded as embedded in `ℝ^(r+1) × ℝ^d`. -/
def addCoordinate (S : Set (EuclideanSpace ℝ (Fin r ⊕ Fin d))) :
    Set (EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin d)) :=
  {w | dropLast r d w ∈ S ∧ w (Sum.inl (Fin.last r)) = 0}

/-- The inclusion takes local coordinates of a framed function to local coordinates. -/
theorem IsFramedCoordinateSystem.stabilize {f : S → ℝ} (b : addCoordinate S)
    {v : ℕ → EuclideanSpace ℝ (Fin r ⊕ Fin d)}
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin r ⊕ Fin d)}
    {G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))}
    (h : IsFramedCoordinateSystem f ⟨dropLast r d b, b.2.1⟩ v φ G) :
    IsFramedCoordinateSystem (fun b : addCoordinate S => f ⟨dropLast r d b, b.2.1⟩) b
      (fun i => inclLast r d (v i)) (inclLast r d ∘ φ) G := by
  obtain ⟨h1, h2, h3, h4, rfl⟩ := h
  refine ⟨isSmoothEmbedding_inclLast h1, ?_, ?_, fun x hx => ?_, funext fun i => ?_⟩
  · exact (congrArg _ h2).trans (inclLast_dropLast b.2.2)
  · filter_upwards [continuous_dropLast.continuousAt.eventually h3] with w hw
    constructor
    · rintro ⟨hw1, hw2⟩
      obtain ⟨x, hx⟩ := hw.1 hw1
      exact ⟨x, (congrArg _ hx).trans (inclLast_dropLast hw2)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨hw.2 ⟨x, (dropLast_inclLast _).symm⟩, inclLast_last _⟩
  · have h5 : dropLast r d ((inclLast r d ∘ φ) x) = φ x := dropLast_inclLast _
    have h6 : φ x ∈ S := h5 ▸ hx.1
    exact (congrArg f (Subtype.ext h5)).trans (h4 x h6)
  · rw [show inclLast r d ∘ φ = (inclLast r d).toContinuousLinearMap ∘ φ from rfl,
      fderiv_comp 0 (ContinuousLinearMap.differentiableAt _)
        (h1.contMDiff.contDiff.differentiable (by simp) 0), ContinuousLinearMap.fderiv]
    rfl

/-- The framed function on the manifold in `ℝ^(r+1) × ℝ^d`. -/
def FramedFunctionOn.stabilize (F : FramedFunctionOn m S) :
    FramedFunctionOn m (addCoordinate S) where
  toFun b := F.toFun ⟨dropLast r d b, b.2.1⟩
  frame b i := inclLast r d (F.frame ⟨dropLast r d b, b.2.1⟩ i)
  exists_framedFunction b := by
    obtain ⟨φ, G, h⟩ := F.exists_framedFunction ⟨dropLast r d b, b.2.1⟩
    exact ⟨_, G, h.stabilize b⟩

variable {K : Set (FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)))}

theorem FramedFunctionOn.IsOfClass.stabilize {F : FramedFunctionOn m S}
    (h : F.IsOfClass K) : F.stabilize.IsOfClass K := fun b => by
  obtain ⟨φ, G, hG, h'⟩ := h ⟨dropLast r d b, b.2.1⟩
  exact ⟨_, G, hG, h'.stabilize b⟩

theorem HasCompatibleFrames.stabilize {T : Type*} [TopologicalSpace T]
    {S : T → Set (EuclideanSpace ℝ (Fin r ⊕ Fin d))} {F : ∀ t, FramedFunctionOn m (S t)}
    (h : HasCompatibleFrames F) : HasCompatibleFrames fun t => (F t).stabilize := by
  let q (p : {p : T × EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin d) // p.2 ∈ addCoordinate (S p.1)}) :
      {p : T × EuclideanSpace ℝ (Fin r ⊕ Fin d) // p.2 ∈ S p.1} :=
    ⟨(p.1.1, dropLast r d p.1.2), p.2.1⟩
  have hq : Continuous q :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_dropLast.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have h0 : ∀ i p, framingField (fun t => (F t).stabilize) i p =
      inclLast r d (framingField F i (q p)) := fun _ _ => rfl
  have hne : ∀ i p, framingField (fun t => (F t).stabilize) i p ≠ 0 →
      framingField F i (q p) ≠ 0 := fun i p hp hz => hp (by rw [h0, hz, map_zero])
  refine ⟨fun i => (inclLast r d).continuous.comp_continuousOn
    ((h.1 i).comp hq.continuousOn fun p hp => hne i p hp), fun t b => ?_⟩
  obtain ⟨φ, G, h1, h2⟩ := h.2 t ⟨dropLast r d b, b.2.1⟩
  refine ⟨_, G, h1.stabilize b, fun j hj => ?_⟩
  obtain ⟨w, c, hw, hc, ht⟩ := h2 j hj
  refine ⟨w, c ∘ q, hw, fun _ => hc _, ?_⟩
  have h3 : fderiv ℝ (inclLast r d ∘ φ) 0 w = inclLast r d (fderiv ℝ φ 0 w) := by
    rw [show inclLast r d ∘ φ = (inclLast r d).toContinuousLinearMap ∘ φ from rfl,
      fderiv_comp 0 (ContinuousLinearMap.differentiableAt _)
        (h1.1.contMDiff.contDiff.differentiable (by simp) 0), ContinuousLinearMap.fderiv]
    rfl
  rw [h3]
  refine (((inclLast r d).continuous.tendsto _).comp (ht.comp
    (hq.continuousWithinAt.tendsto_nhdsWithin fun p hp => hne j p hp))).congr fun p => ?_
  exact (map_smul _ _ _)

end Embedded

variable {r m d l : ℕ} {k : Fin (d + 1) → ℕ} {σ : PBordSimplex r m (d + 1) k l}

/-- The framed function on a bordism in `ℝ^r × ℝ^(d+1)`, on the same bordism in
`ℝ^(r+1) × ℝ^(d+1)`. -/
def BordFramedFunction.stabilize {s : ExtSimplex l} (F : BordFramedFunction σ s) :
    BordFramedFunction σ.stabilize s where
  toFramedFunctionOn := F.toFramedFunctionOn.stabilize
  lt_iff_lt b := F.lt_iff_lt ⟨dropLast r (d + 1) b, b.2.1⟩
  eq_height b := F.eq_height ⟨dropLast r (d + 1) b, b.2.1⟩
  exists_isRegularPoint b i hb := by
    obtain ⟨φ, G, h, hG⟩ := F.exists_isRegularPoint ⟨dropLast r (d + 1) b, b.2.1⟩ i hb
    exact ⟨_, G, IsFramedCoordinateSystem.stabilize (S := fibre σ.M s) b h, hG⟩

/-- A framed function that can be cut remains one. -/
theorem IsCut.stabilize {s : ExtSimplex l} {F : BordFramedFunction σ s} (h : IsCut σ s F.toFun) :
    IsCut σ.stabilize s F.stabilize.toFun :=
  ⟨fun b => h.1 ⟨dropLast r (d + 1) b, b.2.1⟩, fun b => h.2 ⟨dropLast r (d + 1) b, b.2.1⟩⟩

/-- A smooth family of framed functions remains one. -/
theorem IsFramedFamily.stabilize {F : ∀ s, BordFramedFunction σ s} (h : IsFramedFamily F) :
    IsFramedFamily fun s => (F s).stabilize := by
  refine ⟨fun p => ?_, h.2.stabilize⟩
  obtain ⟨g, hg, h1⟩ := h.1 ⟨(p.1.1, dropLast r (d + 1) p.1.2), p.2.1⟩
  refine ⟨fun q => g (q.1, dropLast r (d + 1) q.2), hg.comp (contDiff_fst.prodMk
    (contDiff_dropLast.comp contDiff_snd)), ?_⟩
  have hq : Continuous fun q : {p : ExtSimplex l × EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin (d + 1)) //
      p.2 ∈ fibre σ.stabilize.M p.1} => (⟨(q.1.1, dropLast r (d + 1) q.1.2), q.2.1⟩ :
        {p : ExtSimplex l × EuclideanSpace ℝ (Fin r ⊕ Fin (d + 1)) // p.2 ∈ fibre σ.M p.1}) :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_dropLast.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  exact hq.continuousAt.eventually h1

end Published5
