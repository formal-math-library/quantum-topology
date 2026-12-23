/-
Index, multiplicity and moduli spaces of rectangles: the published notions and those of the proofs
agree.
-/
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.TRI.PolygonAngles
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndex
import Canon.Lemmas.Links5.Proofs.RectangleClass

/-!
# Index, multiplicity and moduli spaces of rectangles

The published index of a class of rectangles is the expected dimension with a varying conformal
structure, one more than the index that the proofs use, which is that at a fixed one.  The published
multiplicity at a point off the curves is the winding of the proofs.  For a smooth family of nearly
symmetric structures over the rectangles a published holomorphic rectangle, which is only continuous
on the boundary, is smooth off the vertices, so the moduli spaces are the same.

## Main results

* `Links5.isRectangleIndex_iff`: the indices.
* `Links5.isRectangleMultiplicity_iff`: the multiplicities.
* `Links5.rectangleModuli_eq`: the moduli spaces.
-/

open Complex Metric Set FloerAnalysis HeegaardFloer
open HeegaardFloer.CurveFamily
open scoped Real Manifold ContDiff

noncomputable section

namespace Links5

/-! ### The index -/

/-- The angle of the fourth vertex. -/
theorem arg_fourthVertex {h : ℝ} (hh : 0 < h) :
    (Published5.fourthVertex h).arg = π - Real.arcsin (Real.tanh (π * h)) := by
  obtain ⟨hn, hr, hi⟩ := heightPoint_spec h
  rw [fourthVertex_eq, Polygon.eq_exp_pi_sub_arcsin hn hr.le, hi, Complex.arg_exp_mul_I,
    toIocMod_eq_self]
  have h1 := Real.arcsin_nonneg.2 (tanh_heights hh).2.1.le
  have h2 := Real.arcsin_le_pi_div_two (Real.tanh (π * h))
  constructor <;> linarith [Real.pi_pos]

section Index

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {q : (Fin d → S) → X}
  {a b c e : Fin d → Circle → S} {x y z v : X} {u : C(closedBall (0 : ℂ) 1, X)} {h : ℝ} {μ : ℤ}

omit [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- The index of the proofs, with one added for the conformal structure, is a published one. -/
theorem hasRectangleIndex_add_one (hh : 0 < h) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (he : IsCurveFamily e)
    (H : Polygon.HasRectangleIndex q a b c e x y z v 0 (Real.tanh (π * h)) u μ) :
    Published5.HasRectangleIndex q (fun k => range (a k)) (fun k => range (b k))
      (fun k => range (c k)) (fun k => range (e k)) h x y z v u (μ + 1) := by
  obtain ⟨Θx, Θy, Θz, Θv, kx, ky, kz, kv, Ψ, δ, hΨ, hδ, hμ⟩ := H
  obtain ⟨ϑa, hϑa, ea⟩ := (hδ 0 (by omega)).exists_isBoundaryAngle ha
  obtain ⟨ϑe, hϑe, ee⟩ := (hδ 1 (by omega)).exists_isBoundaryAngle he
  obtain ⟨ϑc, hϑc, ec⟩ := (hδ 2 (by omega)).exists_isBoundaryAngle hc
  obtain ⟨ϑb, hϑb, eb⟩ := (hδ 3 (by omega)).exists_isBoundaryAngle hb
  simp only [Polygon.rectangleTimes, Nat.reduceAdd, Real.arcsin_zero, sub_zero,
    ← arg_fourthVertex hh] at hϑa hϑe hϑc hϑb ea ee ec eb
  refine ⟨Ψ, ϑa, ϑb, ϑc, ϑe, Θx, Θy, Θz, Θv, hΨ, hϑa, hϑe, hϑc, hϑb, kx, ky, kz, kv, ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polygon.rectangleAngles] at hμ
  push_cast
  rw [add_sub_cancel_right, hμ, ea, ee, ec, eb]
  ring

variable (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hq hfib hbij in
/-- A published index, with one taken off, is one of the proofs. -/
theorem hasRectangleIndex_sub_one (hh : 0 < h) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (he : IsCurveFamily e)
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k))
      (torus.model q fun k => range (e k)) x y z v) u)
    (H : Published5.HasRectangleIndex q (fun k => range (a k)) (fun k => range (b k))
      (fun k => range (c k)) (fun k => range (e k)) h x y z v u μ) :
    Polygon.HasRectangleIndex q a b c e x y z v 0 (Real.tanh (π * h)) u (μ - 1) := by
  obtain ⟨Ψ, ϑa, ϑb, ϑc, ϑe, Θx, Θy, Θz, Θv, hΨ, hϑa, hϑe, hϑc, hϑb, kx, ky, kz, kv, hμ⟩ := H
  have hfam : ∀ i, IsCurveFamily (Polygon.rectangleFamilies a b c e i)
    | 0 => ha
    | 1 => he
    | 2 => hc
    | 3 => hb
    | _ + 4 => ha
  have hle := Polygon.rectangleTimes_le (tanh_heights hh).2.1.le
  have hedge := (Polygon.isPolygonMap_of_boundaryIn (tanh_heights hh) hu).2
  have hex : ∀ i, i < 4 → ∃ δ, Polygon.HasEdgeTurn q (Polygon.rectangleFamilies a b c e i)
      (fun s => diskExtension u (Complex.exp (s * I))) (fun s => Ψ (Complex.exp (s * I)))
      (Polygon.rectangleTimes 0 (Real.tanh (π * h)) i)
      (Polygon.rectangleTimes 0 (Real.tanh (π * h)) (i + 1)) δ := fun i hi =>
    Polygon.exists_edgeTurn hq hfib hbij (hfam i) hΨ (hedge i hi)
  choose! δ hδ using hex
  have e0 : Polygon.rectangleTimes 0 (Real.tanh (π * h)) 2 = (Published5.fourthVertex h).arg :=
    (arg_fourthVertex hh).symm
  have e1 : Polygon.rectangleTimes 0 (Real.tanh (π * h)) 3 = π := by
    simp [Polygon.rectangleTimes]
  refine ⟨Θx, Θy, Θz, Θv, kx, ky, kz, kv, Ψ, δ, hΨ, hδ, ?_⟩
  have ea := (hδ 0 (by omega)).eq_of_isBoundaryAngle hfib ha hΨ (hle 0 (by omega)) hϑa
  have ee := (hδ 1 (by omega)).eq_of_isBoundaryAngle hfib he hΨ (hle 1 (by omega))
    (by rw [e0]; exact hϑe)
  have ec := (hδ 2 (by omega)).eq_of_isBoundaryAngle hfib hc hΨ (hle 2 (by omega))
    (by rw [e0, e1]; exact hϑc)
  have eb := (hδ 3 (by omega)).eq_of_isBoundaryAngle hfib hb hΨ (hle 3 (by omega))
    (by rw [e1]; exact hϑb)
  simp only [Nat.reduceAdd, e0, e1] at ea ee ec eb
  simp only [Polygon.rectangleTimes] at ea ee ec eb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polygon.rectangleAngles]
  push_cast
  rw [hμ, ea, ee, ec, eb]
  ring

end Index

section Classes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {x y z v : SymmetricProductSpace S d}

/-- **The published index of a class is one more than that of the proofs**, for families of curves
of which neighbouring ones cross. -/
theorem isRectangleIndex_iff {a b c e : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (he : IsCurveFamily e) (hab : Crosses a b)
    (hbc : Crosses b c) (hce : Crosses c e) (hae : Crosses a e)
    (φ : Published5.RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v) (μ : ℤ) :
    Published5.IsRectangleIndex (fun k => range (a k)) (fun k => range (b k))
        (fun k => range (c k)) (fun k => range (e k)) φ (μ + 1) ↔
      Polygon.IsRectangleClassIndex a b c e (rectangleClassEquiv _ _ _ _ x y z v φ) μ := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  constructor
  · rintro ⟨⟨⟨h, u⟩, hu⟩, rfl, H⟩
    obtain ⟨hh, hu₁⟩ := isWhitneyRectangle_iff.1 hu
    have := hasRectangleIndex_sub_one SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff
      (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) hh ha hb hc he hu₁ H
    rw [add_sub_cancel_right] at this
    exact Polygon.isRectangleClassIndex_rectangleClassAt (tanh_heights hh) hu₁ this
  · intro H
    obtain ⟨⟨⟨h, u⟩, hu⟩, rfl⟩ := Quotient.exists_rep φ
    obtain ⟨hh, hu₁⟩ := isWhitneyRectangle_iff.1 hu
    obtain ⟨ν, hν, -, -⟩ := Polygon.exists_rectangleIndex_family SymmetricProductSpace.contMDiff_mk
      SymmetricProductSpace.mk_eq_mk_iff
      (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) ha hb hc he hab hbc hce hae
      (tanh_heights hh) (ContinuousMap.HomotopicWith.refl u hu₁)
    obtain rfl := (Polygon.existsUnique_isRectangleClassIndex ha hb hc he hab hbc hce hae
      _).unique H
      (Polygon.isRectangleClassIndex_rectangleClassAt (tanh_heights hh) hu₁ hν)
    exact ⟨_, rfl, hasRectangleIndex_add_one hh ha hb hc he hν⟩

/-- **The published multiplicity at a point off the curves is the winding of the proofs.** -/
theorem isRectangleMultiplicity_iff {a b c e : Fin d → Set S} {p : S} (hpa : ∀ i, p ∉ a i)
    (hpb : ∀ i, p ∉ b i) (hpc : ∀ i, p ∉ c i) (hpe : ∀ i, p ∉ e i)
    (φ : Published5.RectangleClass (torus a) (torus b) (torus c) (torus e) x y z v) (n : ℤ) :
    Published5.IsRectangleMultiplicity p φ n ↔
      HasRectangleWinding p (rectangleClassEquiv _ _ _ _ x y z v φ) n := by
  have key : ∀ m, Published5.IsRectangleMultiplicity p φ m →
      HasRectangleWinding p (rectangleClassEquiv _ _ _ _ x y z v φ) m := by
    rintro m ⟨⟨⟨h, u⟩, hu⟩, rfl, H⟩
    obtain ⟨hh, hu₁⟩ := isWhitneyRectangle_iff.1 hu
    exact (hasRectangleWinding_rectangleClassAt_iff hpa hpb hpc hpe (tanh_heights hh) hu₁).2
      (hasDiscWinding_of_hasMultiplicity SymmetricProductSpace.isQuotientMap_mk
        SymmetricProductSpace.mk_eq_mk_iff H)
  refine ⟨key n, fun H => ?_⟩
  suffices hex : ∃ m, Published5.IsRectangleMultiplicity p φ m by
    obtain ⟨m, hm⟩ := hex
    rwa [(existsUnique_hasRectangleWinding hpa hpb hpc hpe _).unique H (key m hm)]
  obtain ⟨⟨⟨h, u⟩, hu⟩, rfl⟩ := Quotient.exists_rep φ
  obtain ⟨hh, hu₁⟩ := isWhitneyRectangle_iff.1 hu
  have hoff : ∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 →
      p ∉ SymmetricProductSpace.points (u ζ) := by
    intro ζ hζ
    obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := hu₁ ζ hζ
    rcases le_total 0 (ζ : ℂ).re with hr | hr
    · exact notMem_points_of_mem_torus hpa (h5 hr)
    · rcases le_total (ζ : ℂ).im 0 with hl | hl
      · exact notMem_points_of_mem_torus hpb (h6 hr hl)
      · rcases le_total (ζ : ℂ).im (Real.tanh (π * h)) with hm | hm
        · exact notMem_points_of_mem_torus hpc (h7 hr hl hm)
        · exact notMem_points_of_mem_torus hpe (h8 hr hm)
  obtain ⟨w, ⟨G⟩, m, hm⟩ := CLS.exists_homotopicRel_hasMultiplicity u hoff
  have hW : ∀ f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      (∀ ζ : closedBall (0 : ℂ) 1, ‖(ζ : ℂ)‖ = 1 → f ζ = u ζ) →
        BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) (torus a) (torus b) (torus c)
          (torus e) x y z v) f := fun f hf ζ hζ => by
    rw [hf ζ hζ]
    exact hu₁ ζ hζ
  refine ⟨m, ⟨(h, w), isWhitneyRectangle_iff.2 ⟨hh, hW w fun ζ hζ => (G.fst_eq_snd hζ).symm⟩⟩,
    Quotient.sound (Joined.symm ?_), hm⟩
  exact joined_of_family (.const _ h) G.toHomotopy.toContinuousMap (fun _ => hh)
    (fun s => hW _ fun ζ hζ => G.eq_fst s hζ) rfl rfl (fun ζ => G.apply_zero ζ)
    fun ζ => G.apply_one ζ

end Classes

/-! ### The moduli spaces -/

section Moduli

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {J : ℝ × ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
  {x y z v : SymmetricProductSpace D.Surface D.d}

/-- **The published moduli spaces of rectangles are those of the proofs**, for a smooth family of
nearly symmetric structures.  The second and the third family of curves may coincide. -/
theorem rectangleModuli_eq (hij : i ≠ j) (hlo : l ≠ o) (hio : i ≠ o)
    (hsmooth : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent)
      𝓘(ℝ, Fin D.d → ℂ).tangent ∞
      (fun a : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)))
      (rectangleDomain ×ˢ univ))
    (hns : ∀ p ∈ rectangleDomain,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => J p)
    (φ : Published5.RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v) :
    Published5.rectangleModuli 𝓘(ℝ, Fin D.d → ℂ) (fun h w => J (h, w)) φ =
      FloerAnalysis.rectangleModuli J (rectangleClassEquiv _ _ _ _ x y z v φ) := by
  ext ⟨h, u⟩
  constructor
  · rintro ⟨hu, rfl, hsm, heq⟩
    obtain ⟨hh, hu₁⟩ := isWhitneyRectangle_iff.1 hu
    exact ⟨hh, hu₁, Δ.isHolomorphicRectangle_of_fields hij hlo hio hh hu₁ hsmooth hns hsm heq, rfl⟩
  · rintro ⟨hh, hu, hf, hφ⟩
    refine ⟨isWhitneyRectangle_iff.2 ⟨hh, hu⟩,
      (rectangleClassEquiv _ _ _ _ x y z v).injective hφ,
      hf.smooth.mono fun w hw => ⟨ball_subset_closedBall hw,
        disjoint_left.1 (disjoint_ball_rectangleCorners h) hw⟩, hf.holomorphic⟩

end Moduli

end Links5
