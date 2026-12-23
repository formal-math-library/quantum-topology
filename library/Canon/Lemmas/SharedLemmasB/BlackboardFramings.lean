/-
The blackboard framing of a link in space, of a link in a thickened plane and of a tangle.
-/
import Canon.Lemmas.FurtherTheory.SphereLinkValue.ClosedTangles
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.FramedCurve
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Box
import Canon.Skein.VerticalFraming

/-!
# The blackboard framing in three models

The field of the blackboard framing is perpendicular to the plane of the drawing.  For curves with
a normal field in `ℝ³` this is `Knot.FramedLink.IsBlackboard`, for bands in a thickened surface it
is `Skein.FramedLink.IsVerticalFramingOf`, and for tangles, drawn in the plane `y = 0`, it is
`FramedTangleB.IsBlackboard`.  The three agree.

## Main results

* `SharedLemmasB.BlackboardFramings.isVerticalFramingOf_iff`: the vertically framed links of the
  thickened plane are the bands along the links of `ℝ³` with the blackboard framing.
* `SharedLemmasB.BlackboardFramings.isBlackboard_tangle_iff`: the closed components of a tangle have
  the blackboard framing exactly when their link in `ℝ³` has it.
-/

open scoped Manifold ContDiff
open Set Skein

namespace SharedLemmasB.BlackboardFramings

/-- The vertical band over a curve, seen in `ℝ³`. -/
theorem joinEuclidean_verticalBand (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (h : ℝ → ℝ) (r : ℝ)
    (p : ℝ × ℝ) : joinEuclidean (verticalBand γ h r p) =
      joinEuclidean (γ p.1, h p.1) + (r * p.2) • EuclideanSpace.single 2 1 := by
  ext j
  fin_cases j <;> simp [joinEuclidean, verticalBand]

/-- The image in `ℝ³` of the set swept out by bands of the thickened plane. -/
theorem image_bandSet {n : ℕ} (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) :
    joinEuclidean '' bandSet b = bandSet fun i p => joinEuclidean (b i p) := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩

/-- The points of a link run with period `1`. -/
theorem carrier_eq {n : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {h : Fin n → ℝ → ℝ}
    (hL : ∀ i t, joinEuclidean (γ i t, h i t) = L.toFun i (2 * Real.pi * t)) :
    joinEuclidean '' (⋃ i, range fun t => (γ i t, h i t)) = L.toLink.carrier := by
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨i, rfl⟩, t, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨i, 2 * Real.pi * t, (hL i t).symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, t, rfl⟩
    refine ⟨_, mem_iUnion.2 ⟨i, t / (2 * Real.pi), rfl⟩, (hL i _).trans ?_⟩
    exact congrArg (L.toFun i) (mul_div_cancel₀ t Real.two_pi_pos.ne')

/-- **Vertically framed links of the thickened plane.**  A framed link of `ℝ² × ℝ` is the link `K`
with its vertical framing exactly when `K` is a link `L` of `ℝ³` with the blackboard framing, and
the framed link is the union of the bands of some width along the field of `L`. -/
theorem isVerticalFramingOf_iff
    (N : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ))
    (K : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    N.IsVerticalFramingOf K ↔
      ∃ (n : ℕ) (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (r : ℝ), 0 < r ∧
        L.IsBlackboard ∧ IsBandFamily (𝓡 3) (L.bandOfWidth r) ∧
        joinEuclidean '' K = L.toLink.carrier ∧
        joinEuclidean '' (N : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = bandSet (L.bandOfWidth r) := by
  constructor
  · rintro ⟨n, γ, h, r, hr, hb, hN, rfl⟩
    have hb' : IsBandFamily (𝓡 3) fun i p => joinEuclidean (verticalBand (γ i) (h i) r p) :=
      hb.comp_of_leftInverse contMDiff_joinEuclidean contMDiff_splitEuclidean split_joinEuclidean
    let M := Knot.FramedLink.ofBands _ hb'
    have hM : ∀ i t, M.framing i t = r • EuclideanSpace.single 2 1 := fun i t => by
      rw [Knot.FramedLink.ofBands_framing]
      have h1 := (((isBandFamily_iff_fderiv.1 hb').1 i).differentiable (by simp)
        (t / (2 * Real.pi), 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) (t / (2 * Real.pi))).prodMk (hasDerivAt_id (0 : ℝ)))
      have h2 := (((hasDerivAt_id (0 : ℝ)).const_mul r).smul_const
        (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))).const_add
        (joinEuclidean (γ i (t / (2 * Real.pi)), h i (t / (2 * Real.pi))))
      have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun u =>
        joinEuclidean_verticalBand (γ i) (h i) r (t / (2 * Real.pi), u)))
      simpa using h3
    let L := Knot.FramedLink.withFraming M.toLink (fun _ _ => EuclideanSpace.single 2 1)
      (fun _ => contDiff_const) (fun _ _ => rfl) fun i t c hc => M.not_tangent i t (r * c) (by
        rw [hM, hc, smul_smul])
    have hLM : ∀ i t, joinEuclidean (γ i t, h i t) = L.toFun i (2 * Real.pi * t) := fun i t => by
      show _ = joinEuclidean (verticalBand (γ i) (h i) r (2 * Real.pi * t / (2 * Real.pi), 0))
      rw [mul_div_cancel_left₀ t Real.two_pi_pos.ne', joinEuclidean_verticalBand]
      simp
    have hband : L.bandOfWidth r = fun i p => joinEuclidean (verticalBand (γ i) (h i) r p) := by
      funext i p
      rw [joinEuclidean_verticalBand, hLM]
      rfl
    exact ⟨n, L, r, hr, fun _ _ => rfl, hband ▸ hb', carrier_eq L hLM, by
      rw [hN, hband, image_bandSet]⟩
  · rintro ⟨n, L, r, hr, hL, hb, hK, hN⟩
    let γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t =>
      !₂[L.toFun i (2 * Real.pi * t) 0, L.toFun i (2 * Real.pi * t) 1]
    let h : Fin n → ℝ → ℝ := fun i t => L.toFun i (2 * Real.pi * t) 2
    have hLM : ∀ i t, joinEuclidean (γ i t, h i t) = L.toFun i (2 * Real.pi * t) := fun i t =>
      joinEuclidean_split _
    have hband : L.bandOfWidth r = fun i p => joinEuclidean (verticalBand (γ i) (h i) r p) := by
      funext i p
      rw [joinEuclidean_verticalBand, hLM, Knot.FramedLink.bandOfWidth, hL]
    have hb' := hb.comp_of_leftInverse contMDiff_splitEuclidean contMDiff_joinEuclidean
      joinEuclidean_split
    refine ⟨n, γ, h, r, hr, ?_, injective_joinEuclidean.image_injective (hN.trans ?_),
      injective_joinEuclidean.image_injective (hK.trans (carrier_eq L hLM).symm)⟩
    · convert hb' using 3 with i p
      rw [hband, split_joinEuclidean]
    · rw [hband, image_bandSet]

/-- The box of a tangle turned so that the plane `y = 0` of its drawings becomes the horizontal
plane and the viewer looks down from above: `(x, y, z) ↦ (x, z, -y)`. -/
noncomputable def drawing : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1, p.2.2, -p.2.1]
      invFun := fun v => (v 0, -v 2, v 1)
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun r p => by
        ext i
        fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun v => by
        ext i
        fin_cases i <;> simp }

/-- The vector perpendicular to the drawings of tangles becomes the vertical unit vector. -/
theorem drawing_eq_iff (v : ℝ × ℝ × ℝ) :
    drawing v = EuclideanSpace.single 2 1 ↔ v = (0, -1, 0) := by
  have h : drawing (0, -1, 0) = EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp [drawing]
  rw [← h, drawing.injective.eq_iff]

/-- **Tangles and links.**  A framed tangle has the blackboard framing exactly when the field of its
arcs is perpendicular to the plane of the drawing and the link of its closed components, turned into
horizontal position, has the blackboard framing. -/
theorem isBlackboard_tangle_iff {a c : ℕ} (T : FramedTangleB a c) :
    T.IsBlackboard ↔ (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arcFrame i t = (0, -1, 0)) ∧
      (FurtherTheory.affineImage T.circleFramedLink drawing 0).IsBlackboard := by
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  refine ⟨fun h t => (drawing_eq_iff _).2 (h _), fun h t => ?_⟩
  have h1 := (drawing_eq_iff _).1 (h (2 * Real.pi * t))
  rwa [FramedTangleB.circleFramedLink_framing, mul_div_cancel_left₀ t Real.two_pi_pos.ne'] at h1

end SharedLemmasB.BlackboardFramings
