/-
Holomorphic curves that are explicit over the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeAngle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetsAtEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales

/-!
# Curves over the rays of the handles

Behind the edges of the strip the holomorphic curves in a plug go on along the rays of the handles.
There they are all the same. We say what is explicit there, in terms of the field of the plug and of
the scale only, so that two curves can be exchanged near the rays.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.IsRayCurve`: the curves.
* `SeibergWitten.HeegaardPlug.AlignedField.HasRaySheets`: sheets that end at the rays.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.HasRaySheets.isRayCurve`: **a curve with such sheets** is
  explicit over the rays.
-/

open Complex Manifold Metric SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ}

/-- At the point `r` of the ray of the handle `j` the value `b` of a function on the strip is the
normal field `L`, and `L'` is the value of the linearised equation. The section `σ` vanishes there,
and `v` is the direction of the field. -/
def AlignedField.IsRayLift (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g) (r : ℝ)
    (σ : ℝ → M → ℍ[ℝ]) (v : ℝ → M → Fin 3 → ℝ) (t : ℝ) (b : ℂ) (L L' : ℍ[ℝ]) : Prop :=
  let p := spacePoint (r, 0)
  let x : ℝ × M := (t, N.handle j p)
  ∀ h h' : ℍ[ℝ],
    tangentVector N.frame x h = ((0, mfderiv (𝓡 3) (𝓡 3) (N.handle j) p
      (spacePoint ((μ⁻¹ * b.re : ℝ) * I, μ⁻¹ * zeroSign j * b.im))) :
        ℝ × EuclideanSpace ℝ (Fin 3)) →
    tangentVector N.frame x h' = ((0, mfderiv (𝓡 3) (𝓡 3) (N.handle j) p
      (spacePoint (((-zeroSign j * (1 - 2 * ε) / μ : ℝ) : ℂ), 0))) :
        ℝ × EuclideanSpace ℝ (Fin 3)) →
    L = pathDeriv N.frame σ x.1 x.2 h ∧ h' * L' = -(imQ (v x.1 x.2) * L)

/-- **Over the rays of the handles the curve `X` is explicit**: the points `r` of the ray of the
handle `edgeHandle i e` have the places `edgePlaces (N.rayPlace s r) i e` of the component `i` of
the wide strip. The other points of the curve are not near the zeros. -/
structure AlignedField.IsRayCurve (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)
    (Z : StripSize g) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : M) → TangentSpace (𝓡 3) y) (X : WideCurve M g) : Prop where
  -- functions are complex linear
  potential_smul {x : ℝ} (hx : x ∈ Icc 0 1) (t : ℝ) (b : EuclideanSpace ℂ (Fin g)) :
    X.S (x, t) (I • b) = I • X.S (x, t) b
  lift_smul {t : ℝ} {y : M} (h0 : X.σ t y = 0) {i : Fin g}
    (h : X.π (t, y) ∈ stripPart Z.r X.Z Z.q' i) (b : EuclideanSpace ℂ (Fin g)) :
    X.L (t, y) (I • b) = -(X.L (t, y) b * imQ (direction he u y)) ∧
      X.L' (t, y) (I • b) = -(X.L' (t, y) b * imQ (direction he u y))
  -- the walls
  wall_le {i : Fin g} {x : ℝ} (hx : x ∈ Ioo (Z.p₁ i false) (Z.p₁ i true)) (t : ℝ) :
    |X.m i (x, t)| ≤ Z.exchange / (8 * Z.r) ∧ |X.c i (x, t)| ≤ Z.exchange / (8 * Z.r)
  wall_eq (i : Fin g) (e : Bool) {x : ℝ}
    (hx : x ≤ N.rayPlace s (s.right + s.room) (edgeHandle i e)) (t : ℝ) :
    let k := (1 - 2 * ε) / μ
    let r := max (s.strip - 4 * (1 - 2 * ε))
      (s.right + k * (x - N.rayPlace s s.right (edgeHandle i e)))
    let x' := if e then 1 - x else x
    X.m i (x', t) = -zeroSign (edgeHandle i e) * (k * H.rate r) ∧ X.c i (x', t) = 0
  -- the points of the curve
  cases {t : ℝ} {y : M} (h0 : X.σ t y = 0) {i : Fin g} (h : X.π (t, y) ∈ stripPart Z.r ∅ Z.q' i)
    (hi : ∃ b, X.L (t, y) (.single i b) ≠ 0 ∨ X.L' (t, y) (.single i b) ≠ 0) :
    (∃ e, ∃ r ∈ Ioo (s.strip - 4 * (1 - 2 * ε)) (s.right + s.room),
      N.handle (edgeHandle i e) (spacePoint (r, 0)) = y) ∨
    (∀ j, y ∉ N.handle j '' ball 0 (s.right + s.room)) ∧ (X.π (t, y)).re ∈
      Icc (edgePlaces (N.rayPlace s (s.right + 3 / 4 * s.room)) i false)
        (edgePlaces (N.rayPlace s (s.right + 3 / 4 * s.room)) i true)
  ray (i : Fin g) (e : Bool) {r : ℝ} (hr : r ∈ Ioo (s.strip - 4 * (1 - 2 * ε)) (s.right + s.room))
    (t : ℝ) : let j := edgeHandle i e
    let y := N.handle j (spacePoint (r, 0))
    X.σ t y = 0 ∧ X.π (t, y) = ⟨edgePlaces (N.rayPlace s r) i e, t / (1 - 2 * ε)⟩ ∧
      ∀ b : EuclideanSpace ℂ (Fin g),
        N.IsRayLift j r X.σ X.v t (b i) (X.L (t, y) b) (X.L' (t, y) b)

/-- Near the ends of the wide strip the sheets `X` are the rays of the handles. The section `σ`
vanishes on them. Off the rays the sheets are not near the zeros. -/
structure AlignedField.HasRaySheets (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)
    (ℓ : ℝ) (σ : ℝ → M → ℍ[ℝ]) (v : ℝ → M → Fin 3 → ℝ) (X : EdgeSheets M g) : Prop where
  ray (i : Fin g) (e : Bool) {r : ℝ} (hr : r ∈ Ioo (s.strip - 4 * (1 - 2 * ε)) (s.right + s.room))
    (t : ℝ) : let j := edgeHandle i e
    let z : ℂ := ⟨edgePlaces (N.rayPlace s r) i e, t / (1 - 2 * ε)⟩
    let y := N.handle j (spacePoint (r, 0))
    z ∈ sheetPart (4 * μ) ℓ (edgePlaces (N.rayPlace s s.strip)) i e ∧ X.point i e z = (t, y) ∧
      σ t y = 0 ∧ ∀ b, N.IsRayLift j r σ v t b (X.field i e z b) (X.value i e z b)
  cases (i : Fin g) (e : Bool) {z : ℂ}
    (hz : z ∈ sheetPart (4 * μ) ℓ (edgePlaces (N.rayPlace s s.strip)) i e) (hz1 : z.re ∉ Ioo 0 1) :
    (∃ r ∈ Ioo (s.strip - 4 * (1 - 2 * ε)) (s.right + s.room),
      N.handle (edgeHandle i e) (spacePoint (r, 0)) = (X.point i e z).2) ∨
    (∀ j, (X.point i e z).2 ∉ N.handle j '' ball 0 (s.right + s.room)) ∧ z.re ∈
      Icc (edgePlaces (N.rayPlace s (s.right + 3 / 4 * s.room)) i false)
        (edgePlaces (N.rayPlace s (s.right + 3 / 4 * s.room)) i true)

/-- Off the balls about the zeros the exchange has not begun. -/
theorem AlignedField.exchangeAngle_eq (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)
    {y : M} (hy : ∀ j, y ∉ N.handle j '' ball 0 (s.right + s.room)) :
    N.exchangeAngle s y = Real.pi / 2 := by
  by_cases h : ∃ j, y ∈ (N.handle j).target
  · obtain ⟨j, h⟩ := h
    have h1 := (N.handle j).right_inv h
    have h2 := (N.isScaled j).source_eq ▸ (N.handle j).map_target h
    have h3 : s.exchangeBox ((N.handle j).symm y) = 0 := image_eq_zero_of_notMem_tsupport
      fun h3 => hy j ⟨_, s.tsupport_exchangeBox_subset h3, h1⟩
    rw [← h1, N.exchangeAngle_handle s j h2, h3, sub_zero, mul_one]
  · push Not at h
    rw [exchangeAngle, N.coreFunction_eq_zero h, sub_zero, mul_one]

variable {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {X : WideCurve M g} {ℓ : ℝ} {X₁ : EdgeSheets M g}
  {π₀ : ℝ × M → ℂ} {L₀ L₀' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}

/-- **A curve with sheets that end at the rays** is explicit over the rays, if the pages are not
near the zeros. -/
theorem AlignedField.HasRaySheets.isRayCurve (h : N.HasRaySheets s ℓ X.σ X.v X₁)
    (hj : X₁.IsJoined (4 * μ) ℓ (edgePlaces (N.rayPlace s s.strip)) π₀ L₀ L₀' X.π X.L X.L')
    (hp : ∀ i, edgePlaces (N.rayPlace s (s.right + 3 / 4 * s.room)) i false ≤ 0 ∧
      1 ≤ edgePlaces (N.rayPlace s (s.right + 3 / 4 * s.room)) i true)
    (h0 : ∀ t y, X.σ t y = 0 → (π₀ (t, y)).re ∈ Ioo 0 1 →
      ∀ j, y ∉ N.handle j '' ball 0 (s.right + s.room))
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t, ∀ b : EuclideanSpace ℂ (Fin g),
      X.S (x, t) (I • b) = I • X.S (x, t) b)
    (h2 : ∀ t y i, X.σ t y = 0 → X.π (t, y) ∈ stripPart Z.r X.Z Z.q' i →
      ∀ b : EuclideanSpace ℂ (Fin g),
        X.L (t, y) (I • b) = -(X.L (t, y) b * imQ (direction he u y)) ∧
          X.L' (t, y) (I • b) = -(X.L' (t, y) b * imQ (direction he u y)))
    (h3 : ∀ i, ∀ x ∈ Ioo (Z.p₁ i false) (Z.p₁ i true), ∀ t,
      |X.m i (x, t)| ≤ Z.exchange / (8 * Z.r) ∧ |X.c i (x, t)| ≤ Z.exchange / (8 * Z.r))
    (h4 : ∀ i e, ∀ x ≤ N.rayPlace s (s.right + s.room) (edgeHandle i e), ∀ t,
      let k := (1 - 2 * ε) / μ
      let r := max (s.strip - 4 * (1 - 2 * ε))
        (s.right + k * (x - N.rayPlace s s.right (edgeHandle i e)))
      let x' := if e then 1 - x else x
      X.m i (x', t) = -zeroSign (edgeHandle i e) * (k * H.rate r) ∧ X.c i (x', t) = 0) :
    N.IsRayCurve s Z he u X where
  potential_smul hx := h1 _ hx
  lift_smul h0 _ hi := h2 _ _ _ h0 hi
  wall_le hx := h3 _ _ hx
  wall_eq i e _ hx := h4 i e _ hx
  cases {t y} hσ i hi hL := by
    obtain h5 | ⟨i', e', z, hz, hz1, h5⟩ | ⟨-, -, h5, h6⟩ := hj.cases (t, y)
    · rw [(hj.page _ h5).1]
      exact .inr ⟨h0 t y hσ h5, (hp i).1.trans h5.1.le, h5.2.le.trans (hp i).2⟩
    · obtain ⟨h6, h7⟩ := hj.sheet i' e' z hz
      rw [h5] at h6 h7
      obtain rfl : i' = i := by
        by_contra hne
        obtain ⟨b, hb⟩ := hL
        have h8 : EuclideanSpace.single i b i' = 0 := by simp [hne]
        rw [(h7 _).1, (h7 _).2, h8, map_zero, map_zero] at hb
        exact hb.elim (· rfl) (· rfl)
      have h8 := h.cases i' e' hz hz1
      rw [h5] at h8
      rw [h6]
      exact h8.imp (fun h => ⟨e', h⟩) id
    · obtain ⟨b, hb⟩ := hL
      rw [h5, h6] at hb
      exact (hb.elim (· rfl) (· rfl)).elim
  ray i e r hr t := by
    obtain ⟨h5, h6, h7, h8⟩ := h.ray i e hr t
    obtain ⟨h9, h10⟩ := hj.sheet i e _ h5
    rw [h6] at h9 h10
    refine ⟨h7, h9, fun b => ?_⟩
    rw [(h10 b).1, (h10 b).2]
    exact h8 (b i)

end SeibergWitten.HeegaardPlug
