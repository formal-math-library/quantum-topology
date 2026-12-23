/-
A band turning about its own centre line inside a chart: the one-strand lemma.
-/
import Canon.Lemmas.Skein.FramingTurns
import Canon.Lemmas.Skein.OpensRestrict

/-!
# A band turning about its centre line inside a chart

Let `c` be a chart of an oriented 3-manifold `M`, defined on an open subset `Z` of `ℝ³`: smooth,
injective and orientation-preserving there.  Let a band of a framed link `L` run through the
chart as a strip with straight cross-sections: in the parameter `t` of the band, its points are
`c (Y t, P t + s • n t)`, `|s| ≤ 1`, where the first chart coordinate `Y t` increases with `t`,
`P t` is the centre of the cross-section and `n t ≠ 0` its half-width vector
(`Skein.StripTurn.graphStrip`).  If `L'` differs from `L` only in that the half-width vectors are
turned about the centre line by angles `θ t` going from `0` to `2πk`
(`Skein.StripTurn.planeRot`, the rotation of `Surface.axisTwist`: by the right-hand rule about the
first axis), then `[L'] = (-A³)^k [L]` in the Kauffman bracket skein module.

The links have to agree outside the image of a tube about the strip, the image of the standard
ball under `Skein.StripTurn.tubeChart`, whose cross-section at `t` is the square with centre
`P t` and the sides `24 |n t|` parallel and orthogonal to `n t`.

## Main definitions and results

* `Skein.exists_isOrientedBall_of_contMDiffOn`: a map which is smooth, orientation-preserving
  near the standard ball and injective on it agrees there with an oriented coordinate ball.
* `Skein.StripTurn.graphStrip`, `Skein.StripTurn.planeRot`, `Skein.StripTurn.tubeChart`.
* `Skein.SkeinModule.mk_eq_zpow_smul_of_tube_turn`: the one-strand lemma.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A map of `ℝ³` into an oriented manifold which is smooth and orientation-preserving on an open
set containing the standard ball, and injective on the standard ball, agrees on the standard
ball with an oriented coordinate ball. -/
theorem exists_isOrientedBall_of_contMDiffOn (o : Manifold.Orientation I M)
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hBW : standardBall ⊆ W)
    {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ W)
    (hψo : ∀ p ∈ W, (Manifold.Orientation.euclidean 3).PreservesAt o ψ p)
    (hψi : InjOn ψ standardBall) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧ ∀ x ∈ standardBall, φ x = ψ x := by
  obtain ⟨δ, hδ, hδW⟩ := exists_centredCube_subset hW hBW
  have hmem : ∀ x, ballCompress δ x ∈ W := fun x =>
    hδW fun k => (abs_ballCompress_lt hδ x k).le
  have hcs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (ballCompress δ) := (contDiff_ballCompress δ).contMDiff
  refine ⟨fun x => ψ (ballCompress δ x), ⟨hψ.comp_contMDiff hcs hmem, fun x => ?_,
    fun x hx y hy hxy => ?_⟩, fun x hx => ?_⟩
  · exact (hψo _ (hmem x)).comp (preserves_ballCompress hδ x)
      ((hψ.contMDiffAt (hW.mem_nhds (hmem x))).mdifferentiableAt (by simp))
      (hcs.mdifferentiableAt (by simp))
  · simp only [ballCompress_of_mem_standardBall hδ hx, ballCompress_of_mem_standardBall hδ hy]
      at hxy
    exact hψi hx hy hxy
  · simp only [ballCompress_of_mem_standardBall hδ hx]

/-- The determinant of the derivative of a map of `ℝ³` in terms of its partial derivatives. -/
theorem basisFun_det_fderiv_eq {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x)
    (D : Matrix (Fin 3) (Fin 3) ℝ)
    (hD : ∀ i j, HasDerivAt (fun r : ℝ => f (x + r • EuclideanSpace.single j (1 : ℝ)) i)
      (D i j) 0) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) = D.det := by
  have key : ∀ i j, fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) i = D i j := by
    intro i j
    have hline : HasDerivAt (fun r : ℝ => x + r • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
    have hf' : HasFDerivAt f (fderiv ℝ f x)
        (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
      simpa using hf.hasFDerivAt
    have h1 := hf'.comp_hasDerivAt 0 hline
    have h2 := (EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h1
    exact h2.unique (hD i j)
  rw [Module.Basis.det_apply]
  congr 1
  ext i j
  rw [Module.Basis.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  exact key i j

namespace StripTurn

/-! ### Strips with straight cross-sections and their tubes -/

/-- The strip of `ℝ³` with straight cross-sections: at the parameter `t` the cross-section lies in
the plane of first coordinate `Y t` and is the segment with centre `P t` and half-width vector
`n t`. -/
def graphStrip (Y : ℝ → ℝ) (P n : ℝ → ℝ × ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Y q.1, (P q.1).1 + q.2 * (n q.1).1, (P q.1).2 + q.2 * (n q.1).2]

/-- The rotation of the plane by the angle `θ`, from the first axis towards the second: the
rotation which `Surface.axisTwist` applies to the last two coordinates of `ℝ³`. -/
def planeRot (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * v.1 - Real.sin θ * v.2, Real.sin θ * v.1 + Real.cos θ * v.2)

/-- The coordinates of a tube about the strip `graphStrip Y P n`: the plane of first coordinate
`t` goes to the plane of first coordinate `Y t`, by the similarity taking the origin to `P t` and
the vector `(1/4, 0)` to `n t`. -/
def tubeChart (Y : ℝ → ℝ) (P n : ℝ → ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[Y (p 0), (P (p 0)).1 + 4 * (p 1 * (n (p 0)).1 - p 2 * (n (p 0)).2),
    (P (p 0)).2 + 4 * (p 1 * (n (p 0)).2 + p 2 * (n (p 0)).1)]

variable {Y : ℝ → ℝ} {P n : ℝ → ℝ × ℝ}

/-- The tube chart carries the flat strip to the strip. -/
theorem tubeChart_flatStrip (Y : ℝ → ℝ) (P n : ℝ → ℝ × ℝ) (q : ℝ × ℝ) :
    tubeChart Y P n (flatStrip q) = graphStrip Y P n q := by
  ext i
  fin_cases i <;> simp [tubeChart, graphStrip, flatStrip] <;> ring

/-- The tube chart carries a strip turning about the first axis to the strip with the half-width
vectors turned by the same angles. -/
theorem tubeChart_angleStrip (Y : ℝ → ℝ) (P n : ℝ → ℝ × ℝ) (θ : ℝ → ℝ) (q : ℝ × ℝ) :
    tubeChart Y P n (StripSurgery.angleStrip θ q) =
      graphStrip Y P (fun t => planeRot (θ t) (n t)) q := by
  ext i
  fin_cases i <;> simp [tubeChart, graphStrip, StripSurgery.angleStrip, planeRot] <;> ring

/-- The tube chart is injective on the points whose first coordinate lies in a set on which `Y`
is injective and the half-width vectors do not vanish. -/
theorem injOn_tubeChart {J : Set ℝ} (hY : InjOn Y J) (hn : ∀ t ∈ J, n t ≠ 0) :
    InjOn (tubeChart Y P n) {p | p 0 ∈ J} := by
  intro p hp q hq h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [tubeChart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  have e0 : p 0 = q 0 := hY hp hq h0
  rw [← e0] at h1 h2
  have hnn : 0 < (n (p 0)).1 ^ 2 + (n (p 0)).2 ^ 2 := by
    have h3 := hn _ hp
    rcases eq_or_ne (n (p 0)).1 0 with h4 | h4
    · have h5 : (n (p 0)).2 ≠ 0 := fun h5 => h3 (Prod.ext h4 h5)
      positivity
    · positivity
  have e1 : p 1 = q 1 := by
    have h3 : ((n (p 0)).1 ^ 2 + (n (p 0)).2 ^ 2) * (p 1 - q 1) = 0 := by
      linear_combination ((n (p 0)).1 / 4) * h1 + ((n (p 0)).2 / 4) * h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hnn.ne'
    · linarith
  have e2 : p 2 = q 2 := by
    have h3 : ((n (p 0)).1 ^ 2 + (n (p 0)).2 ^ 2) * (p 2 - q 2) = 0 := by
      linear_combination ((n (p 0)).1 / 4) * h2 - ((n (p 0)).2 / 4) * h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hnn.ne'
    · linarith
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2

/-- The tube chart is smooth where `Y`, `P` and `n` are. -/
theorem contDiffOn_tubeChart {J : Set ℝ} (hY : ContDiffOn ℝ ∞ Y J) (hP : ContDiffOn ℝ ∞ P J)
    (hn : ContDiffOn ℝ ∞ n J) : ContDiffOn ℝ ∞ (tubeChart Y P n) {p | p 0 ∈ J} := by
  have hmaps : MapsTo (fun p : EuclideanSpace ℝ (Fin 3) => p 0) {p | p 0 ∈ J} J := fun p hp => hp
  have hk : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p k) {p | p 0 ∈ J} :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
  have hY0 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => Y (p 0)) {p | p 0 ∈ J} :=
    hY.comp (hk 0) hmaps
  have hP0 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => P (p 0)) {p | p 0 ∈ J} :=
    hP.comp (hk 0) hmaps
  have hn0 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => n (p 0)) {p | p 0 ∈ J} :=
    hn.comp (hk 0) hmaps
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · simpa [tubeChart] using hY0
  · simpa [tubeChart] using hP0.fst.add (contDiffOn_const.mul
      (((hk 1).mul hn0.fst).sub ((hk 2).mul hn0.snd)))
  · simpa [tubeChart] using hP0.snd.add (contDiffOn_const.mul
      (((hk 1).mul hn0.snd).add ((hk 2).mul hn0.fst)))

/-- An affine function of the line and its derivative. -/
theorem hasDerivAt_affine (α β : ℝ) : HasDerivAt (fun r : ℝ => α + β * r) β 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul β).const_add α

/-- The determinant of the derivative of the tube chart. -/
theorem det_fderiv_tubeChart {J : Set ℝ} (hJ : IsOpen J) (hY : ContDiffOn ℝ ∞ Y J)
    (hP : ContDiffOn ℝ ∞ P J) (hn : ContDiffOn ℝ ∞ n J) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 ∈ J) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => fderiv ℝ (tubeChart Y P n) p (EuclideanSpace.single j (1 : ℝ))) =
      16 * deriv Y (p 0) * ((n (p 0)).1 ^ 2 + (n (p 0)).2 ^ 2) := by
  have hJp : J ∈ nhds (p 0) := hJ.mem_nhds hp
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 0 ∈ J} :=
    hJ.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hf : DifferentiableAt ℝ (tubeChart Y P n) p :=
    ((contDiffOn_tubeChart hY hP hn).contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
  have hYd : HasDerivAt Y (deriv Y (p 0)) (p 0 + 0) := by
    rw [add_zero]
    exact ((hY.contDiffAt hJp).differentiableAt (by simp)).hasDerivAt
  have hPd : DifferentiableAt ℝ P (p 0) := (hP.contDiffAt hJp).differentiableAt (by simp)
  have hnd : DifferentiableAt ℝ n (p 0) := (hn.contDiffAt hJp).differentiableAt (by simp)
  set F₁ : ℝ → ℝ := fun t => (P t).1 + 4 * (p 1 * (n t).1 - p 2 * (n t).2) with hF₁
  set F₂ : ℝ → ℝ := fun t => (P t).2 + 4 * (p 1 * (n t).2 + p 2 * (n t).1) with hF₂
  have hF₁d : HasDerivAt F₁ (deriv F₁ (p 0)) (p 0 + 0) := by
    rw [add_zero]
    exact (hPd.fst.add (((hnd.fst.const_mul _).sub (hnd.snd.const_mul _)).const_mul _)).hasDerivAt
  have hF₂d : HasDerivAt F₂ (deriv F₂ (p 0)) (p 0 + 0) := by
    rw [add_zero]
    exact (hPd.snd.add (((hnd.snd.const_mul _).add (hnd.fst.const_mul _)).const_mul _)).hasDerivAt
  rw [basisFun_det_fderiv_eq hf
    !![deriv Y (p 0), 0, 0; deriv F₁ (p 0), 4 * (n (p 0)).1, -(4 * (n (p 0)).2);
      deriv F₂ (p 0), 4 * (n (p 0)).2, 4 * (n (p 0)).1]]
  · rw [Matrix.det_fin_three]
    simp
    ring
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa [tubeChart] using hYd.comp_const_add (p 0) 0
    · simpa [tubeChart] using hasDerivAt_const (0 : ℝ) (Y (p 0))
    · simpa [tubeChart] using hasDerivAt_const (0 : ℝ) (Y (p 0))
    · simpa [tubeChart, hF₁] using hF₁d.comp_const_add (p 0) 0
    · have h := hasDerivAt_affine ((P (p 0)).1 + 4 * (p 1 * (n (p 0)).1 - p 2 * (n (p 0)).2))
        (4 * (n (p 0)).1)
      have e : (fun r : ℝ => tubeChart Y P n (p + r • EuclideanSpace.single 1 (1 : ℝ)) 1) =
          fun r => (P (p 0)).1 + 4 * (p 1 * (n (p 0)).1 - p 2 * (n (p 0)).2) +
            4 * (n (p 0)).1 * r := by
        funext r
        simp [tubeChart]
        ring
      simpa [e] using h
    · have h := hasDerivAt_affine ((P (p 0)).1 + 4 * (p 1 * (n (p 0)).1 - p 2 * (n (p 0)).2))
        (-(4 * (n (p 0)).2))
      have e : (fun r : ℝ => tubeChart Y P n (p + r • EuclideanSpace.single 2 (1 : ℝ)) 1) =
          fun r => (P (p 0)).1 + 4 * (p 1 * (n (p 0)).1 - p 2 * (n (p 0)).2) +
            -(4 * (n (p 0)).2) * r := by
        funext r
        simp [tubeChart]
        ring
      simpa [e] using h
    · simpa [tubeChart, hF₂] using hF₂d.comp_const_add (p 0) 0
    · have h := hasDerivAt_affine ((P (p 0)).2 + 4 * (p 1 * (n (p 0)).2 + p 2 * (n (p 0)).1))
        (4 * (n (p 0)).2)
      have e : (fun r : ℝ => tubeChart Y P n (p + r • EuclideanSpace.single 1 (1 : ℝ)) 2) =
          fun r => (P (p 0)).2 + 4 * (p 1 * (n (p 0)).2 + p 2 * (n (p 0)).1) +
            4 * (n (p 0)).2 * r := by
        funext r
        simp [tubeChart]
        ring
      simpa [e] using h
    · have h := hasDerivAt_affine ((P (p 0)).2 + 4 * (p 1 * (n (p 0)).2 + p 2 * (n (p 0)).1))
        (4 * (n (p 0)).1)
      have e : (fun r : ℝ => tubeChart Y P n (p + r • EuclideanSpace.single 2 (1 : ℝ)) 2) =
          fun r => (P (p 0)).2 + 4 * (p 1 * (n (p 0)).2 + p 2 * (n (p 0)).1) +
            4 * (n (p 0)).1 * r := by
        funext r
        simp [tubeChart]
        ring
      simpa [e] using h

/-- A smooth function near `[-3, 3]` which is constant on `[-3, -2]` and on `[2, 3]` agrees on
`[-3, 3]` with a smooth function of the line which is constant on `(-∞, -2]` and on `[2, ∞)`. -/
theorem exists_contDiff_of_const_ends {J : Set ℝ} (hJ : IsOpen J) (hJ3 : Icc (-3 : ℝ) 3 ⊆ J)
    {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ J) {a₀ a₁ : ℝ} (h0 : ∀ t ∈ Icc (-3 : ℝ) (-2), θ t = a₀)
    (h1 : ∀ t ∈ Icc (2 : ℝ) 3, θ t = a₁) :
    ∃ θ' : ℝ → ℝ, ContDiff ℝ ∞ θ' ∧ (∀ t, t ≤ -2 → θ' t = a₀) ∧ (∀ t, 2 ≤ t → θ' t = a₁) ∧
      ∀ t ∈ Icc (-3 : ℝ) 3, θ' t = θ t := by
  classical
  set θ' : ℝ → ℝ := fun t => if t ≤ -(5 / 2) then a₀ else if 5 / 2 ≤ t then a₁ else θ t with hθ'
  have hlow : ∀ t, t ≤ -2 → θ' t = a₀ := by
    intro t ht
    simp only [hθ']
    split_ifs with h2 h3
    · rfl
    · linarith
    · exact h0 t ⟨by linarith, ht⟩
  have hhigh : ∀ t, 2 ≤ t → θ' t = a₁ := by
    intro t ht
    simp only [hθ']
    split_ifs with h2 h3
    · linarith
    · rfl
    · exact h1 t ⟨ht, by linarith⟩
  have hmid : ∀ t, -(5 / 2) < t → t < 5 / 2 → θ' t = θ t := by
    intro t ht1 ht2
    simp only [hθ']
    rw [if_neg (by linarith), if_neg (by linarith)]
  refine ⟨θ', ?_, hlow, hhigh, fun t ht => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    rcases lt_or_ge t (-2) with ht | ht
    · have hev : θ' =ᶠ[nhds t] fun _ => a₀ := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        exact hlow s (le_of_lt hs)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · rcases lt_or_ge 2 t with ht2 | ht2
      · have hev : θ' =ᶠ[nhds t] fun _ => a₁ := by
          filter_upwards [Ioi_mem_nhds ht2] with s hs
          exact hhigh s (le_of_lt hs)
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hev : θ' =ᶠ[nhds t] θ := by
          filter_upwards [Ioo_mem_nhds (show -(5 / 2 : ℝ) < t by linarith)
            (show t < 5 / 2 by linarith)] with s hs
          exact hmid s hs.1 hs.2
        have htJ : t ∈ J := hJ3 ⟨by linarith, by linarith⟩
        exact (hθ.contDiffAt (hJ.mem_nhds htJ)).congr_of_eventuallyEq hev
  · rcases le_or_gt t (-2) with h2 | h2
    · rw [hlow t h2, h0 t ⟨ht.1, h2⟩]
    · rcases le_or_gt 2 t with h3 | h3
      · rw [hhigh t h3, h1 t ⟨h3, ht.2⟩]
      · exact hmid t (by linarith) (by linarith)

variable {o : Manifold.Orientation I M} {Z : Set (EuclideanSpace ℝ (Fin 3))}
  {c : EuclideanSpace ℝ (Fin 3) → M} {J : Set ℝ}

/-- **The tube about a strip as a coordinate ball.**  Let `c` be a chart of the oriented manifold
`M` on the open set `Z` of `ℝ³`, and let the tube about the strip `graphStrip Y P n`, the image of
the standard ball under the tube chart, lie in `Z`; `Y` increases and the half-width vectors do
not vanish.  Then the tube chart followed by `c` agrees on the standard ball with an oriented
coordinate ball of `M`. -/
theorem exists_isOrientedBall_tube (o : Manifold.Orientation I M) (hZ : IsOpen Z)
    (hc : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ c Z)
    (hco : ∀ p ∈ Z, (Manifold.Orientation.euclidean 3).PreservesAt o c p) (hci : InjOn c Z)
    (hJ : IsOpen J) (hJ3 : Icc (-3 : ℝ) 3 ⊆ J) (hY : ContDiffOn ℝ ∞ Y J)
    (hP : ContDiffOn ℝ ∞ P J) (hn : ContDiffOn ℝ ∞ n J) (hY' : ∀ t ∈ J, 0 < deriv Y t)
    (hn0 : ∀ t ∈ J, n t ≠ 0) (htube : tubeChart Y P n '' standardBall ⊆ Z) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
      ∀ x ∈ standardBall, φ x = c (tubeChart Y P n x) := by
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 0 ∈ J} :=
    hJ.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hT := contDiffOn_tubeChart hY hP hn
  have hB0 : ∀ x ∈ standardBall, x 0 ∈ Icc (-3 : ℝ) 3 := fun x hx => abs_le.1 (hx 0)
  refine exists_isOrientedBall_of_contMDiffOn o
    (W := {q | q 0 ∈ J} ∩ tubeChart Y P n ⁻¹' Z) (hT.continuousOn.isOpen_inter_preimage hopen hZ)
    (fun x hx => ⟨hJ3 (hB0 x hx), htube ⟨x, hx, rfl⟩⟩)
    (hc.comp (hT.contMDiffOn.mono inter_subset_left) fun p hp => hp.2) (fun p hp => ?_) ?_
  · have hTd : DifferentiableAt ℝ (tubeChart Y P n) p :=
      (hT.contDiffAt (hopen.mem_nhds hp.1)).differentiableAt (by simp)
    refine (hco _ hp.2).comp ?_ ((hc.contMDiffAt (hZ.mem_nhds hp.2)).mdifferentiableAt (by simp))
      hTd.mdifferentiableAt
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos,
      det_fderiv_tubeChart hJ hY hP hn hp.1]
    have h1 := hY' _ hp.1
    have h2 : 0 < (n (p 0)).1 ^ 2 + (n (p 0)).2 ^ 2 := by
      have h3 := hn0 _ hp.1
      rcases eq_or_ne (n (p 0)).1 0 with h4 | h4
      · have h5 : (n (p 0)).2 ≠ 0 := fun h5 => h3 (Prod.ext h4 h5)
        positivity
      · positivity
    positivity
  · have hmono : StrictMonoOn Y (Icc (-3 : ℝ) 3) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (hY.continuousOn.mono hJ3)
        fun t ht => hY' t (hJ3 (interior_subset ht))
    have hTi : InjOn (tubeChart Y P n) standardBall :=
      (injOn_tubeChart hmono.injOn fun t ht => hn0 t (hJ3 ht)).mono hB0
    exact hci.comp hTi fun x hx => htube ⟨x, hx, rfl⟩

end StripTurn

open StripSurgery StripTurn in
/-- **The one-strand lemma.**  Let `c` be a chart of the oriented 3-manifold `M` on the open set
`Z` of `ℝ³`: smooth, injective, orientation-preserving.  Let a band of the framed link `L` run
through the chart as the strip `graphStrip Y P n`, in its own parameter (`hwin`), where the first
chart coordinate `Y` increases along the band and the half-width vectors `n t` do not vanish, and
let `L` meet the image of the tube about the strip in the strip only.  Let the framed link `L'`
coincide with `L` outside the image of the tube and meet it in the strip with the same centre
line whose half-width vectors are those of `L` turned by the angles `θ t`, where `θ` vanishes for
`t ≤ -2` and is `2πk` for `2 ≤ t`; the angles turn by the right-hand rule about the first chart
axis.  Then `[L'] = (-A³)^k [L]` in the Kauffman bracket skein module. -/
theorem SkeinModule.mk_eq_zpow_smul_of_tube_turn [T2Space M] (o : Manifold.Orientation I M)
    (R : Type*) [CommRing R] (A : Rˣ) {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {c : EuclideanSpace ℝ (Fin 3) → M}
    (hc : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ c Z)
    (hco : ∀ p ∈ Z, (Manifold.Orientation.euclidean 3).PreservesAt o c p) (hci : InjOn c Z)
    {J : Set ℝ} (hJ : IsOpen J) (hJ3 : Icc (-3 : ℝ) 3 ⊆ J) {Y : ℝ → ℝ} {P n : ℝ → ℝ × ℝ}
    (hY : ContDiffOn ℝ ∞ Y J) (hP : ContDiffOn ℝ ∞ P J) (hn : ContDiffOn ℝ ∞ n J)
    (hY' : ∀ t ∈ J, 0 < deriv Y t) (hn0 : ∀ t ∈ J, n t ≠ 0)
    (htube : tubeChart Y P n '' standardBall ⊆ Z)
    {L L' : FramedLink I M} {N : ℕ} {b : Fin N → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hL : (L : Set M) = bandSet b) {i₀ : Fin N} {t₀ c₀ e : ℝ} (hc₀ : c₀ ≠ 0) (he : |e| = 1)
    (hwin : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (t₀ + c₀ * t, e * s) = c (graphStrip Y P n (t, s)))
    (hin : (L : Set M) ∩ c '' (tubeChart Y P n '' standardBall) =
      c '' (graphStrip Y P n '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ J) {k : ℤ} (h0 : ∀ t ∈ Icc (-3 : ℝ) (-2), θ t = 0)
    (h1 : ∀ t ∈ Icc (2 : ℝ) 3, θ t = k * (2 * Real.pi))
    (hin' : (L' : Set M) ∩ c '' (tubeChart Y P n '' standardBall) =
      c '' (graphStrip Y P (fun t => planeRot (θ t) (n t)) ''
        (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (hout : (L : Set M) \ c '' (tubeChart Y P n '' standardBall) =
      (L' : Set M) \ c '' (tubeChart Y P n '' standardBall)) :
    SkeinModule.mk o R A L' = (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L := by
  obtain ⟨φ, hφ, hφe⟩ := exists_isOrientedBall_tube o hZ hc hco hci hJ hJ3 hY hP hn hY' hn0 htube
  obtain ⟨θ', hθ', h0', h1', hθe⟩ := exists_contDiff_of_const_ends hJ hJ3 hθ h0 h1
  have himg : φ '' standardBall = c '' (tubeChart Y P n '' standardBall) := by
    rw [image_image]
    exact image_congr hφe
  have hmem : ∀ (ϑ : ℝ → ℝ), ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
      angleStrip ϑ q ∈ standardBall := by
    intro ϑ q hq
    have h : angleStrip ϑ q ∈ angleStrip ϑ '' stripDomain ∩ standardBall := by
      rw [angleStrip_image_inter]
      exact ⟨q, hq, rfl⟩
    exact h.2
  have hflat : φ '' (flatStrip '' stripDomain ∩ standardBall) =
      c '' (graphStrip Y P n '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [← angleStrip_zero, angleStrip_image_inter, image_image, image_image]
    refine image_congr fun q hq => ?_
    rw [hφe _ (hmem _ q hq), angleStrip_zero, tubeChart_flatStrip]
  have htw : φ '' (angleStrip θ' '' stripDomain ∩ standardBall) =
      c '' (graphStrip Y P (fun t => planeRot (θ t) (n t)) ''
        (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [angleStrip_image_inter, image_image, image_image]
    refine image_congr fun q hq => ?_
    rw [hφe _ (hmem _ q hq), tubeChart_angleStrip]
    simp only [graphStrip, hθe q.1 hq.1]
  have hstrip : IsCrossStrip b φ flatStrip := by
    refine ⟨i₀, t₀, c₀, e, hc₀, he, fun t ht s hs => ?_⟩
    have hq : ((t, s) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := ⟨ht, hs⟩
    have h := hmem (fun _ => 0) (t, s) hq
    rw [angleStrip_zero] at h
    rw [hwin t ht s hs, hφe _ h, tubeChart_flatStrip]
  exact SkeinModule.mk_eq_zpow_smul_of_angleStrip o R A hφ hb hL hstrip
    (by rw [himg, hflat]; exact hin) hθ' h0' h1' (by rw [himg, htw]; exact hin')
    (by rw [himg]; exact hout)

open StripSurgery StripTurn in
/-- **The one-strand lemma in an open subset of `ℝ³`.**  The statement of
`Skein.SkeinModule.mk_eq_zpow_smul_of_tube_turn` for framed links of an open subset `U` of `ℝ³`
and a chart given as a map `χ` of `ℝ³` which, on the open set `Z`, is smooth and injective, has
positive Jacobian determinant and takes its values in `U`. -/
theorem SkeinModule.mk_eq_zpow_smul_of_tube_turn_opens
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (R : Type*) [CommRing R] (A : Rˣ)
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) {J : Set ℝ} (hJ : IsOpen J) (hJ3 : Icc (-3 : ℝ) 3 ⊆ J) {Y : ℝ → ℝ}
    {P n : ℝ → ℝ × ℝ} (hY : ContDiffOn ℝ ∞ Y J) (hP : ContDiffOn ℝ ∞ P J)
    (hn : ContDiffOn ℝ ∞ n J) (hY' : ∀ t ∈ J, 0 < deriv Y t) (hn0 : ∀ t ∈ J, n t ≠ 0)
    (htube : tubeChart Y P n '' standardBall ⊆ Z)
    {L L' : FramedLink (𝓡 3) U} {N : ℕ} {b : Fin N → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b)
    (hL : (L : Set U) = bandSet b) {i₀ : Fin N} {t₀ c₀ e : ℝ} (hc₀ : c₀ ≠ 0) (he : |e| = 1)
    (hwin : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₀ (t₀ + c₀ * t, e * s) : EuclideanSpace ℝ (Fin 3)) = χ (graphStrip Y P n (t, s)))
    (hin : Subtype.val '' (L : Set U) ∩ χ '' (tubeChart Y P n '' standardBall) =
      χ '' (graphStrip Y P n '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ J) {k : ℤ} (h0 : ∀ t ∈ Icc (-3 : ℝ) (-2), θ t = 0)
    (h1 : ∀ t ∈ Icc (2 : ℝ) 3, θ t = k * (2 * Real.pi))
    (hin' : Subtype.val '' (L' : Set U) ∩ χ '' (tubeChart Y P n '' standardBall) =
      χ '' (graphStrip Y P (fun t => planeRot (θ t) (n t)) ''
        (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (hout : Subtype.val '' (L : Set U) \ χ '' (tubeChart Y P n '' standardBall) =
      Subtype.val '' (L' : Set U) \ χ '' (tubeChart Y P n '' standardBall)) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L' =
      (((-(A ^ 3)) ^ k : Rˣ) : R) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L := by
  classical
  have h0ball : (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun k => by simp
  set u₀ : U := ⟨χ (tubeChart Y P n 0), hχU (htube ⟨0, h0ball, rfl⟩)⟩ with hu₀
  set c : EuclideanSpace ℝ (Fin 3) → U := fun p =>
    if h : χ p ∈ (U : Set (EuclideanSpace ℝ (Fin 3))) then ⟨χ p, h⟩ else u₀ with hcdef
  have hcχ : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p := fun p hp => by
    simp only [hcdef, dif_pos (hχU hp)]
  have hval : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ Z → Subtype.val '' (c '' S) = χ '' S :=
    fun S hS => by
      rw [image_image]
      exact image_congr fun p hp => hcχ p (hS hp)
  have hc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c Z := fun p hp =>
    (ContMDiffWithinAt.subtypeVal_comp_iff U c Z p).1
      ((hχ.contMDiffOn p hp).congr (fun q hq => hcχ q hq) (hcχ p hp))
  have hco : ∀ p ∈ Z, (Manifold.Orientation.euclidean 3).PreservesAt
      ((Manifold.Orientation.euclidean 3).restrictOpens U) c p := by
    intro p hp
    refine preservesAt_restrictOpens_of_comp
      ((hc.contMDiffAt (hZ.mem_nhds hp)).mdifferentiableAt (by simp)) ?_
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    have hev : (fun y => (c y : EuclideanSpace ℝ (Fin 3))) =ᶠ[nhds p] χ := by
      filter_upwards [hZ.mem_nhds hp] with y hy
      exact hcχ y hy
    rw [hev.fderiv_eq]
    exact hχdet p hp
  have hci : InjOn c Z := fun p hp q hq hpq => hχi hp hq (by rw [← hcχ p hp, ← hcχ q hq, hpq])
  have hstripZ : ∀ ϑ : ℝ → ℝ,
      graphStrip Y P (fun t => planeRot (ϑ t) (n t)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ⊆
        tubeChart Y P n '' standardBall := by
    rintro ϑ _ ⟨q, hq, rfl⟩
    have h : angleStrip ϑ q ∈ angleStrip ϑ '' stripDomain ∩ standardBall := by
      rw [angleStrip_image_inter]
      exact ⟨q, hq, rfl⟩
    exact ⟨_, h.2, tubeChart_angleStrip Y P n ϑ q⟩
  have hflatZ : graphStrip Y P n '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ⊆
      tubeChart Y P n '' standardBall := by
    have h := hstripZ fun _ => 0
    have e : (fun t => planeRot ((fun _ : ℝ => (0 : ℝ)) t) (n t)) = n := by
      funext t
      simp [planeRot]
    rwa [e] at h
  have hinj : Function.Injective (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) :=
    Subtype.val_injective
  refine SkeinModule.mk_eq_zpow_smul_of_tube_turn _ R A hZ hc hco hci hJ hJ3 hY hP hn hY' hn0
    htube hb hL (i₀ := i₀) (t₀ := t₀) hc₀ he (fun t ht s hs => Subtype.ext ?_) ?_ hθ h0 h1 ?_ ?_
  · rw [hwin t ht s hs, hcχ _ (htube (hflatZ ⟨(t, s), ⟨ht, hs⟩, rfl⟩))]
  · apply hinj.image_injective
    rw [image_inter hinj, hval _ htube, hval _ (hflatZ.trans htube)]
    exact hin
  · apply hinj.image_injective
    rw [image_inter hinj, hval _ htube, hval _ ((hstripZ θ).trans htube)]
    exact hin'
  · apply hinj.image_injective
    rw [image_sdiff hinj, image_sdiff hinj, hval _ htube]
    exact hout

end Skein
