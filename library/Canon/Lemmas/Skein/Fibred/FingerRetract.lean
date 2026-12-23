/-
Retracting a finger: cores moved along the level lines of a planar chart onto one line.
-/
import Canon.Lemmas.Skein.Fibred.ChartFamily
import Canon.Lemmas.Skein.ChartOfDet

/-!
# Retracting a finger along the level lines of a planar chart

Let a chart `χP` of a region of `ℝ³` be given in coordinates `p = (y, X, W)`, and a planar chart
`(Λ, m)` of the region `R` of the coordinates `(y, X)` whose fibres over `Λ` are convex in `m`.
If the core points of a core system inside the chart form a set on which `Λ` is injective and
has nonzero derivative along curves (a *finger*: one arc which is a graph over `Λ`), and the
values of `Λ` on it are values of `Λ` on the line `X = X₁`, `W = 0`, then the straight-line
interpolation, in the coordinates `(Λ, m, W)`, to the points of that line with the same value of
`Λ` is a family of core systems: the finger is retracted onto the line.

## Main definitions and statements

* `Skein.Fibred.liftCoord`, `Skein.Fibred.liftCoordSymm`: the coordinates `(Λ, m, W)` and their
  inverse.
* `Skein.Fibred.exists_isCoreFamily_retract`: the retraction.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

/-- The coordinates `(p 0, p 1)` of a point of `ℝ³`, as a smooth map. -/
theorem contDiff_coordPair :
    ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => ((p 0, p 1) : ℝ × ℝ) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)

/-- The planar coordinates `(Λ, m)` of `(p 0, p 1)`, with the third coordinate kept. -/
def liftCoord (Λ m : ℝ × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Λ (p 0, p 1), m (p 0, p 1), p 2]

/-- The inverse of the coordinates `Skein.Fibred.liftCoord`, for an inverse `ψ` of the planar
coordinates. -/
def liftCoordSymm (ψ : ℝ × ℝ → ℝ × ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(ψ (v 0, v 1)).1, (ψ (v 0, v 1)).2, v 2]

/-- The coordinates `(Λ, m, W)` are smooth. -/
theorem contDiff_liftCoord {Λ m : ℝ × ℝ → ℝ} (hΛ : ContDiff ℝ ∞ Λ) (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (liftCoord Λ m) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hΛ.comp contDiff_coordPair
  · exact hm.comp contDiff_coordPair
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

/-- The inverse of the coordinates `(Λ, m, W)` is smooth where the inverse of the planar
coordinates is. -/
theorem contDiffOn_liftCoordSymm {ψ : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hψ : ContDiffOn ℝ ∞ ψ S) :
    ContDiffOn ℝ ∞ (liftCoordSymm ψ) {v | (v 0, v 1) ∈ S} := by
  have h : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => ψ (v 0, v 1))
      {v | (v 0, v 1) ∈ S} := hψ.comp contDiff_coordPair.contDiffOn fun v hv => hv
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact contDiff_fst.comp_contDiffOn h
  · exact contDiff_snd.comp_contDiffOn h
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn

/-- The inverse coordinates undo the coordinates `(Λ, m, W)` over the region of the planar
chart. -/
theorem liftCoordSymm_liftCoord {Λ m : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} {R : Set (ℝ × ℝ)}
    (hψl : ∀ p ∈ R, ψ (Λ p, m p) = p) {p : EuclideanSpace ℝ (Fin 3)} (hp : (p 0, p 1) ∈ R) :
    liftCoordSymm ψ (liftCoord Λ m p) = p := by
  have h : ψ (Λ (p 0, p 1), m (p 0, p 1)) = (p 0, p 1) := hψl _ hp
  ext i
  fin_cases i
  · show (ψ (Λ (p 0, p 1), m (p 0, p 1))).1 = p 0
    rw [h]
  · show (ψ (Λ (p 0, p 1), m (p 0, p 1))).2 = p 1
    rw [h]
  · rfl

/-- The coordinates `(Λ, m, W)` undo their inverse over the image of the planar chart. -/
theorem liftCoord_liftCoordSymm {Λ m : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} {R : Set (ℝ × ℝ)}
    (hψl : ∀ p ∈ R, ψ (Λ p, m p) = p) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : (v 0, v 1) ∈ (fun p : ℝ × ℝ => (Λ p, m p)) '' R) :
    liftCoord Λ m (liftCoordSymm ψ v) = v := by
  obtain ⟨r, hr, hrv⟩ := hv
  have h0 : Λ r = v 0 := congrArg Prod.fst hrv
  have h1 : m r = v 1 := congrArg Prod.snd hrv
  have h : ψ (v 0, v 1) = r := by rw [← h0, ← h1]; exact hψl r hr
  ext i
  fin_cases i
  · show Λ ((ψ (v 0, v 1)).1, (ψ (v 0, v 1)).2) = v 0
    rw [h, h0]
  · show m ((ψ (v 0, v 1)).1, (ψ (v 0, v 1)).2) = v 1
    rw [h, h1]
  · rfl

/-- **Retracting a finger.**  Let `c` be a core system of `ℝ³`, `χP` a chart of an open set
`Z` of points `p = (y, X, W)` with smooth inverse `ψP` on its open image, and `(Λ, m)` a planar
chart of a region `R` containing the coordinates `(y, X)` of the points of `Z`, with inverse `ψ`
and with fibres over `Λ` convex in `m`; let `Z` contain the points over `R` of depth
`0 ≤ W ≤ d`, and let `Λ` increase along the line `X = X₁` over the heights `y₀ < y < y₂`.
Suppose the core points inside the chart lie, in the chart, on a set `Fc` of points of `Z` of
these heights and depths on which `Λ` is injective and has nonzero derivative along immersed
curves, whose values of `Λ` off the line `X = X₁`, `W = 0` are values of `Λ` on that line, and
which outside a compact subset `Zc` of `Z` lies on that line.  Then `c` is joined by a family of
core systems, moving only inside the chart, to a system each of whose points is either a point
of `c` outside the image of `Zc` or a point of the line `X = X₁`, `W = 0` of the chart. -/
theorem exists_isCoreFamily_retract {n : ℕ} {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : IsCoreSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) c)
    {Λ m : ℝ × ℝ → ℝ} {R : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ × ℝ}
    (hΛ : ContDiff ℝ ∞ Λ) (hm : ContDiff ℝ ∞ m)
    (hIm : IsOpen ((fun p : ℝ × ℝ => (Λ p, m p)) '' R))
    (hψ : ContDiffOn ℝ ∞ ψ ((fun p : ℝ × ℝ => (Λ p, m p)) '' R))
    (hψl : ∀ p ∈ R, ψ (Λ p, m p) = p)
    (hfib : ∀ p ∈ R, ∀ q ∈ R, Λ p = Λ q → ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ r ∈ R, Λ r = Λ p ∧ m r = (1 - t) * m p + t * m q)
    {χP ψP : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z) (hZR : ∀ p ∈ Z, (p 0, p 1) ∈ R)
    (hχP : ContDiffOn ℝ ∞ χP Z) (hD : IsOpen (χP '' Z)) (hψP : ContDiffOn ℝ ∞ ψP (χP '' Z))
    (hleft : ∀ p ∈ Z, ψP (χP p) = p) {d : ℝ}
    (hZd : ∀ r ∈ R, ∀ x : ℝ, 0 ≤ x → x ≤ d →
      (!₂[r.1, r.2, x] : EuclideanSpace ℝ (Fin 3)) ∈ Z)
    {X₁ y₀ y₂ : ℝ} (hfar : ∀ y ∈ Ioo y₀ y₂, 0 < fderiv ℝ Λ (y, X₁) (1, 0))
    {Fc : Set (EuclideanSpace ℝ (Fin 3))} (hcore : ∀ i t, c i t ∈ χP '' Z → ψP (c i t) ∈ Fc)
    (hFc : ∀ p ∈ Fc, p ∈ Z → y₀ < p 0 ∧ p 0 < y₂ ∧ 0 ≤ p 2 ∧ p 2 ≤ d)
    (hinj : ∀ p ∈ Fc, ∀ q ∈ Fc, p ∈ Z → q ∈ Z → Λ (p 0, p 1) = Λ (q 0, q 1) → p = q)
    (hrange : ∀ p ∈ Fc, p ∈ Z → (p 1 = X₁ ∧ p 2 = 0) ∨
      ∃ y ∈ Ioo y₀ y₂, (y, X₁) ∈ R ∧ Λ (y, X₁) = Λ (p 0, p 1))
    (hder : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ), DifferentiableAt ℝ γ t →
      deriv γ t ≠ 0 → (∀ᶠ r in 𝓝 t, γ r ∈ Fc ∧ γ r ∈ Z) →
      deriv (fun r => Λ (γ r 0, γ r 1)) t ≠ 0)
    {Zc : Set (EuclideanSpace ℝ (Fin 3))} (hZc : IsCompact Zc) (hZcZ : Zc ⊆ Z)
    (hout : ∀ p ∈ Fc, p ∈ Z → p ∉ Zc → p 1 = X₁ ∧ p 2 = 0) :
    ∃ C : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
      IsCoreFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) C ∧ C 0 = c ∧
      (∀ u i t, C u i t ∈ χP '' Z ∨ C u i t = c i t) ∧
      ∀ i t, (C 1 i t = c i t ∧ c i t ∉ χP '' Zc) ∨
        ∃ y ∈ Ioo y₀ y₂, (y, X₁) ∈ R ∧
          C 1 i t = χP (!₂[y, X₁, 0] : EuclideanSpace ℝ (Fin 3)) := by
  classical
  obtain ⟨hcs, hcper, hcder, hcinj⟩ := isCoreSystem_normed_iff.1 hc
  set D : Set (EuclideanSpace ℝ (Fin 3)) := χP '' Z with hDdef
  -- the coordinates `(Λ, m, W)`
  set Φ := liftCoord Λ m with hΦ
  set Ψ := liftCoordSymm ψ with hΨ
  set W₀ : Set (EuclideanSpace ℝ (Fin 3)) :=
    {v | (v 0, v 1) ∈ (fun p : ℝ × ℝ => (Λ p, m p)) '' R} with hW₀def
  have hW₀ : IsOpen W₀ := hIm.preimage contDiff_coordPair.continuous
  have hΨs₀ : ContDiffOn ℝ ∞ Ψ W₀ := contDiffOn_liftCoordSymm hψ
  set W : Set (EuclideanSpace ℝ (Fin 3)) := W₀ ∩ Ψ ⁻¹' Z with hWdef
  have hW : IsOpen W := hΨs₀.continuousOn.isOpen_inter_preimage hW₀ hZ
  have hΨΦ : ∀ p ∈ Z, Ψ (Φ p) = p := fun p hp => liftCoordSymm_liftCoord hψl (hZR p hp)
  have hΦΨ : ∀ v ∈ W₀, Φ (Ψ v) = v := fun v hv => liftCoord_liftCoordSymm hψl hv
  set ξ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => Φ (ψP x) with hξ
  set χ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => χP (Ψ v) with hχ'
  have hχ'D : MapsTo χ' W D := fun v hv => ⟨Ψ v, hv.2, rfl⟩
  have hl : LeftInvOn χ' ξ D := by
    rintro _ ⟨p, hp, rfl⟩
    show χP (Ψ (Φ (ψP (χP p)))) = χP p
    rw [hleft p hp, hΨΦ p hp]
  have hr : RightInvOn χ' ξ W := fun v hv => by
    show Φ (ψP (χP (Ψ v))) = v
    rw [hleft _ hv.2, hΦΨ v hv.1]
  have hξs : ContDiffOn ℝ ∞ ξ D := (contDiff_liftCoord hΛ hm).comp_contDiffOn hψP
  have hχ's : ContDiffOn ℝ ∞ χ' W :=
    hχP.comp (hΨs₀.mono inter_subset_left) fun v hv => hv.2
  -- the line `X = X₁`
  set f : ℝ → ℝ := fun y => Λ (y, X₁) with hfdef
  have hf : ContDiff ℝ ∞ f := hΛ.comp (contDiff_id.prodMk contDiff_const)
  have hfd : ∀ y, deriv f y = fderiv ℝ Λ (y, X₁) (1, 0) := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => ((y, X₁) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) y :=
      (hasDerivAt_id y).prodMk (hasDerivAt_const y X₁)
    exact (((hΛ.differentiable (by simp)) (y, X₁)).hasFDerivAt.comp_hasDerivAt y h1).deriv
  have hfinv : ∀ y ∈ Ioo y₀ y₂, ∃ e : ℝ ≃L[ℝ] ℝ, (e : ℝ →L[ℝ] ℝ) = fderiv ℝ f y := by
    intro y hy
    have hne : deriv f y ≠ 0 := by
      rw [hfd]
      exact (hfar y hy).ne'
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne), ?_⟩
    ext
    simp
  have hfmono : StrictMonoOn f (Ioo y₀ y₂) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hf.continuous.continuousOn fun y hy => by
      rw [interior_Ioo] at hy
      rw [hfd]
      exact hfar y hy
  obtain ⟨h, hhs, hhl⟩ :=
    Skein.exists_contDiffOn_leftInverse isOpen_Ioo hf.contDiffOn hfinv hfmono.injOn
  have hJ : IsOpen (f '' Ioo y₀ y₂) :=
    Skein.isOpen_image_of_contDiffOn isOpen_Ioo hf.contDiffOn hfinv
  -- the target
  set Tm : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    !₂[v 0, m (h (v 0), X₁), 0] with hTmdef
  set V₀ : Set (EuclideanSpace ℝ (Fin 3)) := {v | v 0 ∈ f '' Ioo y₀ y₂} with hV₀def
  have hp0 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hTm : ContDiffOn ℝ ∞ Tm V₀ := by
    rw [contDiffOn_euclidean]
    intro i
    fin_cases i
    · exact hp0.contDiffOn
    · show ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => m (h (v 0), X₁)) V₀
      exact hm.comp_contDiffOn
        ((hhs.comp hp0.contDiffOn fun v hv => hv).prodMk contDiffOn_const)
    · exact contDiffOn_const
  -- the core points in the chart
  have key : ∀ i t, c i t ∈ D → ∃ p ∈ Z, ψP (c i t) = p ∧ χP p = c i t ∧ p ∈ Fc ∧
      ∃ y ∈ Ioo y₀ y₂, (y, X₁) ∈ R ∧ f y = Λ (p 0, p 1) ∧ (p 1 = X₁ ∧ p 2 = 0 → y = p 0) := by
    rintro i t ⟨p, hp, hpx⟩
    have hψp : ψP (c i t) = p := by rw [← hpx, hleft p hp]
    have hpF : p ∈ Fc := by
      rw [← hψp]
      exact hcore i t ⟨p, hp, hpx⟩
    refine ⟨p, hp, hψp, hpx, hpF, ?_⟩
    obtain ⟨h0, h2, -, -⟩ := hFc p hpF hp
    rcases hrange p hpF hp with ⟨h1, -⟩ | ⟨y, hy, hyR, hyΛ⟩
    · refine ⟨p 0, ⟨h0, h2⟩, ?_, ?_, fun _ => rfl⟩
      · have := hZR p hp
        rwa [h1] at this
      · show Λ (p 0, X₁) = _
        rw [h1]
    · refine ⟨y, hy, hyR, hyΛ, fun hfl => ?_⟩
      have : f y = f (p 0) := by
        show Λ (y, X₁) = Λ (p 0, X₁)
        rw [hyΛ, hfl.1]
      exact hfmono.injOn hy ⟨h0, h2⟩ this
  have hξval : ∀ p ∈ Z, ξ (χP p) = !₂[Λ (p 0, p 1), m (p 0, p 1), p 2] := fun p hp => by
    show Φ (ψP (χP p)) = _
    rw [hleft p hp]
    rfl
  set γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t => Tm (ξ (c i t)) with hγ'def
  have hγ'val : ∀ (p : EuclideanSpace ℝ (Fin 3)) (y : ℝ), p ∈ Z → y ∈ Ioo y₀ y₂ →
      f y = Λ (p 0, p 1) → Tm (ξ (χP p)) = !₂[f y, m (y, X₁), 0] := by
    intro p y hp hy hyΛ
    rw [hξval p hp]
    show (!₂[Λ (p 0, p 1), m (h (Λ (p 0, p 1)), X₁), 0] : EuclideanSpace ℝ (Fin 3)) = _
    rw [← hyΛ, hhl y hy]
  -- the parameters of the points which move
  have hFcl : IsClosed (χP '' Zc) :=
    (hZc.image_of_continuousOn (hχP.continuousOn.mono hZcZ)).isClosed
  set K : Fin n → Set ℝ := fun i => {t | c i t ∈ χP '' Zc} with hKdef
  have hK : ∀ i, IsClosed (K i) := fun i => hFcl.preimage (hcs i).continuous
  have hKper : ∀ i t, t + 1 ∈ K i ↔ t ∈ K i := fun i t => by
    show c i (t + 1) ∈ χP '' Zc ↔ c i t ∈ χP '' Zc
    rw [hcper]
  have hKD : ∀ i, ∀ t ∈ K i, c i t ∈ D := fun i t ht => image_mono hZcZ ht
  have hopen : ∀ i, IsOpen {t | c i t ∈ D} := fun i => (hcs i).continuous.isOpen_preimage _ hD
  have hξc : ∀ i, ContDiffOn ℝ ∞ (fun t => ξ (c i t)) {t | c i t ∈ D} := fun i =>
    hξs.comp (hcs i).contDiffOn fun t ht => ht
  have hγ' : ∀ i, ContDiffOn ℝ ∞ (γ' i) {t | c i t ∈ D} := by
    intro i
    refine hTm.comp (hξc i) fun t ht => ?_
    obtain ⟨p, hp, -, hpx, -, y, hy, -, hyΛ, -⟩ := key i t ht
    show (ξ (c i t)) 0 ∈ f '' Ioo y₀ y₂
    rw [← hpx, hξval p hp]
    exact ⟨y, hy, hyΛ⟩
  have hseg : ∀ i t, c i t ∈ D → ∀ u ∈ Icc (0 : ℝ) 1,
      (1 - u) • ξ (c i t) + u • γ' i t ∈ W := by
    intro i t ht u hu
    obtain ⟨p, hp, -, hpx, hpF, y, hy, hyR, hyΛ, -⟩ := key i t ht
    obtain ⟨r, hrR, hrΛ, hrm⟩ := hfib (p 0, p 1) (hZR p hp) (y, X₁) hyR hyΛ.symm u hu
    have hv : (1 - u) • ξ (c i t) + u • γ' i t =
        (!₂[Λ r, m r, (1 - u) * p 2] : EuclideanSpace ℝ (Fin 3)) := by
      show (1 - u) • ξ (c i t) + u • Tm (ξ (c i t)) = _
      rw [← hpx, hγ'val p y hp hy hyΛ, hξval p hp]
      ext j
      fin_cases j
      · show (1 - u) * Λ (p 0, p 1) + u * f y = Λ r
        rw [hyΛ, hrΛ]
        ring
      · show (1 - u) * m (p 0, p 1) + u * m (y, X₁) = m r
        rw [hrm]
      · show (1 - u) * p 2 + u * 0 = (1 - u) * p 2
        ring
    rw [hv]
    obtain ⟨-, -, h0, hd⟩ := hFc p hpF hp
    refine ⟨⟨r, hrR, rfl⟩, ?_⟩
    show liftCoordSymm ψ (!₂[Λ r, m r, (1 - u) * p 2] : EuclideanSpace ℝ (Fin 3)) ∈ Z
    have e : liftCoordSymm ψ (!₂[Λ r, m r, (1 - u) * p 2] : EuclideanSpace ℝ (Fin 3)) =
        (!₂[r.1, r.2, (1 - u) * p 2] : EuclideanSpace ℝ (Fin 3)) := by
      show (!₂[(ψ (Λ r, m r)).1, (ψ (Λ r, m r)).2, (1 - u) * p 2] :
        EuclideanSpace ℝ (Fin 3)) = _
      rw [hψl r hrR]
    rw [e]
    exact hZd r hrR _ (mul_nonneg (by linarith [hu.2]) h0)
      (by nlinarith [hu.1, hu.2])
  have hγ'c : ∀ i t, c i t ∈ D → t ∉ K i → γ' i t = ξ (c i t) := by
    intro i t ht htK
    obtain ⟨p, hp, -, hpx, hpF, y, hy, -, hyΛ, hyp⟩ := key i t ht
    have hpZc : p ∉ Zc := fun h => htK (by
      show c i t ∈ χP '' Zc
      rw [← hpx]
      exact mem_image_of_mem _ h)
    obtain ⟨h1, h2⟩ := hout p hpF hp hpZc
    have hy0 : y = p 0 := hyp ⟨h1, h2⟩
    show Tm (ξ (c i t)) = ξ (c i t)
    rw [← hpx, hγ'val p y hp hy hyΛ, hξval p hp, hyΛ, hy0, h2]
    show (!₂[Λ (p 0, p 1), m (p 0, X₁), 0] : EuclideanSpace ℝ (Fin 3)) = _
    rw [← h1]
  have hγ'per : ∀ i, ∀ t ∈ K i, γ' i (t + 1) = γ' i t := fun i t _ => by
    show Tm (ξ (c i (t + 1))) = Tm (ξ (c i t))
    rw [hcper]
  have hψPD : MapsTo ψP D Z := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hleft p hp]
    exact hp
  have hψPr : RightInvOn ψP χP D := by
    rintro _ ⟨p, hp, rfl⟩
    show χP (ψP (χP p)) = χP p
    rw [hleft p hp]
  have hfirst : ∀ i t, (γ' i t) 0 = (ξ (c i t)) 0 := fun i t => rfl
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ K i,
      deriv (fun t => (1 - u) • ξ (c i t) + u • γ' i t) t ≠ 0 := by
    intro u _ i t ht
    have htD : c i t ∈ D := hKD i t ht
    have hg : DifferentiableAt ℝ (fun t => ξ (c i t)) t :=
      ((hξc i).contDiffAt ((hopen i).mem_nhds htD)).differentiableAt (by simp)
    have hg' : DifferentiableAt ℝ (γ' i) t :=
      ((hγ' i).contDiffAt ((hopen i).mem_nhds htD)).differentiableAt (by simp)
    have hψc : ContDiffOn ℝ ∞ (fun t => ψP (c i t)) {t | c i t ∈ D} :=
      hψP.comp (hcs i).contDiffOn fun t ht => ht
    have hψcd : DifferentiableAt ℝ (fun t => ψP (c i t)) t :=
      (hψc.contDiffAt ((hopen i).mem_nhds htD)).differentiableAt (by simp)
    have hψPd : DifferentiableAt ℝ ψP (c i t) :=
      (hψP.contDiffAt (hD.mem_nhds htD)).differentiableAt (by simp)
    have hcd : DifferentiableAt ℝ (c i) t := ((hcs i).differentiable (by simp)) t
    have hne : deriv (fun r => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (ξ (c i r))) t ≠ 0 := by
      have e : (fun r => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (ξ (c i r))) =
          fun r => Λ (ψP (c i r) 0, ψP (c i r) 1) := rfl
      rw [e]
      refine hder (fun r => ψP (c i r)) t hψcd ?_ ?_
      · have h3 : deriv (fun r => ψP (c i r)) t = fderiv ℝ ψP (c i t) (deriv (c i) t) :=
          fderiv_comp_deriv t hψPd hcd
        rw [h3]
        exact fderiv_apply_ne_zero_of_rightInvOn hZ hD hψPD hψPr hχP hψP htD (hcder i t)
      · filter_upwards [(hopen i).mem_nhds htD] with r hr
        obtain ⟨p, hp, hψp, -, hpF, -⟩ := key i r hr
        rw [hψp]
        exact ⟨hpF, hp⟩
    exact deriv_interp_ne_zero (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) hg hg'
      (Eventually.of_forall fun r => hfirst i r) hne
  have hinj' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ t ∈ K i, ∀ t', c j t' ∈ D →
      (1 - u) • ξ (c i t) + u • γ' i t = (1 - u) • ξ (c j t') + u • γ' j t' →
      i = j ∧ ∃ k : ℤ, t' = t + k := by
    intro u _ i j t ht t' ht' he
    obtain ⟨p, hp, -, hpx, hpF, -⟩ := key i t (hKD i t ht)
    obtain ⟨q, hq, -, hqx, hqF, -⟩ := key j t' ht'
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he
    have h1 : (1 - u) * (ξ (c i t)) 0 + u * (γ' i t) 0 =
        (1 - u) * (ξ (c j t')) 0 + u * (γ' j t') 0 := h0
    rw [hfirst, hfirst, ← hpx, ← hqx, hξval p hp, hξval q hq] at h1
    have h2 : Λ (p 0, p 1) = Λ (q 0, q 1) := by
      have h3 : (1 - u) * Λ (p 0, p 1) + u * Λ (p 0, p 1) =
          (1 - u) * Λ (q 0, q 1) + u * Λ (q 0, q 1) := h1
      linarith
    have hpq : p = q := hinj p hpF q hqF hp hq h2
    exact hcinj i j t t' (by rw [← hpx, ← hqx, hpq])
  obtain ⟨C, hC, hC0, hC1, hCD⟩ := exists_isCoreFamily_interp hc hD hW hχ'D hl hr hξs hχ's hK
    hKper hKD hγ' hseg hγ'c hγ'per hderiv hinj'
  refine ⟨C, hC, hC0, hCD, fun i t => ?_⟩
  rw [hC1]
  by_cases ht : t ∈ K i
  · right
    obtain ⟨p, hp, -, hpx, -, y, hy, hyR, hyΛ, -⟩ := key i t (hKD i t ht)
    refine ⟨y, hy, hyR, ?_⟩
    simp only [if_pos ht]
    show χP (Ψ (Tm (ξ (c i t)))) = _
    rw [← hpx, hγ'val p y hp hy hyΛ]
    congr 1
    show (!₂[(ψ (Λ (y, X₁), m (y, X₁))).1, (ψ (Λ (y, X₁), m (y, X₁))).2, 0] :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [hψl (y, X₁) hyR]
  · left
    simp only [if_neg ht]
    exact ⟨trivial, ht⟩

end Skein.Fibred
