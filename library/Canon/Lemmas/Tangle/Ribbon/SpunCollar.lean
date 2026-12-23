/-
The class of a framed tangle whose bottom collar contains a cable turned about a vertical axis:
the twist of the word of the cable, between vertical strands, followed by the class of the
tangle with the cable not turned.
-/
import Canon.Lemmas.Tangle.Ribbon.SpunReframe

/-!
# A cable turned in the bottom collar of a framed tangle

Let `T` be a framed tangle whose strands are vertical, with the framing `(0, -1, 0)`, below a
height, and let `T'` be a framed tangle that agrees with `T` except that below that height a
cable of strands is turned `k` times about a vertical axis, the other strands staying outside the
cylinder swept by the cable (`FramedTangleB.IsSpunCollar`).

* `FramedTangleB.IsSpunCollar.botWord_eq`: the word on the bottom line of `T'`.
* `TangleB.FramedHom.eq_comp_of_isSpunCollar`: the class of `T'` is the `k`-th power of the
  twist of the word of the cable, between the vertical strands of the other strands, followed by
  the class of `T`.
-/

open Set
open scoped ContDiff Topology

namespace TangleB

namespace FramedHom

open RibbonCat

variable {a c a' c' a₁ c₁ : ℕ}

/-- The part below a height of a framed tangle that consists, below a larger height, of
vertical strands and of a turned cable with the horizontal framing that turns with it, has the
class of the power of the twist of the word of the cable between the vertical strands. -/
theorem isClassOf_tensor_twistWordAut_zpow_of_isSlabOf {S : FramedTangleB a c}
    {X : FramedTangleB a₁ c₁} {Lc cable Rc : List (ℝ × Bool)} {x₀ R ζ ζ₁ : ℝ} {φ : ℝ → ℝ}
    {k : ℤ} (hζ : 0 < ζ) (hζ₁ : ζ ≤ ζ₁) (hX : X.IsSlabOf S 0 ζ)
    (hsort : (Lc ++ cable ++ Rc).Pairwise fun q q' => q.1 < q'.1)
    (hL : ∀ q ∈ Lc, 0 < q.1 ∧ q.1 < x₀ - R) (hC : ∀ q ∈ cable, |q.1 - x₀| < R)
    (hRc : ∀ q ∈ Rc, x₀ + R < q.1 ∧ q.1 < S.width) (hR : 0 < R) (hR1 : R ≤ 1) (hRx : R < x₀)
    (hxW : x₀ + R < S.width) (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0)
    (h1 : φ ζ = k * (2 * Real.pi))
    (hoc : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 ≤ ζ₁ →
      (q ∈ S.toTangleB.orientedCarrier ↔
        q ∈ (⋃ b ∈ Lc ++ Rc, Curve.graphRays ζ₁ (fun _ => (b.1, 0)) b.2) ∪
          ⋃ b ∈ cable, Curve.graphRays ζ₁ (Curve.spunPath x₀ b.1 φ) b.2))
    (hfr : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 ≤ ζ₁ →
      (q ∈ S.framing ↔
        q ∈ (⋃ b ∈ Lc ++ Rc, Curve.graphFrames ζ₁ (fun _ => (b.1, 0)) fun _ => 0) ∪
          ⋃ b ∈ cable, Curve.graphFrames ζ₁ (Curve.spunPath x₀ b.1 φ) φ)) :
    (stacking.tensor (strands (Lc.map Prod.snd))
      (stacking.tensor (stacking.real (twistWordAut (cable.map Prod.snd) ^ k).hom)
        (strands (Rc.map Prod.snd)))).IsClassOf X := by
  have hz : ∀ p : ℝ × ℝ × ℝ, p + (0, 0, (0 : ℝ)) = p := fun p => by simp
  refine isClassOf_tensor_twistWordAut_zpow_of_sets hsort hL hC (fun q hq => by
    rw [hX.1]
    exact hRc q hq) hR hR1 hRx (by rw [hX.1]; exact hxW) hζ (by rw [hX.2.1, sub_zero]) hφ h0 h1
    ?_ ?_
  · ext ⟨p, v⟩
    rw [hX.2.2.1 p v, hz, sub_zero]
    constructor
    · rintro ⟨hq, hp⟩
      rcases (hoc (p, v) (hp.2.trans hζ₁)).1 hq with h | h
      · obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 h
        exact Or.inl (mem_iUnion₂.2 ⟨b, hb, (Curve.mem_graphRays_iff_of_le hζ₁ _ _ _).2 ⟨h, hp.2⟩⟩)
      · obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 h
        exact Or.inr (mem_iUnion₂.2 ⟨b, hb, (Curve.mem_graphRays_iff_of_le hζ₁ _ _ _).2 ⟨h, hp.2⟩⟩)
    · intro h
      have hp : p.2.2 ∈ Icc 0 ζ := by
        rcases h with h | h <;> obtain ⟨b, hb, z, hz', κ, hκ, e⟩ := mem_iUnion₂.1 h <;>
          · rw [(Prod.mk.inj e).1]
            exact hz'
      refine ⟨(hoc (p, v) (hp.2.trans hζ₁)).2 ?_, hp⟩
      rcases h with h | h
      · obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 h
        exact Or.inl (mem_iUnion₂.2 ⟨b, hb, ((Curve.mem_graphRays_iff_of_le hζ₁ _ _ _).1 h).1⟩)
      · obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 h
        exact Or.inr (mem_iUnion₂.2 ⟨b, hb, ((Curve.mem_graphRays_iff_of_le hζ₁ _ _ _).1 h).1⟩)
  · ext ⟨p, ν⟩
    rw [hX.2.2.2 p ν, hz, sub_zero]
    constructor
    · rintro ⟨hq, hp⟩
      rcases (hfr (p, ν) (hp.2.trans hζ₁)).1 hq with h | h
      · obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 h
        exact Or.inl (mem_iUnion₂.2 ⟨b, hb,
          (Curve.mem_graphFrames_iff_of_le hζ₁ _ _ _).2 ⟨h, hp.2⟩⟩)
      · obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 h
        exact Or.inr (mem_iUnion₂.2 ⟨b, hb,
          (Curve.mem_graphFrames_iff_of_le hζ₁ _ _ _).2 ⟨h, hp.2⟩⟩)
    · intro h
      have hp : p.2.2 ∈ Icc 0 ζ := by
        rcases h with h | h <;> obtain ⟨b, hb, z, hz', e⟩ := mem_iUnion₂.1 h <;>
          · rw [(Prod.mk.inj e).1]
            exact hz'
      refine ⟨(hfr (p, ν) (hp.2.trans hζ₁)).2 ?_, hp⟩
      rcases h with h | h
      · obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 h
        exact Or.inl (mem_iUnion₂.2 ⟨b, hb, ((Curve.mem_graphFrames_iff_of_le hζ₁ _ _ _).1 h).1⟩)
      · obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 h
        exact Or.inr (mem_iUnion₂.2 ⟨b, hb, ((Curve.mem_graphFrames_iff_of_le hζ₁ _ _ _).1 h).1⟩)

/-- A phase that vanishes below a height has derivative zero below that height. -/
theorem deriv_eq_zero_of_forall_le {φ : ℝ → ℝ} {ε z : ℝ} (hφ0 : ∀ z ≤ ε, φ z = 0) (hz : z < ε) :
    deriv φ z = 0 := by
  have h : φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
    (eventually_lt_nhds hz).mono fun y hy => hφ0 y hy.le
  rw [h.deriv_eq, deriv_const]

/-- A framed tangle with a turned cable in its bottom collar is vertical near its bottom face,
where the phase vanishes. -/
theorem _root_.FramedTangleB.IsSpunCollar.isVerticalAt_zero {T' : FramedTangleB a' c'}
    {Lc cable Rc : List (ℝ × Bool)} {x₀ R ζ₁ ε : ℝ} {φ : ℝ → ℝ}
    (hsp : T'.IsSpunCollar Lc cable Rc x₀ R φ ζ₁) (hφ : ContDiff ℝ ∞ φ) (hε : 0 < ε)
    (hζ₁ : 0 < ζ₁) (hφ0 : ∀ z ≤ ε, φ z = 0) : T'.toTangleB.IsVerticalAt 0 := by
  refine ⟨min ε ζ₁, lt_min hε hζ₁, fun j hj hz => ?_⟩
  rw [sub_zero] at hz
  have hz1 : j.1.2.2 < ε := lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hz (min_le_left _ _))
  have hz2 : j.1.2.2 < ζ₁ := lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hz (min_le_right _ _))
  rcases (hsp.mem_iff j hz2.le).1 (T'.toTangleB.jets_subset_orientedCarrier hj) with h | h
  · obtain ⟨b, -, z, -, κ, -, rfl⟩ := mem_iUnion₂.1 h
    simp only [deriv_const, Prod.smul_mk, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, mul_zero,
      and_self]
  · obtain ⟨b, -, z, -, κ, -, rfl⟩ := mem_iUnion₂.1 h
    have hz1' : z < ε := hz1
    rw [Curve.deriv_spunPath _ _ (hφ.differentiable (by simp) z),
      deriv_eq_zero_of_forall_le hφ0 hz1']
    simp only [Curve.spunPath, hφ0 z hz1'.le, Real.sin_zero, mul_zero, neg_zero, Prod.smul_mk,
      smul_eq_mul, and_self]

/-- A framed tangle `T'` with a cable turned `k` times in its bottom collar, which agrees above
the turns with a framed tangle `T` that is vertical and flat near its top, is fixed-end isotopic
to a framed tangle `S` in which the cable carries the horizontal framing that turns with it:
`S` agrees with `T` above the height `ζ₀ + (ζ₁ - ζ₀) / 3`, is vertical and flat near its two
faces, and every part of `S` below the height `ζ₀ + 2 * (ζ₁ - ζ₀) / 3` has the class of the
power of the twist of the word of the cable between the vertical strands. -/
private theorem exists_reframed {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (hw : T'.width = T.width) (hh : T'.height = T.height) {Lc cable Rc : List (ℝ × Bool)}
    {x₀ R ε ζ₀ ζ₁ : ℝ} {φ : ℝ → ℝ} {k : ℤ} (hsp : T'.IsSpunCollar Lc cable Rc x₀ R φ ζ₁)
    (hR : 0 < R) (hR1 : R ≤ 1) (hRx : R < x₀) (hxW : x₀ + R < T.width) (hφ : ContDiff ℝ ∞ φ)
    (hε : 0 < ε) (hεζ : ε ≤ ζ₀) (hζ : ζ₀ < ζ₁) (hζH : ζ₁ < T.height)
    (hφ0 : ∀ z ≤ ε, φ z = 0) (hφ1 : ∀ z, ζ₀ ≤ z → φ z = k * (2 * Real.pi))
    (hoc : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 →
      (q ∈ T'.toTangleB.orientedCarrier ↔ q ∈ T.toTangleB.orientedCarrier))
    (hfr : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 → (q ∈ T'.framing ↔ q ∈ T.framing))
    (hvtop : T.toTangleB.IsVerticalAt T.height) (hftop : T.IsFlatAt T.height) :
    ∃ S : FramedTangleB a' c', T'.FixedEndIsotopic S ∧ S.width = T.width ∧
      S.height = T.height ∧
      (∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ + (ζ₁ - ζ₀) / 3 ≤ q.1.2.2 →
        (q ∈ S.toTangleB.orientedCarrier ↔ q ∈ T.toTangleB.orientedCarrier)) ∧
      (∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ + (ζ₁ - ζ₀) / 3 ≤ q.1.2.2 →
        (q ∈ S.framing ↔ q ∈ T.framing)) ∧
      S.toTangleB.IsVerticalAt 0 ∧ S.IsFlatAt 0 ∧ S.toTangleB.IsVerticalAt S.height ∧
      S.IsFlatAt S.height ∧
      ∀ {a₁ c₁ : ℕ} (X : FramedTangleB a₁ c₁), X.IsSlabOf S 0 (ζ₀ + 2 * (ζ₁ - ζ₀) / 3) →
        (stacking.tensor (strands (Lc.map Prod.snd))
          (stacking.tensor (stacking.real (twistWordAut (cable.map Prod.snd) ^ k).hom)
            (strands (Rc.map Prod.snd)))).IsClassOf X := by
  have h02 : ζ₀ < ζ₀ + (ζ₁ - ζ₀) / 3 := by linarith
  have h21 : ζ₀ + (ζ₁ - ζ₀) / 3 ≤ ζ₁ := by linarith
  obtain ⟨S, hSe, hiso, hfrlow, hfrhigh⟩ :=
    hsp.exists_reframe hR hφ hε h02 h21 (hh ▸ hζH) hφ0 hφ1
  have hSw : S.width = T.width := (congrArg TangleB.width hSe).trans hw
  have hSh : S.height = T.height := (congrArg TangleB.height hSe).trans hh
  have hocS : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ + (ζ₁ - ζ₀) / 3 ≤ q.1.2.2 →
      (q ∈ S.toTangleB.orientedCarrier ↔ q ∈ T.toTangleB.orientedCarrier) := fun q hq => by
    rw [hSe]
    exact hoc q (by linarith)
  have hfrS : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ + (ζ₁ - ζ₀) / 3 ≤ q.1.2.2 →
      (q ∈ S.framing ↔ q ∈ T.framing) := fun q hq =>
    (hfrhigh q hq).trans (hfr q (by linarith))
  have hζ₁ : 0 < ζ₁ := by linarith
  refine ⟨S, hiso, hSw, hSh, hocS, hfrS, ?_, ?_, ?_, ?_, fun X hX => ?_⟩
  · rw [hSe]
    exact hsp.isVerticalAt_zero hφ hε hζ₁ hφ0
  · refine ⟨min ε ζ₁, lt_min hε hζ₁, fun q hq hz => ?_⟩
    rw [sub_zero] at hz
    have hz1 : q.1.2.2 < ε :=
      lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hz (min_le_left _ _))
    have hz2 : q.1.2.2 < ζ₁ :=
      lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hz (min_le_right _ _))
    rcases (hfrlow q hz2.le).1 hq with h | h
    · obtain ⟨b, -, z, -, rfl⟩ := mem_iUnion₂.1 h
      simp
    · obtain ⟨b, -, z, -, rfl⟩ := mem_iUnion₂.1 h
      have hz1' : z < ε := hz1
      simp [hφ0 z hz1'.le]
  · rw [hSh]
    exact FramedTangleB.isVerticalAt_of_orientedCarrier_iff (by linarith)
      (fun q hq => (hocS q hq).symm) hvtop
  · rw [hSh]
    exact FramedTangleB.isFlatAt_of_framing_iff (by linarith) (fun q hq => (hfrS q hq).symm) hftop
  · refine isClassOf_tensor_twistWordAut_zpow_of_isSlabOf (by linarith) (by linarith) hX
      hsp.sorted hsp.left_mem hsp.cable_mem (fun q hq => ?_) hR hR1 hRx (by rw [hSw]; exact hxW)
      hφ (hφ0 0 hε.le) (hφ1 _ (by linarith)) (fun q hq => ?_) hfrlow
    · rw [hSw, ← hw]
      exact hsp.right_mem q hq
    · rw [hSe]
      exact hsp.mem_iff q hq

/-- **The word on the bottom line of a framed tangle with a turned cable in its bottom
collar**: the signs of the strands on the left of the cable, of the cable and of the strands on
its right. -/
theorem _root_.FramedTangleB.IsSpunCollar.botWord_eq {T : FramedTangleB a c}
    {T' : FramedTangleB a' c'} (hw : T'.width = T.width) (hh : T'.height = T.height)
    {Lc cable Rc : List (ℝ × Bool)} {x₀ R ε ζ₀ ζ₁ : ℝ} {φ : ℝ → ℝ} {k : ℤ}
    (hsp : T'.IsSpunCollar Lc cable Rc x₀ R φ ζ₁) (hR : 0 < R) (hR1 : R ≤ 1) (hRx : R < x₀)
    (hxW : x₀ + R < T.width) (hφ : ContDiff ℝ ∞ φ) (hε : 0 < ε) (hεζ : ε ≤ ζ₀) (hζ : ζ₀ < ζ₁)
    (hζH : ζ₁ < T.height) (hφ0 : ∀ z ≤ ε, φ z = 0)
    (hφ1 : ∀ z, ζ₀ ≤ z → φ z = k * (2 * Real.pi))
    (hoc : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 →
      (q ∈ T'.toTangleB.orientedCarrier ↔ q ∈ T.toTangleB.orientedCarrier))
    (hfr : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 → (q ∈ T'.framing ↔ q ∈ T.framing))
    (hv : ∀ q ∈ T.toTangleB.orientedCarrier, q.1.2.2 < ζ₁ →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0)
    (hf : ∀ q ∈ T.framing, q.1.2.2 < ζ₁ → q.2 = (0, -1, 0))
    (hvtop : T.toTangleB.IsVerticalAt T.height) (hftop : T.IsFlatAt T.height) :
    T'.botWord = Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd) := by
  obtain ⟨S, hiso, hSw, hSh, hocS, hfrS, hv0, hf0, hv1, hf1, hg⟩ :=
    exists_reframed hw hh hsp hR hR1 hRx hxW hφ hε hεζ hζ hζH hφ0 hφ1 hoc hfr hvtop hftop
  have h0 : 0 < ζ₀ + 2 * (ζ₁ - ζ₀) / 3 := by linarith
  have h1 : ζ₀ + 2 * (ζ₁ - ζ₀) / 3 < S.height := by rw [hSh]; linarith
  have hvζ : S.toTangleB.IsVerticalAt (ζ₀ + 2 * (ζ₁ - ζ₀) / 3) :=
    FramedTangleB.isVerticalAt_of_orientedCarrier_iff (by linarith)
      (fun q hq => (hocS q hq).symm)
      (FramedTangleB.isVerticalAt_of_forall_mem_orientedCarrier_of_mem_Ioo
        (z₀ := -1) (z₁ := ζ₁) ⟨by linarith, by linarith⟩ fun q hq hz => hv q hq hz.2)
  have hfζ : S.IsFlatAt (ζ₀ + 2 * (ζ₁ - ζ₀) / 3) :=
    FramedTangleB.isFlatAt_of_framing_iff (by linarith) (fun q hq => (hfrS q hq).symm)
      (FramedTangleB.isFlatAt_of_forall_mem_framing_of_mem_Ioo
        (z₀ := -1) (z₁ := ζ₁) ⟨by linarith, by linarith⟩ fun q hq hz => hf q hq hz.2)
  obtain ⟨a₁, c₁, X₁, hX₁⟩ := FramedTangleB.exists_isSlabOf (T := S) le_rfl h0 h1.le hv0 hvζ
    hf0 hfζ
  obtain ⟨a₂, c₂, X₂, hX₂⟩ := FramedTangleB.exists_isSlabOf (T := S) h0.le h1 le_rfl hvζ hv1
    hfζ hf1
  have hprod : X₂.IsProduct X₁ S :=
    hX₁.isProduct hX₂ (FramedTangleB.isSlabOf_self S) h0.le h1.le
  exact hiso.isotopic.freeEndIsotopic.botWord_eq.trans
    (hprod.1.botWord_eq.trans (hg X₁ hX₁).1.1)

/-- **A cable turned in the bottom collar.** Let the framed tangle `T` consist, below the height
`ζ₁`, of vertical strands of the plane `y = 0` with the framing `(0, -1, 0)`, and let it be
vertical with this framing near its top. Let `T'` be a framed tangle in a box of the same size
that has the oriented image and the framing of `T` above the height `ζ₀ < ζ₁`, and in which,
below `ζ₁`, the strands of a cable are turned rigidly about a vertical axis by a phase `φ` that
vanishes up to a height `ε > 0` and is `k` full turns from `ζ₀` on, framed by the normal vector
of the band of the cable, the other strands staying vertical outside the cylinder of the cable
(`FramedTangleB.IsSpunCollar`). Then the class of `T'` is the `k`-th power of the twist of the
word of the cable, between the vertical strands of the other strands, followed by the class of
`T`. -/
theorem eq_comp_of_isSpunCollar {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (hw : T'.width = T.width) (hh : T'.height = T.height) {Lc cable Rc : List (ℝ × Bool)}
    {x₀ R ε ζ₀ ζ₁ : ℝ} {φ : ℝ → ℝ} {k : ℤ} (hsp : T'.IsSpunCollar Lc cable Rc x₀ R φ ζ₁)
    (hR : 0 < R) (hR1 : R ≤ 1) (hRx : R < x₀) (hxW : x₀ + R < T.width) (hφ : ContDiff ℝ ∞ φ)
    (hε : 0 < ε) (hεζ : ε ≤ ζ₀) (hζ : ζ₀ < ζ₁) (hζH : ζ₁ < T.height)
    (hφ0 : ∀ z ≤ ε, φ z = 0) (hφ1 : ∀ z, ζ₀ ≤ z → φ z = k * (2 * Real.pi))
    (hoc : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 →
      (q ∈ T'.toTangleB.orientedCarrier ↔ q ∈ T.toTangleB.orientedCarrier))
    (hfr : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 → (q ∈ T'.framing ↔ q ∈ T.framing))
    (hv : ∀ q ∈ T.toTangleB.orientedCarrier, q.1.2.2 < ζ₁ →
      q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0)
    (hf : ∀ q ∈ T.framing, q.1.2.2 < ζ₁ → q.2 = (0, -1, 0))
    (hvtop : T.toTangleB.IsVerticalAt T.height) (hftop : T.IsFlatAt T.height) {w : List Bool}
    {f f' : FramedHom (Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd)) w}
    (hcl : f.IsClassOf T) (hcl' : f'.IsClassOf T') :
    f' = stacking.comp (stacking.tensor (strands (Lc.map Prod.snd))
      (stacking.tensor (stacking.real (twistWordAut (cable.map Prod.snd) ^ k).hom)
        (strands (Rc.map Prod.snd)))) f := by
  obtain ⟨S, hiso, hSw, hSh, hocS, hfrS, hv0, hf0, hv1, hf1, hg⟩ :=
    exists_reframed hw hh hsp hR hR1 hRx hxW hφ hε hεζ hζ hζH hφ0 hφ1 hoc hfr hvtop hftop
  exact (stacking.isComp_iff _ _ _).1
    (isComp_of_lower_slab (ζ₁ := ζ₁) hSw.symm hSh.symm (by linarith) (by linarith) (by linarith)
      (by rw [hSh]; linarith) hocS hfrS hv hf hv0 hf0 hv1 hf1 (fun X hX _ _ => hg X hX) hcl
      (hcl'.of_freeEndIsotopic hiso.isotopic.freeEndIsotopic))

end FramedHom

end TangleB
