/-
The curves of the lines of a generator and a page, for all fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ConstantStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPlugCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndPartners
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeScales
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelledEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinearDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageClockSupport
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageRows
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugSurfaces
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.OneMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PageSurfaces
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ReferenceCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidPlugStarts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillUnique
import Canon.Lemmas.SeibergWitten.VortexSurface.UnturnedCurves

/-!
# The lines of a page and their curves

For a generator of a Heegaard diagram and a page of its plug there are exact solutions of the
Seiberg-Witten equations with two clocks. They run from the generator to the same generator with one
more turn of the short orbit. For all fine fields their holomorphic curve is at rest over a wide
strip. The bounds of this strip do not depend on the lines.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_isPageCurve`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation
open HeegaardFloer Manifold Metric MonopoleFloer SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The disc of a surface may be written in another way. -/
private theorem AlignedField.RigidSurface.exists_iff_of_eq {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
    {q q' : ℂ → SymmetricProductSpace S g} {x : SymmetricProductSpace S g} {k m n : ℕ}
    {σ₀ : Option ℂ} (h : q = q') (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀) :
    ∃ R' : N.RigidSurface K κ ℓ C η q' u G₁ G₂ x k m n δ₁ η₁ σ₀,
      ∀ Φ : ∀ q, N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀ → Prop, Φ q R ↔ Φ q' R' := by
  subst h
  exact ⟨R, fun _ => .rfl⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ}
  [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The curves of the lines of a page.** For a generator `x` and a page `X` there are lines with
two clocks from `x` with `k` turns to `x` with `k + 1` turns, for all fine fields. Their curve rests
at `x`, and it leads from one static end to the other. -/
theorem exists_holds_isPageCurve (hE : IsGenericDiagram E)
    (hD : IsPlugDiagram E.upper E.lower c T)
    (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
    {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
    (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
    (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
    {A : ℕ → Set Y} {ε δ : ℕ → ℝ} {δ₀ : ℝ} (hA : IsAligning F w A P ν ε δ δ₀)
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) {or : E.Orientations}
    (Ω : StripSigns E or P ν δ₀)
    {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {n₀ : ℕ} (hn₀ : ∀ x j, |x' x j| ≤ n₀) (hT : T ≤ n₀)
    (x : E.spinGenerators s) (X : (F 0).PageDisc) :
    ∃ O ∈ 𝓝 ((0 : ℝ), X.point 0), ∀ {O' : Set (ℝ × Y)} (Z : X.Clocks O'), O' ⊆ O →
      ∃ (κ ℓ : ℝ) (C : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ), 0 < κ ∧ 0 < ℓ ∧
      ∃ b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds,
        (∀ (n : ℕ) {d : ℝ} (sc : FineScale w d) (K : ℝ), b n { sc with bound := K } = b n sc) ∧
        ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
        HoldsWithScale F w A P ν ε δ fun {n h H _ _} sc η N =>
          ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
            (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ k : ℕ, (k + 1 : ℕ) < T →
            ∃ (v : (y : Y) → TangentSpace (𝓡 3) y) (δ₁ η₁ : ℝ)
              (R : N.RigidSurface (K h H.stretch H.radius) κ ℓ C η (fun _ => x.1.1) v (G x) (G x)
                x.1.1 k (k + 1) 2 δ₁ η₁ (some X.time)) (Z₁ : StripSize (E.genus + 1 - 1))
              (l l' : N.StripLabel Ω sc n₀ m), δ₁ ≤ 1 / 10 ∧ η₁ ≤ 1 / 4 ∧
              direction N.isFrame v = m ∧ (∀ y, v y = N.vector (m y) y) ∧
              ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) ∧
              (∀ y, v y ≠ 0) ∧ R.IsPage (x' x) Z ∧ R.HasEnds x.1.1 ∧
              N.IsStripSize sc Z₁ ∧ Z₁.toStripBounds = b n sc ∧ N.HasEnds Ω sc η n₀ Q Z₁ ∧
              l.1 = (N.liftEnd η x.1 (x' x, k), 0) ∧ l'.1 = (N.liftEnd η x.1 (x' x, k + 1), 0) ∧
              ∃ x₁ x₂ z, R.AreLines x.1.1 ε₁ x₁ x₂ z ∧ ∃ θ A' φ X',
                N.IsPageCurve Ω sc Z₁ v R.weight R.test θ A' φ z l l' X' := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hp : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hg : 0 < E.genus + 1 - 1 := by simpa using hE.genus_pos
  have hf : IsProfile (1 / 2) vortexProfile :=
    (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec
  obtain ⟨D⟩ := hE.nonempty_regularDisc_const (p := 3) (by norm_num) (by norm_num) x.1.2
  obtain ⟨D⟩ := D.nonempty_halfTurn
  rw [show Duality.halfTurn (.const (closedBall (0 : ℂ) 1) x.1.1) = .const _ x.1.1 from rfl,
    ← hz] at D
  -- the numbers before the page
  obtain ⟨ε₂, hε₂, η₂, hη₂, hcurve⟩ := exists_holds_isWideCurve_const (L := L) hf hD
  obtain ⟨η₃, hη₃, O₁, hO₁, hrows⟩ := hA.exists_holds_rows hf hF hD X
  obtain ⟨δ₄, hδ₄, η₄, hη₄, hlines⟩ := AlignedField.RigidSurface.exists_isPlugStart (M := Y)
    (o := -o) (ι := E.inclusion) (L := L) hD hg hf
  obtain ⟨O₂, hO₂, hpage⟩ := exists_holds_isPage (δ₀ := min δ₄ (1 / 10))
    (η₀ := min (min η₂ η₃) (min η₄ (1 / 4))) (by positivity) (by positivity) hE hD hz hF ht hcl
    hwind hv hw hA hx' hm hm1 x X
  have hT0 : 0 < T := by linarith [hD.lt]
  have hXt : X.time.im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [X.im_time]
    constructor <;> linarith [hD.lt]
  obtain ⟨O₃, hO₃, hchart⟩ := hF.exists_hasPlaneChart hD.lt hXt (X.place 0)
  have h0 : ((0 : ℝ), X.point 0) = (F 0).backMap (2 + I * X.time, X.place 0) := by
    rw [← (F 0).planeMap_zero, ← X.planeMap_eq (z := 0) (by simpa using X.radius_pos.le), zero_re]
  refine ⟨O₁ ∩ O₂ ∩ O₃, inter_mem (inter_mem hO₁ hO₂) (h0 ▸ hO₃), fun {O'} Z hO' => ?_⟩
  obtain ⟨κ, ℓ, C, K, hκ, hℓ, hpage⟩ := hpage Z fun p hp => (hO' hp).1.2
  refine ⟨κ, ℓ, C, K, hκ, hℓ, ?_⟩
  obtain ⟨b₁, hb₁, hcurve⟩ := hcurve hF hwind hw hA Ω D (hx' x) hκ hℓ (C := C) (K := K)
  obtain ⟨E₁, hE₁, hlin⟩ := hA.exists_holds_isLinearClass hF hD hwind hw hf K
  obtain ⟨E₂, -, hex⟩ := hA.exists_holds_isExchangeScale hw
  obtain ⟨ε₀, hε₀, hone⟩ := exists_holds_hasOneMonopole_of_isStill (s := s) hD hz hF hcl hv hwind
    hm hm1 hw hA hE ht
  obtain ⟨K₁, A₁, hK₁, hends⟩ := Ω.exists_holds_isEnd hD hF hwind hw hA D (hx' x) 0 m
  obtain ⟨k₀, hk₀, href⟩ :=
    exists_holds_isEndCurve_endCurve hE hD hz hF hcl ht hv hwind hm hm1 hw hA Ω n₀
  -- the bounds of the strip
  let b (n : ℕ) {d : ℝ} (sc : FineScale w d) : StripBounds :=
    { K := max (b₁ n sc).K (max (K₁ n sc) (k₀ n sc))
      κ := max (b₁ n sc).κ (max (3 * (K₁ n sc / 2)) (k₀ n sc))
      A := max (b₁ n sc).A (max (A₁ n) (k₀ n sc))
      ℓ := ε n * δ n / 40
      inner := max (b₁ n sc).inner (k₀ n sc)
      ends := max (b₁ n sc).ends (k₀ n sc)
      exchange := max (max (max E₂ (E₁ n sc)) (4 * (b₁ n sc).K)) (k₀ n sc)
      K_pos := lt_max_of_lt_left (b₁ n sc).K_pos
      κ_pos := lt_max_of_lt_left (b₁ n sc).κ_pos
      A_nonneg := le_max_of_le_left (b₁ n sc).A_nonneg
      ℓ_pos := div_pos (mul_pos (hA.pos_left n) (hA.pos_right n)) (by norm_num)
      inner_nonneg := le_max_of_le_left (b₁ n sc).inner_nonneg
      ends_nonneg := le_max_of_le_left (b₁ n sc).ends_nonneg }
  refine ⟨b, fun n d sc M => by simp only [b, hb₁, hE₁, hk₀, hK₁], ε₀, hε₀, fun ε₁ hε₁ hfine => ?_⟩
  -- the sizes
  have hsize : HoldsWithScale F w A P ν ε δ fun {n h H μ B} sc _ _ => 156 ≤ sc.room ∧ 2 < h ∧
      0 < sc.bound ∧ ε n ∈ Ioc (0 : ℝ) (1 / 4) ∧ sc.right + sc.room / 4 + 1 ≤ H.radius 0 ∧
        0 < sc.right + sc.room / 4 + 1 ∧ (F n).HasPlaneChart X.time O₃ ∧
          sc.handle.IsRaised H sc.left sc.right ∧ 1 / 4 < sc.handle.tubeWidth := by
    refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH hW _ => ?_⟩
    filter_upwards [hA.tendsto.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4), hchart]
      with n h2 h3
    filter_upwards [eventually_gt_atTop 0] with K hK
    refine .of_forall fun α H' hH' _ => .of_forall fun B => .of_forall fun η =>
      .of_forall fun μ N _ => ?_
    have h4 := H'.tubeLength_le_core.trans (H'.le_radius 0 le_rfl)
    have h5 := hH.add_le_tubeLength
    rw [← hH'.tubeLength_eq] at h5
    exact ⟨hl, by linarith, hK, ⟨hA.pos_left n, h2⟩, by linarith,
      by linarith [hH.one_le, hH.add_le, hH.lt], h3, hH', by norm_num [hW]⟩
  refine (((hpage.and (hcurve.and (hlin.and hex))).and (href.and hends)).and
    (((hrows Z fun p hp => (hO' hp).1.1).and ((hone ε₁ hε₁ hfine x (x' x) (hx' x)).and
      ((hA.holds_isStill_eq hw).and (hA.holds_isStill_stillField hD hw n₀)))).holdsWithScale.and
      (hsize.and (hA.holds_sizes hF hD hwind
        (show (0 : ℝ) < 1 / 4 by norm_num)).holdsWithScale))).mono ?_
  rintro n h H μ B sc η N ⟨⟨⟨⟨hμ, hB, hpage⟩, hcurve, hlin, hex⟩, ⟨hbound, href⟩, hends⟩,
    ⟨hrows, hone, hstill, hfield⟩, ⟨hroom, hh, hbd, hεn, hrad, hrad0, hchart, hraised, hwidth⟩, hh0,
    hB', hμε, -, -, hAF, hAt, -⟩ G G₀ Q hN hQ hG₀ hs k hk
  let v (y : Y) : TangentSpace (𝓡 3) y := N.vector (m y) y
  have hv0 : ∀ y, v y ≠ 0 := N.vector_ne_zero hm1
  have hvs := N.contMDiff_vector_comp hm
  have hdir : direction N.isFrame v = m := ExactField.direction_eq_of_frame_eq _ rfl hm1
  obtain ⟨δ₁, η₁, R, hδ₁, hη₁, hR, hRe, hRu⟩ := hpage G G₀ Q hN hQ hs k hk
  obtain ⟨Z', hZb, hZ'⟩ := N.exists_isStripSize sc hroom hbd hw hh (by linarith [hεn.2]) hμ
    { b₁ n sc with
      exchange := max (max E₂ (E₁ n sc)) (4 * (b₁ n sc).K)
      ℓ := ε n * δ n / 40
      ℓ_pos := (b n sc).ℓ_pos } rfl
  let Z₁ : StripSize (E.genus + 1 - 1) := { Z' with toStripBounds := b n sc }
  have hZ₁ : N.IsStripSize sc Z₁ := { hZ' with ℓ_eq := rfl }
  have hZk : Z₁.toStripBounds.IsAtLeast (k₀ n sc) :=
    ⟨(le_max_right _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _), le_max_right _ _, le_max_right _ _,
      le_max_right _ _⟩
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius (show 0 < h + 1 by linarith)]
  have hB1 : 1 / 10 < B := by linarith [sc.right_pos, sc.room_pos]
  have hε' : 0 < 1 - 2 * ε n := by linarith [hεn.2]
  -- the labels
  have hkT : (k : ℝ) < T := (Nat.cast_lt.2 k.lt_succ_self).trans hk
  have hlab {i : ℕ} (hi : (i : ℝ) < T) : IsEndLabel P n₀ x.1 (x' x, i) :=
    ⟨fun j => ⟨hx' x j, hn₀ x j⟩, Nat.cast_le.1 (hi.le.trans hT)⟩
  have hcur {i : ℕ} (hi : (i : ℝ) < T) : N.IsEndCurve Ω sc (k₀ n sc) m (N.liftEnd η x.1 (x' x, i))
      (N.endCurve Ω sc m (N.liftEnd η x.1 (x' x, i))) :=
    hQ ▸ href G₀ Q s hN.frame_eq hN.form_eq hN.isFieldPath hN.isFitting hQ hs x.1 x.2 _ (hlab hi) hi
  let l : N.StripLabel Ω sc n₀ m := ⟨(N.liftEnd η x.1 (x' x, k), 0), by simp, k₀ n sc, hbound, _,
    hcur hkT⟩
  let l' : N.StripLabel Ω sc n₀ m := ⟨(N.liftEnd η x.1 (x' x, k + 1), 0), by simp, k₀ n sc, hbound,
    _, hcur hk⟩
  obtain ⟨θ, hθ⟩ := N.exists_isEdgeFunction (x := (1 - 2 * ε n) * (ε n * δ n / 80))
    (r₁ := sc.right + sc.room / 4) (r₂ := sc.right + sc.room / 4 + 1) hD.lt hμ (hA.pos_right n) hεn
      (fun q hq hq2 => (hAF q hq hq2).1)
      (mul_pos hε' (by linarith [(b n sc).ℓ_pos, show (b n sc).ℓ = ε n * δ n / 40 from rfl]))
      (by linarith) hrad0 hrad (by linarith)
  obtain ⟨θ, hθ, hθ1⟩ := hθ.exists_eventually_eq_one
  have hwO (p : ℝ × Y) (hp : p ∈ O') := hchart.exists_winding_eq hT0 (hO' hp).2
  -- the disc of the surface
  obtain ⟨R', hR'⟩ := R.exists_iff_of_eq (q' := fun ζ => stripForm (.const _ x.1.1) (ζ.re, ζ.im))
    (funext fun ζ => (stripForm_const x.1.1 _).symm)
  have hRu' := (hR' fun _ R => R.IsUniform sc fun j _ => x' x j).1 hRu
  have hRe' := (hR' fun _ R => R.HasEnds x.1.1).1 hRe
  have hRf := (hR' fun _ R => R.field = fun _ => G x).1 hR.field_eq
  have hRt := (hR' fun q R => ∀ i, ∀ p ∈ N.surface q R.curve, p.2 ∉ tsupport (R.test i)).1
    fun i p hp => hR.notMem_tsupport hT0 hwO hAt hμ ⟨hεn.1, by linarith [hεn.2]⟩ hB0 i hp
  obtain ⟨Q', hQ', hrows⟩ := (hR' fun _ R => ∃ Q : ℝ → ℝ → ℝ → ℝ → Prop,
    (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0, Q l ε' S r) ∧
    ∀ {ε₅ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field Y} {z : ℝ → ℝ → MonopoleFloer.Field Y}
      (Λ : R.toSolvable.LineStart vortexProfile ε₅ x₁ x₂ z),
      ε₅ ≤ pairBound Y (E.genus + 1 - 1) vortexProfile → Q Λ.l Λ.ε' Λ.S Λ.r →
      AreClockModes N.isFrame v R.unit R.weight R.test Λ.A Λ.φ fun i ρ =>
        unitMode N.isFrame v R.unit (1 / 2) vortexProfile Λ.σ Λ.d Λ.foot
          (clockNormal N.isFrame v R.unit Λ.σ (R.weight i) (R.test i)) ρ).1
    ⟨_, hrows R hR (hη₁.trans ((min_le_left _ _).trans (min_le_right _ _))) hv0 hvs,
      fun Λ h1 h2 => have h3 := h2 Λ h1 rfl rfl rfl rfl; ⟨h3.1, h3.2.1, h3.2.2⟩⟩
  -- its curve
  obtain ⟨θ', p, ⟨O₀, hO₀, hθO, hO₀s⟩, hθθ, hθs, hθ0, hp', hcurve⟩ := hcurve hθ R' hRu'
    (hη₁.trans ((min_le_left _ _).trans (min_le_left _ _))) hv0 hvs (.refl _) hRt
  refine ⟨v, δ₁, η₁, R, Z₁, l, l', hδ₁.trans (min_le_right _ _),
    hη₁.trans ((min_le_right _ _).trans (min_le_right _ _)), hdir, fun _ => rfl, hvs, hv0, hR, hRe,
    hZ₁, rfl, fun t y u hy ht hu hT => ⟨(hfield y u hu).frame_eq, k₀ n sc, hZk, href G₀ Q t
      hN.frame_eq hN.form_eq hN.isFieldPath hN.isFitting hQ ht y hy u hu hT⟩, rfl, rfl,
    (hR' fun q R => ∃ x₁ x₂ z, R.AreLines x.1.1 ε₁ x₁ x₂ z ∧ ∃ θ A' φ X',
      N.IsPageCurve Ω sc Z₁ v R.weight R.test θ A' φ z l l' X').2 ?_⟩
  -- the lines
  obtain ⟨G₁, G₂, h3, h4, h5⟩ := hRe'.exists_isVariant ⟨x.1.2.2, x.1.2.1⟩ ⟨x.1.2.2, x.1.2.1⟩
  have hAs : Disjoint (A n) ((F n).short.image (F n).short.radius) := by
    rw [disjoint_left, (hF.short_eq n).1]
    rintro _ hy ⟨p, hp, rfl⟩
    obtain ⟨t, -, ht⟩ := hAt _ hy
    have h1 := hwind _ ⟨p, hp, ((hF.short_eq n).2 p).symm⟩
    rw [← hF.winding_eq n, ht, norm_exp] at h1
    norm_num at h1
  obtain ⟨x₁, x₂, z, hz, Λ, ⟨r, hΛ⟩, -, hΛp⟩ := hlines R' (hδ₁.trans (min_le_left _ _))
    (hη₁.trans ((min_le_right _ _).trans (min_le_left _ _))) hRu'.hasRoom hraised hroom hwidth hB0
    hw hμ hεn.1 hAs (by rw [hdir, ← hQ]; exact hN.isFitting) hv0 hvs ((hF.isFine_iff n).2 hfine) h3
    h4 h5 (p := fun l ε' S r K τ => p l ε' S r K τ ∧ Q' l ε' S r) (by
      filter_upwards [hp', hQ'] with l h1 h2
      filter_upwards [h1, h2] with ε' h1 h2
      filter_upwards [h1, h2] with S h1 h2
      filter_upwards [h1, h2] with r h1 h2 K
      exact (h1 K).mono fun τ h => ⟨h, h2⟩)
  let Λ' := Λ.mono (pairBound_le_lineBound Y (E.genus + 1 - 1) vortexProfile)
  obtain ⟨d₁, hd₁, X', hXZ, hXμ, hXS, hXΩ, -, ⟨Γ, K', ℓ', D', O, hplan, hμℓ, hℓ', hΓ, hΓW, hXS',
    hD', hcar, hX'⟩, hXL⟩ := hcurve Λ' hε₂ hΛp.1
  have hZℓ : Z'.ℓ = ε n * δ n / 40 := hZ'.ℓ_eq
  have hZK : Z'.K = (b₁ n sc).K := (congrArg StripBounds.K hZb).trans rfl
  have hZκ : Z'.κ = (b₁ n sc).κ := (congrArg StripBounds.κ hZb).trans rfl
  have hZA : Z'.A = (b₁ n sc).A := (congrArg StripBounds.A hZb).trans rfl
  have hZi : Z'.inner = (b₁ n sc).inner := (congrArg StripBounds.inner hZb).trans rfl
  have hZe : Z'.ends = (b₁ n sc).ends := (congrArg StripBounds.ends hZb).trans rfl
  have hZE : Z'.exchange = max (max E₂ (E₁ n sc)) (4 * (b₁ n sc).K) :=
    (congrArg StripBounds.exchange hZb).trans rfl
  obtain ⟨hclass, hXL⟩ := hXL hZ' hZK.ge hZκ.ge hZA.ge hZi.ge hZe.ge
  -- the modes in the place of the clocks
  have hu1 (y : Y) : direction N.isFrame v y ⬝ᵥ direction N.isFrame v y = 1 := by rw [hdir, hm1]
  have hA' := (hR' fun _ R => ∀ i, Disjoint (tsupport (R.test i)) (A n)).1
    (hR.disjoint_tsupport hT0 hwO hAt)
  have hmodes : AreClockModes N.isFrame v (fun t => N.exchangeUnit (R'.field t).field) R'.weight
      R'.test Λ.A Λ.φ fun i ρ => unitMode N.isFrame v R'.unit (1 / 2) vortexProfile Λ.σ d₁ Λ.foot
        (clockNormal N.isFrame v R'.unit Λ.σ (R'.weight i) (R'.test i)) ρ := by
    refine (hrows (Λ.narrow hd₁) le_rfl hΛp.2).congr hvs hv0 R'.hasSurface.isSteady_field
      (R'.toSolvable.isSteady_exchangeUnit hu1 hB1 hB) fun t y hy => ?_
    exact R'.toSolvable.exchangeUnit_eq hB1 (fun h => (R'.toSolvable.notMem_tsupport 0 y hy).1
      (interior_subset (R'.hasSurface.subset_interior h))) (disjoint_left.1 (hA' 0) hy) t
  -- the line in the plug
  have hlin := hlin hZ' (hZE.ge.trans' ((le_max_right _ _).trans (le_max_left _ _))) R' hℓ
    hRu'.hasRoom hθ (by linarith) ⟨O₀, hO₀, hθO, hO₀s⟩ hθθ hθs hθ0 Λ' hΛ.four_mul_lt
  have hcurve' := hD'.isPlugCurve hd₁ hcar hplan hroom hraised hB0 hΓ hZ' (hZℓ ▸ hℓ'.1)
    (by rw [hZK, hZE]; exact le_max_right _ _) (by rw [hZK, hZℓ]; exact hX') hXS' hXL.isWide hO₀ hθO
      hO₀s hθ1 hlin
  let Λ₁ := AlignedField.SolvableSurface.plugLine hRu'.isPlugSurface hΛ hcurve' hclass hXL
  let Λ₂ : N.PlugLine sc Z₁ vortexProfile N.isFrame v := Λ₁.withBounds (b n sc)
    (hZK.trans_le (le_max_left _ _)) (hZκ.trans_le (le_max_left _ _))
    (hZA.trans_le (le_max_left _ _)) hZℓ.symm (hZi.trans_le (le_max_left _ _))
    (hZe.trans_le (le_max_left _ _)) (hZE.trans_le (le_max_left _ _))
  -- its ends
  have hG : N.stillField η (x' x) = G x :=
    hstill _ _ _ (Classical.epsilon_spec ⟨_, hN.isStill x⟩) (hN.isStill x)
  have hframe : (G x).frame = N.frame := (hN.isStill x).frame_eq
  have hcur' {i : ℕ} (hi : (i : ℝ) < T) : N.IsEndCurve Ω sc (k₀ n sc) m (G x, x.1, i)
      (N.endCurve Ω sc m (N.liftEnd η x.1 (x' x, i))) :=
    (congrArg (fun G => N.IsEndCurve Ω sc (k₀ n sc) m (G, x.1, i)
      (N.endCurve Ω sc m (N.liftEnd η x.1 (x' x, i)))) hG).mp (hcur hi)
  have hends {ς : ℤˣ} (hς : ς = 1 ∨ ς = -1) {i : ℕ} (hi : (i : ℝ) < T) :
      ∃ X₀, X'.IsEnd N.isFrame v Z₁ ((ς : ℤ) : ℝ) X₀ ∧ X₀.HasSameEnd N.isFrame v Z₁
        ((N.endCurve Ω sc m (N.liftEnd η x.1 (x' x, i))).curve.turned (N.wholeTurn 0)) := by
    let Λ₀ (t : ℝ) : (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (E.genus + 1 - 1) → ℂ) :=
      (GLUB.fibreDeriv D.chart ((t, 0), CR.rep D.curve (t, 0))).comp (Γ (t, 0))
    have hΛ₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (v) : Λ₀ t v = Ω.restFrame (ε n * δ n) x.1 t v :=
      hΓW (t, 0) ⟨ht, mem_univ _⟩ v
    have hr : 4 * Λ'.r < R'.radius := hΛ.four_mul_lt
    exact hends hZ₁ ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)) D
      hplan (by linarith [hμℓ.2]) hℓ' (convergesAtEnd_frameInChart_const (Λ₀ := Λ₀) D
        (fun q hq v => (hΓW q hq v).trans (hΛ₀ _ hq.1 v).symm) ς)
      (fun t ht v => (hΛ₀ t ht v).trans (by rw [middleTurn_zero]; rfl)) hΓ R' hRu'
      (hς.imp (fun h => ⟨h, rfl, rfl⟩) fun h => ⟨h, rfl, rfl⟩) (hN.isStill x) Λ'
      (by linarith [R'.radius_pos]) hXμ hXΩ (by simp [hXZ]) (by simp [hXZ]) hXS' hD' hX'
      Λ₂.hasLine.isWide rfl (hcur' hi) hZk rfl hframe rfl
  have h₀ := hends (.inr rfl) hkT
  have h₁ := hends (.inl rfl) hk
  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h₀
  rw [Units.val_one, Int.cast_one] at h₁
  obtain ⟨X₀, hX₀, hX₀'⟩ := h₀
  obtain ⟨X₁, hX₁, hX₁'⟩ := h₁
  have hone := hone (G x) G₀ Q (hN.isStill x) hN.frame_eq hN.form_eq hN.isFieldPath hN.isFitting
    hQ hs
  have hturn (i : ℕ) (hi : (i : ℝ) < T) (t : ℝ) : N.exchangeUnit (R'.field t).field =
      N.exchangeUnit (N.endCurve Ω sc m (N.liftEnd η x.1 (x' x, i))).form := by
    rw [hRf, (hcur' hi).form_eq]
  refine ⟨x₁, x₂, z, hz, fun _ => θ', Λ.A, Λ.φ, X', hXZ, hXS, hA', _, _, X₀, X₁, hmodes,
    ⟨⟨(congrArg ExactField.frame hG).trans hframe, (congrArg ExactField.frame hG).trans hframe⟩,
      ⟨⟨k₀ n sc, hZk, hcur hkT⟩, ⟨k₀ n sc, hZk, hcur hk⟩⟩, ⟨Λ₂, rfl, rfl, rfl⟩, Λ₂.hasLine, hX₀,
      hX₁, hX₀', hX₁', fun y => ⟨?_, ?_⟩, ?_⟩, fun l₀ h1 h2 h3 =>
      Λ₂.exists_isEndPartner (hex Z₁ hZ₁ ?_) hB hraised hAs hdir hm1 ?_ h1 h2 ⟨rfl, rfl⟩
        ⟨h3.symm, rfl⟩⟩
  · exact tendsto_const_nhds.congr fun t => (congrFun (hturn k hkT t) y).symm
  · exact tendsto_const_nhds.congr fun t => (congrFun (hturn (k + 1) hk t) y).symm
  · exact hz.toSolvable.eventually_tendsToField hdir hm1 (hone.mono fun r h => h k hkT)
      (hone.mono fun r h => h (k + 1) hk)
      ((hcur' hkT).isStationary.and ((hcur' hkT).hasLabel ((hF.isFine_iff n).2 hfine)))
      ((hcur' hk).isStationary.and ((hcur' hk).hasLabel ((hF.isFine_iff n).2 hfine)))
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  · intro i j hij
    obtain rfl : i = j := by_contra fun h => hij (Matrix.one_apply_ne h)
    exact ⟨rfl, fun _ _ => rfl⟩

end SeibergWitten.HeegaardPlug
