/-
The curves of the solutions of a rigid disc, with their labels and their signs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurveClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DirectionLimits
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPlaces
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndPartners
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeScales
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelledEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LateClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.OneMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ReferenceCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.UniformDiscSurfaces
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidPlugStarts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortOrbitTube
import Canon.Lemmas.SeibergWitten.VortexSurface.EndTerms

/-!
# The curves of the solutions of a disc

A rigid disc in the symmetric product gives vortices on the pages, and near them there are lines of
monopoles. The line has a curve of operators between the labels of its two ends. The sign of this
curve is the one of the disc, up to weights of the generators and the sign of a mean over the disc.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isLineCurve`
-/

open Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open FarFloer.Signs (levelSum)
open scoped ContDiff ENNReal Manifold Topology
open private IsGenericDiagram.nonempty_regularDisc_upper from
  Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.UniformDiscSurfaces

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ}
  {s : Manifold.VectorFieldClass (𝓡 3) Y}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {ε δ : ℕ → ℝ} {δ₀ : ℝ} (hA : IsAligning F w A P ν ε δ δ₀) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) {or : E.Orientations}
  (Ω : StripSigns E or P ν δ₀) {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
  (hm1 : ∀ y, m y ⬝ᵥ m y = 1)

include hE hD hz hF ht hcl hwind hv hw hA hLT haL hx' hm hm1

set_option maxHeartbeats 400000 in
/-- **The curves of the solutions of a disc.** A rigid disc has a regular disc, clocks of its strip
and ends, such that each rigid surface over the disc, in a field with fine plugs, has lines of
monopoles with a curve between the labels of the ends. The sign of this curve is the product of the
signs of the disc, of its mean and of its ends. -/
theorem exists_isLineCurve (C : (E.Surface × ℝ → ℝ) → ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) :
    ∃ δ₁ > 0, ∃ η₁ > 0, ∀ δ₂ ∈ Ioc 0 δ₁, ∀ η₂ ∈ Ioc 0 η₁,
      ∀ {x y : E.spinGenerators s} {i : ℤ} (q : RigidDisc y x i)
        {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}, Duality.halfTurn u ∈ q.1.2.1 →
        IsRigidDisc E.upper E.lower E.basepoint x.1.1 y.1.1 i u →
    ∃ (j : ℕ) (D : RegularDisc p E.upper E.lower (c.symm 0) x.1.1 y.1.1 u 1)
      (H : Fin 1 → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1))
      (κ ℓ : ℝ) (C₁ : ℕ → ℝ) (y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
      (K₁ : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ), j = i ∧ D.AreClocks H ∧ 0 < κ ∧ 0 < ℓ ∧
      (∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) ∧ AreLiftedEnds P (x' x) y' ∧
    ∃ k' : ℤ, 2 * k' = 1 + levelSum Ω.tori x.1.1 - levelSum Ω.tori y.1.1 ∧
    ∃ n₁ : ℕ, ∀ n₀ ≥ n₁, ∃ b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds,
      (∀ (n : ℕ) {d : ℝ} (sc : FineScale w d) (K : ℝ), b n { sc with bound := K } = b n sc) ∧
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
      HoldsWithScale F w A P ν ε δ fun {n d H' _ _} sc η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
        Q.direction = m → G₀.HasMildZeros → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        (∃ G₂, N.IsStill η y' G₂) ∧ ∃ v : (y : Y) → TangentSpace (𝓡 3) y,
          ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) ∧
          (∀ y, v y ≠ 0) ∧ direction N.isFrame v = m ∧ (∀ y, v y = N.vector (m y) y) ∧
        ∀ G₂, N.IsStill η y' G₂ → ∀ k : ℕ, (F n).action y.1.1 + (k + j : ℕ) ≤ a →
        ∃ (R : N.RigidSurface (K₁ d H'.stretch H'.radius) κ ℓ C₁ η
            (fun ζ => stripForm u (ζ.re, ζ.im)) v (G x) G₂ x.1.1 k (k + j) 1 δ₂ η₂)
          (Z : StripSize (E.genus + 1 - 1)) (l l' : N.StripLabel Ω sc n₀ m) (Z₁ T' : Set ℂ),
          R.HasClocks H ∧ R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube)
            (fun _ => k) (fun _ => k) (fun _ => k + j) (fun _ => (F n).short.rotation 0) R.ends
            (N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) R.curve) R.σ R.weight R.test ∧
          N.IsStripSize sc Z ∧ Z.toStripBounds = b n sc ∧ N.HasEnds Ω sc η n₀ Q Z ∧
          Z.ArePlaces Z₁ T' ∧
          l.1 = (N.liftEnd η x.1 (x' x, k), 0) ∧ l'.1 = (N.liftEnd η y.1 (y', k + j), k') ∧
          IsEndLabel P n₀ x.1 (x' x, k) ∧ IsEndLabel P n₀ y.1 (y', k + j) ∧
        ∀ t > 0, ∃ (x₁ x₂ : ℝ → MonopoleFloer.Field Y) (z : ℝ → ℝ → MonopoleFloer.Field Y),
          R.AreLines y.1.1 ε₁ x₁ x₂ z ∧ ∃ X θ A' φ, X.Z ⊆ thickening t Z₁ ∧
          ∀ k₀ : Weight × PageFunction c, (∀ t, k₀.1.1 t = (H 0).im (-t)) →
            (∀ p, k₀.2.1 p = -((H 0).re (2 - p.2) * (H 0).weight p.1)) →
            N.IsLineCurve Ω sc Z v (R.weight 0) (R.test 0) T' θ A' φ z l l'
              ((if 0 < discMeans (fun h => C h.1) u 0 (Prod.map Weight.velocity id k₀) then -1
                else 1) * (Ω.weight x.1 * Ω.weight y.1 * Ω.parity y.1 * q.sign or)) X := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hg : 0 < E.genus + 1 - 1 := by simpa using hE.genus_pos
  have hf : IsProfile (1 / 2) vortexProfile :=
    (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec
  obtain ⟨C₀, ε₁, η₁, hε₁, hη₁, hC₀, hcurve⟩ := exists_holds_isWideCurve (M := Y) (o := -o)
    (ι := E.inclusion) (L := L) hD hf
  obtain ⟨δ₁, hδ₁, η₁', hη₁', hline⟩ := AlignedField.RigidSurface.exists_isPlugStart (M := Y)
    (o := -o) (ι := E.inclusion) (L := L) hD hg hf
  refine ⟨δ₁, hδ₁, min η₁ η₁', lt_min hη₁ hη₁', fun δ₂ hδ₂ η₂ hη₂ x y i q u hu hu' => ?_⟩
  obtain ⟨j, D, H, κ, ℓ, C₁, e, y', K₁, hj, hH, hκ, hℓ, he, hy', hxy, hsurf⟩ :=
    exists_holds_exists_uniformSurface hE hD hz hF hcl hv hwind hw hA hx' hp hp' hu' hδ₂.1 hη₂.1
  obtain ⟨k', G, S₀, A', hk', hclock⟩ := Ω.exists_eventually_isDiscClock hA q hu D hH hκ hℓ he
    fun h => C h.1
  refine ⟨j, D, H, κ, ℓ, C₁, y', K₁, hj, hH, hκ, hℓ, hy', hxy, k', hk', ?_⟩
  obtain ⟨K₀, K', ℓ', hK₀, hcurve⟩ := hcurve hF hwind hw hA D hκ hℓ (fun j => (he j).1)
    (fun j => (he j).2) (hclock.mono fun n h => h.1) (C' := C₁) (K := K₁)
  obtain ⟨E'', hE''0, hlin⟩ := hA.exists_holds_isLinearClass hF hD hwind hw hf K₁
  obtain ⟨Dx⟩ := IsGenericDiagram.nonempty_regularDisc_upper hE hp hp' x.1.2
  obtain ⟨Dy⟩ := IsGenericDiagram.nonempty_regularDisc_upper hE hp hp' y.1.2
  rw [← hz] at Dx Dy
  obtain ⟨Kx, Ax, hKx, hendx⟩ := Ω.exists_holds_isEnd hD hF hwind hw hA Dx (hx' x) 0 m
  obtain ⟨Ky, Ay, hKy, hendy⟩ := Ω.exists_holds_isEnd hD hF hwind hw hA Dy hy' k' m
  -- the numbers of the clock
  choose A₁ t₁ ht₁ hnum using fun (n : ℕ) (d : ℝ) (sc : FineScale w d) (K₂ ℓ₂ : ℝ) =>
    exists_isClock_wideCurve (F := F n) (H := sc.handle) (P := P) (ν := ν) (ε := ε n) (δ := δ n)
      (K := K₂) (κ := κ) (ℓ := ℓ₂) (l := 9) (a₀ := sc.start + sc.room / 2 + 3 / 2) (a₁ := sc.strip)
      (b₁ := sc.right) (X₀ := fun j z => e j (z.im, z.re)) hD D H 0 (G n) (S₀ n) (A' n)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (∑ j, |x' x j| + ∑ j, |y' j| + |(k' : ℝ)| + |a|)
  obtain ⟨E', hE'0, hE'⟩ := hA.exists_holds_isExchangeScale hw
  refine ⟨n₁, fun n₀ hn₀ => ?_⟩
  -- the bounds of the reference ends
  obtain ⟨k₀, hk₀, href⟩ :=
    exists_holds_isEndCurve_endCurve hE hD hz hF hcl ht hv hwind hm hm1 hw hA Ω n₀
  -- the bounds of the strip
  have hℓpos (n : ℕ) : 0 < ε n * δ n / 40 := by
    have h1 := hA.pos_left n
    have h2 := hA.pos_right n
    positivity
  let K₂ (n : ℕ) {d : ℝ} (sc : FineScale w d) : ℝ :=
    max (K₀ n sc) (max 1 (max (Kx n sc) (Ky n sc)))
  have hK₂ (n : ℕ) {d : ℝ} (sc : FineScale w d) : 0 < K₂ n sc :=
    lt_max_of_lt_right (lt_max_of_lt_left one_pos)
  let B (n : ℕ) {d : ℝ} (sc : FineScale w d) : StripBounds :=
    { K := K₂ n sc
      κ := 3 * (K₂ n sc / 2)
      A := max (max (A' n) (max (A₁ n d { sc with bound := 0 } (K' n sc) (ℓ' n sc)) 0))
        (max (Ax n) (Ay n))
      ℓ := ε n * δ n / 40
      inner := K₂ n sc
      ends := C₀ (K₂ n sc)
      exchange := max (max E' (max (E'' n sc) (4 * K₂ n sc))) (k₀ n sc)
      K_pos := hK₂ n sc
      κ_pos := by linarith [hK₂ n sc]
      A_nonneg := le_max_of_le_left (by positivity)
      ℓ_pos := hℓpos n
      inner_nonneg := (hK₂ n sc).le
      ends_nonneg := hC₀ _ (hK₂ n sc) }
  let b (n : ℕ) {d : ℝ} (sc : FineScale w d) : StripBounds :=
    { K := max (B n sc).K (k₀ n sc)
      κ := max (B n sc).κ (k₀ n sc)
      A := max (B n sc).A (k₀ n sc)
      ℓ := ε n * δ n / 40
      inner := max (B n sc).inner (k₀ n sc)
      ends := max (B n sc).ends (k₀ n sc)
      exchange := (B n sc).exchange
      K_pos := lt_max_of_lt_left (B n sc).K_pos
      κ_pos := lt_max_of_lt_left (B n sc).κ_pos
      A_nonneg := le_max_of_le_left (B n sc).A_nonneg
      ℓ_pos := hℓpos n
      inner_nonneg := le_max_of_le_left (B n sc).inner_nonneg
      ends_nonneg := le_max_of_le_left (B n sc).ends_nonneg }
  have hB (n : ℕ) {d : ℝ} (sc : FineScale w d) (M : ℝ) : B n { sc with bound := M } = B n sc := by
    simp only [B, K₂, (hK₀ n sc M).1, (hK₀ n sc M).2.1, (hK₀ n sc M).2.2, hKx, hKy, hk₀, hE''0]
  obtain ⟨ε₃, hε₃, hmon⟩ := exists_holds_hasOneMonopole_of_isStill (s := s) hD hz hF hcl hv hwind hm
    hm1 hw hA hE ht
  refine ⟨b, fun n d sc M => by simp only [b, hB, hk₀], ε₃, hε₃, fun ε₀ hε₀ hfine => ?_⟩
  have hmon := hmon ε₀ hε₀ hfine
  -- small numbers
  let t₂ (n : ℕ) {d : ℝ} (sc : FineScale w d) : ℝ :=
    t₁ n d { sc with bound := 0 } (K' n sc) (ℓ' n sc)
  let L₀ (n : ℕ) {d : ℝ} (sc : FineScale w d) : ℝ :=
    min (t₂ n sc) (Ω.width (ε n * δ n) n₀ (b n sc).K (b n sc).κ (A' n))
  have hL₀ (n : ℕ) {d : ℝ} (sc : FineScale w d) : 0 < L₀ n sc := lt_min (ht₁ ..) (Ω.width_pos ..)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hclock
  have hμ (n : ℕ) (d : ℝ) (sc : FineScale w d) : ∃ μ₀ > 0, ∀ hn : N₀ ≤ n,
      μ₀ = ((hN₀ n hn).2.2.2.2.2.2 (L₀ n sc) (hL₀ n sc)).choose := by
    by_cases hn : N₀ ≤ n
    · exact ⟨_, ((hN₀ n hn).2.2.2.2.2.2 (L₀ n sc) (hL₀ n sc)).choose_spec.1, fun _ => rfl⟩
    · exact ⟨1, one_pos, fun h => (hn h).elim⟩
  choose μ₀ hμ₀ hμ using hμ
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have hact (n : ℕ) (x : E.spinGenerators s) : 0 ≤ (F n).action x.1.1 := by
    obtain ⟨n', hn'⟩ := hv.exists
    rw [hF.action_eq n, ← hF.action_eq n']
    refine PlugField.action_nonneg hn'.hasMildZeros fun hp => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points (hgT x) hp).1
    exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
  have hray : HoldsWithScale F w A P ν ε δ fun s _ _ => 1 / 4 < s.handle.tubeWidth :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ hw _ => .of_forall fun _ =>
      .of_forall fun _ => .of_forall fun _ _ _ _ => .of_forall fun _ => .of_forall fun _ =>
        .of_forall fun _ _ _ => by simp only [hw]; norm_num⟩
  refine (((((hsurf.and (hcurve (B := B) (t := t₂) fun n {d} sc =>
    ⟨hB n sc, le_max_left _ _, rfl, rfl, rfl, ht₁ ..⟩)).and
    ((hA.holds_hasEnds hF hD ht hv hw D.isWhitneyDisk D.hasExponentialEnds hκ hℓ (hx' x) hy' hm
      hm1).and (hA.holds_exists_page_eq hF hD hw (hgT x) (hx' x))).holdsWithScale).and
    ((holds_exists_finite_places hD hA D).and href)).and
    ((hA.holdsWithScale_strip (g := E.genus + 1 - 1)
      (t := fun n {d} sc => min (μ₀ n d sc / 4) (L₀ n sc)) fun n {d} sc =>
        lt_min (by linarith [hμ₀ n d sc]) (hL₀ n sc)).and
      ((HoldsForFineFields.of_eventually (Q := fun {n _ _ _ _} _ _ => N₀ ≤ n ∧ δ n ≤ 1 ∧
        Disjoint (A n) ((F n).short.image (F n).short.radius)) (((eventually_ge_atTop N₀).and
          ((hA.tendsto_right.eventually_le_const one_pos).and
            (hA.eventually_disjoint_short hF hwind))).mono fun _ h _ => h)).and
        ((hA.holds_isStill_eq hw).and
          (hA.holds_isStill_stillField hD hw n₀))).holdsWithScale)).and
    (((hE'.and hlin).and (hray.and (hendx.and hendy))).and
      ((hmon x _ (hx' x)).and (hmon y _ hy')).holdsWithScale)).mono
        fun {n d H' μ B'} sc η N h => ?_
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, hends, hd0, hμ0, hB', hεn, hpage, -⟩, hplaces, hbound, h3⟩, ⟨hraised, hroom,
    hsc, hd, hμs, hα⟩, ⟨hn, hδ1, hAs⟩, hstill', hstillF⟩, ⟨⟨hsE, hlin⟩, hwidth, hendx, hendy⟩, hm₁,
    hm₂⟩ := h
  intro G₁ G₀ Q hG₁ hQ hG₀ hs
  obtain ⟨hstill, v, hvs, hv0, hvm, hveq, h1⟩ := h1 G₁ G₀ Q hG₁ hs
  rw [hQ] at hvm hveq
  refine ⟨hstill, v, hvs, hv0, hvm, congrFun hveq, fun G₂ hG₂ k hk => ?_⟩
  have hka : ((k + j : ℕ) : ℝ) ≤ a := by linarith [hact n y]
  have hkT : (k + j : ℕ) < T := by linarith
  obtain ⟨R, hRH, hR, hRu⟩ := h1 G₂ hG₂ k hkT
  obtain ⟨Z₀, -, hZ₀⟩ := N.exists_isStripSize sc hroom hsc hw hd (by linarith [hεn.2]) hμ0
    (B n sc) rfl
  let Z' : StripSize (E.genus + 1 - 1) := { Z₀ with toStripBounds := B n sc }
  let Z : StripSize (E.genus + 1 - 1) := { Z₀ with toStripBounds := b n sc }
  have hZ' : N.IsStripSize sc Z' := { hZ₀ with ℓ_eq := rfl }
  have hZ : N.IsStripSize sc Z := { hZ₀ with ℓ_eq := rfl }
  have h2 := h2 (Z := Z') rfl hZ'
  obtain ⟨hplan, hμ', hZℓ, h2⟩ := h2
  obtain ⟨Z₁, hZ₁f, hZ₁, hdisj, hplaces⟩ := hplaces
  obtain ⟨t₀, ht₀, hdisj⟩ := hdisj (H 0)
  -- the labels
  have hlab (x : E.spinGenerators s) {u : EndLabel (E.genus + 1 - 1)} (hu : IsEndLabel P n₀ x.1 u)
      (huT : u.2 < T) : N.IsEndCurve Ω sc (k₀ n sc) m (N.liftEnd η x.1 u)
        (N.endCurve Ω sc m (N.liftEnd η x.1 u)) :=
    hQ ▸ h3 G₀ Q s hG₁.frame_eq hG₁.form_eq hG₁.isFieldPath hG₁.isFitting hQ hs x.1 x.2 u hu huT
  have hn₁ : ∑ j, |x' x j| + ∑ j, |y' j| + |(k' : ℝ)| + |a| ≤ n₀ :=
    hn₁.trans (by exact_mod_cast hn₀)
  have hsum1 (j) : |x' x j| ≤ ∑ j, |x' x j| :=
    Finset.single_le_sum (f := fun j => |x' x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hsum2 (j) : |y' j| ≤ ∑ j, |y' j| :=
    Finset.single_le_sum (f := fun j => |y' j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h01 : 0 ≤ ∑ j, |x' x j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h02 : 0 ≤ ∑ j, |y' j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hkn : k + j ≤ n₀ := by
    have : ((k + j : ℕ) : ℝ) ≤ n₀ := by linarith [le_abs_self a, abs_nonneg (k' : ℝ)]
    exact_mod_cast this
  have hlx : IsEndLabel P n₀ x.1 (x' x, k) := ⟨fun j => ⟨hx' x j, by
    linarith [hsum1 j, abs_nonneg a, abs_nonneg (k' : ℝ)]⟩, by simp only; omega⟩
  have hly : IsEndLabel P n₀ y.1 (y', k + j) := ⟨fun j => ⟨hy' j, by
    linarith [hsum2 j, abs_nonneg a, abs_nonneg (k' : ℝ)]⟩, hkn⟩
  have hk'n : |k'| ≤ n₀ := by
    have : |(k' : ℝ)| ≤ n₀ := by linarith [abs_nonneg a]
    exact_mod_cast this
  let l : N.StripLabel Ω sc n₀ m := ⟨(N.liftEnd η x.1 (x' x, k), 0), by simp, k₀ n sc, hbound, _,
    hlab x hlx ((Nat.cast_le.2 (by simp only; omega)).trans_lt hkT)⟩
  let l' : N.StripLabel Ω sc n₀ m := ⟨(N.liftEnd η y.1 (y', k + j), k'), hk'n, k₀ n sc, hbound, _,
    hlab y hly hkT⟩
  have hatLeast : Z.toStripBounds.IsAtLeast (k₀ n sc) :=
    ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _,
      le_max_right _ _⟩
  have hHasEnds : N.HasEnds Ω sc η n₀ Q Z := fun t x u hx hs' hu huT =>
    ⟨(hstillF x u hu).frame_eq, k₀ n sc, hatLeast, h3 G₀ Q t hG₁.frame_eq hG₁.form_eq
      hG₁.isFieldPath hG₁.isFitting hQ hs' x hx u hu huT⟩
  refine ⟨R, Z, l, l', Z₁, _, hRH, hR, hZ, rfl, hHasEnds, ⟨hZ₁f, fun z hz => ?_, t₀, ht₀, hdisj⟩,
    rfl, rfl, hlx, hly, fun t ht => ?_⟩
  · have h4 := hZ₁ z hz
    have h5 := hℓpos n
    exact ⟨by linarith [h4.1, show Z.ℓ = ε n * δ n / 40 from rfl],
      by linarith [h4.2, show Z.ℓ = ε n * δ n / 40 from rfl]⟩
  -- the strip and its potential
  have hc' : 1 - 2 * ε n ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hεn.2], by linarith [hεn.1]⟩
  obtain ⟨S, θ₁, hS, hSQ, hSA, hinv, hbd, hclk, hsign⟩ :=
    ((hN₀ n hn).2.2.2.2.2.2 (L₀ n sc) (hL₀ n sc)).choose_spec.2 μ ⟨hμ0, by
      rw [← hμ n d sc hn]
      linarith [hμs.2, min_le_left (μ₀ n d sc / 4) (L₀ n sc), hμ₀ n d sc]⟩ _ hc'
  have hr := sc.hasLongRay
  have hcore := H'.tubeLength_le_core.trans (H'.le_radius 0 le_rfl)
  have hlen := hr.add_le_tubeLength
  rw [← hraised.tubeLength_eq] at hlen
  have hrad : H'.radius 0 ≤ H'.radius (d + 1) := H'.strictMono_radius.monotone (by linarith)
  obtain ⟨θ, hθ⟩ := N.exists_isEdgeFunction (x := (1 - 2 * ε n) * (Z'.ℓ / 2))
    (r₁ := sc.right + sc.room / 4) (r₂ := sc.right + sc.room / 4 + 1) hD.lt hμ0 (hA.pos_right n)
    ⟨hεn.1, hεn.2.le⟩ (fun x hx hx2 => (hpage x hx hx2).1)
    (mul_pos (by linarith [hc'.1]) (half_pos Z'.ℓ_pos)) (lt_add_one _)
    (by linarith [hr.one_le, hr.add_le, hr.lt]) (by linarith) (by linarith)
  obtain ⟨Zc, hZct, hZcl, hZcre, hbad⟩ := hplaces (min t t₀) (lt_min ht ht₀)
  have hZ'ℓ : Z'.ℓ = ε n * δ n / 40 := rfl
  have hA'A : A' n ≤ Z'.A := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨θ, hθ, hθ1⟩ := hθ.exists_eventually_eq_one
  obtain ⟨θ', q', ⟨O, hO, hθO, hsO⟩, hθ'0, hθ's, hθ'c, hq', h2⟩ := h2 hθ hS (hSA.trans hA'A)
    ⟨1, le_rfl, θ₁, hclk.norm_le.trans hA'A, hinv, fun x => (hbd x).trans (by gcongr)⟩ R hRu
    (hη₂.2.trans (min_le_left _ _)) hv0 hvs (n₂ := 0) ⟨nofun, nofun⟩ nofun hZcl (fun z hz => by
      have h4 := hZcre z hz
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩) hbad
  -- the lines
  have hends := hends R hvm (hG₁.isStill x) hG₂
  obtain ⟨G₁', h4, h5, h6, s₁, h7, h8⟩ := hends 0
  obtain ⟨G₂', h4', h5', h6', s₂, h7', h8'⟩ := hends 1
  have hfit : N.IsFitting (direction N.isFrame v) := hvm.trans hQ.symm ▸ hG₁.isFitting
  obtain ⟨x₁, x₂, z, hlines, Λ₀, ⟨r, hΛr⟩, -, hΛ⟩ := hline R hδ₂.2 (hη₂.2.trans (min_le_right _ _))
    hRu.hasRoom hraised hroom hwidth (by linarith) hw hμ0 hεn.1 hAs hfit hv0 hvs
    ((hF.isFine_iff n).2 hfine) ⟨h4, h5⟩ ⟨h4', h5'⟩ (by
      rintro p (rfl | rfl)
      exacts [⟨h6, hgT x, s₁, h7, h8⟩, ⟨h6', hgT y, s₂, h7', h8'⟩]) hq'
  let Λ := Λ₀.mono (pairBound_le_lineBound Y (E.genus + 1 - 1) vortexProfile)
  obtain ⟨d₁, hd₁, X, hXZ, hXS, hXμ, hXΩ, hXW, ⟨D', Z'', hset, hcar, hwide⟩, hclass, hXline⟩ :=
    h2 Λ hε₁ hΛ
  have hlineZ : X.HasLine N.isFrame v Z vortexProfile _ _ _ Λ.A Λ.φ _ := hXline.mono (B := b n sc)
    (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) rfl (le_max_left _ _) (le_max_left _ _)
  -- the line in the plug
  have hZE : E' ≤ Z.exchange ∧ E'' n sc ≤ Z'.exchange ∧ 4 * Z'.K ≤ Z'.exchange := by
    have h9 : Z.exchange = max (max E' (max (E'' n sc) (4 * Z'.K))) (k₀ n sc) := rfl
    have h10 : Z'.exchange = Z.exchange := rfl
    rw [h10, h9]
    exact ⟨(le_max_left _ _).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)⟩
  have hX := hset.isPlugCurve hd₁ hcar hplan hroom hraised (by linarith) (hN₀ n hn).1 hZ' hZℓ.1
    hZE.2.2 hwide (hXS ▸ hS) hXline.isWide hO hθO hsO hθ1 (hlin hZ' hZE.2.1 R hℓ hRu.hasRoom hθ
      (by linarith) ⟨O, hO, hθO, hsO⟩ hθ'0 hθ's hθ'c Λ hΛr.four_mul_lt)
  let Λ' : N.PlugLine sc Z vortexProfile N.isFrame v :=
    (AlignedField.SolvableSurface.plugLine hRu.isPlugSurface hΛr hX hclass hXline).withBounds
      (b n sc) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) rfl (le_max_left _ _)
      (le_max_left _ _) le_rfl
  -- the ends
  have hXc : IsCompact X.Z := hXZ ▸ isCompact_of_isClosed_isBounded hZcl
    (hZ₁f.isBounded.thickening.subset hZct)
  have hXre : ∀ z ∈ X.Z, z.re ∈ Icc 0 1 := fun z hz => by
    have h4 := hZcre z (hXZ ▸ hz)
    have h5 := hℓpos n
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have hΛr' : 2 * Λ.r ≤ R.radius := by
    have h4 : 4 * Λ.r < R.radius := hΛr.four_mul_lt
    linarith [Λ.r_pos]
  have hεδ : ε n * δ n ∈ Ioc (0 : ℝ) (1 / 2) :=
    ⟨mul_pos (hA.pos_left n) (hA.pos_right n), by nlinarith [hεn.1, hεn.2]⟩
  have hlxT := (Nat.cast_le.2 (by omega : k ≤ k + j)).trans_lt hkT
  have hstx : N.stillField η (x' x) = G₁ x :=
    hstill' (x' x) _ _ (hstillF x (x' x, k) hlx) (hG₁.isStill x)
  have hsty : N.stillField η y' = G₂ := hstill' y' _ _ (hstillF y (y', k + j) hly) hG₂
  have hKx : Kx n sc ≤ K₂ n sc :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKy : Ky n sc ≤ K₂ n sc :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨X₀, hX₀, hX₀'⟩ := hendx hZ (hKx.trans (le_max_left _ _))
    ((show 3 * (Kx n sc / 2) ≤ 3 * (K₂ n sc / 2) by linarith).trans (le_max_left _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) D hplan
    (by linarith [hμ'.2]) hZℓ (hN₀ n hn).2.1 (fun s hs v => by
      have h9 := Ω.restFrame_middleTurn hεδ x.1 0 hs v
      rw [Orientation.shiftEnd_zero] at h9
      exact h9.symm) (hN₀ n hn).1 R hRu
    (.inr ⟨rfl, rfl, rfl⟩) (hG₁.isStill x) Λ hΛr' hXμ hXΩ hXc hXre (hXS ▸ hS) hset hwide
    hlineZ.isWide hveq (hlab x hlx hlxT) hatLeast hstx (hG₁.isStill x).frame_eq rfl
  obtain ⟨X₁, hX₁, hX₁'⟩ := hendy hZ (hKy.trans (le_max_left _ _))
    ((show 3 * (Ky n sc / 2) ≤ 3 * (K₂ n sc / 2) by linarith).trans (le_max_left _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)) D hplan
    (by linarith [hμ'.2]) hZℓ (hN₀ n hn).2.2.1 (fun s hs v =>
      (Ω.restFrame_middleTurn hεδ y.1 k' hs v).symm) (hN₀ n hn).1 R hRu
    (.inl ⟨rfl, rfl, rfl⟩) hG₂ Λ hΛr' hXμ hXΩ hXc hXre (hXS ▸ hS) hset hwide
    hlineZ.isWide hveq (hlab y hly hkT) hatLeast hsty hG₂.frame_eq rfl
  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hX₀
  rw [Units.val_one, Int.cast_one] at hX₁
  have hT₀ : Tendsto (X.stripTerm Z) atBot (𝓝 (AlignedField.StripLabel.term Z l)) :=
    hX₀.tendsto_stripTerm_atBot.trans_eq (congrArg 𝓝 hX₀'.stripTerm_eq)
  have hT₁ : Tendsto (X.stripTerm Z) atTop (𝓝 (AlignedField.StripLabel.term Z l')) :=
    hX₁.tendsto_stripTerm_atTop.trans_eq (congrArg 𝓝 hX₁'.stripTerm_eq)
  refine ⟨x₁, x₂, z, hlines, X, fun _ => θ', Λ.A, Λ.φ,
    hXZ ▸ hZct.trans (thickening_mono (min_le_left _ _) _), fun k₁ hk₁ hk₂ =>
      ⟨⟨fun t => N.exchangeUnit (R.field t).field, X₀, X₁, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩,
        ⟨Λ', rfl, rfl, rfl⟩, ?_, hX₀, hX₁, hX₀', hX₁', fun y => ⟨?_, ?_⟩, ?_⟩, ?_⟩, θ₁, ?_, ?_⟩⟩
  · exact (congrArg ExactField.frame hstx).trans (hG₁.isStill x).frame_eq
  · exact (congrArg ExactField.frame hsty).trans hG₂.frame_eq
  · exact ⟨k₀ n sc, hatLeast, hlab x hlx hlxT⟩
  · exact ⟨k₀ n sc, hatLeast, hlab y hly hkT⟩
  · convert hlineZ using 1
    exact funext fun _ => funext fun i => by rw [Subsingleton.elim i 0]
  · rw [show l.curve.form = (G₁ x).field from (hlab x hlx hlxT).form_eq.trans
      (congrArg ExactField.field hstx)]
    exact (R.toSolvable.tendsto_exchangeUnit y).1
  · rw [show l'.curve.form = G₂.field from (hlab _ hly hkT).form_eq.trans
      (congrArg ExactField.field hsty)]
    exact (R.toSolvable.tendsto_exchangeUnit y).2
  · have hfine := (hF.isFine_iff n).2 hfine
    have h9 := hm₁ (G₁ x) G₀ Q (hG₁.isStill x) hG₁.frame_eq hG₁.form_eq hG₁.isFieldPath
      hG₁.isFitting hQ hs
    have h10 := hm₂ G₂ G₀ Q hG₂ hG₁.frame_eq hG₁.form_eq hG₁.isFieldPath hG₁.isFitting hQ hs
    refine hlines.toSolvable.eventually_tendsToField hvm hm1
      (h9.mono fun r h => h k hlxT) (h10.mono fun r h => h _ hkT) ?_ ?_
    · rw [← hstx]
      exact (hlab x hlx hlxT).isStationary.and ((hlab x hlx hlxT).hasLabel hfine)
    · rw [← hsty]
      exact (hlab y hly hkT).isStationary.and ((hlab y hly hkT).hasLabel hfine)
  · intro l₀ hl₀ hl₀' hl₀f
    obtain ⟨Q', h9, h10⟩ := Λ'.exists_isEndPartner (hsE Z hZ hZE.1)
      (by linarith [H'.le_radius 0 le_rfl]) hraised hAs hvm hm1 (C₀ := 1) (fun i j h => by
        obtain rfl : i = j := by_contra fun h' => h (Matrix.one_apply_ne h')
        exact ⟨rfl, fun _ _ => rfl⟩) hl₀ hl₀' ⟨rfl, rfl⟩ ⟨hl₀f.symm, rfl⟩
    refine ⟨Q', h9, ?_⟩
    exact cast (congrArg (fun G : Fin 0 → ℝ → ℝ → Y → SpinorPair => X.HasPartner N.isFrame v
      (fun t => N.exchangeUnit (R.field t).field) Z vortexProfile (fun _ => θ') G Λ.A Λ.φ Q')
      (Subsingleton.elim _ _)) h10
  · refine (hnum n d { sc with bound := 0 } (K' n sc) (ℓ' n sc) hplan (hN₀ n hn).1.isDiscFrame _
      le_rfl hRH hset hwide (fun p hp => ⟨interior_subset hp, nofun⟩)
      (hXS ▸ hSQ.trans (min_le_left _ _))
      (hXZ ▸ hdisj.mono_right (hZct.trans (thickening_mono (min_le_right _ _) _))) hclk
      (hXW 0)).mono ?_
    exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
      (le_max_left _ _)
  · intro σ₁ hσ₁
    have hα := hα Z hZ
    have hLα := hα.1.trans' (neg_le_neg (min_le_right (μ₀ n d sc / 4) (L₀ n sc)))
    have hkeep : KeepsWideSigns 1 Z.K Z.κ Z.r (L₀ n sc) (A' n) Z.c_pos
        (fun l : N.StripLabel Ω sc n₀ m => Ω.term (ε n * δ n) l.turns)
        (AlignedField.StripLabel.term Z)
        (fun l l' => Ω.sign (ε n * δ n) l.turns l'.turns) σ₁ := hσ₁.keepsWideSigns
      (min_le_right _ _ : L₀ n sc ≤ Ω.width (ε n * δ n) n₀ Z.K Z.κ (A' n)) ⟨hLα, hα.2⟩
      (by rw [hZ.β_eq]; exact ⟨by linarith [hα.2], by linarith⟩)
    have h9 := hclk.sign_eq (b₀ := fun l : N.StripLabel Ω sc n₀ m => Ω.term (ε n * δ n) l.turns)
      (hN₀ n hn).2.2.2.2.2.1 hlineZ.isWide le_rfl hkeep (hXS ▸ hSQ) (s := l) (t := l')
      (hN₀ n hn).2.2.2.1 (hN₀ n hn).2.2.2.2.1 hT₀ hT₁
    exact ⟨h9.1, h9.2.trans (hsign k₁ hk₁ hk₂)⟩

end SeibergWitten.HeegaardPlug
