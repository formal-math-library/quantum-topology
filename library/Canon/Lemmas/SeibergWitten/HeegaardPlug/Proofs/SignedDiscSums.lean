/-
The sums over the rigid discs between two labels, with signs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscCurveLines
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalSum

/-!
# Signed sums over rigid discs

For large multiples of a fine field, the monopoles near the generators of a Heegaard diagram have
labels: a generator and a number of short orbits. The solutions between two labels follow rigid
discs. Here the surface of each disc is given, with the solutions near it, and with the sign of
their linearised equations. If these solutions are counted by normal maps, then the differential
between the two labels is a signed sum over the rigid discs.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_hasCurveSum`
-/

open ContinuousLog Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold
open MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open Set Topology Uniformity
open scoped ContDiff ENNReal Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The ends of the line of a stopped field have limits. -/
private theorem exists_isLimitAt_stoppedField {D : SliceDatum}
    {o : Manifold.Orientation (𝓡 3) D.Slice} {F : ℝ → ExactField o} {G G' : ExactField o} {r S : ℝ}
    {m : ℕ} {b : Fin m → ℝ → ℝ} {η : Fin m → D.Slice → Fin 3 → ℝ}
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice} (hS : 0 ≤ S)
    (h : D.IsRigidLine (fun t => r • stoppedField F G G' S (-t)) (S + 1 + 22) b η x y z) :
    ∃ s t, D.IsLimitAt (r • G'.field) x s ∧ D.IsLimitAt (r • G.field) y t := by
  obtain ⟨s, hs⟩ := h.isNondegenerate_left.exists_isLimitAt
  obtain ⟨t, ht⟩ := h.isNondegenerate_right.exists_isLimitAt
  have h1 := stoppedField_of_le (F := F) (G := G) (G' := G') hS (t := S + 1 + 22) (by linarith)
  rw [neg_neg, h1.2] at hs
  rw [h1.1] at ht
  exact ⟨s, t, hs, ht⟩

section Diagram

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (hLT : L ≤ T) {a : ℝ} (haL : a < L)
  (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hLT haL hx hx'

/-- **The sum over the rigid discs, with signs**, for given surfaces. The sign `χ` is universal. -/
theorem exists_holds_hasCurveSum {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {C : (E.Surface × ℝ → ℝ) → ℝ} (hC : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      HasVacuumMeans F m C) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ χ : ℤˣ, ∃ δ₁ > 0, ∃ η₁ > 0, ∀ δ₂ ∈ Ioc 0 δ₁, ∀ η₂ ∈ Ioc 0 η₁, ∀ {x y : E.spinGenerators s}
      {i j : ℕ} {Q : Type} [Fintype Q] {u : Q → C(closedBall (0 : ℂ) 1, E.SymProduct)}, x ≠ y →
      (∀ q, IsRigidDisc E.upper E.lower E.basepoint x.1.1 y.1.1 (j - i) (u q)) →
      (∀ q q' τ, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
        stripForm (u q) (s, t) = stripForm (u q') (s, t + τ)) → q = q') →
      (∀ v, IsRigidDisc E.upper E.lower E.basepoint x.1.1 y.1.1 (j - i) v → ∃ q τ,
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, stripForm v (s, t) = stripForm (u q) (s, t + τ)) →
      ∀ {n' : Q → ℕ}, (∀ q, (j - i : ℤ) = n' q) →
      ∀ (D : ∀ q, RegularDisc p E.upper E.lower (c.symm 0) x.1.1 y.1.1 (u q) 1)
        {H : ∀ q, Fin 1 → StripClock (fun ζ => stripForm (u q) (ζ.re, ζ.im))
          (c.symm '' closedBall 0 1)}, (∀ q, (D q).AreClocks (H q)) →
      ∀ {k₀ : Q → Weight × PageFunction c}, (∀ q t, (k₀ q).1.1 t = (H q 0).im (-t)) →
        (∀ q p, (k₀ q).2.1 p = -((H q 0).re (2 - p.2) * (H q 0).weight p.1)) →
        (∀ q, discMeans (fun h => C h.1) (u q) 0 (Prod.map Weight.velocity id (k₀ q)) ≠ 0) →
      ∀ {κ ℓ : Q → ℝ} (C₁ : Q → ℕ → ℝ) (K₁ : Q → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
        {y' : Q → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}, (∀ q, 0 < κ q) →
        (∀ q, 0 < ℓ q) → (∀ q j, P j (y' q j) ∈ SymmetricProductSpace.points y.1.1) →
    ∃ ε₀ > 0, ∃ D₁ : ℝ, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ W ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsForFineFields F w A P ν ε δ fun {n d H' _ _} η N =>
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        ∀ G G₀ Q', N.IsStar η x' G G₀ Q' → Q'.direction = m → G₀.HasMildZeros →
        (Q'.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ (v : Q → (y : Y) → TangentSpace (𝓡 3) y) (G₂ : Q → ExactField (-o)),
        (∀ q, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun y => (⟨y, v q y⟩ : TangentBundle (𝓡 3) Y))) → (∀ q y, v q y ≠ 0) →
        (∀ q, direction N.isFrame (v q) = m) → (∀ q, N.IsStill η (y' q) (G₂ q)) →
        ∀ R : ∀ q, N.RigidSurface (K₁ q d H'.stretch H'.radius) (κ q) (ℓ q) (C₁ q) η
          (fun ζ => stripForm (u q) (ζ.re, ζ.im)) (v q) (G x) (G₂ q) x.1.1 i (i + n' q) 1 δ₂ η₂,
        (∀ q, (R q).HasClocks (H q)) →
        (∀ q, (R q).still.IsRigidSurface (R q).cutoff (R q).unit (fun _ : Unit => (R q).tube)
          (fun _ => i) (fun _ => i) (fun _ => i + n' q) (fun _ => (F n).short.rotation 0) (R q).ends
          (N.surface (fun ζ => stripForm (u q) (ζ.re, ζ.im)) (R q).curve) (R q).σ (R q).weight
          (R q).test) →
        ∀ (x₁ x₂ : Q → ℝ → MonopoleFloer.Field Y) (z : Q → ℝ → ℝ → MonopoleFloer.Field Y),
        (∀ q, (R q).AreLines y.1.1 ε₁ (x₁ q) (x₂ q) (z q)) →
        (F n).action x.1.1 + i < (F n).action y.1.1 + j → (F n).action y.1.1 + j ≤ a →
        ∀ᶠ r in atTop, ∀ Δ, (F n).HasLabelDegrees Q' (fun x : E.spinGenerators s => x.1.1)
          (fun x => (G x).field) ε₁ r K Δ →
        let lab := (F n).gradedSet m ε₁ r a Δ fun x : E.spinGenerators s => x.1.1
        let B := Q'.opposite.datum r
        let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
        let h := (F n).reducibleValue (A n) / 4 * r ^ 2
        let IsLine q left right path := (∃ γ ∈ gaugeGroup Y, path =
            fun t => gaugeField B.isLocalFrameOn B.field γ (reverseField (z q r) t)) ∧
          B.IsRigidLine (fun t => (R q).perturbation r (-t)) (Real.log r ^ 2 + 1 + 22)
            (fun i t => (R q).weight i (-t)) (R q).test left right path
        (Nonempty Q → ∃ l : Fin 2 → GradedLabel act, (l 0).label = (y, j) ∧ (l 1).label = (x, i) ∧
          (l 0).degree = (l 1).degree + 1 ∧ ∀ i, ∃ x ∈ lab (l i), IsSmoothField x) ∧
        (∀ q, ∃ left right path s t, IsLine q left right path ∧
          B.IsLimitAt (r • (G₂ q).field) left s ∧ B.IsLimitAt (r • (G x).field) right t) ∧
        ∀ {ς κ₀}, B.IsLimitLine ς → SliceDatum.IsPathSign ς κ₀ → ∀ {n₀ : Q → ℤ},
          (∀ q left right path s t, IsLine q left right path →
            B.IsLimitAt (r • (G₂ q).field) left s → B.IsLimitAt (r • (G x).field) right t →
            B.HasClockSign ς (fun i t => (R q).weight i (-t)) (R q).test s t path (n₀ q)) →
          (∀ {p} (hp : ∀ k, IsTame B.isLocalFrameOn B.field (p k)), B.TendsTo p (r • (G x).field) →
            ∀ᶠ k in atTop, ∃ (X : B.LabelledDatum lab a) (t : _),
              X.toChange = B.lowChange (hp k) h ∧ (∀ g, X.label g = (x, i) ↔ g = t) ∧
                X.degree t = 0) →
          (∀ q, ∃ N' : Q'.opposite.Nets r, ∀ {q₀ p}
            (hp : ∀ k, IsTame B.isLocalFrameOn B.field (p k)), B.TendsTo q₀ (r • G₀.field) →
            B.TendsTo p (r • (G x).field) → Q'.opposite.HasNormalRegions r lab r (D₁ * r)
              (Real.pi * r)⁻¹ a h (y, j) (x, i)
              (fun t => r • stoppedForm B.frame (R q).field (G x) (G₂ q) (Real.log r ^ 2) (-t))
              (fun z => ∀ τ, (discMeans (fun h => C h.1) (u q) τ,
                (F n).pageMeans B.isLocalFrameOn B.field fun t => z (t + τ)) ∈ W) hp
              fun k => Q'.opposite.IsNormalMap r h (r • G₀.field) (r • (G₂ q).field)
                (r • (G x).field) N' (q₀ k)) →
          ∃ r₁ > 0, Q'.opposite.HasCurveSum (lab := lab) (a := a) r h (r • G₀.field)
            (r • (G x).field) (fun q => r • (G₂ q).field) (y, j) (x, i)
            (fun v X g μ => X.HasSign ς κ₀ r₁ v g μ) fun q =>
              χ * ((if 0 < discMeans (fun h => C h.1) (u q) 0
                (Prod.map Weight.velocity id (k₀ q)) then -1 else 1) * n₀ q) := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  refine DataPath.exists_sign_hasCurveSum.imp fun χ hsum => (exists_holds_exists_curveLine (s := s)
    hE hD hz hF ht hcl hshort hpos hwind hv hw hA hLT haL hx hx' hm hm1 hC hp hp').imp fun δ₁ =>
      And.imp_right (Exists.imp fun η₁ => And.imp_right fun hlines => ?_)
  intro δ₂ hδ₂ η₂ hη₂ x y i j Q _ u hxy hu hinj hall n' hn' D H hclk k₀ hk₀ hk₀' hk₀0 κ ℓ C₁ K₁ y'
    hκ hℓ hy'
  have hne : x.1.1 ≠ y.1.1 := fun h => hxy (Subtype.ext (Subtype.ext h))
  have hc1 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have hcb : Disjoint (c.symm '' closedBall 0 1) (Manifold3.circleSet E.lower) :=
    disjoint_iUnion_right.2 fun i => ((hD.disjoint_upper i).mono_right (image_mono hc1)).symm
  have hdm := discMeans_curves (hc1.trans hD.closedBall_subset) hcb
    hne.symm y.1.2.1 x.1.2.1 (fun q => (hu q).choose) (fun q => (hu q).choose_spec.1) hinj
    (fun h => C h.1) k₀
  replace hsum := hsum
    (x := fun k => discMeans (fun h => C h.1) (.const _ (![(y, j), (x, i)] k).1.1.1) 0 ∘
      clockPlace k₀)
    (c := fun q τ => discMeans (fun h => C h.1) (u q) τ ∘ clockPlace k₀)
    (δ := placeVelocity c Q) (k := fun q => .inr (q, 0))
    hdm.1 (fun q k τ => hdm.2.1 q k τ) hdm.2.2.1 hdm.2.2.2.1 (fun q τ => Fin.forall_fin_two.2
      (hdm.2.2.2.2 q τ)) fun q => hk₀0 q
  refine hsum.elim fun K₀ hsum => hsum.elim fun r₀ hsum => ?_
  replace hlines := hlines δ₂ hδ₂ η₂ hη₂ hu hinj hall hn' D hclk hk₀ hk₀' C₁ K₁ hκ hℓ hy' K₀ hsum.1
  refine hlines.imp fun ε₀ => And.imp_right (Exists.imp fun D₁ hlines => ?_)
  obtain ⟨D₂, hD₁, hlines⟩ := hlines
  refine fun ε₁ hε₁ hf K hK hK1 hK2 hK3 W hW => (hlines ε₁ hε₁ hf K hK hK1 hK2 hK3).mono
    fun ρ hlines => hlines.mono fun δ' hlines => hlines.elim fun J hlines => hlines.elim
      fun r₁ hlines => (hsum.2 J r₁ hlines.1).elim fun V h19 => (hlines.2 V h19.1 W hW).mono ?_
  intro n d H' μ B η N hN hlines G G₀ Q' hG hQ' hG₀ hs v G₂ hvs hv0 hv hG₂ R hRc hRs x₁ x₂ z hz'
    hxy' hya
  obtain ⟨k, hk, hlines⟩ := (hlines G G₀ Q' hG hQ' hG₀ hs v G₂ hvs hv0 hv hG₂ R hRc hRs hxy'
    hya).2 x₁ x₂ z hz'
  have hfr (r : ℝ) (k p) : Q'.opposite.frame r k p = -N.frame k p := by
    rw [← hG.frame_eq, ← hG.isFieldPath.frame_eq r]
    rfl
  obtain ⟨C₀, hC₀, h19⟩ := h19.2 Q'.opposite (fun t => by
    funext k p
    rw [hfr, hfr])
  filter_upwards [hlines C₀] with r hlines Δ hΔ lab B act h IsLine
  obtain ⟨hr0, hE₂, hsh, hlab, hl, hlines⟩ := hlines Δ hΔ
  have hξ : exactForm (Q'.opposite.isLocalFrameOn r) (r • formField B.frame (G x).form) =
      r • (G x).field := (G x).exactForm_smul (Q'.opposite.isLocalFrameOn r)
    (fun k p => by rw [hfr, (hG.isStill x).frame_eq]) r
  have hξ₂ (q) := (G₂ q).exactForm_smul (Q'.opposite.isLocalFrameOn r)
    (fun k p => by rw [hfr, (hG₂ q).frame_eq]) r
  refine ⟨hl, fun q => ?_, fun {ς κ₀} hς hκ₀ n₀ hsign hX hN => ?_⟩
  · obtain ⟨l, hl⟩ := hl ⟨q⟩
    obtain ⟨L, -, -, hrig, -, hγ⟩ := (hlines l hl).2 q
    obtain ⟨s, t, hs, ht⟩ := exists_isLimitAt_stoppedField (sq_nonneg _) hrig
    exact ⟨_, _, _, s, t, ⟨hγ, hrig⟩, hs, ht⟩
  by_cases hl' : ∃ l : Fin 2 → GradedLabel act, (l 0).label = (y, j) ∧ (l 1).label = (x, i) ∧
      (l 0).degree = (l 1).degree + 1 ∧ ∀ i, ∃ x ∈ lab (l i), IsSmoothField x
  swap
  · have : IsEmpty Q := ⟨fun q => hl' (hl ⟨q⟩)⟩
    refine ⟨1, one_pos, DataPath.hasCurveSum_of_isEmpty hlab ?_ hya (hxy'.le.trans hya)
      (fun l' h0 h1 h2 => by_contra fun h3 => hl' ⟨l', h0, h1, h2, fun i => by_contra fun h4 =>
        h3 ⟨i, fun x hx hs => h4 ⟨x, hx, hs⟩⟩⟩) hX _ _ _⟩
    rw [← hξ]
    exact isTame_exactPerturbation ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp
      (contMDiff_formField (Q'.opposite.isLocalFrameOn r) (G x).isSmoothForm))
  obtain ⟨l, hl⟩ := hl'
  obtain ⟨hendx, hlines⟩ := hlines l hl
  obtain ⟨hl0, hl1, hld, hls⟩ := hl
  choose L hLp hLt hrig hLW hγ using hlines
  have hact : act (l 1).label < act (l 0).label := by
    rw [hl0, hl1]
    exact hxy'
  have hh : 0 < h := mul_pos (div_pos ((F n).reducibleValue_pos _) four_pos) (by positivity)
  have hb (q) : (fun (i : Fin 1) t => (R q).weight i (-t)) =
      fun _ => (clockPlace k (.inr (q, 0))).1.1 := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact (hk q).1.symm
  have ht (q) : (R q).test = fun _ => (F n).pageField (clockPlace k (.inr (q, 0))).2 :=
    funext fun i => by
      rw [Subsingleton.elim i 0]
      exact (hk q).2
  have h20 := h19 (s := r) hsh hls hact hld (hl0 ▸ hya) (by
      obtain ⟨k, hk⟩ := exists_nat_gt (a - (F n).action x.1.1)
      exact ⟨(x, k), by linarith⟩)
    (fun j => ⟨congrArg Prod.fst (clockPlace_placeVelocity k j),
      congrArg (fun h => (F n).pageField h.2) (clockPlace_placeVelocity k j),
      ((F n).contMDiff_indicator _).smul (F n).contMDiff⟩) (by positivity) le_rfl hr0
    (by positivity) hE₂ (show h < 4 * h by linarith) hendx L (ς := ς) (σ := κ₀) (n₀ := n₀)
    (v₀ := r • G₀.field) hς hκ₀
  have hL₂ (q) : exactForm (Q'.opposite.isLocalFrameOn r) ((L q).primitive (-(L q).time)) =
      r • (G₂ q).field :=
    (congrArg (exactForm (Q'.opposite.isLocalFrameOn r)) (hLt q)).trans (hξ₂ q)
  rw [hl0, hl1, hξ] at h20
  simp only [hL₂] at h20
  refine h20 (fun q s₀ s₁ hs₀ hs₁ => ?_) hX fun q => (hN q).imp fun N₁ hN₁ q₀ p hp hq₀ hpt => ?_
  · have h := hsign q _ _ _ _ _ ⟨hγ q, hrig q⟩ hs₀ hs₁
    rwa [hb, ht] at h
  · exact hN₁ hp hq₀ hpt (L q) hl0 hl1 hld (hLp q) (hLW q)

end Diagram

end SeibergWitten.HeegaardPlug
