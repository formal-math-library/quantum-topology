/-
The lines of rigid discs, in the form in which they are counted.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ConstantDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscVelocity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelShifts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingCurveLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NonnegActions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FollowedCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.UniqueDiscLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceSpeed

/-!
# The lines of the rigid discs between two labels

The field of a plug moves along the surface of a rigid disc, from a static field near the second
generator to one near the first. For large multiples of the fields, there is a rigid solution of the
Seiberg-Witten equations near the surface. It follows the disc, and it is the only solution with its
clock in a region about the disc. Other solutions between the two labels follow rigid discs, too.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_exists_curveLine`: the lines of all rigid discs between
  two labels.
-/

open ContinuousLog Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold
open MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open Set Topology Uniformity
open scoped ContDiff ENNReal Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Motion

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {o : Manifold.Orientation (𝓡 3) M} {F : ℝ → ExactField o} {A : Set M} {G G' : ExactField o}
  {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {thin : Set (S × ℝ)} {T L : ℝ} {F₀ : PlugField o ι a b c thin T L}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **Stopped fields** move in a small set, if the early field is that of the plug elsewhere. -/
theorem IsMovingField.exists_isMotion_of_still (hF : IsMovingField F A G G')
    (heG : ∀ k x, e k x = -G.frame k x) (hA : IsClosed A) {κ₀ : ℝ}
    (h : F₀.IsMotion A e κ₀ fun _ => G.field) :
    ∃ κ, ∀ R ≥ 0, F₀.IsMotion A e κ fun t => stoppedField F G G' R (-t) := by
  obtain ⟨κ, hκ⟩ := hF.exists_derivSize_stoppedField_le 2
  obtain rfl : e = fun k x => -G.frame k x := funext₂ heG
  refine ⟨κ, fun R hR => ⟨(hκ R).1.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd), ⟨R + 1, fun t => ?_⟩, fun t x => (derivSize_comp_neg 2 _ t x).trans_le
      ((hκ R).2 _ x), h.frame_eq, fun t x hx => ?_⟩⟩
  · rcases le_total t (-(R + 1)) with ht | ht
    · rw [min_eq_right (by linarith), max_eq_left ht, neg_neg, (stoppedField_of_le hR le_rfl).2,
        (stoppedField_of_le hR (by linarith : R + 1 ≤ -t)).2]
    · rcases le_total t (R + 1) with ht' | ht'
      · rw [min_eq_right ht', max_eq_right ht]
      · rw [min_eq_left ht', max_eq_right (by linarith), (stoppedField_of_le hR le_rfl).1,
          (stoppedField_of_le hR ht').1]
  · refine hF.stoppedField_mem (convex_singleton _) isClosed_singleton (fun s => ?_) hR (-t)
    refine (ExactField.field_eq_of_eventually (G := G) ?_ fun k => ?_).trans (h.eq_field 0 x hx)
    · filter_upwards [hA.isOpen_compl.mem_nhds hx] with y hy using hF.form_eq s y hy
    · rw [hF.frame_eq]

end Motion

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

/-- **The lines of the rigid discs** between two labels. -/
theorem exists_holds_exists_curveLine {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {C : (E.Surface × ℝ → ℝ) → ℝ} (hC : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      HasVacuumMeans F m C) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ δ₁ > 0, ∃ η₁ > 0, ∀ δ₂ ∈ Ioc 0 δ₁, ∀ η₂ ∈ Ioc 0 η₁,
      ∀ {x y : E.spinGenerators s} {i j : ℕ} {Q : Type} [Finite Q]
      {u : Q → C(closedBall (0 : ℂ) 1, E.SymProduct)},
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
      ∀ {κ ℓ : Q → ℝ} (C₁ : Q → ℕ → ℝ) (K₁ : Q → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
        {y' : Q → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}, (∀ q, 0 < κ q) →
        (∀ q, 0 < ℓ q) → (∀ q j, P j (y' q j) ∈ SymmetricProductSpace.points y.1.1) →
      ∀ (J₀ : Q → Finset ((Weight × PageFunction c) ⊕ Q × ℕ)) {r₀ : Q → ℝ}, (∀ q, 0 < r₀ q) →
    ∃ ε₀ > 0, ∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
      Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ δ' in 𝓝[>] 0, ∃ (J : Q → Finset ((Weight × PageFunction c) ⊕ Q × ℕ))
      (r₁ : Q → ℝ), (∀ q, J₀ q ⊆ J q ∧ r₁ q ∈ Ioo 0 (r₀ q)) ∧
    ∀ V ∈ 𝓤 ((Weight × PageFunction c) ⊕ Q × ℕ → ℝ), ∀ W ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsInBalls F w A P ν ε δ ρ δ' fun {n d H' _ _} η N =>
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
        (F n).action x.1.1 + i < (F n).action y.1.1 + j → (F n).action y.1.1 + j ≤ a →
        (∀ q, ∃ x₁ x₂ z, (R q).AreLines y.1.1 ε₁ x₁ x₂ z) ∧
        ∀ (x₁ x₂ : Q → ℝ → MonopoleFloer.Field Y) (z : Q → ℝ → ℝ → MonopoleFloer.Field Y),
        (∀ q, (R q).AreLines y.1.1 ε₁ (x₁ q) (x₂ q) (z q)) →
        ∃ k : Q → Weight × PageFunction c,
          (∀ q, (k q).1.1 = (fun t => (R q).weight 0 (-t)) ∧
            (R q).test 0 = (F n).pageField (k q).2) ∧
        ∀ C₀, ∀ᶠ r in atTop, ∀ Δ, (F n).HasLabelDegrees Q' (fun x : E.spinGenerators s => x.1.1)
          (fun x => (G x).field) ε₁ r K Δ →
        let lab := (F n).gradedSet m ε₁ r a Δ fun x : E.spinGenerators s => x.1.1
        let B := Q'.opposite.datum r
        let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
        let Suits (l : Fin 2 → GradedLabel act) := (l 0).label = (y, j) ∧ (l 1).label = (x, i) ∧
          (l 0).degree = (l 1).degree + 1 ∧ ∀ i, ∃ x ∈ lab (l i), IsSmoothField x
        let means (j : (Weight × PageFunction c) ⊕ Q × ℕ) : Weight := (clockPlace k j).1
        let test (j : (Weight × PageFunction c) ⊕ Q × ℕ) := (F n).pageField (clockPlace k j).2
        let ends (k : Fin 2) :=
          discMeans (fun h => C h.1) (.const _ (![(y, j), (x, i)] k).1.1.1) 0 ∘ clockPlace k₀
        let curve q τ := discMeans (fun h => C h.1) (u q) τ ∘ clockPlace k₀
        let h := (F n).reducibleValue (A n) / 4 * r ^ 2
        0 < r ∧ 5 * (D₁ * r + (a + 5) / (Real.pi * r)⁻¹ + r + 20) + 2 ≤ D₂ * r ∧ B.HasShifts lab ∧
        IsLabelling B.isLocalFrameOn B.field lab ∧ (Nonempty Q → ∃ l, Suits l) ∧ ∀ l, Suits l →
          B.IsCurveEnd lab l means test ends curve V (Real.pi * r)⁻¹ a (1 / 2) (D₂ * r)
            (h / 2) (4 * h) (r • formField B.frame (G x).form) ∧
          ∀ q, ∃ L : B.CurveLine lab l means test ends curve V (J q) (r₁ q) r (D₁ * r)
              (Real.pi * r)⁻¹ a (1 / 2) (D₂ * r) C₀ (h / 2) h (4 * h)
              (r • formField B.frame (G x).form) (.inr (q, 0)) q,
            L.primitive = (fun t => r • stoppedForm B.frame (R q).field (G x) (G₂ q)
              (Real.log r ^ 2) (-t)) ∧ L.primitive (-L.time) = r • formField B.frame (G₂ q).form ∧
            B.IsRigidLine (fun t => (R q).perturbation r (-t)) (Real.log r ^ 2 + 1 + 22)
              (fun i t => (R q).weight i (-t)) (R q).test L.left L.right L.path ∧
            (∀ τ, (discMeans (fun h => C h.1) (u q) τ,
              (F n).pageMeans B.isLocalFrameOn B.field fun t => L.path (t + τ)) ∈ W) ∧
            ∃ γ ∈ gaugeGroup Y,
              L.path = fun t => gaugeField B.isLocalFrameOn B.field γ (reverseField (z q r) t) := by
  borelize Y
  obtain ⟨δ₁, hδ₁, η₁, hη₁, h22⟩ := exists_forall_isRigidLine (s := s) hE hD hz hF ht hcl hshort
    hpos hwind hv hw hA hLT haL hx hx' hm hm1 hC hp hp'
  obtain ⟨ε₂, hε₂, hstill⟩ := exists_forall_holds_still (s := s) hE hD hz hF ht hcl hshort hv hwind
    hw hA hx' hLT haL hx hm hm1
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have := AnalyticBridge.finite_generator E
  have hz0 : c.symm 0 ∉ Manifold3.circleSet E.upper := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
  have hact₀ (x : E.spinGenerators s) : 0 ≤ (F 0).action x.1.1 := hF.action_nonneg hD hv x.1 0
  have hkT (x : E.spinGenerators s) (k : ℕ) (h : (F 0).action x.1.1 + k ≤ a) : (k : ℝ) < T := by
    linarith [hact₀ x]
  obtain ⟨ε₆, hε₆, hlevel⟩ := exists_holds_exists_isLevelEnd (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx hm hm1
  refine ⟨δ₁, hδ₁, η₁, hη₁, fun δ₂ hδ₂ η₂ hη₂ {x y i j Q _ u} hu hinj hall {jq} hj D {H} hclk {k₀}
    hk₀ hk₀' {κ ℓ} C₁ K₁ {y'} hκ hℓ hy' J₀ {r₀} hr₀ => ?_⟩
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  obtain ⟨ε₄, hε₄, hflux⟩ := exists_forall_abs_curvatureFlux_sub_le hD hF hw hA hm hm1 hgT ht hpos
    hwind (I := Q ⊕ Fin 2)
    (x := Sum.elim (fun _ => (x, i)) ![(y, j), (x, i)])
    (y := Sum.elim (fun _ => (y, j)) ![(y, j), (x, i)])
    (u := Sum.elim u fun k => .const _ (![(y, j), (x, i)] k).1.1.1)
    (Sum.forall.2 ⟨fun q => (hu q).choose, Fin.forall_fin_two.2
      ⟨isWhitneyDisk_constDisc (hgT y), isWhitneyDisk_constDisc (hgT x)⟩⟩)
    (Sum.forall.2 ⟨fun q => (hu q).choose_spec.1, fun _ =>
      PlaneModel.isHolomorphicDisk_constDisk _ _⟩)
    (Sum.forall.2 ⟨fun q => by rw [hz]; exact (hu q).choose_spec.2.2, Fin.forall_fin_two.2 ⟨by
      simpa using hasClassMultiplicity_constDisc (hgT y) hz0, by
      simpa using hasClassMultiplicity_constDisc (hgT x) hz0⟩⟩) fun h => C h.1
  choose ε₃ hε₃ D₁ hline using fun q => h22 _ hδ₂ _ hη₂ x y (jq q) _ u
    (fun v => by rw [← hj q]; exact hu v) hinj (fun v hv => hall v (by rwa [hj q])) q (D q) (H q)
    (hclk q) (κ q) (ℓ q) (C₁ q) (K₁ q) (y' q) (hκ q) (hℓ q) (hy' q)
  have hiq (q) : i + jq q = j := by
    have := hj q
    omega
  obtain ⟨ε₅, hε₅, hfollow⟩ := exists_holds_followsCurves (s := s) hE hD hz hF ht hcl hshort hwind
    hv hw hA hLT haL hx hx' hm hm1 hC (x := ![(y, j), (x, i)]) hall (fun q => H q 0) hk₀ hk₀'
  obtain ⟨ε₀, hε₀q, hε₀⟩ : ∃ ε₀ : ℝ, (∀ q, ε₀ ≤ ε₃ q ∧ ε₀ ≤ ε₄) ∧ 0 < ε₀ :=
    ((eventually_all.2 fun q => ((eventually_le_nhds (hε₃ q)).and
      (eventually_le_nhds hε₄)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨D₂, D₃, hD₂, hD₃⟩ : ∃ D₂ D₃ : ℝ, (∀ q, D₁ q ≤ D₂) ∧
      D₃ = 5 * max D₂ 0 + 5 * (Real.pi * (a + 5)) + 6 :=
    (Finite.exists_le D₁).imp fun D h => ⟨_, h, rfl⟩
  refine ⟨min (min ε₀ ε₆) (min ε₂ ε₅), by positivity, max D₂ 0, D₃, le_max_right _ _,
    fun ε₁ hε₁ hf K hK hK1 hK2 hK3 => ?_⟩
  obtain ⟨⟨hε₁0, hε₁6⟩, hε₁2, hε₁5⟩ := (lt_min_iff.1 hε₁).imp lt_min_iff.1 lt_min_iff.1
  choose V₂ hV₂ hflux using fun q => hflux ε₁ (hε₁0.trans_le (hε₀q q).2) hf a D₃ hkT (hκ q) (ℓ q)
    (C₁ q) (K₁ q) one_half_pos
  have hV₃ : ⋂ q, V₂ q ∈ 𝓤 (Weight × PageFunction c → ℝ) := iInter_mem.2 hV₂
  filter_upwards [eventually_all.2 fun q =>
    hline q ε₁ (hε₁0.trans_le (hε₀q q).1) hf K hK hK1 hK2 hK3, self_mem_nhdsWithin] with ρ hline hρ
  filter_upwards [eventually_all.2 hline, self_mem_nhdsWithin] with δ' hline hδ'
  choose J r₁ hr₁ hline using hline
  classical
  refine ⟨fun q => J₀ q ∪ (J q).map ⟨Sum.inl, Sum.inl_injective⟩, fun q => min (r₀ q / 2) (r₁ q),
    fun q => ⟨Finset.subset_union_left, lt_min (half_pos (hr₀ q)) (hr₁ q),
      (min_le_left _ _).trans_lt (half_lt_self (hr₀ q))⟩, fun V hV W hW => ?_⟩
  obtain ⟨V₁, hV₁, hclock⟩ := exists_holds_comp_clockPlace_mem hD hF hA hm hm1 (fun q => H q 0) hk₀
    hk₀' hV
  have hfine := ((HoldsForFineFields.finite_forall fun z =>
    hstill ε₁ hε₁2 hf K hK hK1 hK2 hK3 _ one_half_pos D₃ z (x' z) (hx' z)).and
      (hlevel ε₁ hε₁6 hf K hK hK1 hK2 hK3 D₃ x (x' x) (hx' x))).and
      ((hfollow ε₁ hε₁5 hf K hK hK1 hK2 hK3 V hV _ hV₃ D₃).and ((hclock hf D₃).and
        (HoldsForFineFields.finite_forall fun q =>
          ((hstill ε₁ hε₁2 hf K hK hK1 hK2 hK3 _ one_half_pos D₃ y (y' q) (hy' q)).and
            (hlevel ε₁ hε₁6 hf K hK hK1 hK2 hK3 D₃ y (y' q) (hy' q))).and
            ((hflux q).and (hA.holds_integral_le hw (ℓ := ℓ q) (hκ q) (C₁ q) (K₁ q) fun n =>
              div_pos ((F n).reducibleValue_pos (A n)) (by norm_num : (0 : ℝ) < 16))))))
  refine HoldsInBalls.of_hasSmallVolume (((hfine.holdsInBalls hA hF hD ht hw hρ hδ').and
    (HoldsInBalls.finite_forall fun q => hline q _ (inter_mem hV₁ (inter_mem hV₃ hW)))).mono ?_)
  intro n d H' μ B η N hN h hvol G G₀ Q' hG hQ hG₀ hs v G₂ hvs hv0 hv hG₂ R hRc hRs hxy' hya
  obtain ⟨⟨⟨h1, h0⟩, h2, h3, h4⟩, h5⟩ := h
  have hV₀ := (F n).reducibleValue_pos (A n)
  have hV₈ : 0 < (F n).reducibleValue (A n) / 8 := by positivity
  clear hfine hflux hline hclock hfollow hstill hlevel h22
  subst hQ
  have h6 q := h5 q G G₀ Q' hG rfl hG₀ hs (v q) (G₂ q) (hvs q) (hv0 q) (hv q) (hG₂ q) i (R q)
    (hRc q) (hRs q) (by rw [hiq q]; exact hya)
  refine ⟨fun q => (h6 q).1, fun x₁ x₂ z hlines => ?_⟩
  have hjT : (j : ℝ) < T := hkT y j (hF.action_eq n ▸ hya)
  have hfr (r : ℝ) (k p) : Q'.opposite.frame r k p = -N.frame k p := by
    rw [← hG.frame_eq, ← hG.isFieldPath.frame_eq r]
    rfl
  choose θ hθ hθ' using fun q => (hRc q 0).2
  obtain ⟨κx, hκx⟩ := (h1 x G G₀ Q' hG rfl hG₀ hs (G x) (hG.isStill x)).1
  choose κ₂ hκ₂ using fun q => ((h4 q).1.1 G G₀ Q' hG rfl hG₀ hs (G₂ q) (hG₂ q)).1
  choose κ₃ hκ₃ using fun q => (R q).isMovingField.exists_isMotion_of_still
    (e := -N.frame) (F₀ := F n) (fun k p => by
      rw [(hG.isStill x).frame_eq]; rfl) (hA.isClosed n) hκx
  let k' (q : Q) : Weight × PageFunction c :=
    (⟨fun t => (R q).weight 0 (-t), ((R q).contDiff_weight 0).comp contDiff_neg,
      ((R q).hasCompactSupport_weight 0).comp_homeomorph (Homeomorph.neg ℝ)⟩, θ q)
  refine ⟨k', fun q => ⟨rfl, hθ q⟩, fun C₀ => ?_⟩
  have hk' (q) : (∀ t, (k' q).1.1 t = (H q 0).im (-t / (1 - 2 * ε n + 2 * μ))) ∧
      ∀ p s, (k' q).2.1 (p, s) = -((1 - 2 * ε n + 2 * μ)⁻¹ ^ 2) *
        (H q 0).re ((2 - s - ε n + μ) / (1 - 2 * ε n + 2 * μ)) * (H q 0).weight p :=
    ⟨fun t => congrFun (hRc q 0).1 (-t), hθ' q⟩
  have e1 := eventually_all.2 fun z => (h1 z G G₀ Q' hG rfl hG₀ hs (G z) (hG.isStill z)).2
  have e2 := eventually_all.2 fun q => ((h4 q).1.1 G G₀ Q' hG rfl hG₀ hs (G₂ q) (hG₂ q)).2.and
    ((h4 q).1.2 G G₀ Q' hG rfl hG₀ hs (G₂ q) (hG₂ q) _ hV₈)
  have e3 := h2 G G₀ Q' hG rfl hG₀ hs k' hk' κx
  have e4 := eventually_all.2 fun q => h2 G G₀ Q' hG rfl hG₀ hs k' hk' (κ₂ q)
  have e5 := eventually_all.2 fun q => h2 G G₀ Q' hG rfl hG₀ hs k' hk' (κ₃ q)
  have e6 := eventually_all.2 fun q => (h6 q).2 _ _ _ (hlines q)
  obtain ⟨f, hf', hfN⟩ : ∃ (f : Fin 3 → (p : Y) → TangentSpace (𝓡 3) p)
    (_ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ), ∀ k p, f k p = -N.frame k p :=
    ⟨_, Q'.opposite.isLocalFrameOn 0, hfr 0⟩
  have e7 := eventually_all.2 fun q => (h4 q).2.1 _ (v q) ![G x, G₂ q] _ _ _ _ _ _ (R q) f hf' hfN
  have e8 := eventually_all.2 fun q => (h4 q).2.2 hvol _ (v q) _ _ _ _ _ _ _ _ (R q) f hf' hfN C₀
  have e9 := eventually_all.2 fun q => h3 k' hk' f hf' (κ₃ q)
  filter_upwards [h0 G G₀ Q' hG rfl hG₀ hs (G x) (hG.isStill x) _ hV₈, e1, e2, e3, e4, e5, e6, e7,
    e8, e9, eventually_ge_atTop 102] with r e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 hr Δ hΔ lab B act Suits
      means test ends curve h
  obtain rfl : f = Q'.opposite.frame r := funext₂ fun k p => (hfN k p).trans (hfr r k p).symm
  obtain ⟨⟨⟨bx, hbx⟩, hmx⟩, b₀, hb₀⟩ := And.intro (e1 x Δ hΔ) (e0 Δ hΔ)
  have hL := hbx.isLabelling
  have hr0 : 0 < r := by linarith
  have ha0 : 0 ≤ a := by
    have h1 := hact₀ y
    rw [← hF.action_eq n] at h1
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  refine ⟨hr0, ?_, hΔ.hasShifts hm1 ((hF.isFine_iff n).2 hf) hK1 hK2 hgT (fun z k hk => by
      have hk : (k : ℝ) < T := hkT z k (hF.action_eq n ▸ hk)
      obtain ⟨z', hz', h', -⟩ := (e1 z Δ hΔ).2 k hk
      exact ⟨hk, z', hz', h'⟩) hbx, hL, fun hq => ?_, fun l hl => ?_⟩
  · rw [div_inv_eq_mul, hD₃]
    linarith
  · obtain ⟨q⟩ := hq
    exact (e6 q Δ hΔ).1.imp fun l h => ⟨h.1.trans (by rw [hiq q]), h.2⟩
  obtain ⟨hl0, hl1, hld, hls⟩ := hl
  have hl' : ∀ k, (l k).label = ![(y, j), (x, i)] k := Fin.forall_fin_two.2 ⟨hl0, hl1⟩
  have hNG (k p) : Q'.opposite.frame r k p = -(G x).frame k p := by
    rw [hfr, (hG.isStill x).frame_eq]
  have hNG₂ (q k p) : Q'.opposite.frame r k p = -(G₂ q).frame k p := by
    rw [hfr, (hG₂ q).frame_eq]
  have hBN : -N.frame = B.frame := (funext₂ (hfr r)).symm
  have hh : (F n).reducibleValue (A n) / 8 * r ^ 2 = h / 2 := by ring
  have hh' : (F n).reducibleValue (A n) * r ^ 2 = 4 * h := by ring
  have hend {G' : ExactField (-o)} (hG' : N.IsStill η (x' x) G' ∨ ∃ q, N.IsStill η (y' q) G') :
      exactPerturbation B.isLocalFrameOn (r • formField B.frame G'.form) =
        fun _ => (r • G'.field, 0) := by
    refine funext fun _ => Prod.ext (G'.exactForm_smul B.isLocalFrameOn (fun k p => ?_) r) rfl
    obtain h | ⟨q, h⟩ := hG'
    exacts [(hfr r k p).trans (by rw [h.frame_eq]), (hfr r k p).trans (by rw [h.frame_eq])]
  have hD₂₃ : max D₂ 0 * r ≤ D₃ * r := by
    refine mul_le_mul_of_nonneg_right ?_ hr0.le
    rw [hD₃]
    have h1 : 0 ≤ Real.pi * (a + 5) := by positivity
    linarith [le_max_right D₂ 0]
  have hiT : (i : ℝ) < T := hkT x i (hF.action_eq n ▸ hxy'.le.trans hya)
  refine ⟨⟨⟨b₀, hb₀.isClusterLabelling⟩, (hend (.inl (hG.isStill x))).symm ▸ e3 Δ hΔ l hl' hld _
    (hBN ▸ hκx) (fun _ => -1) fun _ _ _ _ _ _ _ _ => by norm_num,
      hh ▸ hh' ▸ hb₀.value_mem⟩, fun q => ?_⟩
  obtain ⟨left, right, path, hpath, hgauge, hleft, hright, hpE, hpV, honly⟩ :=
    (e6 q Δ hΔ).2 l ⟨hl0.trans (by rw [hiq q]), hl1, hld, hls⟩
  obtain ⟨⟨b₂, hb₂⟩, ⟨z₁, -, -, hz₁⟩, z₂, -, -, hz₂⟩ :=
    And.intro ((e2 q).2 Δ hΔ) (And.intro (hmx i hiT) (((e2 q).1 Δ hΔ).2 j hjT))
  have hS := stoppedField_of_le (F := (R q).field) (G := G x) (G' := G₂ q)
    (sq_nonneg (Real.log r)) (t := Real.log r ^ 2 + 1 + 22) (by linarith)
  have hleft' : IsStationary B.isLocalFrameOn B.field (fun _ => (r • (G₂ q).field, 0)) left := by
    have h := hpath.isNondegenerate_left.1.toIsStationary
    change IsStationary B.isLocalFrameOn B.field
      (fun _ => ((R q).perturbation r (- -_), 0)) _ at h
    rw [neg_neg, AlignedField.RigidSurface.perturbation, hS.2] at h
    exact h
  have hright' : IsStationary B.isLocalFrameOn B.field (fun _ => (r • (G x).field, 0)) right := by
    have h := hpath.isNondegenerate_right.1.toIsStationary
    change IsStationary B.isLocalFrameOn B.field (fun _ => ((R q).perturbation r (-_), 0)) _ at h
    rw [AlignedField.RigidSurface.perturbation, hS.1] at h
    exact h
  have hs := hpath.isMovingLine.smooth
  have hearly := hL.eventually_mem hs hleft'.smooth hpath.isMovingLine.tendsto_atBot hleft
  have hlate := hL.eventually_mem hs hright'.smooth hpath.tendsto_atTop hright
  have hflow : IsFlowOn B.isLocalFrameOn B.field (fun t _ =>
      (r • stoppedField (R q).field (G x) (G₂ q) (Real.log r ^ 2) (-t), 0)) univ path :=
    ⟨hs, fun t _ => hpath.isMovingLine.flow t⟩
  have hmot := hBN ▸ hκ₃ q _ (sq_nonneg (Real.log r))
  have hpE' (a b : ℝ) (hab : a ≤ b) :
      ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 path t) ^ 2 ≤ max D₂ 0 * r :=
    (hpE a b hab).trans (mul_le_mul_of_nonneg_right ((hD₂ q).trans (le_max_left _ _)) hr0.le)
  refine ((R q).isMovingField.exists_curveLine (P := Q'.opposite) (s := r) hNG (sq_nonneg _)
    hr0.le ⟨⟨b₂, hb₂.isClusterLabelling⟩, (hend (.inr ⟨q, hG₂ q⟩)).symm ▸ e4 q Δ hΔ l hl' hld _
      (hBN ▸ hκ₂ q) (fun _ => -1) fun _ _ _ _ _ _ _ _ => by norm_num,
        hh ▸ hh' ▸ hb₂.value_mem⟩ (fun t => rfl)
    (funext fun k => ?_) (funext fun k => ?_) rfl hpath
    (ExactField.isOnlyPair (hNG₂ q) hleft hleft' fun {p m'} hp hm' hlm => hz₂ p ?_ hp)
    (ExactField.isOnlyPair hNG hright hright' fun {p m'} hp hm' hlm => hz₁ p ?_ hp)
    (fun τ => ?_) hpE' rfl (e5 q Δ hΔ l hl' hld _ hmot _ fun z hz hzE i' j' hi hj
      ⟨u', σ, hu', hσ⟩ => ?_) (fun Z B' hB' => honly Z B' fun z hz => ⟨?_, (hB' z hz).2⟩)
    fun _ => ?_).imp fun L hL => ⟨hL.1, hL.2.1, hL.2.2.1, fun τ => by
      rw [hL.2.2.2]
      exact (hpV τ).2.2, by rwa [hL.2.2.2]⟩
  · rw [Subsingleton.elim k 0]
    rfl
  · rw [Subsingleton.elim k 0]
    exact hθ q
  · have h := hm'.2.1
    rwa [hlm, hl0] at h
  · have h := hm'.2.1
    rwa [hlm, hl1] at h
  · exact e9 q _ hmot _ hflow (fun a b hab => (hpE' a b hab).trans hD₂₃) y.1.1 (hgT y) j hjT
      (hearly.mono fun t ht => by
        have h := ht.2.1
        rwa [hl0] at h) _ τ (hpV τ).1
  · have h1 := e7 q Δ ![z, path] (Fin.forall_fin_two.2 ⟨⟨hz, hzE, ?_⟩, hflow,
      fun a b hab => (hpE' a b hab).trans hD₂₃, .inl q,
        ⟨l 0, l 1, hl0, hl1, hld.le, hearly, hlate⟩, 0, fun τ => by
          rw [zero_add]
          exact mem_iInter.1 (hpV τ).2.1 q⟩)
    · exact SliceDatum.velocityFlux_smul_sub_lt (D := B) hr0 h1
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl, q', rfl⟩ := hu'
      · exact ⟨.inr i', ⟨l i', l i', hl' i', hl' i', by omega, hi, hj⟩, σ,
          fun τ => mem_iInter.1 (hσ τ) q⟩
      · exact ⟨.inl q', ⟨l 0, l 1, hl0, hl1, hld.le, hi, hj⟩, σ, fun τ => mem_iInter.1 (hσ τ) q⟩
  · refine le_trans ?_ ((hB' z hz).1.trans (min_le_right _ _))
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_right fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_map]
    rfl
  · intro ξ v'
    have h8 : ∫ t, v' t * (3 * v' t + fieldNorm B.frame 0 (exactForm B.isLocalFrameOn (ξ t), 0) +
      C₀) ≤ (F n).reducibleValue (A n) / 16 * r ^ 2 := e8 q
    have h9 : 0 < (F n).reducibleValue (A n) * r ^ 2 := by positivity
    linarith

end SeibergWitten.HeegaardPlug
