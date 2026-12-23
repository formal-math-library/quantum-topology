/-
The lines near the surface of a constant disc have wide strips.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LargerLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestPotential
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripNumbers

/-!
# Lines near the surface of a constant disc

The surfaces of pages, and those of the labels of monopoles, belong to constant discs. The lines of
pairs near them have wide strips, whose potential is the one of the constant disc.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_isWideCurve_const`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}

set_option maxHeartbeats 400000 in
/-- **The lines near the surface of a constant disc have wide strips**, whose potential is the one
of the disc. -/
theorem exists_holds_isWideCurve_const {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f)
    (hD : IsPlugDiagram E.upper E.lower c T) :
    ∃ ε₁ ≥ lineBound Y (E.genus + 1 - 1), ∃ η₁ > 0,
    ∀ {thin : ℕ → Set (E.Surface × ℝ)}
      {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {w : ℝ} {A : ℕ → Set Y}
      {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
      {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ},
      IsThinning F → (∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) →
      0 < w → IsAligning F w A P ν ε δ δ₀ →
    -- the constant disc
    ∀ {or : E.Orientations} (Ω : StripSigns E or P ν δ₀) {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : E.Generator}
      (D : RegularDisc p E.upper E.lower (c.symm 0) x.1 x.1 (.const _ x.1) 0)
      {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}, (∀ j, P j (x' j) ∈ points x.1) →
      ∀ {κ ℓ : ℝ}, 0 < κ → 0 < ℓ → ∀ {C : ℕ → ℝ} {K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ},
    -- the bounds of the strip
    ∃ b : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (M : ℝ), b n { s with bound := M } = b n s) ∧
    HoldsWithScale F w A P ν ε δ fun {n d H μ _} s η N =>
    -- where the curve can be exchanged with others
    ∀ {θ : Y → ℝ}, N.IsEdgeFunction ((1 - 2 * ε n) * (ε n * δ n / 80)) (s.right + s.room / 4)
      (s.right + s.room / 4 + 1) θ →
    -- the surface
    ∀ {u : (y : Y) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField (-o)} {k m n₁ : ℕ} {δ₂ η₂ : ℝ}
      {σ₀ : Option ℂ} (R : N.RigidSurface (K d H.stretch H.radius) κ ℓ C η
        (fun ζ => stripForm (.const _ x.1) (ζ.re, ζ.im)) u G₁ G₂ x.1 k m n₁ δ₂ η₂ σ₀),
      R.IsUniform s (fun j _ => x' j) → η₂ ≤ η₁ → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)) →
    -- the clocks that do not meet the strip
    ∀ {n₂ : ℕ} (j : Fin n₂ ↪ Fin n₁), (∀ i, ∀ p ∈ N.surface
      (fun ζ => stripForm (.const _ x.1) (ζ.re, ζ.im)) R.curve, p.2 ∉ tsupport (R.test (j i))) →
    -- the sizes of the lines
    ∃ (θ' : Y → ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop),
      (∃ O, IsOpen O ∧ EqOn θ' θ O ∧ closure (Prod.snd '' N.surface
        (fun ζ => stripForm (.const _ x.1) (ζ.re, ζ.im)) R.curve) ⊆ O) ∧
      (∀ y, θ' y ≠ 0 → θ y ≠ 0) ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ' ∧
      (∀ y ∈ R.still.carrier ∪ R.tube.image R.radius, θ' y = 0) ∧
      (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0,
        p l ε' S r K τ) ∧
    -- the lines and their curve
    ∀ {ε₂ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field Y} {z : ℝ → ℝ → MonopoleFloer.Field Y}
      (Λ : R.toSolvable.LineStart f ε₂ x₁ x₂ z), ε₂ ≤ ε₁ → p Λ.l Λ.ε' Λ.S Λ.r Λ.K Λ.τ' →
      ∃ d₁ ∈ Ioc 0 Λ.d, ∃ X : WideCurve Y (E.genus + 1 - 1), X.Z = ∅ ∧ X.μ = R.length ∧
        (∀ q ∈ strip, X.S q = Ω.restPotential (ε n * δ n) (ε n) μ x q.1) ∧
        X.Ω = simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m)
          (Λ.S + Λ.l) Λ.r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier} ∧
        (∀ i, tsupport (fun p : ℝ × Y => clockField N.isFrame (R.weight i) (R.test i) p.1 p.2) ⊆
          interior X.Ω) ∧
        (∃ (G : ℝ × ℝ → (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (E.genus + 1 - 1) → ℂ)) (K' ℓ' : ℝ)
          (D' : DiscSetting (F n) s.handle P ν (ε n) (δ n) K' κ ℓ' (s.start + s.room / 2 + 3 / 2)
            s.strip s.right (fun ζ => stripForm (.const _ x.1) (ζ.re, ζ.im)) (fun j _ => x' j) 1)
          (Z' : Set (ℝ × Y)),
          IsDiscPlan (F n) s.handle P ν (ε n) (δ n) K' κ ℓ' 9 (s.start + s.room / 2 + 3 / 2) s.strip
            s.right (fun ζ => stripForm (.const _ x.1) (ζ.re, ζ.im)) (fun j _ => x' j) ∧
          μ ∈ Ioc 0 (ℓ' / 8) ∧ ℓ' ∈ Icc (32 * (ε n * δ n / 40)) ℓ ∧
          IsWideFrame D P ν (fun j _ => x' j) (ε n * δ n / 5) G ∧
          (∀ q ∈ strip, ∀ v, GLUB.fibreDeriv D.chart (q, CR.rep D.curve q) (G q v) =
            Ω.restFrame (ε n * δ n) x q.1 v) ∧
          (∀ q ∈ strip, X.S q =
            widePotential (Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)) G
              (-μ / (1 - 2 * ε n)) ((1 - 2 * ε n + 2 * μ) / (1 - 2 * ε n)) (q.1 + q.2 * I)) ∧
          R.IsSetting (X.Ω ∩ {p | ∀ ζ ∈ σ₀, p ∉ (F n).plane ζ}) Z' Λ.σ Λ.P Λ.B d₁ Λ.foot Λ.R D' ∧
          (∀ τ y, ‖Λ.σ τ y‖ < d₁ → Λ.foot (τ, y) ∈ Z' → y ∉ R.still.carrier) ∧
          D'.IsWideCurve D G (s.axis (-o) E.inclusion E.upper E.lower c T L) (b n s).K
            (4 * (ε n * δ n / 40)) (N.rayPlace s s.right) (N.rayPlace s s.strip) X) ∧
        let G' (i : Fin n₂) (ρ : ℝ) := unitMode N.isFrame u R.unit (1 / 2) f Λ.σ d₁ Λ.foot
          (clockNormal N.isFrame u R.unit Λ.σ (R.weight (j i)) (R.test (j i))) ρ
        ∀ {Z : StripSize (E.genus + 1 - 1)}, N.IsStripSize s Z → (b n s).K ≤ Z.K →
          (b n s).κ ≤ Z.κ → (b n s).A ≤ Z.A → (b n s).inner ≤ Z.inner → (b n s).ends ≤ Z.ends →
          Λ.HasClass Z θ' G' X ∧
          X.HasLine N.isFrame u Z f (fun _ => θ') G'
            (fun _ i => clockField N.isFrame (R.weight i) (R.test i)) Λ.A Λ.φ
            fun ρ => z (ρ ^ 2) := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  obtain ⟨C₀, ε₁, η₁, hε₁, hη₁, hC₀, hcurve⟩ := exists_holds_isWideCurve (o := -o)
    (ι := E.inclusion) (L := L) hD hf
  refine ⟨ε₁, hε₁, η₁, hη₁, ?_⟩
  intro thin F w A P ν ε δ δ₀ hF hwind hw hA or Ω p _ x D x' hx' κ ℓ hκ hℓ C K
  have hx : x.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.2.2, x.2.1⟩
  have hc (q : ℝ × ℝ) : stripForm (.const (closedBall (0 : ℂ) 1) x.1) q = x.1 := by
    rw [stripForm, diskExtension]
    split_ifs <;> rfl
  obtain ⟨C₁, hC₁⟩ := Finite.exists_le fun j => |x' j|
  -- the frames
  choose! G hG hGE A₀ μ₀ hμ₀ hS using fun (n : ℕ) (h : ε n * δ n ∈ Ioc (0 : ℝ) (1 / 2)) =>
    Ω.exists_isWideFrame_const h hw hA.pos (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) D hx'
  have hsmall : ∀ᶠ n in atTop, ε n ∈ Ioc 0 (1 / 4) ∧ ε n * δ n ∈ Ioc (0 : ℝ) (1 / 2) := by
    filter_upwards [hA.tendsto.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
      hA.tendsto_right.eventually_le_const one_pos] with n h1 h2
    have h3 := hA.pos_left n
    have h4 := hA.pos_right n
    exact ⟨⟨h3, h1⟩, by positivity, by nlinarith⟩
  obtain ⟨K₀, K', ℓ', hbd, hcurve⟩ := hcurve hF hwind hw hA D hκ hℓ
    (fun j => isEdge_const (C := fun _ => |C₁|) ((hC₁ j).trans (le_abs_self _)) fun _ =>
      abs_nonneg _)
    (fun j s r _ => by rw [hc]; exact hx' j) (G := G) (hsmall.mono fun n h => hG n h.2)
    (C' := C) (K := K)
  -- the bounds
  let K₁ (n : ℕ) {d : ℝ} (s : FineScale w d) : ℝ := max 1 (K₀ n s)
  have hK₁ (n : ℕ) {d : ℝ} (s : FineScale w d) : 0 < K₁ n s := one_pos.trans_le (le_max_left _ _)
  let b (n : ℕ) {d : ℝ} (s : FineScale w d) : StripBounds :=
    { K := K₁ n s
      κ := 3 * (K₁ n s / 2)
      A := max 0 (A₀ n)
      ℓ := ε n * δ n / 40
      inner := K₁ n s
      ends := C₀ (K₁ n s)
      exchange := 0
      K_pos := hK₁ n s
      κ_pos := by linarith [hK₁ n s]
      A_nonneg := le_max_left _ _
      ℓ_pos := by have := hA.pos_left n; have := hA.pos_right n; positivity
      inner_nonneg := (hK₁ n s).le
      ends_nonneg := hC₀ _ (hK₁ n s) }
  have hb (n : ℕ) {d : ℝ} (s : FineScale w d) (M : ℝ) : b n { s with bound := M } = b n s := by
    simp only [b, K₁, (hbd n s M).1]
  have hcurve := hcurve (B := b) (t := fun _ _ _ => 1) fun n d s =>
    ⟨hb n s, le_max_right _ _, rfl, rfl, rfl, one_pos⟩
  have hnum : HoldsWithScale F w A P ν ε δ fun {n d _ μ _} sc _ _ => (156 ≤ sc.room ∧ 0 < sc.bound ∧
      2 < d) ∧ (ε n ∈ Ioc 0 (1 / 4) ∧ ε n * δ n ∈ Ioc (0 : ℝ) (1 / 2)) ∧ μ ∈ Ioc 0 (μ₀ n) := by
    refine .of_isFlat ⟨156, 3, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH _ _ => ?_⟩
    filter_upwards [hsmall] with n hn
    filter_upwards [eventually_gt_atTop 0] with M hM
    refine .of_forall fun α H' _ _ => .of_forall fun B => .of_forall fun η => ?_
    filter_upwards [Ioc_mem_nhdsGT (hμ₀ n hn.2)] with μ hμ N _
    exact ⟨⟨hl, hM, by linarith⟩, hn, hμ⟩
  refine ⟨b, hb, (hcurve.and hnum).mono ?_⟩
  rintro n d H μ B sc η N ⟨hcurve, ⟨hroom, hsc, hd⟩, ⟨hε, hεδ⟩, hμ⟩ θ hθ u G₂ G₃ k m n₁ δ₂ η₂ σ₀ R
    hR hη₂ hu0 hus n₂ i hi
  -- the numbers of the strip
  obtain ⟨Z, hZb, hZ⟩ := N.exists_isStripSize (o := -o) sc hroom hsc hw hd (by linarith [hε.2]) hμ.1
    (b n sc) rfl
  have hℓZ : Z.ℓ = ε n * δ n / 40 := hZ.ℓ_eq
  obtain ⟨hplan, hμℓ, hℓ', hcurve⟩ := hcurve hZb hZ
  obtain ⟨S₁, hS1, hS2, hS3, j, hj, w₁, hw₁, hT⟩ := hS n hεδ μ hμ (ε n) hε
  have hZA : A₀ n ≤ Z.A := by rw [hZb]; exact le_max_right _ _
  -- the curve
  have hθ' : N.IsEdgeFunction ((1 - 2 * ε n) * (Z.ℓ / 2)) (sc.right + sc.room / 4)
      (sc.right + sc.room / 4 + 1) θ := by
    convert hθ using 2
    rw [hℓZ]
    ring
  obtain ⟨θ', p, hθ1, hθ2, hθ3, hθ4, hp, hcurve⟩ := hcurve hθ' (S₁ := S₁) hS3 (hS1.trans hZA)
    ⟨j, hj, w₁, hw₁.trans hZA, hT.1, fun x => (hT.2 x).trans (by gcongr)⟩ R hR hη₂ hu0 hus i hi
    (Z₁ := ∅) isClosed_empty (by simp) fun z _ h => (h (by
      rw [hc]
      obtain ⟨h2, h3⟩ := hD.nodup_points hx
      exact ⟨h2, fun h4 => h3 _ h4 ⟨0, by simp, rfl⟩⟩)).elim
  refine ⟨θ', p, hθ1, hθ2, hθ3, hθ4, hp, fun {ε₂ x₁ x₂ z} Λ hε₂ hΛ => ?_⟩
  obtain ⟨d₁, hd₁, X, hXZ, hXS, hXμ, hXΩ, hXc, ⟨D', Z', hset, hcar, hwide⟩, hclass, hline⟩ :=
    hcurve Λ hε₂ hΛ
  refine ⟨d₁, hd₁, X, hXZ, hXμ, fun q hq => by rw [hXS]; exact hS2 q hq, hXΩ,
    hXc, ⟨G n, K' n sc, ℓ' n sc, D', Z', hplan, hμℓ, hℓZ ▸ hℓ', hG n hεδ, hGE n hεδ,
      fun q hq => by rw [hXS]; exact hS3 q hq, hset, hcar, ?_⟩, fun {Z₂} hZ₂ h1 h2 h3 h4 h5 => ?_⟩
  · rw [← hℓZ, ← hZb]
    exact hwide
  · obtain ⟨b', rfl⟩ := hZ.exists_eq hZ₂
    rw [← hZb] at h1 h2 h3 h4 h5
    exact ⟨hclass.mono h5, hline.mono h1 h2 h3 (hZ₂.ℓ_eq.trans hℓZ.symm) h4 h5⟩

end SeibergWitten.HeegaardPlug
