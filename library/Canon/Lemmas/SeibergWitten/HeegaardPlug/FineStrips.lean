/-
The wide strips of the lines near the surfaces of holomorphic discs in fine fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPlan
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSizes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LargerSettings
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShorterEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripScales
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ThinnerPlan

/-!
# Wide strips in fine fields

The lines near the surface of a holomorphic disc in the plug have wide strips. Their numbers are
found in the order that fine fields need: the bounds of the disc come first, then those of the
strip, the height of the barriers and the size of the handles.

## Main results

* `SeibergWitten.HeegaardPlug.IsAligning.exists_isDiscPlan`: the plan of a disc for all late fields.
* `SeibergWitten.HeegaardPlug.HoldsWithScale.of_sizes`: the sizes of fine fields.
* `SeibergWitten.HeegaardPlug.exists_holds_isWideCurve`: **the lines near the surface of a disc have
  wide strips.**
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation
open FloerAnalysis.TR HeegaardFloer Manifold MeasureTheory Metric FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped BoundedContinuousFunction ComplexConjugate ContDiff ENNReal Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Scales

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The plan of a disc** for all late fields of the plug, and for all scales. -/
theorem IsAligning.exists_isDiscPlan (hA : IsAligning F w A P ν ε δ δ₀) (hF : IsThinning F)
    (hD : IsPlugDiagram a b c T) (hw : 0 < w) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : SymmetricProductSpace S g} {q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {m : ℕ} (D : RegularDisc p a b (c.symm 0) x y q m) {κ ℓ : ℝ} {C : ℕ → ℝ}
    {e : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (he : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (e j)) (heq : ∀ j s, ∀ r ∈ Ico 0 ℓ,
      P j (e j (s, r)) ∈ points (stripForm q (1 / 2 + zeroSign j * (1 / 2 - r), s))) :
    ∃ K₁ ℓ₁ : ℝ, 0 < ℓ₁ ∧ ∀ᶠ n in atTop, ∀ {d : ℝ} (s : FineScale w d), 2 < d → 156 ≤ s.room →
      ∀ K ≥ K₁, ∀ ℓ' ∈ Ioc 0 ℓ₁, 2 * K * ℓ' ≤ δ n →
        IsDiscPlan (F n) s.handle P ν (ε n) (δ n) K κ ℓ' 9 (s.start + s.room / 2 + 3 / 2) s.strip
          s.right (fun ζ => stripForm q (ζ.re, ζ.im)) fun j z => e j (z.im, z.re) := by
  have hev : ∀ᶠ n in atTop, ε n ∈ Ioc 0 (1 / 4) ∧ δ n ≤ δ₀ ∧ ∀ x ∈ (F n).page.source,
      x.2 ∈ Ioo (1 + ε n) (2 - ε n) →
        (F n).toExactField.IsProductAt (F n).height (F n).page x ∧
          (F n).field ((F n).page x) ⬝ᵥ (F n).field ((F n).page x) = 1 := by
    filter_upwards [hA.eventually_isProductAt, hA.eventually_le,
      hA.tendsto.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)] with n h1 h2 h3
    rw [← hF.page_eq n, ← hF.height_eq n] at h1
    exact ⟨⟨hA.pos_left n, h3⟩, h2, fun x hx hx2 => ⟨(h1 x hx hx2).2,
      (F n).dotProduct_self _ fun h =>
        (h1 x hx hx2).1 (interior_subset (hA.handles_subset n h))⟩⟩
  obtain ⟨n₁, hε₁, hδ₁, hF₁⟩ := hev.exists
  obtain ⟨K₁, ℓ₁, hℓ₁, h⟩ := HeegaardPlug.exists_isDiscPlan (F := F n₁) hD D.isWhitneyDisk
    D.isHolomorphicDisk D.isCleanAt hε₁ hF₁ hw (hA.pos_right n₁) (fun j =>
      ⟨(hA.isCollar j).mono hδ₁, (hA.isSqueeze j).mono hδ₁, fun z hz =>
        hA.notMem j z (hz.trans_le hδ₁)⟩) hκ hℓ he heq
  refine ⟨K₁, ℓ₁, hℓ₁, ?_⟩
  filter_upwards [hev, hA.tendsto_right.eventually_le_const (hA.pos_right n₁)] with n ⟨hε, _, hFn⟩
    hδ d s hd hs K hK ℓ' hℓ' hKℓ
  exact ((h K hK ℓ₁ ⟨hℓ₁, le_rfl⟩).2 hd (s.hasLongRay_strip hs)).of_le (s.hasLongRay_strip hs) hd
    hε hFn le_rfl hδ hℓ' hKℓ

omit [RiemannSurface S] [Nonempty S] in
/-- **The sizes of fine fields**: the rays are long, the barriers are as high as one likes, and then
the handles are as thin as one likes. -/
theorem HoldsWithScale.of_sizes (l₀ d₀ : ℝ) {E : ℕ → ∀ {d : ℝ}, FineScale w d → Prop}
    (hE : ∀ {d : ℝ} (s : FineScale w d), l₀ ≤ s.room → d₀ ≤ d → ∀ᶠ n in atTop, ∀ M,
      E n { s with bound := M }) (α : ℕ → ∀ {d : ℝ}, FineScale w d → ℝ)
    {t : ℕ → ∀ {d : ℝ}, FineScale w d → ℝ → ℝ}
    (ht : ∀ (n : ℕ) {d : ℝ} (s : FineScale w d), E n s → ∀ η > 0, 0 < t n s η) :
    HoldsWithScale F w A P ν ε δ fun {n _ H μ _} s η _ => E n s ∧
      s.handle.IsRaised H s.left s.right ∧ α n s ≤ (∫ x in s.left..s.right, H.rate x) ∧ 0 < η ∧
        μ ∈ Ioc 0 (t n s η) := by
  refine .of_isFlat ⟨l₀, d₀, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH _ _ => ?_⟩
  filter_upwards [hE ⟨H, l, a₀, a₁, b₁, hH, 0⟩ hl hd] with n hn
  refine .of_forall fun K => ?_
  filter_upwards [eventually_ge_atTop (α n ⟨H, l, a₀, a₁, b₁, hH, K⟩)] with α' hα H' hH' hα'
  refine .of_forall fun _ => ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  filter_upwards [Ioc_mem_nhdsGT (ht n ⟨H, l, a₀, a₁, b₁, hH, K⟩ (hn K) η hη)] with μ hμ N _
  exact ⟨hn K, hH', hα.trans hα', hη, hμ⟩

end Scales

section Main

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **The lines near the surface of a disc have wide strips.** The bounds `K₀`, `K'` and `ℓ'` of the
disc are found before the numbers of the strips. The functions and the sizes of the lines are chosen
after the fine field and the surface, and then all lines of these sizes have a wide strip. Its
pages, sheets and walls are those of the disc. -/
theorem exists_holds_isWideCurve (hD : IsPlugDiagram a b c T) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    ∃ (C₀ : ℝ → ℝ) (ε₁ η₁ : ℝ), lineBound M g ≤ ε₁ ∧ 0 < η₁ ∧ (∀ K > 0, 0 ≤ C₀ K) ∧
    ∀ {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {w : ℝ} {A : ℕ → Set M}
      {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ},
      IsThinning F → (∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) →
      0 < w → IsAligning F w A P ν ε δ δ₀ →
    -- the disc, with its edges and its frames
    ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : SymmetricProductSpace S g}
      {q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n₀ : ℕ}
      (D : RegularDisc p a b (c.symm 0) x y q n₀) {κ ℓ : ℝ} {C : ℕ → ℝ}
      {e : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}, 0 < κ → 0 < ℓ →
      (∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (e j)) →
      (∀ j s, ∀ r ∈ Ico 0 ℓ,
        P j (e j (s, r)) ∈ points (stripForm q (1 / 2 + zeroSign j * (1 / 2 - r), s))) →
      ∀ {G : ℕ → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}, (∀ᶠ n in atTop,
        IsWideFrame D P ν (fun j z => e j (z.im, z.re)) (ε n * δ n / 5) (G n)) →
      ∀ {C' : ℕ → ℝ} {K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ},
    -- the bounds of the disc
    ∃ K₀ K' ℓ' : ℕ → ∀ {d : ℝ}, FineScale w d → ℝ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (M : ℝ), K₀ n { s with bound := M } = K₀ n s ∧
        K' n { s with bound := M } = K' n s ∧ ℓ' n { s with bound := M } = ℓ' n s) ∧
    -- the bounds of the strip, and the size of the thin parts
    ∀ {B : ℕ → ∀ {d : ℝ}, FineScale w d → StripBounds} {t : ℕ → ∀ {d : ℝ}, FineScale w d → ℝ},
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d), (∀ M, B n { s with bound := M } = B n s) ∧
        K₀ n s ≤ (B n s).K ∧ (B n s).κ = 3 * ((B n s).K / 2) ∧ (B n s).inner = (B n s).K ∧
        (B n s).ends = C₀ (B n s).K ∧ 0 < t n s) →
    HoldsWithScale F w A P ν ε δ fun {n d H μ _} s η N => ∀ {Z : StripSize g},
      Z.toStripBounds = B n s → N.IsStripSize s Z →
      IsDiscPlan (F n) s.handle P ν (ε n) (δ n) (K' n s) κ (ℓ' n s) 9
        (s.start + s.room / 2 + 3 / 2) s.strip s.right (fun ζ => stripForm q (ζ.re, ζ.im))
        (fun j z => e j (z.im, z.re)) ∧ μ ∈ Ioc 0 (ℓ' n s / 8) ∧ ℓ' n s ∈ Icc (32 * Z.ℓ) ℓ ∧
    -- where the curve can be exchanged with others
    ∀ {θ : M → ℝ}, N.IsEdgeFunction ((1 - 2 * ε n) * (Z.ℓ / 2)) (s.right + s.room / 4)
      (s.right + s.room / 4 + 1) θ →
    -- the potential on the strip
    ∀ {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)},
      (∀ q ∈ strip, S₁ q =
        widePotential (Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)) (G n)
          (-μ / (1 - 2 * ε n)) ((1 - 2 * ε n + 2 * μ) / (1 - 2 * ε n)) (q.1 + q.2 * I)) →
      ‖S₁‖ ≤ Z.A →
      (∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin k → ℝ, ‖w‖ ≤ Z.A ∧
        let T := clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 S₁) w
        T.IsInvertible ∧ ∀ x, ‖x‖ ≤ Z.A * ‖T x‖) →
    -- the surface
    ∀ {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n₁ : ℕ} {δ₂ η₂ : ℝ}
      {σ₀ : Option ℂ} (R : N.RigidSurface (K d H.stretch H.radius) κ ℓ C' η
        (fun ζ => stripForm q (ζ.re, ζ.im)) u G₁ G₂ x k m n₁ δ₂ η₂ σ₀), R.IsUniform s e →
      η₂ ≤ η₁ → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) →
    -- the clocks that do not meet the strip
    ∀ {n₂ : ℕ} (j : Fin n₂ ↪ Fin n₁), (∀ i, ∀ p ∈ N.surface (fun ζ => stripForm q (ζ.re, ζ.im))
      R.curve, p.2 ∉ tsupport (R.test (j i))) →
    -- the places that are left out
    ∀ {Z₁ : Set ℂ}, IsClosed Z₁ → (∀ z ∈ Z₁, z.re ∈ Icc (4 * Z.ℓ) (1 - 4 * Z.ℓ)) →
      (∀ z : ℂ, discPlace (ε n) μ z ∈ verticalStrip 0 1 →
        ¬((points (stripForm q ((discPlace (ε n) μ z).re, (discPlace (ε n) μ z).im))).Nodup ∧
          c.symm 0 ∉ points (stripForm q ((discPlace (ε n) μ z).re, (discPlace (ε n) μ z).im))) →
        z ∈ interior Z₁) →
    -- the sizes of the lines
    ∃ (θ' : M → ℝ) (p : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop),
      (∃ O, IsOpen O ∧ EqOn θ' θ O ∧
        closure (Prod.snd '' N.surface (fun ζ => stripForm q (ζ.re, ζ.im)) R.curve) ⊆ O) ∧
      (∀ y, θ' y ≠ 0 → θ y ≠ 0) ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ' ∧
      (∀ y ∈ R.still.carrier ∪ R.tube.image R.radius, θ' y = 0) ∧
      (∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ K, ∀ᶠ τ in 𝓝[>] 0,
        p l ε' S r K τ) ∧
    -- the lines and their curve
    ∀ {ε₂ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
      (Λ : R.toSolvable.LineStart f ε₂ x₁ x₂ z), ε₂ ≤ ε₁ → p Λ.l Λ.ε' Λ.S Λ.r Λ.K Λ.τ' →
      ∃ d₁ ∈ Ioc 0 Λ.d, ∃ X : WideCurve M g, X.Z = Z₁ ∧ X.S = S₁ ∧ X.μ = R.length ∧
        X.Ω = simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m)
          (Λ.S + Λ.l) Λ.r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier} ∧
        (∀ i, tsupport (fun p : ℝ × M => clockField N.isFrame (R.weight i) (R.test i) p.1 p.2) ⊆
          interior X.Ω) ∧
        (∃ (D' : DiscSetting (F n) s.handle P ν (ε n) (δ n) (K' n s) κ (ℓ' n s)
            (s.start + s.room / 2 + 3 / 2) s.strip s.right (fun ζ => stripForm q (ζ.re, ζ.im))
            (fun j z => e j (z.im, z.re)) (t n s)) (Z' : Set (ℝ × M)),
          R.IsSetting (X.Ω ∩ {p | ∀ ζ ∈ σ₀, p ∉ (F n).plane ζ}) Z' Λ.σ Λ.P Λ.B d₁ Λ.foot Λ.R D' ∧
          (∀ τ y, ‖Λ.σ τ y‖ < d₁ → Λ.foot (τ, y) ∈ Z' → y ∉ R.still.carrier) ∧
          D'.IsWideCurve D (G n) (s.axis o ι a b c T L) Z.K (4 * Z.ℓ) (N.rayPlace s s.right)
            (N.rayPlace s s.strip) X) ∧
        let G' : Fin n₂ → ℝ → ℝ → M → SpinorPair := fun i ρ => unitMode N.isFrame u R.unit (1 / 2) f
          Λ.σ d₁ Λ.foot (clockNormal N.isFrame u R.unit Λ.σ (R.weight (j i)) (R.test (j i))) ρ
        Λ.HasClass Z θ' G' X ∧ X.HasLine N.isFrame u Z f (fun _ => θ') G'
          (fun _ i => clockField N.isFrame (R.weight i) (R.test i)) Λ.A Λ.φ fun ρ => z (ρ ^ 2) := by
  obtain ⟨C₀, ε₁, η₁, hε₁, hη₁, hC₀, hone⟩ := hD.exists_isWideCurve (M := M) (o := o) (ι := ι)
    (L := L) hf
  refine ⟨C₀, ε₁, η₁, hε₁, hη₁, hC₀, ?_⟩
  intro thin F w A P ν ε δ δ₀ hFT hFw hw hA p _ x y q n₀ D κ ℓ C e hκ hℓ he heq G hG C' K
  obtain ⟨K₁, ℓ₁, hℓ₁, hplan⟩ := hA.exists_isDiscPlan hFT hD hw D hκ hℓ he heq
  have hFn (n : ℕ) : ∀ y ∈ (F n).short.image (F n).short.radius, ‖(F n).winding y‖ < 1 / 2 := by
    rw [hFT.winding_eq, (hFT.short_eq n).1]
    rintro _ ⟨p, hp, rfl⟩
    exact hFw _ ⟨p, hp, ((hFT.short_eq n).2 p).symm⟩
  -- the numbers of the plan
  let K' {d : ℝ} (s : FineScale w d) : ℝ :=
    max (max K₁ 1) (K d s.handle.stretch s.handle.radius)
  let ℓ' (n : ℕ) {d : ℝ} (s : FineScale w d) : ℝ := min (min ℓ₁ ℓ) (δ n / (2 * K' s))
  let E (n : ℕ) {d : ℝ} (s : FineScale w d) : Prop := 156 ≤ s.room ∧
    IsDiscPlan (F n) s.handle P ν (ε n) (δ n) (K' s) κ (ℓ' n s) 9 (s.start + s.room / 2 + 3 / 2)
      s.strip s.right (fun ζ => stripForm q (ζ.re, ζ.im)) (fun j z => e j (z.im, z.re)) ∧
    ε n * δ n / 5 ≤ ℓ' n s / 4 ∧
    IsWideFrame D P ν (fun j z => e j (z.im, z.re)) (ε n * δ n / 5) (G n)
  have hK' {d : ℝ} (s : FineScale w d) : 1 ≤ K' s := (le_max_right _ _).trans (le_max_left _ _)
  have hE {d : ℝ} (s : FineScale w d) (hs : 156 ≤ s.room) (hd : 3 ≤ d) :
      ∀ᶠ n in atTop, ∀ M, E n { s with bound := M } := by
    have hKs : 0 < K' s := one_pos.trans_le (hK' s)
    filter_upwards [hplan, hG, hA.tendsto_right.eventually_le_const one_pos,
      hA.tendsto.eventually_le_const (lt_min (lt_min hℓ₁ hℓ) (by positivity : 0 < 1 / (2 * K' s)))]
      with n h1 h2 hδ hε M
    have hδ0 := hA.pos_right n
    have hε0 := hA.pos_left n
    obtain ⟨h3, h4⟩ := le_min_iff.1 hε
    have h5 : 0 < min ℓ₁ ℓ := lt_min hℓ₁ hℓ
    refine ⟨hs, h1 _ (by linarith) hs _ ((le_max_left _ _).trans (le_max_left _ _)) _
      ⟨lt_min h5 (by positivity), (min_le_left _ _).trans (min_le_left _ _)⟩ ?_, ?_, h2⟩
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    · refine (le_div_iff₀ (by norm_num)).2 (le_min ?_ ((le_div_iff₀ (by positivity)).2 ?_))
      · nlinarith
      · rw [le_div_iff₀ (by positivity)] at h4
        nlinarith
  choose! K₀ t₀ hK₀ ht₀ hone using fun (n : ℕ) (d : ℝ) (s : FineScale w d) (h : E n s) =>
    hone (hFn n) h.1 D h.2.1 h.2.2.1 h.2.2.2
  refine ⟨fun n {d} s => K₀ n d { s with bound := 0 }, fun _ {_} s => K' s, ℓ',
    fun n {d} s M => ⟨rfl, rfl, rfl⟩, fun {B t} hB => ?_⟩
  let t₁ (n : ℕ) {d : ℝ} (s : FineScale w d) : ℝ := min (t n s) (t₀ n d { s with bound := 0 })
  refine ((HoldsWithScale.of_sizes (F := F) (A := A) (P := P) (ν := ν) (ε := ε) (δ := δ) 156 3 hE
    (fun n {d} s => max (t₁ n s)⁻¹ (2 * (((B n s).K / 2) ^ 2 + |Real.log (δ n)| + d + 2)))
    (t := fun n {d} s η => min (min (t₁ n s) (ℓ' n s / 8)) (η / (4 * K' s))) ?_).and
    (hA.holds_sizes hFT hD hFw (e := 1) one_pos).holdsWithScale).mono ?_
  · intro n d s hs η hη
    have h1 : 0 < t₁ n s := lt_min (hB n s).2.2.2.2.2 (ht₀ n d { s with bound := 0 } hs)
    have h2 := hs.2.2.1
    have h3 := hK' s
    have h4 := hA.pos_right n
    have h5 := hA.pos_left n
    have h6 : 0 < ε n * δ n := mul_pos h5 h4
    exact lt_min (lt_min h1 (by linarith)) (by positivity)
  rintro n d H μ B' s η N ⟨⟨hEn, hH, hα, hη, hμ⟩, hd, hB', hμε, hε, hN, hNA, hNA', -⟩ Z hZB hZ
  obtain ⟨hμ0, hμ⟩ := hμ
  obtain ⟨hμ, hμη⟩ := le_min_iff.1 hμ
  obtain ⟨hμt, hμℓ⟩ := le_min_iff.1 hμ
  obtain ⟨hαt, hαh⟩ := max_le_iff.1 hα
  have hℓ'' : ℓ' n s ≤ ℓ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨hEn.2.1, ⟨hμ0, hμℓ⟩, ⟨?_, hℓ''⟩, ?_⟩
  · rw [hZ.ℓ_eq]
    linarith [hEn.2.2.1]
  intro θ hθ S₁ hS₁ hA1 hclock u G₁ G₂ k m n₁ δ₂ η₂ σ₀ R hR hη₂ hu0 hu n₂ j hj Z₁ hZ₁ hZ₂ hZ₃
  obtain ⟨hB1, hB2, hB3, hB4, hB5, -⟩ := hB n s
  have hKμ : 2 * K' s * μ < η := by
    have h1 := hK' s
    rw [le_div_iff₀ (by positivity)] at hμη
    nlinarith
  let R' := R.shrink (K' := K' s) (ℓ' := ℓ' n s) hμ0
    (by rw [hH.stretch_eq, hH.radius_eq]; exact le_max_right _ _) hKμ hℓ''
  have hR' : R'.IsUniform s e :=
    { hR with curve_eq := fun j t r hr => hR.curve_eq j t r ⟨by linarith [hr.1], hr.2⟩ }
  obtain ⟨θ', p, hO, hθθ', hθs, hθ0, hp, h1⟩ := hone n d { s with bound := 0 } hEn s.bound
    (t := t₁ n s) (N := N) (min_le_right _ _) hH hαt hμ0 hμt hμε.2.le
    (by rw [← hH.radius_eq]; exact hB')
    (fun x hx hx2 => (hNA x hx hx2).1) hNA' hN (Z := Z) hZ (hZB ▸ hB2) (hZB ▸ hB3) (hZB ▸ hB4)
    (hZB ▸ hB5) (by rw [hZB]; linarith [hZ.two_mul_h]) hθ hS₁ hA1 hclock R' hR' hη hη₂ hu0 hu j hj
    hZ₁ hZ₂ hZ₃
  refine ⟨θ', p, hO, hθθ', hθs, hθ0, hp, fun Λ hε hpΛ => ?_⟩
  obtain ⟨d₁, hd₁, X, hX1, hX2, hX3, hX4, hX5, ⟨D', Z', hD', hZ', hX⟩, h2⟩ := h1 Λ hε hpΛ
  exact ⟨d₁, hd₁, X, hX1, hX2, hX3, hX4, hX5, ⟨D'.ofLE (min_le_left _ _), Z', hD'.ofLE _, hZ',
    hX.ofLE _⟩, h2⟩

end Main

end SeibergWitten.HeegaardPlug
