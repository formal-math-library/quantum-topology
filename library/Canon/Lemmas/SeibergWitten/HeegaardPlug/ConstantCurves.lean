/-
Constant discs have wide curves at rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscStripParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgesAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideDiscCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.StripSizes

/-!
# Wide curves of constant discs

The strip of a constant disc does not move. We show that a setting at rest of a constant disc has a
wide curve whose region, strength and weight do not depend on the time.

## Main result

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isWideCurve_const`.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric Set
open SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ}

/-- **A constant disc has a wide curve** that does not move. -/
theorem IsDiscPlan.exists_isWideCurve_const (hD : IsPlugDiagram a b c T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : S} {x : SymmetricProductSpace S g} (R : RegularDisc p a b s x x (.const _ x) 0)
    {X : Fin g ⊕ Fin g → ℂ → ℂ}
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁
      (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)) X) {ℓ' : ℝ}
    (hℓ' : 0 < ℓ') (hℓ : ℓ' ≤ ℓ / 4) {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : IsWideFrame R P ν X ℓ' G) {A : Fin g ⊕ Fin g → EdgeAxis w d}
    (hA : ∀ j, (A j).IsCommon o ι a b c T L H a₀ a₁ b₁ j) {τ : Fin g ⊕ Fin g → ℝ}
    (hτ : ∀ j, (A j).point (τ j) = a₁) :
    ∃ K₀ t₀ : ℝ, 0 < K₀ ∧ 0 < t₀ ∧ ∀ {t : ℝ} (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
        (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)) X t),
      t ≤ t₀ → (∀ s, D.HasRegion s) → D.IsAtRest →
      IsTransverseSection D.field.isFrame D.u D.v D.σ →
      -- nothing moves
      ∀ {U Q W : Set M}, D.domain = univ ×ˢ U → D.region = univ ×ˢ Q → IsOpen W →
      (∀ y ∈ Q, y ∉ W) → ∀ {J : Type*} (St : StillSet D.field.isFrame D.u J), St.carrier ⊆ W →
      -- the strength
      ∀ {h : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h → (∃ m₀ > 0, ∀ y, m₀ ≤ h y) →
      (∃ M', ∀ y ∈ U, |h y - 1| ≤ M' * ‖D.σ 0 y‖ ^ 2) →
      -- the numbers of the strip
      let x (r : ℝ) := D.field.axisPlace fun j => τ j + (r - a₁)
      ∀ {Z : StripSize g}, K₀ ≤ Z.K → Z.κ = 3 * (Z.K / 2) → Z.r = 4 * D.μ → 8 * Z.ℓ = ℓ' →
      Z.p = edgePlaces (D.field.axisPlace 0) → Z.q = edgePlaces (x b₁) → Z.q' = edgePlaces (x a₁) →
      (∀ j, Z.α ≤ x a₁ j - 4 * D.μ ∧ 1 - x a₁ j + 4 * D.μ ≤ Z.β) →
      (Z.K / 2) ^ 2 + |Real.log δ| + d + 2 ≤ Z.h → 2 * Z.h ≤ ∫ x in a₁..b₁, D.handle.rate x →
      -- the potential
      ∀ {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)},
      (∀ q ∈ strip, S₁ q =
        widePotential (Transverse.chartRep R.chart (complexStructurePath _) (CR.rep R.curve)) G
          (-D.μ / (1 - 2 * ε)) ((1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)) (q.1 + q.2 * I)) →
      ‖S₁‖ ≤ Z.A →
      ∃ X' : WideCurve M g, X'.Z = ∅ ∧ X'.S = S₁ ∧ X'.Ω = D.domain ∧ (X'.μ = fun _ => h) ∧
        D.IsWideCurve R G A Z.K (ℓ' / 2) (x b₁) (x a₁) X' ∧
        X'.IsWide D.field.isFrame D.u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q' := by
  obtain ⟨K₀, t₀, hK₀, ht₀, H⟩ := hP.exists_wideStrip hD R hℓ' hℓ hG hA hτ
  have hℓ0 := hP.edge_mem_Ioc
  refine ⟨K₀, min t₀ (ℓ / 4), hK₀, lt_min ht₀ (by linarith), fun {t} D ht hreg hrest hσt {U Q W} hU
    hQ hW hQW {J} St hSt {h} hh hh0 hh1 => ?_⟩
  obtain ⟨ht, htℓ⟩ := le_min_iff.1 ht
  intro x' Z hK hκ hZr hZℓ hp hq hq' hαβ hZh hZh' S₁ hS₁ hA₁
  have hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) :=
    ⟨R.isWhitneyDisk.2.2.1 ⟨I, by simp⟩ (by simp) (by simp),
      R.isWhitneyDisk.2.2.2 ⟨I, by simp⟩ (by simp) (by simp)⟩
  obtain ⟨hxn, hxc⟩ := hD.nodup_points hx
  obtain ⟨r, E, hr, hE, H⟩ := H Z.K hK D.μ ⟨D.pos, D.le.trans ht⟩ (Z := ∅) (by simp)
    fun z _ h => (h (by
      rw [stripForm_const]
      exact ⟨hxn, fun h => hxc _ h ⟨0, by simp, rfl⟩⟩)).elim
  obtain ⟨π, N, N', F₁, E', k, n₁, n₂, S₀, B, m, c', B', W₁, W₁', c₁, c₁', hEo, hm, hS, hl, hr',
    hend, hat, hwall⟩ := H D ht rfl (hreg r) hS₁
  obtain ⟨hslow, hwall⟩ := hwall Z.α Z.β hαβ
  obtain ⟨hbar, hhigh⟩ := hwall Z.h hZh hZh'
  have hμ := D.pos
  have hq0 (i : Fin g) : edgePlaces (x' a₁) i false ≤ 0 ∧ 1 ≤ edgePlaces (x' a₁) i true := by
    obtain ⟨-, h1, h2, h3⟩ := hbar.left i
    obtain ⟨h4, h5, h6, -⟩ := hbar.right i
    exact ⟨by linarith, by linarith⟩
  -- the pages and the sheets together
  obtain ⟨π', L', L'', hj⟩ := hat.exists_isJoined
  obtain ⟨A', C', hL⟩ := hat.exists_isWideLift D.isDiscSection.isCurveSetting hj
    (hK₀.le.trans hK) ⟨by linarith, by linarith [hℓ0.2]⟩ (by linarith) hq0 isClosed_empty
  -- the weight
  have hQc : IsClosed Q := by
    have h1 := D.isClosed_region.preimage (f := fun y : M => ((0 : ℝ), y)) (by fun_prop)
    rw [hQ] at h1
    convert h1 using 1
    ext
    simp
  have hQU : Q ⊆ interior U := fun y hy => by
    have h1 := D.region_subset (hQ ▸ ⟨trivial, hy⟩ : ((0 : ℝ), y) ∈ D.region)
    rw [hU, interior_prod_eq] at h1
    exact h1.2
  obtain ⟨ξ, hξ0, hξ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    isOpen_interior.isClosed_compl hQc (disjoint_compl_left_iff_subset.2 hQU)
  refine ⟨{ v := D.v, Ω := D.domain, σ := D.σ, P := D.form, B := D.spinor, d := D.radius
            foot := D.foot, R := D.footDeriv, μ := fun _ => h, w := fun _ y => 5 * ξ y, Z := ∅
            π := π', L := L', L' := L'', S := S₁, m := W₁, c := c₁, A := A', C := C' },
    rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hend, r, E, π, N, N', F₁, E', k, n₁, n₂,
      S₀, B, m, c', hE, hr, hEo, hm, hS, hl, hr', hat, hj⟩, {
      isCurveSetting := D.isDiscSection.isCurveSetting
      isTransverseSection := hσt
      isWideLift := ?_
      exists_isSlowWall := ⟨B', W₁', c₁', fun i => ⟨hκ ▸ hZr ▸ hslow i, hZr ▸ hq ▸ hq' ▸ hhigh i⟩⟩
      hasBarriers := hZr ▸ hp ▸ hq ▸ hq' ▸ hbar
      norm_le := hA₁
      strength := hasBoundedDerivs_const D.field.isFrame hh
      exists_le_strength := hh0.imp fun m₀ h1 => ⟨h1.1, fun _ => h1.2⟩
      exists_strength_sub_le := ?_
      weight := hasBoundedDerivs_const D.field.isFrame (contMDiff_const.mul ξ.contMDiff)
      mem_of_weight_pos := fun t y h5 => ?_
      le_weight := fun t y h7 j h6 => ?_ }⟩
  · rw [hZr, hp, hq', show Z.ℓ = ℓ' / 2 / 4 by linarith]
    exact hL
  · obtain ⟨M', h1⟩ := hh1
    refine ⟨M', fun p hp => ?_⟩
    dsimp only
    rw [hrest.section_eq]
    exact h1 p.2 (hU ▸ hp : p ∈ univ ×ˢ U).2
  · rw [hU]
    refine ⟨trivial, interior_subset (not_not.1 fun h6 => ?_)⟩
    simp [hξ0 (show y ∈ (interior U)ᶜ from h6)] at h5
  · have h8 := DiscSetting.hasStripParts (St := St) (χ := fun _ _ => 0) (O := Qᶜ) (S' := 0)
      (r' := 0) (T' := fun i : Empty => i.elim) (k₁ := fun _ => 0) (m₁ := fun _ => 0)
      (m₂ := fun _ => 0) hP
      (by linarith [D.le]) hEo hm hE hS (ℓ' := ℓ' / 2) (by linarith) hW hSt
      (fun p hp _ _ => ⟨fun i => i.elim, hQW _ (hQ ▸ hp : p ∈ univ ×ˢ Q).2,
        not_not.2 (hQ ▸ hp : p ∈ univ ×ˢ Q).2⟩) fun _ _ _ => rfl
    have h9 := not_not.1 (h8.notMem hj (by linarith) h7 (hZr ▸ hq' ▸ h6))
    simp [hξ1 h9]

end SeibergWitten.HeegaardPlug
