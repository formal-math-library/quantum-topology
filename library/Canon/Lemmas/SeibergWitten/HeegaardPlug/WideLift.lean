/-
Functions on a wide strip as normal fields along the surface of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideNorm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideSheets
import Canon.Lemmas.SeibergWitten.VortexSurface.StripAgree
import Canon.Lemmas.SeibergWitten.VortexSurface.StripConormal
import Canon.Lemmas.SeibergWitten.VortexSurface.StripEdges
import Canon.Lemmas.SeibergWitten.VortexSurface.StripNorm

/-!
# Wide strips

The surface of a holomorphic disc in the symmetric product runs on behind the edges of the pages, up
to barriers. Functions on a wide strip with values in `ℂ^g` are normal fields along this surface: in
the pages they are motions of the tuples, and behind the edges they have one component for each
sheet.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsCollarGauge`: frames along the disc.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideLift`: functions on the strip as normal fields.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isWideLift`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer MeasureTheory Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

/-- `G` is a complex linear frame along the disc. Near the edges its vectors move one point each, as
in the frames of the collars. -/
structure IsCollarGauge (Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (ξ : StripSections g p)
    (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (δ ℓ₁ : ℝ)
    (G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G strip
  bijective (q : ℝ × ℝ) (hq : q ∈ strip) : Function.Bijective (G q)
  smul_I (q : ℝ × ℝ) (hq : q ∈ strip) (v : Fin g → ℂ) :
    GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q (I • v)) = I • GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q v)
  exists_norm_le : ∃ C, ∀ q ∈ strip, ‖G q‖ ≤ C ∧ ∀ v, ‖v‖ ≤ C * ‖G q v‖
  left (q : ℝ × ℝ) (hq : q ∈ strip) (hq' : q.1 ≤ ℓ₁) (z : Fin g → ℂ) (hz : ∀ i, |(z i).im| < δ)
    (h : stripForm u q = SymmetricProductSpace.mk fun i => P (.inr i) (z i)) (v : Fin g → ℂ) :
    GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q v) =
      tupleFrame (fun i => P (.inr i)) (fun i z => (√(ν (.inr i) (z, 0)).im)⁻¹) z v
  right (q : ℝ × ℝ) (hq : q ∈ strip) (hq' : 1 - ℓ₁ ≤ q.1) (z : Fin g → ℂ)
    (hz : ∀ i, |(z i).im| < δ)
    (h : stripForm u q = SymmetricProductSpace.mk fun i => P (.inl i) (z i)) (v : Fin g → ℂ) :
    GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q v) =
      tupleFrame (fun i => P (.inl i)) (fun i z => (√(ν (.inl i) (z, 0)).im)⁻¹) z v

/-- The curves at the right edge and at the left one. -/
private def side (n : Bool) : Fin g → Fin g ⊕ Fin g := n.rec Sum.inr Sum.inl

/-- The sign of an edge. -/
private def sideSign (n : Bool) : ℝ := n.rec (-1) 1

private theorem sideSign_sq (n : Bool) : sideSign n ^ 2 = 1 := by
  cases n <;> simp [sideSign]

private theorem zeroSign_eq_sideSign (n : Bool) (j : Fin g ⊕ Fin g) :
    zeroSign j = sideSign n ↔ ∃ i, side n i = j := by
  cases n <;> cases j <;> simp [side, sideSign, zeroSign] <;> norm_num

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] in
/-- The frame near an edge. -/
private theorem IsCollarGauge.fibreDeriv_eq {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {ℓ₁ : ℝ}
    (hG : IsCollarGauge Φ u ξ P ν δ ℓ₁ G)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f) (n : Bool)
    {ζ : ℂ} (hζ : (edgeCoord (sideSign n) ζ).re ∈ Ioo 0 ℓ)
    (hζ' : (edgeCoord (sideSign n) ζ).re ≤ ℓ₁) (v : Fin g → ℂ) :
    GLUB.fibreDeriv Φ ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (G (ζ.re, ζ.im) v) =
      tupleFrame (fun i => P (side n i)) (fun i z => (√(ν (side n i) (z, 0)).im)⁻¹)
        (fun i => f (side n i) (edgeCoord (sideSign n) ζ)) v := by
  have h1 := hP.eq_mk (sideSign_sq n) (zeroSign_eq_sideSign n) hζ
  have h2 (i : Fin g) : |(f (side n i) (edgeCoord (sideSign n) ζ)).im| < δ :=
    (hP.norm_le _ _ hζ).1.trans_lt (half_lt_self (hP.edge_mem_Ioc.1.trans_le hP.edge_le))
  have h3 : (edgeCoord (sideSign n) ζ).re = 1 / 2 + sideSign n * (1 / 2 - ζ.re) := rfl
  have h4 := hP.edge_mem_Ioc.2
  cases n
  · rw [h3, show sideSign false = -1 from rfl] at hζ hζ'
    exact hG.left _ ⟨⟨by linarith [hζ.1], by linarith [hζ.2]⟩, mem_univ _⟩ (by linarith) _ h2 h1 v
  · rw [h3, show sideSign true = 1 from rfl] at hζ hζ'
    exact hG.right _ ⟨⟨by linarith [hζ.2], by linarith [hζ.1]⟩, mem_univ _⟩ (by linarith) _ h2 h1 v

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S]
  [RiemannSurface S] [Nonempty S] in
/-- The pages are embedded. -/
private theorem pageMap_inj (F : PlugField o ι a b c thin T L) {x y : ℂ × S}
    (hx : x.1.re ∈ Ioo 0 1 ∧ x.2 ≠ c.symm 0) (hy : y.1.re ∈ Ioo 0 1 ∧ y.2 ≠ c.symm 0)
    (h : F.pageMap x = F.pageMap y) : x = y := by
  obtain ⟨ε, h0, h1, h2, h3, h4, h5⟩ : ∃ ε > 0, ε ≤ 1 / 4 ∧ ε < x.1.re ∧ ε < 1 - x.1.re ∧
      ε < y.1.re ∧ ε < 1 - y.1.re := by
    have h1 : 0 < min (min x.1.re (1 - x.1.re)) (min y.1.re (1 - y.1.re)) :=
      lt_min (lt_min hx.1.1 (by linarith [hx.1.2])) (lt_min hy.1.1 (by linarith [hy.1.2]))
    obtain ⟨ε, h2, h3⟩ := exists_between (lt_min h1 (by norm_num : (0 : ℝ) < 1 / 4))
    obtain ⟨h4, h5⟩ := lt_min_iff.1 h3
    simp only [lt_min_iff] at h4
    exact ⟨ε, h2, h5.le, h4.1.1, h4.1.2, h4.2.1, h4.2.2⟩
  have h6 (x : ℂ × S) : narrowPoint ε ε x = x := Prod.ext (by simp [narrowPoint]) rfl
  refine F.pageMap_narrowPoint_inj ⟨h0, h1⟩ ⟨?_, hx.2⟩ h0 ⟨?_, hy.2⟩ (by rwa [h6, h6]) <;>
    constructor <;> linarith

/-- A linear map that acts on each component. -/
private def componentMap (T : Fin g → ℂ →L[ℝ] ℂ) :
    EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i => (T i).comp (.proj i)).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap)

private theorem componentMap_apply (T : Fin g → ℂ →L[ℝ] ℂ) (b : EuclideanSpace ℂ (Fin g))
    (i : Fin g) : componentMap T b i = T i (b i) := rfl

/-- The coordinate on the wide strip and the one on the disc are inverse to each other. -/
private theorem place_eq {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) (z : ℂ) :
    c * ((-μ / c : ℝ) + ((c + 2 * μ) / c : ℝ) * z) + μ = (c + 2 * μ : ℝ) * z ∧
      (c * ((-μ / c : ℝ) + ((c + 2 * μ) / c : ℝ) * z) + μ) / (c + 2 * μ : ℝ) = z ∧
      ((-μ / c : ℝ) : ℂ) + ((c + 2 * μ) / c : ℝ) * ((c * z + μ) / (c + 2 * μ : ℝ)) = z := by
  have h1 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have h2 : ((c + 2 * μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h3 (z : ℂ) : (c : ℂ) * ((-μ / c : ℝ) + ((c + 2 * μ) / c : ℝ) * z) + μ =
      (c + 2 * μ : ℝ) * z := by
    push_cast
    field_simp
    ring
  refine ⟨h3 z, by rw [h3, mul_div_cancel_left₀ _ h2],
    mul_left_cancel₀ h1 (add_right_cancel (b := (μ : ℂ)) ?_)⟩
  rw [h3, mul_div_cancel₀ _ h2]

omit [CompactSpace S] in
/-- **Functions on a wide strip as normal fields** for one disc: over the pages they are motions of
the tuples, and behind the edges they have the components of the sheets `Z`. -/
private theorem IsDiscPlan.exists_lift_of_sheets
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap Φ ξ E π N N')
    {L L' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} {τ : Type}
    {W₀ : τ → Set ℂ} {K' : τ → ℝ} {R : Bool → Fin g → RaySheet w d} {K₁ h r₀ ℓ' : ℝ} (hK₁ : 0 ≤ K₁)
    (hℓ' : ℓ' ≤ ℓ / 4) (Z : ∀ n i, D.EdgeSheet (R n i) K₁ h r₀ (side n i)) :
    let c₁ : ℝ := 1 - 2 * ε
    let m : ℝ := -D.μ / c₁
    let k : ℝ := (c₁ + 2 * D.μ) / c₁
    (∀ s, IsOpen (W₀ s) ∧ (∀ ζ : ℂ, (m + k * ζ : ℂ) ∈ W₀ s → ζ ∈ E) ∧
      IsStripLift D.field.isFrame D.u D.v D.domain D.σ D.form D.spinor D.radius D.foot (K' s)
        (fun _ => W₀ s) (fun p => m + k * π p) L L' (fun _ => (-I) • .id ℝ _)
        (fun _ => .id ℝ _) C) →
    (∀ n i z, (edgeCoord (sideSign n) z).re ∈ Ico 0 ℓ' →
      let ζ : ℂ := (c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ)
      (edgeCoord (sideSign n) ζ).re ∈ Ioo 0 ℓ ∧ (∀ v, (Z n i).term z (v i) = C z v i) ∧
        (ζ ∈ E → π ((Z n i).map z) = ζ ∧ ∀ v, L ((Z n i).map z) v =
          derivMap D.field.frame D.σ ((Z n i).map z) ((Z n i).frame z (v i)))) →
    ∃ (π' : ℝ × M → ℂ) (Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
      (A C' : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)),
      (∀ s, IsStripLift D.field.isFrame D.u D.v D.domain D.σ D.form D.spinor D.radius D.foot
        (3 * max K₁ (K' s)) (fun i => W₀ s ∪
          ⋃ n, {z | (edgeCoord (sideSign n) z).re ∈ Ioo ((Z n i).back - 8 * D.μ) ℓ'})
        π' Λ Λ' (fun _ => (-I) • .id ℝ _) A C') ∧
      (∀ n i z, (edgeCoord (sideSign n) z).re ∈ Ioo ((Z n i).back - 8 * D.μ) ℓ' →
        π' ((Z n i).map z) = z ∧ ∀ b,
          Λ ((Z n i).map z) b =
            derivMap D.field.frame D.σ ((Z n i).map z) ((Z n i).frame z (b i)) ∧
          Λ' ((Z n i).map z) b = (Z n i).value z (b i) ∧ A z b i = (Z n i).turn z * b i ∧
          C' z b i = (Z n i).term z (b i)) ∧
      (∀ z : ℂ, z.re ∈ Icc 0 1 → A z = .id ℝ _ ∧ C' z = C z) ∧
      (∀ p, π p ∈ E → π' p = m + k * π p) ∧
      (∀ s p, π' p ∈ W₀ s → π p ∈ E ∧ Λ p = L p ∧ Λ' p = L' p) ∧
      ∀ n i p, (edgeCoord (sideSign n) (π' p)).re ∈ Ioo ((Z n i).back - 8 * D.μ) ℓ' →
        ∃ j, (edgeCoord (sideSign n) (π' p)).re ∈ Ioo ((Z n j).back - 8 * D.μ) ℓ' ∧
          (Z n j).map (π' p) = p := by
  intro c₁ m k h₀ hZ
  have hε := hP.mem_Ioc
  have hℓ := hP.edge_mem_Ioc
  have hμ := D.pos
  have hc₁ : c₁ = 1 - 2 * ε := rfl
  have hc0 : 1 / 2 ≤ c₁ := by linarith [hε.2]
  have hc1 : c₁ < 1 := by linarith [hε.1]
  have hcμ : 0 < c₁ + 2 * D.μ := by linarith
  have hc0' : (c₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  -- places over the pages
  have hplace (ζ : ℂ) := (place_eq (by linarith : 0 < c₁) hμ ζ).1
  have hplace' (ζ : ℂ) := (place_eq (by linarith : 0 < c₁) hμ ζ).2.1
  have hplace'' (z : ℂ) := (place_eq (by linarith : 0 < c₁) hμ z).2.2
  have hre (ζ : ℂ) (hζ : ζ ∈ E) : (m + k * ζ : ℂ).re ∈ Ioo 0 1 := by
    have h1 := hE.mem_Ioo ζ hζ
    have h2 := congrArg re (hplace ζ)
    rw [add_re, re_ofReal_mul, re_ofReal_mul, ofReal_re] at h2
    rw [← hc₁] at h1
    constructor <;> nlinarith [h1.1, h1.2]
  have hpage (ζ : ℂ) (s : S) : F.pageMap (narrowPoint ε D.μ (ζ, s)) =
      F.pageMap (ε + c₁ * (m + k * ζ), s) := by
    refine congrArg F.pageMap (Prod.ext ?_ rfl)
    change ((ε - D.μ : ℝ) : ℂ) + (c₁ + 2 * D.μ : ℝ) * ζ = _
    rw [ofReal_sub]
    linear_combination -hplace ζ
  -- the sheets
  have hs (n : Bool) (i : Fin g) : zeroSign (side n i) = sideSign n :=
    (zeroSign_eq_sideSign n _).2 ⟨i, rfl⟩
  set V : Bool → Fin g → Set ℂ := fun n i =>
    {z | (edgeCoord (sideSign n) z).re ∈ Ioo ((Z n i).back - 8 * D.μ) ℓ'} with hV
  have hback (n : Bool) (i : Fin g) : (Z n i).back - 8 * D.μ < 0 := by
    linarith [(Z n i).isBarrier.le, (Z n i).isBarrier.nonpos]
  have hVo (n : Bool) (i : Fin g) : IsOpen (V n i) :=
    isOpen_Ioo.preimage (continuous_re.comp (contDiff_edgeCoord _).continuous)
  have hV' (n : Bool) (i : Fin g) (z : ℂ) (hz : z ∈ V n i) :
      (edgeCoord (zeroSign (side n i)) z).re ∈ Ioo ((Z n i).back - 8 * D.μ) (ℓ / 4) :=
    (hs n i).symm ▸ ⟨hz.1, hz.2.trans_le hℓ'⟩
  have hre' (n : Bool) (z : ℂ) : (z.re ∈ Icc 0 1 → 0 ≤ (edgeCoord (sideSign n) z).re) ∧
      ((edgeCoord (sideSign n) z).re ∈ Ico 0 ℓ' → z.re ∈ Icc 0 1) := by
    have h1 : (edgeCoord (sideSign n) z).re = 1 / 2 + sideSign n * (1 / 2 - z.re) := rfl
    rw [h1]
    cases n
    · rw [show sideSign false = -1 from rfl]
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith [h.1], by linarith [h.2, hℓ.2]⟩⟩
    · rw [show sideSign true = 1 from rfl]
      exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith [h.2, hℓ.2], by linarith [h.1]⟩⟩
  have hkey (n : Bool) (i : Fin g) (z : ℂ) (hz : z ∈ V n i) (hπ : π ((Z n i).map z) ∈ E) :
      m + k * π ((Z n i).map z) = z ∧ (edgeCoord (sideSign n) z).re ∈ Ico 0 ℓ' := by
    obtain ⟨-, s, h1, h2⟩ | ⟨h1, -⟩ := hm.exists_eq ((Z n i).map z)
    swap
    · exact (h1 hπ).elim
    have h3 := (hE.mem_region _ hπ s h1).1
    rcases lt_or_ge (edgeCoord (sideSign n) z).re 0 with h4 | h4
    · -- behind the pages
      obtain ⟨h5, h6⟩ := F.mem_source_narrowPoint hε (μ := D.μ) (x := (π ((Z n i).map z), s))
        ⟨hE.mem_Ioo _ hπ, h3⟩
      refine (D.page_notMem _ h5 h6 ?_).elim
      have h7 := (Z n i).mem_support z ((hs n i).symm ▸ ⟨hz.1, h4⟩)
      rwa [← h2] at h7
    · obtain ⟨h5, -⟩ := hZ n i z ⟨h4, hz.2⟩
      have h6 := (hre' n z).2 ⟨h4, hz.2⟩
      have h7 := (Z n i).map_eq_page z ((hs n i).symm ▸ ⟨h4, hz.2.trans_le hℓ'⟩)
      rw [← h2, hpage] at h7
      have h8 := pageMap_inj F ⟨?_, h3⟩ ⟨?_, fun h8 => ?_⟩ h7
      · exact ⟨mul_left_cancel₀ hc0' (add_left_cancel (congrArg Prod.fst h8)), h4, hz.2⟩
      · have h8 := hre _ hπ
        simp only [add_re, ofReal_re, re_ofReal_mul] at h8 ⊢
        constructor <;> nlinarith [h8.1, h8.2, hε.1]
      · simp only [add_re, ofReal_re, re_ofReal_mul]
        change ε + c₁ * z.re ∈ _
        constructor <;> nlinarith [h6.1, h6.2, hε.1]
      · rw [hs] at h8
        exact (hP.collar (side n i) _ ((hP.norm_le _ _ h5).1.trans_lt
          (half_lt_self (hℓ.1.trans_le hP.edge_le)))).2.2 ⟨0, by simp, h8.symm⟩
  have hσ (n : Bool) (p : ℝ × M) (hπ : π p ∈ E) (hn : m + k * π p ∈ {z : ℂ |
      (edgeCoord (sideSign n) z).re < ℓ'}) :
      ∃ j, m + k * π p ∈ V n j ∧ (Z n j).map (m + k * π p) = p := by
    obtain ⟨-, s, h1, h2⟩ | ⟨h1, -⟩ := hm.exists_eq p
    swap
    · exact (h1 hπ).elim
    have h3 : (edgeCoord (sideSign n) (m + k * π p)).re ∈ Ico 0 ℓ' :=
      ⟨(hre' n _).1 (Ioo_subset_Icc_self (hre _ hπ)), hn⟩
    obtain ⟨q, hq⟩ := mk_surjective (stripForm u ((π p).re, (π p).im))
    have h4 := h1
    rw [← hq, mem_points_mk] at h4
    obtain ⟨i, -⟩ := h4
    have h5 := (hZ n i _ h3).1
    rw [hplace'] at h5
    have h6 := hP.eq_mk (sideSign_sq n) (zeroSign_eq_sideSign n) h5
    rw [h6, mem_points_mk] at h1
    obtain ⟨j, rfl⟩ := h1
    refine ⟨j, ⟨(hback n j).trans_le h3.1, h3.2⟩, ?_⟩
    refine ((Z n j).map_eq_page _ ((hs n j).symm ▸ ⟨h3.1, h3.2.trans_le hℓ'⟩)).trans
      (Eq.trans ?_ ((hpage _ _).symm.trans h2))
    rw [hs]
    exact congrArg (fun ζ => F.pageMap (_, P (side n j) (f (side n j) (edgeCoord (sideSign n) ζ))))
      (hplace' (π p))
  -- a place off the strip
  obtain ⟨z₀, hz₀, hz₀'⟩ : ∃ z₀ : ℝ, z₀ < 0 ∧ ∀ n i, (z₀ : ℂ) ∉ V n i := by
    obtain ⟨b, hb⟩ := (finite_range fun x : Bool × Fin g => (Z x.1 x.2).back - 8 * D.μ).bddBelow
    refine ⟨min b 0 - 1, by linarith [min_le_right b 0], fun n i hz => ?_⟩
    obtain ⟨h2, h3⟩ : 1 / 2 + sideSign n * (1 / 2 - (min b 0 - 1)) ∈ Ioo _ _ := hz
    cases n
    · rw [show sideSign false = -1 from rfl] at h2
      linarith [show b ≤ (Z false i).back - 8 * D.μ from hb ⟨(false, i), rfl⟩, min_le_left b 0]
    · rw [show sideSign true = 1 from rfl] at h3
      linarith [min_le_right b 0, hℓ.2]
  classical
  let π₀ (p : ℝ × M) : ℂ := if π p ∈ E then m + k * π p else z₀
  have hπ₀ (p : ℝ × M) : π p ∈ E ∧ π₀ p = m + k * π p ∨ π₀ p = z₀ := by
    by_cases h1 : π p ∈ E
    · exact .inl ⟨h1, if_pos h1⟩
    · exact .inr (if_neg h1)
  have hW₀ (s : τ) (z : ℂ) (hz : z ∈ W₀ s) : (c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ) ∈ E ∧
      z.re ∈ Ioo 0 1 := by
    have h1 := (h₀ s).2.1 ((c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ)) ((hplace'' z).symm ▸ hz)
    exact ⟨h1, hplace'' z ▸ hre _ h1⟩
  -- the coefficients
  let n₀ (z : ℂ) : Bool := decide (0 < z.re)
  let A (z : ℂ) : EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g) :=
    if z.re ∈ Icc 0 1 then .id ℝ _ else componentMap fun i => .mul ℝ ℂ ((Z (n₀ z) i).turn z)
  let C' (z : ℂ) : EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g) :=
    if z.re ∈ Icc 0 1 then C z else componentMap fun i => (Z (n₀ z) i).term z
  have hAC (z : ℂ) (hz : z.re ∈ Icc 0 1) : A z = .id ℝ _ ∧ C' z = C z := ⟨if_pos hz, if_pos hz⟩
  have hAC' (n : Bool) (i : Fin g) (z : ℂ) (hz : z ∈ V n i) (b : EuclideanSpace ℂ (Fin g)) :
      A z b i = (Z n i).turn z * b i ∧ C' z b i = (Z n i).term z (b i) := by
    by_cases h1 : z.re ∈ Icc 0 1
    · have h2 : (edgeCoord (sideSign n) z).re ∈ Ico 0 ℓ' := ⟨(hre' n z).1 h1, hz.2⟩
      rw [(hAC z h1).1, (hAC z h1).2, ((hZ n i z h2).2.1 b),
        (Z n i).turn_eq z ((hs n i).symm ▸ ⟨h2.1, h2.2.trans_le hℓ'⟩), one_mul]
      exact ⟨rfl, rfl⟩
    · have h2 : n₀ z = n := by
        have h2 : (edgeCoord (sideSign n) z).re = 1 / 2 + sideSign n * (1 / 2 - z.re) := rfl
        have h3 := h2 ▸ hz.2
        cases n
        · rw [show sideSign false = -1 from rfl] at h3
          exact decide_eq_false fun h4 => h1 ⟨h4.le, by linarith [hℓ.2]⟩
        · rw [show sideSign true = 1 from rfl] at h3
          exact decide_eq_true (by linarith [hℓ.2])
      have h3 : A z = componentMap fun i => .mul ℝ ℂ ((Z (n₀ z) i).turn z) := if_neg h1
      have h4 : C' z = componentMap fun i => (Z (n₀ z) i).term z := if_neg h1
      rw [h3, h4, componentMap_apply, componentMap_apply, h2]
      exact ⟨rfl, rfl⟩
  have hS := D.isDiscSection.isCurveSetting
  -- over the pages
  have h₁ (s : τ) : IsStripLift D.field.isFrame D.u D.v D.domain D.σ D.form D.spinor D.radius D.foot
      (max K₁ (K' s)) (fun _ => W₀ s) π₀ L L' (fun _ => (-I) • .id ℝ _) A C' := by
    have h1 := (h₀ s).2.2.congr hS.isRetraction (π₁ := π₀) (L₁ := L) (L₁' := L')
      (A₁ := fun _ => (-I) • .id ℝ _) (A₁' := A) (C₁ := C') (fun _ => subset_rfl)
      (fun _ t y h0 h => ⟨?_, rfl, rfl⟩) fun _ z hz =>
        have h1 := hAC z (Ioo_subset_Icc_self (hW₀ s z hz).2)
        ⟨rfl, h1⟩
    · exact { h1 with
        curveIntegral_le := fun φ hφ a ha h => (h1.curveIntegral_le φ hφ a ha h).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_nonneg fun z => sq_nonneg _)) }
    · obtain h2 | h2 := h
      · exact if_pos ((h₀ s).2.1 _ h2)
      · obtain ⟨-, h3⟩ | h3 := hπ₀ (t, y)
        · exact h3
        · have h4 := (hW₀ s _ h2).2.1
          rw [h3, ofReal_re] at h4
          exact (hz₀.not_gt h4).elim
  -- the sheets over the pages
  have hL (s : τ) (n : Bool) (i : Fin g) (z : ℂ) (hz : z ∈ V n i) (h : z ∈ W₀ s) :
      m + k * π ((Z n i).map z) = z ∧ π₀ ((Z n i).map z) = z ∧ ∀ v, L ((Z n i).map z) v =
        derivMap D.field.frame D.σ ((Z n i).map z) ((Z n i).frame z (v i)) := by
    obtain ⟨h1, h2⟩ := hW₀ s z h
    obtain ⟨-, -, h3⟩ := hZ n i z ⟨(hre' n z).1 (Ioo_subset_Icc_self h2), hz.2⟩
    obtain ⟨h4, h5⟩ := h3 h1
    have h6 : m + k * π ((Z n i).map z) = z := by rw [h4, hplace'']
    exact ⟨h6, (if_pos (h4.symm ▸ h1)).trans h6, h5⟩
  have hF (n : Bool) (i : Fin g) := (Z n i).isCurveChart.mono hS.isRetraction (hVo n i) (hV' n i)
    (Z n i).injOn fun z hz => ((Z n i).mem_domain z hz).2.2.1
  have hi (n n' : Bool) (i i' : Fin g) (h : side n i = side n' i') : n = n' ∧ i = i' := by
    have h1 : sideSign n = sideSign n' := by rw [← hs n i, ← hs n' i', h]
    cases n <;> cases n' <;> first
      | exact ⟨rfl, by simpa [side] using h⟩
      | exact absurd h (by simp [side])
  have hd (n n' : Bool) (i i' : Fin g) (hn : n ≠ n') : Disjoint (V n i) (V n' i') := by
    refine disjoint_left.2 fun z hz hz' => ?_
    have h1 (n : Bool) : (edgeCoord (sideSign n) z).re = 1 / 2 + sideSign n * (1 / 2 - z.re) := rfl
    have h2 : (edgeCoord (sideSign n) z).re + (edgeCoord (sideSign n') z).re = 1 := by
      rw [h1, h1]
      cases n <;> cases n' <;> first | exact (hn rfl).elim | (simp only [sideSign]; ring)
    linarith [hz.2, hz'.2, hℓ.2]
  have hFi (n n' : Bool) (i i' : Fin g) (z : ℂ) (hz : z ∈ V n i) (z' : ℂ) (hz' : z' ∈ V n' i')
      (h : (Z n i).map z = (Z n' i').map z') : n = n' ∧ i = i' ∧ z = z' := by
    have h1 : side n i = side n' i' := by
      by_contra h1
      have h2 := ((Z n i).mem_domain z (hV' n i z hz)).2.2.2.2
      have h3 := ((Z n' i').mem_domain z' (hV' n' i' z' hz')).2.2.2.2
      exact disjoint_left.1 (D.field.disjoint h1) h2 (h ▸ h3)
    obtain ⟨rfl, rfl⟩ := hi _ _ _ _ h1
    exact ⟨rfl, rfl, (Z n i).injOn (hV' n i z hz) (hV' n i z' hz') h⟩
  have hL₁ (s : τ) (n : Bool) (i j : Fin g) (z : ℂ) (hz : z ∈ V n i)
      (h : z ∈ W₀ s ∨ π₀ ((Z n i).map z) ∈ W₀ s) : π₀ ((Z n i).map z) = z ∧ ∀ b,
        L ((Z n i).map z) b = derivMap D.field.frame D.σ ((Z n i).map z) ((Z n i).frame z (b i)) ∧
          L' ((Z n i).map z) b = (Z n i).value z (b i) := by
    replace h : z ∈ W₀ s := by
      obtain h | h := h
      · exact h
      · obtain ⟨h1, h2⟩ | h2 := hπ₀ ((Z n i).map z)
        · rwa [h2, (hkey n i z hz h1).1] at h
        · have h3 := (hW₀ s _ h).2.1
          rw [h2, ofReal_re] at h3
          exact (hz₀.not_gt h3).elim
    obtain ⟨h1, h2, h3⟩ := hL s n i z hz h
    refine ⟨h2, fun b => ⟨h3 b, ((h₀ s).2.2.value_eq (hF n i) hz
      (fun _ => (h₀ s).1.mem_nhds h) (j := i) ?_ ?_ b).1⟩⟩
    · filter_upwards [(hVo n i).mem_nhds hz, (h₀ s).1.mem_nhds h] with x hx hx'
      exact ⟨((Z n i).mem_domain x (hV' n i x hx)).2.2.1, (hL s n i x hx hx').1,
        (hL s n i x hx hx').2.2⟩
    · have h4 := (hre' n z).1 (Ioo_subset_Icc_self (hW₀ s z h).2)
      rw [(Z n i).turn_eq z ((hs n i).symm ▸ ⟨h4, hz.2.trans_le hℓ'⟩)]
      ext
      simp
  have hσ₁ (n : Bool) (i : Fin g) (t : ℝ) (y : M) (h : π₀ (t, y) ∈ V n i) :
      ∃ j, ∃ z ∈ V n j, (Z n j).map z = (t, y) := by
    obtain ⟨h1, h2⟩ | h2 := hπ₀ (t, y)
    · obtain ⟨j, h3, h4⟩ := hσ n (t, y) h1 (h2 ▸ h.2)
      exact ⟨j, _, h3, h4⟩
    · exact (hz₀' n i (h2 ▸ h)).elim
  obtain ⟨π', Λ, Λ', k1, k2, k3⟩ := hS.exists_isStripLift (K := fun s => max K₁ (K' s)) hK₁
    (fun s => le_max_left _ _) (fun s _ => (h₀ s).1) hVo hd h₁ hF
    (fun n i z hz => ((Z n i).mem_domain z (hV' n i z hz)).1.continuousAt.continuousWithinAt)
    (fun n i z hz =>
      have h1 := (Z n i).mem_domain z (hV' n i z hz)
      ⟨h1.2.1, h1.2.2.1⟩) hFi (fun n i z hz b => ⟨rfl, hAC' n i z hz b⟩) hL₁
    fun n i t y _ h => hσ₁ n i t y h
  refine ⟨π', Λ, Λ', A, C', fun s => ?_, fun n i z hz => ⟨(k2 n i z hz).1, fun b =>
    ⟨((k2 n i z hz).2 b).1, ((k2 n i z hz).2 b).2, hAC' n i z hz b⟩⟩, hAC, fun p hp => ?_,
    fun s p hp => ?_, fun n i p hp => ?_⟩
  · have h1 := k1 s
    rwa [Fintype.card_bool, Nat.cast_two, show (2 : ℝ) + 1 = 3 by norm_num] at h1
  · by_cases h1 : ∃ n i, ∃ z ∈ V n i, (Z n i).map z = p
    · obtain ⟨n, i, z, hz, rfl⟩ := h1
      exact (k2 n i z hz).1.trans (hkey n i z hz hp).1.symm
    · push Not at h1
      exact (k3 p h1).1.trans (if_pos hp)
  · by_cases h1 : ∃ n i, ∃ z ∈ V n i, (Z n i).map z = p
    · obtain ⟨n, i, z, hz, rfl⟩ := h1
      rw [(k2 n i z hz).1] at hp
      have h2 : π ((Z n i).map z) ∈ E := by
        rw [← hplace' (π ((Z n i).map z)), (hL s n i z hz hp).1]
        exact (hW₀ s z hp).1
      refine ⟨h2, ContinuousLinearMap.ext fun b => ?_, ContinuousLinearMap.ext fun b => ?_⟩
      · exact ((k2 n i z hz).2 b).1.trans ((hL₁ s n i i z hz (.inl hp)).2 b).1.symm
      · exact ((k2 n i z hz).2 b).2.trans ((hL₁ s n i i z hz (.inl hp)).2 b).2.symm
    · push Not at h1
      obtain ⟨h2, h3⟩ := k3 p h1
      rw [h2] at hp
      obtain ⟨h4, -⟩ | h4 := hπ₀ p
      · exact ⟨h4, h3⟩
      · have h5 := (hW₀ s _ hp).2.1
        rw [h4, ofReal_re] at h5
        exact (hz₀.not_gt h5).elim
  · by_cases h1 : ∃ n i, ∃ z ∈ V n i, (Z n i).map z = p
    · obtain ⟨n', j, z, hz, rfl⟩ := h1
      rw [(k2 n' j z hz).1] at hp ⊢
      obtain rfl : n = n' := by_contra fun h2 => disjoint_left.1 (hd n n' i j h2) hp hz
      exact ⟨j, hz, rfl⟩
    · push Not at h1
      obtain ⟨j, z, hz, h2⟩ := hσ₁ n i p.1 p.2 ((k3 p h1).1 ▸ hp)
      exact (h1 n j z hz h2).elim

/-- The coordinates on the wide strip and on the disc are close to each other. -/
private theorem norm_place_sub_le {c μ : ℝ} (hc : 1 / 2 ≤ c) (hμ : 0 < μ) (z : ℂ) :
    let ζ : ℂ := (c * z + μ) / (c + 2 * μ : ℝ)
    ‖ζ - z‖ ≤ 2 * μ * (1 + 2 * ‖z‖) ∧ |ζ.re - z.re| ≤ 2 * μ * |1 - 2 * z.re| := by
  intro ζ
  have h1 : 0 < c + 2 * μ := by linarith
  have h2 : ζ - z = (μ / (c + 2 * μ) : ℝ) * (1 - 2 * z) := by
    have h3 : ((c + 2 * μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
    have h4 : ζ * (c + 2 * μ : ℝ) = c * z + μ := div_mul_cancel₀ _ h3
    have h5 : ((μ / (c + 2 * μ) : ℝ) : ℂ) * (c + 2 * μ : ℝ) = μ := by
      rw [← ofReal_mul, div_mul_cancel₀ _ h1.ne']
    refine mul_right_cancel₀ h3 ?_
    rw [sub_mul, h4, mul_right_comm, h5]
    push_cast
    ring
  have h3 : |μ / (c + 2 * μ)| ≤ 2 * μ := by
    rw [abs_of_pos (by positivity), div_le_iff₀ h1]
    nlinarith
  have h4 : ‖1 - 2 * z‖ ≤ 1 + 2 * ‖z‖ := (norm_sub_le _ _).trans_eq (by simp)
  constructor
  · rw [h2, norm_mul, norm_real]
    exact mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
  · rw [← sub_re, h2, re_ofReal_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _) |>.trans_eq' (by simp)

/-- The part of a wide strip for the component `i`, from the place `x (.inr i)` on the left to the
distance `x (.inl i)` from the right edge. Its distance from the places where points of the tuples
`q` come together or are at the basepoint is more than `s`. -/
def widePart (c : OpenPartialHomeomorph S ℂ) (q : ℂ → SymmetricProductSpace S g)
    (x : Fin g ⊕ Fin g → ℝ) (s : ℝ) (i : Fin g) : Set ℂ :=
  {z | z.re ∈ Ioo (x (.inr i)) (1 - x (.inl i)) ∧ ∀ ζ ∈ verticalStrip 0 1, ‖z - ζ‖ ≤ s →
    (points (q ζ)).Nodup ∧ c.symm 0 ∉ points (q ζ)}

/-- The part of a wide strip for the component `i` of functions with the sheets `Z` behind the edges
of the pages. -/
def DiscSetting.stripPart {q : ℂ → SymmetricProductSpace S g}
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q f t) {R : Fin g ⊕ Fin g → RaySheet w d}
    {K₁ h r₀ : ℝ} (Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j) (s : ℝ) (i : Fin g) : Set ℂ :=
  widePart c q (fun j => (Z j).back - 8 * D.μ) s i

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S] in
private theorem mem_widePart_iff {q : ℂ → SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ}
    {s : ℝ} {i : Fin g} {z : ℂ} :
    z ∈ widePart c q x s i ↔ z.re ∈ Ioo (x (.inr i)) (1 - x (.inl i)) ∧
      ∀ ζ ∈ {ζ ∈ verticalStrip 0 1 | ¬((points (q ζ)).Nodup ∧ c.symm 0 ∉ points (q ζ))},
        s < ‖z - ζ‖ :=
  and_congr_right fun _ => ⟨fun h ζ hζ => not_le.1 fun h' => hζ.2 (h ζ hζ.1 h'),
    fun h ζ hζ h' => by_contra fun h'' => (h ζ ⟨hζ, h''⟩).not_ge h'⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S] in
private theorem isOpen_widePart {q : ℂ → SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ}
    {s : ℝ} {i : Fin g} (hq : {ζ ∈ verticalStrip 0 1 |
      ¬((points (q ζ)).Nodup ∧ c.symm 0 ∉ points (q ζ))}.Finite) : IsOpen (widePart c q x s i) := by
  have h1 : widePart c q x s i = re ⁻¹' Ioo (x (.inr i)) (1 - x (.inl i)) ∩
      ⋂ ζ ∈ {ζ ∈ verticalStrip 0 1 | ¬((points (q ζ)).Nodup ∧ c.symm 0 ∉ points (q ζ))},
        {z | s < ‖z - ζ‖} := by
    ext z
    rw [mem_widePart_iff, mem_inter_iff, mem_iInter₂]
    rfl
  rw [h1]
  exact (isOpen_Ioo.preimage continuous_re).inter
    (hq.isOpen_biInter fun ζ _ => isOpen_lt continuous_const (by fun_prop))

/-- **Functions on a wide strip as normal fields** along the surface of a disc. Behind the edges of
the pages they have one component for each of the sheets `Z`, and over the pages they are motions of
the tuples in the frame `G`. The upper bounds `K' s` are for functions with support at distance `s`
from the places where points of the tuples come together. The lower bound `N` does not depend on
this distance, and it is an upper bound for right sides. -/
structure DiscSetting.IsWideLift
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t)
    {R : Fin g ⊕ Fin g → RaySheet w d} {K₁ h r₀ : ℝ} (Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j)
    (Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g) (ξ : StripSections g p)
    (G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) (ℓ' ρ N : ℝ) (K' : ℝ → ℝ) (π : ℝ × M → ℂ)
    (Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
    (A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)) : Prop where
  isStripLift (s : ℝ) (hs : ρ ≤ s) : IsStripLift D.field.isFrame D.u D.v D.domain D.σ D.form
    D.spinor D.radius D.foot (K' s) (D.stripPart Z s) π Λ Λ' (fun _ => (-I) • .id ℝ _) A C
  exists_function (s : ℝ) (hs : ρ ≤ s) (w : ℝ → M → ℍ[ℝ]) (hw : IsTestField univ w)
    (hc : IsConormal D.field.isFrame D.u D.v D.σ w) (Q : Fin g → Set ℂ) (hQ : ∀ i, IsCompact (Q i))
    (hQW : ∀ i, Q i ⊆ D.stripPart Z s i)
    (h : ∀ t y, D.σ t y = 0 → w t y ≠ 0 →
      ∃ i, π (t, y) ∈ Q i ∧ ∃ b, Λ' (t, y) (EuclideanSpace.single i b) ≠ 0) :
    ∃ a : ℂ → EuclideanSpace ℂ (Fin g),
      (∀ i, IsPlaneTest (D.stripPart Z s i) fun z => a z i) ∧
      (∀ t y, D.σ t y = 0 → w t y = Λ' (t, y) (a (π (t, y)))) ∧
      ∫ z, ‖a z‖ ^ 2 ≤ K' s * curveIntegral D.field.frame D.σ D.foot fun t y => ‖w t y‖ ^ 2
  integral_le (φ : ℝ → M → ℍ[ℝ]) (hφ : IsTestField univ φ) (a : ℂ → EuclideanSpace ℂ (Fin g))
    (ha : ∀ i, IsPlaneTest (D.stripPart Z ρ i) fun z => a z i)
    (h : ∀ t y, D.σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y)))) :
    ∫ z, ‖a z‖ ^ 2 ≤ N * curveIntegral D.field.frame D.σ D.foot fun t y => ‖φ t y‖ ^ 2
  curveIntegral_le (w : ℝ → M → ℍ[ℝ]) (a : ℂ → EuclideanSpace ℂ (Fin g))
    (ha : ∀ i, IsPlaneTest (D.stripPart Z ρ i) fun z => a z i)
    (h : ∀ t y, D.σ t y = 0 → w t y = Λ' (t, y) (a (π (t, y)))) :
    curveIntegral D.field.frame D.σ D.foot (fun t y => ‖w t y‖ ^ 2) ≤ N * ∫ z, ‖a z‖ ^ 2
  sheet_eq (j : Fin g ⊕ Fin g) (z : ℂ)
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo ((Z j).back - 8 * D.μ) ℓ')
    (b : EuclideanSpace ℂ (Fin g)) : π ((Z j).map z) = z ∧
      Λ ((Z j).map z) b =
        derivMap D.field.frame D.σ ((Z j).map z) ((Z j).frame z (b (j.elim id id))) ∧
      Λ' ((Z j).map z) b = (Z j).value z (b (j.elim id id)) ∧
      A z b (j.elim id id) = (Z j).turn z * b (j.elim id id) ∧
      C z b (j.elim id id) = (Z j).term z (b (j.elim id id))
  page_eq (z : ℂ) (hz : z.re ∈ Icc 0 1) : A z = .id ℝ _ ∧
    C z = widePotential (Transverse.chartRep Φ (complexStructurePath _) (CR.rep ξ)) G
      (-D.μ / (1 - 2 * ε)) ((1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)) z
  exists_isPageLift : ∃ (x₁ r : ℝ) (E : Set ℂ) (π₀ : ℝ × M → ℂ)
    (N₁ N₂ : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]), D.IsOverPages x₁ r E ∧ ∀ i,
      D.IsPageLift Φ ξ G (-D.μ / (1 - 2 * ε)) ((1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)) E
        (widePart c (fun ζ => stripForm u (ζ.re, ζ.im)) (fun _ => ℓ' / 2) ρ i) π₀ π N₁ N₂ Λ Λ'

/-- **Functions on a wide strip are normal fields** along the surface of a holomorphic disc, if the
handles are small. On the rays of the handles the sheets are the same for all discs. -/
theorem exists_isWideLift (F : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T)
    (hw : 0 < w) (hd : 2 < d) (hH : H.HasLongRay l a₀ a₁ b₁) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Icc (a₀ + 9) a₁) (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ)
    (ε δ : ℝ) : ∃ R : Fin g ⊕ Fin g → RaySheet w d,
    ∀ {K κ ℓ : ℝ} {x y : SymmetricProductSpace S g}
      {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
      {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
      {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R' : ℝ}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}
      {f : Fin g ⊕ Fin g → ℂ → ℂ}, IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u →
      IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R' →
      IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u → IsSectionOf Φ ρ ξ u →
      IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f →
      ∀ {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {ℓ₁ : ℝ}, 0 < ℓ₁ →
      IsCollarGauge Φ u ξ P ν δ ℓ₁ G → ∃ (K₁ N ℓ' : ℝ) (K' : ℝ → ℝ), 0 < ℓ' ∧ ℓ' ≤ ℓ / 4 ∧
      ∀ ρ > 0, ∀ h ≥ 0, ∃ t₀ > 0, ∀ {t : ℝ}
        (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t),
        t ≤ t₀ → ∃ (Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j) (π : ℝ × M → ℂ)
          (Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
          (A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)),
          D.IsWideLift Z Φ ξ G ℓ' ρ N K' π Λ Λ' A C := by
  choose R hR using fun (n : Bool) (i : Fin g) => IsDiscPlan.exists_edgeSheet (F := F) (P := P)
    (ν := ν) (ε := ε) (δ := δ) (p := p) hw hd hH hr₀ (sideSign_sq n) (zeroSign_eq_sideSign n) i
  refine ⟨fun j => j.rec (R true) (R false), fun {K κ ℓ x y Φ Ψ V W ρ R' u ξ f} hu h hhol hξ hP
    {G ℓ₁} hℓ₁ hG => ?_⟩
  obtain ⟨C, hC⟩ := hG.exists_norm_le
  have hℓ := hP.edge_mem_Ioc
  choose K₀ hK₀ hR using fun n i => hR n i h hhol hξ hP
  obtain ⟨K₁, hK₁⟩ := Finite.exists_le fun x : Option (Bool × Fin g) => x.elim 1 fun x => K₀ x.1 x.2
  have hK₁' : 1 ≤ K₁ := hK₁ none
  replace hK₁ (n : Bool) (i : Fin g) : K₀ n i ≤ K₁ := hK₁ (some (n, i))
  have hK6 : 0 ≤ 4 * K₁ ^ 6 := by positivity
  obtain ⟨ℓ', hℓ', hℓ4, hℓ2⟩ : ∃ ℓ' > 0, ℓ' ≤ ℓ / 4 ∧ ℓ' ≤ ℓ₁ / 2 :=
    ⟨min (ℓ / 4) (ℓ₁ / 2), lt_min (by linarith [hℓ.1]) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  -- the places where points come together
  set Q : Set ℂ := {ζ ∈ verticalStrip 0 1 | ¬((points (stripForm u (ζ.re, ζ.im))).Nodup ∧
    c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im)))}
  have hQ : Q.Finite := hP.finite
  obtain ⟨b₀, hb₀⟩ := hQ.isBounded.exists_norm_le
  let B (s : ℝ) : Set ℂ := {ζ | ζ.re ∈ Icc (ℓ' / 4) (1 - ℓ' / 4) ∧ ∀ ζ' ∈ Q, s / 2 ≤ ‖ζ - ζ'‖}
  have hB (s : ℝ) : IsClosed (B s) := by
    have h1 : B s = re ⁻¹' Icc (ℓ' / 4) (1 - ℓ' / 4) ∩ ⋂ ζ' ∈ Q, {ζ | s / 2 ≤ ‖ζ - ζ'‖} := by
      ext ζ
      simp [B]
    rw [h1]
    exact (isClosed_Icc.preimage continuous_re).inter
      (isClosed_biInter fun ζ' _ => isClosed_le continuous_const (by fun_prop))
  have hB' (s : ℝ) (hs : 0 < s) (ζ : ℂ) (hζ : ζ ∈ B s) : ζ.re ∈ Icc (ℓ' / 4) (1 - ℓ' / 4) ∧
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im)) := by
    refine ⟨hζ.1, by_contra fun h1 => ?_⟩
    have h2 := hζ.2 ζ ⟨⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩, h1⟩
    rw [sub_self, norm_zero] at h2
    linarith
  choose K₄ hK₄ using fun s : {s : ℝ // 0 < s} => hP.exists_isStripLift hD hu h hhol hξ (hB s)
    (x₁ := ℓ' / 4) (by positivity) (hB' s s.2)
    ⟨hG.contDiffOn, hG.bijective, hG.smul_I, C, fun q hq => (hC q hq).1⟩
  let K' (s : ℝ) : ℝ := if hs : 0 < s then K₄ ⟨s, hs⟩ else 0
  -- lower bounds over the pages
  obtain ⟨N₀, hN₀⟩ := hP.exists_integral_lift_le hD hu h hhol hξ hG.contDiffOn.continuousOn
    fun q hq => (hC q hq).2
  choose K₂ hK₂ using fun s : {s : ℝ // 0 < s} => hN₀ (hB s) (x₁ := ℓ' / 4) (by positivity)
    (hB' s s.2)
  obtain ⟨N₂, hN₂⟩ := hP.exists_curveIntegral_lift_le hD hu h hhol hξ hG.contDiffOn.continuousOn
    fun q hq => (hC q hq).1
  let N₁ (r : ℝ) : ℝ := (Fintype.card Bool + 1) ^ 2 * max (g * (4 * K₁ ^ 6)) r
  let K₃ (s : ℝ) : ℝ := if hs : 0 < s then K₂ ⟨s, hs⟩ else 0
  refine ⟨4 * K₁ ^ 6, max (N₁ N₀) ((Fintype.card Bool * g + 1) * max (4 * K₁ ^ 6) N₂), ℓ',
    fun s => max (3 * max (4 * K₁ ^ 6) (K' s)) (N₁ (K₃ s)), hℓ', hℓ4, fun ρ hρ b₂ hb₂ => ?_⟩
  obtain ⟨r, t₁, E, hr, ht₁, hBE, hpage⟩ := hP.exists_isOverPages (hB ρ) (x₁ := ℓ' / 4)
    (by positivity) (hB' ρ hρ)
  choose t₂ ht₂ hZ using fun n i => hR n i K₁ (hK₁ n i) b₂ hb₂
  have ht₀ : 0 < min t₁ (min (ℓ' / 16) (ρ / (8 * (1 + 2 * |b₀|)))) :=
    lt_min ht₁ (lt_min (by positivity) (by positivity))
  obtain ⟨t₀, ⟨ht₀, ht₀'⟩, hi⟩ := (Filter.Eventually.and (p := (· ∈ Ioc 0 _)) (Ioc_mem_nhdsGT ht₀)
    (Filter.eventually_all.2 fun x : Bool × Fin g => Ioc_mem_nhdsGT (ht₂ x.1 x.2))).exists
  obtain ⟨h1, hℓt, hρt⟩ : t₀ ≤ t₁ ∧ t₀ ≤ ℓ' / 16 ∧ t₀ ≤ ρ / (8 * (1 + 2 * |b₀|)) := by
    simpa only [le_min_iff] using ht₀'
  refine ⟨t₀, ht₀, fun {t} D ht => ?_⟩
  have hE : D.IsOverPages (ℓ' / 4) r E :=
    have h2 := hpage (D.ofLE (ht.trans h1))
    ⟨h2.isOpen, h2.le, h2.mem_Ioc, h2.isPageSection, h2.mem_Ioo, h2.nodup, h2.mem_region⟩
  obtain ⟨π, N, N', hm⟩ := hE.exists_isMotionMap hD hu h hhol hξ hP hr
  choose Z hZ using fun n i => hZ n i D (ht.trans (hi (n, i)).2)
  have hε := hP.mem_Ioc
  have hμ := D.pos
  have hμt := D.le.trans ht
  set c₁ : ℝ := 1 - 2 * ε with hc₁
  have hc0 : 1 / 2 ≤ c₁ := by linarith [hε.2]
  have hc1 : c₁ ≤ 1 := by linarith [hε.1]
  -- places over the pages
  let W₀ (s : ℝ) : Set ℂ := {z | z.re ∈ Ioo (ℓ' / 2) (1 - ℓ' / 2) ∧ ∀ ζ' ∈ Q, s < ‖z - ζ'‖}
  have hW₀ (s : ℝ) : IsOpen (W₀ s) := by
    have h1 : W₀ s = re ⁻¹' Ioo (ℓ' / 2) (1 - ℓ' / 2) ∩ ⋂ ζ' ∈ Q, {z | s < ‖z - ζ'‖} := by
      ext ζ
      simp [W₀]
    rw [h1]
    exact (isOpen_Ioo.preimage continuous_re).inter
      (hQ.isOpen_biInter fun ζ' _ => isOpen_lt continuous_const (by fun_prop))
  have hplace (s : ℝ) (hs : ρ ≤ s) (z : ℂ) (hz : z ∈ W₀ s) :
      (c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ) ∈ B s := by
    obtain ⟨h2, h3⟩ := norm_place_sub_le hc0 hμ z
    have h4 : |1 - 2 * z.re| ≤ 1 := abs_le.2 ⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩
    have h5 := abs_le.1 (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
    refine ⟨⟨by linarith [h5.1, hz.1.1], by linarith [h5.2, hz.1.2]⟩, fun ζ' hζ' => ?_⟩
    have h6 := hz.2 ζ' hζ'
    have h7 := norm_sub_le_norm_sub_add_norm_sub z ((c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ)) ζ'
    have h8 : ‖z‖ ≤ ‖z - ζ'‖ + |b₀| := by
      linarith [norm_sub_norm_le z ζ', hb₀ ζ' hζ', le_abs_self b₀]
    have h9 : D.μ * (8 * (1 + 2 * |b₀|)) ≤ ρ := (le_div_iff₀ (by positivity)).1 (hμt.trans hρt)
    rw [norm_sub_rev] at h2
    nlinarith [mul_le_mul_of_nonneg_left h8 hμ.le, hℓ.2]
  have hBB (s : ℝ) (hs : ρ ≤ s) : B s ⊆ B ρ := fun ζ hζ =>
    ⟨hζ.1, fun ζ' hζ' => (by linarith : ρ / 2 ≤ s / 2).trans (hζ.2 ζ' hζ')⟩
  have hS := D.isDiscSection.isCurveSetting
  have hk : (c₁ + 2 * D.μ) / c₁ ∈ Icc (1 / 2) 2 := by
    constructor
    · rw [le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by linarith)]
      linarith [hℓ.2]
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
  let m : ℝ := -D.μ / c₁
  let k : ℝ := (c₁ + 2 * D.μ) / c₁
  have hWB (s : ℝ) (hs : ρ ≤ s) (ζ : ℂ) (hζ : (m + k * ζ : ℂ) ∈ W₀ s) : ζ ∈ B s :=
    (place_eq (by linarith : 0 < c₁) hμ ζ).2.1 ▸ hplace s hs _ hζ
  have hWE (s : ℝ) (hs : ρ ≤ s) (ζ : ℂ) (hζ : (m + k * ζ : ℂ) ∈ W₀ s) : ζ ∈ E :=
    hBE (hBB s hs (hWB s hs ζ hζ))
  let L (p : ℝ × M) := (N p).comp ((G ((π p).re, (π p).im)).comp e)
  let L' (p : ℝ × M) := (N' p).comp ((G ((π p).re, (π p).im)).comp ((k * I : ℂ) • e))
  let C₀ := widePotential (Transverse.chartRep Φ (complexStructurePath _) (CR.rep ξ)) G m k
  have h₁ (s : {s // ρ ≤ s}) : IsStripLift D.field.isFrame D.u D.v D.domain D.σ D.form D.spinor
      D.radius D.foot (K' s) (fun _ => W₀ s.1) (fun p => m + k * π p) L L'
      (fun _ => (-I) • .id ℝ _) (fun _ => .id ℝ _) C₀ := by
    have h2 : 0 < s.1 := hρ.trans_le s.2
    rw [show K' s = K₄ ⟨s, h2⟩ from dif_pos h2]
    exact (hK₄ ⟨s, h2⟩ hE hr ((hBB s.1 s.2).trans hBE) hm m k hk).congr hS.isRetraction
      (fun _ z hz => ⟨_, hplace s.1 s.2 z hz, (place_eq (by linarith) hμ z).2.2⟩)
      (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩) fun _ _ _ => ⟨rfl, rfl, rfl⟩
  have h₂ (n : Bool) (i : Fin g) (z : ℂ) (hz : (edgeCoord (sideSign n) z).re ∈ Ico 0 ℓ') :
      let ζ : ℂ := (c₁ * z + D.μ) / (c₁ + 2 * D.μ : ℝ)
      (edgeCoord (sideSign n) ζ).re ∈ Ioo 0 ℓ ∧ (∀ v, (Z n i).term z (v i) = C₀ z v i) ∧
        (ζ ∈ E → π ((Z n i).map z) = ζ ∧ ∀ v, L ((Z n i).map z) v =
          derivMap D.field.frame D.σ ((Z n i).map z) ((Z n i).frame z (v i))) := by
    intro ζ
    obtain ⟨h2, h3, h4, h5⟩ := hZ n i z ⟨hz.1, hz.2.trans_le hℓ4⟩
    have h6 : (edgeCoord (sideSign n) ζ).re < ℓ₁ := h3.trans_lt (by linarith [hz.2, hμt, hℓt])
    have h7 : Ioo 0 (ℓ / 2) ⊆ Ioo 0 ℓ := Ioo_subset_Ioo_right (by linarith [hℓ.1])
    refine ⟨h7 h2, h5 hG.contDiffOn hG.bijective hG.smul_I ?_, fun hζ => ?_⟩
    · have h8 : Continuous fun ζ => (edgeCoord (sideSign n) ζ).re :=
        continuous_re.comp (contDiff_edgeCoord _).continuous
      filter_upwards [(isOpen_Ioo.preimage h8).mem_nhds (h7 h2),
        (isOpen_Iio.preimage h8).mem_nhds h6] with ζ h8 h9 v
      exact hG.fibreDeriv_eq hP n h8 h9.le v
    · obtain ⟨h8, h9⟩ := h4 hE hm hζ
      refine ⟨h8, fun v => (h9 _ _ ?_)⟩
      rw [h8]
      exact hG.fibreDeriv_eq hP n (h7 h2) h6.le _
  obtain ⟨π', Λ, Λ', A, C', k1, k2, k3, k4, k5, k6⟩ := hP.exists_lift_of_sheets hE hm hK6 hℓ4 Z
    (fun s : {s // ρ ≤ s} => ⟨hW₀ s.1, hWE s.1 s.2, h₁ s⟩) h₂
  have h3 (n : Bool) (z : ℂ) :
      (edgeCoord (sideSign n) z).re = 1 / 2 + sideSign n * (1 / 2 - z.re) := rfl
  have h3' (z : ℂ) : (edgeCoord (sideSign false) z).re = z.re ∧
      (edgeCoord (sideSign true) z).re = 1 - z.re := by
    constructor
    · rw [h3, show sideSign false = -1 from rfl]
      ring
    · rw [h3, show sideSign true = 1 from rfl]
      ring
  -- the parts of the wide strip
  let O₀ : Set ℂ := {z | z.re ∈ Ioo (ℓ' / 2) (1 - ℓ' / 2)}
  let O (n : Bool) : Set ℂ := {z | (edgeCoord (sideSign n) z).re < ℓ'}
  let V (n : Bool) (i : Fin g) : Set ℂ :=
    {z | (edgeCoord (sideSign n) z).re ∈ Ioo ((Z n i).back - 8 * D.μ) ℓ'}
  let W' : ℝ → Fin g → Set ℂ := widePart c (fun ζ => stripForm u (ζ.re, ζ.im))
    (Sum.elim (fun i => (Z true i).back - 8 * D.μ) fun i => (Z false i).back - 8 * D.μ)
  have hWV (s : ℝ) (n : Bool) (i : Fin g) : W' s i ∩ O n ⊆ V n i := fun z hz => by
    refine ⟨?_, hz.2⟩
    cases n
    · exact hz.1.1.1.trans_eq (h3' z).1.symm
    · have h4 : z.re < 1 - ((Z true i).back - 8 * D.μ) := hz.1.1.2
      linarith [(h3' z).2]
  have hWO (s : ℝ) (i : Fin g) : W' s i ∩ O₀ ⊆ W₀ s := fun z hz =>
    ⟨hz.2, fun ζ' hζ' => not_le.1 fun h6 => hζ'.2 (hz.1.2 ζ' hζ'.1 h6)⟩
  have hOO : O₀ ∪ ⋃ n, O n = univ := eq_univ_of_forall fun z => by
    rcases lt_or_ge z.re ℓ' with h4 | h4
    · exact .inr (mem_iUnion.2 ⟨false, (h3' z).1.trans_lt h4⟩)
    rcases lt_or_ge (1 - z.re) ℓ' with h5 | h5
    · exact .inr (mem_iUnion.2 ⟨true, (h3' z).2.trans_lt h5⟩)
    · exact .inl ⟨by linarith, by linarith⟩
  have hw1 (s : ℝ) (hs : ρ ≤ s) : IsStripLift D.field.isFrame D.u D.v D.domain D.σ D.form D.spinor
      D.radius D.foot (3 * max (4 * K₁ ^ 6) (K' s)) (W' s) π' Λ Λ' (fun _ => (-I) • .id ℝ _)
      A C' := by
    refine (k1 ⟨s, hs⟩).congr hS.isRetraction (fun i z hz => ?_) (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)
      fun _ _ _ => ⟨rfl, rfl, rfl⟩
    obtain h4 | h4 := (hOO ▸ mem_univ z : z ∈ O₀ ∪ ⋃ n, O n)
    · exact .inl (hWO s i ⟨hz, h4⟩)
    · obtain ⟨n, h4⟩ := mem_iUnion.1 h4
      exact .inr (mem_iUnion.2 ⟨n, hWV s n i ⟨hz, h4⟩⟩)
  -- coordinates on the sheets
  have hO₀ : IsOpen O₀ := isOpen_Ioo.preimage continuous_re
  have hO (n : Bool) : IsOpen (O n) :=
    isOpen_Iio.preimage (continuous_re.comp (contDiff_edgeCoord _).continuous)
  have hV' (n : Bool) (i : Fin g) (z : ℂ) (hz : z ∈ V n i) :
      (edgeCoord (zeroSign (side n i)) z).re ∈ Ioo ((Z n i).back - 8 * D.μ) (ℓ / 4) := by
    rw [(zeroSign_eq_sideSign n _).2 ⟨i, rfl⟩]
    exact ⟨hz.1, hz.2.trans_le hℓ4⟩
  have hVo (n : Bool) (i : Fin g) : IsOpen (V n i) :=
    isOpen_Ioo.preimage (continuous_re.comp (contDiff_edgeCoord _).continuous)
  have hF (n : Bool) (i : Fin g) := (Z n i).isCurveChart.mono hS.isRetraction (hVo n i) (hV' n i)
    (Z n i).injOn fun z hz => ((Z n i).mem_domain z hz).2.2.1
  have hWo (s : ℝ) (i : Fin g) : IsOpen (W' s i) := isOpen_widePart hQ
  -- lower bounds
  have hl (s : ℝ) (hs : ρ ≤ s) : D.IsPageLift Φ ξ G m k E (W₀ s) π π' N N' Λ Λ' :=
    ⟨hm, hk, hW₀ s, hWE s hs, k4, fun p hp =>
      have h4 := k5 ⟨s, hs⟩ p hp
      ⟨h4.1, fun b => ⟨congrArg (· b) h4.2.1, congrArg (· b) h4.2.2⟩⟩⟩
  have hback (n : Bool) (i : Fin g) : (Z n i).back - 8 * D.μ < 0 := by
    linarith [(Z n i).isBarrier.le, (Z n i).isBarrier.nonpos]
  have hpoints (s : ℝ) (hs : ρ ≤ s) (z₀ : ℂ) (hz₀ : z₀ ∈ O₀) (hW : ∃ i, z₀ ∈ W' s i) :
      (∀ i, z₀ ∈ W' s i) ∧ z₀ ∈ W₀ s := by
    obtain ⟨i, hi⟩ := hW
    refine ⟨fun j => ⟨⟨(hback false j).trans (by linarith [hz₀.1]), hz₀.2.trans_le ?_⟩, hi.2⟩,
      hWO s i ⟨hi, hz₀⟩⟩
    have h5 := hback true j
    change _ ≤ 1 - ((Z true j).back - 8 * D.μ)
    linarith
  have hnorm (s : ℝ) (hs : ρ ≤ s) {Λ₀ : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
      (hΛ : Λ₀ = Λ ∨ Λ₀ = Λ') {r : ℝ} (hr : ∀ (φ : ℝ → M → ℍ[ℝ])
        (a : ℂ → EuclideanSpace ℂ (Fin g)), IsPlaneTest (W₀ s) a →
        (Continuous fun p : ℝ × M => φ p.1 p.2) →
        (∀ t y, D.σ t y = 0 → φ t y = Λ₀ (t, y) (a (π' (t, y)))) →
          ∫ z, ‖a z‖ ^ 2 ≤ r * curveIntegral D.field.frame D.σ D.foot fun t y => ‖φ t y‖ ^ 2)
      {φ : ℝ → M → ℍ[ℝ]} (hφ : IsTestField univ φ) {a : ℂ → EuclideanSpace ℂ (Fin g)}
      (ha : ∀ i, IsPlaneTest (W' s i) fun z => a z i)
      (h : ∀ t y, D.σ t y = 0 → φ t y = Λ₀ (t, y) (a (π' (t, y)))) :
      ∫ z, ‖a z‖ ^ 2 ≤ N₁ r * curveIntegral D.field.frame D.σ D.foot fun t y => ‖φ t y‖ ^ 2 :=
    (hw1 s hs).integral_le hS hΛ hO₀ hO hOO (hWV s) hK6 hF (fun n i z hz =>
      ⟨((Z n i).mem_domain z (hV' n i z hz)).2.2.1, (k2 n i z hz).1, fun b =>
        ⟨((k2 n i z hz).2 b).1, ((k2 n i z hz).2 b).2.1⟩⟩) k6 (fun φ a hφ ha h =>
      hr φ a ((isPlaneTest_of_components ha).mono (iUnion_subset (hWO s))) hφ.1.continuous h)
        hφ ha h
  refine ⟨fun j => j.rec (Z true) (Z false), π', Λ, Λ', A, C', fun s hs => ?_,
    fun s hs w hw hc Q hQ hQW hwQ => ?_, fun φ hφ a ha h => ?_, fun w a ha h => ?_,
    fun j z hz b => ?_, k3,
    _, r, E, π, N, N', hE, fun i => ?_⟩
  · have h4 := hw1 s hs
    exact { h4 with
      curveIntegral_le := fun φ hφ a ha h => (h4.curveIntegral_le φ hφ a ha h).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun z => sq_nonneg _)) }
  · obtain ⟨a, h4, h5⟩ := (hw1 s hs).exists_function hS (hWo s) hO₀ hO hOO (fun z₀ hz₀ hW =>
        have h4 := hpoints s hs z₀ hz₀ hW
        ⟨h4.1, (hl s hs).exists_points hD h hhol hξ hP hE (fun q hq => (hG.bijective q hq).1) h4.2⟩)
      hVo (hWV s) hF (fun n i z hz =>
        have h4 := (Z n i).mem_domain z (hV' n i z hz)
        ⟨h4.1, interior_subset h4.2.1, h4.2.2.1, (k2 n i z hz).1, (Z n i).injective_value z
          (hV' n i z hz), fun b => ((k2 n i z hz).2 b).2.1⟩) k6 hw hc hQ hQW hwQ
    refine ⟨a, h4, h5, (hnorm s hs (.inr rfl) (r := K₃ s) (fun φ a ha hφ => ?_) hw h4 h5).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        ((hw1 s hs).curveIntegral_nonneg hS (.inr rfl) h4 hw h5))⟩
    simp only [K₃, dif_pos (hρ.trans_le hs)]
    exact (hK₂ ⟨s, hρ.trans_le hs⟩ hE (hl s hs) (hWB s hs) ha hφ).2
  · exact (hnorm ρ le_rfl (.inl rfl) (fun φ a ha hφ =>
      (hK₂ ⟨ρ, hρ⟩ hE (hl ρ le_rfl) (hWB ρ le_rfl) ha hφ).1) hφ ha h).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          ((hw1 ρ le_rfl).curveIntegral_nonneg hS (.inl rfl) ha hφ h))
  · exact ((hw1 ρ le_rfl).curveIntegral_le_of_sheets hS (.inr rfl) (hWo ρ) hO₀ hO hOO (hWV ρ) hK6
      hF (fun n i z hz => ⟨((Z n i).mem_domain z (hV' n i z hz)).2.2.1, (k2 n i z hz).1, fun b =>
        ⟨((k2 n i z hz).2 b).1, ((k2 n i z hz).2 b).2.1⟩⟩) k6 (fun φ a hφ ha h =>
      hN₂ hE (hl ρ le_rfl) ((isPlaneTest_of_components ha).mono (iUnion_subset (hWO ρ))) hφ h)
        ha h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (integral_nonneg fun z => sq_nonneg _))
  · obtain i | i := j
    · rw [(zeroSign_eq_sideSign true (.inl i)).2 ⟨i, rfl⟩] at hz
      exact ⟨(k2 true i z hz).1, (k2 true i z hz).2 b⟩
    · rw [(zeroSign_eq_sideSign false (.inr i)).2 ⟨i, rfl⟩] at hz
      exact ⟨(k2 false i z hz).1, (k2 false i z hz).2 b⟩
  · rw [show widePart c _ _ ρ i = W₀ ρ from Set.ext fun z => mem_widePart_iff]
    exact hl ρ le_rfl

end SeibergWitten.HeegaardPlug
