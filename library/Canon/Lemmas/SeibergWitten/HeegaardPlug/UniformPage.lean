/-
The lines of a generator and a page outside the plug are a uniform surface, for all fine fields.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.DiscClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscRigid
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedRigid
import Canon.Lemmas.SeibergWitten.HeegaardPlug.InvertiblePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LongRay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageStillSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedVariant
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RegularSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidPage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetRate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallHandles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillGuide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformSurface

/-!
# Uniform surfaces with a page

The map `U` counts solutions near the lines of a generator and a page outside the plug. If the
constant disc of the generator is regular, these lines and the page are a rigid surface for all fine
fields. Two clocks near a point of the page fix its time. The field does not move. The bounds of the
surface do not depend on the height of the barriers on the handles.

## Main result

* `SeibergWitten.HeegaardPlug.exists_uniformPage`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer
open Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot Set SeibergWitten.DiscSurface
open SeibergWitten.MovingPath
open SeibergWitten.VortexLine SeibergWitten.VortexSurface SymmetricProductSpace Topology
open scoped ContDiff ENNReal Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The constant disc of a generator** is a plan, without clocks. -/
private theorem exists_isDiscPlan_const {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] [Nonempty S] {g : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {T : ℝ} {x : SymmetricProductSpace S g}
    (D : RegularDisc p a b (c.symm 0) x x (.const _ x) 0) (hD : IsPlugDiagram a b c T)
    {w κ ℓ δ : ℝ} (hw : 0 < w) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ → P j z ∉ c.symm '' closedBall 0 1)
    {x' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x)
    {thin : Set (S × ℝ)} {L : ℝ} {F : PlugField o ι a b c thin T L} {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1) :
    ∃ K₀, ∃ ℓ₁ ∈ Ioc 0 ℓ, ∀ K ≥ K₀, ∀ ℓ' ∈ Ioc 0 ℓ₁, ∀ {d l a₀ a₁ b₁ : ℝ} {H : Handle w d}, 2 < d →
      H.HasLongRay l a₀ a₁ b₁ →
        IsDiscPlan F H P ν ε δ K κ ℓ' l a₀ a₁ b₁ (fun _ => x) (fun j _ => x' j) ∧
        HasDenseValues F H P ν ε δ K κ ℓ' a₀ a₁ b₁ (fun _ => x) (fun j _ => x' j) ∧
        HasDenseDuals F H P ν ε δ K κ ℓ' a₀ a₁ b₁ (fun _ => x) (fun j _ => x' j) ![] ![] := by
  have hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) :=
    ⟨D.isWhitneyDisk.2.2.1 ⟨I, by simp⟩ (by simp) (by simp),
      D.isWhitneyDisk.2.2.2 ⟨I, by simp⟩ (by simp) (by simp)⟩
  obtain ⟨hxn, hxc⟩ := hD.nodup_points hx
  have h12 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have hKc : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn
      (c.continuousOn_symm.mono (h12.trans hD.closedBall_subset))).isClosed
  obtain ⟨C', hC'⟩ := D.exists_areClocks hKc hxn fun s hs h => hxc s hs (image_mono h12 h)
  obtain ⟨C, hC⟩ := Finite.exists_le fun j => |x' j|
  have hc (q : ℝ × ℝ) : stripForm (.const (closedBall (0 : ℂ) 1) x) q = x := by
    rw [stripForm, diskExtension]
    split_ifs <;> rfl
  obtain ⟨K₀, ℓ₁, hℓ₁, h⟩ := D.exists_isDiscPlan hD hC' hw hκ hℓ hδ (C := fun _ => |C|)
    (f := fun j _ => x' j) hP
    (fun j => isEdge_const ((hC j).trans (le_abs_self C)) fun _ => abs_nonneg C)
    (fun j _ _ _ => by rw [hc]; exact hx' j) hε hF
  simp only [hc] at h
  refine ⟨K₀, ℓ₁, hℓ₁, fun K hK ℓ' hℓ' {d l a₀ a₁ b₁ H} hd hH => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := h K hK ℓ' hℓ' hd hH
  refine ⟨h1, h2, ?_⟩
  convert h3

/-- Clocks with a mean over a plane that is not zero are not zero. -/
private theorem clockField_ne_zero {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
    [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
    (F : PlugField o ι a b c thin T L) (hT : 6 < T) {σ₀ : ℂ} (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2))
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {w : ℝ → ℝ} {G k : M → ℝ}
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (heF : ∀ p ∈ tsupport w ×ˢ tsupport G, ∀ k, e k p.2 = F.frame k p.2) {z : ℂ}
    (hz : clockDensity (F.planeMap σ₀) w G k z ≠ 0) :
    clockField he w (gradientForm e G k) ≠ 0 := fun h0 => by
  have hN := F.isComplexChart_planeMap (σ₀ := σ₀)
  have hN0 : (z, (0 : ℂ)) ∈
      {x : ℂ × ℂ | (x.1, (σ₀ + x.2).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ} := by
    change (z, (σ₀ + 0).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ
    rw [add_zero]
    exact F.mem_back_source_of_mem hσ₀ hT z
  have hc := hN.contMDiffOn.contMDiffAt (hN.isOpen.mem_nhds hN0)
  have hd := hc.mdifferentiableAt (n := ∞) (by simp)
  have hf {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      DifferentiableAt ℝ (fun q => f (F.planeMap σ₀ q).2) (z, 0) :=
    ((hf.mdifferentiableAt (by simp)).comp _ hd.snd).differentiableAt
  have heF' := heF _ (mem_tsupport_of_clockDensity_ne_zero hc.continuousAt hz)
  obtain ⟨hw, hdet⟩ := smul_ne_zero_iff.1 hz
  have h1 := congrArg (fun p : SpinorPair => p.fst)
    (congrFun (congrFun h0 (F.planeMap σ₀ (z, 0)).1) (F.planeMap σ₀ (z, 0)).2)
  replace h1 := (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero hw)).1 h1
  have h2 (c : ℂ) : clockDeterminant (F.planeMap σ₀) G k z c = 0 := by
    have h3 := lineVolume_gradientForm (he := he) hG hk hn hn1 hN.isOpen hN.contMDiffOn hN0
      (v := F.field (F.planeMap σ₀ (z, 0)).2) (by
        rw [boxQuaternion_congr_frame (he := F.isFrame) heF', ← hN.boxQuaternion_apply hN0]
        simp) hd.fst.differentiableAt.hasFDerivAt (hf hG).hasFDerivAt (hf hk).hasFDerivAt c
    rw [h1] at h3
    simpa [lineVolume, clockDeterminant] using h3
  exact hdet (by simp [h2]; rfl)

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The lines of a generator and a page outside the plug** are a rigid surface for all fine
fields, if the constant disc of the generator is regular. The field does not move. The clocks are
any two functions near the point `w₀` of the page whose means over the page are linearly
independent. The bounds of the surface do not depend on the height of the barriers. -/
theorem exists_uniformPage (hD : IsPlugDiagram a b c T) (hF : IsThinning F) {H₁ H₂ : Set M}
    (hFH : ∀ n, (F n).HasClasses H₁ H₂) {E : ℝ}
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField E 0)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : SymmetricProductSpace S g} (D : RegularDisc p a b (c.symm 0) x x (.const _ x) 0)
    {x' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x) {δ₁ η₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hη₁ : 0 < η₁) {σ₀ : ℂ} (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2)) (w₀ : ℂ) :
    ∃ O ∈ 𝓝 ((F 0).backMap (2 + I * σ₀, w₀)),
      ∀ {b₀ : Fin 2 → ℝ → ℝ} {f : Fin 2 → M → ℝ} {f₀ : M → ℝ}, (∀ i, ContDiff ℝ ∞ (b₀ i) ∧
        HasCompactSupport (b₀ i) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f i) ∧
        tsupport (b₀ i) ×ˢ tsupport (f i) ⊆ O ∧
        IsPlaneTest univ (clockDensity ((F 0).planeMap σ₀) (b₀ i) (f i) f₀)) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀ →
      LinearIndependent ℝ (fun i => ∫ z, clockDensity ((F 0).planeMap σ₀) (b₀ i) (f i) f₀ z) →
      ∃ (κ ℓ : ℝ) (C : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ), 0 < κ ∧ 0 < ℓ ∧
        HoldsWithScale F w A P ν ε δ fun {i d H _ _} s η N =>
          ∀ {u : (x : M) → TangentSpace (𝓡 3) x}
            (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
            (hu0 : ∀ x, u x ≠ 0), N.IsFitting (direction N.isFrame u) →
            (∀ t, SymmetricProductSpace.mk t = x → IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i)
              (fun i => ι ∘ b i) (ι (c.symm 0)) (ι ∘ t)
                (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0))) →
            ∀ G, N.IsStill η x' G → ∀ k : ℕ, (k + 1 : ℕ) < T →
              ∃ R : N.RigidSurface (K d H.stretch H.radius) κ ℓ C η (fun _ => x) u G G x k (k + 1) 2
                  δ₁ η₁ (some σ₀), R.field = (fun _ => G) ∧
                R.curve = (fun j => (N.guide j fun _ => x' j).curve) ∧ R.weight = b₀ ∧
                R.test = (fun i => gradientForm N.frame (f i) f₀) ∧
                R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k)
                  (fun _ => k) (fun _ => k + 1) (fun _ => (F i).short.rotation 0) R.ends
                  (N.surfaceWith (fun _ => x) R.curve (some σ₀)) R.σ R.weight R.test ∧
                R.IsUniform s fun j _ => x' j := by
  have hT := hD.lt
  have hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) :=
    ⟨D.isWhitneyDisk.2.2.1 ⟨I, by simp⟩ (by simp) (by simp),
      D.isWhitneyDisk.2.2.2 ⟨I, by simp⟩ (by simp) (by simp)⟩
  obtain ⟨O, hO, hOF⟩ := hF.exists_hasPlaneChart hT hσ₀ w₀
  refine ⟨O, hO, fun {b₀ f f₀} hf hf₀ hind => ?_⟩
  obtain ⟨l₀, hplane⟩ := exists_isInvertible_plane M S g
  obtain ⟨l₁, hlines⟩ := exists_isInvertible M S g
  have hP (j) : IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j) :=
    ⟨hA.isCollar j, hA.isSqueeze j⟩
  obtain ⟨C, hC⟩ := Finite.exists_le fun j => |x' j|
  have hC0 (k : ℕ) : 0 ≤ (fun _ => |C| : ℕ → ℝ) k := abs_nonneg C
  obtain ⟨d₁, hguide⟩ := exists_forall_isGuided_const (o := o) (ι := ι) (L := L) hD hw hA.pos hP
    one_pos one_pos hC0
  choose K₀ hK₀ using hguide
  classical
  let K (d : ℝ) (s r : ℝ → ℝ) : ℝ :=
    if h : d₁ ≤ d ∧ ∃ H : Handle w d, H.stretch = s ∧ H.radius = r then
      max 0 (K₀ d h.1 h.2.choose) else 0
  have hK {d : ℝ} (hd : d₁ ≤ d) (H : Handle w d) : ∃ H₀ : Handle w d, H₀.stretch = H.stretch ∧
      H₀.radius = H.radius ∧ K d H.stretch H.radius = max 0 (K₀ d hd H₀) := by
    have h1 : d₁ ≤ d ∧ ∃ H₀ : Handle w d, H₀.stretch = H.stretch ∧ H₀.radius = H.radius :=
      ⟨hd, H, rfl, rfl⟩
    exact ⟨h1.2.choose, h1.2.choose_spec.1, h1.2.choose_spec.2, dif_pos h1⟩
  refine ⟨1, 1, fun _ => |C|, K, one_pos, one_pos, .of_isFlat
    ⟨max (max (4 * max l₀ l₁ + 1) 37) (16 / η₁), max d₁ 3, δ₁ / 40, by positivity,
      fun l d H a₀ a₁ b₁ hl hd hH hHw hHs => ?_⟩⟩
  simp only [max_le_iff] at hl hd
  obtain ⟨H₀, hH₀s, hH₀r, hKH⟩ := hK hd.1 H
  have hR := hH.later (a₀' := a₀ + l / 2 + 3 / 2) (l' := l / 4 - 1 / 4) (by linarith [hl.1.2])
    (by linarith [hl.1.2]) (by linarith [hl.1.2]) (by linarith [hH.add_le])
  filter_upwards [hv, hA.eventually_isProductAt, hA.eventually_le,
    hA.eventually_disjoint_middle hF hD.lt, hA.eventually_time (1 / 8) (by norm_num), hOF,
    hA.tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with i hvi hFA hδi hAm
      hAt hOi hεi
  have hε : ε i ∈ Ioo 0 (1 / 4) := ⟨hA.pos_left i, hεi⟩
  have hδ : δ i ∈ Ioc 0 δ₀ := ⟨hA.pos_right i, hδi⟩
  rw [← hF.page_eq i, ← hF.height_eq i] at hFA
  have hFp (q) (hq : q ∈ (F i).page.source) (hq2 : q.2 ∈ Ioo (1 + ε i) (2 - ε i)) :=
    (hFA q hq hq2).1
  have hF1 (q) (hq : q ∈ (F i).page.source) (hq2 : q.2 ∈ Ioo (1 + ε i) (2 - ε i)) :=
    And.intro (hFA q hq hq2).2 ((F i).dotProduct_self _ fun h =>
      hFp q hq hq2 (interior_subset (hA.handles_subset i h)))
  -- the short orbit
  have hsi : (F i).short.image (F i).short.radius = (F 0).short.image (F 0).short.radius := by
    rw [(hF.short_eq i).1]
    exact image_congr fun p _ => (hF.short_eq i).2 p
  have hsi' : ∀ y ∈ (F i).short.image (F i).short.radius, ‖(F i).winding y‖ < 1 / 2 := by
    rwa [hsi, hF.winding_eq i]
  have hAs : Disjoint (A i) ((F i).short.image (F i).short.radius) :=
    disjoint_left.2 fun y hy hy' => by
      obtain ⟨t, -, h1⟩ := hAt y hy
      have h2 := hshort y (hsi ▸ hy')
      rw [h1, Complex.norm_exp] at h2
      norm_num [← ofReal_mul, ← ofReal_div] at h2
  -- the equation along the lines and along the page
  obtain ⟨K₁, ℓ₁, hℓ₁, hplan⟩ := exists_isDiscPlan_const D hD hw (one_pos : (0 : ℝ) < 1)
    (one_pos : (0 : ℝ) < 1) hδ.1 (fun j => ⟨(hP j).1.mono hδ.2, (hP j).2.mono hδ.2, fun z hz =>
      hA.notMem j z (hz.trans_le hδ.2)⟩) hx' ⟨hε.1, hε.2.le⟩ hF1
  set K' := max (K d H.stretch H.radius) K₁
  obtain ⟨hp, hden, hdual⟩ := hplan K' (le_max_right _ _) ℓ₁ ⟨hℓ₁.1, le_rfl⟩
    (by linarith [hd.2]) hR
  have hpm : (F i).planeMap σ₀ = (F 0).planeMap σ₀ := funext fun x => by
    rw [PlugField.planeMap_eq, PlugField.planeMap_eq, hF.back_eq, hF.backHeight_eq]
  have hl₀ := le_max_left l₀ l₁
  have hl₁ := le_max_right l₀ l₁
  obtain ⟨K₃, t, ht, hplane⟩ := hplane hD hsi' hp hden hdual (by linarith [hl.1.1]) hσ₀ (b₀ := b₀)
    (f := f) (f₀ := f₀) (fun j => ⟨(hf j).1, (hf j).2.1, (hf j).2.2.1, hpm ▸ (hf j).2.2.2.2,
      fun p hp => hOi.exists_winding_eq (by linarith) ((hf j).2.2.2.1 hp)⟩) hf₀ (hpm ▸ hind)
  obtain ⟨K₂, t₁, ht₁, hlines⟩ := hlines hD hsi' hp hden (by linarith [hl.1.1]) (n := 0) ![] ![]
    (fun _ => ![]) (fun _ => ![]) (t₀ := 1) hdual
    (fun _ _ => ⟨0, 1, one_pos, fun _ _ _ i => i.elim0⟩) (fun i => i.elim0) one_pos
    (fun _ _ i => i.elim0) (fun _ _ i => i.elim0)
  filter_upwards [eventually_ge_atTop K₃, eventually_ge_atTop K₂] with K₄ hK₃ hK₂
  filter_upwards [eventually_ge_atTop t⁻¹, eventually_ge_atTop t₁⁻¹] with α hα hα₁ H' hH'' hα'
  filter_upwards [eventually_ge_atTop (H.radius (d + 1) + 1)] with B hB
  obtain ⟨η₂, hη₂, hg⟩ := hK₀ d hd.1 H₀ H' (hH''.stretch_eq.trans hH₀s.symm)
    (hH''.radius_eq.trans hH₀r.symm) (thin i) (F i) (A i) (ε i) (δ i) B hδ (by rwa [hH₀r])
  have h00 (j) : (0 : ℂ × ℝ) ∈ (Sum.elim (F 0).lower (F 0).upper j).source := by
    obtain j | j := j
    · simp [((F 0).isFlatZero_lower j).source_eq]
    · simp [((F 0).isFlatZero_upper j).source_eq]
  have hW (k : Fin g) := AlignedField.eventually_winding (F := F i) hD (half_pos hε.1) k
  have hflat := AlignedField.eventually_target_subset (F := F i) (A := A i) (H := H') (P := P)
    (ν := ν) (ε := ε i) (δ := δ i) (B := B) (F 0).scale_pos
    (f := Sum.elim (F 0).lower (F 0).upper) h00 fun k => ⟨hW k _ (.inl rfl), hW k _ (.inr rfl)⟩
  filter_upwards [Ioc_mem_nhdsGT hη₂] with η hη
  have hμK : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 2 * K' * μ < η := by
    have h1 : ContinuousAt (fun μ : ℝ => 2 * K' * μ) 0 := by fun_prop
    exact (h1.eventually_lt_const (by simpa using hη.1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hg η hη, Ioc_mem_nhdsGT ht, Ioc_mem_nhdsGT ht₁, Ioc_mem_nhdsGT hε.1, hflat, hμK]
    with μ hgμ hμt hμt₁ hμε hflat hμK N hN u hu hu0 hfit hux G hG k hk
  obtain ⟨hedge, hGm, hGu⟩ := hgμ N x x' G hx (fun j => ⟨hx' j, (hC j).trans (le_abs_self C)⟩) hG
  have hμ := hμt.1
  have hK' : K d H.stretch H.radius ≤ K' := le_max_left _ _
  replace hGu := hGu.mono hμ ((le_max_right 0 _).trans_eq hKH.symm) le_rfl
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK' zero_le_two) hμ.le).trans_lt hμK)
  rw [hH''.stretch_eq, hH''.radius_eq]
  have hFN (y) (hy : y ∈ (F i).short.image (F i).short.radius) (k) :
      N.frame k y = (F i).frame k y := N.frame_eq y (disjoint_right.1 hAs hy) k
  have hB' : H'.radius (d + 1) + 1 ≤ B := by rwa [hH''.radius_eq]
  have hd0 : 0 ≤ d := by linarith [hd.2]
  have hε2 : ε i ∈ Ioo 0 (1 / 2) := ⟨hε.1, by linarith [hε.2]⟩
  have hk₀ (r) (hr : a₀ ≤ r) : H'.speed r = 1 := hH''.speed_eq ▸ hH.speed_eq r hr
  have hm₀ (r) (hr : r ≤ a₀ + l + 3) : H'.rate r = 1 := by
    rw [hH''.rate_eq r fun h => by linarith [h.1, hH.add_le, hl.1.2],
      hH.rate_eq_of_le r (by linarith [hH.add_le, hl.1.2, hH.lt])]
  have hm₁ (r) (hr : r ≤ b₁ + 3 * l / 4 + 1 / 4 + 1) : 0 < H'.rate r := one_pos.trans_le
    ((hH.rate_eq_of_le r (by linarith [hH.nine_le])).symm.trans_le (hH''.rate_le r))
  have hlr : b₁ + 3 * l / 4 + 1 / 4 + 2 ≤ H'.tubeLength := by
    linarith [hH''.tubeLength_eq, hH.add_le_tubeLength, hH.nine_le]
  have hl₂ : a₀ + l + 4 ≤ H'.tubeLength := by linarith [hH.add_le, hH.lt, hH.nine_le]
  have hray := hHw ▸ hH''.isFlatRay (l := a₀ + l + 3) (by linarith [hH.one_le, hH.add_le, hl.1.2])
    (by linarith [hH.add_le, hl.1.2]) (by linarith [hH''.tubeLength_eq])
  set ξ := fun j => (N.guide j fun _ => x' j).curve with hξ'
  have hξ (j s t) : (ξ j (s, t)).im = 0 ∧ ξ j (s, t) = ξ j (0, t) := by
    simp [hξ', AlignedField.guide, edgeGuide, edgeCurve]
  obtain ⟨n₀, s, i₀, hn₀, hx₀, hlab, hs1, hs2, hs3, hs4⟩ := hGu.exists_isLabelSection hD hvi
    (hA.isClosed i) hAm hAs hFA hμ hε hd0 hB' (fun j r => ((hA.isCollar j).mem_iff r (by
      simpa using hA.pos)).2 (ofReal_im r)) (hFH i) hx one_pos hξ hH.one_le
    (by linarith [hH.add_le, hH.lt, hH.nine_le]) hk₀ hm₁ hlr (fun q hq =>
      hH.eq_zero_of_field hH'' (by rw [hHw]; norm_num) ⟨hq.1, by linarith [hq.2, hH.nine_le]⟩)
    hu hu0 hux hfit hFN k
  have hGc := hGu.isMovingCurve_const hD (hA.isClosed i) hFA hx one_pos hμ hε2 hd0 hB'
  -- the still set leaves the pages near the basepoint
  have hct : ball (0 : ℂ) 1 ⊆ c.target := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall one_le_two)).trans hD.closedBall_subset
  have hcb : c.symm '' ball 0 1 ⊆ c.symm '' closedBall 0 1 := image_mono ball_subset_closedBall
  have h12 : c.symm '' closedBall 0 1 ⊆ c.symm '' closedBall 0 2 :=
    image_mono (closedBall_subset_closedBall one_le_two)
  have hpU (j : Fin g ⊕ Fin g) (z : ℂ) (hz : |z.im| < δ i) : P j z ∉ c.symm '' ball 0 1 := fun h =>
    hA.notMem j z (hz.trans_le hδ.2) (hcb h)
  have hsurf := hGu.exists_hasSurface_plane hμ hd0 hB' hH.one_le hη₁
    ((div_le_iff₀' hη₁).1 hl.2) hk₀ hm₀ (by linarith [hH.add_le, hH.lt, hH.nine_le]) hlr hray
    (δ' := δ₁) (fun r => ?_)
    (contMDiff_direction N.isFrame u hu hu0) hfit.dotProduct_self hn₀ hx₀ hD hw hδ.1 hε hμε.2
    (fun j x hx => hflat N hN j hx) hFN hfit.eq_of_mem_short hs1 hs2
    (fun j p hp hp' => (hs3 j p ⟨hp.1, by linarith [hp.2, hH.add_le, hH.lt, hH.nine_le]⟩ hp').mono
      fun y hy _ => hy.2) hs4 hGc (hA.isClosed i)
    (fun y hy => by simpa only [hF.winding_eq i] using hAt y hy)
    (c.symm.isOpen_image_of_subset_source isOpen_ball hct)
    (fun p hp h => (hD.nodup_points hx).2 p hp (h12 (hcb h))) hpU (p₀ := c.symm (1 / 2))
    (mem_image_of_mem _ (by norm_num)) (fun h => ?_) fun j h => ?_
  rotate_left
  · rw [hH''.speed_eq]
    exact (hHs r).trans (mul_le_mul_of_nonneg_left (hH''.rate_le r) (by positivity))
  · have h1 := c.symm.injOn (hct (by norm_num)) (hct (by norm_num)) h
    norm_num at h1
  · have h1 := h12 (mem_image_of_mem c.symm (show (1 / 2 : ℂ) ∈ closedBall 0 1 by norm_num))
    obtain j | j := j
    exacts [disjoint_left.1 (hD.disjoint_lower j) h h1, disjoint_left.1 (hD.disjoint_upper j) h h1]
  obtain ⟨ρ, hρ, hρF, V', v, r, St, χ, hfill, hSt, hfield, hvac, hchart, hrc, hspin, hbox,
    ⟨W, hWo, hSW, hWs, hWF, hWt⟩, -, hZρ, hout, hslow, hcut, hχ1, hσ⟩ := hsurf
  obtain ⟨a', σ, ⟨R, hrate⟩, hGV, hsurf'⟩ := hσ σ₀ hσ₀
  have hsurf := hsurf'
  have hZ := AlignedField.surface_eq_prod (N := N) (x := x) (ξ := ξ) fun j s t _ => (hξ j s t).2
  have hAt' : ∀ y ∈ A i, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
      (F i).winding y = exp (2 * π / T * (t * I)) := fun y hy => by
    simpa only [hF.winding_eq i] using hAt y hy
  have hB0 : H'.radius 0 < B := by
    linarith [H'.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  have hχ0 (j) (y) (hy : y ∉ A i) : χ j y = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hy (N.handle_subset j (hchart j (image_mono subset_closure (hcut.tsupport_subset j h))))
  have hχ (j) : (∀ y ∉ A i, χ j y = 0) ∧ ∀ r ∈ Icc 0 (a₀ + l / 2 + 3 / 2 + (l / 4 - 1 / 4)),
      ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1 :=
    ⟨hχ0 j, fun r hr => hχ1 j r ⟨hr.1, by linarith [hr.2]⟩⟩
  have hGu' := hGu.mono hμ hK' hℓ₁.2 hμK
  have hξ0 (j : Fin g ⊕ Fin g) (s t : ℝ) (ht : t ∈ Ioc (-ℓ₁) 0) : ξ j (s, t) = x' j :=
    N.curve_guide hμ j _ s (ht.2.trans (by linarith))
  rw [← hZ] at hsurf
  have hinv := (hplane hH'' (hα.trans hα') hμ hμt.2 hμε.2 hη.1 hB hFp
    (fun j x hx => (hflat N hN j hx).1) hFN hGu' hξ0 (AlignedField.isClosed_surface hGc) hfill hWo
    hSW hWs hχ (fun t ht => ⟨fun y hy => ⟨fun h => disjoint_left.1 (hWt t (Ioo_subset_Icc_self ht))
      (.inl h) hy, (F i).notMem_of_mem_slice (by linarith) hAt' ht hy⟩,
        fun p hp => hGu.notMem_slice hμ hε2 hB0 hAt' (by linarith) ht hp,
          (hout t ht).mono fun y hy => ⟨hy.1, hy.2.2⟩⟩) hsurf).mono hK₃
  have hcubic (j) : (St.chart j).IsCubic := (hrc j).isCubic (zeroSign_eq j) hμ
    (by linarith [hH.one_le, hl.1.2]) (by norm_num) H'.isRayProfile.eventually_eq
  set Z : Set M := {y | (0, y) ∈ N.surface (fun _ => x) ξ} with hZ'
  have hZc : IsClosed Z := (AlignedField.isClosed_surface hGc).preimage (Continuous.prodMk_right 0)
  let T' (_ : Unit) : LinearTube N.frame := ((F i).short.congr hFN).shrink hρ hρF
  have hend (m : ℕ) (s' : M → ℍ[ℝ]) (h : St.HasSurface (fun _ => v) (fun _ => r) T' (fun _ => m)
      (fun _ => m) (fun _ => m) (fun _ => (F i).short.rotation 0) V' (univ ×ˢ Z) (fun _ _ _ => 0)
      (fun _ _ _ => 0) fun _ => s') : St.IsInvertibleWith χ (fun _ => v) T' (fun _ => m)
        (fun _ => m) (fun _ => m) (fun _ => s') ![] ![] K₄ := by
    rw [← hZ] at h
    exact (hlines hH'' (hα₁.trans hα') hμ hμt₁.2 hμε.2 hη.1 hB hFp
      (fun j x hx => (hflat N hN j hx).1) hFN hGu' hξ0 (fun _ => hfill) hWo hSW (fun i => i.elim0)
      hWs hχ h).mono hK₂
  have hends (τ : ℤˣ) (v' : M → Fin 3 → ℝ) (s' : M → ℍ[ℝ]) (hvs : ∀ y,
      Tendsto (fun _ : ℝ => v y) atTop (𝓝 (v' y)) ∧
        Tendsto (fun t => σ ((τ : ℤ) * t) y) atTop (𝓝 (s' y))) :
      let k' : Unit → ℕ := if τ = 1 then fun _ => k + 1 else fun _ => k
      St.IsInvertibleWith χ (fun _ => v') T' k' k' k' (fun _ => s') ![] ![] K₄ := by
    obtain rfl : v = v' := funext fun y => tendsto_nhds_unique tendsto_const_nhds (hvs y).1
    have h1 := hsurf'.limit_plane (by linarith) (contMDiff_direction N.isFrame u hu hu0)
      hfit.dotProduct_self hZc hZρ τ fun y => (hvs y).2
    obtain rfl | rfl := Int.units_eq_one_or τ
    exacts [hend _ _ h1, hend _ _ h1]
  have hR0 : a₀ + l + 3 / 2 ≤ H'.radius 0 := by
    linarith [H'.tubeLength_le_core, H'.le_radius 0 le_rfl]
  have hB1 : H'.radius 1 < B := by
    linarith [H'.strictMono_radius.monotone (show (1 : ℝ) ≤ d + 1 by linarith)]
  have hxc (q : S) (hq : q ∈ points x) : q ∉ c.symm '' closedBall 0 1 := fun h =>
    (hD.nodup_points hx).2 q hq (h12 h)
  -- the clocks live on the pages outside the plug
  have hOp (p : ℝ × M) (hp : p ∈ O) : p.2 ∉ A i ∧ p.2 ∉ W ∧ (F i).winding p.2 ≠ 0 := by
    obtain ⟨z, hz, h1⟩ := hOi.exists_winding_eq (by linarith) hp
    have h2 : p.2 ∈ (F i).slice z.im := PlugField.mem_slice_of_mem_plane (p := (0, p.2))
      (PlugField.mem_plane_iff.2 (by simpa using h1))
    exact ⟨(F i).notMem_of_mem_slice (by linarith) hAt' hz h2, fun h => disjoint_left.1
      (hWt _ (Ioo_subset_Icc_self hz)) (.inl h) h2, h1 ▸ exp_ne_zero _⟩
  have hb (j) : (tsupport (b₀ j)).Nonempty := by
    by_contra! h1
    refine hind.ne_zero j (integral_eq_zero_of_ae (.of_forall fun z => ?_))
    simp [clockDensity, image_eq_zero_of_notMem_tsupport (h1 ▸ notMem_empty _)]
  have hrigid := hOi.isRigidSurface hT hD.irrational hσ₀ (b₀ := b₀)
    (η := fun j => gradientForm N.frame (f j) f₀) hFN (contMDiff_direction N.isFrame u hu hu0)
    hfit.dotProduct_self hZc hZρ (fun t ht => ⟨?_, (hout t ht).mono fun y hy => ⟨hy.1, hy.2.2⟩⟩)
    hcubic (by exact_mod_cast hk.le) (fun j => ⟨?_, ?_⟩) hsurf' ⟨_, hinv⟩
    (fun m s' h => ⟨_, hend m s' h⟩) fun y hy A₁ hA₁ hA₁N => ?_
  rotate_left
  · simp only [disjoint_union_left]
    have h1 := disjoint_union_left.1 (hWt t (Ioo_subset_Icc_self ht))
    exact ⟨⟨disjoint_left.2 fun y hy =>
      hGu.notMem_slice hμ hε2 hB0 hAt' (by linarith) ht (p := (0, y)) hy,
        h1.1.mono_left (hsurf.subset_interior.trans (interior_subset.trans hSW))⟩, h1.2⟩
  · exact hb j
  · exact (prod_mono_right (tsupport_gradientForm_subset _ _ _)).trans (hf j).2.2.2.1
  · have h0 (y : M) (hy : y ∈ St.domain) (h0 : St.field y = 0) : ∃ j, N.handle j 0 = y := by
      obtain ⟨j, -, h1⟩ := St.exists_eq_of_field_eq_zero hcubic hfit.dotProduct_self hy h0
      refine ⟨j, h1 ▸ ?_⟩
      rw [(hrc j).toFun_eq]
      congr 1
      ext k
      fin_cases k <;> simp [spacePoint]
    obtain ⟨A', hA'N, hA', h1⟩ := hGu.exists_isPreconnected_still (by linarith) one_pos hμ hε2 hd0
      hB1 hFp continuousOn_const (finite_empty.subset fun _ h => hxc _ h.2 ⟨0, by simp, rfl⟩)
      ⟨0, fun _ _ _ => hxc⟩ (by norm_num : (0 : ℝ) < 1 / 8) hrc hR0 (fun p hp hpV => by
        obtain ⟨j, r, hr, h⟩ := hWs p hp (hSW (interior_subset (hsurf.subset_interior hpV)))
        exact ⟨j, r, ⟨hr.1, hr.2.trans_lt (by linarith [hl.1.2])⟩, h⟩) h0 hFN hρ hρF hy A₁ hA₁ hA₁N
    refine ⟨A', hA'N, hA', fun p hp hpA => ?_⟩
    rw [← hZ] at hp ⊢
    refine h1 p (hp.elim And.left fun ⟨j, t, ht, h2, h3⟩ =>
      .inr ⟨j, zeroSign j * t / μ, ?_, ?_⟩) hpA
    · rw [(hrc j).length_eq] at h2
      rw [(hrc j).region_eq] at ht
      exact ⟨le_of_not_ge fun h => (H'.isRayProfile.length_nonpos h).not_gt h2,
        ((div_lt_iff₀' hμ).2 ht.1.2).le.trans hR0⟩
    · rw [← h3, (hrc j).toFun_eq]
      simp
  have hWs' (p) (hp : p ∈ N.surfaceWith (fun _ => x) ξ (some σ₀)) (hpW : p.2 ∈ W) :=
    hWs p (hp.resolve_right fun hp => disjoint_left.1 (hWt _ (Ioo_subset_Icc_self hσ₀)) (.inl hpW)
      (PlugField.mem_slice_of_mem_plane hp)) hpW
  refine ⟨{
    field := fun _ => G
    edge := fun j _ => x' j
    curve := ξ
    guide := _
    unit := fun _ => v
    length := fun _ => r
    ends := V'
    static := s
    still := St
    cutoff := χ
    radius := ρ
    sheet := a'
    σ := σ
    weight := b₀
    test := fun j => gradientForm N.frame (f j) f₀
    bound := K₄
    im_mem := fun ζ hζ => Option.mem_some_iff.1 hζ ▸ hσ₀
    isMovingField := hGm
    isGuided := hGu
    norm_deriv_le := fun t y => ?_
    isEdge := hedge
    curve_eq := fun _ => rfl
    guide_eq := fun _ => rfl
    exists_isStill := ⟨fun _ => x', Fin.forall_fin_two.2
      ⟨⟨hG, fun _ => tendsto_const_nhds⟩, hG, fun _ => tendsto_const_nhds⟩⟩
    isMovingCurve := hGc
    isFilled := fun _ => hfill
    isLabelSection := hlab
    still_field_eq := hSt
    field_eq := fun _ => hfield
    vacuum_eq := hvac
    chart_subset := hchart
    exists_isRayChart := ⟨_, ⟨by linarith [hH.one_le, hl.1.2], by
      linarith [H'.tubeLength_le_core, H'.le_radius 0 le_rfl]⟩, hrc⟩
    exists_isOpen := ⟨W, hWo, hSW, fun p hp hpW => ?_⟩
    page_notMem := fun q hq hq2 hqc h => hqc (hcb (hWF q hq hq2 (hSW h)))
    isSlow := hslow
    areCutoffs := hcut
    radius_pos := hρ
    radius_le := hρF
    frame_eq := hFN
    hasSurface := hsurf
    exists_isNonresonant := ⟨R, (F i).isNonresonant (by linarith [hD.lt]) hk hrate⟩
    isInvertibleWith := hinv
    isInvertibleWith_end := hends
    contDiff_weight := fun j => (hf j).1
    hasCompactSupport_weight := fun j => (hf j).2.1
    contMDiff_test := fun j => contMDiff_gradientForm (hf j).2.2.1 hf₀ N.isFrame
    notMem_tsupport := fun j y hy => ?_
    clockField_ne_zero := fun j => ?_ }, rfl, rfl, rfl, rfl, ?_, hinv, hends, hrc, hspin, hbox,
      fun j p hp hp' => ?_,
      ⟨W, hWo, hSW, hWs', fun q hq hq2 hc h => hc.resolve_left (Option.some_ne_none _)
        (hcb (hWF q hq hq2 h))⟩, fun j r hr => hχ1 j r ⟨hr.1, by linarith [hr.2]⟩,
      fun j t r hr => N.curve_guide hμ j (fun _ => x' j) t (hr.2.trans (by linarith))⟩
  · rw [deriv_const, norm_zero]
    exact mul_nonneg (mul_nonneg (hKH ▸ le_max_left _ _) hμ.le) (Real.exp_pos _).le
  · obtain ⟨j, q, hq, h⟩ := hWs' p hp hpW
    obtain ⟨t, h1, h2, h3⟩ := (hrc j).exists_toFun_eq (zeroSign_eq j) hμ (by norm_num)
      ⟨hq.1, hq.2.trans_lt (by linarith [hl.1.2])⟩
    have h4 := H'.isRayProfile.length_nonpos (neg_nonpos.2 hq.1)
    rw [H'.isRayProfile.odd] at h4
    exact ⟨j, t, h1, h2 ▸ neg_nonpos.1 h4, h3.trans h⟩
  · obtain ⟨t, ht⟩ := hb j
    obtain ⟨h1, h2, h3⟩ :=
      hOp (t, y) ((hf j).2.2.2.1 ⟨ht, tsupport_gradientForm_subset _ _ _ hy⟩)
    exact ⟨fun h => h.elim h1 fun h => h2 (hSW h), fun t h =>
      h3 (((F i).winding_eq_zero_iff y).2 ⟨t, h.symm⟩)⟩
  · obtain ⟨z, hz⟩ : ∃ z, clockDensity ((F i).planeMap σ₀) (b₀ j) (f j) f₀ z ≠ 0 := by
      by_contra! h1
      exact hind.ne_zero j (integral_eq_zero_of_ae (.of_forall fun z => hpm ▸ h1 z))
    exact clockField_ne_zero (F i) hT hσ₀ (contMDiff_direction N.isFrame u hu hu0)
      hfit.dotProduct_self (hf j).2.2.1 hf₀
      (fun p hp => N.frame_eq p.2 (hOp p ((hf j).2.2.2.1 hp)).1) hz
  · rw [← hZ] at hrigid
    exact hrigid
  · filter_upwards [hGV j p hp hp', hs3 j p hp hp'] with y hy hsy
    obtain ⟨h1, h2⟩ := AlignedField.eq_smul_axisSection (N := N) hμ (n := direction N.isFrame u)
      (j := j) (s := s y) (by rw [hsy.2, hy.1, hsy.1])
    exact ⟨fun _ => hy.1, fun h t => (hy.2 h t).trans h1, (hvac y).trans (h2 _)⟩

end SeibergWitten.HeegaardPlug
