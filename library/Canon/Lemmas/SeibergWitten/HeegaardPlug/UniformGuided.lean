/-
The surfaces of guided fields have bounds that are fixed before the height of the barriers.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscRigid
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsGuided
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedRigid
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LongRay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ProvidedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedVariant
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetRate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallHandles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformSurface

/-!
# Uniform surfaces of guided fields

Let a moving field follow a regular holomorphic disc of a Heegaard diagram. The surface of the disc
is rigid, with clocks. The bounds of the linearised equation along the surface and at its ends, and
the set where nothing moves, do not depend on the height of the barriers on the handles.

## Main result

* `SeibergWitten.HeegaardPlug.exists_uniformSurface_of_isGuided`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer
open Manifold Metric Set
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The surface of a regular disc that a moving field follows**, for all fine fields. Its bounds
do not depend on the height of the barriers. -/
theorem exists_uniformSurface_of_isGuided (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    {H₁ H₂ : Set M} (hFH : ∀ n, (F n).HasClasses H₁ H₂) {E : ℝ}
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField E 0)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : SymmetricProductSpace S g} {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {n : ℕ} (D : RegularDisc p a b (c.symm 0) x y f n)
    (Dx : RegularDisc p a b (c.symm 0) x x (.const _ x) 0)
    (Dy : RegularDisc p a b (c.symm 0) y y (.const _ y) 0)
    {C' : Fin n → StripClock (fun ζ => stripForm f (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)}
    (hC' : D.AreClocks C') {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) {C₀ : ℕ → ℝ}
    {e : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} (he : ∀ j, IsEdge (zeroSign j) κ ℓ C₀ (ν j) (e j))
    (hex : ∀ j s, ∀ r ∈ Ico 0 ℓ,
      P j (e j (s, r)) ∈ points (stripForm f (1 / 2 + zeroSign j * (1 / 2 - r), s)))
    {x' y' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x)
    (hy' : ∀ j, P j (y' j) ∈ points y) {δ₁ η₁ : ℝ} (hδ₁ : 0 < δ₁) (hη₁ : 0 < η₁)
    (C : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) {m : ℕ}
    (hmn : {ζ ∈ verticalStrip 0 1 | c.symm 0 ∈ points (stripForm f (ζ.re, ζ.im))}.ncard = m) :
    let q (ζ : ℂ) := stripForm f (ζ.re, ζ.im)
    HoldsWithScale F w A P ν ε δ fun {i d H μ _} s η N =>
      ∀ {u : (x : M) → TangentSpace (𝓡 3) x}
        (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
        (hu0 : ∀ x, u x ≠ 0), N.IsFitting (direction N.isFrame u) →
        (∀ t, SymmetricProductSpace.mk t = x → IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i)
          (fun i => ι ∘ b i) (ι (c.symm 0)) (ι ∘ t)
            (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0))) →
        ∀ G₁ G₂, N.IsStill η x' G₁ → N.IsStill η y' G₂ → ∀ k : ℕ, (k + m : ℕ) < T →
        ∀ (G : ℝ → ExactField o) (e' : Fin g ⊕ Fin g → ℝ × ℝ → ℂ),
        let ξ j := (N.guide j (e' j)).curve
        IsMovingField G (A i) G₁ G₂ → N.IsGuided (K d H.stretch H.radius) κ ℓ η q G ξ
          (fun j => curlField (N.edgeForm η j (e' j))) →
        IsMovingCurve G N.offAxes (N.surface q ξ) →
        (∀ j s, ∀ t ∈ Ioc (-ℓ) 0, ξ j (s, t) =
          e j (s / (1 - 2 * ε i + 2 * μ), (μ - t) / (1 - 2 * ε i + 2 * μ))) →
        (∀ s x, ‖deriv (fun s => formField N.frame (G s).form x) s‖ ≤
          K d H.stretch H.radius * μ * Real.exp (-κ * |s|)) →
        (∀ j, IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (e' j) ∧
          Tendsto (fun s => e' j (s, 0)) atBot (𝓝 (x' j : ℂ)) ∧
          Tendsto (fun s => e' j (s, 0)) atTop (𝓝 (y' j : ℂ))) →
        ∃ R : N.RigidSurface (K d H.stretch H.radius) κ ℓ C η q u G₁ G₂ x k (k + m) n δ₁ η₁,
          R.field = G ∧ R.edge = e' ∧ (∀ z, G₁.field z ≠ 0 → (R.static z = 0 ↔
            (0, z) ∈ N.surface (fun _ => x) (fun j p => (N.guide j fun _ => x' j).curve (0, p.2)) ∨
              k ≠ 0 ∧ ∃ t, z = (F i).short (t, 0))) ∧
          R.HasClocks C' ∧ R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube)
            (fun _ => k) (fun _ => k) (fun _ => k + m) (fun _ => (F i).short.rotation 0) R.ends
            (N.surface q R.curve) R.σ R.weight R.test ∧ R.IsUniform s e := by
  intro q
  have hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) := by
    rw [← D.isWhitneyDisk.1 ⟨-I, by simp⟩ rfl]
    exact ⟨D.isWhitneyDisk.2.2.1 _ (by simp) (by simp), D.isWhitneyDisk.2.2.2 _ (by simp) (by simp)⟩
  obtain ⟨l₀, hinv⟩ := exists_isInvertible_disc M S g p
  have hP (j) : IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j) :=
    ⟨hA.isCollar j, hA.isSqueeze j⟩
  obtain ⟨d₂, hstill⟩ := exists_isStill (o := o) (ι := ι) (L := L) hD hx hw hA.pos hP hx' hκ hℓ
  have hP' (j) : IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ₀ → P j z ∉ c.symm '' closedBall 0 1 :=
    ⟨hA.isCollar j, hA.isSqueeze j, hA.notMem j⟩
  obtain ⟨l₁, d₃, hend₁⟩ := exists_isInvertibleWith_const (o := o) (ι := ι) (L := L) hD Dx hw hκ hℓ
    hA.pos hP' hx'
  obtain ⟨l₂, d₄, hend₂⟩ := exists_isInvertibleWith_const (o := o) (ι := ι) (L := L) hD Dy hw hκ hℓ
    hA.pos hP' hy'
  have hm : {ζ ∈ verticalStrip 0 1 | c.symm 0 ∈ points (q ζ)}.Finite := by
    obtain ⟨Z, hZ, -, h1⟩ := exists_finite_forall_nodup hD.isCurveFamily_lower
      hD.isCurveFamily_upper D.isWhitneyDisk D.isHolomorphicDisk (z := c.symm 0) fun i hi => by
        have h1 : c.symm 0 ∈ c.symm '' closedBall 0 2 := mem_image_of_mem _ (by simp)
        exact hi.elim (fun h => disjoint_left.1 (hD.disjoint_lower i) h h1)
          fun h => disjoint_left.1 (hD.disjoint_upper i) h h1
    refine (hZ.preimage (f := fun ζ : ℂ => (ζ.re, ζ.im)) fun ζ _ ξ _ h => Complex.ext
      (congrArg Prod.fst h) (congrArg Prod.snd h)).subset fun ζ hζ => ?_
    exact not_not.1 fun h => (h1 ζ hζ.1 h).2 hζ.2
  refine .of_isFlat ⟨max (max (4 * max l₀ (max l₁ l₂) + 1) 37) (16 / η₁),
    max (max d₂ (max d₃ d₄)) 3, δ₁ / 40, by positivity, fun l d H a₀ a₁ b₁ hl hd hH hHw hHs => ?_⟩
  simp only [max_le_iff] at hl hd
  obtain ⟨K₁, hK₁⟩ := hstill d hd.1.1 H
  have hR := hH.later (a₀' := a₀ + l / 2 + 3 / 2) (l' := l / 4 - 1 / 4) (by linarith [hl.1.2])
    (by linarith [hl.1.2]) (by linarith [hl.1.2]) (by linarith [hH.add_le])
  filter_upwards [hv, hA.eventually_isProductAt, hA.eventually_le,
    hA.eventually_disjoint_middle hF hD.lt, hA.eventually_time 1 one_pos,
    hA.tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with i hvi hFA hδi hAm
      hAt hεi
  have hε : ε i ∈ Ioo 0 (1 / 4) := ⟨hA.pos_left i, hεi⟩
  have hδ : δ i ∈ Ioc 0 δ₀ := ⟨hA.pos_right i, hδi⟩
  rw [← hF.page_eq i, ← hF.height_eq i] at hFA
  have hFp (q) (hq : q ∈ (F i).page.source) (hq2 : q.2 ∈ Ioo (1 + ε i) (2 - ε i)) :=
    (hFA q hq hq2).1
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
  have hF1 (q) (hq : q ∈ (F i).page.source) (hq2 : q.2 ∈ Ioo (1 + ε i) (2 - ε i)) :=
    And.intro (hFA q hq hq2).2 ((F i).dotProduct_self _ fun h =>
      hFp q hq hq2 (interior_subset (hA.handles_subset i h)))
  have hl₀ := le_max_left l₀ (max l₁ l₂)
  have hl₁₂ := max_le_iff.1 (le_max_right l₀ (max l₁ l₂))
  obtain ⟨K₃, t, ht, hinv⟩ := hinv hD D hC' hw hκ hℓ hP'
    he hex ⟨hε.1, hε.2.le⟩ hδ hF1 hsi' (by linarith [hd.2]) hR (by linarith [hl.1.1])
    (K d H.stretch H.radius)
  obtain ⟨K₄, t₁, ht₁, hend₁⟩ :=
    hend₁ hd.1.2.1 hR (by linarith [hl.1.1]) ⟨hε.1, hε.2.le⟩ hδ hF1 hsi'
  obtain ⟨K₅, t₂, ht₂, hend₂⟩ :=
    hend₂ hd.1.2.2 hR (by linarith [hl.1.1]) ⟨hε.1, hε.2.le⟩ hδ hF1 hsi'
  filter_upwards [eventually_ge_atTop K₃, eventually_ge_atTop K₄, eventually_ge_atTop K₅] with K₂
    hK₂ hK₄ hK₅
  filter_upwards [eventually_ge_atTop t⁻¹, eventually_ge_atTop t₁⁻¹, eventually_ge_atTop t₂⁻¹] with
    α hα hα₁ hα₂ H' hH'' hα'
  filter_upwards [eventually_ge_atTop (H.radius (d + 1) + 1)] with B hB
  obtain ⟨η₃, hη₃, hs⟩ := hK₁ H' hH''.stretch_eq hH''.radius_eq (thin i) (F i) (A i) (ε i) (δ i) B
    hδ hB
  obtain ⟨η₄, hη₄, hend₁⟩ := hend₁ hH'' (hα₁.trans hα') hB hFp
  obtain ⟨η₅, hη₅, hend₂⟩ := hend₂ hH'' (hα₂.trans hα') hB hFp
  have h00 (j) : (0 : ℂ × ℝ) ∈ (Sum.elim (F 0).lower (F 0).upper j).source := by
    obtain j | j := j
    · simp [((F 0).isFlatZero_lower j).source_eq]
    · simp [((F 0).isFlatZero_upper j).source_eq]
  have hO (k : Fin g) := AlignedField.eventually_winding (F := F i) hD (half_pos hε.1) k
  have hflat := AlignedField.eventually_target_subset (F := F i) (A := A i) (H := H') (P := P)
    (ν := ν) (ε := ε i) (δ := δ i) (B := B) (F 0).scale_pos
    (f := Sum.elim (F 0).lower (F 0).upper) h00 fun k => ⟨hO k _ (.inl rfl), hO k _ (.inr rfl)⟩
  filter_upwards [Ioc_mem_nhdsGT hη₃, Ioc_mem_nhdsGT hη₄, Ioc_mem_nhdsGT hη₅] with η hη hη₄ hη₅
  filter_upwards [hs η hη, hend₁ η hη₄, hend₂ η hη₅, Ioc_mem_nhdsGT ht,
    Ioc_mem_nhdsGT (mul_pos ht hη.1), Ioc_mem_nhdsGT hε.1, Ioo_mem_nhdsGT hℓ, hflat,
    eventually_ncard_narrowDisc (s := {s | c.symm 0 ∈ points s}) hm hε,
    eventually_all.2 fun j => eventually_exists_ball (C' j) hε] with μ hsμ hend₁ hend₂
      hμt hμη hμε hμℓ hflat hmμ hCμ N hN u hu hu0 hfit hux G₁ G₂ h₁ h₂ k hk G e' ξ
  rw [hH''.stretch_eq, hH''.radius_eq]
  intro hG hGu hGc hξe hG' he'
  have hlim {l : Filter ℝ} (hl : l = atBot ∨ l = atTop) {z' : Fin g ⊕ Fin g → ℝ}
      (hz' : ∀ j, Tendsto (fun s => e' j (s, 0)) l (𝓝 (z' j : ℂ))) (j) (t)
      (ht : t ∈ Ico 0 (N.delay j)) :
      Tendsto (fun s => ξ j (s, t)) l (𝓝 ((N.guide j fun _ => z' j).curve (0, t))) :=
    N.tendsto_guide hμt.1 (by linarith [hμℓ.2]) hκ hδ.1 hA.pos (hP j).2 (he' j).1 hl (hz' j) ht
  obtain ⟨ξ₁, V₁, hG₁, -, hξ₁⟩ := (hsμ N).2 G₁ h₁
  have hFN (y) (hy : y ∈ (F i).short.image (F i).short.radius) (k) :
      N.frame k y = (F i).frame k y := N.frame_eq y (disjoint_right.1 hAs hy) k
  have hB' : H'.radius (d + 1) + 1 ≤ B := by rwa [hH''.radius_eq]
  have hd0 : 0 ≤ d := by linarith [hd.2]
  have hk₀ (r) (hr : a₀ ≤ r) : H'.speed r = 1 := hH''.speed_eq ▸ hH.speed_eq r hr
  have hm₀ (r) (hr : r ≤ a₀ + l + 3) : H'.rate r = 1 := by
    rw [hH''.rate_eq r fun h => by linarith [h.1, hH.add_le, hl.1.2],
      hH.rate_eq_of_le r (by linarith [hH.add_le, hl.1.2, hH.lt])]
  have hm₁ (r) (hr : r ≤ b₁ + 3 * l / 4 + 1 / 4 + 1) : 0 < H'.rate r := one_pos.trans_le
    ((hH.rate_eq_of_le r (by linarith [hH.nine_le])).symm.trans_le (hH''.rate_le r))
  have hlr : b₁ + 3 * l / 4 + 1 / 4 + 2 ≤ H'.tubeLength := by
    linarith [hH''.tubeLength_eq, hH.add_le_tubeLength, hH.nine_le]
  have hl₁ : a₀ + l + 4 ≤ H'.tubeLength := by linarith [hH.add_le, hH.lt, hH.nine_le]
  have hray := hHw ▸ hH''.isFlatRay (l := a₀ + l + 3) (by linarith [hH.one_le, hH.add_le, hl.1.2])
    (by linarith [hH.add_le, hl.1.2]) (by linarith [hH''.tubeLength_eq])
  obtain ⟨n₀, s, i₀, hn₀, hx₀, hlab, hs1, hs2, hs3, hs4⟩ := hG₁.exists_isLabelSection hD hvi
    (hA.isClosed i) hAm hAs hFA hμt.1 hε hd0 hB' (fun j r => ((hA.isCollar j).mem_iff r (by
      simpa using hA.pos)).2 (ofReal_im r)) (hFH i) hx hℓ
    (fun j s t => ⟨(hξ₁ j s t).1, (hξ₁ j s t).2.trans (hξ₁ j 0 t).2.symm⟩) hH.one_le
    (by linarith [hH.add_le, hH.lt, hH.nine_le]) hk₀ hm₁ hlr (fun q hq =>
      hH.eq_zero_of_field hH'' (by rw [hHw]; norm_num) ⟨hq.1, by linarith [hq.2, hH.nine_le]⟩)
    hu hu0 hux hfit hFN k
  have hsurf := hG₁.exists_hasSurface hμt.1 hd0 hB' hH.one_le hη₁
    ((div_le_iff₀' hη₁).1 hl.2) hk₀ hm₀ (by linarith [hH.add_le, hH.lt, hH.nine_le]) hlr hray
    (δ' := δ₁) (fun r => ?_)
    (contMDiff_direction N.isFrame u hu hu0) hfit.dotProduct_self hn₀ hx₀ hD hw hδ.1 hε hμε.2
    (fun j x hx => hflat N hN j hx) hFN hfit.eq_of_mem_short hs1 hs2
    (fun j p hp hp' => (hs3 j p ⟨hp.1, by linarith [hp.2, hH.add_le, hH.lt, hH.nine_le]⟩ hp').mono
      fun y hy _ => hy.2) hs4 D.isWhitneyDisk
    D.isHolomorphicDisk D.hasExponentialEnds D.isCleanAt hFp hκ hℓ hGu hG hGc fun j t ht => ?_
  rotate_left
  · rw [hH''.speed_eq]
    exact (hHs r).trans (mul_le_mul_of_nonneg_left (hH''.rate_le r) (by positivity))
  · rw [(hξ₁ j 0 t).2]
    exact hlim (.inl rfl) (fun j => (he' j).2.1) j t ht
  simp only at hsurf
  rw [hmμ.trans hmn] at hsurf
  obtain ⟨ρ, hρ, hρF, V', v, r, a', σ, St, χ, hfill, hSt, hfield, hvac, hchart, hrc, hspin, hbox,
    hGV, -, ⟨W, hWo, hSW, hWs, hWF⟩, hSF, hslow, hcut, hχ1, ⟨R, hrate⟩, hsurf⟩ := hsurf
  have hbox' (j) (p : ℂ × ℝ) (hp : p.1.re ∈ Icc (-1 / 2) (b₁ + 3 * l / 4 + 1 / 4))
      (hp' : p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16) : ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)),
        let a := N.axisSection (direction N.isFrame u) j y
        (∀ t, (G t).field y = N.field y) ∧ (y ∉ V' → ∀ t, σ t y = (2 * μ) • a) ∧
          St.vacuum y = (√√(N.field y ⬝ᵥ N.field y) / ‖a‖) • a := by
    filter_upwards [hGV j p hp hp', hs3 j p hp hp'] with y hy hsy
    obtain ⟨h1, h2⟩ := AlignedField.eq_smul_axisSection (N := N) hμt.1
      (n := direction N.isFrame u) (j := j) (s := s y) (by rw [hsy.2, hy.1, hsy.1])
    exact ⟨hy.2.1, fun h t => (hy.2.2 h t).trans h1, (hvac y).trans (h2 _)⟩
  have hχ0 (j) (y) (hy : y ∉ A i) : χ j y = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hy (N.handle_subset j (hchart j (image_mono subset_closure (hcut.tsupport_subset j h))))
  obtain ⟨θ, hθ, hinv⟩ := hinv μ hμt
  have hinvertible := (hinv hH'' (hα.trans hα') hμη.2 hμε.2 hη.1 hB hFp
    (fun j x hx => (hflat N hN j hx).1) hFN hGu hξe hfill hWo hSW hWF hWs
    (fun j => ⟨hχ0 j, fun r hr => hχ1 j r ⟨hr.1, by linarith [hr.2]⟩⟩) hsurf).mono hK₂
  have hB1 : H'.radius 1 < B := by
    linarith [H'.strictMono_radius.monotone (show (1 : ℝ) ≤ d + 1 by linarith)]
  have hε2 : ε i ∈ Ioo 0 (1 / 2) := ⟨hε.1, by linarith [hε.2]⟩
  have hends (τ : ℤˣ) (v' : M → Fin 3 → ℝ) (s' : M → ℍ[ℝ])
      (hvs : ∀ y, Tendsto (fun t => v ((τ : ℤ) * t) y) atTop (𝓝 (v' y)) ∧
        Tendsto (fun t => σ ((τ : ℤ) * t) y) atTop (𝓝 (s' y))) :
      let k' : Unit → ℕ := if τ = 1 then fun _ => k + m else fun _ => k
      St.IsInvertibleWith χ (fun _ => v') (fun _ : Unit => ((F i).short.congr hFN).shrink hρ hρF)
        k' k' k' (fun _ => s') ![] ![] K₂ := by
    have hχ' (j) : (∀ y ∉ A i, χ j y = 0) ∧ ∀ r ∈ Icc 0 (a₀ + l / 2 + 3 / 2 + (l / 4 - 1 / 4)),
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1 :=
      ⟨hχ0 j, fun r hr => hχ1 j r ⟨hr.1, by linarith [hr.2]⟩⟩
    have hend {z : SymmetricProductSpace S g} {z' : Fin g ⊕ Fin g → ℝ} {G' : ExactField o}
        (hτ : τ = 1 ∧ z = y ∨ τ = -1 ∧ z = x) (hz : ∀ j, ∀ t ∈ Ico 0 (N.delay j),
          Tendsto (fun s => ξ j ((τ : ℤ) * s, t)) atTop
            (𝓝 ((N.guide j fun _ => z' j).curve (0, t))))
        (hG' : ∀ y, Tendsto (fun t => (G ((τ : ℤ) * t)).field y) atTop (𝓝 (G'.field y))) :=
      And.intro (hGu.exists_hasSurface_end hD hκ hℓ hμt.1 hd0 hε2 hB1 (hA.isClosed i) hFp
        D.isWhitneyDisk D.hasExponentialEnds τ hτ
        (ξ' := fun j p => (N.guide j fun _ => z' j).curve (0, p.2)) (fun j _ => hz j)
        (contMDiff_direction N.isFrame u hu hu0) hfit.dotProduct_self hfill hG' hsurf
        (fun y => (hvs y).1) fun y => (hvs y).2) fun p hp hpW =>
          hGu.exists_handle_eq_end hD hκ hℓ hμt.1 hd0 hε2 hB1 (hA.isClosed i) hFp
            D.isWhitneyDisk D.hasExponentialEnds τ hτ
            (ξ' := fun j p => (N.guide j fun _ => z' j).curve (0, p.2)) (fun j _ => hz j) hWo
            (by linarith [H'.tubeLength_le_core, H'.le_radius 0 le_rfl,
              H'.strictMono_radius zero_lt_one, hl.1.2]) hWs (p := p) hp hpW
    rcases Int.units_eq_one_or τ with rfl | rfl
    · obtain ⟨⟨h', h3, h4⟩, h5⟩ := hend (.inl ⟨rfl, rfl⟩)
        (by simpa using hlim (.inr rfl) fun j => (he' j).2.2)
        (G' := G₂) (fun y => by simpa using (hG.isSteady.2 y).2)
      exact (hend₂ (fun j x hx => (hflat N hN j hx).1) hFN h₂ h3 hWo hSW hWF h5 hχ' h4).mono hK₅
    · obtain ⟨⟨h', h3, h4⟩, h5⟩ := hend (.inr ⟨rfl, rfl⟩)
        (fun j t ht => by simpa [Function.comp_def] using
          (hlim (.inl rfl) (fun j => (he' j).2.1) j t ht).comp tendsto_neg_atTop_atBot)
        (G' := G₁) fun y => by
          simpa [Function.comp_def] using (hG.isSteady.2 y).1.comp tendsto_neg_atTop_atBot
      exact (hend₁ (fun j x hx => (hflat N hN j hx).1) hFN h₁ h3 hWo hSW hWF h5 hχ' h4).mono hK₄
  obtain ⟨R, hR, hRG, hRe, hRs, hRC, hRK⟩ : ∃ R : N.RigidSurface (K d H.stretch H.radius) κ ℓ C η q
      u G₁ G₂ x k (k + m) n δ₁ η₁, R.still = St ∧ R.field = G ∧ R.edge = e' ∧ R.static = s ∧
        R.HasClocks C' ∧ R.IsUniform ⟨H, l, a₀, a₁, b₁, hH, K₂⟩ e := ⟨{
    field := G
    edge := e'
    curve := ξ
    guide := _
    unit := v
    length := r
    ends := V'
    static := s
    still := St
    cutoff := χ
    radius := ρ
    sheet := a'
    σ := σ
    weight := _
    test := fun j => (F i).pageField (θ j)
    bound := K₂
    im_mem := fun _ h => absurd h (Option.not_mem_none _)
    isMovingField := hG
    isGuided := hGu
    norm_deriv_le := hG'
    isEdge := fun j => (he' j).1
    curve_eq := fun _ => rfl
    guide_eq := fun _ => rfl
    exists_isStill := ⟨![x', y'], Fin.forall_fin_two.2
      ⟨⟨h₁, fun j => (he' j).2.1⟩, h₂, fun j => (he' j).2.2⟩⟩
    isMovingCurve := hGc
    isFilled := hfill
    isLabelSection := hlab
    still_field_eq := hSt
    field_eq := hfield
    vacuum_eq := hvac
    chart_subset := hchart
    exists_isRayChart := ⟨_, ⟨by linarith [hH.one_le, hl.1.2], by
      linarith [H'.tubeLength_le_core, H'.le_radius 0 le_rfl]⟩, hrc⟩
    exists_isOpen := ⟨W, hWo, hSW, fun p hp hpW => by
      obtain ⟨j, r, hr, h⟩ := hWs p hp hpW
      obtain ⟨t, h1, h2, h3⟩ := (hrc j).exists_toFun_eq (zeroSign_eq j) hμt.1 (by norm_num)
        ⟨hr.1, hr.2.trans_lt (by linarith [hl.1.2])⟩
      have h4 := H'.isRayProfile.length_nonpos (neg_nonpos.2 hr.1)
      rw [H'.isRayProfile.odd] at h4
      exact ⟨j, t, h1, h2 ▸ neg_nonpos.1 h4, h3.trans h⟩⟩
    page_notMem := fun x hx hx2 _ h => hWF x hx hx2 (hSW h)
    isSlow := hslow
    areCutoffs := hcut
    radius_pos := hρ
    radius_le := hρF
    frame_eq := hFN
    hasSurface := hsurf
    exists_isNonresonant := ⟨R, (F i).isNonresonant (by linarith [hD.lt]) hk hrate⟩
    isInvertibleWith := hinvertible
    isInvertibleWith_end := hends
    contDiff_weight := fun j => (hθ j).2.2.1
    hasCompactSupport_weight := fun j => (hθ j).2.2.2.1
    contMDiff_test := fun j => ((F i).contMDiff_indicator (θ j)).smul (F i).contMDiff
    notMem_tsupport := fun j y hy => by
      obtain ⟨x, hx, rfl⟩ := (F i).tsupport_indicator_subset _ (tsupport_smul_subset_left _ _ hy)
      have hx1 := (θ j).2.2.2 hx
      have hx2 := ((hθ j).2.1 hx).2
      have hxs : x ∈ (F i).page.source := PlugField.mem_page_source_of_mem_Ioo
        (fun h => hx1.1 ⟨0, mem_closedBall_self zero_le_one, h.symm⟩) hx1.2
      refine ⟨fun h => h.elim (hFp x hxs hx2) fun h => hWF x hxs hx2 (hSW h), fun t ht => ?_⟩
      have h0 := ((F i).winding_eq_zero_iff _).2 ⟨t, ht.symm⟩
      rw [(F i).winding_page x hxs] at h0
      exact exp_ne_zero _ h0
    clockField_ne_zero := fun j => (hθ j).2.2.2.2 N.isFrame fun x hx hx2 =>
      N.frame_eq _ (hFp x hx hx2) }, rfl, rfl, rfl, rfl, fun j => ⟨rfl, θ j, rfl, (hθ j).1⟩,
        hinvertible, hends, hrc, hspin, hbox, hbox',
        ⟨W, hWo, hSW, hWs, fun x hx hx2 _ => hWF x hx hx2⟩, hχ1, hξe⟩
  refine ⟨R, hRG, hRe, fun z hz => ?_, hRC, R.isRigidSurface hD hℓ hμt.1 hd0 hε2 hB1 hFA (hR ▸ hSF)
    (contMDiff_direction N.isFrame u hu hu0) hfit.dotProduct_self hfit.eq_of_mem_short
    D.isWhitneyDisk D.isHolomorphicDisk D.isCleanAt hm (congrArg (k + ·) (hmμ.trans hmn).symm)
    hk.le hRC hCμ, hRK⟩
  rw [hRs, (hs1 z hz).2.2, show ξ₁ = fun j p => (N.guide j fun _ => x' j).curve (0, p.2) from
    funext₂ fun j p => (hξ₁ j p.1 p.2).2]
  rfl

end SeibergWitten.HeegaardPlug
