/-
Still strips exist.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckWall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillPlanes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripAxis
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.ShiftedChart
import Canon.Lemmas.SeibergWitten.VortexSurface.StillWalls

/-!
# The strips of lines that do not move

The surface of a constant disc consists of strips between two handles. Nothing moves along them. On
the axes of the handles they are given by the functions that all discs have in common, so the places
of their barriers are those of all discs.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isStillStrip`: **the strips of lines that do not move**.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Set SymmetricProductSpace Topology
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The bound may grow. -/
theorem IsWalledStrip.mono {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {v : ℝ → Y → Fin 3 → ℝ} {K K' κ α r : ℝ} {p : ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {B : Set ℝ} {m c : ℂ → ℝ} {A A' C : ℂ → ℂ →L[ℝ] ℂ} {y₀ y₁ y₂ y₃ : ℝ}
    (h : IsWalledStrip he v K κ α r p F E B m c A A' C y₀ y₁ y₂ y₃) (hK : K ≤ K') (hr : 0 < r)
    (hκ : 0 ≤ κ) : IsWalledStrip he v K' κ α r p F E B m c A A' C y₀ y₁ y₂ y₃ := by
  obtain ⟨M, N, S, hM, hN, hS, hw, h1⟩ := h.isWallOperator.exists_factors
  have hKr : K / r ≤ K' / r := div_le_div_of_nonneg_right hK hr.le
  refine ⟨h.isSurfaceChart.mono h.isSurfaceChart.isOpen subset_rfl hK, ⟨h.isWallOperator.abs_sign,
    M, N, S, hM, hN, hS, { hw with
      volume_le := hw.volume_le.trans (ENNReal.ofReal_le_ofReal (by gcongr))
      layer := fun z hz hzB => ?_
      left := fun z hz hz0 a => (hw.left z hz hz0 a).trans (by gcongr)
      right := fun z hz hz1 a => (hw.right z hz hz1 a).trans (by gcongr) }, fun z hz => ?_⟩, h.left,
    h.right⟩
  · obtain ⟨h2, h3, h4, h5⟩ := hw.layer z hz hzB
    exact ⟨(neg_le_neg hKr).trans h2, h3.trans hKr, h4.trans (by gcongr), h5.trans (by gcongr)⟩
  · obtain ⟨h2, h3, h4, h5⟩ := h1 z hz
    exact ⟨h2, h3, h4.trans hK, h5⟩

end SeibergWitten.VortexSurface

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

/-- The points of the surface of a constant disc are on the still lines. -/
theorem AlignedField.mem_stillLines_of_mem_surface {F : PlugField o ι a b c thin T L} {A : Set M}
    {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ}
    {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} (hξ : ∀ j p, ξ j p = (N.guide j fun _ => x j).curve (0, p.2))
    {p : ℝ × M} (hp : p ∈ N.surface (fun _ => y) ξ) : p.2 ∈ N.stillLines y x := by
  obtain (⟨ζ, hζ, s, hs, hsc, rfl⟩ | ⟨j, t, ht, h⟩) | h := hp
  · refine .inl (.inl ⟨ζ.re + F.height s * I, by simpa using hζ, s, hs, hsc, ?_⟩)
    simp [discMap]
  · exact .inl (.inr ⟨j, t, ht, by rw [← h, hξ]⟩)
  · exact .inr h

/-- The place of a point on the ray of a handle. -/
private theorem axisPlace_eq {F : PlugField o ι a b c thin T L} {A : Set M} {H H' : Handle w d}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B a₀ a₁ b₁ r x : ℝ}
    (N : AlignedField F A H' P ν ε δ μ B) (hμ : μ ≠ 0) (hε : 1 - 2 * ε ≠ 0) {k : Fin g ⊕ Fin g}
    {Γ : EdgeAxis w d} (hΓ : Γ.IsCommon o ι a b c T L H a₀ a₁ b₁ k) (h : H.IsRaised H' a₁ b₁)
    {τ : Fin g ⊕ Fin g → ℝ} (hτ : Γ.point (τ k) = a₁) (hr : r ∈ Icc a₁ (H.tubeLength - 1 / 2))
    (hx : Γ.point ((N.delay k + (1 - 2 * ε) * x) / μ) = r) :
    N.axisPlace (fun k => τ k + (r - a₁)) k = x := by
  have h1 := (hΓ.ray h _ (hx.trans_le hr.2)).2.2.2 (τ k)
    (hΓ.strictMono.le_iff_le.1 (by rw [hτ, hx]; exact hr.1))
  rw [hτ, hx] at h1
  have h2 : τ k + (r - a₁) = (N.delay k + (1 - 2 * ε) * x) / μ := by linarith
  rw [AlignedField.axisPlace, h2]
  field_simp
  ring

/-- The wall of a line that does not move is the same at all times. -/
private theorem edgeMass_eq_of_re {c d μ D : ℝ} {ν : ℂ × ℝ → ℂ} {ξ f : ℝ → ℝ} {p p' : ℂ}
    (h : p.re = p'.re) : edgeMass c d μ D ν (fun q => ξ q.2) (fun q => (0, f q.2.2)) p =
      edgeMass c d μ D ν (fun q => ξ q.2) (fun q => (0, f q.2.2)) p' := by
  have h1 : fderiv ℝ (fun z : ℂ => f (-c * z.re)) p = fderiv ℝ (fun z : ℂ => f (-c * z.re)) p' := by
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z : ℂ => f (-c * z.re)) (x := p) (p' - p)
    rw [add_sub_cancel] at h1
    rw [← h1]
    simp [h]
  simp only [edgeMass, guideField, edgeTime, h]
  rw [h1]

/-- The wall and the frame along a line that does not move, at all times. -/
private theorem AlignedField.IsGuided.wall_still {F : PlugField o ι a b c thin T L} {A : Set M}
    {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
    {ε δ μ B K κ ℓ η c₁ x : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (hN : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ)
    (hd : 2 < d) {k : Fin g ⊕ Fin g} (hξ : ∀ p, ξ k p = (N.guide k fun _ => x).curve (0, p.2))
    {p p' : ℂ} (hp : p'.re = p.re) (hp' : 0 < (N.delay k + c₁ * p.re) / μ) {u : ℂ} {y : ℝ × M}
    {E : ℂ →L[ℝ] ℍ[ℝ]} {m c' : ℝ} (h : let q := edgeTime c₁ p'
      let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ := if x.2.2 ≤ 0 then (0, 1)
        else (√(turnSq (N.turn k x.2) (V k x)))⁻¹ • V k x
      y = (q.1, N.line k (ξ k q, q.2)) ∧
      m = edgeMass c₁ d μ (N.delay k) (N.turn k) (ξ k) V₁ p' ∧
      c' = -zeroSign k * edgeShear c₁ (N.turn k) (ξ k) p' ∧ ∀ b : ℂ,
        tangentVector N.frame y (E b) = ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line k) (ξ k q, q.2)
          (guideFrame (zeroSign k) (N.turn k) (ξ k) V₁ q (u * b), (0 : ℝ))) :
            ℝ × EuclideanSpace ℝ (Fin 3))) :
    let t : ℝ := -c₁ * p.re
    let ξ (t : ℝ) : ℝ := neckCurve d x ((N.delay k - t) / μ)
    let f (t : ℝ) : ℝ := neckDensity d x ((N.delay k - t) / μ)
    y.2 = N.line k (ξ t, t) ∧
      m = edgeMass c₁ d μ (N.delay k) (N.turn k) (fun q => ξ q.2) (fun q => (0, f q.2.2)) p ∧
      c' = -zeroSign k * edgeShear c₁ (N.turn k) (fun q => ξ q.2) p ∧ ∀ b : ℂ,
        tangentVector N.frame y (E b) = ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line k) ((ξ t : ℂ), t)
          (turnFrame (N.turn k (ξ t, t)) ((u * b).re / f t + (u * b).im * I), (0 : ℝ))) :
            ℝ × EuclideanSpace ℝ (Fin 3)) := by
  intro t ξ' f
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := hN.still_eq hμ hd hξ (z := p') (by rwa [hp])
  have e5 : (ξ k (edgeTime c₁ p'), (edgeTime c₁ p').2) = ((ξ' t : ℂ), t) := by
    refine Prod.ext (e1.trans ?_) ?_ <;> simp only [edgeTime, hp] <;> rfl
  refine ⟨(congrArg Prod.snd h1).trans (congrArg (N.line k) e5),
    h2.trans (e2.trans (edgeMass_eq_of_re (ξ := ξ') (f := f) hp)), h3.trans ?_,
    fun b => (h4 b).trans ?_⟩
  · rw [e3]
    simp only [edgeShear, edgeTime, hp, ξ']
  · rw [e4]
    simp only [hp]
    exact congrArg (fun q : ℂ × ℝ => ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line k) q
      (turnFrame (N.turn k (ξ' t, t)) ((u * b).re / f t + (u * b).im * I), (0 : ℝ))) :
        ℝ × EuclideanSpace ℝ (Fin 3))) e5

/-- The walls behind an edge that does not move are bounded on the lines. -/
private theorem exists_abs_edgeMass_le [T2Space M] {K κ ℓ δ a₀ : ℝ} (hw : 0 < w) (hd : 2 < d)
    (hK : 1 ≤ K) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hℓδ : ℓ ≤ δ) (H : Handle w d)
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {n : Fin g ⊕ Fin g}
    (hP : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P n) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P n) z)) (hν : IsSqueeze w δ (P n) (ν n))
    {y : SymmetricProductSpace S g} {x : ℝ} (hx : P n x ∈ points y) :
    ∃ C μ₁ : ℝ, 0 < C ∧ 0 < μ₁ ∧ ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
      {A : Set M} {H' : Handle w d} {ε μ η B : ℝ} {N : AlignedField F A H' P ν ε δ μ B}
      {G : ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
      {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {v : M → Fin 3 → ℝ}, 0 < μ → μ ≤ μ₁ → μ ≤ ε →
      ε ≤ 1 / 4 → H'.stretch = H.stretch → a₀ ≤ H'.radius 0 → H'.radius 0 < B →
      N.IsGuided K κ ℓ η (fun _ => y) (fun _ => G) ξ V →
      (∀ s : ℝ, ∀ t ∈ Ioc (-ℓ) 0, ξ n (s, t) = x) → (∀ y, v y ⬝ᵥ v y = 1) →
      (∀ p ∈ N.surface (fun _ => y) ξ, (∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) →
        ∀ᶠ q in 𝓝 p, ∃ k : ℝ, 0 < k ∧ G.field q.2 = k • v q.2) →
      let c₁ : ℝ := 1 - 2 * ε
      let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ := if x.2.2 ≤ 0 then (0, 1)
        else (√(turnSq (N.turn n x.2) (V n x)))⁻¹ • V n x
      ∀ {z : ℂ} {m c' : ℝ}, z.re ∈ Ioo (-N.delay n / c₁) 0 →
        m = edgeMass c₁ d μ (N.delay n) (N.turn n) (ξ n) V₁ z →
        c' = -zeroSign n * edgeShear c₁ (N.turn n) (ξ n) z → |m| ≤ C / μ ∧ |c'| ≤ C / μ := by
  have hδ : 0 < δ := hℓ.trans_le hℓδ
  obtain ⟨C, N₀, G₀, J₀, hC, -, -, -, μ₁, hμ₁, hedge⟩ := exists_edgeLine (o := o) (ι := ι)
    (a := a) (b := b) (c := c) (T := T) (L := L) (a₀ := a₀) hw (by linarith) hK hκ.le hℓ hℓ1 hℓδ H
    hP hν (q := fun _ => y) (X := fun _ => x) contDiffOn_const
    (fun z _ => ⟨by simp; positivity, by simp; positivity⟩) fun _ _ => hx
  refine ⟨C, min μ₁ (ℓ / 8), by linarith, by positivity, ?_⟩
  intro thin F A H' ε μ η B N G ξ V v hμ hμ₀ hμε hε hH' hH0 hHB hN hξ hv hGv c₁ V₁ z m c' hz hm hc'
  obtain ⟨hμ1, hμ2⟩ := le_min_iff.1 hμ₀
  obtain ⟨-, _, _, _, _, _, -, -, -, -, hedge, -⟩ := hedge hμ hμ1 hμε hε hH' hH0 hHB hN
    (fun s t ht => hξ s t ht) (v := fun _ => v) (fun _ => hv) hGv
  have hc0 : 0 < c₁ := by linarith [show c₁ = 1 - 2 * ε from rfl]
  have hr : 0 < 1 - 2 * ε + 2 * μ := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = c₁ / (1 - 2 * ε + 2 * μ) := ⟨_, rfl⟩
  have hlr : l * (1 - 2 * ε + 2 * μ) = c₁ := by rw [hl, div_mul_cancel₀ _ hr.ne']
  have hl0 : 0 < l := hl ▸ div_pos hc0 hr
  have h5 : (l * z).re = l * z.re := re_ofReal_mul _ _
  have h6 : l * z.re < 0 := mul_neg_of_pos_of_neg hl0 hz.2
  obtain ⟨-, h7, h8⟩ := hedge (l * z) (by
    rw [mem_ofPred_eq, h5]
    refine ⟨?_, h6.trans (by linarith)⟩
    have h7 := mul_lt_mul_of_pos_left hz.1 hl0
    rwa [hl, div_mul_div_comm, mul_comm c₁, mul_div_mul_right _ _ hc0.ne', ← hl] at h7)
    (h5.trans_lt h6)
  obtain ⟨-, h9, h10⟩ := edgeMass_mul l (1 - 2 * ε + 2 * μ) d μ (N.delay n) (N.turn n) (ξ n) V₁ z
  rw [hlr] at h9 h10
  have h11 {x : ℝ} (hx : |x| ≤ C / μ) : |l * x| ≤ C / μ := by
    rw [abs_mul, abs_of_pos hl0]
    refine (mul_le_of_le_one_left (abs_nonneg x) ?_).trans hx
    exact hl ▸ (div_le_one hr).2 (by linarith [show c₁ = 1 - 2 * ε from rfl])
  have h12 (x : ℝ) : |-zeroSign n * x| = |x| := by cases n <;> simp [zeroSign]
  rw [hm, hc', h12, ← h9, ← h10]
  exact ⟨h11 h7, h11 h8⟩

variable [RiemannSurface S]

set_option maxHeartbeats 400000 in
/-- **The strips of lines that do not move**. The barriers lie between the points `a₁` and `b₁` of
the axes, and `τ` are the numbers of the points `a₁`. -/
theorem exists_isStillStrip [T2Space M] (F : PlugField o ι a b c thin T L)
    {K κ ℓ δ a₀ a₁ b₁ ε : ℝ} (hw : 0 < w)
    (hd : 2 < d) (hK : 1 ≤ K) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hℓδ : ℓ ≤ δ) (H : Handle w d)
    (ha₀ : 1 ≤ a₀) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁) (hb₁ : b₁ + 1 ≤ H.tubeLength)
    {Γ : Fin g ⊕ Fin g → EdgeAxis w d} (hΓ : ∀ k, (Γ k).IsCommon o ι a b c T L H a₀ a₁ b₁ k)
    {τ : Fin g ⊕ Fin g → ℝ} (hτ : ∀ k, (Γ k).point (τ k) = a₁)
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
    (hP : ∀ j, ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z) ∧ P j z ∉ c.symm '' closedBall 0 1)
    (hPw : ∀ j, ∀ z z' : ℂ, |z.im| < δ → |z'.im| < δ →
      (P j z = P j z' ↔ ∃ n : ℤ, z' = z + n * w))
    (hν : ∀ j, IsSqueeze w δ (P j) (ν j)) (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x)
    {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} (hx : ∀ j, P j (x j) ∈ points y)
    {i j : Fin g} (hij : P (.inl i) (x (.inl i)) = P (.inr j) (x (.inr j)))
    (hli : LinearIndependent ℝ
      ![(show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inl i)) (x (.inl i)) (1 : ℂ)),
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inr j)) (x (.inr j)) (1 : ℂ))]) :
    ∃ (u : ℂ) (K' α₀ : ℝ), IsCorner P ν x i j u ∧ 1 ≤ K' ∧ ∀ κ' > 0, ∃ μ₀ > 0,
      ∀ {A : Set M} {H' : Handle w d} {μ B η α : ℝ} {N : AlignedField F A H' P ν ε δ μ B}
        {G : ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
        {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} {v : M → Fin 3 → ℝ}, 0 < μ → μ ≤ μ₀ →
        H.IsRaised H' a₁ b₁ → H.radius (d + 1) + 1 ≤ B →
        (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
        N.IsGuided K κ ℓ η (fun _ => y) (fun _ => G) ξ V →
        (∀ j p, ξ j p = (N.guide j fun _ => x j).curve (0, p.2)) → (∀ y, v y ⬝ᵥ v y = 1) →
        (∀ p ∈ N.stillLines y x, (∀ i, p ∉ N.handle i '' closedBall 0 a₀) →
          ∀ᶠ q in 𝓝 p, ∃ k : ℝ, 0 < k ∧ G.field q = k • v q) →
        0 ≤ α → α + α₀ ≤ ∫ t in a₁..b₁, H'.rate t →
        let p (r : ℝ) := N.axisPlace fun k => τ k + (r - a₁)
        ∃ (F₁ : ℂ → ℝ × M) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (R : Set ℝ) (m c' : ℂ → ℝ)
          (A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ),
          N.IsStillStrip v y x a₀ b₁ i j K' κ' α u F₁ E R m c' A₁ A₁' Q (p b₁ (.inr j))
            (p a₁ (.inr j)) (p a₁ (.inl i)) (p b₁ (.inl i)) ∧
          ∀ k, k = .inl i ∨ k = .inr j → N.FollowsAxis (Γ k) k (k.elim (fun _ => u) fun _ => 1)
            (p a₁ k - 8 * μ) F₁ E m c' := by
  have hδ : 0 < δ := hℓ.trans_le hℓδ
  have hx0 (n : Fin g ⊕ Fin g) : |((x n : ℂ)).im| < δ := by simpa using hδ
  obtain ⟨u, k, hu, hk, hk₂, hk₁⟩ := exists_stillFrame hδ
    (fun z hz => ⟨(hP (.inl i) z hz).1, (hP _ z hz).2.1⟩)
    (fun z hz => ⟨(hP (.inr j) z hz).1, (hP _ z hz).2.1⟩) (hPw _) (hPw _) (hν (.inl i))
    (hν (.inr j)) hij hli
  have hu0 : u ≠ 0 := fun h0 => hu (by rw [h0, zero_im])
  have hk0 : 0 < ‖k‖ := norm_pos_iff.2 hk
  obtain ⟨ρ, K', α₀, μ₀, hρ, hK', hu1, hu2, hμ₀, key⟩ := exists_stripChart F hd hK hκ hℓ hℓ1 hℓδ
    H ha₀ ha₁ hab hb₁ hΓ hP hν hε hF (q := fun _ => y) (X := fun n _ => (x n : ℂ))
    (fun _ => contDiffOn_const) (fun n z _ => ⟨by simp; positivity, by simp; positivity⟩)
    (fun n z _ => hx n) (i := i) (j := j) (s₀ := P (.inl i) (x (.inl i)))
    (fun h0 => (hP _ _ (hx0 _)).2.2 ⟨0, by simp, h0.symm⟩) hu0 (max ‖k‖ ‖k‖⁻¹)
  -- the walls on the lines
  obtain ⟨C₁, t₁, hC₁, ht₁, hwall₁⟩ := exists_abs_edgeMass_le (o := o) (ι := ι) (a := a) (b := b)
    (c := c) (T := T) (L := L) (a₀ := a₀) (n := .inl i) hw hd hK hκ hℓ hℓ1 hℓδ H
    (fun z hz => ⟨(hP (.inl i) z hz).1, (hP _ z hz).2.1⟩) (hν _) (hx _)
  obtain ⟨C₂, t₂, hC₂, ht₂, hwall₂⟩ := exists_abs_edgeMass_le (o := o) (ι := ι) (a := a) (b := b)
    (c := c) (T := T) (L := L) (a₀ := a₀) (n := .inr j) hw hd hK hκ hℓ hℓ1 hℓδ H
    (fun z hz => ⟨(hP (.inr j) z hz).1, (hP _ z hz).2.1⟩) (hν _) (hx _)
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = K' + 4 * (C₁ + C₂) := ⟨_, rfl⟩
  have hKK : K' ≤ K₁ := by linarith
  refine ⟨u, K₁, α₀, ⟨hij, hu, fun b => (hk₁ b).trans (hk₂ b).symm⟩, hK'.trans hKK, fun κ' hκ' =>
    ⟨min (min μ₀ ε) (min t₁ t₂), lt_min (lt_min hμ₀ hε.1) (lt_min ht₁ ht₂), ?_⟩⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, ∀ s ≥ s₁, K' * Real.exp (-κ / 4 * s) ≤ κ' := by
    have h1 : Tendsto (fun s => K' * Real.exp (-κ / 4 * s)) atTop (𝓝 (K' * 0)) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith))).const_mul K'
    rw [mul_zero] at h1
    exact eventually_atTop.1 (h1.eventually_le_const hκ')
  intro A H' μ B η α N G ξ V v hμ hμ₁ h1 hB hA hN hξ hv hGv h0α hα p
  obtain ⟨⟨hμ₁, hμε⟩, hμi, hμj⟩ : (μ ≤ μ₀ ∧ μ ≤ ε) ∧ μ ≤ t₁ ∧ μ ≤ t₂ := by
    simpa only [le_min_iff] using hμ₁
  have hξs (n : Fin g ⊕ Fin g) (p : ℝ × ℝ) : ξ n p = ξ n (0, p.2) := by rw [hξ, hξ]
  have hGv' (p : ℝ × M) (hp : p ∈ N.surface (fun _ => y) ξ) := hGv _
    (N.mem_stillLines_of_mem_surface hξ hp)
  obtain ⟨F₁, E, R, m, c', A₁, A₁', Q, y₀, y₁, y₂, y₃, h2, h3, h4, h5, h6, h7, h8⟩ :=
    key (J := univ) (κ₁ := 0) (p := fun _ => P (.inl i) (x (.inl i))) (k := fun _ => k) isOpen_univ
      (differentiableOn_const _) contDiffOn_const (fun ζ hζ => ⟨hx _, fun _ => hij, fun _ => rfl,
        mem_chart_source ℂ _, ⟨_, hx0 _, rfl⟩, by simpa using hρ, by simp, le_max_left _ _, by
          rw [← inv_mul_cancel₀ hk0.ne']
          gcongr
          exact le_max_right _ _, by simp, fun _ _ => hk₂, fun _ _ => hk₁⟩) hμ hμ₁ h1 hB hA hN
      (fun n s t ht => by rw [hξ, N.curve_guide hμ _ _ _ (ht.2.trans (by positivity))])
      (fun _ => hv) (fun p hp hp' => (continuous_snd.tendsto p).eventually (hGv' p hp hp'))
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hK0 : 0 ≤ K' := zero_le_one.trans hK'
  have hre {n : Fin g ⊕ Fin g} {z z' : ℂ} (h : z'.re = z.re) :
      (edgeCoord (zeroSign n) z').re = (edgeCoord (zeroSign n) z).re := by simp [edgeCoord, h]
  have hdelay (n : Fin g ⊕ Fin g) : -N.delay n / (1 - 2 * ε) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (N.delay_pos hμ (by linarith) n)) hc₁
  -- the pages
  have hpage (z : ℂ) (hz : z.re ∈ Icc 0 1) : F₁ z = ((1 - 2 * ε) * z.im,
      F.page (P (.inl i) (x (.inl i)), 2 - (ε + (1 - 2 * ε) * z.re))) := by
    rw [h5 z trivial hz]
    simp [PlugField.pageMap, discMap, N.height_eq_zero _ _ (hx0 _)]
  have gop := h3 univ K' isOpen_univ (fun _ _ => trivial) hK0 (by simpa using hK0) fun s _ =>
    mul_le_of_le_one_right hK0 (Real.exp_le_one_iff.2 (by nlinarith only [hκ, abs_nonneg s]))
  have hQ (z : ℂ) (hz : z.re ∈ Icc 0 1) : Q z = 0 := by
    ext1 b
    obtain ⟨M₁, N₁, S₁, hM, -, hS, -, h9⟩ := gop.exists_factors
    have h10 : Continuous fun z => Q z b := by
      have h10 : ContDiffOn ℝ ∞ (fun z => M₁ z * S₁ z b) {z : ℂ | z.im ∈ univ} :=
        hM.mul (hS.clm_apply contDiffOn_const)
      rw [show {z : ℂ | z.im ∈ univ} = univ from eq_univ_of_forall fun _ => trivial] at h10
      exact (continuousOn_univ.1 h10.continuousOn).congr fun z =>
        ((h9 z trivial).2.2.2.2 b).2.2.symm
    have h11 : z ∈ closure (re ⁻¹' Ioo 0 1) := by
      rwa [closure_preimage_re, closure_Ioo zero_ne_one]
    exact closure_minimal (fun z hz => by simp [(h6 z trivial hz).2.1])
      (isClosed_singleton.preimage h10) h11
  have hE (z z' : ℂ) (hz : z.re ∈ Ioo 0 1) (h : z'.re = z.re) : E z' = E z := by
    obtain ⟨h9, -, h10⟩ := h6 z trivial hz
    refine frame_eq_of_tangentVector_eq N.isFrame ?_ (fun b => (h10 b).symm) fun b =>
      ((h6 z' trivial (h ▸ hz)).2.2 b).symm.trans ?_
    · rw [hpage z (Ioo_subset_Icc_self hz), hpage z' (h ▸ Ioo_subset_Icc_self hz), h]
    · have h11 : z' = z + (z'.im - z.im : ℝ) * I := by apply Complex.ext <;> simp [h]
      rw [h11]
      exact F.mfderiv_pageChart_add _ _ h9
  -- the lines
  have hline (n : Fin g ⊕ Fin g) (hn : n = .inl i ∨ n = .inr j) (z z' : ℂ) (h : z'.re = z.re)
      (hz : (edgeCoord (zeroSign n) z).re ∈ Ioo (-N.delay n / (1 - 2 * ε)) (ℓ / 4)) :
      (F₁ z').2 = (F₁ z).2 ∧ E z' = E z := by
    obtain ⟨-, -, -, -, h9, -⟩ := h8 n hn
    obtain ⟨t, ht⟩ : ∃ t, t = -(1 - 2 * ε) * (edgeCoord (zeroSign n) z).re := ⟨_, rfl⟩
    have h10 (z' : ℂ) (h : z'.re = z.re) :
        edgeTime (1 - 2 * ε) (edgeCoord (zeroSign n) z') = ((1 - 2 * ε) * z'.im, t) := by
      rw [ht, ← hre h]
      rfl
    obtain ⟨i1, -, -, i2⟩ := h9 z trivial hz
    obtain ⟨j1, -, -, j2⟩ := h9 z' trivial (hre h ▸ hz)
    rw [h10 z rfl] at i1 i2
    rw [h10 z' h] at j1 j2
    have h12 : ξ n ((1 - 2 * ε) * z'.im, t) = ξ n ((1 - 2 * ε) * z.im, t) :=
      (hξs n ((1 - 2 * ε) * z'.im, t)).trans (hξs n ((1 - 2 * ε) * z.im, t)).symm
    have h11 : (F₁ z').2 = (F₁ z).2 := by rw [i1, j1, h12]
    have ht' : t < N.delay n := by
      have := (div_lt_iff₀ hc₁).1 hz.1
      linarith
    refine ⟨h11, frame_eq_of_tangentVector_eq N.isFrame h11 i2 fun b => (j2 b).trans ?_⟩
    rw [hN.guideFrame_still (hξs n) ht' ((1 - 2 * ε) * z'.im) ((1 - 2 * ε) * z.im), h12]
  have hcoef (n : Fin g ⊕ Fin g) (hn : n = .inl i ∨ n = .inr j) (z z' : ℂ) (h : z'.re = z.re)
      (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ))
      (hz' : (edgeCoord (zeroSign n) z).re ∈ Ioo (-N.delay n / (1 - 2 * ε)) 0) :
      A₁ z' = A₁ z ∧ A₁' z' = A₁' z ∧ Q z' = Q z := by
    let O : Set ℂ := {z | z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ) ∧
      (edgeCoord (zeroSign n) z).re ∈ Ioo (-N.delay n / (1 - 2 * ε)) 0}
    have hO : IsOpen O := (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage
      (continuous_re.comp (continuous_iff_continuousAt.2 fun z =>
        (hasFDerivAt_edgeCoord (zeroSign n) z).continuousAt)))
    have hd' {z : ℂ} (hz : z ∈ O) : (edgeCoord (zeroSign n) z).re ∈
        Ioo (-N.delay n / (1 - 2 * ε)) (ℓ / 4) := ⟨hz.2.1, hz.2.2.trans (by positivity)⟩
    have h9 := h2.eq_of_add (z := z) (t := z' - z) (r := (1 - 2 * ε) * (z'.im - z.im))
      ⟨trivial, hz⟩ ⟨trivial, by rw [add_sub_cancel, h]; exact hz⟩ ?_ ?_
    · rwa [add_sub_cancel] at h9
    · filter_upwards [hO.mem_nhds ⟨hz, hz'⟩] with p hp
      have h10 : (p + (z' - z)).re = p.re := by simp [h]
      obtain ⟨h11, h12⟩ := hline n hn p (p + (z' - z)) h10 (hd' hp)
      refine ⟨Prod.ext ?_ h11, h12⟩
      rw [(h7 p trivial hp.1).1, (h7 _ trivial (h10 ▸ hp.1)).1]
      simp
      ring
    · obtain ⟨-, -, -, -, h10, -⟩ := h8 n hn
      have h11 : F₁ =ᶠ[𝓝 z] fun z => let q := edgeTime (1 - 2 * ε) (edgeCoord (zeroSign n) z)
          (q.1, N.line n (ξ n q, q.2)) := by
        filter_upwards [hO.mem_nhds ⟨hz, hz'⟩] with p hp using (h10 p trivial (hd' hp)).1
      have h12 := (hGv' _ (h7 z trivial hz).2.1 (h7 z trivial hz).2.2.2).self_of_nhds
      have h13 := (div_lt_iff₀ hc₁).1 hz'.1
      have h14 := mul_pos hc₁ (neg_pos.2 hz'.2)
      rw [h11.self_of_nhds] at h12
      obtain ⟨a, ha⟩ := hN.leftMul_still hμ hℓ hv (j := n) (c₁ := 1 - 2 * ε) (z := z)
        (by simp only [edgeTime]; constructor <;> linarith) h12
      refine ⟨a, ?_⟩
      rw [h11.mfderiv_eq, h11.self_of_nhds]
      exact ha
  -- behind the edges
  have hplace (n : Fin g ⊕ Fin g) (hn : n = .inl i ∨ n = .inr j) (z : ℂ)
      (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)) :
      (n.elim (fun _ => (y₃, y₂)) (fun _ => (y₀, y₁)) : ℝ × ℝ).2 - 8 * μ <
        (edgeCoord (zeroSign n) z).re := by
    rcases hn with rfl | rfl <;> simp [edgeCoord, zeroSign] <;> linarith [hz.1, hz.2]
  have hedge (n : Fin g ⊕ Fin g) (hn : n = .inl i ∨ n = .inr j) (z z' : ℂ) (h : z'.re = z.re)
      (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ))
      (hz' : (edgeCoord (zeroSign n) z).re < 0) :
      (F₁ z').2 = (F₁ z).2 ∧ E z' = E z ∧ A₁ z' = A₁ z ∧ A₁' z' = A₁' z ∧ Q z' = Q z := by
    rcases lt_or_ge (-N.delay n / (1 - 2 * ε)) (edgeCoord (zeroSign n) z).re with h9 | h9
    · obtain ⟨h10, h11⟩ := hline n hn z z' h ⟨h9, hz'.trans (by positivity)⟩
      exact ⟨h10, h11, hcoef n hn z z' h hz ⟨h9, hz'⟩⟩
    obtain ⟨-, -, -, -, -, h10⟩ := h8 n hn
    have h11 := hplace n hn z hz
    obtain ⟨-, e1, e2, e3, e4⟩ := h10 z trivial ⟨h11, h9⟩
    obtain ⟨-, i1, i2, i3, i4⟩ := h10 z' trivial ⟨hre h ▸ h11, hre h ▸ h9⟩
    rw [hre h] at i1 i2 i3 i4
    have h12 : (F₁ z').2 = (F₁ z).2 := by rw [i1, e1]
    refine ⟨h12, frame_eq_of_tangentVector_eq N.isFrame h12 (fun b => (e4 b).2.2.2)
      fun b => (i4 b).2.2.2, ?_, ?_, ?_⟩ <;> ext1 b
    · exact (i4 b).1.trans (e4 b).1.symm
    · exact (i4 b).2.1.trans (e4 b).2.1.symm
    · rw [(i4 b).2.2.1, (e4 b).2.2.1, i2, i3, e2, e3]
  have hstill (z : ℂ) (hz : z.re ∈ Ioo (y₁ - 8 * μ) (1 - y₂ + 8 * μ)) (z' : ℂ) (h : z'.re = z.re) :
      (F₁ z').2 = (F₁ z).2 ∧ E z' = E z ∧ A₁ z' = A₁ z ∧ A₁' z' = A₁' z ∧ Q z' = Q z := by
    rcases lt_or_ge z.re 0 with h9 | h9
    · exact hedge (.inr j) (.inr rfl) z z' h hz (by simpa [edgeCoord, zeroSign] using h9)
    rcases lt_or_ge 1 z.re with h10 | h10
    · exact hedge (.inl i) (.inl rfl) z z' h hz (by simp [edgeCoord, zeroSign]; linarith)
    obtain ⟨-, -, e1, e2⟩ := gop.eq_mul (z := z) trivial ⟨h9, h10⟩
    obtain ⟨-, -, e3, e4⟩ := gop.eq_mul (z := z') trivial (h ▸ ⟨h9, h10⟩)
    refine ⟨?_, ?_, e3.trans e1.symm, e4.trans e2.symm,
      (hQ z' (h ▸ ⟨h9, h10⟩)).trans (hQ z ⟨h9, h10⟩).symm⟩
    · rw [hpage z ⟨h9, h10⟩, hpage z' (h ▸ ⟨h9, h10⟩), h]
    rcases h9.eq_or_lt with h11 | h11
    · refine (hline (.inr j) (.inr rfl) z z' h ?_).2
      rw [show (edgeCoord (zeroSign (.inr j : Fin g ⊕ Fin g)) z).re = 0 by
        simp [edgeCoord, zeroSign, ← h11]]
      exact ⟨hdelay _, by positivity⟩
    rcases h10.eq_or_lt with h12 | h12
    · refine (hline (.inl i) (.inl rfl) z z' h ?_).2
      rw [show (edgeCoord (zeroSign (.inl i : Fin g ⊕ Fin g)) z).re = 0 by
        simp [edgeCoord, zeroSign, h12]; norm_num]
      exact ⟨hdelay _, by positivity⟩
    · exact hE z z' ⟨h11, h12⟩ h
  -- the strip, from its coefficients at a late time
  have h8μ : 2 * (4 * μ) = 8 * μ := by ring
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = max s₁ 0 + 1 := ⟨_, rfl⟩
  have hs₂J : s₂ ∈ Ioi (max s₁ 0) := by
    rw [hs₂]
    exact mem_Ioi.2 (lt_add_one _)
  have h2' : IsSurfaceChart N.isFrame (fun _ => v) K'
      {z | z.re ∈ Ioo (y₁ - 2 * (4 * μ)) (1 - y₂ + 2 * (4 * μ))} F₁ E A₁ A₁' Q := by
    rw [h8μ]
    exact h2.mono (isOpen_Ioo.preimage continuous_re) (fun z hz => ⟨trivial, hz⟩) le_rfl
  have h4' {B₂ : Set ℝ} {m₂ : ℂ → ℝ} {x₀ x₁ : ℝ} (h : IsBarrier α (4 * μ)
      {z | (1 - 2 * ε) * z.im / (1 - 2 * ε + 2 * μ) ∈ univ} B₂ m₂ x₀ x₁) :
      IsBarrier α (4 * μ) univ B₂ m₂ x₀ x₁ :=
    ⟨h.le, h.nonpos, h.disjoint, fun z _ => h.le_integral z trivial,
      fun z _ => h.log_le_integral z trivial⟩
  have main := h2'.isWalledStrip_of_still (c₁ := 1 - 2 * ε) isOpen_Ioi hs₂J hK0 hκ'.le
    (by positivity) (h3 _ κ' isOpen_Ioi (fun _ _ => trivial) hκ'.le (by simpa using hκ'.le)
      fun s hs => by
        rw [abs_of_pos ((le_max_right _ _).trans_lt hs)]
        exact hs₁ s ((le_max_left _ _).trans hs.le))
    (h4' (h4 α h0α hα).1) (h4' (h4 α h0α hα).2) fun z hz => by
      rw [h8μ] at hz
      exact ⟨(h7 z trivial hz).1, hstill z hz⟩
  have hp (z : ℂ) : (z.re + s₂ * I : ℂ).re = z.re := by simp
  have hpe (n : Fin g ⊕ Fin g) (z : ℂ) := hre (n := n) (hp z)
  have hee (n : Fin g ⊕ Fin g) (z : ℂ) :
      edgeCoord (zeroSign n) (edgeCoord (zeroSign n) z) = z :=
    edgeCoord_edgeCoord (by cases n <;> simp [zeroSign]) z
  have hBd : H'.radius d < B := by
    rw [h1.radius_eq]
    exact (H.strictMono_radius (lt_add_one d)).trans ((lt_add_one _).trans_le hB)
  -- the places behind the edges
  have hneck (n : Fin g ⊕ Fin g) (z : ℂ) (h : 0 < N.neckTime n z) :
      -N.delay n / (1 - 2 * ε) < (edgeCoord (zeroSign n) z).re := by
    rw [div_lt_iff₀ hc₁]
    have := (div_pos_iff_of_pos_right hμ).1 h
    linarith
  have hneck' (n : Fin g ⊕ Fin g) (z : ℂ) (h : N.neckTime n z ≤ 0) :
      (edgeCoord (zeroSign n) z).re ≤ -N.delay n / (1 - 2 * ε) := by
    rw [le_div_iff₀ hc₁]
    by_contra! h10
    exact h.not_gt (div_pos (by linarith) hμ)
  have hpl (n : Fin g ⊕ Fin g) (hn : n = .inl i ∨ n = .inr j) :
      let x : ℝ × ℝ := n.elim (fun _ => (y₃, y₂)) fun _ => (y₀, y₁)
      p b₁ n = x.1 ∧ p a₁ n = x.2 :=
    ⟨axisPlace_eq N hμ.ne' hc₁.ne' (hΓ n) h1 (hτ n) ⟨hab.le, by linarith⟩ (h8 n hn).2.1,
      axisPlace_eq N hμ.ne' hc₁.ne' (hΓ n) h1 (hτ n) ⟨le_rfl, by linarith⟩ (h8 n hn).2.2.1⟩
  rw [(hpl (.inr j) (.inr rfl)).1, (hpl (.inr j) (.inr rfl)).2, (hpl (.inl i) (.inl rfl)).1,
    (hpl (.inl i) (.inl rfl)).2]
  refine ⟨_, _, _, _, _, _, _, _, {
    toIsWalledStrip := main.mono hKK (by positivity) hκ'.le
    norm_le := ⟨hu1.trans hKK, hu2.trans hKK⟩
    lt_delay := ?_
    add_eq := fun z s => ?_
    page := fun z hz => ?_
    term := fun z hz => ?_
    frame := fun n hn z hz b => ?_
    line := fun n hn z h9 h10 => ?_
    wall := fun n hn z h9 h10 => ?_
    neck := fun n hn z h9 b => ?_
    abs_le := fun n hn z h9 h10 => ?_
    integral_neck := fun n hn s => ?_
    axis := fun n hn z hz h9 => ?_
    exists_axis := fun n hn s r hr => ?_
    mem_stillLines := fun z hz => ?_ }, fun n hn z hz h9 => ?_⟩
  · exact ⟨(lt_div_iff₀' hc₁).1 (h8 (.inr j) (.inr rfl)).1,
      (lt_div_iff₀' hc₁).1 (h8 (.inl i) (.inl rfl)).1⟩
  · have h9 : (z + s * I).re = z.re := by simp
    refine ⟨Prod.ext ?_ ?_, ?_⟩
    · simp
      ring
    · simp only [h9]
    · simp only [h9, and_self]
  · refine Prod.ext ?_ ?_
    · simp [PlugField.pageMap, discMap, N.height_eq_zero _ _ (hx0 _)]
    · change (F₁ (z.re + s₂ * I)).2 = _
      rw [hpage _ (by rwa [hp]), hp]
      simp [PlugField.pageMap, discMap]
  · exact hQ _ (by rwa [hp])
  · intro u'
    obtain ⟨e1, -, -⟩ := h6 z trivial hz
    obtain ⟨-, -, e2⟩ := h6 (z.re + s₂ * I) trivial (by rwa [hp])
    have e3 : (z.re + s₂ * I : ℂ) = z + (s₂ - z.im : ℝ) * I := by apply Complex.ext <;> simp
    have e4 : P n (x n) = P (.inl i) (x (.inl i)) := by
      rcases hn with rfl | rfl
      exacts [rfl, hij.symm]
    have e5 : fderiv ℝ (fun y => chartAt ℂ (P (.inl i) (x (.inl i))) (P n y)) (x n)
        (collarFrame (ν n) (x n) (u' * b)) = k * b := by
      rcases hn with rfl | rfl
      exacts [hk₁ b, by simpa [u'] using hk₂ b]
    have e6 := F.mfderiv_pageMap_comp (ε := ε) (P := P n) (y₀ := P (.inl i) (x (.inl i))) (z := z)
      (x := x n) ((hP n _ (hx0 n)).1.mdifferentiableAt (by simp)) (e4 ▸ mem_chart_source ℂ _)
      (by rw [e4]; exact e1) (collarFrame (ν n) (x n) (u' * b))
    simp only [e5] at e6
    refine (e2 b).symm.trans (Eq.trans ?_ e6.symm)
    rw [e3]
    exact (F.mfderiv_pageChart_add _ _ e1).trans (congrArg (fun s => (mfderiv 𝓘(ℝ, ℂ × ℂ)
      (𝓘(ℝ, ℝ).prod (𝓡 3)) (F.pageChart ε (chartAt ℂ (P (.inl i) (x (.inl i)))))
        (z, chartAt ℂ (P (.inl i) (x (.inl i))) s) ((0 : ℂ), k * b) :
          ℝ × EuclideanSpace ℝ (Fin 3))) e4.symm)
  · obtain ⟨-, -, -, -, e1, -⟩ := h8 n hn
    obtain ⟨e3, -⟩ := e1 (z.re + s₂ * I) trivial (by
      rw [hpe]
      exact ⟨hneck n z h10, h9.trans_lt (by positivity)⟩)
    refine Prod.ext rfl ?_
    change (F₁ (z.re + s₂ * I)).2 = _
    rw [e3]
    simp only [edgeTime, hpe, hξ]
  · obtain ⟨-, -, -, -, e1, -⟩ := h8 n hn
    obtain ⟨e2, e3⟩ := hN.wall_still hμ hd (hξ n) (hpe n z) h10 (e1 (z.re + s₂ * I) trivial (by
      rw [hpe]
      exact ⟨hneck n z h10, h9.trans_lt (by positivity)⟩))
    exact ⟨Prod.ext rfl e2, e3⟩
  · intro u' x'
    have e1 : N.neckTime n z ∈ Ioo 0 d := by
      rcases h9 with h9 | h9 <;> exact ⟨by linarith [h9.1], by linarith [h9.2]⟩
    have e2 : (edgeCoord (zeroSign n) z).re < 0 := by
      have e2 := (div_lt_iff₀ hμ).1 e1.2
      nlinarith [N.lt_delay n]
    obtain ⟨-, -, -, -, e3, -⟩ := h8 n hn
    obtain ⟨-, e4, e5, e6⟩ := e3 (z.re + s₂ * I) trivial (by
      rw [hpe]
      exact ⟨hneck n z e1.1, e2.trans (by positivity)⟩)
    obtain ⟨e7, e8, e9, e10⟩ := (hN.neck_still hμ hd (hξ n) hc₁).1
      (edgeCoord (zeroSign n) (z.re + s₂ * I)) (by rw [hpe]; exact h9)
    refine ⟨e4.trans e8, e5.trans (by rw [e9, mul_zero]), (e6 b).trans ?_⟩
    have e11 : (ξ n (edgeTime (1 - 2 * ε) (edgeCoord (zeroSign n) (z.re + s₂ * I))),
        (edgeTime (1 - 2 * ε) (edgeCoord (zeroSign n) (z.re + s₂ * I))).2) =
          ((x' : ℂ), N.delay n - μ * N.neckTime n z) := by
      refine Prod.ext (by rw [e7, hpe]; rfl) ?_
      simp only [edgeTime, hpe, AlignedField.neckTime]
      field_simp
      ring
    refine congrArg (fun v : EuclideanSpace ℝ (Fin 3) => ((0 : ℝ), v)) (Eq.trans ?_
      ((N.mfderiv_neck hμ hδ hBd n x' e1).2 (u' * b)).symm)
    rw [e10]
    exact congrArg (fun p : ℂ × ℝ => (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line n) p
      (((u' * b).re / μ + μ * (u' * b).im * I : ℂ), (0 : ℝ)) : EuclideanSpace ℝ (Fin 3))) e11
  · rcases h9.eq_or_lt with h11 | h11
    · have e1 : z.re ∈ Icc 0 1 := by
        rcases hn with rfl | rfl <;> simp [edgeCoord, zeroSign] at h11 <;> constructor <;> linarith
      obtain ⟨_, _, _, -, -, -, e2, -⟩ := main.isWallOperator.exists_factors
      obtain ⟨e3, e4, -⟩ := e2.page z trivial e1
      rw [e3, e4, abs_zero]
      have : 0 ≤ K₁ := hK0.trans hKK
      exact ⟨by positivity, by positivity⟩
    · obtain ⟨-, -, -, -, e1, -⟩ := h8 n hn
      have e0 : (edgeCoord (zeroSign n) (z.re + s₂ * I)).re ∈
          Ioo (-N.delay n / (1 - 2 * ε)) 0 := by
        rw [hpe]
        exact ⟨hneck n z h10, h11⟩
      obtain ⟨-, e2, e3, -⟩ := e1 (z.re + s₂ * I) trivial ⟨e0.1, e0.2.trans (by positivity)⟩
      have e6 {C : ℝ} (hC : 4 * C ≤ K₁) {x : ℝ} (hx : |x| ≤ C / μ) : |x| ≤ K₁ / (4 * μ) := by
        refine hx.trans ?_
        rw [div_le_div_iff₀ hμ (by positivity)]
        nlinarith
      have e7 : a₀ ≤ H'.radius 0 := by
        rw [h1.radius_eq]
        linarith [H.tubeLength_le_core, H.le_radius 0 le_rfl]
      have e8 : H'.radius 0 < B := (H'.strictMono_radius (by linarith)).trans hBd
      rcases hn with rfl | rfl
      · exact (hwall₁ hμ hμi hμε hε.2 h1.stretch_eq e7 e8 hN
          (fun s t ht => by rw [hξ, N.curve_guide hμ _ _ _ (ht.2.trans (by positivity))]) hv
          (fun p hp hp' => (continuous_snd.tendsto p).eventually (hGv' p hp hp')) e0 e2 e3).imp
            (e6 (by linarith)) (e6 (by linarith))
      · exact (hwall₂ hμ hμj hμε hε.2 h1.stretch_eq e7 e8 hN
          (fun s t ht => by rw [hξ, N.curve_guide hμ _ _ _ (ht.2.trans (by positivity))]) hv
          (fun p hp hp' => (continuous_snd.tendsto p).eventually (hGv' p hp hp')) e0 e2 e3).imp
            (e6 (by linarith)) (e6 (by linarith))
  · refine Eq.trans ?_ ((hN.neck_still hμ hd (hξ n) hc₁).2 s₂)
    refine intervalIntegral.integral_congr_ae (.of_forall fun t ht => ?_)
    rw [uIoc_of_le (by linarith)] at ht
    obtain ⟨-, -, -, -, e1, -⟩ := h8 n hn
    obtain ⟨r, hr⟩ : ∃ r, r = (μ * t - N.delay n) / (1 - 2 * ε) := ⟨_, rfl⟩
    have e2 : ((μ * t - N.delay n) / (1 - 2 * ε) : ℂ) = r := by simp [hr]
    change m ((edgeCoord (zeroSign n) ((μ * t - N.delay n) / (1 - 2 * ε) + s * I)).re + s₂ * I) = _
    have e3 : edgeCoord (zeroSign n) ((edgeCoord (zeroSign n)
        ((μ * t - N.delay n) / (1 - 2 * ε) + s * I)).re + s₂ * I) = r + s₂ * I := by
      rw [e2]
      refine Complex.ext ?_ ?_
      · rw [hpe, hee]
        simp
      · simp [edgeCoord]
    refine (e1 _ trivial ?_).2.1.trans ?_
    · rw [e3, show (r + s₂ * I : ℂ).re = r by simp, hr]
      refine ⟨div_lt_div_of_pos_right (by linarith [mul_pos hμ ht.1]) hc₁,
        (div_neg_of_neg_of_pos ?_ hc₁).trans (by positivity)⟩
      nlinarith [N.lt_delay n, mul_le_mul_of_nonneg_left ht.2 hμ.le]
    · rw [e3, ← e2]
      simp
  · obtain ⟨-, -, -, -, -, e1⟩ := h8 n hn
    obtain ⟨e2, e3, -, -, e4⟩ := e1 (z.re + s₂ * I) trivial
      ⟨hplace n hn _ (by rwa [hp]), by rw [hpe]; exact hneck' n z h9⟩
    exact ⟨⟨_, by rwa [h1.radius_eq], Prod.ext rfl
      (show (F₁ (z.re + s₂ * I)).2 = _ by rw [e3])⟩,
      fun b => ⟨(e4 b).1, (e4 b).2.1, (e4 b).2.2.1⟩⟩
  · obtain ⟨-, -, -, e2, -⟩ := h8 n hn
    rw [h1.radius_eq] at hr
    obtain ⟨t, ht, e3⟩ := e2 ((1 - 2 * ε) * s₂) trivial r hr
    have e4 : (t + ((1 - 2 * ε) * s₂ : ℝ) / (1 - 2 * ε : ℝ) * I : ℂ) = ⟨t, s₂⟩ := by
      rw [← ofReal_div, mul_div_cancel_left₀ _ hc₁.ne']
      apply Complex.ext <;> simp
    rw [e4] at e3
    refine ⟨⟨(edgeCoord (zeroSign n) ⟨t, s₂⟩).re, s / (1 - 2 * ε)⟩, ?_,
      Prod.ext (mul_div_cancel₀ _ hc₁.ne') ?_⟩
    · have h9 := (h8 (.inr j) (.inr rfl)).1.trans (hdelay _)
      have h10 := (h8 (.inl i) (.inl rfl)).1.trans (hdelay _)
      rcases hn with rfl | rfl <;> simp [edgeCoord, zeroSign] at h9 h10 ht ⊢ <;>
        constructor <;> linarith
    · change (F₁ ((edgeCoord (zeroSign n) ⟨t, s₂⟩).re + s₂ * I)).2 = _
      rw [show ((edgeCoord (zeroSign n) ⟨t, s₂⟩).re + s₂ * I : ℂ) =
        edgeCoord (zeroSign n) ⟨t, s₂⟩ by apply Complex.ext <;> simp [edgeCoord], e3]
  · obtain ⟨e1, e2, e3, e4⟩ := h7 (z.re + s₂ * I) trivial (by rwa [hp])
    exact ⟨rfl, N.mem_stillLines_of_mem_surface hξ (p := F₁ (z.re + s₂ * I)) e2, e3, e4⟩
  · obtain ⟨-, -, -, -, -, e1⟩ := h8 n hn
    rw [(hpl n hn).2] at hz
    have e2 := e1 (z.re + s₂ * I) trivial ⟨by rwa [hpe], by rw [hpe]; exact hneck' n z h9⟩
    rw [hpe] at e2
    obtain ⟨-, e2, e3, e4, e5⟩ := e2
    exact ⟨Prod.ext rfl (congrArg Prod.snd e2 :), e3, e4, fun b => (e5 b).2.2.2⟩

end SeibergWitten.HeegaardPlug
