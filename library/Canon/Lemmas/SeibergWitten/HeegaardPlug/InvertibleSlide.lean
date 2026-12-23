/-
The surface of lines that slide is invertible.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiagramCorner
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsStillStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.InvertibleCover
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCover
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripEdge
import Canon.Lemmas.SeibergWitten.VortexSurface.StripPart
import Canon.Lemmas.SeibergWitten.VortexSurface.WallPart

/-!
# The surface of lines that slide

If the line of a generator slides slowly through the neck of a handle, the surface of all lines
consists of strips between two handles, with walls behind their edges, and of the axes of the
handles. So the linearised equation can be solved along it.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isInvertible_slide`: **the equation along this surface** can be
  solved, if the line slides slowly.
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {z : SymmetricProductSpace S g} {δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The strips of the surface of lines that slide. They cover the surface, except for the first
parts of the axes. -/
private theorem exists_strips_slide (hD : IsPlugDiagram a b c T)
    (hz : z ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hw : 0 < w) (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ₀ → P j z ∉ c.symm '' closedBall 0 1)
    {z' : Fin g ⊕ Fin g → ℝ} (hz' : ∀ j, P j (z' j) ∈ points z) (j : Fin g ⊕ Fin g) :
    ∃ d₀ : ℝ, ∀ {d : ℝ} {H : Handle w d} {l a₀ a₁ b₁ : ℝ} {E : Slide}, d₀ ≤ d →
      H.HasLongRay l a₀ a₁ b₁ → E.IsFlat w d → ∀ {thin : Set (S × ℝ)}
      {F : PlugField o ι a b c thin T L} {ε δ : ℝ}, ε ∈ Ioc 0 (1 / 4) → δ ∈ Ioc 0 δ₀ →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
        F.toExactField.IsProductAt F.height F.page x ∧
          F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1) →
      ∃ K' θ : ℝ, 1 ≤ K' ∧ 0 < θ ∧ ∀ κ α : ℝ, 0 < κ → 0 ≤ α → ∃ t > 0, ∀ {A : Set M}
        {H' : Handle w d} {B : ℝ}, IsClosed A → H.IsRaised H' a₁ b₁ →
        t⁻¹ ≤ ∫ x in a₁..b₁, H'.rate x →
        H.radius (d + 1) + 1 ≤ B →
        (∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) →
        (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
        ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ {N : AlignedField F A H' P ν ε δ μ B},
          (∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖) →
          (∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
            N.line j (r, t) = N.handle j p → p 2 = 0) → ∀ {G : ExactField o},
          N.IsStill η z' G → ∀ {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o},
          N.IsSlide j E Θ K → ∀ {s₁ : ℝ}, s₁ ∈ Icc 0 1 →
          N.IsStillAt j E K z z' G s₁ → ∀ {n : ℂ × ℝ → M} {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ}
          {Γ : ℝ → ℝ → ExactField o}, ζ ∈ Ioc 0 (1 / 4) →
          (n = fun p => N.neck j (p.1 + E.curve (0, p.2), p.2)) →
          IsSlidingLine K Θ Z n E.first E.last ζ → IsSpeedFamily K Θ Z n E.first E.last ζ Γ →
          ∃ κ' > 0, ∀ c : ℝ → ℝ, ContDiff ℝ ∞ c →
            (∀ t, c t ∈ Icc 0 1 ∧ |deriv c t| ≤ κ' ∧ |deriv (deriv c) t| ≤ κ') →
          let X := {p : ℝ × M | p.2 ∈ (fun y => Θ (c p.1) ((Θ s₁).symm y)) '' N.stillLines z z'}
          ∀ {v : ℝ → M → Fin 3 → ℝ}, (∀ t y, v t y ⬝ᵥ v t y = 1) →
          (∀ p ∈ X, (∀ k, p.2 ∉ N.handle k '' closedBall 0 a₀) → ∀ᶠ x : ℝ × M in 𝓝 p,
            ∃ r : ℝ, 0 < r ∧ (Γ (c x.1) (deriv c x.1)).field x.2 = r • v x.1 x.2) →
          (∀ k, ∀ r ∈ Ioo a₀ (b₁ + l), ∀ s, (s, N.handle k (spacePoint (r, 0))) ∈ X ∧
            ∀ᶠ x : ℝ × M in 𝓝 (s, N.handle k (spacePoint (r, 0))),
              (∀ i, (K 0).frame i x.2 = N.frame i x.2) ∧
                ∃ r' : ℝ, 0 < r' ∧ N.field x.2 = r' • v x.1 x.2) ∧
          ∃ (q : Fin g → ℂ) (F' : Fin g → ℂ → ℝ × M) (E' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ])
            (R : Fin g → Set ℝ) (m m' : Fin g → ℂ → ℝ) (A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ)
            (y₀ y₁ y₂ y₃ : Fin g → ℝ), (∀ i, θ ≤ ‖1 - q i‖ ∧
              IsWalledStrip (K 0).isFrame v K' κ α (4 * μ) (q i) (F' i) (E' i) (R i) (m i) (m' i)
                (A₁ i) (A₁' i) (Q i) (y₀ i) (y₁ i) (y₂ i) (y₃ i) ∧
              ∀ ζ : ℂ, ζ.re ∈ Ioo (y₁ i - 2 * (4 * μ)) (1 - y₂ i + 2 * (4 * μ)) → F' i ζ ∈ X ∧
                |ζ.im| ≤ 2 * |(F' i ζ).1| + 1 ∧ ∀ k, (F' i ζ).2 ∉ N.handle k '' closedBall 0 a₀) ∧
            ∀ p ∈ X, 1 / 2 < ‖F.winding p.2‖ ∧
              ((∃ k, ∃ r ∈ Icc 0 b₁, N.handle k (spacePoint (r, 0)) = p.2) ∨
                ∃ i ζ, ζ.re ∈ Ioo (y₀ i) (1 - y₃ i) ∧ F' i ζ = p) := by
  have hmem := hD.mem_points_iff hz hδ₀ (fun j => (hP j).1) hz'
  have hcurve (i : Fin g) : P (.inr i) (z' (.inr i)) ∈ range (b i) :=
    ((hP (.inr i)).1.mem_iff _ (by simpa using hδ₀)).2 (by simp)
  have hJ (i : Fin g) : ∃ i', P (.inl i) (z' (.inl i)) = P (.inr i') (z' (.inr i')) := by
    obtain ⟨k | k, hk, h1⟩ := (hmem (.inr i) _).1 (hz' (.inl i))
    · norm_num [zeroSign] at hk
    · exact ⟨k, h1⟩
  choose J hJ using hJ
  have hJs : Function.Surjective J := fun i' => by
    obtain ⟨k | k, hk, h1⟩ := (hmem (.inl i') _).1 (hz' (.inr i'))
    · refine ⟨k, by_contra fun h => disjoint_left.1 (hD.isCurveFamily_upper.disjoint h)
        (hcurve (J k)) ?_⟩
      rw [← hJ, ← h1]
      exact hcurve i'
    · norm_num [zeroSign] at hk
  obtain ⟨d₀, hstill⟩ := exists_isStill (o := o) (ι := ι) (L := L) hD hz hw hδ₀
    (fun j => ⟨(hP j).1, (hP j).2.1⟩) hz' one_pos one_pos
  refine ⟨max d₀ 3, fun {d H l a₀ a₁ b₁ E} hd hH hE {thin F ε δ} hε hδ hF => ?_⟩
  have hP' (j) : IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ → P j z ∉ c.symm '' closedBall 0 1 :=
    ⟨(hP j).1.mono hδ.2, (hP j).2.1.mono hδ.2, fun z hz => (hP j).2.2 z (hz.trans_le hδ.2)⟩
  obtain ⟨K₀, hK₀⟩ := hstill d (le_of_max_le_left hd) H
  have hO : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hd2 : 2 < d := by linarith [le_of_max_le_right hd]
  obtain ⟨Ax, -, hAx⟩ := hH.exists_isCommon hw hd2 o ι a b c T L
  choose τ hτ using fun k => (hAx k).exists_point_eq (r := a₁)
    (by linarith [hH.lt, hH.add_le_tubeLength, hH.nine_le])
  have h4 (i : Fin g) := exists_isStillStrip F (K := max K₀ 1) (κ := 1) (ℓ := min δ 1) hw
    hd2 (le_max_right _ _) one_pos (lt_min hδ.1 one_pos) (min_le_right _ _) (min_le_left _ _) H
    hH.one_le (by linarith [hH.add_le, hH.nine_le]) hH.lt
    (by linarith [hH.add_le_tubeLength, hH.nine_le]) hAx hτ (P := P) (ν := ν) (δ := δ)
    (fun j z hz => ⟨(hP' j).1.contMDiffOn.contMDiffAt (hO.mem_nhds hz),
      (hP' j).1.injective_mfderiv z hz, (hP' j).2.2 z hz⟩) (fun j => (hP' j).1.eq_iff)
    (fun j => (hP' j).2.1) hε (fun x hx ht => (hF x hx ht).1) hz' (hJ i)
    (hD.linearIndependent hδ.1 (hP' (.inl i)).1 (hP' (.inr (J i))).1 (hJ i))
  choose u K₂ α₀ hu hK₂ hstrip using h4
  choose K₃ hK₃ hslide using fun i => AlignedField.IsSlide.exists_isWalledStrip (M := M) (o := o)
    (S := S) (ι := ι) (a := a) (b := b) (c := c) (thin := thin) (T := T) (L := L) hE (hK₂ i)
  obtain ⟨K', hK'⟩ := Finite.exists_le K₃
  have hθ (i : Fin g) : 0 < ‖1 - conj (u i) / u i‖ := by
    have h1 := (hu i).im_ne_zero
    rw [norm_pos_iff, sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq fun h => h1 (by simp [h])]
    exact fun h => h1 (conj_eq_iff_im.1 h)
  obtain ⟨θ, hθ, hθ0⟩ :=
    ((eventually_all.2 fun i => Ioc_mem_nhdsGT (hθ i)).and self_mem_nhdsWithin).exists
  refine ⟨max K' 1, θ, le_max_right _ _, hθ0, fun κ α hκ hα => ?_⟩
  choose μ₀ hμ₀ hstrip using fun i => hstrip i κ hκ
  obtain ⟨α₁, hα₁⟩ := Finite.exists_le α₀
  refine ⟨(|α + α₁| + 1)⁻¹, by positivity, fun {A H' B} hAc hH' ht hB hneck hA => ?_⟩
  rw [inv_inv] at ht
  obtain ⟨η₁, hη₁, hs⟩ := hK₀ H' hH'.stretch_eq hH'.radius_eq thin F A ε δ B hδ hB
  refine ⟨η₁, hη₁, fun η hη => ?_⟩
  have hμη : ∀ᶠ μ : ℝ in 𝓝[>] 0, 2 * max K₀ 1 * μ < η :=
    (by fun_prop : Continuous fun μ : ℝ => 2 * max K₀ 1 * μ).continuousWithinAt.eventually_lt_const
      (by simpa using hη.1)
  filter_upwards [hs η hη, self_mem_nhdsWithin, eventually_all.2 fun i => Ioc_mem_nhdsGT (hμ₀ i),
    hμη] with μ hμ (hμ0 : 0 < μ) hμi hμη N hN hline G hG Θ K hK s₁ hs₁ hs n Z ζ Γ hζ hn hZ hΓ
  obtain ⟨ξ, V, hguided, -, hξ⟩ := (hμ N).2 G hG
  obtain rfl : ξ = fun j => (N.guide j fun _ => z' j).curve := by
    funext j p
    rw [(hξ j p.1 p.2).2]
    simp [AlignedField.guide, edgeGuide, edgeCurve]
  have hB' : H'.radius (d + 1) + 1 ≤ B := by rwa [hH'.radius_eq]
  have hd3 : 3 ≤ d := le_of_max_le_right hd
  have hR := H'.strictMono_radius
  have hBd : H'.radius d + 1 ≤ B := by linarith [hR (show d < d + 1 by linarith)]
  have hB0 : H'.radius 0 < B := by linarith [hR (show 0 < d by linarith)]
  have hr0 : b₁ + l < H'.radius 0 := by
    rw [hH'.radius_eq]
    linarith [hH.add_le_tubeLength, H.tubeLength_le_core, H.le_radius 0 le_rfl]
  have hsource {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) (k) : p ∈ (N.handle k).source :=
    (N.isScaled k).source_eq ▸ hp
  have hnB : MapsTo n (lineBox E.first E.last ζ) (N.handle j).target := fun p hp => by
    have h1 := mem_ball_zero_iff.1 hp.1
    have h2 := hneck (p.1 + E.curve (0, p.2), p.2)
      (by simpa using (abs_im_le_norm p.1).trans (by linarith [hζ.2]))
      ⟨by linarith [hp.2.1, hE.one_le, hζ.2], by linarith [hp.2.2, hE.le_sub, hζ.2]⟩
    rw [← hH'.radius_eq] at h2
    rw [hn]
    exact (N.handle j).map_source (hsource (mem_ball_zero_iff.2 h2) j)
  -- the direction of the static field
  have hcurve := hguided.isMovingCurve_const hD hAc (fun q hq hqt => ⟨hA q hq hqt, (hF q hq hqt).1⟩)
    hz one_pos hμ0 ⟨hε.1, by linarith [hε.2]⟩ (by linarith [le_of_max_le_right hd]) hB'
  obtain ⟨v₀, hv₀, hGv⟩ : ∃ v₀ : M → Fin 3 → ℝ, (∀ q, v₀ q ⬝ᵥ v₀ q = 1) ∧ ∀ q, G.field q ≠ 0 →
      ∃ k : ℝ, 0 < k ∧ G.field q = k • v₀ q := by
    have h1 (x : Fin 3 → ℝ) :
        ∃ y : Fin 3 → ℝ, y ⬝ᵥ y = 1 ∧ (x ≠ 0 → ∃ k : ℝ, 0 < k ∧ x = k • y) := by
      by_cases hx : x = 0
      · exact ⟨![1, 0, 0], by simp, fun h => absurd hx h⟩
      · have h1 : 0 < x ⬝ᵥ x := (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)).lt_of_ne'
          (mt dotProduct_self_eq_zero.1 hx)
        have h2 := Real.sqrt_pos.2 h1
        refine ⟨(√(x ⬝ᵥ x))⁻¹ • x, ?_, fun _ => ⟨√(x ⬝ᵥ x), h2, (smul_inv_smul₀ h2.ne' x).symm⟩⟩
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
          Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']
    choose v h1 h2 using h1
    exact ⟨fun q => v (G.field q), fun q => h1 _, fun q => h2 _⟩
  have hG0 (p : M) (hp : p ∈ N.stillLines z z') (hpa : ∀ i, p ∉ N.handle i '' closedBall 0 a₀) :
      ∀ᶠ q in 𝓝 p, ∃ k : ℝ, 0 < k ∧ G.field q = k • v₀ q := by
    have h1 : G.field p ⬝ᵥ G.field p = 1 :=
      hcurve.dotProduct_self (0, p) ⟨hp, fun j r hr hr1 h => by
        refine hpa j ⟨_, ?_, h⟩
        have h1 : r < a₀ := not_le.1 fun h => (hH'.speed_eq ▸ hr1).ne (hH.speed_eq r h)
        have h2 := norm_spacePoint_sq ((r : ℂ), 0)
        simp at h2
        rw [mem_closedBall_zero_iff]
        nlinarith [norm_nonneg (spacePoint ((r : ℂ), 0))]⟩
    have h2 : G.field p ≠ 0 := fun h => by simp [h] at h1
    filter_upwards [G.contMDiff.continuous.continuousAt.eventually_ne h2] with q hq using hGv q hq
  choose F₁ E₁ R m c' A₁ A₁' Q hS using fun i => hstrip i (N := N) (α := α) hμ0
    (hμi i).2 hH' hB hA (hguided.mono hμ0 (le_max_left _ _) (min_le_right _ _) hμη)
    (fun j p => by simp [AlignedField.guide, edgeGuide, edgeCurve]) hv₀ hG0 hα
    (by linarith [hα₁ i, le_abs_self (α + α₁)])
  obtain ⟨y₀, y₁, y₂, y₃, hS⟩ : ∃ y₀ y₁ y₂ y₃ : Fin g → ℝ, ∀ i, N.IsStillStrip v₀ z z' a₀ b₁ i (J i)
      (K₂ i) κ α (u i) (F₁ i) (E₁ i) (R i) (m i) (c' i) (A₁ i) (A₁' i) (Q i) (y₀ i) (y₁ i) (y₂ i)
      (y₃ i) := ⟨_, _, _, _, fun i => (hS i).1⟩
  -- the strips of the lines that slide
  have hmove (i : Fin g) : ∃ κ' > 0, ∀ c : ℝ → ℝ, ContDiff ℝ ∞ c →
      (∀ t, c t ∈ Icc 0 1 ∧ |deriv c t| ≤ κ' ∧ |deriv (deriv c) t| ≤ κ') →
      let F₂ (x : ℂ) : ℝ × M := ((F₁ i x).1, Θ (c (F₁ i x).1) ((Θ s₁).symm (F₁ i x).2))
      ∀ {v' : ℝ → M → Fin 3 → ℝ}, (∀ t y, v' t y ⬝ᵥ v' t y = 1) →
      (∀ x : ℂ, x.re ∈ Ioo (y₁ i - 8 * μ) (1 - y₂ i + 8 * μ) → ∀ᶠ p in 𝓝 (F₂ x), ∃ k : ℝ, 0 < k ∧
        (Γ (c p.1) (deriv c p.1)).field p.2 = k • v' p.1 p.2) →
      ∃ (E₂ : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (R₂ : Set ℝ) (m₂ c₂ : ℂ → ℝ) (A₂ A₂' Q₂ : ℂ → ℂ →L[ℝ] ℂ),
        IsWalledStrip (K 0).isFrame v' (max K' 1) κ α (4 * μ) (conj (u i) / u i) F₂ E₂ R₂ m₂ c₂ A₂
          A₂' Q₂ (y₀ i) (y₁ i) (y₂ i) (y₃ i) := by
    by_cases hj : j = .inl i ∨ j = .inr (J i)
    · obtain ⟨κ', hκ', h1⟩ := hslide i hμ0 hε hκ hδ.1 hB' (by rwa [hH'.radius_eq]) hA hline hK hs hζ
        hn hZ hΓ hj (hS i) hv₀ hG0
      refine ⟨κ', hκ', fun c hc hc' => ?_⟩
      intro F₂ v' hv' hv
      obtain ⟨E₂, R₂, m₂, c₂, A₂, A₂', Q₂, h2, -⟩ := h1 c hc hc' hv' hv
      exact ⟨E₂, R₂, m₂, c₂, A₂, A₂', Q₂, h2.mono ((hK' i).trans (le_max_left _ _)) (by positivity)
        hκ.le⟩
    · rw [not_or] at hj
      have h1 : P (.inl i) (z' (.inl i)) ≠ c.symm 0 := fun h =>
        (hP (.inl i)).2.2 (z' (.inl i)) (by simpa using hδ₀) ⟨0, by simp, h.symm⟩
      refine ⟨1, one_pos, fun c hc hc' => ?_⟩
      intro F₂ v' hv' hv
      have h2 := hK.isWalledStrip_of_ne hs hμ0 hδ.1 hε hB' hA hline hζ hn hnB hZ hΓ (hS i)
        (by linarith [hH.one_le]) h1 hj.1 hj.2 hv₀ hG0 c hv' hv
      exact ⟨_, _, _, _, _, _, _, h2.mono ((hK₃ i).trans ((hK' i).trans (le_max_left _ _)))
        (by positivity) hκ.le⟩
  choose κ₁ hκ₁ hmove using hmove
  obtain ⟨κ', hκ', hκ'0⟩ :=
    ((eventually_all.2 fun i => Ioc_mem_nhdsGT (hκ₁ i)).and self_mem_nhdsWithin).exists
  refine ⟨κ', hκ'0, fun c hc hc' => ?_⟩
  intro X v hv hXv
  -- the ring of the handle in which the line moves
  set D : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | √(p 0 ^ 2 + p 1 ^ 2) ∈ Icc (H'.radius (3 / 4)) (H'.radius (d - 3 / 4)) ∧ |p 2| ≤ 1}
  have hDB : D ⊆ ball 0 B := fun p hp => by
    have h1 : √(p 0 ^ 2 + p 1 ^ 2) < H'.radius d := hp.1.2.trans_lt (hR (by linarith))
    have h2 := Real.sq_sqrt (show 0 ≤ p 0 ^ 2 + p 1 ^ 2 by positivity)
    have h3 := Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2)
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by linarith),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [(sq_le_one_iff_abs_le_one _).2 hp.2]
  have hD0 (k) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedBall 0 (H'.radius 0)) :
      N.handle k p ∉ N.handle j '' D := by
    rintro ⟨q, hq, hqp⟩
    have hpB := closedBall_subset_ball hB0 hp
    obtain rfl | hkj := eq_or_ne k j
    · obtain rfl := (N.handle k).injOn (hsource (hDB hq) k) (hsource hpB k) hqp
      refine (hR (show (0 : ℝ) < 3 / 4 by norm_num)).not_ge (hq.1.1.trans (le_trans ?_
        (mem_closedBall_zero_iff.1 hp)))
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      exact Real.sqrt_le_sqrt (by simp [sq_nonneg])
    · exact disjoint_left.1 (N.disjoint hkj) (.inl ((N.handle k).map_source (hsource hpB k)))
        (.inl (hqp ▸ (N.handle j).map_source (hsource (hDB hq) j)))
  have hball {r R : ℝ} (hr : r ∈ Icc 0 R) : spacePoint ((r : ℂ), 0) ∈ closedBall 0 R := by
    have h1 := norm_spacePoint_sq ((r : ℂ), 0)
    simp at h1
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (spacePoint ((r : ℂ), 0)), hr.1, hr.2]
  have hpart : E.part H' ⊆ D := fun p hp =>
    ⟨⟨(hR.monotone (by linarith [hE.one_le])).trans hp.1.1,
      hp.1.2.trans (hR.monotone (by linarith [hE.le_sub]))⟩, hp.2⟩
  -- what does not move
  have hrest {x : M} (hx : x ∉ N.handle j '' D) (t : ℝ) : Θ t x = x :=
    (hK.eq_of_notMem x fun h => hx (image_mono hpart h)).1 t
  have hfix {y : M} (hy : y ∉ N.handle j '' D) (t : ℝ) : Θ t ((Θ s₁).symm y) = y :=
    (congrArg (Θ t) ((Θ s₁).toEquiv.symm_apply_eq.2 (hrest hy s₁).symm)).trans (hrest hy t)
  have hfix' {y : M} {t : ℝ} (hy : Θ t ((Θ s₁).symm y) ∉ N.handle j '' D) :
      Θ t ((Θ s₁).symm y) = y := by
    have h1 := (Θ t).injective (hrest hy t)
    rw [h1] at hy ⊢
    exact (hrest hy s₁).symm.trans ((Θ s₁).apply_symm_apply y)
  have hev {y : M} (hy : y ∈ N.stillLines z z') (hy' : y ∉ N.handle j '' D) :=
    hK.eventually_field_eq hδ.1 ⟨hε.1, by linarith [hε.2]⟩ hBd hA hline hs hn hζ hnB hZ hΓ hy hy'
  have ha₀ : a₀ < H'.radius 0 := by linarith [hH.add_le, hH.lt, hH.nine_le]
  have hv' {y : M} (hy : y ∈ N.stillLines z z') (hya : ∀ i, y ∉ N.handle i '' closedBall 0 a₀)
      (t : ℝ) : ∀ᶠ x : ℝ × M in 𝓝 (t, Θ (c t) ((Θ s₁).symm y)), ∃ r : ℝ, 0 < r ∧
        (Γ (c x.1) (deriv c x.1)).field x.2 = r • v x.1 x.2 := by
    refine hXv _ ⟨y, hy, rfl⟩ fun k => ?_
    rintro ⟨p, hp, hpy⟩
    have h1 := hD0 k (closedBall_subset_closedBall ha₀.le hp)
    dsimp only at hpy
    rw [hpy] at h1
    exact hya k ⟨p, hp, hpy.trans (hfix' h1)⟩
  have hq (i : Fin g) := hmove i c hc (fun t => ⟨(hc' t).1, (hc' t).2.1.trans (hκ' i).2,
    (hc' t).2.2.trans (hκ' i).2⟩) hv fun x hx => hv' ((hS i).mem_stillLines x hx).2.1
      ((hS i).mem_stillLines x hx).2.2.2 _
  choose E' R' m₁ m₂ A₂ A₂' Q' hq using hq
  refine ⟨fun k r hr s => ?_, fun i => conj (u i) / u i, _, E', R', m₁, m₂, A₂, A₂', Q', y₀, y₁, y₂,
    y₃, fun i => ⟨(hθ i).2, hq i, fun x hx => ?_⟩, ?_⟩
  · have hr' : r ∈ Icc 0 (H'.radius 0) := ⟨by linarith [hr.1, hH.one_le], by linarith [hr.2]⟩
    have h1 := hD0 k (hball hr')
    have h2 : N.handle k (spacePoint (r, 0)) ∈ N.stillLines z z' := .inr ⟨k, r, hr', rfl⟩
    have h3 := hv' h2 (fun i => N.axis_notMem_ball (by linarith [hH.one_le])
      ⟨hr.1, by linarith [hr.2]⟩ i k) s
    have h4 := hguided.eventually_field_eq_axis hμ0 hB0 k hr'
    rw [hfix h1] at h3
    refine ⟨⟨_, h2, hfix h1 _⟩, ?_⟩
    filter_upwards [h3, (continuous_snd.tendsto (s, N.handle k (spacePoint (r, 0)))).eventually h4,
      (continuous_snd.tendsto (s, N.handle k (spacePoint (r, 0)))).eventually (hev h2 h1)] with
      x ⟨r', hr0, hr1⟩ h5 h6
    exact ⟨h6.1, r', hr0, by rw [← hr1, (h6.2 _).2, h5 0]⟩
  · obtain ⟨h1, h2, -, h3⟩ := (hS i).mem_stillLines x (by convert hx using 2 <;> ring)
    refine ⟨⟨_, h2, rfl⟩, ?_, fun k => ?_⟩
    · dsimp only
      rw [h1, abs_mul, abs_of_pos (show 0 < 1 - 2 * ε by linarith [hε.2])]
      nlinarith [abs_nonneg x.im, hε.2]
    · rintro ⟨p, hp, hpy⟩
      have h4 := hD0 k (closedBall_subset_closedBall ha₀.le hp)
      dsimp only at hpy
      rw [hpy] at h4
      exact h3 k ⟨p, hp, hpy.trans (hfix' h4)⟩
  · rintro ⟨t, y'⟩ ⟨y, hy, hyp⟩
    dsimp only at hyp
    subst hyp
    obtain ⟨i₀⟩ : Nonempty (Fin g) := j.elim (fun i => ⟨i⟩) fun i => ⟨i⟩
    have h1 (q) : q ∈ points z ↔ ∃ i, q = P (.inl i) (z' (.inl i)) := by
      refine (hmem (.inl i₀) q).trans ⟨?_, fun ⟨i, hi⟩ => ⟨.inl i, rfl, hi⟩⟩
      rintro ⟨i | i, hi, hq⟩
      · exact ⟨i, hq⟩
      · norm_num [zeroSign] at hi
    have h2 := AlignedField.exists_eq_of_mem_stillLines_of_strips hμ0 (by linarith) hε hJs h1 hS hy
      t
    have hb₁ : b₁ < H'.radius 0 := by linarith [hH.nine_le]
    refine ⟨?_, h2.imp ?_ ?_⟩
    · by_cases h3 : Θ (c t) ((Θ s₁).symm y) ∈ N.handle j '' D
      · obtain ⟨p, hp, hpy⟩ := h3
        exact hN j _ (hpy ▸ (N.handle j).map_source (hsource (hDB hp) j))
      rw [hfix' h3]
      obtain ⟨k, r, hr, rfl⟩ | ⟨i, x, hx, hxy⟩ := h2
      · exact hN k _ ((N.handle k).map_source (hsource (closedBall_subset_ball (hb₁.trans hB0)
          (hball hr)) k))
      · have h4 := ((hS i).mem_stillLines x ⟨by linarith [hx.1, (hS i).left.le],
          by linarith [hx.2, (hS i).right.le]⟩).2.2.1
        rw [hxy] at h4
        norm_num [h4]
    · rintro ⟨k, r, hr, rfl⟩
      exact ⟨k, r, hr, (hfix (hD0 k (hball ⟨hr.1, hr.2.trans hb₁.le⟩)) _).symm⟩
    · rintro ⟨i, x, hx, hxy⟩
      exact ⟨i, x, hx, by simp only [hxy]⟩

/-- **Along the surface of lines that slide** the linearised equation can be solved, for slow
clocks. The bound does not depend on the height of the barriers. -/
theorem exists_isInvertible_slide (hD : IsPlugDiagram a b c T)
    (hz : z ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hw : 0 < w) (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ₀ → P j z ∉ c.symm '' closedBall 0 1)
    {z' : Fin g ⊕ Fin g → ℝ} (hz' : ∀ j, P j (z' j) ∈ points z) (j : Fin g ⊕ Fin g)
    (E : ℝ → Slide) :
    ∃ l₀ d₀ : ℝ, ∀ {d : ℝ} {H : Handle w d} {l a₀ a₁ b₁ : ℝ}, d₀ ≤ d → H.HasLongRay l a₀ a₁ b₁ →
      l₀ ≤ l → ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {ε δ : ℝ},
      ε ∈ Ioc 0 (1 / 4) → δ ∈ Ioc 0 δ₀ → (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
        F.toExactField.IsProductAt F.height F.page x ∧
          F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1) →
      (∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2) →
      ∃ K₂, ∃ t > 0, ∀ {A : Set M} {H' : Handle w d} {B : ℝ}, IsClosed A → H.IsRaised H' a₁ b₁ →
        t⁻¹ ≤ ∫ x in a₁..b₁, H'.rate x → H.radius (d + 1) + 1 ≤ B →
        (∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B) →
        (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
        ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ {N : AlignedField F A H' P ν ε δ μ B},
          (∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖) →
          (∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
            N.line j (r, t) = N.handle j p → p 2 = 0) → ∀ {G : ExactField o},
          N.IsStill η z' G → ∀ {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o},
          N.IsSlide j (E d) Θ K → ∀ {s₁ : ℝ}, s₁ ∈ Icc 0 1 → N.IsStillAt j (E d) K z z' G s₁ →
          ∀ (hFK : ∀ y ∈ F.short.image F.short.radius, ∀ k, (K 0).frame k y = F.frame k y)
            {n : ℂ × ℝ → M} {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ} {Γ : ℝ → ℝ → ExactField o},
          ζ ∈ Ioc 0 (1 / 4) → (n = fun p => N.neck j (p.1 + (E d).curve (0, p.2), p.2)) →
          IsSlidingLine K Θ Z n (E d).first (E d).last ζ →
          IsSpeedFamily K Θ Z n (E d).first (E d).last ζ Γ →
          ∃ κ' > 0, ∀ c : ℝ → ℝ, ContDiff ℝ ∞ c →
            (∀ t, c t ∈ Icc 0 1 ∧ |deriv c t| ≤ κ' ∧ |deriv (deriv c) t| ≤ κ') →
          ∀ {u : (y : M) → TangentSpace (𝓡 3) y} {St : StillSet (K 0).isFrame u (Fin g ⊕ Fin g)}
            {χ : Fin g ⊕ Fin g → M → ℝ} {V W : Set M} {v : ℝ → M → Fin 3 → ℝ} {h : ℝ → M → ℝ}
            {ρ : ℝ} {hρ : 0 < ρ} {hρF : ρ ≤ F.short.radius} {k : ℕ} {σ : ℝ → M → ℍ[ℝ]},
          let X := {p : ℝ × M | p.2 ∈ (fun y => Θ (c p.1) ((Θ s₁).symm y)) '' N.stillLines z z'}
          (∀ t, (Γ (c t) (deriv c t)).IsFilled V (v t) (h t)) → IsOpen W → St.carrier ⊆ W →
          (∀ p ∈ X, p.2 ∈ W → ∃ j, ∃ r ∈ Icc 0 a₀, N.handle j (spacePoint (r, 0)) = p.2) →
          (∀ j, ∀ r ∈ Icc 0 (a₀ + l), ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1) →
          let T' (_ : Unit) : LinearTube (K 0).frame := (F.short.congr hFK).shrink hρ hρF
          St.HasSurface v h T' (fun _ => k) (fun _ => k) (fun _ => k) (fun _ => F.short.rotation 0)
            V X (fun _ _ _ => 0) (fun _ _ _ => 0) σ →
          St.IsInvertibleWith χ v T' (fun _ => k) (fun _ => k) (fun _ => k) σ ![] ![] K₂ := by
  obtain ⟨C, hC, hray⟩ := exists_isInvertiblePart_of_wall M
  obtain ⟨d₀, hstrip⟩ := exists_strips_slide (M := M) (o := o) (ι := ι) (L := L) hD hz hw hδ₀ hP hz'
    j
  refine ⟨512 * g * C + 1, d₀, fun {d H l a₀ a₁ b₁} hd hH hl {thin F ε δ} hε hδ hF hshort => ?_⟩
  by_cases hE : (E d).IsFlat w d
  swap
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ => ⟨1, one_pos, fun _ _ =>
      .of_forall fun _ _ _ _ _ _ _ _ hK => absurd hK.isFlat hE⟩⟩
  obtain ⟨K', θ, hK', hθ, hstrip⟩ := hstrip hd hH hE hε hδ hF
  obtain ⟨κ, hκ, C', α, r₀, hC', hα, hr₀, hpart⟩ := exists_isInvertiblePart_of_strip M hK' hθ
    (show (0 : ℝ) < 1 / (32 * (g + 1)) by positivity)
  obtain ⟨K₁, hK₁⟩ := F.exists_isInvertibleWith (by linarith [hD.lt]) hshort
  obtain ⟨t, ht, hstrip⟩ := hstrip κ α hκ hα
  refine ⟨g * C' + 2 * g * C + K₁, t, ht, fun {A H' B} hAc hH' ht' hB hneck hA => ?_⟩
  obtain ⟨η₁, hη₁, hstrip⟩ := hstrip hAc hH' ht' hB hneck hA
  refine ⟨η₁, hη₁, fun η hη => ?_⟩
  filter_upwards [hstrip η hη, Ioc_mem_nhdsGT (div_pos hr₀ four_pos), Ioc_mem_nhdsGT one_pos] with
    μ hμ hμr hμ1 N hN hline G hG Θ K hK s₁ hs₁ hs hFK n Z ζ Γ hζ hn hZ hΓ
  obtain ⟨κ', hκ', hstrip⟩ := hμ hN hline hG hK hs₁ hs hζ hn hZ hΓ
  refine ⟨κ', hκ', fun c hc hc' {u St χ V W v h ρ hρ hρF k σ} => ?_⟩
  intro X hGV hW hSW hXW hχ T' hσ
  have hμ0 := hμ1.1
  have hl0 := hH.nine_le
  have hBl : b₁ + l < B := by
    have h1 := H.strictMono_radius (a := 0) (b := d + 1) (by linarith [hE.one_le, hE.lt, hE.le_sub])
    linarith [hH.add_le_tubeLength, H.tubeLength_le_core, H.le_radius 0 le_rfl]
  -- the surface near the zeros
  have hW' (p : ℝ × M) (hp : p ∈ X) (h : ∀ k, p.2 ∉ N.handle k '' closedBall 0 a₀) : p.2 ∉ W :=
    fun h1 => by
      obtain ⟨i, r, hr, h2⟩ := hXW p hp h1
      refine h i ⟨_, ?_, h2⟩
      have h3 := norm_spacePoint_sq ((r : ℂ), 0)
      simp at h3
      rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg (spacePoint ((r : ℂ), 0)), hr.1, hr.2]
  obtain ⟨hax, q, F', E', R, m, m', A₁, A₁', Q, y₀, y₁, y₂, y₃, hq, hcov⟩ :=
    hstrip c hc hc' hσ.dotProduct_self fun p hp hpa => by
      filter_upwards [continuousAt_snd.eventually_mem (hσ.isClosed.isOpen_compl.mem_nhds fun h1 =>
        hW' p hp hpa (hSW (interior_subset (hσ.subset_interior h1))))] with x hx
      exact ⟨_, (hGV x.1).pos _, (hGV x.1).field_eq _ hx⟩
  -- the strips
  have h1 (i) := hpart (u := u) (X := {p ∈ X | p.2 ∉ W}) (by linarith) (by linarith [hμr.2])
    (hq i).1 (hq i).2.1 fun ζ hζ => ⟨⟨((hq i).2.2 ζ hζ).1, hW' _ ((hq i).2.2 ζ hζ).1
      ((hq i).2.2 ζ hζ).2.2⟩, ((hq i).2.2 ζ hζ).2.1⟩
  -- the rays
  have h2 (k) := (N.isScaled k).exists_isSurfaceChart_ray (he := (K 0).isFrame) (x₀ := a₀)
    (x₁ := b₁ + l) (by obtain h1 | h1 := zeroSign_eq k <;> simp [h1]) hμ0 hσ.dotProduct_self
    (by linarith [hH.one_le]) (by rw [hH'.tubeLength_eq]; linarith [hH.add_le_tubeLength]) hBl.le
    (fun r hr => by rw [hH'.speed_eq]; exact hH.speed_eq r hr.1.le) fun r hr s => (hax k r hr s).2
  choose E₂ hE₂ using h2
  have hrW (k) {r : ℝ} (hr : r ∈ Ioo a₀ (b₁ + l)) (s : ℝ) :
      (s, N.handle k (spacePoint (r, 0))) ∈ {p ∈ X | p.2 ∉ W} :=
    ⟨(hax k r hr s).1, hW' _ (hax k r hr s).1 fun i => N.axis_notMem_ball (by linarith [hH.one_le])
      ⟨hr.1, hr.2.trans hBl⟩ i k⟩
  have h3 (k) := hray (u := u) (X := {p ∈ X | p.2 ∉ W}) (m₀ := μ⁻¹) (r := μ * (l / 4))
    (m := fun x => H'.rate (x / μ) / μ) (by obtain h1 | h1 := zeroSign_eq k <;> simp [h1])
    ((one_le_inv₀ hμ0).2 hμ1.2) (by positivity)
    ((H'.isRayProfile.contDiff_rate.comp (contDiff_id.div_const _)).div_const _)
    (fun x hx => by
      rw [inv_eq_one_div, ← hH.rate_eq (x / μ) ⟨(le_div_iff₀' hμ0).2 hx.1.le,
        (div_le_iff₀' hμ0).2 hx.2.le⟩]
      exact div_le_div_of_nonneg_right (hH'.rate_le _) hμ0.le) (hE₂ k) fun z hz => ⟨rfl, by
        rw [← ofReal_div]
        exact hrW k ⟨(lt_div_iff₀' hμ0).2 hz.1, (div_lt_iff₀' hμ0).2 hz.2⟩ _⟩
  have hE' : μ⁻¹ * (μ * (l / 4)) = l / 4 := inv_mul_cancel_left₀ hμ0.ne' _
  simp only [hE'] at h3
  -- the cover
  have h4 := IsInvertiblePart.iUnion (ι := Fin g ⊕ Fin g ⊕ Fin g) (K := Sum.elim (fun _ => C')
    fun _ => C) (δ := Sum.elim (fun _ => 1 / (32 * (g + 1))) fun _ => C / (l / 4))
    (he := (K 0).isFrame) (u := u) (v := v) (X := {p ∈ X | p.2 ∉ W})
    (E := Sum.elim (fun i => F' i '' {z | z.re ∈ Ioo (y₀ i) (1 - y₃ i)}) fun k => _)
    (by rintro (i | k) <;> constructor <;> dsimp <;> positivity) (Sum.rec h1 h3)
  have hl1 : 0 ≤ (g : ℝ) * C := by positivity
  have h5 : ∑ i, (Sum.elim (fun _ => C') fun _ => C : Fin g ⊕ Fin g ⊕ Fin g → ℝ) i =
      g * C' + 2 * g * C := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Nat.cast_add, nsmul_eq_mul]
    ring
  have h6 : ∑ i, (Sum.elim (fun _ => 1 / (32 * (g + 1))) fun _ => C / (l / 4) :
      Fin g ⊕ Fin g ⊕ Fin g → ℝ) i ≤ 1 / 16 := by
    have h1 : (g : ℝ) * (1 / (32 * (g + 1))) ≤ 1 / 32 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : (2 * g : ℝ) * (C / (l / 4)) ≤ 1 / 32 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Nat.cast_add, nsmul_eq_mul]
    linarith
  have h7 := h4.mono (Finset.sum_nonneg (by rintro (i | k) - <;> dsimp <;> positivity)) h5.le
    (Finset.sum_nonneg (by rintro (i | k) - <;> dsimp <;> positivity)) h6
  refine hK₁ hFK hW hSW (by positivity) h7 (fun p hp => ⟨(hcov p hp).1.le, ?_⟩) hσ
  obtain ⟨k, r, hr, hrp⟩ | ⟨i, ζ, hζi, rfl⟩ := (hcov p hp).2
  · obtain h7 | h7 := le_or_gt r (a₀ + l)
    · exact .inl ⟨k, hrp ▸ hχ k r ⟨hr.1, h7⟩⟩
    · have h8 := hrW k (r := r) ⟨by linarith, by linarith [hr.2]⟩ p.1
      rw [hrp] at h8
      refine .inr ⟨h8.2, mem_iUnion.2 ⟨.inr k, ⟨μ * r, p.1⟩, ⟨?_, ?_⟩, Prod.ext rfl ?_⟩⟩
      · nlinarith
      · nlinarith [hr.2]
      · dsimp only
        rw [← hrp, ← ofReal_div, mul_div_cancel_left₀ r hμ0.ne']
  · have h7 := (hq i).2.1
    have h8 := (hq i).2.2 ζ ⟨by linarith [h7.left.le, hζi.1], by linarith [h7.right.le, hζi.2]⟩
    exact .inr ⟨hW' _ h8.1 h8.2.2, mem_iUnion.2 ⟨.inl i, ζ, hζi, rfl⟩⟩

end SeibergWitten.HeegaardPlug
