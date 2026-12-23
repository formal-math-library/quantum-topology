/-
The surfaces of lines that slide consist of strips.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorCorner
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HasStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineInPlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideRigid
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideStripParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideStrips
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripRays
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceRoom

/-!
# The strips of the surfaces of slides

One line of a generator slides slowly in the neck of a handle. The surface of all lines consists of
strips between two handles. On the axes of the handles the strips are those of all discs.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_hasStrips`: **the surfaces of slides consist of strips**.
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Axis

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- The bound of a still strip may grow. -/
theorem AlignedField.IsStillStrip.mono {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ}
    {v : M → Fin 3 → ℝ} {a₀ b₁ K K' κ α : ℝ} {i j : Fin g} {u : ℂ} {F₁ : ℂ → ℝ × M}
    {E₁ : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {R : Set ℝ} {m c' : ℂ → ℝ} {A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ}
    {y₀ y₁ y₂ y₃ : ℝ}
    (h : N.IsStillStrip v y x a₀ b₁ i j K κ α u F₁ E₁ R m c' A₁ A₁' Q y₀ y₁ y₂ y₃) (hK : K ≤ K')
    (hμ : 0 < μ) (hκ : 0 ≤ κ) :
    N.IsStillStrip v y x a₀ b₁ i j K' κ α u F₁ E₁ R m c' A₁ A₁' Q y₀ y₁ y₂ y₃ :=
  { h with
    toIsWalledStrip := h.toIsWalledStrip.mono hK (by positivity) hκ
    norm_le := ⟨h.norm_le.1.trans hK, h.norm_le.2.trans hK⟩
    abs_le := fun k hk z h1 h2 =>
      (h.abs_le k hk z h1 h2).imp (·.trans (by gcongr)) (·.trans (by gcongr)) }

/-- Strips that agree on an axis. -/
theorem AlignedField.FollowsAxis.congr {Γ : EdgeAxis w d} {k : Fin g ⊕ Fin g} {u : ℂ} {x : ℝ}
    {F₁ F₂ : ℂ → ℝ × M} {E E₂ : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m c' m₂ c₂ : ℂ → ℝ}
    (h : N.FollowsAxis Γ k u x F₁ E m c')
    (h' : ∀ z : ℂ, x < (edgeCoord (zeroSign k) z).re → N.neckTime k z ≤ 0 →
      F₂ z = F₁ z ∧ m₂ z = m z ∧ c₂ z = c' z ∧ E₂ z = E z) : N.FollowsAxis Γ k u x F₂ E₂ m₂ c₂ := by
  intro z hz hz'
  obtain ⟨h1, h2, h3, h4⟩ := h' z hz hz'
  rw [h1, h2, h3, h4]
  exact h z hz hz'

variable [T2Space M] [RiemannSurface S]

/-- The points of the rays have the same distances on the axes. -/
private theorem rayPlace_eq (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)
    (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) :
    (N.axisPlace fun k => Function.invFun (s.axis o ι a b c T L k).point s.strip +
      (s.right - s.strip)) = N.rayPlace s s.right := by
  have h1 := s.hasLongRay_strip hs
  have h2 : s.right ≤ s.handle.tubeLength - 1 / 2 := by linarith [h1.add_le_tubeLength]
  funext k
  rw [N.rayPlace_eq_add s hs hw hd h2 (h1.lt.le.trans h2) k, AlignedField.rayPlace,
    AlignedField.axisPlace, AlignedField.axisPlace, div_div_eq_mul_div]
  ring

/-- On the axes of the handles the walls are bounded up to the barriers. -/
private theorem exists_abs_le (s : FineScale w d) (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) :
    ∃ C : ℝ, ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
      {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {k : Fin g ⊕ Fin g} {u : ℂ} {x : ℝ}
      {F₁ : ℂ → ℝ × M} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m c' : ℂ → ℝ}, 0 < μ → ε ∈ Ioc 0 (1 / 4) →
      s.handle.IsRaised H s.strip s.right →
      N.FollowsAxis (s.axis o ι a b c T L k) k u x F₁ E m c' →
      ∀ z : ℂ, x < (edgeCoord (zeroSign k) z).re →
        N.rayPlace s s.right k ≤ (edgeCoord (zeroSign k) z).re → N.neckTime k z ≤ 0 →
        |m z| ≤ C / μ ∧ |c' z| ≤ C / μ := by
  have h1 := s.isCommon_axis hs hw hd o ι a b c T L
  have hr : s.right ≤ s.handle.tubeLength - 1 / 2 := by
    linarith [(s.hasLongRay_strip hs).add_le_tubeLength]
  choose C hC using fun k => (h1.2 k).exists_abs_le
  obtain ⟨C₀, hC₀⟩ := Finite.exists_le C
  refine ⟨C₀, fun {thin F A H ε δ μ B N k u x F₁ E m c'} hμ hε hH h z hz hz' hz0 => ?_⟩
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have h2 : s.right ≤ (s.axis o ι a b c T L k).point (N.neckTime k z) := by
    rw [← N.point_rayPlace (s := s) hs hw hd (by linarith) hμ.ne' hr k]
    refine (h1.2 k).strictMono.monotone ?_
    rw [AlignedField.neckTime]
    gcongr
  obtain ⟨h3, h4⟩ := hC k H hH _ hz0 h2
  obtain ⟨-, h5, h6, -⟩ := h z hz hz0
  have key {t : ℝ} (ht : |t| ≤ C k) : |(1 - 2 * ε) / μ * t| ≤ C₀ / μ := by
    rw [abs_mul, abs_of_pos (div_pos hc hμ), div_mul_eq_mul_div]
    gcongr
    nlinarith [abs_nonneg t, hC₀ k, hε.1]
  refine ⟨h5 ▸ key h3, ?_⟩
  have h7 : |zeroSign k| = 1 := by rcases k with k | k <;> norm_num [zeroSign]
  rw [h6, abs_mul, abs_neg, h7, one_mul]
  exact key h4

end Axis

section Main

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {z : SymmetricProductSpace S g} {δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- The surface of a slide consists of strips, for one field of the plug. -/
private theorem exists_hasStrips (hD : IsPlugDiagram a b c T)
    (hz : z ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hw : 0 < w) (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ₀ → P j z ∉ c.symm '' closedBall 0 1)
    {z' : Fin g ⊕ Fin g → ℝ} (hz' : ∀ j, P j (z' j) ∈ points z) {τ : Fin g ≃ Fin g} {u : Fin g → ℂ}
    (hu : ∀ i, IsCorner P ν z' i (τ i) (u i)) (j : Fin g ⊕ Fin g) :
    ∃ d₀ : ℝ, ∀ {d : ℝ} (s : FineScale w d) {E : Slide}, d₀ ≤ d → 156 ≤ s.room → E.IsFlat w d →
      ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {ε δ : ℝ}, ε ∈ Ioc 0 (1 / 4) →
      δ ∈ Ioc 0 δ₀ → (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
        F.toExactField.IsProductAt F.height F.page x ∧
          F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1) →
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ κ > 0, ∃ α₀ : ℝ, ∀ {A : Set M} {H : Handle w d} {B : ℝ}, IsClosed A →
        s.handle.IsRaised H s.left s.right → α₀ ≤ ∫ t in s.left..s.right, H.rate t →
        s.handle.radius (d + 1) + 1 ≤ B →
        (∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w s.handle.radius p‖ < B) →
        (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
        ∃ η₁ > 0, ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ {N : AlignedField F A H P ν ε δ μ B},
          (∀ j, ∀ x ∈ (N.handle j).target, ‖F.winding x‖ = 1) →
          (∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
            N.line j (r, t) = N.handle j p → p 2 = 0) → ∀ {G : ExactField o},
          N.IsStill η z' G → ∀ {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o},
          N.IsSlide j E Θ K → ∀ {s₁ : ℝ}, s₁ ∈ Icc 0 1 →
          N.IsStillAt j E K z z' G s₁ → ∀ {n : ℂ × ℝ → M} {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ}
          {Γ : ℝ → ℝ → ExactField o}, ζ ∈ Ioc 0 (1 / 4) →
          (n = fun p => N.neck j (p.1 + E.curve (0, p.2), p.2)) →
          IsSlidingLine K Θ Z n E.first E.last ζ → IsSpeedFamily K Θ Z n E.first E.last ζ Γ →
          ∃ κ' > 0, ∀ c' : ℝ → ℝ, ContDiff ℝ ∞ c' →
            (∀ t, c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ κ' ∧ |deriv (deriv c') t| ≤ κ') →
          ∀ {v : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k : ℕ} {δ₁ η₁ K₂ : ℝ}
            (R : N.SolvableSurface (K 0).isFrame v G₁ G₂ k k 0 δ₁ η₁),
            R.IsSliding Γ Θ c' s₁ z z' K₂ → R.HasRoom s →
            ∃ (F₁ : Fin g → ℂ → ℝ × M) (E₁ : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (B₁ : Fin g → Set ℝ)
              (m₁ c₁ : Fin g → ℂ → ℝ) (A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ),
              R.HasStrips s K₀ κ ((∫ t in s.left..s.right, H.rate t) / 2) τ u F₁ E₁ B₁ m₁ c₁ A₁ A₁'
                Q ∧ ∀ r, ∃ ξ f, N.FollowLines (K 0).frame τ u z' (N.rayPlace s s.strip) ξ f F₁ E₁ m₁
                  c₁ A₁ A₁' Q {t | c' t = r ∧ deriv c' t = 0 ∧ deriv (deriv c') t = 0} := by
  obtain ⟨d₀, hstill⟩ := exists_isStill (o := o) (ι := ι) (L := L) hD hz hw hδ₀
    (fun j => ⟨(hP j).1, (hP j).2.1⟩) hz' one_pos one_pos
  refine ⟨max d₀ 3, fun {d} s {E} hd hs hE {thin F ε δ} hε hδ hF => ?_⟩
  have hd3 : 3 ≤ d := le_of_max_le_right hd
  have hcurve (i : Fin g) : P (.inl i) (z' (.inl i)) ∈ range (a i) :=
    ((hP (.inl i)).1.mem_iff _ (by simpa using hδ₀)).2 (by simp)
  have hH := s.hasLongRay_strip hs
  have hP' (j) : IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ → P j z ∉ c.symm '' closedBall 0 1 :=
    ⟨(hP j).1.mono hδ.2, (hP j).2.1.mono hδ.2, fun z hz => (hP j).2.2 z (hz.trans_le hδ.2)⟩
  obtain ⟨K₀, hK₀⟩ := hstill d (le_of_max_le_left hd) s.handle
  have hPc (i : Fin g) (h : P (.inl i) (z' (.inl i)) = c.symm 0) : False :=
    (hP' (.inl i)).2.2 (z' (.inl i)) (by simpa using hδ.1) ⟨0, by simp, h.symm⟩
  have hy (q : S) : q ∈ points z ↔ ∃ i, q = P (.inl i) (z' (.inl i)) := by
    obtain ⟨i₀⟩ : Nonempty (Fin g) := j.elim (fun i => ⟨i⟩) fun i => ⟨i⟩
    refine (hD.mem_points_iff hz hδ₀ (fun j => (hP j).1) hz' (.inl i₀) q).trans
      ⟨?_, fun ⟨i, hi⟩ => ⟨.inl i, rfl, hi⟩⟩
    rintro ⟨i | i, hi, hq⟩
    · exact ⟨i, hq⟩
    · norm_num [zeroSign] at hi
  have hO : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hPs (j) (z : ℂ) (hz : |z.im| < δ) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z) :=
    ⟨(hP' j).1.contMDiffOn.contMDiffAt (hO.mem_nhds hz), (hP' j).1.injective_mfderiv z hz⟩
  have hli (i : Fin g) := hD.linearIndependent hδ.1 (hP' (.inl i)).1 (hP' (.inr (τ i))).1 (hu i).eq
  have hr : s.strip ≤ s.handle.tubeLength - 1 / 2 := by
    linarith [hH.lt, hH.add_le_tubeLength, hH.nine_le]
  have h4 (i : Fin g) := exists_isStillStrip F (K := max K₀ 1) (κ := 1) (ℓ := min δ 1) hw
    (by linarith) (le_max_right _ _) one_pos (lt_min hδ.1 one_pos)
    (min_le_right _ _) (min_le_left _ _) s.handle hH.one_le (by linarith [hH.add_le, hH.nine_le])
    hH.lt (by linarith [hH.add_le_tubeLength, hH.nine_le])
    (s.isCommon_axis hs hw (by linarith) o ι a b c T L).2
    (fun k => (s.point_invFun hs hw (by linarith) hr k).1)
    (fun j z hz => ⟨(hPs j z hz).1, (hPs j z hz).2, (hP' j).2.2 z hz⟩) (fun j => (hP' j).1.eq_iff)
    (fun j => (hP' j).2.1) hε (fun x hx ht => (hF x hx ht).1) hz' (hu i).eq (hli i)
  choose u' K₂ α₀ hu' hK₂ hstrip using h4
  obtain rfl : u' = u := funext fun i =>
    hD.eq_of_isCorner hδ.1 (fun j => ⟨(hP' j).1, (hP' j).2.1⟩) (hu' i) (hu i)
  obtain ⟨K₁, hK₁⟩ := Finite.exists_le K₂
  obtain ⟨C₀, hC₀⟩ := exists_abs_le (M := M) (o := o) (S := S) (ι := ι) (a := a) (b := b) (c := c)
    (T := T) (L := L) (P := P) (ν := ν) s hs hw (by linarith)
  obtain ⟨K', hK', hslide⟩ := AlignedField.IsSlide.exists_areStrips (M := M) (o := o) (S := S)
    (ι := ι) (a := a) (b := b) (c := c) (thin := thin) (T := T) (L := L) hE
    ((le_max_right K₁ 1).trans (le_max_left _ (4 * C₀)))
  refine ⟨K', ((le_max_right K₁ 1).trans (le_max_left _ _)).trans hK', fun κ hκ => ?_⟩
  choose μ₀ hμ₀ hstrip using fun i => hstrip i κ hκ
  obtain ⟨α₁, hα₁⟩ := Finite.exists_le α₀
  refine ⟨2 * |α₁|, fun {A H B} hAc hH' ht hB hneck hA => ?_⟩
  -- the barrier
  have hlr := s.hasLongRay
  have hsl : s.strip ≤ s.left := by
    rw [FineScale.strip]
    linarith [hlr.add_le]
  obtain ⟨α, hα⟩ : ∃ α, α = (∫ t in s.left..s.right, H.rate t) / 2 := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by linarith [abs_nonneg α₁]
  have hαi (i : Fin g) : α + α₀ i ≤ ∫ t in s.strip..s.right, H.rate t := by
    have h1 := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume) hsl hlr.lt.le
      le_rfl (.of_forall fun t => by
        have := H.isRayProfile.deriv_mem_Icc t
        simp only [Pi.zero_apply]
        linarith [this.1, this.2])
      (H.isRayProfile.contDiff_rate.continuous.intervalIntegrable s.strip s.right)
    linarith [hα₁ i, le_abs_self α₁]
  rw [← hα]
  have hH'' := hH'.mono hsl le_rfl
  obtain ⟨η₁, hη₁, hs'⟩ := hK₀ H hH'.stretch_eq hH'.radius_eq thin F A ε δ B hδ hB
  refine ⟨η₁, hη₁, fun η hη => ?_⟩
  have hμη : ∀ᶠ μ : ℝ in 𝓝[>] 0, 2 * max K₀ 1 * μ < η :=
    (by fun_prop : Continuous fun μ : ℝ => 2 * max K₀ 1 * μ).continuousWithinAt.eventually_lt_const
      (by simpa using hη.1)
  filter_upwards [hs' η hη, self_mem_nhdsWithin, eventually_all.2 fun i => Ioc_mem_nhdsGT (hμ₀ i),
    hμη] with μ hμ (hμ0 : 0 < μ) hμi hμη N hN hline G hG Θ K hK s₁ hs₁ hst n Z ζ Γ hζ hn hZ hΓ
  obtain ⟨ξ, V, hguided, -, hξ⟩ := (hμ N).2 G hG
  obtain rfl : ξ = fun j => (N.guide j fun _ => z' j).curve := by
    funext j p
    rw [(hξ j p.1 p.2).2]
    simp [AlignedField.guide, edgeGuide, edgeCurve]
  have hB' : H.radius (d + 1) + 1 ≤ B := by rwa [hH'.radius_eq]
  have hR := H.strictMono_radius
  have hB0 : H.radius 0 < B := by linarith [hR (show 0 < d + 1 by linarith)]
  -- the direction of the static field
  obtain ⟨v₀, hv₀, hG0⟩ := hguided.exists_stillDirection hD hAc
    (fun q hq hqt => ⟨hA q hq hqt, (hF q hq hqt).1⟩) hz one_pos hμ0 ⟨hε.1, by linarith [hε.2]⟩
    (by linarith) hB' (fun r hr => hH'.speed_eq ▸ hH.speed_eq r hr)
  choose F₁ E₁ R₁ m c₁ A₁ A₁' Q hS hax using fun i => hstrip i (N := N) (α := α) hμ0
    (hμi i).2 hH'' hB hA (hguided.mono hμ0 (le_max_left _ _) (min_le_right _ _) hμη)
    (fun j p => by simp [AlignedField.guide, edgeGuide, edgeCurve]) hv₀ hG0 hα0 (hαi i)
  have hplace : (N.axisPlace fun k => Function.invFun (s.axis o ι a b c T L k).point s.strip +
      (s.strip - s.strip)) = N.rayPlace s s.strip := by
    simp [AlignedField.rayPlace]
  simp only [rayPlace_eq N s hs hw (by linarith), hplace] at hS hax
  replace hS (i : Fin g) := (hS i).mono
    (((hK₁ i).trans (le_max_left K₁ 1)).trans (le_max_left _ (4 * C₀))) hμ0 hκ.le
  obtain ⟨κ', hκ', hmove⟩ := hslide (y₀ := N.rayPlace s s.right) (y₁ := N.rayPlace s s.strip) hμ0 hε
    hκ hδ.1 (by linarith [hH.one_le]) hB' (by rwa [hH'.radius_eq]) hA hline hK hst hζ hn hZ hΓ
    hPc
    (fun i i' h => by_contra fun h' => disjoint_left.1 (hD.isCurveFamily_lower.disjoint h')
      (hcurve i) (Set.mem_of_eq_of_mem h (hcurve i')))
    hS hv₀ hG0
  refine ⟨κ', hκ', fun c' hc hc' {v G₁ G₂ k δ₁ η₂ K₃} R hRs hroom => ?_⟩
  have hBd : H.radius d + 1 ≤ B := by linarith [hR (show d < d + 1 by linarith)]
  obtain ⟨h4, h5, h6, h7, h8⟩ := hRs.mem_surface hK hs hH' hw (by linarith) hμ0 hδ.1 hε hBd hA hN hy
    hPc hS hax
  obtain ⟨W, -, hSW, hW⟩ := hroom.exists_isOpen
  obtain ⟨E₂, R₂, m₂, c₂, A₂, A₂', Q₂, h1, h3, h2, hrest⟩ := hmove c' hc hc'
    (fun t y => (R.isFilled t).dotProduct_self y) fun i x hx => by
      obtain ⟨h1, -, -, h2⟩ := h4 i x hx
      have h3 : Θ (c' (F₁ i x).1) ((Θ s₁).symm (F₁ i x).2) ∉ R.ends := fun h3 => by
        obtain ⟨k, r, hr, h4⟩ := hW _ h1 (hSW (interior_subset (R.hasSurface.subset_interior h3)))
        refine h2 k ⟨_, ?_, h4⟩
        have h5 := norm_spacePoint_sq ((r : ℂ), 0)
        simp at h5
        rw [mem_closedBall_zero_iff]
        nlinarith [norm_nonneg (spacePoint ((r : ℂ), 0)), hr.1, hr.2]
      filter_upwards [continuousAt_snd.eventually_mem
        ((R.isFilled 0).isClosed.isOpen_compl.mem_nhds h3)] with p hp
      rw [← hRs.field_eq]
      exact ⟨_, (R.isFilled p.1).pos _, (R.isFilled p.1).field_eq _ hp⟩
  have hneg (k : Fin g ⊕ Fin g) : N.rayPlace s s.strip k < 0 := by
    have h4 := (s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) hs hw
      (by linarith) hr k).2
    refine div_neg_of_neg_of_pos ?_ (by linarith [hε.2])
    nlinarith [N.lt_delay k]
  have hlt (k : Fin g ⊕ Fin g) : N.rayPlace s s.strip k < N.rayPlace s s.right k := by
    rw [N.rayPlace_eq_add s hs hw (by linarith) (r := s.right)
      (by linarith [hH.add_le_tubeLength]) hr]
    have h1 : 0 < 1 - 2 * ε := by linarith [hε.2]
    exact lt_add_of_pos_right _ (div_pos (sub_pos.2 hH.lt) (by positivity))
  have hu0 (i : Fin g) : u' i ≠ 0 := fun h => (hu i).im_ne_zero (by simp [h])
  refine ⟨_, E₂, R₂, m₂, c₂, A₂, A₂', Q₂, { h1 with
    ne_zero := hu0
    mem_surface := h4
    notMem_handle := h5
    notMem_closedBall := h6
    exists_eq := h7
    mem_slab := fun i x hx => ?_
    term_eq_zero := fun i x hx => ?_
    abs_le := fun i x hx => ?_
    frame_eq := ?_
    followsAxis := fun i k hk => (hax i k hk).congr fun x hx hx0 => ?_ },
    hrest fun k => (hP k).2.1.add_period⟩
  · have h9 : (F₁ i x).2 = F.page (P (.inl i) (z' (.inl i)), 2 - ε - (1 - 2 * ε) * x.re) := by
      rw [(hS i).page x hx]
      refine congrArg (fun t : ℝ => F.page (P (.inl i) (z' (.inl i)), t)) ?_
      simp
      ring
    have h10 : 0 < 1 - 2 * ε := by linarith [hε.2]
    have h11 : (1 - 2 * ε) * x.re ∈ Icc 0 (1 - 2 * ε) :=
      ⟨mul_nonneg h10.le hx.1, mul_le_of_le_one_right h10.le hx.2⟩
    have h12 := (congrArg Prod.snd (h8 i x hx)).trans h9
    dsimp only at h12 ⊢
    rw [h12]
    exact F.mem_slab ⟨le_rfl, le_rfl⟩ (F.winding_page _ (PlugField.mem_page_source_of_mem_Ioo
      (hPc i) ⟨by linarith [h11.2, hε.1], by linarith [h11.1, hε.1]⟩))
  · -- over the page
    have h4 (hk : j = .inl i ∨ j = .inr (τ i)) : N.neckTime j x ∉ Icc (3 / 4) (d - 3 / 4) := by
      have h4 : 0 ≤ (edgeCoord (zeroSign j) x).re := by
        rcases hk with rfl | rfl <;> norm_num [edgeCoord, zeroSign] <;> linarith [hx.1, hx.2]
      refine fun h5 => (h5.2.trans_lt ?_).false
      rw [AlignedField.neckTime, lt_div_iff₀ hμ0]
      nlinarith [N.lt_delay j, mul_nonneg (show 0 ≤ 1 - 2 * ε by linarith [hε.2]) h4]
    obtain ⟨-, -, -, -, -, -, h5⟩ := h3 i x ⟨by linarith [hneg (.inr (τ i)), hx.1],
      by linarith [hneg (.inl i), hx.2]⟩ h4
    rw [h5, (hS i).term x hx]
  · -- the walls
    obtain ⟨hK'1, hK'2⟩ := max_le_iff.1 hK'
    have h0 : 0 ≤ K' / (4 * μ) :=
      div_nonneg (zero_le_one.trans ((le_max_right K₁ 1).trans hK'1)) (by linarith)
    obtain ⟨h4, h5⟩ | ⟨h4, h5⟩ := h2 i x
    · exact ⟨h4, by simpa [h5] using h0⟩
    rw [h4, h5]
    by_cases hx1 : x.re ∈ Icc 0 1
    · obtain ⟨_, _, _, -, -, -, h6, -⟩ := (hS i).isWallOperator.exists_factors
      obtain ⟨h7, h8, -⟩ := h6.page x trivial hx1
      simpa [h7, h8] using h0
    obtain ⟨k, hk, hk0, hk1⟩ : ∃ k, (k = .inl i ∨ k = .inr (τ i)) ∧
        (edgeCoord (zeroSign k) x).re < 0 ∧
        N.rayPlace s s.right k ≤ (edgeCoord (zeroSign k) x).re := by
      rcases not_and_or.1 hx1 with h6 | h6
      · refine ⟨.inr (τ i), .inr rfl, ?_⟩
        norm_num [edgeCoord, zeroSign]
        exact ⟨by linarith, by linarith [hx.1]⟩
      · refine ⟨.inl i, .inl rfl, ?_⟩
        norm_num [edgeCoord, zeroSign]
        exact ⟨by linarith, by linarith [hx.2]⟩
    rcases le_or_gt (N.neckTime k x) 0 with h6 | h6
    · have h7 := hC₀ hμ0 hε hH'' (hax i k hk) x (by linarith [hlt k]) hk1 h6
      have h8 : C₀ / μ ≤ K' / (4 * μ) := by
        rw [div_le_div_iff₀ hμ0 (by linarith)]
        nlinarith
      exact ⟨h7.1.trans h8, h7.2.trans h8⟩
    · refine ((hS i).abs_le k hk x hk0.le h6).imp (·.trans ?_) (·.trans ?_) <;> gcongr
  · exact fun k r hr i => (hK.eq_of_notMem _ (hK.axis_notMem (by linarith) (by
      linarith [hR (show d < d + 1 by linarith)]) k hr)).2 i
  · -- on the axes
    have h4 : (edgeCoord (zeroSign k) x).re < 0 := by
      have h4 : N.delay k + (1 - 2 * ε) * (edgeCoord (zeroSign k) x).re ≤ 0 := by
        simpa using (div_le_iff₀ hμ0).1 hx0
      by_contra h5
      linarith [N.lt_delay k, mul_pos hμ0 (show 0 < d + 2 by linarith),
        mul_nonneg (show 0 ≤ 1 - 2 * ε by linarith [hε.2]) (not_lt.1 h5)]
    obtain ⟨h5, h6, h7, h8, -⟩ := h3 i x (by
      rcases hk with rfl | rfl <;> norm_num [edgeCoord, zeroSign] at hx h4
      · exact ⟨by linarith [hneg (.inr (τ i))], by linarith⟩
      · exact ⟨by linarith, by linarith [hneg (.inl i)]⟩)
      fun hj => AlignedField.neckTime_notMem_Icc hμ0 (by linarith [hε.2]) hj hk hx0
    exact ⟨h5, h6, h7, h8⟩

/-- **The surfaces of lines that slide consist of strips**, for all fine fields and slow clocks. The
bound `K₀` does not depend on the height of the barriers. Where the clock stands still, the strips
follow lines. -/
theorem exists_holds_hasStrips {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L}
    {A : ℕ → Set M} {ε δ : ℕ → ℝ} (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) {x : SymmetricProductSpace S g}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {x' : Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j, P j (x' j) ∈ points x) {τ : Fin g ≃ Fin g} {v : Fin g → ℂ}
    (hv : ∀ i, IsCorner P ν x' i (τ i) (v i)) (j : Fin g ⊕ Fin g) (E : ℝ → Slide) :
    ∃ K₀ : ℕ → ∀ {d : ℝ}, FineScale w d → ℝ, (∀ (n : ℕ) {d : ℝ} (s : FineScale w d),
      1 ≤ K₀ n s ∧ ∀ M, K₀ n { s with bound := M } = K₀ n s) ∧
    ∀ κ > 0, HoldsWithScale F w A P ν ε δ fun {n d H _ _} s η N =>
      ∀ G, N.IsStill η x' G → ∀ (Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (K : ℝ → ExactField o),
        N.IsSlide j (E d) Θ K → ∀ s₁ ∈ Icc (0 : ℝ) 1, N.IsStillAt j (E d) K x x' G s₁ →
        let f (p : ℂ × ℝ) : M := N.neck j (p.1 + (E d).curve (0, p.2), p.2)
        ∀ (Z : ℝ → M → Fin 3 → ℝ) (ζ : ℝ) (Γ : ℝ → ℝ → ExactField o), ζ ∈ Ioc 0 (1 / 4) →
          IsSlidingLine K Θ Z f (E d).first (E d).last ζ →
          IsSpeedFamily K Θ Z f (E d).first (E d).last ζ Γ →
          ∃ κ₁ > 0, ∀ c' : ℝ → ℝ, ContDiff ℝ ∞ c' →
            (∀ t, c' t ∈ Icc 0 1 ∧ |deriv c' t| ≤ κ₁ ∧ |deriv (deriv c') t| ≤ κ₁) →
            ∀ {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k : ℕ} {δ₁ η₁ K₂ : ℝ}
              (R : N.SolvableSurface (K 0).isFrame u G₁ G₂ k k 0 δ₁ η₁),
              R.IsSliding Γ Θ c' s₁ x x' K₂ → R.HasRoom s →
                ∃ (F₁ : Fin g → ℂ → ℝ × M) (E₁ : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]) (B₁ : Fin g → Set ℝ)
                  (m₁ c₁ : Fin g → ℂ → ℝ) (A₁ A₁' Q : Fin g → ℂ → ℂ →L[ℝ] ℂ),
                  R.HasStrips s (K₀ n s) κ ((∫ t in s.left..s.right, H.rate t) / 2) τ v F₁ E₁ B₁ m₁
                    c₁ A₁ A₁' Q ∧ ∀ r, ∃ ξ l, N.FollowLines (K 0).frame τ v x'
                      (N.rayPlace s s.strip) ξ l F₁ E₁ m₁ c₁ A₁ A₁' Q
                      {t | c' t = r ∧ deriv c' t = 0 ∧ deriv (deriv c') t = 0} := by
  obtain ⟨d₀, key⟩ := exists_hasStrips (M := M) (o := o) (ι := ι) (L := L) hD hx hw hA.pos
    (fun j => ⟨hA.isCollar j, hA.isSqueeze j, hA.notMem j⟩) hx' hv j
  choose! K₀ hK₀ using fun (n : ℕ) (d : ℝ) (s : FineScale w d) (h : d₀ ≤ d ∧ 156 ≤ s.room ∧
    (E d).IsFlat w d ∧ ε n ∈ Ioc 0 (1 / 4) ∧ δ n ∈ Ioc 0 δ₀ ∧
    ∀ x ∈ (F n).page.source, x.2 ∈ Ioo (1 + ε n) (2 - ε n) →
      (F n).toExactField.IsProductAt (F n).height (F n).page x ∧
        (F n).field ((F n).page x) ⬝ᵥ (F n).field ((F n).page x) = 1) =>
    key s h.1 h.2.1 h.2.2.1 (F := F n) h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  refine ⟨fun n {d} s => max 1 (K₀ n d { s with bound := 0 }), fun n d s => ⟨le_max_left _ _,
    fun M => rfl⟩, fun κ hκ => ?_⟩
  obtain ⟨r₀, hr₀, hC⟩ := hA.exists_hasCollar
  refine ((hA.holds_apply_two_eq_zero hF hw hr₀ hr₀ hC).holdsWithScale.and (.of_isFlat
    (Q := fun {_ _ _ _ B} _ _ N => (∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) → _)
    ⟨156, d₀, 1, one_pos, fun l d H a₀ a₁ b₁ hl hd hH _ _ => ?_⟩)).mono fun _ _ N h => h.2 (h.1 j)
  by_cases hE : (E d).IsFlat w d
  swap
  · exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ _ => .of_forall fun _ =>
      .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ _ hK => absurd hK.isFlat hE
  filter_upwards [hA.eventually_isProductAt, hA.eventually_le, hA.eventually_time 1 one_pos,
    hA.tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with n hFA hδ hAt hε
  rw [← hF.page_eq n, ← hF.height_eq n] at hFA
  have hFp (q) (hq : q ∈ (F n).page.source) (hq2 : q.2 ∈ Ioo (1 + ε n) (2 - ε n)) :=
    (hFA q hq hq2).1
  obtain ⟨hK1, hK2⟩ := hK₀ n d ⟨H, l, a₀, a₁, b₁, hH, 0⟩ ⟨hd, hl, hE, ⟨hA.pos_left n, hε.le⟩,
    ⟨hA.pos_right n, hδ⟩, fun q hq hq2 => ⟨(hFA q hq hq2).2, (F n).dotProduct_self _ fun h =>
      hFp q hq hq2 (interior_subset (hA.handles_subset n h))⟩⟩
  obtain ⟨α₀, hα₀⟩ := hK2 κ hκ
  refine .of_forall fun _ => ?_
  filter_upwards [eventually_ge_atTop α₀] with α hα H' hH' hα'
  filter_upwards [eventually_ge_atTop (H.radius (d + 1) + 1),
    eventually_gt_atTop (H.radius d + w * 1 / (Real.pi * H.core ^ 2))] with B hB hBn
  obtain ⟨η₁, hη₁, h⟩ := hα₀ (hA.isClosed n) hH' (hα.trans hα') hB
    (fun p hp hp' => (H.norm_neckPoint_le hw.le hp' hp).trans_lt hBn) hFp
  filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
  filter_upwards [h η hη] with μ h N _ hline G hG Θ K hK s₁ hs₁ hst
  intro f Z ζ Γ hζ hZ hΓ
  obtain ⟨κ₁, hκ₁, h⟩ := h (fun j x hx => by
    obtain ⟨t, -, h1⟩ := hAt x (N.handle_subset j hx)
    rw [hF.winding_eq n, h1, norm_exp]
    norm_num [← ofReal_mul, ← ofReal_div]) hline hG hK hs₁ hst hζ rfl hZ hΓ
  refine ⟨κ₁, hκ₁, fun c' hc hc' {u G₁ G₂ k δ₁ η₁ K₂} R hR hroom => ?_⟩
  obtain ⟨F₁, E₁, B₁, m₁, c₁, A₁, A₁', Q, h, hrest⟩ := h c' hc hc' R hR { hroom with }
  refine ⟨F₁, E₁, B₁, m₁, c₁, A₁, A₁', Q, ?_, hrest⟩
  rw [max_eq_right hK1]
  exact { h with }

end Main

end SeibergWitten.HeegaardPlug
