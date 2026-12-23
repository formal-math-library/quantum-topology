/-
The static ends along the slides of a turn have reference curves.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineEndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathNondegenerate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RestingSlides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillSlideLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaleBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnBases
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnSlides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedLift
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Logic.Destructure

/-!
# The static ends of a slide

While a line slides in the neck of a handle, the field at each place of the slide has static
monopoles with the label of a generator. They lie near a curve that does not move. The bounds of
these curves do not depend on the place, and they are known before the barriers of the scale.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_isEndCurve_slide`: **the reference curves** of a slide.
* `SeibergWitten.HeegaardPlug.exists_holdsWithScale_isEndCurve_turn`: those of both slides of turns.
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ} (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀)

include hD hz hF hcl hv hwind hm hm1 hw hA

/-- **The fields of a slide have reference curves.** One bound serves all places of the slide. -/
theorem exists_holds_isEndCurve_slide (x : E.Generator)
    {x' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x.1)
    (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) (S : ℝ → Slide) :
    ∃ k₀ : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k₀ n { s with bound := K } = k₀ n s) ∧
      HoldsWithScale F w A P ν ε δ fun {n d _ _ _} s η N =>
        ∀ (G₀ : ExactField (-o)) (Q : DataPath Y) (s₀ : Manifold.VectorFieldClass (𝓡 3) Y),
        G₀.frame = N.frame → IsFieldPath Q G₀ → N.IsFitting Q.direction → Q.direction = m →
        x ∈ E.spinGenerators s₀ → (Q.opposite.datum 0).IsOver o s₀ (.refl (𝓡 3) Y ∞) →
        ∀ G, N.IsStill η x' G → ∀ (Θ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) (K : ℝ → ExactField (-o)),
        N.IsSlide j (S d) Θ K → ∀ μ₁, (∀ t ∈ Icc (0 : ℝ) 1, (F n).IsVariant (A n) (K t) L μ₁) →
        ∀ s₁ ∈ Icc (0 : ℝ) 1, N.IsStillAt j (S d) K x.1 x' G s₁ →
        (∀ t ∈ Icc (0 : ℝ) 1, ∃ c > 0, ∀ y, c ≤ 1 +
          N.exchangeUnit (N.inFrame (K t)).field y ⬝ᵥ N.exchangeUnit (K t).field y) →
        ∀ k : ℕ, k < T → ∀ t ∈ Icc (0 : ℝ) 1, ∃ X, N.IsEndCurve Ω s (k₀ n s) m (K t, x, k) X := by
  have : CompactSpace E.Surface := FloerAnalysis.INV.compactSpace_surface E.isDiagram
  have hx : x.1 ∈ torus (range ∘ E.upper) ∩ torus (range ∘ E.lower) := ⟨x.2.2, x.2.1⟩
  have hm0 (y : Y) : m y ≠ 0 := fun h => by simpa [h] using hm1 y
  obtain ⟨ε₁, hε₁, hfine⟩ := exists_forall_isFine (F 0) hD.isCurveFamily_lower
    hD.isCurveFamily_upper hD.crosses hD.disjoint_lower hD.closedBall_subset
  obtain ⟨ε₀, h1, h2⟩ := exists_between hε₁
  replace hfine := hfine ε₀ h1 h2
  obtain ⟨δ₁, η₁, hδ₁, hη₁, hlines⟩ := AlignedField.SolvableSurface.exists_areLines (M := Y)
    (o := -o) (ι := E.inclusion) (L := L) hD
  obtain ⟨δ₂, hδ₂, η₂, hη₂, hline⟩ :=
    exists_holds_stillLine_slide hD hF hwind hm hm1 hw hA Ω hfine x hx' j S
  obtain ⟨δ₃, hδ₃, hδ₃1, hδ₃2, hδ₃3⟩ : ∃ δ₃ > 0, δ₃ ≤ δ₁ ∧ δ₃ ≤ δ₂ ∧ δ₃ ≤ 1 / 10 :=
    ⟨min δ₁ (min δ₂ (1 / 10)), by positivity, by simp, by simp, by simp⟩
  obtain ⟨η₃, hη₃, hη₃1, hη₃2, hη₃3⟩ : ∃ η₃ > 0, η₃ ≤ η₁ ∧ η₃ ≤ η₂ ∧ η₃ ≤ 1 / 4 :=
    ⟨min η₁ (min η₂ (1 / 4)), by positivity, by simp, by simp, by simp⟩
  obtain ⟨k₀, hk₀, hline⟩ := hline δ₃ ⟨hδ₃, hδ₃2⟩ η₃ ⟨hη₃, hη₃2⟩
  refine ⟨k₀, hk₀, (((exists_restingSurface_slide hD hz hF hcl hv hwind hm hm1 hw hA x hx' j S hδ₃
    hη₃).and hline).and (hA.holds_exists_page_eq hF hD hw hx hx').holdsWithScale).mono ?_⟩
  rintro n d H μ B s η N ⟨⟨hsurf, hline⟩, hd, hμ, hB, hε, hFA, hH, -⟩ G₀ Q s₀ hG₀ hQ hfit hQm hxs hs
    G hG Θ K hK μ₁ hKv s₁ hs₁ hKG hKN k hk t ht
  obtain ⟨Z, ζ, Γ, hζ, hf, hZ, hΓ, hsurf⟩ := hsurf G₀ Q s₀ hG₀ hQ hfit hQm hxs hs G hG Θ K hK μ₁
    hKv s₁ hs₁ hKG k hk
  obtain ⟨R, hR, hT, hroom, ⟨s₂, hs₂, hRz⟩, hstat⟩ := hsurf t ht
  have hfr := hK.frame_eq t
  have hu : (fun y => (K 0).vector (m y) y) = fun y => (K t).vector (m y) y :=
    funext fun y => by simp only [ExactField.vector, hfr]
  obtain ⟨Z₁, hZ₁, hk₁, Λ, hΛ, hΛK, hΛn, ⟨D, hy⟩, hS, hX⟩ :
      ∃ Z : StripSize (E.genus + 1 - 1), N.IsStripSize s Z ∧ (Z.K ≤ k₀ n s ∧ Z.κ ≤ k₀ n s ∧
        Z.A ≤ k₀ n s ∧ Z.inner ≤ k₀ n s ∧ Z.ends ≤ k₀ n s ∧ Z.exchange ≤ k₀ n s) ∧
        ∃ Λ : N.PlugLine s Z vortexProfile (K 0).isFrame fun y => (K t).vector (m y) y, Λ.IsStill ∧
          (Λ.surface.field 0).field = (K t).field ∧
          IsNearExplicit (K 0).isFrame (fun y => (K t).vector (m y) y) (K t).field
            (Λ.start.A · 0) (Λ.start.φ · 0) (fun ρ => Λ.monopole (ρ ^ 2) 0) ∧
          (∃ D, ∀ᶠ r in atTop, FurtherProofs.MonopoleKnot.IsMonopole (K 0).isFrame
              (fun y => (K t).vector (m y) y) (fun _ => (r • (K t).field, 0)) (Λ.monopole r 0) ∧
            (F n).HasLabel m ε₀ x.1 k ((Λ.monopole r 0).1, (√r)⁻¹ • (Λ.monopole r 0).2) ∧
            ∫ q, ‖starCurvature (K 0).isFrame (fun y => (K t).vector (m y) y) (Λ.monopole r 0).1 q‖
              ∂frameVolume (K 0).frame ≤ D) ∧
          (∀ q ∈ HeegaardFloer.strip, Λ.curve.S q = Ω.restPotential (ε n * δ n) (ε n) μ x q.1) ∧
          ∃ ξ h, N.IsStillCurve s (K t) x.1 (Ω.restFrame (ε n * δ n) x) ξ h Λ.curve :=
    hu ▸ hline (hQm ▸ hfit) G hG Θ K hK μ₁ hKv s₁ hs₁ hKG hKN Z ζ Γ hζ hf hZ hΓ t ht hk R hR hroom
      hstat
  have hfineₙ := (hF.isFine_iff n).2 hfine
  refine ⟨_, hΛ.isEndCurve hD hm hm1 (hKv t ht) rfl hfr hfr hZ₁ hk₁ hΛK hΛn hfineₙ
    (hy.mono fun r h => ⟨h.1.toIsStationary, h.2⟩) ?_ hS hX⟩
  -- the monopoles are not degenerate
  have hmild := (hKv t ht).hasMildZeros
  obtain ⟨W, τ, hW, -⟩ := (K t).exists_isVacuumData (n := fun _ => m) (hm.comp contMDiff_snd)
    fun _ => hm0
  have hdirt : direction (K t).isFrame (fun y => (K t).vector (m y) y) = m :=
    ExactField.direction_eq hm1
  obtain ⟨C, hC⟩ := exists_energy_le_of_starCurvature_le (he := (K t).isFrame)
    (u := fun y => (K t).vector (m y) y) (by rwa [hdirt])
    (l := fun y k => (K t).form y fun _ => (K t).frame k y) (K t).contMDiff_form.continuous
    (hmild.integrable hm hm1 (hW 0)) D
  have hcore : H.core < B := by
    linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)]
  have hshort : ∀ y ∈ (F n).short.image (F n).short.radius, ‖(F n).winding y‖ < 1 / 2 := by
    rwa [(hF.short_eq n).1, show (F n).short.image (F 0).short.radius = _ from
      image_congr fun p _ => (hF.short_eq n).2 p, hF.winding_eq n]
  have hdir : direction (K 0).isFrame (fun y => (K 0).vector (m y) y) = m :=
    ExactField.direction_eq hm1
  have hRG : R.field = fun _ => K t := funext fun t' => by
    rw [hR.field_eq, deriv_const, hΓ.eq_static]
  have hlab (ς : ℝ) (hς : ς ∈ ({-1, 1} : Set ℝ)) : ∃ s, (F n).IsLabelSection (K t) m x.1 k s ∧
      R.still.IsEndSection R.unit R.length R.σ ς (K t).field s := by
    obtain rfl | rfl := hς
    exacts [by simpa only [hdir] using hR.exists_isLabelSection (-1, K t) (.inl rfl),
      by simpa only [hdir] using hR.exists_isLabelSection (1, K t) (.inr rfl)]
  have hnd := AlignedField.SolvableSurface.eventually_isNondegenerate hT hRG (by rwa [hdir]) hRz
    hR.surface_subset hδ₃3 hη₃3 hR.isRigidSurface hD hcore hH hshort hx (E := fun _ => K t)
    hmild.isMildPath_const (fun _ _ => hKv t ht) rfl rfl hm hm1 hu hlab isOpen_univ
    (fun _ _ _ _ => ⟨fun _ => rfl, rfl⟩) (fun _ _ => mem_univ _) (fun _ => subset_univ _)
    (subset_univ _) hfineₙ (hlines R hδ₃1 hη₃1 hR.nonempty_surface hR.surface_subset hw hμ hcore
      ((K 0).vector_ne_zero hm1) ((K 0).contMDiff_vector_comp hm) hfineₙ (G₁' := K t) (G₂' := K t)
      ⟨hfr, rfl⟩ ⟨hfr, rfl⟩ (by
        rw [hdir]
        rintro p (rfl | rfl)
        exacts [⟨⟨_, _, hKv t ht⟩, hx, hlab _ (.inl rfl)⟩,
          ⟨⟨_, _, hKv t ht⟩, hx, hlab _ (.inr rfl)⟩]))
    hW C
  -- in the frame of the slide
  have hframe {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (h : (K t).frame = e)
      {u : (y : Y) → TangentSpace (𝓡 3) y} {r : ℝ} {y : MonopoleFloer.Field Y}
      (hy : IsStationary he u (fun _ => (r • (K t).field, 0)) y ∧
        ∫ q, ‖starCurvature he u y.1 q‖ ∂frameVolume e ≤ D) :
      IsStationary (K t).isFrame u (fun _ => (r • (K t).field, 0)) y ∧
        ∫ q, ‖starCurvature (K t).isFrame u y.1 q‖ ∂frameVolume (K t).frame ≤ D := by
    subst h
    exact hy
  filter_upwards [hy, hnd] with r ⟨h1, h2, h3⟩ h4
  obtain ⟨h5, h6⟩ := hframe hfr ⟨h1.toIsStationary, h3⟩
  exact (h4 0 ⟨le_rfl, zero_le_one⟩ _ h5 h2 (hC _ ⟨h5.smooth.1,
    ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h5.smooth.2⟩ h6)).2

/-- **The fields in both slides of turns have reference curves**, with one bound for all of them. -/
theorem exists_holdsWithScale_isEndCurve_turn {s : Manifold.VectorFieldClass (𝓡 3) Y} (hLT : L ≤ T)
    {a : ℝ} (haL : a < L)
    {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ} {I : Type*}
    [Finite I] (l : I → E.spinGenerators s × ℕ)
    (x : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
    (hxl : ∀ i j, P j (x i j) ∈ points (l i).1.1.1)
    (j : I → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) :
    ∃ k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ,
      (∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k n { s with bound := K } = k n s) ∧
      HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} σ η N => k n σ ≤ σ.bound ∧
        ∀ G G₀ Q₀, N.IsStar η x' G G₀ Q₀ → Q₀.direction = m →
        (Q₀.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ (ζ : ℝ)
          (Z₀ Z₁ : I → ExactField (-o)) (K K' : I → ℝ × ℝ → ExactField (-o)),
          (∀ i, N.IsStill η (x i) (Z₀ i) ∧
            N.IsStill η (Function.update (x i) (j i) (x i (j i) + w)) (Z₁ i) ∧
            ∃ Θ, N.IsTurnWay (l i).1.1.1 (x i) (j i) ζ G₀ (Z₀ i) (Z₁ i) Θ (K i) (K' i)) →
        ∀ i, (F n).action (l i).1.1.1 + (l i).2 ≤ a → ∀ u : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1,
          ∃ X, N.IsEndCurve Ω σ (k n σ) m (K i (![1, 4] u + t, 0), (l i).1.1, (l i).2) X := by
  have := Fintype.ofFinite I
  have hx (i : I) (u : Fin 2) (k : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) :
      P k (![Function.update (x i) (j i) (x i (j i) + w), x i] u k) ∈ points (l i).1.1.1 := by
    fin_cases u
    exacts [hA.mem_points_update (hxl i) (j i) k, hxl i k]
  choose k₀ hk₀ h using fun i u => exists_holds_isEndCurve_slide hD hz hF hcl hv hwind hm hm1 hw hA
    Ω (l i).1.1 (hx i u) (j i) (turnSlide w (x i (j i) + w) u)
  have hqT (i : I) (h : (F 0).action (l i).1.1.1 + (l i).2 ≤ a) : ((l i).2 : ℝ) < T := by
    obtain ⟨n, hn⟩ := hv.exists
    have h1 := PlugField.action_nonneg hn.hasMildZeros (x := (l i).1.1.1) fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1
        (mem_circleSet_of_mem_points ⟨(l i).1.1.2.2, (l i).1.1.2.1⟩ h).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    rw [hF.action_eq] at h1
    linarith
  have hB : HoldsForFineFields F w A P ν ε δ fun {_ _ H _ B} _ _ => H.core < B :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ => .of_forall
      fun _ H' _ _ => (eventually_gt_atTop H'.core).mono fun _ hB => .of_forall fun _ =>
        .of_forall fun _ _ _ => hB⟩
  let k (n : ℕ) {d : ℝ} (σ : FineScale w d) : ℕ :=
    Finset.univ.sup fun p : I × Fin 2 => k₀ p.1 p.2 n σ
  have hk (n : ℕ) {d : ℝ} (σ : FineScale w d) (K : ℝ) : k n { σ with bound := K } = k n σ := by
    simp only [k, hk₀]
  refine ⟨k, hk, (hB.holdsWithScale.and ((HoldsWithScale.finite_forall fun p : I × Fin 2 =>
    h p.1 p.2).and (holdsWithScale_le_bound F w A P ν ε δ (fun n _ σ => (k n σ : ℝ))
      fun n _ σ K => by rw [hk]))).mono ?_⟩
  rintro n d H μ B σ η N ⟨hB, h, hkσ⟩
  refine ⟨hkσ, fun G G₀ Q hG hQm hs ζ Z₀ Z₁ K K' hK i hi u t ht => ?_⟩
  obtain ⟨hZ₀, hZ₁, Θ, hΘ⟩ := hK i
  have h3 : N.IsStill η (![Function.update (x i) (j i) (x i (j i) + w), x i] u)
      (![Z₁ i, Z₀ i] u) := by
    clear * - hZ₀ hZ₁
    fin_cases u
    exacts [hZ₁, hZ₀]
  obtain ⟨κ, hκ, h4⟩ := hΘ.exists_le_one_add_exchangeUnit hD.lt hB
  have h5 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ![1, 4] u + t ∈ Icc (0 : ℝ) 3 ∪ Icc 4 6 := by
    clear * - ht
    fin_cases u
    · exact .inl (show 1 + t ∈ Icc (0 : ℝ) 3 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · exact .inr (show 4 + t ∈ Icc (4 : ℝ) 6 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [← turnPart_of_mem (K := K i) ht]
  have h6 : (![0, 1] u : ℝ) ∈ Icc (0 : ℝ) 1 := by
    clear * -
    fin_cases u <;> simp
  obtain ⟨X, hX⟩ := h (i, u) G₀ Q s hG.frame_eq hG.isFieldPath hG.isFitting hQm (l i).1.2 hs _ h3 _
    _ (hΘ.isSlide u) ζ (fun t _ => hΘ.isVariant_slide u t) _ h6
    (hΘ.isStillAt u) (fun t ht => ⟨κ, hκ, turnPart_of_mem (K := K i) ht ▸ h4 _ (h5 ht)⟩) _
    (hqT i (hF.action_eq n ▸ hi)) t ht
  exact ⟨X, hX.mono (Finset.le_sup (f := fun p : I × Fin 2 => k₀ p.1 p.2 n σ)
    (Finset.mem_univ (i, u)))⟩

end SeibergWitten.HeegaardPlug
