/-
The ends of rigid surfaces have the zeros of generators.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SliceLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticEnd
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyField
import Canon.Lemmas.SeibergWitten.VortexEnd.EndSection
import Canon.Lemmas.SeibergWitten.VortexEnd.GivenEnds

/-!
# The ends of rigid surfaces

At its ends the section of a rigid surface tends to sections on the three-manifold, which have the
zeros of generators. They are continued by the vacuum near the zeros of the field.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.HasEnds`: such sections exist at both ends.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.exists_isLabelSection`
-/

open Complex Filter FloerAnalysis HeegaardFloer Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The limits of the moving field of a surface are the fields of variants of the plug, with
sections that have the zeros of the generators `x` and `y`. -/
def AlignedField.RigidSurface.HasEnds {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
    {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
    {q : ℂ → SymmetricProductSpace S g} {x : SymmetricProductSpace S g} {k m n : ℕ}
    {σ₀ : Option ℂ} (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)
    (y : SymmetricProductSpace S g) : Prop :=
  ∀ i : Fin 2, ∃ G : ExactField o, G.frame = N.frame ∧ G.field = (![G₁, G₂] i).field ∧
    (∃ E μ', F.IsVariant A G E μ') ∧
    ∃ s, F.IsLabelSection G (direction N.isFrame u) (![x, y] i) (![k, m] i) s ∧
      R.still.IsEndSection R.unit R.length R.σ (![-1, 1] i) G.field s

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ G : ExactField o}
  {x y z : SymmetricProductSpace S g} {k m n j : ℕ} {ς : ℝ}
  {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {σ₀ : Option ℂ}

/-- **The ends of a rigid surface**: the limits of its section, continued by the vacuum in the still
set, have the zeros of the generators. -/
theorem AlignedField.RigidSurface.exists_isLabelSection
    (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂ x k m n δ₁ η₁ σ₀)
    (hD : IsPlugDiagram a b c T) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hn1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 4)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hFA : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hf : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y f)
    (hfe : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) f x y)
    (hς : ς = 1 ∧ G.field = G₂.field ∧ z = y ∧ j = m ∨
      ς = -1 ∧ G.field = G₁.field ∧ z = x ∧ j = k) {E μ' : ℝ}
    (hG : F.IsVariant A G E μ') (hGN : G.frame = N.frame)
    (hγ : ∀ γ, G.IsTrajectory γ → (∃ p ∈ points z, F.page (p, 3 / 2) ∈ range γ) → γ 0 ∉ A →
      ∃ p ∈ points z, ∃ t ∈ Icc (1 + ε) (2 - ε), F.page (p, t) = γ 0) :
    ∃ s, F.IsLabelSection G (direction N.isFrame u) z j s ∧
      R.still.IsEndSection R.unit R.length R.σ ς G.field s := by
  have hB1 : H.radius 1 < B := by
    linarith [H.strictMono_radius.monotone (show (1 : ℝ) ≤ d + 1 by linarith)]
  -- the limits of the field, the section and the slices
  obtain ⟨Z, -, hZ, hZF, hZp, hZA, hZX⟩ := R.isGuided.exists_limit_slice hD hκ hℓ hμ hd
    ⟨hε.1, by linarith [hε.2]⟩ hB1 hG.isClosed hFA hf hfe (hς.imp (fun h => ⟨h.1, h.2.2.1⟩)
      fun h => ⟨h.1, h.2.2.1⟩)
  obtain ⟨τ, rfl, hj⟩ : ∃ τ : ℤˣ, ((τ : ℤ) : ℝ) = ς ∧
      (if τ = 1 then fun _ : Unit => m else fun _ => k) = fun _ => j := by
    rcases hς with ⟨rfl, -, -, rfl⟩ | ⟨rfl, -, -, rfl⟩
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  obtain ⟨v, -, hv⟩ := R.hasSurface.isSteady_field.exists_tendsto (he := N.isFrame) τ
  obtain ⟨l, -, hl⟩ := R.hasSurface.isSteady_length.exists_tendsto (he := N.isFrame) τ
  obtain ⟨s₀, -, hs₀⟩ := R.hasSurface.isSteady.exists_hasEnd_mul (he := N.isFrame)
    (hς.imp And.left And.left)
  obtain ⟨t₀, ht₀⟩ := N.exists_mem_surfaceWith_iff (by linarith [hD.lt])
    (fun ζ => stripForm f (ζ.re, ζ.im)) R.curve σ₀ (half_pos R.radius_pos)
      (by linarith [R.radius_le, R.radius_pos])
  have h := R.hasSurface.limit_of_slices hn hn1 τ hZ
    (fun _ => hZF.mono_right (image_mono fun p hp => lt_of_lt_of_le hp R.radius_le)) (fun O hO => by
      filter_upwards [hZX (R.radius / 2) (half_pos R.radius_pos) O hO, eventually_gt_atTop t₀]
        with t ht htt
      refine ⟨fun y _ hy h => ht.1 y (hy ()) ((ht₀ (τ * t, y) ?_ (hy ())).1 h), fun y' hy' => ?_⟩
      · refine htt.trans_le ((le_abs_self t).trans_eq ?_)
        obtain rfl | rfl := Int.units_eq_one_or τ <;> simp
      · obtain ⟨y, hy, hyO⟩ := ht.2 y' hy'.1
        exact ⟨y, N.surface_subset_surfaceWith hy, hyO⟩) hv hl hs₀.tendsto
  have hfield (y : M) : Tendsto (fun t => (R.field (τ * t)).field y) atTop (𝓝 (G.field y)) := by
    rcases hς with ⟨hτ, h, -⟩ | ⟨hτ, h, -⟩
    · simpa [h, hτ] using (R.isMovingField.isSteady.2 y).2
    · simpa [h, hτ, Function.comp_def] using
        ((R.isMovingField.isSteady.2 y).1).comp tendsto_neg_atTop_atBot
  have hend (y : M) (hy : y ∉ R.ends) :
      Tendsto (fun t => R.length (τ * t) y • R.unit (τ * t) y) atTop (𝓝 (G.field y)) :=
    (hfield y).congr fun t => (R.isFilled _).field_eq y hy
  have hN (y : M) (hy : y ∈ R.still.domain) : R.still.field y = G.field y :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (R.field_eq _ y (.inr hy)).symm)
      (hfield y)
  -- the points of the generator
  have hz : z ∈ torus (range ∘ a) := by
    rcases hς with ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
    · exact hf.2.1 ⟨I, by simp⟩ rfl ▸ hf.2.2.1 ⟨I, by simp⟩ (by simp) (by simp)
    · exact hf.1 ⟨-I, by simp⟩ rfl ▸ hf.2.2.1 ⟨-I, by simp⟩ (by simp) (by simp)
  obtain ⟨s, hs, h1, h2⟩ := SeibergWitten.HeegaardPlug.exists_isLabelSection hD.lt hG hGN hn hn1 hε
    (fun p hp => hD.ne_basepoint hz hp) R.frame_eq R.radius_pos R.radius_le (hj ▸ h)
    (fun y hy => tendsto_nhds_unique (hend y hy) ((hl y).smul (hv y))) hN
    (fun j => (R.chart_subset j).trans (N.handle_subset j)) hZp hZA (fun p hp t ht =>
      R.page_notMem (p, t) (PlugField.mem_page_source_of_mem_Ioo (hD.ne_basepoint hz hp)
        ⟨by linarith [ht.1, hε.1], by linarith [ht.2, hε.1]⟩) ht fun h => hD.notMem_image_closedBall
          hz hp (image_mono (closedBall_subset_closedBall one_le_two) h)) hγ
  exact ⟨s, hs, hN, fun y hy => hend y fun h => hy (R.hasSurface.subset_interior h),
    ⟨s₀, hs₀.tendstoUniformly, h1⟩, h2⟩

end SeibergWitten.HeegaardPlug
