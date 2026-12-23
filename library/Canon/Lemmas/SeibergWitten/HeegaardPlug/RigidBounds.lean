/-
The solutions near a rigid surface have common bounds.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines

/-!
# Bounds near a rigid surface

We consider solutions whose zeros tend to the surface of a holomorphic disc of a Heegaard diagram,
perhaps with a page outside the plug. There are functions that increase along the field near this
surface. So the solutions have common bounds.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasTimes`: there are functions that
  increase along the moving field near a surface.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.mem_domain_of_field_eq_zero`: near the zeros
  of the field nothing moves.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasTimes.haveBoundsOver`,
  `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.haveBoundsOver`: the bounds.
-/

open Filter Manifold MeasureTheory Metric Set SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open SymmetricProductSpace
open SeibergWitten.MovingPath (HaveBoundsOver IsNearOver fieldDirection)
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {q : ℂ → SymmetricProductSpace S g} {x : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Functions that increase along the field near the surface of a disc and its page. -/
private theorem hasTimes_surfaceWith {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {X : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ X) (hT : 6 < T)
    (hA : IsClosed A) (hAF : Disjoint A F.middle)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hκ : 0 < κ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hσ₀ : ∀ ζ ∈ σ₀, ζ.im ∈ Ioo (5 / 2) (T + 1 / 2)) :
    N.HasTimes G {y | ∃ t, (t, y) ∈ N.surfaceWith q ξ σ₀} := by
  obtain _ | ζ := σ₀
  · exact h.hasTimes hT hA hF hℓ hμ hκ hd hε hB
  · exact (h.hasTimes_union_slice hT hA hAF hF hℓ hμ hκ hd hε hB (hσ₀ ζ rfl)).mono
      fun y ⟨t, h⟩ => h.imp (fun h => ⟨t, h⟩) PlugField.mem_slice_of_mem_plane

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- In the tube, early and late points of the surface of a disc and its page are near the short
orbit. -/
private theorem exists_norm_winding_lt_of_mem_surfaceWith {G : ℝ → ExactField o}
    {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {X : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (h : N.IsGuided K κ ℓ η q G ξ X) (hT : 6 < T) (hTi : Irrational T) (hμ : 0 < μ) (hd : 0 ≤ d)
    (hB : H.radius 0 < B) (hε : 0 < ε)
    (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
      p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R) {r : ℝ} (hr : 0 < r) :
    ∃ R, ∀ x ∈ N.surfaceWith q ξ σ₀, R ≤ |x.1| → x.2 ∈ F.short.image F.short.radius →
      ‖F.winding x.2‖ < 1 → ‖F.winding x.2‖ < r := by
  obtain ⟨R, hR⟩ := h.exists_norm_winding_lt hT hTi hμ hd hB hε hq hr
  obtain _ | ζ := σ₀
  · exact ⟨R, hR⟩
  · obtain ⟨R', hR'⟩ := F.exists_abs_le_of_mem_plane (by linarith) ζ (A := {y | r ≤ ‖F.winding y‖})
      (isClosed_le continuous_const F.contMDiff_winding.continuous.norm).isCompact
      fun y hy => norm_pos_iff.1 (hr.trans_le hy)
    refine ⟨max R (R' + 1), fun x hx hxR hxF hx1 => hx.elim (fun hx =>
      hR x hx ((le_max_left _ _).trans hxR) hxF hx1) fun hx => not_le.1 fun h1 => ?_⟩
    linarith [hR' x hx h1, le_max_right R (R' + 1)]

omit [T2Space M] [CompactSpace M] in
/-- **The zeros of the field** lie in the set where nothing moves. -/
theorem AlignedField.RigidSurface.mem_domain_of_field_eq_zero
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀) (hμ : 0 < μ) (hB : H.core < B) {y : M}
    (hy : N.field y = 0) : y ∈ R.still.domain ∧ R.still.field y = 0 := by
  obtain ⟨j, rfl⟩ := AlignedField.exists_handle_eq hB hy
  obtain ⟨l, hl, h2⟩ := R.exists_isRayChart
  have h3 : (0 : ℝ × ℂ) ∈ (R.still.chart j).region := by
    rw [(h2 j).region_eq]
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_zero, mul_zero]
      constructor <;> nlinarith [hl.1]
    · rw [Prod.snd_zero, norm_zero]
      positivity
  refine ⟨.inr (mem_iUnion.2 ⟨j, 0, subset_closure h3, ?_⟩), R.still_field_eq ▸ hy⟩
  rw [(h2 j).toFun_eq]
  congr 1
  ext i
  fin_cases i <;> simp [spacePoint]

/-- There are functions that increase along the moving field near the surface. The field has no
zeros but those of `N`, where nothing moves, and it does not move near the short orbit. At late
times the surface is very near this orbit, or it is not near it. -/
structure AlignedField.SolvableSurface.HasTimes
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) : Prop where
  exists_le_dotProduct (L : Set M) (hL : IsCompact L) (h : ∀ y ∈ L, N.field y ≠ 0) :
    ∃ c > 0, ∀ y ∈ L, ∃ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 ∧ ∀ t, c ≤ v ⬝ᵥ (R.field t).field y
  mem_domain (y : M) (hy : N.field y = 0) : y ∈ R.still.domain ∧ R.still.field y = 0
  mem_surface (t : ℝ) (y : M) (hy : N.field y = 0) : (t, y) ∈ R.surface
  field_short (t : ℝ) (y : M) (hy : y ∈ F.short.image F.short.radius)
    (hyw : ‖F.winding y‖ < 1 / 2) : (R.field t).field y = ![1, 0, 0]
  hasTimes : N.HasTimes R.field {y | ∃ t, (t, y) ∈ R.surface}
  exists_norm_winding_lt (r : ℝ) (hr : 0 < r) : ∃ t, ∀ p ∈ R.surface, t ≤ |p.1| →
    p.2 ∈ F.short.image F.short.radius → ‖F.winding p.2‖ < 1 → ‖F.winding p.2‖ < r

/-- **Solutions near a surface** have common bounds, if there are functions that increase along the
moving field near the surface. -/
theorem AlignedField.SolvableSurface.HasTimes.haveBoundsOver
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} (hR : R.HasTimes) (hB : H.core < B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {p : ℕ} {τ : M → EuclideanSpace ℝ (Fin p)} (hτ : Continuous τ) (hτ' : Function.Injective τ)
    {σ : ℝ → M → ℍ[ℝ]} (hσ : HasBoundedDerivs e σ)
    (hσ' : ∀ η > 0, ∃ δ > 0, IsNearOver τ univ η {p | ‖σ p.1 p.2‖ < δ} R.zeros) {E D : ℝ}
    {J : Type*} [Finite J] {z : J → ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ j, HasZeroLimit he u E r (fun i => R.perturbation (r i)) σ (z j))
    (hl : ∀ᶠ i in atTop, ∀ j, ∃ᶠ t in atBot,
      ∫ q, ‖MonopoleFloer.starCurvature he u (z j i t).1 q‖ ∂frameVolume e ≤ D) :
    HaveBoundsOver he u r (fun i => R.perturbation (r i)) (R.still.unitField R.unit)
      {y | y ∈ R.still.domain → R.still.field y ≠ 0} z := by
  refine N.haveBoundsOver he R.isMovingField R.frame_first hR.exists_le_dotProduct hB hH R.frame_eq
    hR.field_short hR.hasTimes hR.exists_norm_winding_lt hu hu1 hτ hτ' hσ (fun η hη => ?_) hr hz
    (V := univ) (fun _ => univ_mem) (C := D) ?_
    (O := {y | y ∈ R.still.domain → R.still.field y ≠ 0})
    (fun y hy h => hy (hR.mem_domain y h).1 (hR.mem_domain y h).2) fun t y hy => ?_
  · obtain ⟨δ, hδ, h2⟩ := hσ' η hη
    refine ⟨δ, hδ, fun p hp hpu => (h2 p hp hpu).imp fun q hq => ⟨?_, hq.2⟩⟩
    obtain h3 | h3 | ⟨-, t, h3⟩ := hq.1
    · exact .inl h3
    · exact .inl (hR.mem_surface _ _ h3)
    · exact .inr ((F.winding_eq_zero_iff _).2 ⟨t, h3.symm⟩)
  · simpa only [Measure.restrict_univ] using hl
  · by_cases hyN : y ∈ R.still.domain
    · rw [fieldDirection, R.field_eq t y (.inr hyN), StillSet.unitField, if_pos hyN]
    · have h2 : y ∉ R.ends := fun h2 => hyN <|
        (R.still.carrier_subset (interior_subset (R.hasSurface.subset_interior h2))).imp
          (fun h3 => interior_subset h3)
          fun h3 => iUnion_mono (fun j => image_mono subset_closure) h3
      have h3 := R.isFilled t
      have h4 := h3.pos y
      rw [fieldDirection, h3.field_eq y h2, StillSet.unitField, if_neg hyN, smul_dotProduct,
        dotProduct_smul, h3.dotProduct_self, smul_eq_mul, smul_eq_mul, mul_one,
        Real.sqrt_mul_self h4.le, inv_smul_smul₀ h4.ne']

/-- There are functions that increase along the field near a rigid surface. -/
theorem AlignedField.RigidSurface.hasTimes
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A) (hAF : Disjoint A F.middle)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
      p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R) : R.toSolvable.HasTimes := by
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  have hBc : H.core < B := by
    linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  exact
  { exists_le_dotProduct := fun L hL hLN => R.isGuided.exists_le_dotProduct hL hLN
    mem_domain := fun y => R.mem_domain_of_field_eq_zero hμ hBc
    mem_surface := fun t y hy => by
      obtain ⟨j, rfl⟩ := AlignedField.exists_handle_eq hBc hy
      refine N.surface_subset_surfaceWith (.inr ⟨j, 0, ⟨le_rfl, (H.radius_pos le_rfl).le⟩, ?_⟩)
      rw [spacePoint_zero]
    field_short := fun t y => R.isGuided.field_short hμ hBc hH R.frame_eq t
    hasTimes := hasTimes_surfaceWith R.isGuided hD.lt hA hAF hF hℓ hμ hκ hd hε hB R.im_mem
    exists_norm_winding_lt := fun r =>
      exists_norm_winding_lt_of_mem_surfaceWith R.isGuided hD.lt hD.irrational hμ hd hB0 hε.1 hq }

/-- **Solutions near a rigid surface** have common bounds. -/
theorem AlignedField.RigidSurface.haveBoundsOver
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hu1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A) (hAF : Disjoint A F.middle)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
      p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {p : ℕ}
    {τ : M → EuclideanSpace ℝ (Fin p)} (hτ : Continuous τ) (hτ' : Function.Injective τ)
    {σ : ℝ → M → ℍ[ℝ]} (hσ : HasBoundedDerivs N.frame σ)
    (hσ' : ∀ η > 0, ∃ δ > 0, IsNearOver τ univ η {p | ‖σ p.1 p.2‖ < δ} R.zeros) {E D : ℝ}
    {J : Type*} [Finite J] {z : J → ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ j, HasZeroLimit N.isFrame u E r (fun i => R.perturbation (r i)) σ (z j))
    (hl : ∀ᶠ i in atTop, ∀ j, ∃ᶠ t in atBot,
      ∫ q, ‖MonopoleFloer.starCurvature N.isFrame u (z j i t).1 q‖ ∂frameVolume N.frame ≤ D) :
    HaveBoundsOver N.isFrame u r (fun i => R.perturbation (r i)) (R.still.unitField R.unit)
      {y | y ∈ R.still.domain → R.still.field y ≠ 0} z :=
  (R.hasTimes hD hA hAF hF hκ hℓ hμ hd hε hB hH hq).haveBoundsOver (by
    linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone
      (show (0 : ℝ) ≤ d + 1 by linarith)]) hH hu hu1 hr hτ hτ' hσ hσ' hz hl

end SeibergWitten.HeegaardPlug
