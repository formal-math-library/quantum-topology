/-
Monopoles near a generator of a plug differ by phases, where the metric does not move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurvatureLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathVacuum

/-!
# Phases over a part of the three-manifold

We look at a path of metrics and exact fields that does not move near the lines of a generator of a
Heegaard diagram. For large perturbations the monopoles near this generator are equal to the one of
the field at rest, up to phases, over the part where nothing moves.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.AreLines.exists_hasPhaseNear`
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot (IsStationary extendedSection)
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open SeibergWitten.MovingPath (HaveBoundsOver IsNearOver)
open SeibergWitten.VortexPosition (HasPhaseNear)
open SymmetricProductSpace
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Locality

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : M) → TangentSpace (𝓡 3) y} {v v' : M → Fin 3 → ℝ} {O : Set M}

/-- Stationary pairs solve the equations of all structures that agree over a part. -/
private theorem gradient_eq_zero_of_isSameOn (h : IsSameOn he he' u u' v v' O) {r : ℝ}
    {x : MonopoleFloer.Field M} (hx : gradient he u (fun _ => (r • v, 0)) x = 0) {y : M}
    (hy : y ∈ O) : (gradient he' u' (fun _ => (r • v', 0)) x).1 y = 0 ∧
      (gradient he' u' (fun _ => (r • v', 0)) x).2 y = 0 := by
  have h1 := congrFun (congrArg Prod.fst hx) y
  have h2 := congrFun (congrArg Prod.snd hx) y
  refine ⟨.trans (funext fun k => ?_) h1, .trans ?_ h2⟩
  · simp only [MonopoleFloer.gradient, h.starCurvature_eq hy, h.direction_eq y hy, Pi.smul_apply,
      h.field_eq y hy]
  · simp only [MonopoleFloer.gradient, diracOperator, h.dirac_eq hy,
      h.frameDeriv_eq hy _ fun _ _ => rfl]

end Locality

/-- Stationary pairs for a multiple of an exact field are solutions. -/
theorem ExactField.isPath_const_of_isStationary {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (G : ExactField o) {n : M → Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    {x : MonopoleFloer.Field M} (hx : IsStationary G.isFrame (fun y => G.vector (n y) y)
      (fun _ => (r • G.field, 0)) x) :
    IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 r fun _ => (x.1, (√r)⁻¹ • x.2) := by
  have h : (fun _ => (r • G.field, 0)) = LargeField.perturbation G.field 0 r :=
    funext fun _ => Prod.ext (funext₂ fun y k => (sub_zero (r * G.field y k)).symm) rfl
  exact LargeField.isPath_of_isStationary hr (h ▸ hx)

/-- Sections for a generator vanish on its lines, also for other fields that are equal near its
lines. -/
theorem PlugField.IsLabelSection.eq_zero_of_isTrajectory {M S : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
    {F : PlugField o ι a b c thin T L} {G G' : ExactField o} {n : M → Fin 3 → ℝ}
    {x : SymmetricProductSpace S g} {k : ℕ} {s : M → ℍ[ℝ]} (h : F.IsLabelSection G n x k s)
    (hG : ∀ y, s y = 0 → (∀ i, G'.frame i y = G.frame i y) ∧ G'.field y = G.field y) {γ : ℝ → M}
    (hγ : G'.IsTrajectory γ)
    (h1 : (∃ p ∈ points x, F.page (p, 3 / 2) ∈ range γ) ∨ k ≠ 0 ∧ F.winding (γ 0) = 0) :
    s (γ 0) = 0 := by
  obtain ⟨p, hp, t, ht⟩ | h1 := h1
  · obtain ⟨γ', hγ', h2⟩ := G.exists_isTrajectory (γ t)
    have h3 (r : ℝ) : s (γ' r) = 0 := by
      simpa using h.eq_zero _ (hγ'.comp_add r) (.inl ⟨p, hp, -r, by simp [h2, ht]⟩)
    have h4 : G'.IsTrajectory γ' := fun r => by
      obtain ⟨h4, h5⟩ := hG _ (h3 r)
      simpa only [ExactField.vector, h4, h5] using hγ' r
    have h5 := hγ.eq_of_eq h4 (s := t) (s' := 0) h2.symm (-t)
    rw [neg_add_cancel] at h5
    exact h5 ▸ h3 _
  · obtain ⟨γ', hγ', h2⟩ := G.exists_isTrajectory (γ 0)
    simpa [h2] using h.eq_zero γ' hγ' (.inr (by rwa [h2]))

/-- The lines of a generator that do not move are closed. -/
theorem PlugField.IsLabelSection.isClosed_setOf_mem {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
    [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
    {F : PlugField o ι a b c thin T L} {G : ExactField o} {n : M → Fin 3 → ℝ}
    {x : SymmetricProductSpace S g} {k : ℕ} {s : M → ℍ[ℝ]} (h : F.IsLabelSection G n x k s)
    {Z : Set (ℝ × M)} (hZ : Z = {p | G.field p.2 = 0 ∨ s p.2 = 0}) :
    IsClosed {p | (0, p) ∈ Z} := by
  refine isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun p hp => ?_)
  simp only [hZ, mem_compl_iff, mem_ofPred_eq, not_or] at hp ⊢
  exact (G.contMDiff.continuous.continuousAt.eventually_ne hp.1).and
    ((h.continuousAt p hp.1).eventually_ne hp.2)

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {δ₁ η₁ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o} {x : SymmetricProductSpace S g} {k : ℕ}

/-- **Monopoles near a generator for a path of metrics** differ from the solution near its lines by
phases, over an open set `O` in which nothing moves. -/
theorem AlignedField.SolvableSurface.AreLines.exists_hasPhaseNear
    {R : N.SolvableSurface he u G G k k 0 δ₁ η₁} (hT : R.HasTimes) (hRG : R.field = fun _ => G)
    {s₀ : M → ℍ[ℝ]} (hs₀ : F.IsLabelSection G (direction he u) x k s₀)
    (hRz : R.zeros = {p | G.field p.2 = 0 ∨ s₀ p.2 = 0})
    (hRs : R.still.surface R.ends R.surface ⊆ R.surface) (hδ₁ : δ₁ ≤ 1 / 10) (hη₁ : η₁ ≤ 1 / 4)
    (hR : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => k) (fun _ => F.short.rotation 0) R.ends R.surface R.σ R.weight R.test)
    (hD : IsPlugDiagram a b c T) (hB : H.core < B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    -- the path of metrics
    {E : ℝ → ExactField o} (hE : IsMildPath E) {l μ' : ℝ}
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (E s) l μ') (hEf : (E 0).frame = G.frame)
    (hEG : (E 0).field = G.field) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hu : u = fun y => (E 0).vector (n y) y)
    (h₁ : ∀ ς ∈ ({-1, 1} : Set ℝ), ∃ s, F.IsLabelSection (E 0) n x k s ∧
      R.still.IsEndSection R.unit R.length R.σ ς (E 0).field s)
    {W : ℝ → M → Fin 3 → ℝ} {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ s, IsVacuumData (E s).isFrame (fun y => (E s).vector (n y) y) (E s).field (W s) (τ s))
    -- the part of the manifold
    {O : Set M} (hO : IsOpen O) (hEO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ O,
      (∀ k, (E s).frame k y = (E 0).frame k y) ∧ (E s).field y = (E 0).field y)
    (hZO : ∀ y, (0, y) ∈ R.zeros → y ∈ O)
    (hRO : ∀ j, (R.still.chart j).toFun '' (R.still.chart j).region ⊆ O)
    (hFO : F.short.image F.short.radius ⊆ O)
    -- the monopoles
    {ε₀ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
    (hε₀ : F.IsFine ε₀) (hz : R.AreLines x x ε₀ x₁ x₂ z) {C₀ : ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {s : ℕ → ℝ} (hsI : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    {y : ℕ → MonopoleFloer.Field M}
    (hy : ∀ᶠ i in atTop, IsStationary (E (s i)).isFrame (fun y => (E (s i)).vector (n y) y)
        (fun _ => (r i • (E (s i)).field, 0)) (y i) ∧
      F.HasLabel n ε₀ x k ((y i).1, (√(r i))⁻¹ • (y i).2) ∧
      VortexLine.energy (E (s i)).isFrame (fun y => (E (s i)).vector (n y) y)
        (fun y k => (E (s i)).form y fun _ => (E (s i)).frame k y) (W (s i))
          ((y i).1, (√(r i))⁻¹ • (y i).2) ≤ C₀)
    {Q : Set M} (hQ : IsCompact Q) (hQO : Q ⊆ O) : ∃ K₁, ∀ δ X : ℝ, 0 < δ → 0 < X →
      ∀ᶠ i in atTop, ∀ t, ∀ p ∈ Q, HasPhaseNear he u K₁ X δ
        (localScale (fun _ => r i • G.field) (r i) t p) (fun _ => y i) (fun _ => x₁ (r i))
          (t, p) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the frame
  obtain rfl := hEf.trans R.frame_first
  have hun : direction he u = n := hu ▸ ExactField.direction_eq hn1
  have hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) := by rwa [hun]
  have hu1 (y : M) : direction he u y ⬝ᵥ direction he u y = 1 := by rw [hun, hn1]
  have hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) := hu ▸ (E 0).contMDiff_vector_comp hn
  have hu0 : ∀ y, u y ≠ 0 := hu ▸ (E 0).vector_ne_zero hn1
  -- nothing moves over the part
  have hsame (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : IsSameOn (E s).isFrame he
      (fun y => (E s).vector (n y) y) u (E s).field G.field O :=
    ⟨hO, fun y hy => (hEO s hs y hy).1,
      fun y _ => (congrFun (ExactField.direction_eq hn1) y).trans (congrFun hun y).symm,
      fun y hy => (hEO s hs y hy).2.trans (congrFun hEG y)⟩
  have hWr (r t : ℝ) : R.perturbation r t = r • G.field :=
    AlignedField.SolvableSurface.perturbation_eq hRG r t
  -- the solution near the lines does not move
  have h2 : ∀ᶠ r in atTop, IsStationary he u (fun _ => (r • G.field, 0)) (x₁ r) := by
    filter_upwards [hz.eventually_isMovingLine] with r hr
    obtain ⟨-, S, w₀, w₁, h2, -, h3⟩ := hr.1
    obtain rfl : w₀ = r • G.field := (h2 (-S) le_rfl).symm.trans (hWr r _)
    exact (h3 _ (.inl rfl)).2.1.toIsStationary
  obtain ⟨D, hD'⟩ := hz.exists_integral_le
  obtain ⟨C₁, hC₁⟩ := exists_energy_le_of_starCurvature_le hdir
    (l := fun y k => (E 0).form y fun _ => (E 0).frame k y) (E 0).contMDiff_form.continuous
    ((hE.hasMildZeros 0 h0).integrable hn hn1 (hW 0)) D
  have hx₁ : ∀ᶠ r in atTop, F.HasLabel n ε₀ x k ((x₁ r).1, (√r)⁻¹ • (x₁ r).2) ∧
      VortexLine.energy he u (fun y k => (E 0).form y fun _ => (E 0).frame k y) (W 0)
        ((x₁ r).1, (√r)⁻¹ • (x₁ r).2) ≤ C₁ := by
    filter_upwards [h2, hz.eventually_hasLabel, hD'] with r h2 h3 h4
    exact ⟨hun ▸ h3.1, hC₁ _ ⟨h2.smooth.1,
      ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h2.smooth.2⟩ (h4 (x₁ r) (.inl rfl))⟩
  have h3 : ∀ᶠ r in atTop, ∀ t, z r t = x₁ r := by
    filter_upwards [hz.eventually_forall_exists_gaugeField_const hT hRG hs₀ hRz hδ₁ hη₁ hR
      hD hB hH hs hx (hv 0 h0) hEf hEG (hE.hasMildZeros 0 h0) hn hn1 hu h₁ (hW 0) hε₀ C₁, h2,
      hx₁] with r h3 h4 h5
    obtain ⟨γ, -, -, h6⟩ := h3 (x₁ r) h4 h5.1 (hu ▸ h5.2)
    exact h6
  -- a section with the zeros of the generator
  obtain ⟨p, κ, hκ, hκc, hκd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  have hZ (t : ℝ) (p : ℝ × M) (hp : p ∈ R.zeros) : (t, p.2) ∈ R.zeros := by
    rw [hRz] at hp ⊢
    exact hp
  obtain ⟨σ, hσs, hσ0, hσn⟩ := exists_static_isNearOver_of_norm_lt he hκ.continuous hZ
  have hσ : HasBoundedDerivs (E 0).frame fun _ => σ := hasBoundedDerivs_const he hσs
  have hσE (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (γ : ℝ → M) (hγ : (E s).IsTrajectory γ)
      (h : (∃ p ∈ points x, F.page (p, 3 / 2) ∈ range γ) ∨ k ≠ 0 ∧ F.winding (γ 0) = 0) :
      σ (γ 0) = 0 :=
    hσ0 (0, γ 0) (hRz ▸ .inr ((hs₀.congr hEf hEG).eq_zero_of_isTrajectory
      (fun y hy => hEO s hs y (hZO y (hRz ▸ .inr hy))) hγ h))
  -- the two solutions
  obtain ⟨E₀, hE₀⟩ := hz.exists_hasZeroLimit
  have h4 := hE₀ _ hσ hσ0 r hr
  let Z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M := ![fun i _ => y i, fun i => z (r i)]
  have hZl : ∀ j, HasZeroLimitOver he u O |E₀| r (fun i => R.perturbation (r i)) (fun _ => σ)
      (Z j) := by
    refine Fin.forall_fin_two.2 ⟨⟨?_, ?_, fun δ hδ => ?_⟩,
      HasZeroLimit.over ⟨h4.eventually_flow, ?_, h4.eventually_isVacuumOff⟩ O⟩
    · filter_upwards [hy] with i hi
      refine ⟨⟨hi.1.smooth.1.comp contMDiff_snd, hi.1.smooth.2.comp contMDiff_snd⟩,
        fun t p hp => ?_⟩
      obtain ⟨h5, h6⟩ := gradient_eq_zero_of_isSameOn (hsame _ (hsI i)) hi.1.gradient_eq_zero hp
      simp [Z, hWr, h5, h6, timeDeriv]
    · filter_upwards [hr.eventually_ge_atTop 0] with i hi S
      have h5 (t : ℝ) : timeDeriv 1 (fun _ : ℝ => y i) t = 0 :=
        Prod.ext (funext fun p => by simp [timeDeriv]) (funext fun p => by simp [timeDeriv])
      have h6 : extendedSection ((0, 0) : Extended M) = 0 := map_zero extendedSection
      simpa [Z, h5, h6] using by positivity
    · obtain ⟨ρ, hρ⟩ := PlugField.exists_le_norm_sq_add_of_isMildPath (C := C₀) hD hE hv hn hn1 hW
        hε₀ hx hσs.continuous hσE hδ
      filter_upwards [hy, hr.eventually_ge_atTop ρ, hr.eventually_gt_atTop 0]
        with i hi hri hr0 t p hp hpσ
      have h6 := hρ _ (hsI i) _ hri _ ((E (s i)).isPath_const_of_isStationary hr0 hi.1) hi.2.2
        hi.2.1 p hpσ
      rw [(hsame _ (hsI i)).field_eq p hp] at h6
      simp only [hWr]
      exact sqrt_dotProduct_smul_le hr0 h6
    · filter_upwards [h4.eventually_integral_le, hr.eventually_ge_atTop 0] with i hi hi0 S
      exact (hi S).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hi0)
  -- their size
  have hG0 {p : M} (hp : G.field p = 0) : p ∈ R.still.domain ∧ R.still.field p = 0 := by
    refine hT.mem_domain p (by_contra fun h => ?_)
    obtain ⟨c, hc, h5⟩ := hT.exists_le_dotProduct {p} isCompact_singleton (by simpa using h)
    obtain ⟨v, -, h6⟩ := h5 p rfl
    have h7 := h6 0
    simp [hRG, hp] at h7
    linarith
  have hun' (t : ℝ) (p : M) (_ : p ∈ O) (_ : G.field p ≠ 0) :
      R.still.unitField R.unit t p = (√(G.field p ⬝ᵥ G.field p))⁻¹ • G.field p := by
    by_cases hp : p ∈ R.still.domain
    · rw [StillSet.unitField, if_pos hp, ← R.field_eq t p (.inr hp), hRG]
    · have h5 : p ∉ R.ends := fun h5 => hp <|
        (R.still.carrier_subset (interior_subset (R.hasSurface.subset_interior h5))).imp
          (fun h6 => interior_subset h6)
          fun h6 => iUnion_mono (fun j => image_mono subset_closure) h6
      have h6 := R.isFilled t
      have h7 := h6.pos p
      have h8 := h6.field_eq p h5
      rw [hRG] at h8
      rw [h8, StillSet.unitField, if_neg hp, smul_dotProduct, dotProduct_smul, h6.dotProduct_self,
        smul_eq_mul, smul_eq_mul, mul_one, Real.sqrt_mul_self h7.le, inv_smul_smul₀ h7.ne']
  have hb : HaveBoundsOver he u r (fun i => R.perturbation (r i)) (R.still.unitField R.unit)
      (O ∩ {p | p ∈ R.still.domain → R.still.field p ≠ 0}) Z := by
    intro B hB hBO
    refine (IsMildPath.haveBoundsOver (C := max C₀ C₁) (J := Fin 2) (s := ![s, fun _ => 0])
      (x := ![fun i => ((y i).1, (√(r i))⁻¹ • (y i).2),
        fun i => ((x₁ (r i)).1, (√(r i))⁻¹ • (x₁ (r i)).2)])
      hn hn1 hdir hu1 hun' hr hE hW hsame (Fin.forall_fin_two.2 ⟨hsI, fun _ => h0⟩)
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩) B hB fun p hp => ⟨(hBO hp).1, fun h5 =>
        (hBO hp).2 (hG0 h5).1 (hG0 h5).2⟩).imp fun κ₁ h5 => ?_
    · filter_upwards [hy, hr.eventually_gt_atTop 0] with i hi hri
      exact ⟨(E (s i)).isPath_const_of_isStationary hri hi.1, hi.2.2.trans (le_max_left _ _)⟩
    · filter_upwards [hr.eventually h2, hr.eventually hx₁, hr.eventually_gt_atTop 0]
        with i h5 h6 hri
      rw [← hEG, hu] at h5
      exact ⟨(E 0).isPath_const_of_isStationary hri h5, (hu ▸ h6.2).trans (le_max_right _ _)⟩
    · filter_upwards [h5, hr.eventually h3, hr.eventually_gt_atTop 0] with i h5 h6 hri
      obtain ⟨l, v, h7, h8⟩ := h5
      refine ⟨l, v, fun t p hp => ⟨(congrFun (hWr _ t) p).trans (h7 t p hp).1, (h7 t p hp).2⟩,
        Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · simpa [smul_inv_smul₀ (Real.sqrt_pos.2 hri).ne', Z] using h8 0
      · simpa [smul_inv_smul₀ (Real.sqrt_pos.2 hri).ne', Z, h6] using h8 1
  have hb₁ : HaveBoundsOver he u r (fun i => R.perturbation (r i)) (R.still.unitField R.unit)
      {p | p ∈ R.still.domain → R.still.field p ≠ 0} fun (_ : Unit) i => z (r i) :=
    hT.haveBoundsOver hB hH hdir hu1 hr hκ.continuous hκc.injective hσ hσn (D := D) (fun _ => h4)
      (by
        filter_upwards [hr.eventually h3, hr.eventually hD'] with i h5 h6 _
        exact (Eventually.of_forall fun t => by rw [h5]; exact h6 _ (.inl rfl)).frequently)
  -- their labels
  have hl : ∀ j, ∀ᶠ i in atTop, ∀ t, ∃ x', F.HasLabel (direction he u) ε₀ x k x' ∧
      ∀ p, ‖(√(r i))⁻¹ • (Z j i t).2 p - x'.2 p‖ ≤ 1 / 16 := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · filter_upwards [hy] with i hi t
      exact ⟨_, hun ▸ hi.2.1, fun p => by simp [Z]⟩
    · filter_upwards [hr.eventually hx₁, hr.eventually h3] with i hi h7 t
      exact ⟨_, hun ▸ hi.1, fun p => by simp [Z, h7]⟩
  -- the lines of the generator
  have hL := hs₀.isClosed_setOf_mem hRz
  have hχ : R.still.AreCutoffs (1 / 4) R.cutoff := { R.areCutoffs with
    exists_slow := fun j => by
      obtain ⟨Λ, hΛ, c, hc, h2⟩ := R.areCutoffs.exists_slow j
      refine ⟨Λ, hΛ, c, hc, fun p hp hp' => ⟨(h2 p hp hp').1, fun h3 h4 i =>
        ((h2 p hp hp').2 h3 h4 i).trans (by gcongr)⟩⟩ }
  have hTO : R.tube.image R.tube.radius ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact hFO ⟨p, hp.trans_le R.radius_le, rfl⟩
  obtain ⟨K₁, h5⟩ := hR.exists_hasPhaseNear_over hus hu0 R.hasSurface (R.isSlow.mono hδ₁) hχ hr
    (fun i t p hp => R.perturbation_eq_smul _ t fun t => R.field_eq t p (.inr hp))
    (fun i t _ p hp => R.perturbation_short hT hs _ t p (hp.trans_le R.radius_le))
    ⟨hκ, hκc.injective, hκd⟩ (fun η hη => R.exists_dist_le_of_norm_lt hT.mem_domain hσn hη) hO
    hL.isCompact hZO hRO (fun _ => hTO) (fun p hp => hZ 0 p (.inl (hRs hp))) hZl hb
    (fun j _ ς => ⟨R.radius / 2, ⟨half_pos R.radius_pos, half_lt_self R.radius_pos⟩,
      R.eventually_hasWinding_of_subset hT.mem_domain (R.perturbation_short hT hs) hus hu0 hD
        (by simpa using hx) (hv 0 h0) (hv 0 h0) (hun ▸ h₁ (-1) (.inl rfl))
        (hun ▸ h₁ 1 (.inr rfl)) hr hκ.continuous hκc.injective hσn hFO (hZl j) hb hε₀
        ((hl j).mono fun i hi =>
          ⟨(Eventually.of_forall hi).frequently, (Eventually.of_forall hi).frequently⟩) ς⟩)
    (fun B hB hBO η hη =>
      hz.eventually_isNearOver hκ hr hb₁ B hB (hBO.trans inter_subset_right) hη) hQ hQO
  refine ⟨K₁, fun δ X hδ hX => ?_⟩
  filter_upwards [h5 δ X hδ hX, hr.eventually h3] with i h5 h6 t p hp
  have h7 := h5 t p hp
  have h8 : Z 1 i = fun _ => x₁ (r i) := funext h6
  have h9 : R.perturbation (r i) = fun _ => r i • G.field := funext (hWr (r i))
  rw [h8, h9] at h7
  exact h7

end SeibergWitten.HeegaardPlug
