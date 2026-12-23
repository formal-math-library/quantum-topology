/-
The start lines of a surface with a page pass this page at a bounded time.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelChange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideSetExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartLabels

/-!
# Start lines that pass a page

Some solutions for large multiples of a field are known: their zeros tend to the lines of a
generator and to one page outside the plug. The numbers of zeros near the short orbit differ at the
two ends. So the spinors are small at a point of this page off the short orbit, at a time that is
bounded for all fields of the plug.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.mem_plane_of_mem_zeros`: near the short
  orbit all zeros are on the page.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines.eventually_exists_small`
-/

open Filter HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology
open SeibergWitten.LargeField (alphaPart)
open SeibergWitten.MovingPath (scaledPath)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ ε₀ : ℝ} {C : ℕ → ℝ} {x : SymmetricProductSpace S g} {k m n : ℕ} {σ : ℂ}

omit [T2Space M] [CompactSpace M] in
/-- **Near the short orbit** the zeros of a surface of a generator with a page are on the page. -/
theorem AlignedField.RigidSurface.mem_plane_of_mem_zeros
    {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {y : SymmetricProductSpace S g}
    (R : N.RigidSurface K κ ℓ C η (fun _ => x) u G₁ G₂ y k m n δ₁ η₁ (some σ))
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A) (hμ : 0 < μ) (hd : 0 ≤ d) (hε : 0 < ε)
    (hB : H.radius 0 < B) (hx : ∀ p ∈ points x, p ∉ c.symm '' closedBall 0 1) {p : ℝ × M}
    (hp : p ∈ R.zeros) (hpA : p.2 ∉ A) (hps : p.2 ∈ F.short.image F.short.radius)
    (hp0 : F.winding p.2 ≠ 0) : p ∈ F.plane σ := by
  obtain h1 | h1 | ⟨-, t, h1⟩ := hp
  · refine h1.resolve_left fun h1 => ?_
    obtain ⟨ζ, hζ, q, hq, -, h2⟩ :=
      (R.isGuided.mem_surface_iff_of_mem_short hD.lt hD.irrational hμ hd hB hps).1 h1
    obtain ⟨s, hs, h3⟩ := hps
    exact PlugField.page_ne_short hD.lt hD.irrational
      ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset) (hx q hq)
      ⟨by linarith [hζ.2], by linarith [hζ.1]⟩ hs ((congrArg Prod.snd h2).trans h3.symm)
  · obtain ⟨h2, h3⟩ := N.field_eq_of_notMem hA hB hpA
    rw [← h2, h1, zero_dotProduct] at h3
    exact absurd h3 zero_ne_one
  · exact absurd ((F.winding_eq_zero_iff _).2 ⟨t, h1.symm⟩) hp0

variable {v : M → Fin 3 → ℝ} {G : ExactField o} {x₁ x₂ : ℝ → MonopoleFloer.Field M}
  {z : ℝ → ℝ → MonopoleFloer.Field M}
  {R : N.RigidSurface K κ ℓ C η (fun _ => x) (fun y => ∑ j, v y j • N.frame j y) G G x k m n δ₁ η₁
    (some σ)}

/-- **Start lines pass their page** at a bounded time, if the labels of their ends differ and their
energy is bounded. -/
theorem AlignedField.RigidSurface.AreLines.eventually_exists_small (h : R.AreLines x ε₀ x₁ x₂ z)
    (hkm : k ≠ m) (hRG : R.field = fun _ => G) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hD : IsPlugDiagram a b c T) (hA : IsClosed A)
    (hAF : Disjoint A F.middle) (hFA : F.handles ⊆ A)
    (hAt : ∀ y ∈ A, ∃ t : ℝ, (|t - 1| < 1 / 8 ∨ |t - 2| < 1 / 8) ∧
      F.winding y = Complex.exp (2 * Real.pi / T * (t * Complex.I)))
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 4)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hs : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    (hFt : F.IsThin) (hε₀ : F.IsFine ε₀)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hσ : σ.im ∈ Ioo (11 / 4) (13 / 4)) {S₀ : ℝ}
    (hS₀ : ∀ p ∈ F.plane σ, ε₀ / 2 < ‖F.winding p.2‖ → |p.1| ≤ S₀) (D : ℝ) :
    ∀ᶠ r in atTop, (∀ s t, s ≤ t →
      ∫ t in s..t, fieldNorm N.frame 0 (MonopoleFloer.timeDeriv 1 (z r) t) ^ 2 ≤ D * r) →
        ∃ t, |t| ≤ S₀ + 1 ∧ ∃ y ∈ F.slab (11 / 4) (13 / 4), ε₀ ≤ ‖F.winding y‖ ∧
          ‖alphaPart (F.field y) (v y) ((√r)⁻¹ • (z r t).2 y)‖ ^ 2 < 3 / 4 := by
  have hT : 0 < T := by linarith [hD.lt]
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  have hdir : direction N.isFrame (fun y => ∑ j, v y j • N.frame j y) = v :=
    funext fun y => direction_sum_smul _ (by simpa only [dotProduct, ← sq] using hv1 y)
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction N.isFrame (fun y => ∑ j, v y j • N.frame j y)) := by
    rw [hdir]
    exact hv
  have hu1 (y : M) : direction N.isFrame (fun y => ∑ j, v y j • N.frame j y) y ⬝ᵥ
      direction N.isFrame (fun y => ∑ j, v y j • N.frame j y) y = 1 := by
    rw [hdir]
    exact hv1 y
  have hxc (p : S) (hp : p ∈ points x) : p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b :=
    mem_circleSet_of_mem_points hx hp
  have hxb (p : S) (hp : p ∈ points x) : p ∉ c.symm '' closedBall 0 1 :=
    disjoint_left.1 (hε₀.disjoint_basepoint p (hxc p hp)) ⟨_, mem_ball_self (by
      linarith [hε₀.pos]), (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩
  have hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) →
      ∀ p ∈ points (narrowDisc ε μ (fun _ => x) ζ), p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R :=
    ⟨0, fun _ _ p hp h => absurd h (hxb p hp)⟩
  by_contra hcon
  obtain ⟨r, hr, h0⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually h.eventually_isMovingLine)
  simp only [Classical.not_imp] at h0
  -- the lines as a sequence of paths
  have hflow (i : ℕ) : IsFlowOn N.isFrame (fun y => ∑ j, v y j • N.frame j y)
      (fun _ _ => (r i • G.field, 0)) univ (z (r i)) :=
    ⟨(h0 i).2.2.smooth, fun t _ => by
      rw [(h0 i).2.2.flow, AlignedField.RigidSurface.perturbation_eq hRG]⟩
  obtain ⟨Q, hQF, hQd, hQr, hQ, -⟩ := PlugField.exists_pathSequence hA hFA hv hv1 G.contMDiff
    (fun y hy => ⟨N.frame_eq y hy, by
      have h1 := (R.isGuided.eventually_field_eq_of_notMem hμ hy).self_of_nhds 0
      rw [hRG] at h1
      exact h1.trans (N.field_eq_of_notMem hA hB0 hy).1⟩) hr hflow fun i => (h0 i).1.1
  -- the circle about the short orbit
  have hc := hε₀.isLabelDisc_short hxc hD
  let E (ζ : ℂ) : M := F.short (0, F.short.radius / 2 * ζ)
  have hEs (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1) : E ζ ∈ F.short.image F.short.radius := by
    refine ⟨_, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hζ
    change ‖(F.short.radius / 2 * ζ : ℂ)‖ < F.short.radius
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_ofNat, hζ, mul_one,
      Real.norm_of_nonneg F.short.radius_pos.le]
    exact half_lt_self F.short.radius_pos
  have hEε (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1) : ε₀ ≤ ‖F.winding (E ζ)‖ :=
    hc.le_norm_winding ζ (mem_sphere_zero_iff_norm.1 hζ)
  have hEA (ζ : ℂ) (hζ : ζ ∈ sphere (0 : ℂ) 1) : E ζ ∉ A := fun h1 => disjoint_left.1 hAF h1
    (F.screen_subset_middle hD.lt (hc.mem_screen ζ (mem_sphere_zero_iff_norm.1 hζ).le))
  have hEc : IsCompact (E '' sphere 0 1) := (isCompact_sphere 0 1).image_of_continuousOn
    (hc.contMDiffOn.continuousOn.mono (sphere_subset_ball (by norm_num)))
  have hO : IsOpen (F.short.image F.short.radius ∩ Aᶜ) :=
    (F.short.isOpen_image F.isFrame le_rfl).inter hA.isOpen_compl
  have hwc := F.contMDiff_winding.continuous
  have hplane {p : ℝ × M} (hp : p ∈ R.zeros) (h1 : p.2 ∈ F.short.image F.short.radius ∩ Aᶜ)
      (h2 : F.winding p.2 ≠ 0) : p ∈ F.plane σ :=
    R.mem_plane_of_mem_zeros hD hA hμ hd hε.1 hB0 hxb hp h1.2 h1.1 h2
  have key {J : Set ℝ} {Z O : Set M} (hZ : IsCompact Z) (hZE : Z ⊆ E '' sphere 0 1) (hO : IsOpen O)
      (hZO : Z ⊆ O) (hJ : ∀ t ∈ J, ∀ p ∈ R.zeros, |t - p.1| ≤ 1 → p.2 ∉ O) :=
    h.eventually_forall_le_norm_sq hu hu1 hD hA hAF hF hκ hℓ hμ hd ⟨hε.1, by linarith [hε.2]⟩ hB hH
      hq hr hZ (disjoint_left.2 fun y hy => by
        obtain ⟨ζ, hζ, rfl⟩ := hZE hy
        exact hEA ζ hζ) hO hZO hJ
  -- small spinors are on the page
  have h1 := key (J := univ) (Z := E '' sphere 0 1 \ interior (F.slab (11 / 4) (13 / 4)))
    (O := F.short.image F.short.radius ∩ Aᶜ ∩
      {y | F.winding y ≠ ‖F.winding y‖ * Complex.exp (2 * Real.pi / T * (σ.im * Complex.I))})
    (hEc.diff isOpen_interior) sdiff_subset (hO.inter (isOpen_ne_fun hwc (by fun_prop)))
    (by
      rintro _ ⟨⟨ζ, hζ, rfl⟩, h1⟩
      refine ⟨⟨hEs ζ hζ, hEA ζ hζ⟩, fun h2 => h1 ?_⟩
      have h3 : F.winding (E ζ) ≠ 0 := norm_pos_iff.1 (hε₀.pos.trans_le (hEε ζ hζ))
      obtain ⟨s, t, ht, h4⟩ := F.exists_winding_eq hT (s := σ.im) (t := σ.im)
        (mem_iUnion₂.2 ⟨σ.im, ⟨le_rfl, le_rfl⟩, F.mem_slice_iff.2 h2⟩) h3
      refine mem_interior_iff_mem_nhds.2 (F.slab_mem_nhds hT h4 ?_)
      rw [show t = σ.im from le_antisymm ht.2 ht.1]
      simpa using hσ)
    fun t _ p hp _ h1 => h1.2 (F.mem_slice_iff.1 (PlugField.mem_slice_of_mem_plane
      (hplane hp h1.1 fun h2 => h1.2 (by simp [h2]))))
  -- and at bounded times
  have h2 := key (J := {t | S₀ + 1 < |t|}) (Z := E '' sphere 0 1)
    (O := F.short.image F.short.radius ∩ Aᶜ ∩ {y | ε₀ / 2 < ‖F.winding y‖}) hEc subset_rfl
    (hO.inter (isOpen_lt continuous_const hwc.norm))
    (by
      rintro _ ⟨ζ, hζ, rfl⟩
      exact ⟨⟨hEs ζ hζ, hEA ζ hζ⟩, (half_lt_self hε₀.pos).trans_le (hEε ζ hζ)⟩)
    fun t ht p hp htp h1 => by
      have h2 := hS₀ p (hplane hp h1.1 (norm_pos_iff.1 ((half_pos hε₀.pos).trans h1.2))) h1.2
      have h3 : S₀ + 1 < |t| := ht
      linarith [abs_sub_abs_le_abs_sub t p.1]
  obtain ⟨t₀, h3⟩ := h.exists_forall_isNearLabel hu hu1 hD hA hAF hAt hF hκ hℓ hμ hd hε hB hH hs hq
    hr hFt hε₀ (by rintro y (rfl | rfl) <;> exact hx)
    (fun W hW => ⟨0, fun _ _ _ _ => mem_of_mem_nhds hW⟩)
    (fun W hW => ⟨0, fun _ _ _ _ => mem_of_mem_nhds hW⟩) hQF (hQd.trans hdir.symm) hQ
  obtain ⟨i, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨t, -, ζ, hζ, h4⟩ := ((h3 (-t₀ - 1)).1 (by linarith)).exists_mem_smallSet
    ((h3 (t₀ + 1)).2 (by linarith)) hkm hFt hD hε₀ hxc (hQF i) (by
      rw [hQ]
      exact ⟨(hflow i).1.1, ((√(r i))⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
        (hflow i).1.2⟩)
  rw [mem_smallSet_iff (hQF i), hQ, hQd] at h4
  have hζ' : ζ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hζ
  rw [hdir] at h1 h2
  have h5 : E ζ ∈ F.slab (11 / 4) (13 / 4) := by
    by_contra h5
    linarith [h1 t trivial (E ζ) ⟨⟨ζ, hζ', rfl⟩, fun h6 => h5 (interior_subset h6)⟩]
  refine (h0 i).1.2 ⟨t, ?_, E ζ, h5, hEε ζ hζ', h4⟩
  by_contra! h6
  linarith [h2 t h6 (E ζ) ⟨ζ, hζ', rfl⟩]

end SeibergWitten.HeegaardPlug
