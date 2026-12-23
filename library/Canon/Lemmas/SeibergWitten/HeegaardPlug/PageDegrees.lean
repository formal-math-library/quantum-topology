/-
One more page outside a plug changes the degrees of the monopoles by two.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineReferences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticLocal
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLine

/-!
# Degrees along a page

Some solutions follow a page outside the plug. They lead from a generator to the same generator with
one point more of the short orbit. In the plug their zeros stay near the lines of the generator. So
both ends have the same phases over the rest of the surface, and their degrees differ by two.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.AreLines.eventually_exists_isReference`
-/

open Filter HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace Topology
open SeibergWitten.LargeField (alphaPart)
open SeibergWitten.MovingPath (scaledPath)
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L}

variable {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ ε₀ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {k m n : ℕ} [MeasurableSpace M] [BorelSpace M]

/-- **The zeros of a surface with a page** are not near the part `Q` of the pages near the middle
page, off the lines of the generator. -/
private theorem AlignedField.RigidSurface.exists_isOpen_zeros {x : SymmetricProductSpace S g}
    {σ₀ : ℂ} (R : N.RigidSurface K κ ℓ C η (fun _ => x) u G₁ G₂ x k m n δ₁ η₁ (some σ₀))
    (hR : ∀ j s, ∀ t ∈ Ico 0 (N.delay j), R.curve j (s, t) = R.curve j (0, t)) (hT : 6 < T)
    (hA : IsClosed A) (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 4)) (hB : H.radius 0 < B) {Q : Set S} (hQ : c.symm 0 ∉ Q)
    (hQx : ∀ p ∈ points x, p ∉ Q) :
    ∃ O, IsOpen O ∧ F.page '' Q ×ˢ Icc (11 / 8) (13 / 8) ⊆ O ∧ ∀ p ∈ R.zeros, p.2 ∉ O := by
  have hσ₀ := R.im_mem σ₀ rfl
  refine ⟨({y | (0, y) ∈ N.surface (fun _ => x) R.curve} ∪ F.slab σ₀.im σ₀.im ∪
    {y | N.field y = 0})ᶜ, ?_, ?_, ?_⟩
  · exact (((AlignedField.isClosed_surface R.isMovingCurve).preimage (.prodMk_right 0)).union
      (F.isCompact_slab _ _).isClosed).union
        (isClosed_eq N.contMDiff.continuous continuous_const) |>.isOpen_compl
  · rintro _ ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
    have hp0 : p ≠ c.symm 0 := fun h => hQ (h ▸ hp)
    have hpF : (p, t) ∈ F.page.source :=
      PlugField.mem_page_source_of_mem_Ioo hp0 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpA : F.page (p, t) ∉ A :=
      hF _ hpF ⟨by linarith [ht.1, hε.2], by linarith [ht.2, hε.2]⟩
    rintro ((h | h) | h)
    · let ζ : ℂ := ⟨2 - t, F.height p⟩
      have h1 : F.pageMap (ζ, p) = (0, F.page (p, t)) :=
        Prod.ext (sub_self _) (congrArg F.page (Prod.ext rfl (sub_sub_cancel 2 t)))
      exact hQx p (R.isGuided.mem_points_of_mem_surface hμ hB hε.1 (ζ := ζ)
        ⟨by linarith [ht.2, hε.2], by linarith [ht.1, hε.2]⟩ hp0 (h1 ▸ hpA) (h1 ▸ h)) hp
    · obtain ⟨t', ht', h1⟩ := mem_iUnion₂.1 h
      exact F.notMem_slice (by linarith) (F.winding_page _ hpF)
        (by linarith [ht'.1, ht.2, hσ₀.1]) (by linarith [ht'.2, ht.1, hσ₀.2]) h1
    · obtain ⟨h1, h2⟩ := N.field_eq_of_notMem hA hB hpA
      rw [← h1, h, zero_dotProduct] at h2
      exact zero_ne_one h2
  · rintro ⟨s, y⟩ ((h | h) | h | ⟨-, t, h⟩) h1
    · rw [AlignedField.surface_eq_prod hR] at h
      exact h1 (.inl (.inl h.2))
    · exact h1 (.inl (.inr (mem_iUnion₂.2
        ⟨_, ⟨le_rfl, le_rfl⟩, PlugField.mem_slice_of_mem_plane h⟩)))
    · exact h1 (.inr h)
    · refine h1 (.inl (.inr (mem_iUnion₂.2 ⟨_, ⟨le_rfl, le_rfl⟩, 0, le_rfl, ?_⟩)))
      rw [(F.winding_eq_zero_iff _).2 ⟨t, h.symm⟩, Complex.ofReal_zero, zero_mul]

variable [ConnectedSpace M] {J : Type*} {gen : J → SymmetricProductSpace S g} {x : J} {σ₀ : ℂ}
  {G : ExactField o} {x₁ x₂ : ℝ → MonopoleFloer.Field M} {z : ℝ → ℝ → MonopoleFloer.Field M}
  {R : N.RigidSurface K κ ℓ C η (fun _ => gen x) u G G (gen x) k (k + 1) 2 δ₁ η₁ (some σ₀)}

/-- **One more page** changes the degrees of the monopoles near a generator by two, if they have the
same phases over the rest of the surface. -/
theorem AlignedField.RigidSurface.AreLines.eventually_exists_isReference
    (h : R.AreLines (gen x) ε₀ x₁ x₂ z)
    (hR : ∀ j s, ∀ t ∈ Ico 0 (N.delay j), R.curve j (s, t) = R.curve j (0, t))
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0)
    (hD : IsPlugDiagram a b c T) (hA : IsClosed A) (hAF : Disjoint A F.middle)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 4)) (hB : H.radius (d + 1) + 1 ≤ B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖) (hFt : F.IsThin)
    (hε₀ : F.IsFine ε₀) {Q : DataPath M} (hQ1 : ∀ p, Q.direction p ⬝ᵥ Q.direction p = 1)
    {G₀ : ExactField o} (hQ : IsFieldPath Q G₀) (hG₀ : G₀.frame = N.frame)
    (hQu : direction N.isFrame u = Q.direction) {Z : Set S} (hZ : IsCompact Z)
    (hZ1 : Disjoint Z (c.symm '' closedBall 0 1))
    (hZ2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint Z (chartDisc p ε₀))
    (hgen : ∀ j, gen j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hk : ((k + 1 : ℕ) : ℝ) < T) {v : J → M → Fin 3 → ℝ} (hv : v x = G.field) :
    ∀ᶠ r in atTop, ∃ z₀ z₁ i, F.IsReference Q gen v ε₀ r (gen x, k) z₀ i ∧
      F.IsReference Q gen v ε₀ r (gen x, k + 1) z₁ (i - 2) ∧
        F.phaseClass Q.direction Z z₀ z₁ = 1 := by
  have hZ0 : c.symm 0 ∉ Z := fun h => disjoint_left.1 hZ1 h ⟨0, by simp, rfl⟩
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius.monotone (show (0 : ℝ) ≤ d + 1 by linarith)]
  have hQc := Q.contMDiff_direction
  have hZF : Z ×ˢ Icc (11 / 8 : ℝ) (13 / 8) ⊆ F.page.source := fun q hq =>
    PlugField.mem_page_source_of_mem_Ioo (fun h => hZ0 (h ▸ hq.1))
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  -- the solutions have no zeros over `Z`
  have hclear : ∀ᶠ r in atTop, ∀ t, F.IsClear Q.direction Z (scaledPath r (z r) t) := by
    refine eventually_iff_seq_eventually.2 fun r hr => ?_
    obtain ⟨O, hO, hZO, hRO⟩ := R.exists_isOpen_zeros hR hD.lt hA (fun q hq hq' => (hF q hq hq').1)
      hμ hε hB0 hZ0 fun p hp hpZ => disjoint_left.1 (hZ2 p
        (mem_circleSet_of_mem_points (hgen x) hp)) hpZ
          ⟨_, mem_ball_self hε₀.pos, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩
    have h1 := h.eventually_forall_le_norm_sq (contMDiff_direction N.isFrame u hu hu0)
      (fun y => dotProduct_direction_self N.isFrame u (hu0 y)) hD hA hAF hF hκ hℓ hμ hd
      ⟨hε.1, by linarith [hε.2]⟩ hB hH ⟨0, fun ζ _ p hp hpc => absurd
        (image_mono (closedBall_subset_closedBall one_le_two) hpc)
          ((hD.nodup_points (hgen x)).2 p hp)⟩ hr (J := univ)
      ((hZ.prod isCompact_Icc).image_of_continuousOn (F.page.continuousOn.mono hZF))
      (disjoint_left.2 ?_) hO hZO fun t _ p hp _ => hRO p hp
    · filter_upwards [h1, hr.eventually h.eventually_isMovingLine] with i h1 h2 t
      refine ⟨continuous_const.smul (isSmoothField_slice h2.2.smooth t).2.continuous,
        fun p hp t' ht' h0 => ?_⟩
      have h3 := h1 t trivial _ ⟨(p, t'), ⟨hp, ht'⟩, rfl⟩
      rw [hQu, h0] at h3
      norm_num at h3
    · rintro _ ⟨q, hq, rfl⟩
      exact (hF q (hZF hq) ⟨by linarith [hq.2.1, hε.2], by linarith [hq.2.2, hε.2]⟩).1
  filter_upwards [hclear, h.eventually_isMovingLine, h.eventually_exists_isReference_ends hQ1 hFt
    hε₀ hZ hZ1 hZ2 hQ hG₀ hQu hgen (lt_of_le_of_lt (by simp) hk) hk hv hv]
    with r hr h1 ⟨z₀, z₁, i, ⟨h2, h3⟩, h4, h5⟩
  refine ⟨z₀, z₁, i, h2, h4, ?_⟩
  obtain ⟨t₀, -, h3⟩ := h3.exists
  obtain ⟨t₁, -, h5⟩ := h5.exists
  have h6 : F.phaseClass Q.direction Z (scaledPath r (z r) t₀) (scaledPath r (z r) t₁) = 1 :=
    PlugField.phaseClass_eq_one hFt hZ0 hQ1 hQc.continuous hZ
      (continuous_const.smul h1.2.smooth.2.continuous) fun t _ => hr t
  have h7 := h4.isClear hQ1 hε₀ hZ1 hZ2 hgen
  have h8 := PlugField.phaseClass_mul_phaseClass hFt hZ0 hQ1 hQc.continuous (hr t₀)
    (h2.isClear hQ1 hε₀ hZ1 hZ2 hgen) h7
  rwa [h3, one_mul, ← PlugField.phaseClass_mul_phaseClass hFt hZ0 hQ1 hQc.continuous (hr t₀) (hr t₁)
    h7, h5, h6, one_mul] at h8

end SeibergWitten.HeegaardPlug
