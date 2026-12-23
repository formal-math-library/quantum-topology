/-
The lines of a generator are a uniform surface where nothing moves.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillGuide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformGuided
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformSteady

/-!
# The uniform surface of a generator

The constant disc of a generator is followed by a field that does not move, for all fine fields. Its
surface consists of the lines of the generator at all times, and its section does not move. The
bounds of the surface do not depend on the height of the barriers on the handles.

## Main result

* `SeibergWitten.HeegaardPlug.exists_uniformSurface_const`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer
open Manifold Metric Set
open SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L w δ₀ : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The surface of a generator**, where nothing moves, for all fine fields. Its bounds do not
depend on the height of the barriers. -/
theorem exists_uniformSurface_const (hD : IsPlugDiagram a b c T) (hF : IsThinning F) {H₁ H₂ : Set M}
    (hFH : ∀ n, (F n).HasClasses H₁ H₂) {E : ℝ}
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField E 0)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
    (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : SymmetricProductSpace S g} (Dx : RegularDisc p a b (c.symm 0) x x (.const _ x) 0)
    {x' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x) {δ₁ η₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hη₁ : 0 < η₁) :
    ∃ (κ ℓ : ℝ) (C : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ), 0 < κ ∧ 0 < ℓ ∧
      HoldsWithScale F w A P ν ε δ fun {i d H _ _} s η N =>
        ∀ {u : (x : M) → TangentSpace (𝓡 3) x}
          (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
          (hu0 : ∀ x, u x ≠ 0), N.IsFitting (direction N.isFrame u) →
          (∀ t, SymmetricProductSpace.mk t = x → IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i)
            (fun i => ι ∘ b i) (ι (c.symm 0)) (ι ∘ t)
              (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0))) →
          ∀ G, N.IsStill η x' G → ∀ k : ℕ, k < T →
            ∃ R : N.RigidSurface (K d H.stretch H.radius) κ ℓ C η
                (fun ζ => stripForm (.const _ x) (ζ.re, ζ.im)) u G G x k k 0 δ₁ η₁,
              R.field = (fun _ => G) ∧ R.curve = (fun j => (N.guide j fun _ => x' j).curve) ∧
                R.zeros = {p | G.field p.2 = 0 ∨ R.static p.2 = 0} ∧
                R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k)
                  (fun _ => k) (fun _ => k) (fun _ => (F i).short.rotation 0) R.ends
                  (N.surface (fun ζ => stripForm (.const _ x) (ζ.re, ζ.im)) R.curve) R.σ R.weight
                  R.test ∧
                (∀ t, R.unit t = R.unit 0 ∧ R.length t = R.length 0 ∧ R.σ t = R.σ 0) ∧
                  R.IsUniform s fun j _ => x' j := by
  have hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) :=
    ⟨Dx.isWhitneyDisk.2.2.1 ⟨I, by simp⟩ (by simp) (by simp),
      Dx.isWhitneyDisk.2.2.2 ⟨I, by simp⟩ (by simp) (by simp)⟩
  obtain ⟨hxn, hxc⟩ := hD.nodup_points hx
  have h12 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have hKc : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn
      (c.continuousOn_symm.mono (h12.trans hD.closedBall_subset))).isClosed
  have hc (q : ℝ × ℝ) : stripForm (.const (closedBall (0 : ℂ) 1) x) q = x := by
    rw [stripForm, diskExtension]
    split_ifs <;> rfl
  obtain ⟨C', hC'⟩ := Dx.exists_areClocks hKc hxn fun s hs h => hxc s hs (image_mono h12 h)
  obtain ⟨C, hC⟩ := Finite.exists_le fun j => |x' j|
  have hC0 (k : ℕ) : 0 ≤ (fun _ => |C|) k := abs_nonneg C
  have hCx (j) : |x' j| ≤ |C| := (hC j).trans (le_abs_self C)
  obtain ⟨d₀, K, hK⟩ := exists_forall_handle (exists_forall_isGuided_const (o := o) (ι := ι)
    (L := L) hD hw hA.pos (fun j => ⟨hA.isCollar j, hA.isSqueeze j⟩) one_pos one_pos hC0)
  have hg : HoldsForFineFields F w A P ν ε δ fun {i d H μ _} η N => ∀ G, N.IsStill η x' G →
      let ξ j := (N.guide j fun _ => x' j).curve
      0 < μ ∧ (∀ j, IsEdge (zeroSign j) 1 (2 * 1) (fun _ => |C|) (ν j) fun _ => x' j) ∧
        IsMovingField (fun _ => G) (A i) G G ∧
        N.IsGuided |K d H.stretch H.radius| 1 1 η (fun _ => x) (fun _ => G) ξ
          (fun j => curlField (N.edgeForm η j fun _ => x' j)) ∧
        IsMovingCurve (fun _ => G) N.offAxes (N.surface (fun _ => x) ξ) := by
    refine .of_isFlat ⟨0, max d₀ 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩
    obtain ⟨hd₀, hd0⟩ := max_le_iff.1 hd
    filter_upwards [hA.eventually_isProductAt, hA.eventually_le,
      hA.tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with i hFA hδ hε
    rw [← hF.page_eq i, ← hF.height_eq i] at hFA
    refine .of_forall fun α H' _ _ => ?_
    filter_upwards [eventually_ge_atTop (H'.radius (d + 1) + 1)] with B hB
    obtain ⟨H₀, hH₀, h⟩ := hK d hd₀ H'
    obtain ⟨η₂, hη₂, h⟩ := h (thin i) (F i) (A i) (ε i) (δ i) B ⟨hA.pos_right i, hδ⟩ (by rwa [hH₀])
    filter_upwards [Ioc_mem_nhdsGT hη₂] with η hη
    have hη0 := hη.1
    filter_upwards [h η hη, Ioo_mem_nhdsGT (show 0 < η / (2 * |K d H'.stretch H'.radius| + 1) by
      positivity)] with μ h hμ N _ G hG
    obtain ⟨h1, h2, h3⟩ := h N x x' G hx (fun j => ⟨hx' j, hCx j⟩) hG
    have h4 := h3.mono hμ.1 (le_abs_self _) le_rfl (by
      have h4 := (lt_div_iff₀ (by positivity)).1 hμ.2
      nlinarith [hμ.1])
    exact ⟨hμ.1, h1, h2, h4, h4.isMovingCurve_const hD (hA.isClosed i) hFA hx one_pos hμ.1
      ⟨hA.pos_left i, hε⟩ hd0 hB⟩
  have hm : {ζ ∈ verticalStrip 0 1 | c.symm 0 ∈
      points (stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im))}.ncard = 0 := by
    simp only [hc]
    rw [show {ζ ∈ verticalStrip 0 1 | c.symm 0 ∈ points x} = ∅ from
      eq_empty_of_forall_notMem fun ζ h => hxc _ h.2 ⟨0, by simp, rfl⟩, ncard_empty]
  have hrig := exists_uniformSurface_of_isGuided hD hF hFH hv hshort hA hw Dx Dx Dx hC' one_pos
    one_pos (e := fun j _ => x' j) (fun j => isEdge_const (hCx j) hC0)
    (fun j s r _ => by rw [hc]; exact hx' j) hx' hx' hδ₁ hη₁ (fun _ => |C|)
    (fun d s r => |K d s r|) hm
  refine ⟨1, 1, fun _ => |C|, fun d s r => |K d s r|, one_pos, one_pos,
    (hrig.and (hg.and (hA.holds_exists_page_eq hF hD hw hx hx')).holdsWithScale).mono
      fun {i d H μ B} s η N h => ?_⟩
  intro u hu hu0 hfit hux G hG k hk
  obtain ⟨hrig, h, hd, -, hB, hε, hFA, -⟩ := h
  obtain ⟨hμ, h1, h2, h3, h4⟩ := h G hG
  have hq : (fun ζ : ℂ => stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)) = fun _ => x :=
    funext fun _ => hc _
  obtain ⟨R, hR1, hR2, hR3, -, hR4, hR5⟩ := hrig hu hu0 hfit hux G G hG hG k hk (fun _ => G)
    (fun j _ => x' j) h2 (hq ▸ h3) (hq ▸ h4)
    (fun j s t ht => N.curve_guide hμ j _ s (ht.2.trans (by positivity)))
    (fun s x => by simp; positivity) fun j => ⟨h1 j, tendsto_const_nhds, tendsto_const_nhds⟩
  have hξ : R.curve = fun j p => (N.guide j fun _ => x' j).curve (0, p.2) := by
    funext j p
    rw [R.curve_eq, hR2]
    simp [AlignedField.guide, edgeGuide, edgeCurve]
  have hB1 := H.strictMono_radius.monotone (show (1 : ℝ) ≤ d + 1 by linarith)
  obtain ⟨R', e1, e0, e2, e3, e4, e5, e6⟩ := R.exists_uniform_steady hD Dx.isWhitneyDisk
    Dx.hasExponentialEnds one_pos one_pos hμ hd ⟨hε.1, by linarith [hε.2]⟩ (by linarith)
    (hA.isClosed i) (fun q hq hq' => (hFA q hq hq').1) (contMDiff_direction N.isFrame u hu hu0)
    hfit.dotProduct_self hk hR1 (fun j s t => by rw [hξ]) hR4
  refine ⟨R', e1.trans hR1, ?_, ?_, e5, e4, e6 hR5⟩
  · rw [e0]
    funext j
    rw [R.curve_eq, hR2]
  rw [e2, e3]
  ext y
  have hN : G.field y.2 = 0 ↔ N.field y.2 = 0 := by
    obtain h5 | ⟨h5, h6⟩ := h3.field_eq_or 0 y.2
    · rw [h5]
    · refine iff_of_false (fun h7 => ?_) fun h7 => ?_
      · rw [h7, zero_dotProduct] at h6
        norm_num at h6
      · simp [h7] at h5
  by_cases hy : G.field y.2 = 0
  · exact iff_of_true (.inr (.inl (hN.1 hy))) (.inl hy)
  have h5 := AlignedField.surface_eq_prod (N := N) (x := x)
    (ξ := fun j p => (N.guide j fun _ => x' j).curve (0, p.2)) fun _ _ _ _ => rfl
  have h6 : y ∈ R.zeros ↔ y ∈ N.surface (fun _ => x) (fun j p =>
      (N.guide j fun _ => x' j).curve (0, p.2)) ∨ k ≠ 0 ∧ ∃ t, (F i).short (t, 0) = y.2 := by
    rw [← hξ, ← hq]
    exact or_congr .rfl (or_iff_right (mt hN.2 hy))
  rw [h6, h5]
  refine Iff.trans ?_ ((hR3 _ hy).symm.trans (or_iff_right hy).symm)
  simp [eq_comm]

end SeibergWitten.HeegaardPlug
