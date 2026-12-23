/-
Moving fields that run forward, along a function.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowthRules
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.LargeField.ZerosCurvature

/-!
# Fields that run forward

An aligned field is changed in a small set, perhaps together with its frame, and the new field may
move there. If some function still grows along it, then there is a function that grows along it
everywhere but on some closed pages, and is constant near each zero.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.RunsForward`: moving fields that run forward.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.RunsForward.exists_growsAt`: functions that grow.
-/

open Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The moving field `G` is bounded and has the frame `e`. It moves in the closed set `C` only, and
elsewhere it has the lines of the aligned field `N`. It **runs forward**: in `C` a function grows
along it which does not fall along `N` elsewhere, off some closed pages, and is constant near each
zero. -/
structure AlignedField.RunsForward (N : AlignedField F A H P ν ε δ μ B)
    (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (C : Set M) (G : ℝ → ExactField o) : Prop where
  isClosed : IsClosed C
  subset : C ⊆ A
  frame_eq (s : ℝ) : (G s).frame = e
  frame_eq_of_notMem (x : M) (hx : x ∉ C) (k : Fin 3) : e k x = N.frame k x
  field_eq (s : ℝ) {x : M} (hx : x ∉ C) : (G s).field x = N.field x
  exists_norm_le : ∃ D, ∀ s x, ‖(G s).field x‖ ≤ D
  exists_function : ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
    (∀ j, ∀ᶠ y in 𝓝 (N.handle j 0), f y = f (N.handle j 0)) ∧
    (∀ x ∉ interior F.screen, x ∉ C → 0 ≤ N.gradient f x ⬝ᵥ N.field x) ∧
    ∃ r > 0, ∀ s, ∀ x ∈ C, r ≤ (G s).gradient f x ⬝ᵥ (G s).field x

namespace AlignedField.RunsForward

variable {N : AlignedField F A H P ν ε δ μ B} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {C : Set M} {G : ℝ → ExactField o} (h : N.RunsForward e C G)

include h

/-- Off the set where the field moves, the components of differentials are those for the aligned
field. -/
theorem gradient_eq (s : ℝ) (f : M → ℝ) {x : M} (hx : x ∉ C) :
    (G s).gradient f x = N.gradient f x := by
  funext k
  rw [ExactField.gradient, ExactField.gradient, frameDeriv, frameDeriv, h.frame_eq,
    h.frame_eq_of_notMem x hx]

/-- **There is a function that grows** along a field that runs forward, everywhere but on some
closed pages. It is constant near the zeros. -/
theorem exists_growsAt [T2Space M] [CompactSpace M] (hB : H.core < B) (hFA : Disjoint F.screen A)
    {τ : M → ℝ} (hτ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ τ)
    (hτN : ∀ x ∉ interior F.screen, N.field x ≠ 0 → 0 < N.gradient τ x ⬝ᵥ N.field x) {O : Set M}
    (hO : ∀ j, O ∈ 𝓝 (N.handle j 0)) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      (∀ j, ∀ᶠ y in 𝓝 (N.handle j 0), f y = f (N.handle j 0)) ∧
        ∀ x ∉ interior F.screen, GrowsAt G O f x := by
  obtain ⟨f₂, hf₂, hf₂0, hf₂N, r, hr, hf₂G⟩ := h.exists_function
  obtain ⟨E, hE⟩ := h.exists_norm_le
  -- the field does not move near the zeros
  let U : Set M := ⋃ c, {x | ∀ᶠ y in 𝓝 x, f₂ y = c}
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_setOfPred_eventually_nhds
  have hUC {x : M} (hx : x ∈ U) : x ∉ C := fun hxC => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 hx
    have h1 := hf₂G 0 x hxC
    rw [ExactField.gradient_eq_zero hc, zero_dotProduct] at h1
    exact h1.not_gt hr
  obtain ⟨f₁, hf₁, hf₁0, hf₁N⟩ := N.toExactField.exists_growsAt (O := interior O ∩ U)
    (Z := range fun j => N.handle j 0) isOpen_interior.isClosed_compl (finite_range _)
    (isOpen_interior.inter hU) (range_subset_iff.2 fun j => ⟨mem_interior_iff_mem_nhds.2 (hO j),
      mem_iUnion.2 ⟨_, hf₂0 j⟩⟩) hτ fun x hx hxZ =>
        hτN x hx fun h0 => hxZ (N.exists_handle_eq hB h0)
  -- the rate of the first function is bounded
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn (f := (G 0).gradient f₁)
    (FrameHodge.contMDiff_frameDeriv_pi (G 0).isFrame hf₁).continuous.continuousOn
  have hD' (s : ℝ) (x : M) : |(G s).gradient f₁ x ⬝ᵥ (G s).field x| ≤ 3 * (D * E) := by
    have h1 : (G s).gradient f₁ x = (G 0).gradient f₁ x := funext fun k => by
      rw [ExactField.gradient, ExactField.gradient, h.frame_eq, h.frame_eq]
    rw [h1]
    exact (LargeField.abs_dotProduct_le _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hD x trivial) (hE s x) (norm_nonneg _) ((norm_nonneg _).trans (hD x trivial)))
        (by norm_num))
  set R : ℝ := (3 * |D * E| + 1) / r
  have hR : 0 < R := by positivity
  have hRf₂ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => R * f₂ x := contMDiff_const.mul hf₂
  have h1 (K : ExactField o) (x : M) :
      K.gradient (fun x => f₁ x + R * f₂ x) x ⬝ᵥ K.field x =
        K.gradient f₁ x ⬝ᵥ K.field x + R * (K.gradient f₂ x ⬝ᵥ K.field x) := by
    rw [K.gradient_add hf₁ hRf₂, K.gradient_const_mul hf₂, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
  refine ⟨fun x => f₁ x + R * f₂ x, hf₁.add hRf₂, fun j => ?_, fun x hx => ?_⟩
  · filter_upwards [hf₁0 _ (mem_range_self j), hf₂0 j] with y h4 h5
    rw [h4, h5]
  by_cases hxO : x ∈ interior O ∩ U
  · obtain ⟨c, hc, h3⟩ := hf₁N x hx
    refine ⟨c, hc, ?_⟩
    filter_upwards [h3, (isOpen_interior.inter hU).mem_nhds hxO] with y h4 hy s
    obtain ⟨c', hc'⟩ := mem_iUnion.1 hy.2
    have h6 : N.gradient (fun x => f₁ x + R * f₂ x) y = N.gradient f₁ y := by
      rw [N.gradient_add hf₁ hRf₂, N.gradient_const_mul hf₂, ExactField.gradient_eq_zero hc',
        smul_zero, add_zero]
    rw [h.field_eq s (hUC hy.2), h.gradient_eq s _ (hUC hy.2), h6]
    exact ⟨(h4 0).1, fun hyO => absurd (interior_subset hy.1) hyO⟩
  -- the sum grows along the aligned field, where this one does not move
  obtain ⟨c, hc, h2⟩ : ∃ c > 0, ∀ᶠ y in 𝓝 x, y ∉ C →
      c ≤ N.gradient (fun x => f₁ x + R * f₂ x) y ⬝ᵥ N.field y := by
    by_cases h2 : ∀ᶠ y in 𝓝 x, y ∈ C
    · exact ⟨1, one_pos, h2.mono fun y hy hy' => absurd hy hy'⟩
    have h3 : 0 ≤ N.gradient f₂ x ⬝ᵥ N.field x := by
      by_cases hxC : x ∈ C
      · by_contra! h3
        obtain ⟨y, hy, h4, h5⟩ := ((Filter.not_eventually.1 h2).and_eventually
          (((N.continuous_gradient_dotProduct hf₂).continuousAt.eventually (gt_mem_nhds h3)).and
            (F.isCompact_screen.isClosed.isOpen_compl.mem_nhds
              (disjoint_right.1 hFA (h.subset hxC))))).exists
        exact h4.not_ge (hf₂N y (fun h6 => h5 (interior_subset h6)) hy)
      · exact hf₂N x hx hxC
    have h4 : 0 < N.gradient (fun x => f₁ x + R * f₂ x) x ⬝ᵥ N.field x := by
      obtain ⟨c, hc, h4⟩ := hf₁N x hx
      exact (add_pos_of_pos_of_nonneg (hc.trans_le ((h4.self_of_nhds 0).2 hxO))
        (mul_nonneg hR.le h3)).trans_eq (h1 N.toExactField x).symm
    exact ⟨_, half_pos h4, ((N.continuous_gradient_dotProduct
      (hf₁.add hRf₂)).continuousAt.eventually (lt_mem_nhds (half_lt_self h4))).mono
        fun y hy _ => hy.le⟩
  refine growsAt_of_le (hf₁.add hRf₂) (fun s => (h.frame_eq s).trans (h.frame_eq 0).symm)
    (lt_min one_pos hc) ?_
  filter_upwards [h2] with y hy s
  by_cases hyC : y ∈ C
  · refine (min_le_left _ _).trans (le_trans ?_ (h1 (G s) y).ge)
    have h4 : 3 * |D * E| + 1 ≤ R * ((G s).gradient f₂ y ⬝ᵥ (G s).field y) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      exact mul_le_mul_of_nonneg_left (hf₂G s y hyC) (by positivity)
    linarith [(abs_le.1 (hD' s y)).1, le_abs_self (D * E)]
  · rw [h.field_eq s hyC, h.gradient_eq s _ hyC]
    exact (min_le_right _ _).trans (hy hyC)

end AlignedField.RunsForward

end SeibergWitten.HeegaardPlug
