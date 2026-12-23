/-
The classes of the generators of a Heegaard diagram for the field of a plug.
-/
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OuterBall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugOfBands
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SkeletonGrowth
import Canon.Lemmas.SeibergWitten.SectionClass

/-!
# The classes of the generators for a field with a plug

A field without zeros on the three-manifold of a Heegaard diagram has the class of a generator if
and only if a section of the spinor bundle, without zeros off the lines of the points of the
generator, carries the direction of the field to that of the plug.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.HasClasses`

## Main result

* `SeibergWitten.HeegaardPlug.Realisation.hasClasses`
-/

open Complex Filter Function HeegaardFloer HeegaardFloer.IsGeneratorSpinClass Manifold Metric Set
open Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}
  {β : OpenPartialHomeomorph (ℂ × ℝ) X}

/-- The lines through the surface far from the basepoint do not come from the sphere. -/
theorem Plug.strip_notMem_target (P : Plug o ι a b c μ β) (hβs : cylinder 1 0 3 ⊆ β.source)
    (hct : closedBall 0 2 ⊆ c.target) (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2)) {q : S × ℝ}
    (hq : q ∈ P.strip.source) (hqc : q.1 ∉ c.symm '' closedBall 0 2) :
    P.strip q ∉ P.outer.target := by
  intro h
  have h1 := P.strip_target (P.strip.map_source hq)
  obtain ⟨x, hx, hxq⟩ : ∃ x ∈ P.outer.source, P.outer x = P.strip q :=
    ⟨_, P.outer.map_target h, P.outer.right_inv h⟩
  obtain ⟨p, hp, rfl⟩ := P.exists_of_mem_core hx (hxq ▸ interior_subset h1)
  have ht : q.2 = p.2 := by rw [← P.time_strip q hq, ← hxq, P.time_outer p hp]
  have hqs := hq
  rw [P.strip_source] at hqs
  have hp2 : p.2 ∈ Ioo (5 / 8) (19 / 8) := ht ▸ hqs.2.1
  have hp1 : 1 / 2 < ‖p.1‖ := by
    by_contra! h2
    exact hp.2 ⟨by simpa using h2, by linarith [hp2.1], by linarith [hp2.2]⟩
  obtain h2 | h2 := (mem_closedBall_zero_iff.1 hp.1.1).lt_or_eq
  · have h0 : p.1 ≠ 0 := norm_pos_iff.1 (by linarith)
    have h3 : 1 < ‖p.1⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (by linarith)).2 h2
    have h4 : ‖p.1⁻¹‖ < 2 := by
      rw [norm_inv]
      exact inv_lt_of_inv_lt₀ two_pos (by linarith)
    have h5 := P.strip_outer p.1⁻¹ h3 h4 p.2 hp2
    rw [inv_inv, Prod.mk.eta, hxq] at h5
    have h6 : p.1⁻¹ ∈ closedBall (0 : ℂ) 2 := by simpa using h4.le
    have h7 := P.strip.injOn ?_ hq h5
    · exact hqc ⟨p.1⁻¹, h6, congrArg Prod.fst h7⟩
    · rw [P.strip_source]
      refine ⟨?_, hp2, fun _ i hi => disjoint_left.1 (hca i) hi (mem_image_of_mem _ h6),
        fun _ i hi => disjoint_left.1 (hcb i) hi (mem_image_of_mem _ h6)⟩
      rintro ⟨w, hw, hw'⟩
      rw [c.symm.injOn (hct (closedBall_subset_closedBall one_le_two hw)) (hct h6) hw'] at hw
      exact h3.not_ge (by simpa using hw)
  · have h3 : ContinuousAt (fun s : ℝ => P.outer (β (s • p.1, p.2))) 1 := by
      refine ContinuousAt.comp (g := P.outer) (P.outer.continuousAt ?_) (ContinuousAt.comp (g := β)
        (β.continuousAt ?_) (by fun_prop))
      · simpa using hx
      · simpa using hβs hp.1
    have h4 : ∀ᶠ s : ℝ in 𝓝[>] 1, P.outer (β (s • p.1, p.2)) ∈ interior (core β P.outer) ∧
        (s • p.1, p.2) ∈ β.source := by
      have h5 : ContinuousAt (fun s : ℝ => (s • p.1, p.2)) 1 := by fun_prop
      refine nhdsWithin_le_nhds ((h3.eventually_mem (isOpen_interior.mem_nhds ?_)).and
        (h5.eventually_mem (β.open_source.mem_nhds ?_)))
      · simpa [hxq] using h1
      · simpa using hβs hp.1
    obtain ⟨s, ⟨hs, hs'⟩, hs1⟩ := (h4.and self_mem_nhdsWithin).exists
    refine P.apply_notMem_core ?_ (interior_subset hs)
    rintro ⟨p', hp', h⟩
    have h5 := mem_closedBall_zero_iff.1 hp'.1
    rw [β.injOn (hβs hp') hs' h, norm_smul, h2, mul_one, Real.norm_eq_abs] at h5
    exact (hs1.trans_le (le_abs_self s)).not_ge h5

end

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The line of a point of the surface between the times one and two, with its ends. -/
def PlugField.closedLine (F : PlugField o ι a b c thin T L) (p : S) : Set M :=
  closure (F.page '' ({p} ×ˢ Ioo 1 2))

/-- The first parts of the lines that begin at a zero and the last parts of those that end at one.
-/
def PlugField.rims (F : PlugField o ι a b c thin T L) : Set M :=
  F.page '' ({p | ∃ i, p ∈ range (a i)} ×ˢ Ioc 1 (5 / 4)) ∪
    F.page '' ({p | ∃ i, p ∈ range (b i)} ×ˢ Ico (7 / 4) 2)

/-- Each generator `x` of the diagram has one class. A field without zeros has this class if and
only if there is a section without zeros, off the lines of the points of `x`, that carries its
direction to that of the field of the plug. The section is needed only where the winding has at
least length one, and not near the zeros of the field of the plug along the other lines. Any frame
may be used. -/
structure PlugField.HasClasses (F : PlugField o ι a b c thin T L) (H₁ H₂ : Set M) : Prop where
  exists_isOpen {x : Fin g → S} {σ τ : Equiv.Perm (Fin g)} (hxα : ∀ k, x k ∈ range (a (σ k)))
    (hxβ : ∀ k, x k ∈ range (b (τ k))) : ∃ V : Set M, IsOpen V ∧ (∀ k, F.closedLine (x k) ⊆ V) ∧
      F.rims ⊆ V ∧ ∀ {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {v : M → Fin 3 → ℝ}
        (_ : ∀ y, ∑ k, v y k • e k y = ∑ k, F.field y k • F.frame k y)
        (u : (x : M) → TangentSpace (𝓡 3) x)
        (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
        (hu0 : ∀ x, u x ≠ 0) (U : Set M) (s : M → ℍ[ℝ]), {y | y ∉ V ∧ 1 ≤ ‖F.winding y‖} ⊆ U →
          IsSectionOn he u v U s →
            IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι (c.symm 0)) (ι ∘ x)
              (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0))
  exists_isSectionOn {x : Fin g → S} {σ τ : Equiv.Perm (Fin g)} (hxα : ∀ k, x k ∈ range (a (σ k)))
    (hxβ : ∀ k, x k ∈ range (b (τ k))) {V : Set M} (hV : IsOpen V)
    (hVx : ∀ k, F.closedLine (x k) ⊆ V) {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0)
    (h : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι (c.symm 0)) (ι ∘ x)
      (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0))) :
    ∃ U s, Vᶜ ⊆ U ∧ IsSectionOn F.isFrame u F.field U s
  eq_of_isGeneratorSpinClass {x : Fin g → S} {σ τ : Equiv.Perm (Fin g)}
    (hxα : ∀ k, x k ∈ range (a (σ k))) (hxβ : ∀ k, x k ∈ range (b (τ k)))
    {s s' : VectorFieldClass (𝓡 3) M} (h : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i)
      (fun i => ι ∘ b i) (ι (c.symm 0)) (ι ∘ x) s)
    (h' : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι (c.symm 0)) (ι ∘ x)
      s') : s = s'

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [T2Space X] [CompactSpace X] {o' : Manifold.Orientation (𝓡 3) X}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {r : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β} {H₁ H₂ : Set M}

/-- **The classes of the generators** for the field of an ellipsoid with a plug. -/
theorem Realisation.hasClasses (R : Realisation E P r thin) (hr : 0 < r)
    (hX : Nonempty (X ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β) (hβs : cylinder 1 0 3 ⊆ β.source)
    (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2)) {K : Skeleton o ι a b}
    (hP : P.IsOver K) {w : (x : M) → TangentSpace (𝓡 3) x} (hK : K.IsField w)
    (hw : IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w) (hH : H₁ ∪ H₂ = univ)
    (hι : range ι = H₁ ∩ H₂) (hιi : Injective ι) (ha : ∀ i, Continuous (ι ∘ a i))
    (hb : ∀ i, Continuous (ι ∘ b i)) {F : PlugField o ι a b c thin T L}
    (hFR : F.toExactField = R.toExactField)
    (hFp : ∀ q ∈ P.strip.source, q.2 ∈ Ioo (3 / 4) (9 / 4) → F.page q = P.strip q)
    (hFW : ∀ x ∈ core β P.outer, ‖F.winding x‖ = 1) : F.HasClasses H₁ H₂ := by
  obtain ⟨B₀, hB₀, hB₀P, hB₀c⟩ := P.exists_isChartBall hX hβ hβs
  have h0 : (0 : ℂ) ∈ closedBall 0 2 := mem_closedBall_self zero_le_two
  have hz0 {c' : Fin g → Circle → S} (h : ∀ i, Disjoint (range (c' i)) (c.symm '' closedBall 0 2))
      (i) : ι (c.symm 0) ∉ range (ι ∘ c' i) := by
    rintro ⟨s, hs⟩
    exact disjoint_left.1 (h i) ⟨s, hιi hs⟩ (mem_image_of_mem _ h0)
  -- the lines of the points in which the circles meet
  have hline {i j p} (hp : p ∈ range (a i)) (hp' : p ∈ range (b j)) :
      (∀ t ∈ Ioo (1 : ℝ) 2, (p, t) ∈ P.strip.source ∧ F.page (p, t) = P.strip (p, t)) ∧
        K.line '' {q ∈ K.line.source | q.1 = p} = F.page '' ({p} ×ˢ Ioo 1 2) := by
    have h1 : ∀ t ∈ Ioo (1 : ℝ) 2, (p, t) ∈ P.strip.source ∧ F.page (p, t) = P.strip (p, t) :=
      fun t ht => by
        have h2 : (p, t) ∈ P.strip.source := by
          rw [P.strip_source]
          exact ⟨fun h => disjoint_left.1 (hca i) hp (image_mono
            (closedBall_subset_closedBall one_le_two) h), ⟨by linarith [ht.1], by linarith [ht.2]⟩,
            fun h => absurd ht.1 h.not_gt, fun h => absurd ht.2 h.not_gt⟩
        exact ⟨h2, hFp _ h2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have h2 : ∀ t ∈ Ioo (1 : ℝ) 2, F.page (p, t) = K.line (p, t) := fun t ht => by
      rw [(h1 t ht).2]
      obtain h | h := le_total t (3 / 2)
      exacts [hP.strip_lower i p hp t ⟨ht.1, h⟩, hP.strip_upper j p hp' t ⟨h, ht.2⟩]
    refine ⟨h1, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨⟨_, t⟩, ⟨hq, rfl⟩, rfl⟩
      rw [K.line_source] at hq
      have ht : t ∈ Ioo (1 : ℝ) 2 := ⟨not_le.1 fun h => hq.2.2.1 h i hp,
        not_le.1 fun h => hq.2.2.2 h j hp'⟩
      exact ⟨_, ⟨rfl, ht⟩, h2 t ht⟩
    · rintro _ ⟨⟨_, t⟩, ⟨rfl, ht⟩, rfl⟩
      refine ⟨_, ⟨?_, rfl⟩, (h2 t ht).symm⟩
      rw [K.line_source]
      exact ⟨notMem_empty _, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        fun h => absurd ht.1 h.not_gt, fun h => absurd ht.2 h.not_gt⟩
  have hcurve {i j p} (hp : p ∈ range (a i)) (hp' : p ∈ range (b j)) {γ : ℝ → M}
      (hγ : IsMIntegralCurve γ w) (hγ0 : γ 0 = ι p) : closure (range γ) = F.closedLine p := by
    obtain ⟨γ', hγ', hγ0', hr⟩ := hK.exists_trajectory p
    rw [FloerAnalysis.SpinBalls.curve_eq hw.1 hγ hγ' (hγ0.trans hγ0'.symm), hr, (hline hp hp').2,
      PlugField.closedLine]
  have hz (γ : ℝ → M) (hγ : IsMIntegralCurve γ w) (hγ0 : γ 0 = ι (c.symm 0)) :
      closure (range γ) ⊆ interior B₀ := by
    obtain ⟨γ', hγ', hγ0', hr⟩ := hK.exists_trajectory (c.symm 0)
    rw [FloerAnalysis.SpinBalls.curve_eq hw.1 hγ hγ' (hγ0.trans hγ0'.symm), hr]
    have hsub : ({c.symm 0} : Set S) ×ˢ Icc (-1 / 2 : ℝ) (7 / 2) ⊆ K.line.source := by
      rintro ⟨_, t⟩ ⟨rfl, ht⟩
      rw [K.line_source]
      exact ⟨notMem_empty _, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        fun _ i h => disjoint_left.1 (hca i) h (mem_image_of_mem _ h0),
        fun _ i h => disjoint_left.1 (hcb i) h (mem_image_of_mem _ h0)⟩
    have h1 : IsClosed (K.line '' ({c.symm 0} ×ˢ Icc (-1 / 2) (7 / 2)) ∪
        (K.time ⁻¹' Iic (-1 / 2) ∪ K.time ⁻¹' Ici (7 / 2))) :=
      ((isCompact_singleton.prod isCompact_Icc).image_of_continuousOn
        (K.line.continuousOn.mono hsub)).isClosed.union
          ((isClosed_Iic.preimage K.contMDiff_time.continuous).union
            (isClosed_Ici.preimage K.contMDiff_time.continuous))
    refine (closure_minimal ?_ h1).trans fun y hy => hB₀c fun hy' => ?_
    · rintro _ ⟨⟨_, t⟩, ⟨hq, rfl⟩, rfl⟩
      have h2 : K.time (K.line (c.symm 0, t)) = t := K.time_line _ hq
      obtain h | h := le_total t (-1 / 2)
      · exact Or.inr (Or.inl (h2.trans_le h))
      obtain h' | h' := le_total t (7 / 2)
      exacts [Or.inl ⟨(c.symm 0, t), ⟨rfl, h, h'⟩, rfl⟩, Or.inr (Or.inr (h'.trans_eq h2.symm))]
    · have h2 := hP.time_mem y (interior_subset hy')
      obtain ⟨⟨_, t⟩, ⟨rfl, ht⟩, rfl⟩ | h3 | h3 := hy
      · exact hP.line_notMem t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (interior_subset hy')
      · have h3 : K.time y ≤ -1 / 2 := h3
        linarith [h2.1]
      · have h3 : 7 / 2 ≤ K.time y := h3
        linarith [h2.2]
  have hvf (y : M) (hy : y ∉ interior B₀) (hy0 : F.field y ≠ 0) :
      0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) K.time y (∑ k, F.field y k • F.frame k y)) := by
    have h1 : y ∈ interior (core β P.outer) := not_not.1 fun h => hy (hB₀c h)
    have hF : F.field = R.field := congrArg ExactField.field hFR
    have hF' : F.frame = R.frame := congrArg ExactField.frame hFR
    rw [hF] at hy0 ⊢
    rw [hF', ← hP.time_eq]
    refine R.mfderiv_time_pos hr h1 (fun i h => hy0 ?_) fun i h => hy0 ?_
    · rw [h, ← R.lower_zero, (R.isFlatZero_lower i).field_zero]
    · rw [h, ← R.upper_zero, (R.isFlatZero_upper i).field_zero]
  have hx {x : Fin g → S} {σ τ : Equiv.Perm (Fin g)} (hxα : ∀ k, x k ∈ range (a (σ k)))
      (hxβ : ∀ k, x k ∈ range (b (τ k))) :
      (∀ γ, IsMIntegralCurve γ w → γ 0 ∈ range (ι ∘ x) → Disjoint (closure (range γ)) B₀) ∧
        ∀ y, F.field y = 0 →
          ∃ γ, IsMIntegralCurve γ w ∧ γ 0 ∈ range (ι ∘ x) ∧ y ∈ closure (range γ) := by
    refine ⟨fun γ hγ ⟨k, hk⟩ => ?_, fun y hy => ?_⟩
    · rw [hcurve (hxα k) (hxβ k) hγ hk.symm]
      refine Disjoint.mono_right hB₀P (Disjoint.closure_left ?_ P.outer.open_target)
      refine disjoint_left.2 ?_
      rintro _ ⟨⟨_, t⟩, ⟨rfl, ht⟩, rfl⟩ h
      obtain ⟨h1, h2⟩ := (hline (hxα k) (hxβ k)).1 t ht
      rw [h2] at h
      exact P.strip_notMem_target hβs hct hca hcb h1 (disjoint_left.1 (hca _) (hxα k)) h
    · have key (k : Fin g) {l : Filter ℝ} [l.NeBot] (hl : ∀ᶠ t in l, t ∈ Ioo (1 : ℝ) 2)
          (h : Tendsto (fun t => P.strip (x k, t)) l (𝓝 y)) :
          ∃ γ, IsMIntegralCurve γ w ∧ γ 0 ∈ range (ι ∘ x) ∧ y ∈ closure (range γ) := by
        obtain ⟨γ, hγ, hγ0, -⟩ := hK.exists_trajectory (x k)
        refine ⟨γ, hγ, ⟨k, hγ0.symm⟩, ?_⟩
        rw [hcurve (hxα k) (hxβ k) hγ hγ0]
        refine mem_closure_of_tendsto h (hl.mono fun t ht => ?_)
        exact ⟨(x k, t), ⟨rfl, ht⟩, ((hline (hxα k) (hxβ k)).1 t ht).2⟩
      have hm {i : Fin g} {c' : Fin g → Circle → S} (h : ∀ i, Disjoint (range (c' i))
          (c.symm '' closedBall 0 2)) {p : S} (hp : p ∈ range (c' i)) :
          p ∉ c.symm '' closedBall 0 1 := fun h' => disjoint_left.1 (h i) hp
        (image_mono (closedBall_subset_closedBall one_le_two) h')
      rw [show F.field = R.field from congrArg ExactField.field hFR] at hy
      obtain ⟨i, rfl | rfl⟩ := R.eq_of_field_eq_zero hr hβs hy
      · have hi := hxα (σ.symm i)
        rw [σ.apply_symm_apply] at hi
        refine key (σ.symm i) (Ioo_mem_nhdsGT one_lt_two) ?_
        rw [R.lower_zero]
        exact (P.tendsto_lower i _ (hm hca hi)).2 hi
      · have hi := hxβ (τ.symm i)
        rw [τ.apply_symm_apply] at hi
        refine key (τ.symm i) (Ioo_mem_nhdsLT one_lt_two) ?_
        rw [R.upper_zero]
        exact (P.tendsto_upper i _ (hm hcb hi)).2 hi
  constructor
  · intro x σ τ hxα hxβ
    have hα (k : Fin g) : (ι ∘ x) k ∈ range (ι ∘ a (σ k)) :=
      (range_comp ι _).ge (mem_image_of_mem ι (hxα k))
    have hβ (k : Fin g) : (ι ∘ x) k ∈ range (ι ∘ b (τ k)) :=
      (range_comp ι _).ge (mem_image_of_mem ι (hxβ k))
    have hι0 := hι.le (mem_range_self (c.symm 0))
    obtain ⟨B, γ, hB, hBB, hd, hγ⟩ := exists_isChartBall_disjoint hw hH σ τ hα hβ hι0 (hz0 hca)
      (hz0 hcb) hB₀ hz (hx hxα hxβ).1
    have hBc : IsClosed B₀ := by
      obtain ⟨e, -, c, r, -, hball, rfl⟩ := hB₀
      exact ((isCompact_closedBall c r).image_of_continuousOn
        (e.continuousOn_symm.mono hball)).isClosed
    have h54 {p : S} (hp : ∃ i, p ∈ range (a i)) {t : ℝ} (ht : t ∈ Ioc (1 : ℝ) (5 / 4)) :
        (p, t) ∈ P.strip.source ∧ p ∉ c.symm '' closedBall 0 2 ∧ K.line (p, t) = P.strip (p, t) ∧
          F.page (p, t) = K.line (p, t) := by
      obtain ⟨i, hi⟩ := hp
      have h1 : (p, t) ∈ P.strip.source := by
        rw [P.strip_source]
        exact ⟨fun h => disjoint_left.1 (hca i) hi (image_mono
          (closedBall_subset_closedBall one_le_two) h), ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          fun h => absurd ht.1 h.not_gt, fun h => by linarith [ht.2]⟩
      have h2 := hP.strip_lower i p hi t ⟨ht.1, by linarith [ht.2]⟩
      exact ⟨h1, disjoint_left.1 (hca i) hi, h2.symm,
        (hFp _ h1 ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans h2⟩
    have h74 {p : S} (hp : ∃ i, p ∈ range (b i)) {t : ℝ} (ht : t ∈ Ico (7 / 4 : ℝ) 2) :
        (p, t) ∈ P.strip.source ∧ p ∉ c.symm '' closedBall 0 2 ∧ K.line (p, t) = P.strip (p, t) ∧
          F.page (p, t) = K.line (p, t) := by
      obtain ⟨i, hi⟩ := hp
      have h1 : (p, t) ∈ P.strip.source := by
        rw [P.strip_source]
        exact ⟨fun h => disjoint_left.1 (hcb i) hi (image_mono
          (closedBall_subset_closedBall one_le_two) h), ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          fun h => by linarith [ht.1], fun h => absurd ht.2 h.not_gt⟩
      have h2 := hP.strip_upper i p hi t ⟨by linarith [ht.1], ht.2⟩
      exact ⟨h1, disjoint_left.1 (hcb i) hi, h2.symm,
        (hFp _ h1 ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans h2⟩
    have hrim {s : Set (S × ℝ)} (hs : ∀ q ∈ s, q ∈ P.strip.source ∧ q.1 ∉ c.symm '' closedBall 0 2 ∧
        K.line q = P.strip q) : Disjoint B₀ (closure (K.line '' s)) := by
      refine Disjoint.mono_left hB₀P (Disjoint.closure_right ?_ P.outer.open_target)
      refine disjoint_right.2 ?_
      rintro _ ⟨q, hq, rfl⟩
      rw [(hs q hq).2.2]
      exact P.strip_notMem_target hβs hct hca hcb (hs q hq).1 (hs q hq).2.1
    obtain ⟨Φ, hΦ, hΦγ, hΦa, hΦb⟩ := hK.exists_diffeomorph hw ha hb σ τ hxα hxβ hBc
      (hrim fun q hq => ⟨(h54 hq.1 hq.2).1, (h54 hq.1 hq.2).2.1, (h54 hq.1 hq.2).2.2.1⟩)
      (hrim fun q hq => ⟨(h74 hq.1 hq.2).1, (h74 hq.1 hq.2).2.1, (h74 hq.1 hq.2).2.2.1⟩)
      (O := ⋃ k, interior (B k)) (isOpen_iUnion fun k => isOpen_interior) fun γ' hγ' ⟨k, h0⟩ => by
        rw [FloerAnalysis.SpinBalls.curve_eq hw.1 hγ' (hγ k).1 (by rw [← h0, (hγ k).2.1])]
        exact (hγ k).2.2.trans (subset_iUnion (fun k => interior (B k)) k)
    have hΦB : Φ '' ⋃ k, interior (B k) = ⋃ k, interior (Φ '' B k) := by
      rw [image_iUnion]
      exact iUnion_congr fun k => Φ.toHomeomorph.image_interior (B k)
    have hγB (k : Fin g) : closure (range (γ k)) ⊆ interior (Φ '' B k) :=
      (closure_mono (hΦγ _ (hγ k).1)).trans <| by
        rw [← Φ.coe_toHomeomorph, ← Φ.toHomeomorph.image_closure, ← Φ.toHomeomorph.image_interior]
        exact image_mono (hγ k).2.2
    rw [hΦB] at hΦa hΦb
    refine ⟨⋃ k, interior (Φ '' B k), isOpen_iUnion fun k => isOpen_interior, fun k => ?_,
      union_subset ?_ ?_, fun {e} he {v} hv u hu hu0 U s hU hs => ?_⟩
    · rw [← hcurve (hxα k) (hxβ k) (hγ k).1 (hγ k).2.1]
      exact (hγB k).trans (subset_iUnion (fun k => interior (Φ '' B k)) k)
    · rintro _ ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
      rw [(h54 hp ht).2.2.2]
      exact hΦa ⟨_, ⟨hp, ht⟩, rfl⟩
    · rintro _ ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
      rw [(h74 hp ht).2.2.2]
      exact hΦb ⟨_, ⟨hp, ht⟩, rfl⟩
    · have hvs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v := by
        have h1 : v = fun y k => he.coeff k y (∑ k, F.field y k • F.frame k y) :=
          funext₂ fun y k => by rw [← hv, he.coeff_sum_smul (mem_univ y)]
        rw [h1]
        exact fun y => contMDiff_frame_coeff he (ContMDiff.sum_section fun k _ =>
          (contMDiff_pi_space.1 F.contMDiff k).smul_section
            (contMDiff_totalSpace_of_isLocalFrameOn F.isFrame k)) y
      have hv0 (y : M) : v y = 0 ↔ F.field y = 0 := by
        refine ⟨fun h => funext fun k => ?_, fun h => funext fun k => ?_⟩
        · rw [← F.isFrame.coeff_sum_smul (mem_univ y) (F.field y) k, ← hv, h]
          simp
        · rw [← he.coeff_sum_smul (mem_univ y) (v y) k, hv, h]
          simp
      refine isGeneratorSpinClass_of_isSectionOn he hw hH σ τ hα hβ hι0 (hz0 hca) (hz0 hcb)
        K.contMDiff_time hK.mfderiv_time_pos hvs hB₀ (fun y hy hy0 => ?_) hz (fun y hy => ?_)
        (fun k => FloerAnalysis.isChartBall_image Φ (hB k)) (fun k => ?_) (fun k l hkl => ?_)
        (fun k => ⟨(hγ k).1, (hγ k).2.1, hγB k⟩) hu hu0 (fun y hy => hU ?_) hs
      · rw [hv]
        exact hvf y hy fun h => hy0 ((hv0 y).2 h)
      · exact (hx hxα hxβ).2 y ((hv0 y).1 hy)
      · refine disjoint_right.2 ?_
        rintro _ ⟨y, hy, rfl⟩ h
        have h1 : Φ y = y := Φ.injective (hΦ _ h)
        rw [h1] at h
        exact disjoint_left.1 (hBB k) h hy
      · exact disjoint_image_of_injective Φ.injective (hd hkl)
      · have h1 : y ∈ core β P.outer := by
          by_contra h1
          exact hy (Or.inr (hB₀c fun h2 => h1 (interior_subset h2)))
        exact ⟨fun h2 => hy (Or.inl h2), (hFW y h1).ge⟩
  · intro x σ τ hxα hxβ V hV hVx u hu hu0 h
    refine SeibergWitten.exists_isSectionOn F.isFrame hw hH σ τ
      (fun k => (range_comp ι _).ge (mem_image_of_mem ι (hxα k)))
      (fun k => (range_comp ι _).ge (mem_image_of_mem ι (hxβ k)))
      (hι.le (mem_range_self (c.symm 0))) (hz0 hca) (hz0 hcb) K.contMDiff_time hK.mfderiv_time_pos
      F.contMDiff hB₀ hvf hz (hx hxα hxβ).1 (hx hxα hxβ).2 hV (fun γ hγ hγ0 => ?_) ha hb hu hu0 h
    obtain ⟨k, hk⟩ := hγ0
    rw [hcurve (hxα k) (hxβ k) hγ hk.symm]
    exact hVx k
  · intro x σ τ hxα hxβ s s' h h'
    exact FloerAnalysis.SpinClass.isGeneratorSpinClass_unique F.isFrame hH ha hb σ τ
      (fun k => (range_comp ι _).ge (mem_image_of_mem ι (hxα k)))
      (fun k => (range_comp ι _).ge (mem_image_of_mem ι (hxβ k)))
      (hι.le (mem_range_self (c.symm 0))) (hz0 hca) (hz0 hcb) h h'

end SeibergWitten.HeegaardPlug
