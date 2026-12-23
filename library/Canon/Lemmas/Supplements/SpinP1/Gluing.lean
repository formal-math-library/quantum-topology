/-
Gluings of equivalent spin bordisms with p₁-structure.
-/
import Canon.Lemmas.Bordism.P1.GluingAssoc
import Canon.Lemmas.Supplements.SpinP1.Equivalence

/-!
# Gluing spin bordisms with `p₁`-structure is well defined

Two gluings of equivalent spin bordisms with `p₁`-structure are equivalent: the diffeomorphisms of
the pieces fit together, and the glued spin structures are isomorphic relative to the ends.

## Main results

* `Supplements.SpinP1.isPullback_of_pieces`: a map of gluings that carries the spin structures of
  the pieces to each other carries the glued ones to each other.
* `Supplements.SpinP1.equiv_of_isGluing`: gluings of equivalent bordisms are equivalent.
-/

open BordismB Set Function Manifold Manifold.OrientedFrameBundle
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.SpinP1

section Comap

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {M'' : Type v} [TopologicalSpace M''] [ChartedSpace H M''] [IsManifold I 1 M'']
  {o : Orientation I M} {o' : Orientation I M'} {o'' : Orientation I M''}
  {f : M → M'} {g : M' → M''}

/-- A pull-back along a composite is a pull-back of the exactly pulled back structure. -/
theorem isPullback_comap_right (hf : o.Preserves o' f) (hg : o'.Preserves o'' g)
    (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 g) {q : RigidSpinStructure o}
    {q'' : RigidSpinStructure o''} {A : Set (OrientedFrameBundle o)}
    (h : q.IsPullback (g ∘ f) q'' A) :
    q.IsPullback f (RigidSpinStructure.comap hg hd q'') A := by
  have hgf := hg.comp hf (hd.mdifferentiable one_ne_zero) (hc.mdifferentiable one_ne_zero)
  obtain ⟨k, hk, e⟩ := (RigidSpinStructure.isPullback_iff hgf (hd.comp hc)).1 h
  refine (RigidSpinStructure.isPullback_iff hf hc).2 ⟨k, hk, ?_⟩
  rw [e, RigidSpinStructure.transport_comap, ← PathTransport.comap_comp]
  exact congrArg (fun c => (q''.transport.comap c).gauge k)
    (ContinuousMap.ext fun p => (push_push hf hg hgf hc hd p).symm)

end Comap

section Pieces

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ W₁' : BordismB M N} {W₂ W₂' : BordismB N P}
  {X X' : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {j₁' : W₁'.carrier → X'.carrier} {j₂' : W₂'.carrier → X'.carrier}

/-- Two spin structures on a gluing with the same restrictions to the pieces are isomorphic relative
to the frames of the ends. -/
theorem isPullback_id_of_pieces (hm : 0 < m) (h : BordismB.IsGluing W₁ W₂ X j₁ j₂)
    {q₁ : RigidSpinStructure W₁.orientation} {q₂ : RigidSpinStructure W₂.orientation}
    {q q' : RigidSpinStructure X.orientation}
    (hin : ∃ σ, W₁.IsSpinRestriction W₁.inCollar 1 q₁ σ)
    (hout : ∃ σ, W₂.IsSpinRestriction W₂.outCollar (-1) q₂ σ)
    (hq₁ : q₁.IsPullback j₁ q W₁.endFrames) (hq₂ : q₂.IsPullback j₂ q W₂.endFrames)
    (hq₁' : q₁.IsPullback j₁ q' W₁.endFrames) (hq₂' : q₂.IsPullback j₂ q' W₂.endFrames) :
    q'.IsPullback id q X.endFrames := by
  obtain ⟨k, hk₁, hk₂, e⟩ := h.exists_gauge_of_spin hm hq₁ hq₂ hq₁' hq₂'
  refine RigidSpinStructure.isPullback_id_iff.2 ⟨k, ?_, e⟩
  rintro a (⟨p, ha⟩ | ⟨p, ha⟩)
  · obtain ⟨_, hσ⟩ := hin
    obtain ⟨b, _, γ, hγ, -⟩ := hσ p p (Path.refl p)
    have hb : W₁.IsEndFrame W₁.inCollar 1 p b := by simpa using hγ 0
    rw [ha.eq (hb.push h.preserves_left (h.contMDiff_left.of_le (by simp))
      W₁.isLocalDiffeomorph_inCollar.contMDiff h.exists_inCollar)]
    exact hk₁ b (Or.inl ⟨p, hb⟩)
  · obtain ⟨_, hσ⟩ := hout
    obtain ⟨b, _, γ, hγ, -⟩ := hσ p p (Path.refl p)
    have hb : W₂.IsEndFrame W₂.outCollar (-1) p b := by simpa using hγ 0
    rw [ha.eq (hb.push h.preserves_right (h.contMDiff_right.of_le (by simp))
      W₂.isLocalDiffeomorph_outCollar.contMDiff h.exists_outCollar)]
    exact hk₂ b (Or.inr ⟨p, hb⟩)

/-- **A map of gluings that carries the spin structures of the pieces to each other carries the
glued ones to each other**, relative to the frames of the ends. -/
theorem isPullback_of_pieces (hm : 0 < m) (h : BordismB.IsGluing W₁ W₂ X j₁ j₂)
    (h' : BordismB.IsGluing W₁' W₂' X' j₁' j₂') {ψ₁ : W₁.carrier → W₁'.carrier}
    {ψ₂ : W₂.carrier → W₂'.carrier} {ψ : X.carrier → X'.carrier}
    (hψ₁ : W₁.orientation.Preserves W₁'.orientation ψ₁)
    (hψ₂ : W₂.orientation.Preserves W₂'.orientation ψ₂)
    (hψ : X.orientation.Preserves X'.orientation ψ)
    (hc₁ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 ψ₁)
    (hc₂ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 ψ₂)
    (hc : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 ψ)
    (hf₁ : ∀ a ∈ W₁.endFrames, push hψ₁ hc₁ a ∈ W₁'.endFrames)
    (hf₂ : ∀ a ∈ W₂.endFrames, push hψ₂ hc₂ a ∈ W₂'.endFrames)
    (e₁ : ψ ∘ j₁ = j₁' ∘ ψ₁) (e₂ : ψ ∘ j₂ = j₂' ∘ ψ₂)
    {q₁ : RigidSpinStructure W₁.orientation} {q₂ : RigidSpinStructure W₂.orientation}
    {q : RigidSpinStructure X.orientation}
    {q₁' : RigidSpinStructure W₁'.orientation} {q₂' : RigidSpinStructure W₂'.orientation}
    {q' : RigidSpinStructure X'.orientation}
    (hin : ∃ σ, W₁.IsSpinRestriction W₁.inCollar 1 q₁ σ)
    (hout : ∃ σ, W₂.IsSpinRestriction W₂.outCollar (-1) q₂ σ)
    (hq₁ : q₁.IsPullback j₁ q W₁.endFrames) (hq₂ : q₂.IsPullback j₂ q W₂.endFrames)
    (hq₁' : q₁'.IsPullback j₁' q' W₁'.endFrames) (hq₂' : q₂'.IsPullback j₂' q' W₂'.endFrames)
    (hp₁ : q₁.IsPullback ψ₁ q₁' W₁.endFrames) (hp₂ : q₂.IsPullback ψ₂ q₂' W₂.endFrames) :
    q.IsPullback ψ q' X.endFrames := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have k₁ : q₁.IsPullback j₁ (RigidSpinStructure.comap hψ hc q') W₁.endFrames := by
    refine isPullback_comap_right h.preserves_left hψ (h.contMDiff_left.of_le (by simp)) hc ?_
    rw [e₁]
    exact hp₁.comp hψ₁ h'.preserves_left (h'.preserves_left.comp hψ₁
      (h'.contMDiff_left.mdifferentiable h1) (hc₁.mdifferentiable one_ne_zero)) hc₁
      (h'.contMDiff_left.of_le (by simp)) hq₁' hf₁
  have k₂ : q₂.IsPullback j₂ (RigidSpinStructure.comap hψ hc q') W₂.endFrames := by
    refine isPullback_comap_right h.preserves_right hψ (h.contMDiff_right.of_le (by simp)) hc ?_
    rw [e₂]
    exact hp₂.comp hψ₂ h'.preserves_right (h'.preserves_right.comp hψ₂
      (h'.contMDiff_right.mdifferentiable h1) (hc₂.mdifferentiable one_ne_zero)) hc₂
      (h'.contMDiff_right.of_le (by simp)) hq₂' hf₂
  exact (isPullback_id_of_pieces hm h hin hout k₁ k₂ hq₁ hq₂).comp (Orientation.Preserves.id _) hψ
    hψ contMDiff_id hc (RigidSpinStructure.isPullback_comap hψ hc q') fun _ _ => trivial

end Pieces

variable {S S' S'' : SpinP1Surface} {W₁ W₁' : SpinP1Bordism S S'} {W₂ W₂' : SpinP1Bordism S' S''}
  {X X' : SpinP1Bordism S S''} {j₁ : W₁.bordism.carrier → X.bordism.carrier}
  {j₂ : W₂.bordism.carrier → X.bordism.carrier} {j₁' : W₁'.bordism.carrier → X'.bordism.carrier}
  {j₂' : W₂'.bordism.carrier → X'.bordism.carrier}

/-- **Gluings of equivalent spin bordisms with `p₁`-structure are equivalent.** -/
theorem equiv_of_isGluing (h : W₁.IsGluing W₂ X j₁ j₂) (h' : W₁'.IsGluing W₂' X' j₁' j₂')
    (e₁ : W₁.Equiv W₁') (e₂ : W₂.Equiv W₂') : X.Equiv X' := by
  obtain ⟨⟨h, φ, hφ, hφ₁, hφ₂⟩, -, hs₁, hs₂⟩ := (SpinP1Bordism.isGluing_iff.trans (and_congr_left'
    P1Cobordism.isGluing_iff)).1 h
  obtain ⟨⟨h', φ', hφ', hφ₁', hφ₂'⟩, -, hs₁', hs₂'⟩ := (SpinP1Bordism.isGluing_iff.trans
    (and_congr_left' P1Cobordism.isGluing_iff)).1 h'
  obtain ⟨ψ₁, hψ₁, hin₁, hout₁, t₁, β₁, hβ₁, hb₁⟩ := e₁
  obtain ⟨ψ₂, hψ₂, hin₂, hout₂, t₂, β₂, hβ₂, hb₂⟩ := e₂
  obtain ⟨ψ, hψ, hin, hout, hc₁, hc₂⟩ :=
    (h.of_equiv_source ψ₁ hψ₁ hin₁ hout₁ ψ₂ hψ₂ hin₂ hout₂).exists_diffeomorph h'
  have hc₁ : ψ ∘ j₁ = j₁' ∘ ψ₁ := funext fun w =>
    (congrArg (fun v => ψ (j₁ v)) (ψ₁.symm_apply_apply w)).symm.trans (hc₁ (ψ₁ w))
  have hc₂ : ψ ∘ j₂ = j₂' ∘ ψ₂ := funext fun w =>
    (congrArg (fun v => ψ (j₂ v)) (ψ₂.symm_apply_apply w)).symm.trans (hc₂ (ψ₂ w))
  have hψc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hψc₁ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ₁ := ψ₁.contMDiff.of_le (by simp)
  have hψc₂ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ₂ := ψ₂.contMDiff.of_le (by simp)
  have hE : Equivalence (P1Lift.Homotopic (o := X.bordism.orientation) (k := 0)) :=
    P1Lift.homotopic_equivalence
  refine ⟨ψ, hψ, hin, hout, isPullback_of_pieces two_pos h h' hψ₁ hψ₂ hψ hψc₁ hψc₂ hψc
    (fun a => push_mem_endFrames hψ₁ hψc₁ hin₁ hout₁)
    (fun a => push_mem_endFrames hψ₂ hψc₂ hin₂ hout₂) hc₁ hc₂ ⟨_, W₁.spin_inCollar⟩
    ⟨_, W₂.spin_outCollar⟩ hs₁ hs₂ hs₁' hs₂' t₁ t₂,
    X'.p1Structure.comap hψ hψc X.p1Structure.add_finrank, hE.trans hφ (hE.trans
      (h.homotopic_of_restrict ?_ ?_) (hE.symm (hφ'.comap hψ hψc X.p1Structure.add_finrank
        fun x hx => ?_))), fun _ _ => rfl⟩
  · have key : h.restrictLeft (φ'.comap hψ hψc X.p1Structure.add_finrank) =
        (h'.restrictLeft φ').comap hψ₁ hψc₁ W₁.p1Structure.add_finrank :=
      P1Lift.comap_comap_congr φ' hc₁ _ _ _ _ _ _ _ _ _ _ _
    rw [key, hφ₁, hφ₁', ← P1Lift.eq_comap hψ₁ hψc₁ hb₁]
    exact hβ₁
  · have key : h.restrictRight (φ'.comap hψ hψc X.p1Structure.add_finrank) =
        (h'.restrictRight φ').comap hψ₂ hψc₂ W₂.p1Structure.add_finrank :=
      P1Lift.comap_comap_congr φ' hc₂ _ _ _ _ _ _ _ _ _ _ _
    rw [key, hφ₂, hφ₂', ← P1Lift.eq_comap hψ₂ hψc₂ hb₂]
    exact hβ₂
  · rw [← ψ.image_boundary (by simp)]
    exact mem_image_of_mem _ hx

end Supplements.SpinP1
