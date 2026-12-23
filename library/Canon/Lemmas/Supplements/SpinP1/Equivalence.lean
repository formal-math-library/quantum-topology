/-
Equivalence of spin bordisms with p₁-structure.
-/
import Canon.Lemmas.Bordism.P1.Equiv
import Canon.Lemmas.Bordism.SpinP1.Forget
import Canon.Lemmas.SpinTQFT.Rigid.Relative
import Canon.Lemmas.SpinTQFT.Rigid.SpinGluing

/-!
# Equivalence of spin bordisms with `p₁`-structure

To represent the same morphism is an equivalence relation on the spin bordisms with `p₁`-structure
between two surfaces.

## Main results

* `Supplements.SpinP1.push_mem_endFrames`: a map that respects the collars carries the frames of
  the ends to frames of the ends.
* `Supplements.SpinP1.equiv_refl`, `Supplements.SpinP1.equiv_symm`,
  `Supplements.SpinP1.equiv_trans`.
* `Supplements.SpinP1.exists_equiv_of_homotopic`: other structures on the same bordism.
-/

open BordismB Set Function Manifold Manifold.OrientedFrameBundle
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.SpinP1

section P1

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M M' N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {o : Orientation I M} {o' : Orientation I M'} {q : Orientation I N} {k : ℕ}

/-- A `p₁`-structure is pulled back to itself by the identity. -/
theorem isPullback_id (α : P1Lift o k) : α.IsPullback id α := fun x u => by
  rw [mfderiv_id]
  rfl

/-- Pull-backs of `p₁`-structures compose. -/
theorem isPullback_comp {α : P1Lift o k} {β : P1Lift o' k} {γ : P1Lift q k} {f : M → M'}
    {g : M' → N} (hg : ContMDiff I I 1 g) (hf : ContMDiff I I 1 f) (h : α.IsPullback f β)
    (h' : β.IsPullback g γ) : α.IsPullback (g ∘ f) γ := fun x u =>
  ((h x u).trans (h' (f x) _)).trans (congrArg
    (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      γ.toFun (g (f x)) (u.1, L u.2)) (mfderiv_comp x (hg.mdifferentiable one_ne_zero _)
        (hf.mdifferentiable one_ne_zero _)).symm)

end P1

/-- A map that respects the collars carries the frames of the ends to frames of the ends. -/
theorem push_mem_endFrames {m : ℕ} {M N : ClosedOrientedManifold m} {W W' : BordismB M N}
    {f : W.carrier → W'.carrier} (hf : W.orientation.Preserves W'.orientation f)
    (hc : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) 1 f)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      f (W.inCollar p) = W'.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      f (W.outCollar p) = W'.outCollar p)
    {a : OrientedFrameBundle W.orientation} (h : a ∈ W.endFrames) :
    push hf hc a ∈ W'.endFrames := by
  rcases h with ⟨p, h⟩ | ⟨p, h⟩
  · exact Or.inl ⟨p, h.push hf hc W.isLocalDiffeomorph_inCollar.contMDiff hin⟩
  · exact Or.inr ⟨p, h.push hf hc W.isLocalDiffeomorph_outCollar.contMDiff hout⟩

variable {S T : SpinP1Surface} {W W' W'' : SpinP1Bordism S T}

/-- The condition on the `p₁`-structures of equivalent bordisms in terms of the pull-back. -/
theorem exists_isPullback_iff {ψ : W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W'.bordism.carrier}
    (hψ : W.bordism.orientation.Preserves W'.bordism.orientation ψ) :
    (∃ β, W.p1Structure.Homotopic β ∧ β.IsPullback ψ W'.p1Structure) ↔
      W.p1Structure.Homotopic
        (W'.p1Structure.comap hψ (ψ.contMDiff.of_le (by simp)) W.p1Structure.add_finrank) :=
  ⟨fun ⟨_, hβ, h⟩ => P1Lift.eq_comap hψ (ψ.contMDiff.of_le (by simp)) h ▸ hβ,
    fun h => ⟨_, h, fun _ _ => rfl⟩⟩

/-- Every spin bordism with `p₁`-structure is equivalent to itself. -/
theorem equiv_refl (W : SpinP1Bordism S T) : W.Equiv W :=
  ⟨Diffeomorph.refl _ _ _, Orientation.Preserves.id _, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩, RigidSpinStructure.isPullback_id _ _, W.p1Structure,
    P1Lift.homotopic_equivalence.refl _, isPullback_id _⟩

/-- **Equivalence of spin bordisms with `p₁`-structure is symmetric.** -/
theorem equiv_symm (h : W.Equiv W') : W'.Equiv W := by
  obtain ⟨ψ, hψ, hin, hout, hσ, h⟩ := h
  have hψ' : W'.bordism.orientation.Preserves W.bordism.orientation ψ.symm := hψ.diffeomorph_symm
  have hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ.symm := ψ.symm.contMDiff.of_le (by simp)
  have hin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.manifold.carrier, p.1.1 0 < ε →
      ψ.symm (W'.bordism.inCollar p) = W.bordism.inCollar p :=
    hin.imp fun ε h => ⟨h.1, fun p hp => by rw [← h.2 p hp, Diffeomorph.symm_apply_apply]⟩
  have hout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × T.manifold.carrier, p.1.1 0 < ε →
      ψ.symm (W'.bordism.outCollar p) = W.bordism.outCollar p :=
    hout.imp fun ε h => ⟨h.1, fun p hp => by rw [← h.2 p hp, Diffeomorph.symm_apply_apply]⟩
  refine ⟨ψ.symm, hψ', hin', hout', (hσ.symm hψ hψ' hc hd ψ.apply_symm_apply
    ψ.symm_apply_apply).mono fun b hb => ⟨_, push_mem_endFrames hψ' hd hin' hout' hb, ?_⟩,
    (exists_isPullback_iff hψ').2 (P1Lift.homotopic_equivalence.symm ?_)⟩
  · refine (push_push hψ' hψ ?_ hd hc b).trans ((isImageFrame_push _ _ b).eq
      ⟨(ψ.apply_symm_apply _).symm, fun i => ?_⟩) <;>
      rw [show ψ ∘ ψ.symm = id from funext ψ.apply_symm_apply]
    · exact Orientation.Preserves.id _
    · rw [tangentMap_id]
      rfl
  · have h2 := ((exists_isPullback_iff hψ).1 h).comap hψ' hd W'.p1Structure.add_finrank
      fun x hx => by
        rw [← ψ.symm.image_boundary (by simp)]
        exact mem_image_of_mem _ hx
    rwa [P1Lift.comap_comap_of_rightInverse W'.p1Structure ψ.apply_symm_apply] at h2

/-- **Equivalence of spin bordisms with `p₁`-structure is transitive.** -/
theorem equiv_trans (h : W.Equiv W') (h' : W'.Equiv W'') : W.Equiv W'' := by
  obtain ⟨ψ, hψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩, hσ, h⟩ := h
  obtain ⟨φ, hφ, ⟨ε', hε', hin'⟩, ⟨δ', hδ', hout'⟩, hσ', h'⟩ := h'
  have hc : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 φ := φ.contMDiff.of_le (by simp)
  have hφψ : W.bordism.orientation.Preserves W''.bordism.orientation (ψ.trans φ) :=
    hφ.comp hψ (φ.contMDiff.mdifferentiable (by simp)) (ψ.contMDiff.mdifferentiable (by simp))
  refine ⟨ψ.trans φ, hφψ, ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩,
    ⟨min δ δ', lt_min hδ hδ', fun p hp => ?_⟩, hσ.comp hψ hφ hφψ hc hd hσ' fun a ha =>
      push_mem_endFrames hψ hc ⟨ε, hε, hin⟩ ⟨δ, hδ, hout⟩ ha,
    (exists_isPullback_iff hφψ).2
      (P1Lift.homotopic_equivalence.trans ((exists_isPullback_iff hψ).1 h) ?_)⟩
  · exact (congrArg φ (hin p (hp.trans_le (min_le_left _ _)))).trans
      (hin' p (hp.trans_le (min_le_right _ _)))
  · exact (congrArg φ (hout p (hp.trans_le (min_le_left _ _)))).trans
      (hout' p (hp.trans_le (min_le_right _ _)))
  · have h2 := ((exists_isPullback_iff hφ).1 h').comap hψ hc W.p1Structure.add_finrank
      fun x hx => by
        rw [← ψ.image_boundary (by simp)]
        exact mem_image_of_mem _ hx
    rwa [P1Lift.comap_comap W''.p1Structure hψ hφ hφψ] at h2

/-- A bordism with other structures, the spin structure isomorphic relative to the ends and the
`p₁`-structure homotopic relative to the boundary, is equivalent to the given one. -/
theorem exists_equiv_of_homotopic (W : SpinP1Bordism S T) {φ : P1Lift W.bordism.orientation 0}
    (hφ : W.p1Structure.Homotopic φ) {q : RigidSpinStructure W.bordism.orientation}
    (hq : q.IsPullback id W.spin W.bordism.endFrames) :
    ∃ h₀ h₁ h₂ h₃, SpinP1Bordism.Equiv ⟨W.bordism, φ, h₀, h₁, q, h₂, h₃⟩ W := by
  have hq' : W.spin.IsPullback id q W.bordism.endFrames := by
    obtain ⟨k, hk, rfl⟩ := RigidSpinStructure.isPullback_id_iff.1 hq
    refine RigidSpinStructure.isPullback_id_iff.2 ⟨k, hk, RigidSpinStructure.transport_injective ?_⟩
    refine Eq.trans ?_ (PathTransport.gauge_gauge _ _ _).symm
    simp only [Int.units_mul_self]
    exact (PathTransport.gauge_one _).symm
  have hφ' : ∀ x ∈ (𝓡∂ 3).boundary W.bordism.carrier, φ.toFun x = W.p1Structure.toFun x := by
    obtain ⟨F, -, rfl, -, hF⟩ := hφ
    exact fun x hx => hF 1 x hx
  have h0 : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
  refine ⟨fun y u => ?_, fun y u => ?_, ?_, ?_, Diffeomorph.refl _ _ _, Orientation.Preserves.id _,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩, hq, W.p1Structure,
    P1Lift.homotopic_equivalence.symm hφ, isPullback_id _⟩
  · rw [hφ' _ (W.bordism.boundary_eq ▸ Or.inl ⟨_, h0, rfl⟩)]
    exact W.p1_inCollar y u
  · rw [hφ' _ (W.bordism.boundary_eq ▸ Or.inr ⟨_, h0, rfl⟩)]
    exact W.p1_outCollar y u
  · exact W.spin_inCollar.of_isPullback (Orientation.Preserves.id _) contMDiff_id
      W.bordism.isLocalDiffeomorph_inCollar.contMDiff ⟨1, one_pos, fun _ _ => rfl⟩ hq'
      fun p _ hp => Or.inl ⟨p, hp⟩
  · exact W.spin_outCollar.of_isPullback (Orientation.Preserves.id _) contMDiff_id
      W.bordism.isLocalDiffeomorph_outCollar.contMDiff ⟨1, one_pos, fun _ _ => rfl⟩ hq'
      fun p _ hp => Or.inr ⟨p, hp⟩

end Supplements.SpinP1
