/-
Spin structures in rigid form on disjoint unions of bordisms.
-/
import Canon.Lemmas.FurtherTheory.SpinWeight
import Canon.Lemmas.SpinTQFT.Rigid.BordismGluing
import Canon.Lemmas.SpinTQFT.Rigid.CanonicalMaps
import Canon.Lemmas.SpinTQFT.Rigid.SliceFrames

/-!
# Spin structures on disjoint unions of bordisms

Two spin structures on the disjoint union of two spin bordisms that restrict to those of the two
parts, relative to the ends, are isomorphic relative to the ends.

## Main results

* `BordismB.SpinSurface.exists_sum`, `BordismB.SpinBordism.exists_sum`: disjoint unions exist.
* `BordismB.SpinBordism.isPullback_id_of_sum`: they are unique relative to the ends.
-/

open Set Function Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

open Manifold.OrientedFrameBundle

/-- Two pull-backs of one spin structure along one map, relative to a set of frames, are isomorphic
relative to this set. -/
theorem Manifold.RigidSpinStructure.IsPullback.isPullback_id {E H H' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E H'} {A B : Type} [TopologicalSpace A]
    [ChartedSpace H A] [IsManifold I 1 A] [TopologicalSpace B] [ChartedSpace H' B]
    [IsManifold I' 1 B]
    {o : Orientation I A} {o' : Orientation I' B} {f : A → B} (hf : o.Preserves o' f)
    (hc : ContMDiff I I' 1 f) {q q' : RigidSpinStructure o} {r : RigidSpinStructure o'}
    {F : Set (OrientedFrameBundle o)} (h : q.IsPullback f r F) (h' : q'.IsPullback f r F) :
    q.IsPullback id q' F := by
  obtain ⟨k, hk, e⟩ := (RigidSpinStructure.isPullback_iff hf hc).1 h
  obtain ⟨l, hl, e'⟩ := (RigidSpinStructure.isPullback_iff hf hc).1 h'
  refine RigidSpinStructure.isPullback_id_iff.2 ⟨fun p : OrientedFrameBundle o => l p * k p,
    fun p hp => by simp only [hk p hp, hl p hp, one_mul], RigidSpinStructure.transport_injective ?_⟩
  rw [RigidSpinStructure.transport_gauge, e, e', PathTransport.gauge_gauge]
  simp only [← mul_assoc, Int.units_mul_self, one_mul]

namespace BordismB

/-- A frame of the ends of a bordism, seen in the disjoint union with a second one. -/
theorem push_inl_mem_endFrames {M N M' N' : ClosedOrientedManifold 2} (W : BordismB M N)
    (W' : BordismB M' N') {a : OrientedFrameBundle W.orientation} (ha : a ∈ W.endFrames) :
    push (Orientation.preserves_inl W.orientation W'.orientation) ContMDiff.inl a ∈
      (W.sum W').endFrames :=
  ha.imp (fun ⟨p, hp⟩ => ⟨_, FurtherTheory.SpinWeight.isEndFrame_push (X := W.sum W')
    (Q := M.sum M') _ (Orientation.preserves_inl _ _) _ ContMDiff.inl
    (W.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
    ((W.sum W').isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp)) (fun _ _ => rfl) hp⟩)
    fun ⟨p, hp⟩ => ⟨_, FurtherTheory.SpinWeight.isEndFrame_push (X := W.sum W')
    (Q := N.sum N') _ (Orientation.preserves_inl _ _) _ ContMDiff.inl
    (W.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp))
    ((W.sum W').isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp)) (fun _ _ => rfl) hp⟩

/-- The restriction to an end that is read through a diffeomorphism carrying the spin structures. -/
theorem IsSpinRestriction.relabel {M N P P' : ClosedOrientedManifold 2} {W : BordismB M N}
    {c : EuclideanHalfSpace 1 × P.carrier → W.carrier} {s : ℝ}
    {d : EuclideanHalfSpace 1 × P'.carrier → W.carrier} {q : RigidSpinStructure W.orientation}
    {σ : RigidSpinStructure P.orientation} {σ' : RigidSpinStructure P'.orientation}
    (h : W.IsSpinRestriction c s q σ) (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) 1 c)
    (hd : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) 1 d) (f : P.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P'.carrier)
    (hf : P.orientation.Preserves P'.orientation f) (hσ : σ.IsPullback f σ' univ)
    (hcd : ∀ t x, c (t, x) = d (t, f x)) : W.IsSpinRestriction d s q σ' := fun p₁ p₂ γ =>
  FurtherTheory.SpinWeight.exists_path_push (j := id) (Orientation.Preserves.id _) hf contMDiff_id
    (f.contMDiff.of_le (by simp)) hc hd hcd f.toHomeomorph.isEmbedding
    (range_eq_univ.2 f.surjective ▸ isClopen_univ) hσ
    ((q.isPullback_refl.comap_eq (Orientation.Preserves.id _) contMDiff_id).symm ▸ h) γ
    (f.surjective _)

/-- Two spin surfaces have a disjoint union. -/
theorem SpinSurface.exists_sum (S S' : SpinSurface) :
    ∃ σ : RigidSpinStructure (S.surface.sum S'.surface).orientation,
      S.spin.IsPullback (M' := (S.surface.sum S'.surface).carrier) Sum.inl σ univ ∧
        S'.spin.IsPullback (M' := (S.surface.sum S'.surface).carrier) Sum.inr σ univ := by
  obtain ⟨σ, ⟨h, h'⟩, -⟩ := existsUnique_comap_of_disjoint
    (Orientation.preserves_inl S.surface.orientation S'.surface.orientation)
    (Orientation.preserves_inr S.surface.orientation S'.surface.orientation)
    ContMDiff.inl ContMDiff.inr .inl .inr range_inl_union_range_inr range_inl_inter_range_inr
    S.spin S'.spin
  exact ⟨σ, h ▸ RigidSpinStructure.isPullback_comap _ _ _,
    h' ▸ RigidSpinStructure.isPullback_comap _ _ _⟩

/-- The exchange of the parts carries a disjoint union of a spin surface with itself to itself. -/
theorem SpinSurface.isPullback_sumComm (S : SpinSurface)
    {σ : RigidSpinStructure (S.surface.sum S.surface).orientation}
    (h : S.spin.IsPullback (M' := (S.surface.sum S.surface).carrier) Sum.inl σ univ)
    (h' : S.spin.IsPullback (M' := (S.surface.sum S.surface).carrier) Sum.inr σ univ) :
    σ.IsPullback (M' := (S.surface.sum S.surface).carrier)
      (ClosedOrientedManifold.sumComm S.surface S.surface) σ univ := by
  have hf := ClosedOrientedManifold.preserves_sumComm S.surface S.surface
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 (ClosedOrientedManifold.sumComm S.surface S.surface) :=
    (ClosedOrientedManifold.sumComm S.surface S.surface).contMDiff.of_le (by simp)
  have hl := Orientation.preserves_inl S.surface.orientation S.surface.orientation
  have hr := Orientation.preserves_inr S.surface.orientation S.surface.orientation
  have hτ := RigidSpinStructure.isPullback_comap hf hc σ
  have e := (existsUnique_comap_of_disjoint hl hr ContMDiff.inl ContMDiff.inr .inl .inr
    range_inl_union_range_inr range_inl_inter_range_inr S.spin S.spin).unique
    ⟨(RigidSpinStructure.IsPullback.of_comp hl hf ContMDiff.inl hc h' hτ).comap_eq hl ContMDiff.inl,
      (RigidSpinStructure.IsPullback.of_comp hr hf ContMDiff.inr hc h hτ).comap_eq hr ContMDiff.inr⟩
    ⟨h.comap_eq hl ContMDiff.inl, h'.comap_eq hr ContMDiff.inr⟩
  exact (congrArg (fun τ : RigidSpinStructure (S.surface.sum S.surface).orientation =>
    τ.IsPullback (M' := (S.surface.sum S.surface).carrier)
      (ClosedOrientedManifold.sumComm S.surface S.surface) σ univ) e).mp hτ

namespace SpinBordism

variable {S T S' T' : SpinSurface}

/-- Over every frame of the incoming end there is a frame of the bordism. -/
theorem exists_isEndFrame_inCollar (W : SpinBordism S T)
    (p : OrientedFrameBundle S.surface.orientation) :
    ∃ a, W.toBordismB.IsEndFrame W.toBordismB.inCollar 1 p a := by
  obtain ⟨a, _, γ, hγ, -⟩ := W.restricts_in p p (Path.refl p)
  exact ⟨a, by simpa using hγ 0⟩

/-- Over every frame of the outgoing end there is a frame of the bordism. -/
theorem exists_isEndFrame_outCollar (W : SpinBordism S T)
    (p : OrientedFrameBundle T.surface.orientation) :
    ∃ a, W.toBordismB.IsEndFrame W.toBordismB.outCollar (-1) p a := by
  obtain ⟨a, _, γ, hγ, -⟩ := W.restricts_out p p (Path.refl p)
  exact ⟨a, by simpa using hγ 0⟩

/-- Two spin bordisms have a disjoint union: a spin structure that restricts to both and to the spin
structures of the disjoint unions of the ends. -/
theorem exists_sum (W : SpinBordism S T) (W' : SpinBordism S' T')
    {σ : RigidSpinStructure (S.surface.sum S'.surface).orientation}
    {τ : RigidSpinStructure (T.surface.sum T'.surface).orientation}
    (hσ : S.spin.IsPullback (M' := (S.surface.sum S'.surface).carrier) Sum.inl σ univ ∧
      S'.spin.IsPullback (M' := (S.surface.sum S'.surface).carrier) Sum.inr σ univ)
    (hτ : T.spin.IsPullback (M' := (T.surface.sum T'.surface).carrier) Sum.inl τ univ ∧
      T'.spin.IsPullback (M' := (T.surface.sum T'.surface).carrier) Sum.inr τ univ) :
    ∃ q : RigidSpinStructure (W.toBordismB.sum W'.toBordismB).orientation,
      (W.toBordismB.sum W'.toBordismB).IsSpinRestriction
          (W.toBordismB.sum W'.toBordismB).inCollar 1 q σ ∧
        (W.toBordismB.sum W'.toBordismB).IsSpinRestriction
          (W.toBordismB.sum W'.toBordismB).outCollar (-1) q τ ∧
        W.spin.IsPullback (M' := (W.toBordismB.sum W'.toBordismB).carrier) Sum.inl q univ ∧
        W'.spin.IsPullback (M' := (W.toBordismB.sum W'.toBordismB).carrier) Sum.inr q univ := by
  obtain ⟨B, r, hin, hout⟩ := W
  obtain ⟨B', r', hin', hout'⟩ := W'
  have hl := Orientation.preserves_inl B.orientation B'.orientation
  have hr := Orientation.preserves_inr B.orientation B'.orientation
  obtain ⟨q, ⟨rfl, rfl⟩, -⟩ := existsUnique_comap_of_disjoint hl hr ContMDiff.inl ContMDiff.inr
    .inl .inr range_inl_union_range_inr range_inl_inter_range_inr r r'
  have aux : ∀ {P P' : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × P.carrier → B.carrier}
      {c' : EuclideanHalfSpace 1 × P'.carrier → B'.carrier} {s : ℝ} {ρ ρ' υ},
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c' →
      B.IsSpinRestriction c s (RigidSpinStructure.comap hl ContMDiff.inl q) ρ →
      B'.IsSpinRestriction c' s (RigidSpinStructure.comap hr ContMDiff.inr q) ρ' →
      ρ.IsPullback (M' := (P.sum P').carrier) Sum.inl υ univ →
      ρ'.IsPullback (M' := (P.sum P').carrier) Sum.inr υ univ →
      (B.sum B').IsSpinRestriction (P := P.sum P') (sumCollar c c') s q υ := by
    intro P P' c c' s ρ ρ' υ hc hc' h h' hυ hυ' p₁ p₂ γ
    have hd : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) 1 (sumCollar c c') :=
      (isLocalDiffeomorph_sumCollar hc hc').contMDiff.of_le (by simp)
    rcases range_inl_union_range_inr.symm.subset (mem_univ (proj p₁)) with hp | hp
    · exact FurtherTheory.SpinWeight.exists_path_push hl (Orientation.preserves_inl _ _)
        ContMDiff.inl ContMDiff.inl (hc.contMDiff.of_le (by simp)) hd (fun _ _ => rfl) .inl
        isClopen_range_inl hυ h γ hp
    · exact FurtherTheory.SpinWeight.exists_path_push hr (Orientation.preserves_inr _ _)
        ContMDiff.inr ContMDiff.inr (hc'.contMDiff.of_le (by simp)) hd (fun _ _ => rfl) .inr
        isClopen_range_inr hυ' h' γ hp
  exact ⟨q, aux B.isLocalDiffeomorph_inCollar B'.isLocalDiffeomorph_inCollar hin hin' hσ.1 hσ.2,
    aux B.isLocalDiffeomorph_outCollar B'.isLocalDiffeomorph_outCollar hout hout' hτ.1 hτ.2,
    RigidSpinStructure.isPullback_comap hl ContMDiff.inl q,
    RigidSpinStructure.isPullback_comap hr ContMDiff.inr q⟩

/-- Two spin structures on the disjoint union of two spin bordisms that restrict to those of the two
parts, relative to the ends, are isomorphic relative to the ends. -/
theorem isPullback_id_of_sum (W : SpinBordism S T) (W' : SpinBordism S' T')
    {q q' : RigidSpinStructure (W.toBordismB.sum W'.toBordismB).orientation}
    (h₁ : W.spin.IsPullback (M' := (W.toBordismB.sum W'.toBordismB).carrier) Sum.inl q
      W.toBordismB.endFrames)
    (h₂ : W'.spin.IsPullback (M' := (W.toBordismB.sum W'.toBordismB).carrier) Sum.inr q
      W'.toBordismB.endFrames)
    (h₁' : W.spin.IsPullback (M' := (W.toBordismB.sum W'.toBordismB).carrier) Sum.inl q'
      W.toBordismB.endFrames)
    (h₂' : W'.spin.IsPullback (M' := (W.toBordismB.sum W'.toBordismB).carrier) Sum.inr q'
      W'.toBordismB.endFrames) :
    q.IsPullback id q' (W.toBordismB.sum W'.toBordismB).endFrames := by
  obtain ⟨B, r, hin, hout⟩ := W
  obtain ⟨B', r', hin', hout'⟩ := W'
  have hl := Orientation.preserves_inl B.orientation B'.orientation
  have hr := Orientation.preserves_inr B.orientation B'.orientation
  obtain ⟨k, hk, e⟩ := (RigidSpinStructure.isPullback_iff hl ContMDiff.inl).1 h₁
  obtain ⟨l, hl', e'⟩ := (RigidSpinStructure.isPullback_iff hl ContMDiff.inl).1 h₁'
  obtain ⟨k', hk', f⟩ := (RigidSpinStructure.isPullback_iff hr ContMDiff.inr).1 h₂
  obtain ⟨l', hl'', f'⟩ := (RigidSpinStructure.isPullback_iff hr ContMDiff.inr).1 h₂'
  let J := push hl ContMDiff.inl
  let J' := push hr ContMDiff.inr
  let K : OrientedFrameBundle (B.sum B').orientation → ℤˣ :=
    Function.extend J (fun a => l a * k a) (Function.extend J' (fun b => l' b * k' b) 1)
  have hK : ∀ a, K (J a) = l a * k a :=
    (isEmbedding_push _ _ IsEmbedding.inl).injective.extend_apply _ _
  have hK' : ∀ b, K (J' b) = l' b * k' b := fun b => by
    refine (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => ?_).trans
      ((isEmbedding_push _ _ IsEmbedding.inr).injective.extend_apply _ _ b)
    exact Sum.inl_ne_inr (congrArg proj ha)
  refine RigidSpinStructure.isPullback_id_iff.2 ⟨K, ?_, RigidSpinStructure.transport_injective
    (PathTransport.eq_of_comap_frames_sum _ _ ?_ ?_)⟩
  · have aux : ∀ {P P' : ClosedOrientedManifold 2}
        {c : EuclideanHalfSpace 1 × P.carrier → B.carrier}
        {c' : EuclideanHalfSpace 1 × P'.carrier → B'.carrier} {s : ℝ},
        IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c →
        IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c' →
        (∀ p, ∃ a ∈ B.endFrames, B.IsEndFrame c s p a) →
        (∀ p, ∃ a ∈ B'.endFrames, B'.IsEndFrame c' s p a) →
        ∀ (p : OrientedFrameBundle (P.sum P').orientation) a,
          (B.sum B').IsEndFrame (P := P.sum P') (sumCollar c c') s p a → K a = 1 := by
      intro P P' c c' s hc hc' h h' p a ha
      have hd : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) 1 (sumCollar c c') :=
        (isLocalDiffeomorph_sumCollar hc hc').contMDiff.of_le (by simp)
      rcases PathTransport.exists_frame_sum (o := P.orientation) (o' := P'.orientation) p with
        ⟨p₀, rfl⟩ | ⟨p₀, rfl⟩
      · obtain ⟨b, hb, hb'⟩ := h p₀
        rw [ha.eq (FurtherTheory.SpinWeight.isEndFrame_push (X := B.sum B') (Q := P.sum P') hl
          (Orientation.preserves_inl P.orientation P'.orientation) ContMDiff.inl ContMDiff.inl
          (hc.contMDiff.of_le (by simp)) hd (fun _ _ => rfl) hb')]
        exact (hK b).trans (by rw [hk b hb, hl' b hb, one_mul])
      · obtain ⟨b, hb, hb'⟩ := h' p₀
        rw [ha.eq (FurtherTheory.SpinWeight.isEndFrame_push (X := B.sum B') (Q := P.sum P') hr
          (Orientation.preserves_inr P.orientation P'.orientation) ContMDiff.inr ContMDiff.inr
          (hc'.contMDiff.of_le (by simp)) hd (fun _ _ => rfl) hb')]
        exact (hK' b).trans (by rw [hk' b hb, hl'' b hb, one_mul])
    rintro a (⟨p, ha⟩ | ⟨p, ha⟩)
    · exact aux B.isLocalDiffeomorph_inCollar B'.isLocalDiffeomorph_inCollar
        (fun p => (exists_isEndFrame_inCollar ⟨B, r, hin, hout⟩ p).imp
          fun a h => ⟨Or.inl ⟨p, h⟩, h⟩)
        (fun p => (exists_isEndFrame_inCollar ⟨B', r', hin', hout'⟩ p).imp
          fun a h => ⟨Or.inl ⟨p, h⟩, h⟩) p a ha
    · exact aux B.isLocalDiffeomorph_outCollar B'.isLocalDiffeomorph_outCollar
        (fun p => (exists_isEndFrame_outCollar ⟨B, r, hin, hout⟩ p).imp
          fun a h => ⟨Or.inr ⟨p, h⟩, h⟩)
        (fun p => (exists_isEndFrame_outCollar ⟨B', r', hin', hout'⟩ p).imp
          fun a h => ⟨Or.inr ⟨p, h⟩, h⟩) p a ha
  · have h := congrArg (fun τ => PathTransport.gauge τ k) (e.symm.trans e')
    simp only [PathTransport.gauge_gauge, Int.units_mul_self, PathTransport.gauge_one] at h
    exact h.trans (congrArg (PathTransport.gauge _) (funext fun a => (hK a).symm))
  · have h := congrArg (fun τ => PathTransport.gauge τ k') (f.symm.trans f')
    simp only [PathTransport.gauge_gauge, Int.units_mul_self, PathTransport.gauge_one] at h
    exact h.trans (congrArg (PathTransport.gauge _) (funext fun a => (hK' a).symm))

end SpinBordism

end BordismB
