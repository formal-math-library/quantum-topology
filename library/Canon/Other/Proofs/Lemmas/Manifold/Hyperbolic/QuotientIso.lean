import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CompactCentre
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientOrientation

/-!
# Groups uniformizing one space

Two groups that uniformize the same space are isomorphic, by lifting the identity to hyperbolic
three-space. Groups of Poincaré extensions uniformize orientable spaces only, and groups conjugate
by an isometry have fundamental domains of the same measure.

## Main results

* `Canon.IsUniformizingGroup.exists_mulEquiv_homeomorph`
* `Canon.IsUniformizingGroup.nonempty_mulEquiv`
* `Canon.IsUniformizingGroup.isOrientableManifold`
* `Canon.IsUniformizingGroup.measure_eq_of_conj`
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {Γ Γ' : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]

namespace IsUniformizingGroup

/-- Two elements of a uniformizing group that agree at one point are equal. -/
theorem eq_of_smul_eq (h : IsUniformizingGroup Γ X) {γ δ : Γ} {p : UpperHalfSpace3}
    (hp : γ • p = δ • p) : γ = δ :=
  (inv_mul_eq_one.1 (h.eq_one_of_smul_eq (δ⁻¹ * γ) p (by rw [mul_smul, hp, inv_smul_smul]))).symm

/-- Groups that uniformize the same space are carried onto one another by a homeomorphism of
hyperbolic space. -/
theorem exists_mulEquiv_homeomorph (h : IsUniformizingGroup Γ X) (h' : IsUniformizingGroup Γ' X) :
    ∃ (θ : Γ ≃* Γ') (F : UpperHalfSpace3 ≃ₜ UpperHalfSpace3),
      ∀ (γ : Γ) p, F (γ • p) = θ γ • F p := by
  have : LocallyPathConnectedSpace UpperHalfSpace3 :=
    isOpenEmbedding_toEuclidean.locallyPathConnectedSpace
  obtain ⟨q, hq, -, horb⟩ := h.exists_isCoveringMap
  obtain ⟨q', hq', hs', horb'⟩ := h'.exists_isCoveringMap
  set p₀ : UpperHalfSpace3 := default
  obtain ⟨p₁, hp₁⟩ := hs' (q p₀)
  obtain ⟨H, ⟨hH₀, hH⟩, -⟩ := hq'.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ p₀ p₁ hp₁
  obtain ⟨G, ⟨hG₀, hG⟩, -⟩ :=
    hq.existsUnique_continuousMap_lifts ⟨q', hq'.continuous⟩ p₁ p₀ hp₁.symm
  have hH' : ∀ p, q' (H p) = q p := congrFun hH
  have hG' : ∀ p, q (G p) = q' p := congrFun hG
  have hGH : ∀ p, G (H p) = p := congrFun (hq.eq_of_comp_eq (g₁ := fun p => G (H p)) (g₂ := id)
    (G.continuous.comp H.continuous) continuous_id
    (funext fun p => (hG' _).trans (hH' p)) p₀ (by simp [hH₀, hG₀]))
  have hHG : ∀ p, H (G p) = p := congrFun (hq'.eq_of_comp_eq (g₁ := fun p => H (G p)) (g₂ := id)
    (H.continuous.comp G.continuous) continuous_id
    (funext fun p => (hH' _).trans (hG' p)) p₁ (by simp [hH₀, hG₀]))
  have hconj : ∀ γ : Γ, ∃ δ : Γ', ∀ p, H (γ • p) = δ • H p := fun γ => by
    have hγ : ∀ p, q' (H (γ • p)) = q' (H p) := fun p => by
      rw [hH', hH']
      exact (horb _ _).2 ⟨γ, rfl⟩
    obtain ⟨δ, hδ⟩ := (horb' _ _).1 (hγ p₀)
    exact ⟨δ, congrFun (hq'.eq_of_comp_eq (g₁ := fun p => H (γ • p)) (g₂ := fun p => δ • H p)
      (H.continuous.comp (continuous_const_smul γ))
      ((continuous_const_smul δ).comp H.continuous)
      (funext fun p => (hγ p).trans ((horb' _ _).2 ⟨δ, rfl⟩).symm) p₀ hδ.symm)⟩
  choose e he using hconj
  let f : Γ →* Γ' := MonoidHom.mk' e fun γ γ' => h'.eq_of_smul_eq (p := H p₀) <| by
    rw [mul_smul, ← he, ← he, ← he, mul_smul]
  refine ⟨MulEquiv.ofBijective f ⟨fun γ γ' hγ => h.eq_of_smul_eq (p := p₀) ?_, fun δ => ?_⟩,
    ⟨⟨H, G, hGH, hHG⟩, H.continuous, G.continuous⟩, he⟩
  · rw [← hGH (γ • p₀), ← hGH (γ' • p₀), he, he]
    exact congrArg (fun δ : Γ' => G (δ • H p₀)) hγ
  · obtain ⟨γ, hγ⟩ : G (δ • H p₀) ∈ MulAction.orbit Γ p₀ :=
      (horb _ _).1 (by rw [hG', ← hH' p₀]; exact (horb' _ _).2 ⟨δ, rfl⟩)
    exact ⟨γ, h'.eq_of_smul_eq (p := H p₀) (((he γ p₀).symm.trans (congrArg H hγ)).trans (hHG _))⟩

/-- Two groups that uniformize the same space are isomorphic. -/
theorem nonempty_mulEquiv (h : IsUniformizingGroup Γ X) (h' : IsUniformizingGroup Γ' X) :
    Nonempty (Γ ≃* Γ') :=
  let ⟨θ, _⟩ := exists_mulEquiv_homeomorph h h'
  ⟨θ⟩

/-- A space uniformized by Poincaré extensions of matrices is an orientable manifold. -/
theorem isOrientableManifold {G : Subgroup SL(2, ℂ)}
    (h : IsUniformizingGroup (G.map toIsometryEquiv) X) : IsOrientableManifold 3 X := by
  obtain ⟨q, hq, hs, horb⟩ := h.exists_isCoveringMap
  obtain ⟨φ⟩ := h.nonempty_homeomorph
  have := h.properlyDiscontinuous
  have : T2Space X := φ.symm.t2Space
  have : SecondCountableTopology
      (MulAction.orbitRel.Quotient (G.map toIsometryEquiv) UpperHalfSpace3) :=
    ContinuousConstSMul.secondCountableTopology
  have : SecondCountableTopology X := φ.isInducing.secondCountableTopology
  refine isOrientableManifold_of_forall_smul hq.isLocalHomeomorph hs fun p p' hpp => ?_
  obtain ⟨⟨_, g, hg, rfl⟩, hgp⟩ := (horb p p').1 hpp
  exact ⟨g, hgp, fun y => (horb _ _).2 ⟨⟨_, g, hg, rfl⟩, rfl⟩⟩

/-- The isometries of a group uniformizing an orientable space are Poincaré extensions of
matrices. -/
theorem exists_eq_toIsometryEquiv (h : IsUniformizingGroup Γ X) (hX : IsOrientableManifold 3 X)
    {γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} (hγ : γ ∈ Γ) :
    ∃ g : SL(2, ℂ), γ = toIsometryEquiv g := by
  obtain ⟨q, hq, -, horb⟩ := h.exists_isCoveringMap
  obtain ⟨g, hg⟩ := exists_eq_smul_of_isOrientableManifold hq.isLocalHomeomorph hX γ
    fun y => (horb _ _).2 ⟨⟨γ, hγ⟩, rfl⟩
  exact ⟨g, IsometryEquiv.ext hg⟩

/-- Fundamental domains of groups conjugate by an isometry have the same measure. -/
theorem measure_eq_of_conj (h : IsUniformizingGroup Γ X) (e : Γ ≃* Γ')
    (g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
    (he : ∀ γ : Γ, (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) = g * e γ * g⁻¹)
    {s t : Set UpperHalfSpace3} (hs : IsFundamentalDomain Γ s hyperbolicMeasure)
    (ht : IsFundamentalDomain Γ' t hyperbolicMeasure) :
    hyperbolicMeasure s = hyperbolicMeasure t := by
  have hmp := measurePreserving_isometryEquiv g.symm
  have hd : IsFundamentalDomain Γ (g.toEquiv '' t) hyperbolicMeasure :=
    ht.image_of_equiv g.toEquiv hmp.quasiMeasurePreserving e.toEquiv fun γ x => by
      change g (((e γ : Γ') : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) x) =
        (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (g x)
      rw [he γ, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
  rw [h.measure_eq hs hd, g.toEquiv.image_eq_preimage_symm]
  exact hmp.measure_preimage ht.nullMeasurableSet

end IsUniformizingGroup

end Canon

end
