/-
The corrected intersection number of a Heegaard splitting does not depend on the marking.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingSlide
import Canon.Lemmas.Walker.Marking.Change
import Canon.Lemmas.Walker.Proofs.Assembly.WordModel

/-!
# Change of marking

Two markings of a Heegaard splitting have their discs and their base points at different places of
the Heegaard surface.  An isotopy of the surface carries one disc to the other, and the base point
follows a path in the surface.  So the groups of the two punctured surfaces are isomorphic over this
path, and the boundary circles correspond.  Hence the words of the two markings have the same
corrected intersection numbers.

## Main results

* `ComparisonTheorems.Walker.exists_mulEquiv_puncturedSurface`: the isomorphism.
* `ComparisonTheorems.Walker.HasWords.isValue`: the corrected intersection numbers.
-/

open Set Function FundamentalGroup
open Casson.IsCassonOrientation
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M} {o : Manifold.Orientation (𝓡 3) M} {x₀ x₀' : M}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-- The groups of the surface less the discs of two adapted charts are isomorphic over a path in the
surface, and the boundary circles of the discs correspond. -/
theorem exists_mulEquiv_puncturedSurface (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hd : IsDiscChart o H₁ H₂ ψ) (hd' : IsDiscChart o H₁ H₂ ψ') (hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ)
    (hψ' : x₀' ∈ puncturedSurface H₁ H₂ ψ') {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))}
    (hℓ : ∀ z, (ℓ z : M) = boundaryLoop ψ z) {ℓ' : C(Circle, ↥(puncturedSurface H₁ H₂ ψ'))}
    (hℓ' : ∀ z, (ℓ' z : M) = boundaryLoop ψ' z) :
    ∃ (τ : Path (⟨x₀, hψ.1⟩ : ↥(H₁ ∩ H₂)) ⟨x₀', hψ'.1⟩)
      (Θ : FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩ ≃*
        FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ') ⟨x₀', hψ'⟩),
      (∀ u, inclusionHom sdiff_subset hψ' (Θ u) =
        fundamentalGroupMulEquivOfPath τ (inclusionHom sdiff_subset hψ u)) ∧
      ∀ u, RepresentsLoop u ℓ → RepresentsLoop (Θ u) ℓ' := by
  have := hs.connectedSpace
  have hs' : Canon.IsHeegaardSplitting g H₁ H₂ := Bridge.isHeegaardSplitting_iff_other.1 hs
  have h := Bridge.isSideChart_of_isDiscChart hd
  have h' := Bridge.isSideChart_of_isDiscChart hd'
  set x1 := Bridge.puncturedToCompl h ⟨x₀, hψ⟩
  set x1' := Bridge.puncturedToCompl h' ⟨x₀', hψ'⟩
  obtain ⟨x2, S, τ, hS, -, hS'⟩ := Bridge.exists_slide hs' h h' (y := Bridge.boundaryPlane h 0)
    (y' := Bridge.boundaryPlane h' 0) (by simp [Bridge.boundaryPlane])
    (by simp [Bridge.boundaryPlane]) rfl rfl x1
  have := (Bridge.pathConnectedSpace_compl hs' o (Bridge.boundaryPlane h' 0)).1
  let q : Path x2 x1' := PathConnectedSpace.somePath _ _
  let K := MulEquiv.ofBijective _ (Bridge.bijective_map_puncturedToCompl h ⟨x₀, hψ⟩)
  let K' := MulEquiv.ofBijective _ (Bridge.bijective_map_puncturedToCompl h' ⟨x₀', hψ'⟩)
  let val' : C(({Bridge.boundaryPlane h' 0}ᶜ : Set ↥(H₁ ∩ H₂)), ↥(H₁ ∩ H₂)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hK' : ∀ u, K' ((K.trans (S.trans ((fundamentalGroupMulEquivOfPath q).trans K'.symm))) u) =
      fundamentalGroupMulEquivOfPath q (S (K u)) := fun u => K'.apply_symm_apply _
  refine ⟨τ.trans (q.map val'.continuous),
    K.trans (S.trans ((fundamentalGroupMulEquivOfPath q).trans K'.symm)), fun u => ?_,
    fun u hu => ?_⟩
  · refine (Canon.fundamentalGroup_map_comp val' (Bridge.puncturedToCompl h') _).trans ?_
    refine (congrArg (FundamentalGroup.map val' x1') (hK' u)).trans ?_
    refine (Canon.map_equivOfPath val' q _).trans ?_
    refine Eq.trans ?_ (Canon.equivOfPath_trans τ (q.map val'.continuous) _).symm
    refine congrArg (fundamentalGroupMulEquivOfPath (q.map val'.continuous)) ((hS (K u)).trans ?_)
    exact congrArg (fundamentalGroupMulEquivOfPath τ) (Canon.fundamentalGroup_map_comp
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(({Bridge.boundaryPlane h 0}ᶜ : Set ↥(H₁ ∩ H₂)), ↥(H₁ ∩ H₂)))
      (Bridge.puncturedToCompl h) u).symm
  · refine (Bridge.representsLoop_puncturedToCompl_iff h' hs' ℓ' hℓ').1
      ((congrArg (RepresentsLoop · _) (hK' u)).mpr ?_)
    exact (representsLoop_mulEquivOfPath_iff q).2
      (hS' _ ((Bridge.representsLoop_puncturedToCompl_iff h hs' ℓ hℓ).2 hu))

/-- **Change of marking.**  The words of two markings of a Heegaard splitting have the same
corrected intersection numbers. -/
theorem HasWords.isValue (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) {W W' : WordPair g}
    (h : HasWords o H₁ H₂ W.u W.v) (h' : HasWords o H₁ H₂ W'.u W'.v) {w : ℝ} (hw : W.IsValue w) :
    W'.IsValue w := by
  obtain ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, hm, hu, hv⟩ := h
  obtain ⟨x₀', hx₀', ψ', hψ', ℓ', c', x₁', x₂', hm', hu', hv'⟩ := h'
  have := hs.hasTraceCharts_fst hx₀.1
  have := hs.hasTraceCharts_snd hx₀.2
  have := hs.hasTraceCharts_inter hx₀
  have := hs.hasTraceCharts_fst hx₀'.1
  have := hs.hasTraceCharts_snd hx₀'.2
  have := hs.hasTraceCharts_inter hx₀'
  obtain ⟨Φ, hΦ, hI⟩ := (WordPair.isValue_iff (Bridge.isStandardGenerators_of_isMarking hs hm)
    (j₁ := inclusionHom inter_subset_left hx₀) (j₂ := inclusionHom inter_subset_right hx₀)
    (fun k => (congrArg x₁.repr (inclusionHom_inclusionHom _ _ hψ _)).trans (hu k))
    fun k => (congrArg x₂.repr (inclusionHom_inclusionHom _ _ hψ _)).trans (hv k)).1 hw
  obtain ⟨τ, Θ, hΘ, hΘ'⟩ := exists_mulEquiv_puncturedSurface hs hm.1 hm'.1 hψ hψ' hm.2.1 hm'.2.1
  have hj : ∀ {H : Set M} (hH : H₁ ∩ H₂ ⊆ H) (y : FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩),
      inclusionHom hH hx₀' (fundamentalGroupMulEquivOfPath τ y) =
        fundamentalGroupMulEquivOfPath (τ.map (continuous_inclusion hH))
          (inclusionHom hH hx₀ y) := fun hH =>
    Canon.map_equivOfPath ⟨Set.inclusion hH, continuous_inclusion hH⟩ τ
  refine (WordPair.isValue_iff (Bridge.isStandardGenerators_of_isMarking hs hm')
    (j₁ := inclusionHom inter_subset_left hx₀') (j₂ := inclusionHom inter_subset_right hx₀')
    (fun k => (congrArg x₁'.repr (inclusionHom_inclusionHom _ _ hψ' _)).trans (hu' k))
    fun k => (congrArg x₂'.repr (inclusionHom_inclusionHom _ _ hψ' _)).trans (hv' k)).2
    ⟨_, hΦ.permCongr (fundamentalGroupMulEquivOfPath τ),
      (hI.of_mulEquiv Θ (fundamentalGroupMulEquivOfPath τ)
        (fundamentalGroupMulEquivOfPath (τ.map (continuous_inclusion inter_subset_left)))
        (fundamentalGroupMulEquivOfPath (τ.map (continuous_inclusion inter_subset_right)))
        (c.map_apply Θ) hΘ (hj _) (hj _) (x₁.map_apply _) (x₂.map_apply _)).of_isConj ?_ ?_ ?_
        (hΦ.permCongr (fundamentalGroupMulEquivOfPath τ)).2.2.2.1⟩
  · rw [commutatorWord_map]
    exact (hΘ' _ hm.representsLoop_commutatorWord).isConj hm'.representsLoop_commutatorWord
  · exact isPositiveBasis_of_mulEquiv Θ _ _ (c.map_apply Θ)
      (fun y => (congrArg (inclusionHom inter_subset_left hx₀') (hΘ y)).trans ((hj _ _).trans
        (congrArg _ (inclusionHom_inclusionHom _ _ hψ y))))
      (fun y => (congrArg (inclusionHom inter_subset_right hx₀') (hΘ y)).trans ((hj _ _).trans
        (congrArg _ (inclusionHom_inclusionHom _ _ hψ y)))) hm.2.2.2
  · have e : ∀ {H : Set M} (hH : H₁ ∩ H₂ ⊆ H), inclusionHom (sdiff_subset.trans hH) hψ' =
        (inclusionHom hH hx₀').comp (inclusionHom sdiff_subset hψ') := fun hH =>
      MonoidHom.ext fun q => (inclusionHom_inclusionHom (A := puncturedSurface H₁ H₂ ψ')
        sdiff_subset hH hψ' q).symm
    exact (congrArg₂ (IsPositiveBasis c' x₁' x₂') (e inter_subset_left)
      (e inter_subset_right)).mp hm'.2.2.2

end ComparisonTheorems.Walker

end
