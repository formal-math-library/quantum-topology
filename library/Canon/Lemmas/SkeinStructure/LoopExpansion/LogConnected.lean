/-
The logarithm of the integral among open diagrams is a series of connected diagrams.
-/
import Canon.Lemmas.Jacobi.OneLoop.GroupLike
import Canon.Lemmas.SkeinStructure.LoopExpansion.ConnectedGlue
import Canon.Lemmas.SkeinStructure.LoopExpansion.ConnectedSum
import Canon.Lemmas.SkeinStructure.LoopExpansion.InverseWheeling

/-!
# The logarithm is connected

The logarithm of a group-like series of chord diagrams is primitive, so its preimage under the
symmetrization consists of connected open diagrams, and inverse wheeling keeps it connected.

## Main results

* `SkeinStructure.LoopExpansion.component_openLogIntegral_mem_connectedSpan`: every term of
  `log Z` is a combination of connected diagrams.
-/

open scoped Manifold TensorProduct

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace

open ChordDiagram.Space.Completed in
/-- The preimage under the symmetrization of the logarithm, for the connected sum, of a
group-like series is a series of connected open diagrams. -/
theorem component_symmetrizationInverse_log_mem_connectedSpan
    {G : ChordDiagram.Space.Completed ℂ 1} (h0 : (G 0 : ChordDiagram.Space ℂ 1) = 1)
    (hG : IsComulSquare G) (d : ℕ) :
    GradedCompletion.component _ d (Kontsevich.symmetrizationInverse
        (GradedCompletion.log (ofCompletedChordSpace ℂ G))) ∈
      OpenSpace.connectedSpan ℂ d := by
  let f : ChordDiagram.Space ℂ 1 →ₐ[ℂ] ClosedSpace ℂ :=
    AlgHom.ofLinearMap (ofChordSpace ℂ) (ofChordSpace_one ℂ) fun x y => ofChordSpace_mul ℂ x y
  have hf : ∀ d, ∀ a ∈ ChordDiagram.Space.degree ℂ 1 d,
      f a ∈ degreePart ℂ (fun _ : Unit => SiteKind.circle) d :=
    fun d a ha => ofChordSpace_mem_degreePart ℂ d a ha
  set g := equivGradedCompletion (R := ℂ) G with hg
  have hofC : ofCompletedChordSpace ℂ G = GradedCompletion.map f hf g :=
    GradedCompletion.ext fun d => by
      rw [component_ofCompletedChordSpace, GradedCompletion.component_map,
        component_equivGradedCompletion]
      rfl
  set P : ChordDiagram.Space ℂ 1 := GradedCompletion.component _ d (GradedCompletion.log g)
  have hP : ChordDiagram.comul ℂ 1 P = P ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] P := by
    let top := fun _ : ℕ => (⊤ : Submodule ℂ (ChordDiagram.Space ℂ 1 ⊗[ℂ] ChordDiagram.Space ℂ 1))
    let M := fun (φ : ChordDiagram.Space ℂ 1 →ₐ[ℂ]
        ChordDiagram.Space ℂ 1 ⊗[ℂ] ChordDiagram.Space ℂ 1) =>
      GradedCompletion.map (𝒜 := ChordDiagram.Space.degree ℂ 1) (ℬ := top) φ
        fun _ _ _ => Submodule.mem_top
    have hsq : M comulHom g = M Algebra.TensorProduct.includeLeft g *
        M Algebra.TensorProduct.includeRight g := (isComulSquare_iff_mapSeries G).mp hG
    have h1 : ∀ φ, GradedCompletion.component top 0 (M φ g) = 1 := fun φ => by
      rw [GradedCompletion.component_map, component_equivGradedCompletion, h0, map_one]
    have hc : Commute (M Algebra.TensorProduct.includeLeft g)
        (M Algebra.TensorProduct.includeRight g) := by
      refine GradedCompletion.ext fun d => ?_
      rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
        ← Finset.Nat.sum_antidiagonal_swap]
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    have h2 := congrArg (GradedCompletion.component top d) (congrArg GradedCompletion.log hsq)
    rw [GradedCompletion.log_mul (h1 _) (h1 _) hc, map_add] at h2
    simp only [M, ← GradedCompletion.map_log, GradedCompletion.component_map] at h2
    simpa [P, comulHom, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply] using h2
  set x := GradedCompletion.component _ d (Kontsevich.symmetrizationInverse
    (GradedCompletion.log (ofCompletedChordSpace ℂ G))) with hx
  let χ := symmetrizationAt ℂ () (fun _ : Unit => SiteKind.asterisk)
    (fun _ : Unit => SiteKind.circle)
    (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
  have hχ : χ x = ofChordSpace ℂ P := by
    have h : completedSymmetrization ℂ (Kontsevich.symmetrizationInverse
        (GradedCompletion.log (ofCompletedChordSpace ℂ G))) =
        GradedCompletion.log (ofCompletedChordSpace ℂ G) :=
      (LinearEquiv.ofBijective (completedSymmetrization ℂ)
        (completedSymmetrization_bijective ℂ)).apply_symm_apply _
    replace h := congrArg (GradedCompletion.component _ d) h
    rw [completedSymmetrization, GradedCompletion.component_mapL] at h
    refine h.trans ?_
    rw [hofC, ← GradedCompletion.map_log, GradedCompletion.component_map]
    rfl
  have hbij : Function.Bijective χ := symmetrizationAt_bijective_of_circle ⟨Or.inl rfl, rfl⟩ _
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
  let e : OpenSpace ℂ ≃ₗ[ℂ] ClosedSpace ℂ := LinearEquiv.ofBijective χ hbij
  let β : ClosedSpace ℂ →ₗ[ℂ] ClosedSpace ℂ →ₗ[ℂ] OpenSpace ℂ :=
    (union ℂ (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl)).compl₁₂
      e.symm.toLinearMap e.symm.toLinearMap
  have hβ : β.compl₁₂ χ χ = union ℂ (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) :=
    LinearMap.ext₂ fun a b => congrArg₂ (· * ·) (e.symm_apply_apply a) (e.symm_apply_apply b)
  have hno : ∀ t : Unit, (fun _ : Unit => SiteKind.asterisk) t ≠ SiteKind.circledAsterisk :=
    fun _ h => nomatch h
  have h := splitMap_symmetrizationAt_of_placed (M := OpenSpace ℂ)
    (κ := fun _ : Unit => SiteKind.asterisk) ()
    (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) hno
    circle_ne_circledAsterisk β x
  rw [hβ, hχ, splitMap_ofChordSpace, hP] at h
  simp only [map_add, TensorProduct.map_tmul, TensorProduct.lift.tmul, ← hχ, ofChordSpace_one] at h
  have hκ : ∀ t : Unit, t ≠ () → SiteKind.circle = SiteKind.asterisk :=
    fun t ht => absurd (Subsingleton.elim t ()) ht
  have he1 : e.symm 1 = 1 := e.symm_apply_eq.mpr
    (symmetrizationAt_of_of_numLegs_le_two ℂ ⟨Or.inl rfl, rfl⟩ hκ (TangleDiagram.empty Unit)
      (Nat.zero_le 2)).symm
  refine OpenSpace.mem_connectedSpan_of_doubling (GradedCompletion.component_mem d _) ?_
  refine h.symm.trans ?_
  change e.symm (e x) * e.symm 1 + e.symm 1 * e.symm (e x) = _
  rw [e.symm_apply_apply, he1, mul_one, one_mul, two_smul]

/-- The inverse of the wheeling map keeps series of connected diagrams. -/
theorem component_wheelingEquiv_symm_mem_connectedSpan {k : Type*} [Field k] [CharZero k] {d : ℕ}
    {y : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hy : GradedCompletion.component _ d y ∈ OpenSpace.connectedSpan k d) :
    GradedCompletion.component _ d ((wheelingEquiv k).symm y) ∈ OpenSpace.connectedSpan k d := by
  obtain ⟨Ω', hb, N, e⟩ := exists_component_wheelingEquiv_symm_eq d y
  rw [e, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j _ => diffOp_mem_connectedSpan (hb j) hy

open Kontsevich in
/-- Every term of the logarithm of the integral of a Morse knot is a combination of connected
open diagrams. -/
theorem component_openLogIntegral_mem_connectedSpan
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse)
    (d : ℕ) :
    GradedCompletion.component _ d (openLogIntegral K) ∈ OpenSpace.connectedSpan ℂ d := by
  obtain ⟨h0, hG⟩ := isComulSquare_finalFramedIntegral_mul_inverse hK
  rw [openLogIntegral_eq_wheelingEquiv_symm _ hK]
  exact component_wheelingEquiv_symm_mem_connectedSpan
    (component_symmetrizationInverse_log_mem_connectedSpan h0 hG d)

end SkeinStructure.LoopExpansion

end
