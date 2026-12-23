import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FramedEmbedding
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Smooth local inverses of framed embeddings of discs

Near each of its points the image of a framed embedding of a disc is the whole manifold, and the
embedding has there an inverse which extends smoothly to the ambient space.

## Main results

* `Canon.FramedEmbeddingFamily.exists_localInverse`
-/

open Set Metric Canon.Bordism
open scoped unitInterval Topology

namespace Canon.FramedEmbeddingFamily

variable {n k l : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E}

/-- The derivative of a disc on a vector, in the framing of the manifold. -/
theorem fibreDeriv_apply (j : FramedEmbeddingFamily M k l) (i : Fin k) (x : Disc n)
    (s : TopologicalSimplex l) (v : EuclideanSpace ℝ (Fin n)) :
    fibreDeriv (discExtend fun x s ↦ (j.toFun i x s : E)) (x.1, s) v =
      ∑ b, Matrix.mulVec (j.homotopy (((i, x), s), 1)) v.ofLp b • M.vec (j.toFun i x s) b := by
  have hv : v = ∑ a, v a • EuclideanSpace.single a (1 : ℝ) := by
    refine PiLp.ext fun b ↦ ?_
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, j.homotopy_one, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_smul]
  exact congrArg (· • _) (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)

/-- The derivative of a disc is injective. -/
theorem injective_fibreDeriv (j : FramedEmbeddingFamily M k l) (i : Fin k) (x : Disc n)
    (s : TopologicalSimplex l) :
    Function.Injective (fibreDeriv (discExtend fun x s ↦ (j.toFun i x s : E)) (x.1, s)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  rw [fibreDeriv_apply] at hv
  have h := Fintype.linearIndependent_iff.1 (M.linearIndependent (j.toFun i x s)) _ hv
  exact WithLp.ofLp_injective 2 (Matrix.mulVec_injective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (j.det_ne_zero (((i, x), s), 1))))
      (by rw [WithLp.ofLp_zero, Matrix.mulVec_zero]; exact funext h))

/-- Near each of its points the image of a disc is all of the manifold, with an inverse of the
disc smooth on the ambient space. -/
theorem exists_localInverse (j : FramedEmbeddingFamily M k l) (i : Fin k) (x : Disc n)
    (s : TopologicalSimplex l) :
    ∃ (W : Set E) (ψ : E → EuclideanSpace ℝ (Fin n)), IsOpen W ∧ (j.toFun i x s : E) ∈ W ∧
      IsSmoothAlongFibres (fun q : E × PUnit.{1} ↦ ψ q.1) (W ×ˢ univ) ∧
      ∀ p : M.carrier, (p : E) ∈ W →
        ∃ h : ψ p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, j.toFun i ⟨ψ p, h⟩ s = p := by
  obtain ⟨Φ, L, hpΦ, hL, hfst, hs, hs', hmem⟩ :=
    M.isSubmanifold ((j.toFun i x s : E), PUnit.unit) ⟨(j.toFun i x s).2, mem_univ _⟩
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective L.subtype L.ker_subtype
  let e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := LinearEquiv.ofFinrankEq _ _
    (by rw [hL, finrank_euclideanSpace_fin])
  let π : E →L[ℝ] EuclideanSpace ℝ (Fin n) := (e.toLinearMap.comp r).toContinuousLinearMap
  have hπ : ∀ a ∈ L, π a = 0 → a = 0 := fun a ha h0 ↦ by
    have h₁ : r a = 0 := e.injective (h0.trans (map_zero e).symm)
    have h₂ : r a = ⟨a, ha⟩ := DFunLike.congr_fun hr ⟨a, ha⟩
    exact congrArg Subtype.val (h₂.symm.trans h₁)
  let u : EuclideanSpace ℝ (Fin n) × PUnit.{1} → E := fun q ↦
    discExtend (fun x s ↦ (j.toFun i x s : E)) (q.1, s)
  let B : Set (EuclideanSpace ℝ (Fin n) × PUnit.{1}) := ball 0 1 ×ˢ univ
  have hB : IsOpen B := isOpen_ball.prod isOpen_univ
  have hu : IsSmoothAlongFibres u B :=
    ((j.smooth i).pullback (g := fun _ : PUnit.{1} ↦ s) continuous_const).mono
      fun q hq ↦ (⟨hq.1, mem_univ s⟩ : (q.1, s) ∈ ball 0 1 ×ˢ univ)
  let U := B ∩ (fun q ↦ (u q, q.2)) ⁻¹' Φ.source
  have hU : IsOpen U :=
    (hu.continuousOn.prodMk continuous_snd.continuousOn).isOpen_inter_preimage hB Φ.open_source
  let g : EuclideanSpace ℝ (Fin n) × PUnit.{1} → E := fun q ↦ (Φ (u q, q.2)).1
  have hg : IsSmoothAlongFibres g U :=
    hs.comp (hu.mono inter_subset_left) hU Φ.open_source fun q hq ↦ hq.2
  have huM : ∀ q ∈ U, u q ∈ M.carrier := fun q hq ↦ by
    rw [show u q = (j.toFun i ⟨q.1, hq.1.1⟩ s : E) from dif_pos hq.1.1]
    exact Subtype.coe_prop _
  have hgL : ∀ q ∈ U, g q ∈ L := fun q hq ↦ (hmem _ hq.2).1 ⟨huM q hq, mem_univ _⟩
  let h : EuclideanSpace ℝ (Fin n) × PUnit.{1} → EuclideanSpace ℝ (Fin n) := fun q ↦ π (g q)
  have hh : IsSmoothAlongFibres h U := hg.comp_left π
  let q₀ : EuclideanSpace ℝ (Fin n) × PUnit.{1} := (x.1, PUnit.unit)
  have hu₀ : u q₀ = (j.toFun i x s : E) := discExtend_coe _ x s
  have hq₀ : q₀ ∈ U := ⟨⟨x.2, mem_univ _⟩, by show (u q₀, q₀.2) ∈ Φ.source; rw [hu₀]; exact hpΦ⟩
  have hinj : Function.Injective (fibreDeriv h q₀) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h₁ : HasFDerivAt (fun a ↦ h (a, PUnit.unit)) (π.comp (fibreDeriv g q₀)) x.1 :=
      π.hasFDerivAt.comp x.1 (hg.hasFDerivAt hq₀)
    have hv₁ : π (fibreDeriv g q₀ v) = 0 := by
      rw [show fibreDeriv h q₀ = π.comp (fibreDeriv g q₀) from h₁.fderiv] at hv
      exact hv
    have hin : fibreDeriv g q₀ v ∈ L := by
      let P : E →L[ℝ] E :=
        ContinuousLinearMap.id ℝ E - (L.subtype.comp r).toContinuousLinearMap
      have hP : ∀ a ∈ L, P a = 0 := fun a ha ↦
        sub_eq_zero.2 (congrArg Subtype.val (DFunLike.congr_fun hr ⟨a, ha⟩)).symm
      have hzero : HasFDerivAt (fun a ↦ P (g (a, PUnit.unit))) (0 : _ →L[ℝ] E) x.1 :=
        (hasFDerivAt_const (0 : E) x.1).congr_of_eventuallyEq
          (((hU.preimage (Continuous.prodMk_left PUnit.unit)).eventually_mem hq₀).mono
            fun a ha ↦ hP _ (hgL _ ha))
      have hcomp : P (fibreDeriv g q₀ v) = 0 := DFunLike.congr_fun
        ((P.hasFDerivAt.comp x.1 (hg.hasFDerivAt hq₀)).unique hzero) v
      rw [sub_eq_zero.1 (show fibreDeriv g q₀ v -
        (L.subtype.comp r) (fibreDeriv g q₀ v) = 0 from hcomp)]
      exact Subtype.coe_prop _
    have hg0 : fibreDeriv g q₀ v = 0 := hπ _ hin hv₁
    have hΦ : HasFDerivAt (fun a ↦ (Φ (a, PUnit.unit)).1)
        (fibreDeriv (fun q ↦ (Φ q).1) (u q₀, PUnit.unit)) (u q₀) :=
      hs.hasFDerivAt hq₀.2
    have hch : fibreDeriv g q₀ =
        (fibreDeriv (fun q ↦ (Φ q).1) (u q₀, PUnit.unit)).comp (fibreDeriv u q₀) :=
      (HasFDerivAt.comp (g := fun a ↦ (Φ (a, PUnit.unit)).1) (f := fun a ↦ u (a, PUnit.unit))
        x.1 hΦ (hu.hasFDerivAt hq₀.1)).fderiv
    have hΦ' : HasFDerivAt (fun a ↦ (Φ.symm (a, PUnit.unit)).1)
        (fibreDeriv (fun q ↦ (Φ.symm q).1) ((Φ (u q₀, PUnit.unit)).1, PUnit.unit))
        (Φ (u q₀, PUnit.unit)).1 :=
      hs'.hasFDerivAt (q := ((Φ (u q₀, PUnit.unit)).1, PUnit.unit)) (Φ.map_source hq₀.2)
    have hid : (fibreDeriv (fun q ↦ (Φ.symm q).1) ((Φ (u q₀, PUnit.unit)).1, PUnit.unit)).comp
        (fibreDeriv (fun q ↦ (Φ q).1) (u q₀, PUnit.unit)) = ContinuousLinearMap.id ℝ E :=
      (HasFDerivAt.comp (g := fun a ↦ (Φ.symm (a, PUnit.unit)).1)
        (f := fun a ↦ (Φ (a, PUnit.unit)).1) (u q₀) hΦ' hΦ).unique
        ((hasFDerivAt_id (u q₀)).congr_of_eventuallyEq
        (((Φ.open_source.preimage (Continuous.prodMk_left PUnit.unit)).eventually_mem hq₀.2).mono
          fun a ha ↦ congrArg Prod.fst (Φ.left_inv ha)))
    have hu0 : fibreDeriv u q₀ v = 0 := by
      refine (DFunLike.congr_fun hid (fibreDeriv u q₀ v)).symm.trans ?_
      rw [hch] at hg0
      rw [ContinuousLinearMap.comp_apply, show fibreDeriv (fun q ↦ (Φ q).1) (u q₀, PUnit.unit)
        (fibreDeriv u q₀ v) = 0 from hg0, map_zero]
    exact injective_fibreDeriv j i x s (hu0.trans (map_zero _).symm)
  let A := (LinearEquiv.ofInjectiveEndo (fibreDeriv h q₀).toLinearMap hinj).toContinuousLinearEquiv
  obtain ⟨G, hG₀, hGU, hG, hG'⟩ := hh.exists_openPartialHomeomorph hU hq₀ A
    (ContinuousLinearMap.ext fun _ ↦ rfl)
  let c : E × PUnit.{1} → EuclideanSpace ℝ (Fin n) := fun q ↦ π (Φ q).1
  let V := Φ.source ∩ (fun q ↦ (c q, q.2)) ⁻¹' G.target
  have hV : IsOpen V := ((hs.comp_left π).continuousOn.prodMk
    continuous_snd.continuousOn).isOpen_inter_preimage Φ.open_source G.open_target
  refine ⟨(fun a ↦ (a, PUnit.unit)) ⁻¹' V, fun a ↦ (G.symm (c (a, PUnit.unit), PUnit.unit)).1,
    hV.preimage (Continuous.prodMk_left _), ⟨hpΦ, ?_⟩, ?_, fun p hp ↦ ?_⟩
  · show (π (Φ _).1, PUnit.unit) ∈ G.target
    have := G.map_source hG₀
    rw [hG _ hG₀] at this
    rwa [← hu₀]
  · exact (hG'.comp ((hs.comp_left π).mono inter_subset_left) hV G.open_target
      fun q hq ↦ hq.2).mono fun q hq ↦ hq.1
  · obtain ⟨hpS, hpT⟩ := hp
    set y : EuclideanSpace ℝ (Fin n) × PUnit.{1} := G.symm (c (p.1, PUnit.unit), PUnit.unit)
    have hy := hGU (G.map_target hpT)
    have hGy : h y = c (p.1, PUnit.unit) :=
      congrArg Prod.fst ((hG _ (G.map_target hpT)).symm.trans (G.right_inv hpT))
    refine ⟨hy.1.1, Subtype.ext ?_⟩
    have hdiff : g y - (Φ (p.1, PUnit.unit)).1 = 0 :=
      hπ _ (L.sub_mem (hgL y hy) ((hmem _ hpS).1 ⟨p.2, mem_univ _⟩))
        (by rw [map_sub]; exact sub_eq_zero.2 hGy)
    have heq : Φ (u y, y.2) = Φ (p.1, PUnit.unit) :=
      Prod.ext (sub_eq_zero.1 hdiff) rfl
    refine Eq.trans ?_ (congrArg Prod.fst (Φ.injOn hy.2 hpS heq))
    exact (discExtend_coe (fun x s ↦ (j.toFun i x s : E)) ⟨y.1, hy.1.1⟩ s).symm

end Canon.FramedEmbeddingFamily
