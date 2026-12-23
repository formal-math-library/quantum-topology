/-
The planes over the annuli and the tori of a sutured manifold.
-/
import Canon.Lemmas.EulerStructure.ToralBoundary
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.CodeTransport
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.Sutured.Proofs.TraceClass.PositivePlane
import Canon.Lemmas.Sutured.SideSurface

/-!
# The planes over the annuli and the tori

The collar of an annulus of a sutured manifold, and a parametrisation of a torus of it by two
angles, are covered by positive planes.

## Main results

* `Sutured.TraceClass.isPositivePlane_collar`: the plane over an annulus.
* `Sutured.TraceClass.exists_embedding_torus`: the plane over a torus.
-/

open Set Function Filter Topology FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured.TraceClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- The plane over an annulus. -/
theorem isPositivePlane_collar (i : Fin γ.numAnnuli) :
    IsPositivePlane o fun z : ℂ => γ.collar i (Circle.exp z.re, z.im) := by
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ fun z : ℂ => γ.collar i (Circle.exp z.re, z.im) :=
    (γ.collar i).contMDiff.comp ((contMDiff_circleExp.comp Complex.reCLM.contDiff.contMDiff).prodMk
      Complex.imCLM.contDiff.contMDiff)
  refine ⟨hs, fun z => γ.collar_subset i (mem_range_self _), fun z ν hν => ?_⟩
  have h := γ.positive i (Circle.exp z.re) z.im ν hν
  have h1 := mfderiv_line ((hs z).mdifferentiableAt (by simp)) (v := (1 : ℂ)) (s := 0)
    (L := fun s : ℝ => γ.collar i (Circle.exp z.re * Circle.exp s, z.im))
    fun t => by simp [Circle.exp_add]
  have h2 := mfderiv_line ((hs z).mdifferentiableAt (by simp)) (v := Complex.I) (s := z.im)
    (L := fun s : ℝ => γ.collar i (Circle.exp z.re, s)) fun t => by simp
  exact (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => IsPositiveFrame o
    (γ.collar i (Circle.exp z.re, z.im)) ![(ν : EuclideanSpace ℝ (Fin 3)), a, b]) h1 h2).mp h

omit [CompactSpace M] [T2Space M] in
/-- A plane that is positive up to a reflection. -/
theorem isPositivePlane_of_forall {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ g)
    (hb : ∀ u, g u ∈ (𝓡∂ 3).boundary M) {ε : ℝ}
    (h : ∀ u ν, Manifold.IsOutwardPointing (𝓡∂ 3) (g u) ν → IsPositiveFrame o (g u)
      ![ν, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((ε, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g u ((0, 1) : ℝ × ℝ)]) :
    IsPositivePlane o fun z : ℂ => g (ε * z.re, z.im) := by
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ fun z : ℂ => g (ε * z.re, z.im) :=
    hg.comp ((contDiff_const.mul Complex.reCLM.contDiff).prodMk Complex.imCLM.contDiff).contMDiff
  refine ⟨hs, fun z => hb _, fun z ν hν => ?_⟩
  have key : ∀ (w : ℂ) (v : ℝ × ℝ), (ε * w.re, w.im) = v →
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) g (ε * z.re, z.im) v : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (fun z : ℂ => g (ε * z.re, z.im)) z w := by
    rintro w v rfl
    have h1 := mfderiv_line ((hs z).mdifferentiableAt (by simp)) (v := w) (s := 0)
      (L := fun s : ℝ => g (ε * (z + s • w).re, (z + s • w).im)) fun t => by simp
    have h2 := mfderiv_line ((hg (ε * z.re, z.im)).mdifferentiableAt (by simp))
      (v := (ε * w.re, w.im)) (s := 0)
      (L := fun s : ℝ => g (ε * (z + s • w).re, (z + s • w).im)) fun t => by
        simp only [zero_add, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        congr 1
        ext <;> simp; ring
    exact h2.symm.trans h1
  exact (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => IsPositiveFrame o
    (g (ε * z.re, z.im)) ![(ν : EuclideanSpace ℝ (Fin 3)), a, b]) (key 1 (ε, 0) (by simp))
      (key Complex.I (0, 1) (by simp))).mp (h _ ν hν)

/-- **The plane over a torus.**  A component of the tori of a sutured manifold is embedded by the
torus of two angles, with positive frames. -/
theorem exists_embedding_torus {y : M} (hy : y ∈ γ.tori) :
    ∃ e : AngleTorus → M, IsEmbedding e ∧ range e = connectedComponentIn γ.tori y ∧
      IsPositivePlane o (e ∘ AngleTorus.proj) := by
  obtain ⟨f⟩ := γ.tori_torus y hy
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := Manifold.BoundaryChart.isManifold_boundary 3 M
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M)
  have hyb : γ.tori ⊆ (𝓡∂ 3).boundary M := fun x hx => by
    rw [γ.boundary_eq]
    exact .inl (.inr hx)
  let U : Set ((𝓡∂ 3).boundary M) := Subtype.val ⁻¹' γ.tori
  have hU : IsOpen U := by
    have h : Uᶜ = Subtype.val ⁻¹' (γ.rPlus ∪ γ.rMinus ∪ γ.annuli) := by
      ext x
      refine ⟨fun hx => ?_, fun hx hT => ?_⟩
      · by_cases ha : (x : M) ∈ γ.annuli
        · exact .inr ha
        · exact .inl (γ.mem_or_mem_of_mem_boundary x.2 ha hx)
      · rcases hx with hx | hx
        · exact γ.disjoint_tori.ne_of_mem hT hx rfl
        · obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 hx
          exact (γ.disjoint_tori_collar i).ne_of_mem hT (mem_range_self q) hq.symm
    rw [← isClosed_compl_iff, h]
    exact ((γ.isClosed_rPlus.union γ.isClosed_rMinus).union γ.isClosed_annuli).preimage
      continuous_subtype_val
  let C : TopologicalSpace.Opens ((𝓡∂ 3).boundary M) :=
    ⟨connectedComponentIn U ⟨y, hyb hy⟩, hU.connectedComponentIn⟩
  have hC : Subtype.val '' (C : Set ((𝓡∂ 3).boundary M)) = connectedComponentIn γ.tori y := by
    refine (FloerTheory.BorderedUniqueness.image_connectedComponentIn_embedding
      IsEmbedding.subtypeVal U ⟨y, hyb hy⟩).trans ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hyb]
  obtain ⟨e⟩ := Published3.Links.nonempty_diffeomorph_torus (F := C)
    ((IsEmbedding.subtypeVal.homeomorphImage (C : Set ((𝓡∂ 3).boundary M))).trans
      ((Homeomorph.setCongr hC).trans f))
  have hi : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : (𝓡∂ 3).boundary M → M) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := 3) cs hcs
  have hd : ∀ z, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞
      (fun z => (e z : (𝓡∂ 3).boundary M)) z := fun z =>
    (e.isLocalDiffeomorph z).comp (K := 𝓡 2) (P := (𝓡∂ 3).boundary M)
      (Manifold.isLocalDiffeomorph_subtype_val C (e z))
  let E : Circle × Circle → M := fun z => ((e z : (𝓡∂ 3).boundary M) : M)
  have hEs : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡∂ 3) ∞ E := hi.comp fun z => (hd z).contMDiffAt
  have hEe : IsEmbedding E :=
    IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding)
  have hEr : range E = connectedComponentIn γ.tori y := by
    refine (range_comp Subtype.val fun z => (e z : (𝓡∂ 3).boundary M)).trans (.trans ?_ hC)
    exact congrArg _ ((e.surjective.range_comp Subtype.val).trans Subtype.range_coe)
  have hEi : ∀ z, Injective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡∂ 3) E z) := fun z => by
    have h := mfderiv_comp z ((hi (e z)).mdifferentiableAt (by simp))
      ((hd z).mdifferentiableAt (by simp))
    change Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡∂ 3)
      (Subtype.val ∘ fun z => (e z : (𝓡∂ 3).boundary M)) z)
    rw [h]
    intro v w hvw
    have h' := Manifold.BoundaryChart.mfderiv_subtypeVal (n := 3) cs hcs (e z)
    exact ((hd z).mfderivToContinuousLinearEquiv (by simp)).injective
      (Function.LeftInverse.injective Manifold.BoundaryChartChange.dropZero_insertZero
        ((h' _).symm.trans (hvw.trans (h' _))))
  have hexp : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞
      fun u : ℝ × ℝ => (Circle.exp u.1, Circle.exp u.2) :=
    (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
      (contMDiff_circleExp.comp contDiff_snd.contMDiff)
  have hgs := hEs.comp hexp
  have hgb : ∀ u : ℝ × ℝ, E (Circle.exp u.1, Circle.exp u.2) ∈ (𝓡∂ 3).boundary M := fun u =>
    ((e (Circle.exp u.1, Circle.exp u.2) : (𝓡∂ 3).boundary M)).2
  have hgi : ∀ u, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3)
      (E ∘ fun u : ℝ × ℝ => (Circle.exp u.1, Circle.exp u.2)) u) := fun u => by
    have hE (t : ℝ) := ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (x := t)
      (by simp)).hasMFDerivAt
    have h1 := (hE u.1).comp u (hasFDerivAt_fst (𝕜 := ℝ) (p := u)).hasMFDerivAt
    have h2 := (hE u.2).comp u (hasFDerivAt_snd (𝕜 := ℝ) (p := u)).hasMFDerivAt
    have h3 := ((hEs _).mdifferentiableAt (by simp)).hasMFDerivAt.comp u (h1.prodMk h2)
    have hinj : ∀ t : ℝ, Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := fun t =>
      Manifold.injective_of_ne_zero_of_finrank_eq_one (V := ℝ) (W := EuclideanSpace ℝ (Fin 1))
        (by simp) (Manifold.mfderiv_circleExp_ne_zero t)
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3)
      (E ∘ fun u : ℝ × ℝ => (Circle.exp u.1, Circle.exp u.2)) u = _ := h3.mfderiv
    rw [h4]
    exact (hEi _).comp fun v w hvw => Prod.ext (hinj _ (congrArg Prod.fst hvw))
      (hinj _ (congrArg Prod.snd hvw))
  rcases forall_isPositiveFrame_or_reversed o hgs hgb hgi with h | h
  · refine ⟨E, hEe, hEr, ?_⟩
    have := isPositivePlane_of_forall hgs hgb h
    simp only [comp_apply, one_mul] at this
    exact this
  · refine ⟨E ∘ Prod.map Inv.inv id, hEe.comp ?_, ?_, ?_⟩
    · exact ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)).isEmbedding
    · rw [← hEr]
      exact ((Homeomorph.inv Circle).prodCongr (Homeomorph.refl Circle)).surjective.range_comp E
    · have := isPositivePlane_of_forall hgs hgb h
      simp only [comp_apply, neg_one_mul, Circle.exp_neg] at this
      exact this

end Sutured.TraceClass
