import Canon.Lemmas.Topology.Pseudogroup.Leaves
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Sets.Opens

/-!
# The foliation of the punctured plane through the square root

* `Topology.Pseudogroup.rootFoliation`: the charts are the branches of the square root, so that
  its leaves are the images of horizontal lines under squaring.
-/

namespace Topology.Pseudogroup

open scoped _root_.Topology
open Set Filter

/-- The coordinate of the line of dimension one. -/
noncomputable def coordOne : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm

theorem coordOne_apply_zero (y : EuclideanSpace ℝ (Fin 1)) : coordOne (y 0) = y := by
  ext i
  fin_cases i
  rfl

/-- The punctured plane. -/
def puncturedComplexPlane : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

theorem nonempty_puncturedComplexPlane : Nonempty puncturedComplexPlane := ⟨⟨1, one_ne_zero⟩⟩

/-- The square, from the punctured plane to itself. -/
noncomputable def planeSquare (z : puncturedComplexPlane) : puncturedComplexPlane :=
  ⟨(z : ℂ) ^ 2, pow_ne_zero 2 z.2⟩

/-- The plane as the model of a foliation by lines. -/
noncomputable def rootModel : ℂ ≃ₜ EuclideanSpace ℝ (Fin (2 - 1)) × EuclideanSpace ℝ (Fin 1) :=
  Complex.equivRealProdCLM.toHomeomorph.trans
    (coordOne.toHomeomorph.prodCongr coordOne.toHomeomorph)

theorem rootModel_snd (z : ℂ) : (rootModel z).2 0 = z.im := rfl

/-- A branch of the square root as a chart of the punctured plane. -/
noncomputable def rootChart (e : OpenPartialHomeomorph ℂ ℂ) :
    OpenPartialHomeomorph puncturedComplexPlane
      (EuclideanSpace ℝ (Fin (2 - 1)) × EuclideanSpace ℝ (Fin 1)) :=
  (e.symm.subtypeRestr (s := puncturedComplexPlane) nonempty_puncturedComplexPlane).trans
    rootModel.toOpenPartialHomeomorph

theorem mem_source_rootChart {e : OpenPartialHomeomorph ℂ ℂ} {w : puncturedComplexPlane} :
    w ∈ (rootChart e).source ↔ (w : ℂ) ∈ e.target := by
  simp [rootChart]

/-- Around every point there is a branch. -/
theorem exists_branch {v : ℂ} (hv : v ≠ 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, v ∈ e.source ∧ ∀ z, e z = z ^ 2 := by
  have h := (hasStrictDerivAt_pow 2 v).hasStrictFDerivAt_equiv
    (show ((2 : ℕ) : ℂ) * v ^ (2 - 1) ≠ 0 by simpa using hv)
  exact ⟨_, h.mem_toOpenPartialHomeomorph_source,
    fun z => congrFun h.toOpenPartialHomeomorph_coe z⟩

/-- The atlas of the punctured plane by the branches of the square root. -/
noncomputable def rootAtlas :
    (horizontal (EuclideanSpace ℝ (Fin (2 - 1))) (EuclideanSpace ℝ (Fin 1))).Atlas
      puncturedComplexPlane :=
  ⟨{φ | ∃ e : OpenPartialHomeomorph ℂ ℂ, (∀ z, e z = z ^ 2) ∧ φ = rootChart e}, fun w => by
    obtain ⟨v, hv⟩ : ∃ v : ℂ, v ^ 2 = (w : ℂ) := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
    have hv0 : v ≠ 0 := fun h => w.2 (by simp [← hv, h])
    obtain ⟨e, hve, he⟩ := exists_branch hv0
    exact ⟨_, ⟨e, he, rfl⟩, mem_source_rootChart.2 (hv ▸ he v ▸ e.map_source hve)⟩, by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ p hp
    set T := (rootChart e).symm.trans (rootChart e') with hT
    have hTsq : ∀ q ∈ T.source,
        rootModel.symm (T q) = rootModel.symm q ∨ rootModel.symm (T q) = - rootModel.symm q := by
      intro q hq
      have h1 : q ∈ (rootChart e).target := hq.1
      have h2 := (rootChart e).map_target h1
      set w := (rootChart e).symm q with hw
      have h3 : (w : ℂ) ∈ e'.target := mem_source_rootChart.1 hq.2
      have h4 : rootModel.symm q = e.symm (w : ℂ) := by
        rw [← (rootChart e).right_inv h1, ← hw]
        exact rootModel.symm_apply_apply _
      have h5 : rootModel.symm (T q) = e'.symm (w : ℂ) := rootModel.symm_apply_apply _
      rw [h4, h5]
      refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
      rw [← he', ← he, e'.right_inv h3, e.right_inv (mem_source_rootChart.1 h2)]
    have hz0 : rootModel.symm p ≠ 0 := fun h => by
      have h1 := (rootChart e).map_target hp.1
      have h4 : rootModel.symm p = e.symm (((rootChart e).symm p : puncturedComplexPlane) : ℂ) := by
        conv_lhs => rw [← (rootChart e).right_inv hp.1]
        exact rootModel.symm_apply_apply _
      refine ((rootChart e).symm p).2 ?_
      show (((rootChart e).symm p : puncturedComplexPlane) : ℂ) = 0
      rw [← e.right_inv (mem_source_rootChart.1 h1), he, ← h4, h]
      simp
    have hcont := (rootModel.symm.continuous.continuousAt.comp (T.continuousAt hp))
    rcases hTsq p hp with h | h
    · refine ⟨OpenPartialHomeomorph.refl _, mem_univ _, mem_univ _, ?_⟩
      have hne : ∀ᶠ q in 𝓝 p, rootModel.symm (T q) ≠ - rootModel.symm q :=
        (hcont.ne_iff_eventually_ne rootModel.symm.continuous.continuousAt.neg).1
          (by simp only [Function.comp_apply, Pi.neg_apply, h]
              exact fun h' => hz0 (self_eq_neg.1 h'))
      filter_upwards [hne, T.open_source.mem_nhds hp] with q hq hq'
      exact congrArg Prod.snd (rootModel.symm.injective ((hTsq q hq').resolve_right hq))
    · refine ⟨(Homeomorph.neg (EuclideanSpace ℝ (Fin 1))).toOpenPartialHomeomorph,
        mem_univ _, mem_univ _, ?_⟩
      have hne : ∀ᶠ q in 𝓝 p, rootModel.symm (T q) ≠ rootModel.symm q :=
        (hcont.ne_iff_eventually_ne rootModel.symm.continuous.continuousAt).1
          (by simp only [Function.comp_apply, h]; exact fun h' => hz0 (neg_eq_self.1 h'))
      filter_upwards [hne, T.open_source.mem_nhds hp] with q hq hq'
      have h' := congrArg Complex.im ((hTsq q hq').resolve_left hq)
      rw [Complex.neg_im] at h'
      show (T q).2 = - q.2
      rw [← rootModel_snd, rootModel.apply_symm_apply, ← rootModel_snd,
        rootModel.apply_symm_apply] at h'
      rw [← coordOne_apply_zero (T q).2, ← coordOne_apply_zero q.2, h', map_neg]⟩

/-- The foliation of the punctured plane whose pull-back by the square is the foliation by
horizontal lines. -/
noncomputable def rootFoliation : CodimensionFoliation 2 1 puncturedComplexPlane :=
  rootAtlas.toManifold

end Topology.Pseudogroup
