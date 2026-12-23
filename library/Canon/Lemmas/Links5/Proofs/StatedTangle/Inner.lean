/-
Tangles of bands and tangles of framed curves along families of germs.
-/
import Canon.Bridge.Proofs.Skein.Marked.HeightCurves
import Canon.Lemmas.Links5.Proofs.StatedTangle.Push
import Canon.Lemmas.Links5.Proofs.StatedTangle.Reframe
import Canon.Lemmas.Skein.Wall.EndHeight
import Canon.Lemmas.Skein.Wall.FamilyTrans
import Canon.Lemmas.Skein.Wall.ThinIsotopic
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Families of germs and tangles of framed curves

The heights of a tangle of bands are arbitrary and its arcs may be tangent to the boundary at their
ends.  Every germ of a tangle can be moved to one with inner cores, and the tangles of the cores of
two such germs are isotopic when the germs are joined by any family of germs.

## Main results

* `Links5.AreJoined`: germs joined by a family of germs.
* `Links5.exists_isInner`: a germ is joined to one with inner cores.
* `Links5.AreJoined.isIsotopic_coreTangle`: the tangles of the cores of joined germs.
-/

noncomputable section

open Set Function Skein Skein.MarkedBridge
open Canon.Skein (arcVelocity endTime thickeningModel)
open scoped Manifold ContDiff Topology

namespace Links5

/-! ### The heights squeezed into `(0, 1)` -/

/-- The functions of the height on the way from the identity to the sigmoid function. -/
def squeeze (v z : ℝ) : ℝ := (1 - v) * z + v * Real.sigmoid z

theorem contDiff_squeeze : ContDiff ℝ ∞ fun p : ℝ × ℝ => squeeze p.1 p.2 := by
  have h : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  exact ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
    (contDiff_fst.mul (h.comp contDiff_snd))

@[simp] theorem squeeze_zero : squeeze 0 = id := funext fun z => by simp [squeeze]

theorem squeeze_one_mem (z : ℝ) : squeeze 1 z ∈ Ioo (0 : ℝ) 1 := by
  simpa [squeeze] using ⟨Real.sigmoid_pos z, Real.sigmoid_lt_one z⟩

theorem squeeze_mem {v z : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    squeeze v z ∈ Ioo (0 : ℝ) 1 :=
  (convex_Ioo (0 : ℝ) 1) hz ⟨Real.sigmoid_pos z, Real.sigmoid_lt_one z⟩ (sub_nonneg.2 hv.2) hv.1
    (by ring)

theorem deriv_squeeze_pos {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (z : ℝ) : 0 < deriv (squeeze v) z := by
  have h : HasDerivAt (squeeze v) ((1 - v) * 1 + v * (Real.sigmoid z * (1 - Real.sigmoid z))) z :=
    ((hasDerivAt_id z).const_mul _).add ((Real.hasDerivAt_sigmoid z).const_mul _)
  rw [h.deriv]
  have h1 : 0 < Real.sigmoid z * (1 - Real.sigmoid z) :=
    mul_pos (Real.sigmoid_pos z) (sub_pos.2 (Real.sigmoid_lt_one z))
  rcases hv.1.lt_or_eq with h0 | rfl
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hv.2) zero_le_one) (mul_pos h0 h1)
  · simp

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}

/-- A family of germs with squeezed heights. -/
theorem isTangleGermFamily_squeeze (h : KRel.IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C A)
    {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hl' : MapsTo l (Icc 0 1) (Icc 0 1)) :
    KRel.IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F)
      (fun u i q => Prod.map id (squeeze (l u)) (C u i q))
      fun u j q => Prod.map id (squeeze (l u)) (A u j q) := by
  have hS : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
      fun q : ℝ × F × ℝ => Prod.map id (squeeze (l q.1)) q.2 :=
    (contMDiff_fst.comp contMDiff_snd).prodMk (contDiff_squeeze.contMDiff.comp
      ((hl.contMDiff.comp contMDiff_fst).prodMk_space (contMDiff_snd.comp contMDiff_snd)))
  refine ⟨fun i => hS.comp (contDiff_fst.contMDiff.prodMk (h.contMDiff i)), fun j =>
    hS.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk (h.contMDiffOn j)),
    fun u hu => ?_⟩
  have hφ : ContMDiff thickeningModel 𝓘(ℝ) ∞ fun q : F × ℝ => squeeze (l u) q.2 :=
    (contDiff_squeeze.comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp contMDiff_snd
  refine (h.isTangleGerm hu).comp_heightChange (φ := fun _ => squeeze (l u)) hφ
    (fun _ => deriv_squeeze_pos (hl' hu)) fun j j' t ht t' ht' hc e => ?_
  exact (h.isTangleGerm hu).end_height j j' t ht t' ht' hc
    ((strictMono_of_deriv_pos (deriv_squeeze_pos (hl' hu))).injective e)

/-- Squeezed heights do not change how the arcs meet the boundary. -/
theorem arcVelocity_squeeze_fst (h : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (v : ℝ)
    (j : Fin m) (b : Bool) :
    (arcVelocity (fun t => Prod.map id (squeeze v) (a j (t, 0))) (endTime b)).1 =
      (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 := by
  have hb := Canon.Skein.endTime_mem b
  have hd : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun t => a j (t, 0)) (Icc 0 1)
      (endTime b) :=
    ((h.contMDiffOn j).comp (f := fun t : ℝ => (t, (0 : ℝ)))
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
      fun t ht => ⟨ht, mem_univ _⟩).mdifferentiableOn (by simp) _ hb
  have hs : Differentiable ℝ (squeeze v) :=
    (contDiff_squeeze.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  rw [arcVelocity_heightFun hs hb hd]
  rfl

/-- Squeezed bands with inner cores have inner cores. -/
theorem IsInner.squeeze (hi : IsInner c a)
    (h : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    IsInner (fun i q => Prod.map id (squeeze v) (c i q))
      fun j q => Prod.map id (squeeze v) (a j q) :=
  ⟨fun i t => squeeze_mem hv (hi.loop_height i t),
    fun j t ht => squeeze_mem hv (hi.arc_height j t ht), fun j b => by
      rw [arcVelocity_squeeze_fst h]
      exact hi.transverse j b⟩

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The tangles of the cores at the ends of a family of germs with inner cores are isotopic. -/
theorem isIsotopic_coreTangle_of_forall {c' : Fin n → ℝ × ℝ → F × ℝ} {a' : Fin m → ℝ × ℝ → F × ℝ}
    (h : KRel.IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C A)
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, IsInner (C u) (A u))
    (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (h0 : IsInner c a)
    (hg' : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a') (h1 : IsInner c' a')
    (e0 : C 0 = c) (e0' : A 0 = a) (e1 : C 1 = c') (e1' : A 1 = a') (σ : Fin m × Bool → ℤˣ) :
    Canon.Skein.StatedTangle.IsIsotopic ⟨coreTangle hg h0, σ⟩ ⟨coreTangle hg' h1, σ⟩ := by
  subst e0 e0' e1 e1'
  refine isIsotopic_of_family (Φ := fun i p => coreFrame (C p.1 i) p.2)
    (Ψ := fun j p => coreFrame (A p.1 j) p.2) (fun i => ?_)
    (fun j => contMDiffOn_coreFrame (B := fun u => A u j) (uniqueDiffOn_Icc zero_lt_one)
      (h.contMDiffOn j))
    (fun u hu => isTangleBand_coreFrame (h.isTangleGerm hu) (hi u hu)) _ _ (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) σ
  have := contMDiffOn_coreFrame uniqueDiffOn_univ (B := fun u => C u i)
    (h.contMDiff i).contMDiffOn
  rwa [univ_prod_univ, contMDiffOn_univ] at this

/-- Squeezing the heights does not change the isotopy class of the tangle of the cores. -/
theorem isIsotopic_coreTangle_squeeze (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hi : IsInner c a) (σ : Fin m × Bool → ℤˣ) :
    Canon.Skein.StatedTangle.IsIsotopic ⟨coreTangle hg hi, σ⟩
      ⟨coreTangle ((isTangleGermFamily_squeeze hg.isTangleGermFamily_const (l := fun _ => 1)
        contDiff_const fun _ _ => ⟨zero_le_one, le_rfl⟩).isTangleGerm ⟨le_rfl, zero_le_one⟩)
        (hi.squeeze hg ⟨zero_le_one, le_rfl⟩), σ⟩ :=
  isIsotopic_coreTangle_of_forall
    (isTangleGermFamily_squeeze hg.isTangleGermFamily_const contDiff_id (mapsTo_id _))
    (fun _ hu => hi.squeeze hg hu) _ _ _ _ (funext₂ fun i q => by simp) (funext₂ fun j q => by simp)
    rfl rfl σ

/-! ### Joined germs -/

/-- The germs of tangles `c`, `a` and `c'`, `a'` are joined by a smooth family of germs of
tangles. -/
def AreJoined (c c' : Fin n → ℝ × ℝ → F × ℝ) (a a' : Fin m → ℝ × ℝ → F × ℝ) : Prop :=
  ∃ (C : ℝ → Fin n → ℝ × ℝ → F × ℝ) (A : ℝ → Fin m → ℝ × ℝ → F × ℝ),
    KRel.IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C A ∧ C 0 = c ∧ A 0 = a ∧ C 1 = c' ∧ A 1 = a'

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem _root_.Skein.KRel.IsTangleGermFamily.areJoined
    (h : KRel.IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C A) :
    AreJoined (C 0) (C 1) (A 0) (A 1) :=
  ⟨C, A, h, rfl, rfl, rfl, rfl⟩

variable {c' c'' : Fin n → ℝ × ℝ → F × ℝ} {a' a'' : Fin m → ℝ × ℝ → F × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem AreJoined.symm (h : AreJoined c c' a a') : AreJoined c' c a' a := by
  obtain ⟨C, A, h, rfl, rfl, rfl, rfl⟩ := h
  have := (h.comp (τ := fun u => 1 - u) (by fun_prop)
    fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩).areJoined
  simpa using this

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem AreJoined.trans (h : AreJoined c c' a a') (h' : AreJoined c' c'' a' a'') :
    AreJoined c c'' a a'' := by
  obtain ⟨C, A, h, rfl, rfl, hC, hA⟩ := h
  obtain ⟨C', A', h', hC', hA', rfl, rfl⟩ := h'
  obtain ⟨C'', A'', h'', e0, e0', e1, e1', -⟩ :=
    h.trans h' (hC.trans hC'.symm) (hA.trans hA'.symm)
  exact ⟨C'', A'', h'', e0, e0', e1, e1'⟩

variable [T2Space F]

/-- **Families of germs and tangles of framed curves.**  Two germs of tangles with inner cores which
are joined by a family of germs, the cores of which need not be inner, have isotopic tangles of
cores. -/
theorem AreJoined.isIsotopic_coreTangle (h : AreJoined c c' a a')
    (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (h0 : IsInner c a)
    (hg' : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a') (h1 : IsInner c' a')
    (σ : Fin m × Bool → ℤˣ) :
    Canon.Skein.StatedTangle.IsIsotopic ⟨coreTangle hg h0, σ⟩ ⟨coreTangle hg' h1, σ⟩ := by
  obtain ⟨C, A, h, rfl, rfl, rfl, rfl⟩ := h
  refine (isIsotopic_coreTangle_squeeze _ h0 σ).trans _ _ _ (.trans _ _ _ ?_
    (isIsotopic_coreTangle_squeeze _ h1 σ).symm)
  have hs := isTangleGermFamily_squeeze h (l := fun _ => 1) contDiff_const
    fun _ _ => ⟨zero_le_one, le_rfl⟩
  obtain ⟨A', hA', hz, he, ht⟩ := exists_push hs (r := fun u => u * (1 - u)) (by fun_prop)
  refine isIsotopic_coreTangle_of_forall hA' (fun u hu => ⟨fun i t => squeeze_one_mem _,
    fun j t _ => ?_, fun j b => ?_⟩) _ _ _ _ rfl (he 0 (by simp)) rfl (he 1 (by simp)) σ
  · rw [hz]
    exact squeeze_one_mem _
  · by_cases hr : u * (1 - u) = 0
    · rw [he u hr, arcVelocity_squeeze_fst (h.isTangleGerm hu)]
      rcases mul_eq_zero.1 hr with rfl | hr
      · exact h0.transverse j b
      · obtain rfl : u = 1 := by linarith
        exact h1.transverse j b
    · exact ht u hu hr j b

/-- Every germ of a tangle is joined to one with inner cores. -/
theorem exists_isInner (hg : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) :
    ∃ c' a', KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a' ∧ AreJoined c c' a a' ∧
      IsInner c' a' := by
  have hs := isTangleGermFamily_squeeze hg.isTangleGermFamily_const contDiff_id (mapsTo_id _)
  obtain ⟨A', hA', hz, he, ht⟩ := exists_push hs (r := id) contDiff_id
  refine ⟨_, A' 1, hA'.isTangleGerm ⟨zero_le_one, le_rfl⟩, ⟨_, A', hA', funext₂ fun i q => by simp,
    (he 0 rfl).trans (funext₂ fun j q => by simp), rfl, rfl⟩, fun i t => squeeze_one_mem _,
    fun j t _ => ?_, ht 1 ⟨zero_le_one, le_rfl⟩ one_ne_zero⟩
  rw [hz]
  exact squeeze_one_mem _

end Links5
