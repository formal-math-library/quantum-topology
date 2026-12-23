/-
Co-orientations of smooth foliations of codimension one and transverse vector fields.
-/
import Canon.Lemmas.Topology.Pseudogroup.Transversal
import Canon.Lemmas.Topology.Pseudogroup.Taut
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Co-orientations and transverse vector fields

* `Topology.Pseudogroup.mem_charts_of_symm_trans_mem`: the charts of a structure contain every
  homeomorphism whose transitions with them all belong to the pseudogroup.
* `Topology.Pseudogroup.isCoorientable_iff_exists_transverse_field`: a smooth foliation of
  codimension one is co-orientable exactly when it has a smooth vector field that is nowhere
  tangent to the leaves.
-/

namespace Topology.Pseudogroup

open Set Filter Bundle
open scoped _root_.Manifold _root_.Topology ContDiff

section Charts

variable {E N M : Type*} [TopologicalSpace E] [TopologicalSpace N] [TopologicalSpace M]

/-- The identity of an open set belongs to the horizontal pseudogroup. -/
theorem mem_horizontal_of_eqOn_id {T : OpenPartialHomeomorph (E × N) (E × N)}
    (h : EqOn T id T.source) : T ∈ horizontal E N := fun z hz =>
  ⟨OpenPartialHomeomorph.refl N, mem_univ _, mem_univ _,
    Filter.eventually_of_mem (T.open_source.mem_nhds hz) fun q hq => by rw [h hq]; rfl⟩

/-- A homeomorphism between open subsets whose transition from every chart of a structure lies in
the horizontal pseudogroup is a chart of the structure. -/
theorem mem_charts_of_symm_trans_mem (F : (horizontal E N).Manifold M)
    {ψ : OpenPartialHomeomorph M (E × N)}
    (h : ∀ φ ∈ F.charts, φ.symm.trans ψ ∈ horizontal E N) : ψ ∈ F.charts := by
  obtain ⟨A, hA⟩ := Quot.exists_rep F.atlasClass
  have hAF : A.charts ⊆ F.charts := fun φ hφ => ⟨A, hA, hφ⟩
  have h' : ∀ φ ∈ A.charts, ψ.symm.trans φ ∈ horizontal E N := fun φ hφ =>
    (horizontal E N).symm _ (h φ (hAF hφ))
  have hself : ψ.symm.trans ψ ∈ horizontal E N :=
    mem_horizontal_of_eqOn_id fun z hz => ψ.right_inv hz.1
  let B : (horizontal E N).Atlas M := ⟨insert ψ A.charts,
    fun x => (A.2.1 x).imp fun φ hφ => ⟨Or.inr hφ.1, hφ.2⟩, by
      rintro φ (rfl | hφ) χ (rfl | hχ)
      · exact hself
      · exact h' χ hχ
      · exact h φ (hAF hφ)
      · exact A.2.2 φ hφ χ hχ⟩
  refine ⟨B, (Quot.sound ?_).trans hA, Or.inl rfl⟩
  intro φ hφ χ hχ
  have hsub : B.charts ∪ A.charts ⊆ B.charts := union_subset subset_rfl fun _ h => Or.inr h
  exact B.2.2 φ (hsub hφ) χ (hsub hχ)

/-- A restriction of a chart to an open set, followed by a map of the model that keeps the
horizontal slices, is a chart. -/
theorem restr_trans_mem_charts (F : (horizontal E N).Manifold M)
    {φ : OpenPartialHomeomorph M (E × N)} (hφ : φ ∈ F.charts) {U : Set M} (hU : IsOpen U)
    {T : OpenPartialHomeomorph (E × N) (E × N)} (hT : T ∈ horizontal E N) :
    (φ.restrOpen U hU).trans T ∈ F.charts := by
  refine mem_charts_of_symm_trans_mem F fun χ hχ => ?_
  have h0 : χ.symm.trans (φ.restrOpen U hU) ∈ horizontal E N := fun z hz => by
    obtain ⟨g, hg, hzg, he⟩ := F.symm_trans_mem hχ hφ z ⟨hz.1, hz.2.1⟩
    exact ⟨g, hg, hzg, he⟩
  rw [← OpenPartialHomeomorph.trans_assoc]
  exact (horizontal E N).comp T hT _ h0

end Charts

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {V H : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [ChartedSpace H M]

/-- The model of the foliations of codimension one of an `n`-manifold. -/
abbrev SlicedModel (n : ℕ) := EuclideanSpace ℝ (Fin (n - 1)) × EuclideanSpace ℝ (Fin 1)

/-- The charts of a foliation that are diffeomorphisms onto open subsets of the model. -/
def smoothCharts (I : ModelWithCorners ℝ V H) (F : CodimensionFoliation n 1 M) :
    Set (OpenPartialHomeomorph M (SlicedModel n)) :=
  {φ | φ ∈ F.charts ∧ ContMDiffOn I 𝓘(ℝ, SlicedModel n) ∞ φ φ.source ∧
    ContMDiffOn 𝓘(ℝ, SlicedModel n) I ∞ φ.symm φ.target}

section Derivatives

variable {F : CodimensionFoliation n 1 M}
  {φ ψ : OpenPartialHomeomorph M (SlicedModel n)}
  {x : M}

/-- A smooth chart is differentiable on its domain, and so is its inverse on its range. -/
theorem mdifferentiableAt_of_mem_smoothCharts (hφ : φ ∈ smoothCharts I F) (hx : x ∈ φ.source) :
    MDifferentiableAt I 𝓘(ℝ, SlicedModel n) φ x ∧ MDifferentiableAt 𝓘(ℝ,
        SlicedModel n) I φ.symm (φ x) :=
  ⟨(hφ.2.1.contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp),
    (hφ.2.2.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hx))).mdifferentiableAt (by simp)⟩

/-- The derivative of a smooth chart is inverse to that of its inverse. -/
theorem mfderiv_symm_mfderiv (hφ : φ ∈ smoothCharts I F) (hx : x ∈ φ.source)
    (v : SlicedModel n) :
    mfderiv I 𝓘(ℝ, SlicedModel n) φ x (mfderiv 𝓘(ℝ, SlicedModel n) I φ.symm (φ x) v) = v := by
  obtain ⟨h1, h2⟩ := mdifferentiableAt_of_mem_smoothCharts hφ hx
  have h1' : MDifferentiableAt I 𝓘(ℝ, SlicedModel n) φ (φ.symm (φ x)) := by rwa [φ.left_inv hx]
  have h := (mfderiv_comp (φ x) h1' h2).symm.trans ((Filter.EventuallyEq.mfderiv_eq (f := id)
    (Filter.eventually_of_mem (φ.open_target.mem_nhds (φ.map_source hx))
      fun q hq => φ.right_inv hq)).trans mfderiv_id)
  have h' := DFunLike.congr_fun h v
  rw [φ.left_inv hx] at h'
  exact h'

/-- The derivative of the inverse of a smooth chart is inverse to that of the chart. -/
theorem mfderiv_mfderiv_symm (hφ : φ ∈ smoothCharts I F) (hx : x ∈ φ.source)
    (v : TangentSpace I x) :
    mfderiv 𝓘(ℝ, SlicedModel n) I φ.symm (φ x) (mfderiv I 𝓘(ℝ, SlicedModel n) φ x v) = v := by
  obtain ⟨h1, h2⟩ := mdifferentiableAt_of_mem_smoothCharts hφ hx
  have h := (mfderiv_comp x h2 h1).symm.trans ((Filter.EventuallyEq.mfderiv_eq (f := id)
    (Filter.eventually_of_mem (φ.open_source.mem_nhds hx) fun q hq => φ.left_inv hq)).trans
      mfderiv_id)
  exact DFunLike.congr_fun h v

/-- The derivative of the transverse coordinate of a chart. -/
noncomputable def rise (I : ModelWithCorners ℝ V H)
    (φ : OpenPartialHomeomorph M (SlicedModel n))
    (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n - 1))) (EuclideanSpace ℝ (Fin 1)))).comp
    (mfderiv I 𝓘(ℝ, SlicedModel n) φ x)

/-- A vector does not rise in a smooth chart exactly when it is tangent to the plaque. -/
theorem rise_eq_zero_iff (hφ : φ ∈ smoothCharts I F) (hx : x ∈ φ.source) (v : TangentSpace I x) :
    rise I φ x v = 0 ↔ (v : V) ∈ Set.range fun u : EuclideanSpace ℝ (Fin (n - 1)) =>
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) I
        (fun u => φ.symm (u, (φ x).2)) (φ x).1 u : V) := by
  obtain ⟨h1, h2⟩ := mdifferentiableAt_of_mem_smoothCharts hφ hx
  have hplaque : ∀ u, (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) I
      (fun u => φ.symm (u, (φ x).2)) (φ x).1 u : V) =
      mfderiv 𝓘(ℝ, SlicedModel n) I φ.symm (φ x) ((u, 0) :
        SlicedModel n) := fun u => by
    have hj : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin (n - 1)) => (u, (φ x).2))
        (ContinuousLinearMap.inl ℝ _ _) (φ x).1 := hasFDerivAt_prodMk_left _ _
    have h := mfderiv_comp (φ x).1 (f := fun u => (u, (φ x).2))
      (g := φ.symm) h2 hj.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hj.fderiv] at h
    exact DFunLike.congr_fun h u
  constructor
  · intro h
    refine ⟨(mfderiv I 𝓘(ℝ, SlicedModel n) φ x v).1, (hplaque _).trans ?_⟩
    have h0 : (mfderiv I 𝓘(ℝ, SlicedModel n) φ x v).2
        = 0 := by
      rw [← coordOne_apply_zero (mfderiv I
        𝓘(ℝ, SlicedModel n) φ x v).2,
        show (mfderiv I 𝓘(ℝ, SlicedModel n)
          φ x v).2 0 = 0 from h, map_zero]
    rw [← h0, Prod.mk.eta]
    exact mfderiv_mfderiv_symm hφ hx v
  · rintro ⟨u, hu⟩
    have hv : v = mfderiv 𝓘(ℝ, SlicedModel n) I φ.symm (φ x) ((u, 0) :
        SlicedModel n) :=
      hu.symm.trans (hplaque u)
    show (mfderiv I 𝓘(ℝ, SlicedModel n) φ x v).2 0 = 0
    rw [hv, mfderiv_symm_mfderiv hφ hx]
    rfl

/-- Some vector rises with unit rate in a smooth chart. -/
theorem rise_symm_apply (hφ : φ ∈ smoothCharts I F) (hx : x ∈ φ.source) :
    rise I φ x (mfderiv 𝓘(ℝ, SlicedModel n) I φ.symm (φ x)
      ((0, coordOne 1) : SlicedModel n)) = 1 := by
  show (mfderiv I 𝓘(ℝ, SlicedModel n) φ x _).2 0 = 1
  rw [mfderiv_symm_mfderiv hφ hx]
  exact (congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) rfl).trans (by simp [coordOne])

/-- Between two smooth charts the transverse coordinate changes by a differentiable function of
one variable, whose derivative is the ratio of the rates of rise. -/
theorem exists_transition (hφ : φ ∈ smoothCharts I F) (hψ : ψ ∈ smoothCharts I F)
    (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) :
    ∃ r > (0 : ℝ), ∃ G : ℝ → ℝ,
      (∀ y ∈ Ioo ((φ x).2 0 - r) ((φ x).2 0 + r), DifferentiableAt ℝ G y) ∧
      InjOn G (Ioo ((φ x).2 0 - r) ((φ x).2 0 + r)) ∧
      ∀ᶠ w in 𝓝 x, w ∈ φ.source ∧ w ∈ ψ.source ∧
        (φ w).2 0 ∈ Ioo ((φ x).2 0 - r) ((φ x).2 0 + r) ∧ (ψ w).2 0 = G ((φ w).2 0) ∧
        ∀ v, rise I ψ w v = deriv G ((φ w).2 0) * rise I φ w v := by
  obtain ⟨g, hg, he⟩ := eventually_snd_transition hφ.1 hψ.1 hxφ hxψ
  set c := (φ x).2 0 with hc
  set G : ℝ → ℝ := fun y => g (coordOne y) 0 with hG
  set u₀ := (φ x).1
  let γ : ℝ → M := fun y => φ.symm (u₀, coordOne y)
  have hγc : γ c = x := by simp [γ, u₀, hc, coordOne_apply_zero, φ.left_inv hxφ]
  have hline : Continuous fun y : ℝ => ((u₀, coordOne y) :
      SlicedModel n) := by fun_prop
  have hqc : ((u₀, coordOne c) :
      SlicedModel n) = φ x := by
    simp [u₀, hc, coordOne_apply_zero]
  have hnear : ∀ᶠ y in 𝓝 c, (u₀, coordOne y) ∈ φ.target ∧ γ y ∈ ψ.source ∧
      (ψ (γ y)).2 = g (φ (γ y)).2 ∧ coordOne y ∈ g.source := by
    have h1 : ∀ᶠ y in 𝓝 c, (u₀, coordOne y) ∈ φ.target :=
      hline.continuousAt.eventually (φ.open_target.mem_nhds (show (u₀,
          coordOne c) ∈ φ.target from hqc.symm ▸ φ.map_source hxφ))
    have h2 : Tendsto γ (𝓝 c) (𝓝 x) := by
      have h : ContinuousAt γ c :=
        (φ.continuousAt_symm (show (u₀,
            coordOne c) ∈ φ.target from hqc.symm ▸ φ.map_source hxφ)).comp (f := fun y : ℝ =>
          ((u₀, coordOne y) : SlicedModel n))
          hline.continuousAt
      simpa [hγc] using h.tendsto
    exact h1.and ((h2.eventually (ψ.open_source.mem_nhds hxψ)).and ((h2.eventually he).and
      (coordOne.continuous.continuousAt.eventually
        (g.open_source.mem_nhds (by rwa [hc, coordOne_apply_zero])))))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have hI : ∀ y ∈ Ioo (c - r) (c + r), dist y c < r := fun y hy => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
  have hGeq : ∀ y ∈ Ioo (c - r) (c + r), (ψ (γ y)).2 0 = G y := fun y hy => by
    obtain ⟨h1, -, h3, -⟩ := hball (hI y hy)
    rw [h3]
    show g (φ (φ.symm (u₀, coordOne y))).2 0 = _
    rw [φ.right_inv h1]
  have hdiff : ∀ y ∈ Ioo (c - r) (c + r), DifferentiableAt ℝ G y := fun y hy => by
    obtain ⟨h1, h2, -, -⟩ := hball (hI y hy)
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, SlicedModel n) (fun y => ψ (γ y)) y :=
      ((hψ.2.1.contMDiffAt (ψ.open_source.mem_nhds h2)).mdifferentiableAt (by simp)).comp y
        (((hφ.2.2.contMDiffAt (φ.open_target.mem_nhds h1)).mdifferentiableAt (by simp)).comp y
          ((differentiableAt_const u₀).prodMk coordOne.differentiableAt).mdifferentiableAt)
    have hd' : DifferentiableAt ℝ (fun y => (ψ (γ y)).2 0) y :=
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiableAt.comp y
        hd.differentiableAt.snd)
    exact hd'.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz => (hGeq z hz).symm)
  refine ⟨r, hr, G, hdiff, fun a ha b hb hab => ?_, ?_⟩
  · apply coordOne.injective
    refine g.injOn (hball (hI a ha)).2.2.2 (hball (hI b hb)).2.2.2 ?_
    rw [← coordOne_apply_zero (g (coordOne a)), ← coordOne_apply_zero (g (coordOne b))]
    exact congrArg coordOne hab
  have hcoord : Continuous fun y : EuclideanSpace ℝ (Fin 1) => y 0 := PiLp.continuous_apply 2 _ 0
  filter_upwards [eventually_eventually_nhds.2 (he.and (φ.open_source.mem_nhds hxφ)),
    φ.open_source.mem_nhds hxφ, ψ.open_source.mem_nhds hxψ,
    (hcoord.continuousAt.comp (continuous_snd.continuousAt.comp (φ.continuousAt hxφ))).eventually
      (Ioo_mem_nhds (show c - r < c by linarith) (show c < c + r by linarith))]
    with w hw hwφ hwψ hwI
  refine ⟨hwφ, hwψ, hwI, ?_, fun v => ?_⟩
  · show (ψ w).2 0 = g (coordOne ((φ w).2 0)) 0
    rw [coordOne_apply_zero, hw.self_of_nhds.1]
  set P : (SlicedModel n) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ _ _)
  have hdφ := (mdifferentiableAt_of_mem_smoothCharts hφ hwφ).1
  have hdψ := (mdifferentiableAt_of_mem_smoothCharts hψ hwψ).1
  have hP : ∀ {χ : M → SlicedModel n},
      MDifferentiableAt I 𝓘(ℝ, SlicedModel n) χ w →
        mfderiv I 𝓘(ℝ, ℝ) (P ∘ χ) w v = P (mfderiv I 𝓘(ℝ, SlicedModel n) χ w v) := fun {χ} hχ => by
    rw [mfderiv_comp w P.differentiableAt.mdifferentiableAt hχ, mfderiv_eq_fderiv, P.fderiv]
    rfl
  have heq : (P ∘ ψ) =ᶠ[𝓝 w] fun z => G (P (φ z)) := hw.mono fun z hz => by
    show (ψ z).2 0 = g (coordOne ((φ z).2 0)) 0
    rw [coordOne_apply_zero, hz.1]
  have hPφ : MDifferentiableAt I 𝓘(ℝ, ℝ) (P ∘ φ) w :=
    P.differentiableAt.mdifferentiableAt.comp w hdφ
  show P (mfderiv I 𝓘(ℝ, SlicedModel n) ψ w v) = deriv G ((φ w).2 0) *
      P (mfderiv I 𝓘(ℝ, SlicedModel n) φ w v)
  rw [← hP hdψ, ← hP hdφ, heq.mfderiv_eq]
  refine (mfderiv_comp_apply w (g := G) (f := P ∘ φ) (hdiff _ hwI).mdifferentiableAt hPφ v).trans ?_
  rw [mfderiv_eq_fderiv]
  show fderiv ℝ G (P (φ w)) (mfderiv I 𝓘(ℝ, ℝ) (P ∘ φ) w v) = _
  rw [← toSpanSingleton_deriv]
  exact mul_comm _ _

end Derivatives

/-- The reflection of the model in a horizontal slice. -/
noncomputable def transverseReflection (n : ℕ) :
    (SlicedModel n) ≃L[ℝ]
      SlicedModel n :=
  (ContinuousLinearEquiv.refl ℝ _).prodCongr (ContinuousLinearEquiv.neg ℝ)

/-- A smooth chart restricted to an open set is a smooth chart, and so is its reflection in the
transverse direction, in which every vector rises at the opposite rate. -/
theorem restr_mem_smoothCharts {F : CodimensionFoliation n 1 M}
    {φ : OpenPartialHomeomorph M (SlicedModel n)}
    (hφ : φ ∈ smoothCharts I F) {U : Set M} (hU : IsOpen U) :
    φ.restrOpen U hU ∈ smoothCharts I F ∧
      (φ.restrOpen U hU).trans
          (transverseReflection n).toHomeomorph.toOpenPartialHomeomorph ∈ smoothCharts I F ∧
      ∀ x ∈ φ.source, ∀ v, rise I ((φ.restrOpen U hU).trans
        (transverseReflection n).toHomeomorph.toOpenPartialHomeomorph) x v = - rise I φ x v := by
  have hres : φ.restrOpen U hU ∈ smoothCharts I F := by
    refine ⟨?_, hφ.2.1.mono fun x hx => hx.1, hφ.2.2.mono fun q hq => hq.1⟩
    refine mem_charts_of_symm_trans_mem F fun χ hχ z hz => ?_
    obtain ⟨g, hg, hzg, he⟩ := F.symm_trans_mem hχ hφ.1 z ⟨hz.1, hz.2.1⟩
    exact ⟨g, hg, hzg, he⟩
  set T := (transverseReflection n).toHomeomorph.toOpenPartialHomeomorph
  have hT : T ∈ horizontal (EuclideanSpace ℝ (Fin (n - 1))) (EuclideanSpace ℝ (Fin 1)) :=
    fun z _ => ⟨(Homeomorph.neg _).toOpenPartialHomeomorph, mem_univ _, mem_univ _,
      Eventually.of_forall fun q => rfl⟩
  refine ⟨hres, ⟨restr_trans_mem_charts F hφ.1 hU hT, ?_, ?_⟩, fun x hx v => ?_⟩
  · exact (transverseReflection n).contDiff.contMDiff.comp_contMDiffOn
      (hres.2.1.mono fun x hx => hx.1)
  · exact hres.2.2.comp (transverseReflection n).symm.contDiff.contMDiff.contMDiffOn
      fun q hq => hq.2
  · show (mfderiv I 𝓘(ℝ, SlicedModel n) ((transverseReflection n) ∘ φ) x v : SlicedModel n).2 0 =
      - (mfderiv I 𝓘(ℝ, SlicedModel n) φ x v : SlicedModel n).2 0
    have h : (mfderiv I 𝓘(ℝ, SlicedModel n) ((transverseReflection n) ∘ φ) x v : SlicedModel n) =
        transverseReflection n (mfderiv I 𝓘(ℝ, SlicedModel n) φ x v) := by
      refine (mfderiv_comp_apply x (transverseReflection n).differentiableAt.mdifferentiableAt
        (mdifferentiableAt_of_mem_smoothCharts hφ hx).1 v).trans ?_
      rw [mfderiv_eq_fderiv, (transverseReflection n).fderiv]
      rfl
    rw [h]
    rfl

variable [IsManifold I ∞ M]

/-- A smooth foliation of codimension one is co-orientable exactly when it has a smooth vector
field that is nowhere tangent to the leaves. -/
theorem isCoorientable_iff_exists_transverse_field [FiniteDimensional ℝ V]
    {F : CodimensionFoliation n 1 M} (hF : IsSmoothFoliation I F) :
    IsCoorientable F ↔ ∃ X : ∀ x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (TotalSpace.mk x (X x) : TangentBundle I M)) ∧
      ∀ φ ∈ smoothCharts I F, ∀ x ∈ φ.source,
        (X x : V) ∉ Set.range fun u : EuclideanSpace ℝ (Fin (n - 1)) =>
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - 1))) I
            (fun u => φ.symm (u, (φ x).2)) (φ x).1 u : V) := by
  constructor
  · rintro ⟨S, hS, hcov, hpres⟩
    -- the smooth charts that keep the transverse direction of `S`
    let S' : Set (OpenPartialHomeomorph M
        (SlicedModel n)) :=
      {φ | φ ∈ smoothCharts I F ∧ ∀ x ∈ φ.source, ∃ ψ ∈ S, x ∈ ψ.source ∧
        ∀ᶠ p in 𝓝 (x, x), (φ p.1).2 0 < (φ p.2).2 0 → (ψ p.1).2 0 < (ψ p.2).2 0}
    have hcov' : ∀ x, ∃ φ ∈ S', x ∈ φ.source := by
      intro x
      obtain ⟨φ, hφc, hx, h1, h2⟩ := hF x
      have hφ : φ ∈ smoothCharts I F := ⟨hφc, h1, h2⟩
      obtain ⟨ψ, hψ, hxψ⟩ := hcov x
      obtain ⟨g, hg, he⟩ := eventually_snd_transition hφc (hS hψ) hx hxψ
      set c := (φ x).2 0
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
        (coordOne.continuous.continuousAt.preimage_mem_nhds (x := c)
          (g.open_source.mem_nhds (by rwa [coordOne_apply_zero])))
      rw [Real.ball_eq_Ioo] at hball
      have hcoord : Continuous fun y : EuclideanSpace ℝ (Fin 1) => y 0 :=
        PiLp.continuous_apply 2 _ 0
      have hG := ContinuousOn.strictMonoOn_of_injOn_Ioo (f := fun y => g (coordOne y) 0)
        (show c - r < c + r by linarith)
        (hcoord.comp_continuousOn (g.continuousOn.comp coordOne.continuous.continuousOn hball))
        fun a ha b hb hab => coordOne.injective (g.injOn (hball ha) (hball hb) (by
          rw [← coordOne_apply_zero (g (coordOne a)), ← coordOne_apply_zero (g (coordOne b))]
          exact congrArg coordOne hab))
      obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (((he.and (ψ.open_source.mem_nhds hxψ)).and
        ((hcoord.continuousAt.comp (continuous_snd.continuousAt.comp (φ.continuousAt
            hx))).eventually
          (Ioo_mem_nhds (show c - r < c by linarith) (show c < c + r by linarith)))))
      have hψG : ∀ y ∈ U, (ψ y).2 0 = g (coordOne ((φ y).2 0)) 0 := fun y hy => by
        rw [coordOne_apply_zero, (hU hy).1.1]
      obtain ⟨hres, hflip, -⟩ := restr_mem_smoothCharts hφ hUo
      rcases hG with hG | hG
      · refine ⟨_, ⟨hres, fun y hy => ⟨ψ, hψ, (hU hy.2).1.2, ?_⟩⟩, hx, hxU⟩
        filter_upwards [prod_mem_nhds (hUo.mem_nhds hy.2) (hUo.mem_nhds hy.2)] with p hp hlt
        rw [hψG _ hp.1, hψG _ hp.2]
        exact hG (hU hp.1).2 (hU hp.2).2 hlt
      · refine ⟨_, ⟨hflip, fun y hy => ⟨ψ, hψ, (hU hy.1.2).1.2, ?_⟩⟩, ⟨hx, hxU⟩, mem_univ _⟩
        filter_upwards [prod_mem_nhds (hUo.mem_nhds hy.1.2) (hUo.mem_nhds hy.1.2)] with p hp hlt
        rw [hψG _ hp.1, hψG _ hp.2]
        refine hG (hU hp.2).2 (hU hp.1).2 ?_
        exact neg_lt_neg_iff.1 hlt
    have hpos : ∀ φ ∈ S', ∀ φ' ∈ S', ∀ x ∈ φ.source, x ∈ φ'.source →
        0 < rise I φ' x (mfderiv 𝓘(ℝ, SlicedModel n) I φ.symm (φ x)
          ((0, coordOne 1) : SlicedModel n)) := by
      intro φ hφ φ' hφ' x hx hx'
      obtain ⟨r, hr, G, hGd, hGi, hG⟩ := exists_transition hφ.1 hφ'.1 hx hx'
      refine lt_of_lt_of_eq ?_ ((hG.self_of_nhds.2.2.2.2 _).trans
        (congrArg _ (rise_symm_apply hφ.1 hx))).symm
      rw [mul_one]
      have hne : deriv G ((φ x).2 0) ≠ 0 := fun h0 => by
        have h := hG.self_of_nhds.2.2.2.2 (mfderiv 𝓘(ℝ, SlicedModel n) I φ'.symm (φ' x)
          ((0, coordOne 1) : SlicedModel n))
        rw [h0, zero_mul, rise_symm_apply hφ'.1 hx'] at h
        exact one_ne_zero h
      refine lt_of_le_of_ne ?_ hne.symm
      obtain ⟨ψ, hψ, hxψ, hev⟩ := hφ.2 x hx
      obtain ⟨ψ', hψ', hxψ', hev'⟩ := hφ'.2 x hx'
      obtain ⟨U, hU, hmono⟩ := hpres ψ hψ ψ' hψ' (ψ x)
        ⟨ψ.map_source hxψ, show ψ.symm (ψ x) ∈ ψ'.source by rwa [ψ.left_inv hxψ]⟩
      have hall : ∀ᶠ p in 𝓝 (x, x), (φ p.1).2 0 < (φ p.2).2 0 →
          ¬ (φ' p.2).2 0 < (φ' p.1).2 0 := by
        have hsw : Tendsto Prod.swap (𝓝 (x, x)) (𝓝 (x, x)) := continuous_swap.tendsto _
        have hψc : ∀ᶠ z in 𝓝 x, ψ z ∈ U ∧ z ∈ ψ.source :=
          ((ψ.continuousAt hxψ).eventually hU).and (ψ.open_source.mem_nhds hxψ)
        filter_upwards [hev, hsw.eventually hev', hψc.prodMk_nhds hψc] with p h1 h2 hp hlt hlt'
        have h3 := hmono _ hp.1.1 _ hp.2.1 (h1 hlt)
        simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ψ.left_inv hp.1.2,
          ψ.left_inv hp.2.2] at h3
        exact lt_asymm h3 (h2 hlt')
      by_contra hneg
      rw [not_le] at hneg
      set u₀ := (φ x).1
      set c := (φ x).2 0
      let γ : ℝ → M := fun y => φ.symm (u₀, coordOne y)
      have hqc : ((u₀, coordOne c) :
          SlicedModel n) = φ x := by
        simp [u₀, c, coordOne_apply_zero]
      have hline : Continuous fun y : ℝ => ((u₀, coordOne y) :
          SlicedModel n) := by fun_prop
      have hγt : Tendsto γ (𝓝 c) (𝓝 x) := by
        have h : ContinuousAt γ c :=
          (φ.continuousAt_symm (show (u₀,
              coordOne c) ∈ φ.target from hqc.symm ▸ φ.map_source hx)).comp (f := fun y : ℝ =>
            ((u₀, coordOne y) : SlicedModel n))
            hline.continuousAt
        simpa [γ, hqc, φ.left_inv hx] using h.tendsto
      have hγφ : ∀ᶠ y in 𝓝 c, (φ (γ y)).2 0 = y := by
        filter_upwards [hline.continuousAt.eventually
          (φ.open_target.mem_nhds (show (u₀,
              coordOne c) ∈ φ.target from hqc.symm ▸ φ.map_source hx))] with y hy
        show (φ (φ.symm (u₀, coordOne y))).2 0 = y
        rw [φ.right_inv hy]
        simp [coordOne]
      have hGγ : ∀ᶠ y in 𝓝 c, (φ' (γ y)).2 0 = G y := by
        filter_upwards [hγt.eventually hG, hγφ] with y hy hy'
        rw [hy.2.2.2.1, hy']
      have hslope : ∀ᶠ y in 𝓝[>] c, G y < G c :=
        ((hasDerivAt_iff_tendsto_slope.1 (hGd c ⟨by linarith, by linarith⟩).hasDerivAt).mono_left
          (nhdsWithin_mono c fun y (hy : c < y) => ne_of_gt hy) |>.eventually
            (Iio_mem_nhds hneg)).and self_mem_nhdsWithin |>.mono fun y hy => by
              have h1 : slope G c y < 0 := hy.1
              rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hy.2), zero_mul, sub_neg] at h1
              exact h1
      have hpair : Tendsto (fun y => (x, γ y)) (𝓝 c) (𝓝 (x, x)) :=
        tendsto_const_nhds.prodMk_nhds hγt
      have hev2 := (((((hpair.eventually hall).and hγφ).and hGγ).filter_mono
        (nhdsWithin_le_nhds (s := Ioi c))).and hslope).and self_mem_nhdsWithin
      obtain ⟨y, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hev2.exists
      refine h1 (show (φ x).2 0 < (φ (γ y)).2 0 by rw [h2]; exact h5) ?_
      show (φ' (γ y)).2 0 < (φ' x).2 0
      rw [h3, hG.self_of_nhds.2.2.2.1]
      exact h4
    -- a section of the convex cone of the vectors that rise in all these charts
    have := F.t2Space
    have := F.secondCountableTopology
    have : LocallyCompactSpace H := I.locallyCompactSpace
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := (⊤ : ℕ∞))
      (TangentSpace I : M → Type _)
      (fun x => {v | ∀ φ ∈ S', x ∈ φ.source → 0 < rise I φ x v})
      (fun x => fun v hv w hw a b ha hb hab φ hφ hx => by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rcases ha.lt_or_eq with ha | rfl
        · exact add_pos_of_pos_of_nonneg (mul_pos ha (hv φ hφ hx))
            (mul_nonneg hb (hw φ hφ hx).le)
        · rw [zero_add] at hab
          simp [hab, hw φ hφ hx])
      fun x₀ => by
        obtain ⟨φ, hφ, hx₀⟩ := hcov' x₀
        refine ⟨φ.source, φ.open_source.mem_nhds hx₀, fun x => mfderiv 𝓘(ℝ,
            SlicedModel n) I φ.symm (φ x)
          ((0, coordOne 1) : SlicedModel n),
          ?_, fun y hy φ' hφ' hy' => hpos φ hφ φ' hφ' y hy hy'⟩
        have hT : ContMDiffOn 𝓘(ℝ, SlicedModel n).tangent
            I.tangent ∞ (tangentMap 𝓘(ℝ, SlicedModel n) I φ.symm) (TotalSpace.proj ⁻¹' φ.target) :=
          (hφ.1.2.2.contMDiffOn_tangentMapWithin le_rfl φ.open_target.uniqueMDiffOn).congr
            fun q hq => (tangentMapWithin_eq_tangentMap (φ.open_target.uniqueMDiffOn q.1 hq)
              ((hφ.1.2.2.contMDiffAt (φ.open_target.mem_nhds hq)).mdifferentiableAt
                (by simp))).symm
        have hl : ContMDiffOn I
            𝓘(ℝ, SlicedModel n).tangent ∞
            (fun x => (tangentBundleModelSpaceHomeomorph
              𝓘(ℝ, SlicedModel n)).symm
              (φ x, ((0, coordOne 1) :
                SlicedModel n))) φ.source :=
          (contMDiff_tangentBundleModelSpaceHomeomorph_symm
            (I := 𝓘(ℝ, SlicedModel n))).comp_contMDiffOn (by
              have h := hφ.1.2.1.prodMk (contMDiffOn_const (I' := 𝓘(ℝ, SlicedModel n))
                (c := ((0, coordOne 1) : SlicedModel n)))
              erw [chartedSpaceSelf_prod] at h
              exact h)
        refine ((hT.comp hl fun y hy => φ.map_source hy).congr fun y hy => ?_)
        show (TotalSpace.mk y _ : TangentBundle I M) = TotalSpace.mk (φ.symm (φ y)) _
        rw [φ.left_inv hy]
        rfl
    refine ⟨s, s.contMDiff, fun φ hφ x hx hmem => ?_⟩
    obtain ⟨φ', hφ', hx'⟩ := hcov' x
    obtain ⟨r, hr, G, -, -, hG⟩ := exists_transition hφ hφ'.1 hx hx'
    have h := hs x φ' hφ' hx'
    rw [hG.self_of_nhds.2.2.2.2, (rise_eq_zero_iff hφ hx _).2 hmem, mul_zero] at h
    exact lt_irrefl _ h
  · rintro ⟨X, hX, htr⟩
    refine ⟨{φ | φ ∈ smoothCharts I F ∧ ∀ x ∈ φ.source, 0 < rise I φ x (X x)},
      fun φ hφ => hφ.1.1, fun x => ?_, ?_⟩
    · obtain ⟨φ, hφc, hx, h1, h2⟩ := hF x
      have hφ : φ ∈ smoothCharts I F := ⟨hφc, h1, h2⟩
      have hcont : ContinuousOn (fun y => rise I φ y (X y)) φ.source := by
        have hT : ContinuousOn (tangentMap I 𝓘(ℝ, SlicedModel n) φ) (TotalSpace.proj ⁻¹' φ.source)
            :=
          ((h1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_tangentMapWithin le_rfl
            φ.open_source.uniqueMDiffOn).congr
            fun q hq => (tangentMapWithin_eq_tangentMap (φ.open_source.uniqueMDiffOn q.1 hq)
              (mdifferentiableAt_of_mem_smoothCharts hφ hq).1).symm
        have hc : Continuous fun p : TangentBundle
            𝓘(ℝ, SlicedModel n) (SlicedModel n) =>
            ((p.2 : SlicedModel n)).2 0 :=
          (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp
            (continuous_snd.comp (tangentBundleModelSpaceHomeomorph _).continuous))
        exact hc.comp_continuousOn (hT.comp hX.continuous.continuousOn fun y hy => hy)
      have hne : rise I φ x (X x) ≠ 0 := fun h =>
        htr φ hφ x hx ((rise_eq_zero_iff hφ hx _).1 h)
      rcases hne.lt_or_gt with hneg | hpos
      · have hU := hcont.isOpen_inter_preimage φ.open_source (isOpen_Iio (a := (0 : ℝ)))
        obtain ⟨-, hflip, hrise⟩ := restr_mem_smoothCharts hφ hU
        refine ⟨_, ⟨hflip, fun y hy => ?_⟩, ⟨hx, hx, hneg⟩, mem_univ _⟩
        rw [hrise y hy.1.1]
        exact neg_pos.2 hy.1.2.2
      · have hU := hcont.isOpen_inter_preimage φ.open_source (isOpen_Ioi (a := (0 : ℝ)))
        exact ⟨_, ⟨(restr_mem_smoothCharts hφ hU).1, fun y hy => hy.2.2⟩, hx, hx, hpos⟩
    · rintro φ ⟨hφ, hφX⟩ ψ ⟨hψ, hψX⟩ z hz
      have hx : φ.symm z ∈ φ.source := φ.map_target hz.1
      obtain ⟨r, hr, G, hGd, -, hG⟩ := exists_transition hφ hψ hx hz.2
      -- a box around `z` on which `G` has positive derivative
      have hev : ∀ᶠ p in 𝓝 z, p ∈ φ.target ∧
          (ψ (φ.symm p)).2 0 = G (p.2 0) ∧ 0 < deriv G (p.2 0) := by
        filter_upwards [φ.open_target.mem_nhds hz.1,
          (φ.continuousAt_symm hz.1).eventually hG] with p hp ⟨h1, h2, _, h4, h5⟩
        rw [φ.right_inv hp] at h4 h5
        refine ⟨hp, h4, ?_⟩
        have h6 := h5 (X (φ.symm p))
        have h7 := hψX _ h2
        rw [h6] at h7
        exact pos_of_mul_pos_left h7 (hφX _ h1).le
      have hev' : ∀ᶠ p in 𝓝 z, p.2 0 ∈ Ioo ((φ (φ.symm z)).2 0 - r) ((φ (φ.symm z)).2 0 + r) := by
        rw [φ.right_inv hz.1]
        exact ((PiLp.continuous_apply 2 _ 0).comp continuous_snd).continuousAt.eventually
          (Ioo_mem_nhds (by show z.2 0 - r < z.2 0; linarith)
            (by show z.2 0 < z.2 0 + r; linarith))
      obtain ⟨ρ, hρ, hbox⟩ := Metric.eventually_nhds_iff.1 (hev.and hev')
      refine ⟨Metric.ball z ρ, Metric.ball_mem_nhds z hρ, fun p hp q hq hpq => ?_⟩
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      rw [(hbox hp).1.2.1, (hbox hq).1.2.1]
      have hseg : ∀ y ∈ Icc (p.2 0) (q.2 0), ∃ w, dist w z < ρ ∧ w.2 0 = y := fun y hy => by
        obtain ⟨a, b, ha, hb, hab, he⟩ : y ∈ segment ℝ (p.2 0) (q.2 0) := by
          rw [segment_eq_Icc hpq.le]; exact hy
        refine ⟨a • p + b • q, (convex_ball z ρ) hp hq ha hb hab, ?_⟩
        rw [← he]
        rfl
      exact strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun y hy => by
          obtain ⟨w, hw, rfl⟩ := hseg y hy
          exact (hGd _ (hbox hw).2).continuousAt.continuousWithinAt)
        (fun y hy => by
          obtain ⟨w, hw, rfl⟩ := hseg y (interior_subset hy)
          exact (hbox hw).1.2.2)
        (left_mem_Icc.2 hpq.le) (right_mem_Icc.2 hpq.le) hpq

end Topology.Pseudogroup
