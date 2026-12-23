/-
Charts onto whole spaces.
-/
import Canon.Lemmas.Topology.Conical.IdentityChart
import Canon.Lemmas.Topology.Conical.Examples
import Canon.Lemmas.Topology.Conical.EmptyLink
import Canon.Lemmas.Topology.Conical.Euclidean
import Canon.Lemmas.Topology.Conical.Family

/-!
# Charts onto whole spaces

The cone on a finite set has a chart onto the whole space, and so has `ℝⁿ`, between whose charts
smooth families are conically smooth.

## Main results

* `Topology.Conical.exists_chart_coneFiniteSet`.
* `Topology.Conical.isConicallySmoothFamilyOn_euclidean`: smooth families are conically smooth.
-/

open Set Filter OpenPartialHomeomorph
open scoped NNReal

noncomputable section

namespace Topology

namespace Conical

open ConicalLevel

/-- A smooth family of maps of Euclidean spaces is a conically smooth family. -/
theorem isConicallySmoothFamilyOn_euclidean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {S : Set (E × EuclideanSpace ℝ (Fin m))} (hS : IsOpen S)
    {f : E × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S) :
    IsConicallySmoothFamilyOn (X := euclidean m) (Y := euclidean n) E S f := by
  intro φ hφ ψ hψ g hg
  have := isEmpty_link_euclidean hφ
  have := isEmpty_link_euclidean hψ
  have hψe := (euclidean n).str.isOpenEmbedding_map hψ
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  let τm : BasicChart ConicallySmoothStructure (euclidean m).toStratifiedSpace :=
    ⟨m, StratifiedSpace.empty, toStructure 1 emptyLink₁, fun z => z.1⟩
  let τn : BasicChart ConicallySmoothStructure (euclidean n).toStratifiedSpace :=
    ⟨n, StratifiedSpace.empty, toStructure 1 emptyLink₁, fun z => z.1⟩
  have : IsEmpty τm.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty τn.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  let φm : EuclideanSpace ℝ (Fin φ.dim) → EuclideanSpace ℝ (Fin m) := fun p =>
    φ.map (p, OpenCone.apex)
  have hc : ContDiff ℝ (⊤ : ℕ∞) φm := by
    refine contDiffOn_univ.1 ?_
    exact contDiffOn_of_smoothOn isOpen_univ
      (smoothOn_transition (euclidean m).str hφ (identityChart_mem_euclidean m)
        (fun z => (φ.map z, OpenCone.apex)) univ fun z _ => rfl)
  have hd := contDiffOn_of_smoothOn
    (hψe.isOpen_range.preimage
      ((euclidean n).str.isOpenEmbedding_map (identityChart_mem_euclidean n)).continuous)
    (smoothOn_transition (euclidean n).str (identityChart_mem_euclidean n) hψ
      (Function.invFun ψ.map ∘ τn.map) (τn.map ⁻¹' range ψ.map)
      fun z hz => Function.invFun_eq hz)
  have hψo : IsOpen (range ψ.map : Set (EuclideanSpace ℝ (Fin n))) := hψe.isOpen_range
  have hopen : IsOpen (φ.prodMap E ⁻¹' (S ∩ f ⁻¹' range ψ.map)) :=
    (hf.continuousOn.isOpen_inter_preimage hS hψo).preimage (continuous_prodMap hφ)
  refine smoothOn_of_contDiffOn _ _ hopen ?_
  have hP : ContDiff ℝ (⊤ : ℕ∞) fun p : E × EuclideanSpace ℝ (Fin φ.dim) =>
      ((p.1, φm p.2) : E × EuclideanSpace ℝ (Fin m)) :=
    contDiff_fst.prodMk (hc.comp contDiff_snd)
  refine ((hd.comp (hf.comp hP.contDiffOn fun p hp => hp.1) fun p hp => hp.2).congr fun p hp => ?_)
  exact congrArg Prod.fst (hψe.injective ((hg hp).trans
    (Function.invFun_eq (hp : φ.prodMap E (p, OpenCone.apex) ∈ S ∩ f ⁻¹' range ψ.map).2).symm))

/-- The identity of the cone on a finite set is a chart. -/
theorem identityChart_mem_coneFiniteSet (K : Type) [TopologicalSpace K] [DiscreteTopology K]
    [Finite K] :
    (⟨0, finiteStratifiedSpace K, toStructure 2 (finiteLink₂ K), fun z => z.2⟩ :
      BasicChart ConicallySmoothStructure (coneFiniteSet K).toStratifiedSpace) ∈
        (coneFiniteSet K).charts := by
  let τ : BasicChart ConicallySmoothStructure (coneFiniteSet K).toStratifiedSpace :=
    ⟨0, finiteStratifiedSpace K, toStructure 2 (finiteLink₂ K), fun z => z.2⟩
  have hemb : IsOpenEmbedding τ.map := (Homeomorph.uniqueProd _ _).isOpenEmbedding
  have : CompactSpace τ.link.carrier := inferInstanceAs (CompactSpace K)
  refine (coneFiniteSet K).str.mem_charts_of_local τ this
    (Nat.cast_lt.2 Nat.one_lt_two : ((1 : ℕ) : ℕ∞) < (2 : ℕ))
    ⟨hemb, ⟨⟨_, hemb.continuous⟩, ContinuousMap.id _, fun _ => rfl⟩, rfl,
      Function.injective_id.injOn⟩ fun z => ?_
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, (OpenCone.radius z.2 : ℝ) < ε := ⟨_, lt_add_one _⟩
  have hε0 : 0 < ε := lt_of_le_of_lt (NNReal.coe_nonneg _) hε
  let β : BasicChart ConicallySmoothStructure (coneFiniteSet K).toStratifiedSpace :=
    BasicChart.mapStr (fun _ => toStructure 2) (coneBallChart K ε)
  refine ⟨β, mem_image_of_mem _ ((exists_coneFiniteSet K).choose_spec (Or.inl ⟨ε, hε0, rfl⟩)),
    {y | (OpenCone.radius y.2 : ℝ) < ε}, fun y => (y.1, expand ε y.2),
    fun y => (y.1, shrink ε y.2),
    isOpen_lt (NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd))
      continuous_const, hε, smoothOn_expand τ.str ε, fun y hy => shrink_expand hy,
    (smoothOn_shrink τ.str hε0).mono (subset_univ _), fun y _ => rfl⟩

/-- The cone on a finite set has a chart onto the whole space, with link the finite set. -/
theorem exists_chart_coneFiniteSet (K : Type) [TopologicalSpace K] [DiscreteTopology K] [Finite K] :
    ∃ φ ∈ (coneFiniteSet K).charts, φ.dim = 0 ∧ φ.link.carrier = K ∧ range φ.map = univ :=
  ⟨_, identityChart_mem_coneFiniteSet K, rfl, rfl, eq_univ_of_forall fun x => ⟨(0, x), rfl⟩⟩

end Conical

end Topology
