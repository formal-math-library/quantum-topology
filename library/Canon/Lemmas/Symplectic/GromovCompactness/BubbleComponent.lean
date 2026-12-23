/-
The components of a tree of bubbles.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Components
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleLimit
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Ghost

/-!
# The components of a tree of bubbles

The bubble of a vertex closes up, by the value at the point of its parent, to a disc if the vertex
lives on the half plane and to a sphere otherwise.  The areas are the energies, neighbours agree
at their node, and a component without energy has two children or is a disc with a child sphere.

## Main definitions

* `BubbleTree.value`, `BubbleTree.component`: the value towards the parent and the map.

## Main results

* `BubbleTree.component_upNode`, `BubbleTree.component_downNode`: the values at the nodes.
* `BubbleTree.isDisc_component`, `BubbleTree.isSphere_component`: the components with their areas.
* `BubbleTree.stable_component`: stability in terms of the children.
-/

open Filter Topology Set Metric Matrix JHolomorphic MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

/-- Small punctured squares of a side are inverted near infinity. -/
theorem tendsto_planeInv_cocompact {S : Set (ℝ × ℝ)} (hS : IsCurveSide S) :
    Tendsto planeInv (𝓝[S \ {0}] 0) (cocompact (ℝ × ℝ) ⊓ 𝓟 S) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (eventually_nhdsWithin_of_forall fun z hz =>
    (planeInv_mem_iff hS z).2 hz.1)⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop.2 fun R => ?_
  have hsmall : ball (0 : ℝ × ℝ) (2 * max R 1)⁻¹ ∈ 𝓝 (0 : ℝ × ℝ) :=
    ball_mem_nhds _ (inv_pos.2 (by linarith [le_max_right R 1]))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hsmall, self_mem_nhdsWithin] with z hz hz0
  have := planeInv_mem_compl_closedBall (mem_ball_zero_iff.1 hz) hz0.2
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at this
  exact this.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {L : Set X} {e : X → W}
  {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}

/-- The extension about infinity has the limit at infinity as its value. -/
theorem eq_of_tendsto_cocompact [T2Space X]
    {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {S : Set (ℝ × ℝ)}
    (hS : IsCurveSide S) {v u : ℝ × ℝ → X} (hu : IsHolomorphicOn L J₀ S univ u)
    (huv : ∀ z, z ≠ 0 → u z = v (planeInv z)) {q : X}
    (hq : Tendsto v (cocompact (ℝ × ℝ) ⊓ 𝓟 S) (𝓝 q)) : u 0 = q := by
  have h0 : (0 : ℝ × ℝ) ∈ univ ∩ S :=
    ⟨mem_univ _, by rcases hS with rfl | rfl <;> simp [halfPlane]⟩
  have hne : (𝓝[S \ {0}] (0 : ℝ × ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (closure_mono (sdiff_subset_sdiff_left inter_subset_right)
      (hS.zero_mem_closure_sdiff univ_mem))
  refine tendsto_nhds_unique ((hu.contMDiffOn.continuousOn 0 h0).mono fun z hz =>
    ⟨mem_univ _, hz.1⟩).tendsto ((hq.comp (tendsto_planeInv_cocompact hS)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (huv z hz.2).symm

omit [TopologicalSpace X] [ChartedSpace E X] in
/-- The sphere of a curve seen after the Cayley map is its disc. -/
theorem sphereOfPlane_cayleyGL (v : ℝ × ℝ → X) (q : X) :
    (fun z : ℂ => sphereOfPlane v q (cayleyGL • (z : OnePoint ℂ))) = discOfHalfPlane v q := by
  funext z
  rw [cayleyGL_smul_coe, discOfHalfPlane]
  rcases eq_or_ne z (-1) with rfl | hz
  · simp [sphereOfPlane]
  · have hz1 : z + 1 ≠ 0 := fun h => hz (eq_neg_of_add_eq_zero_left h)
    simp [hz, hz1, sphereOfPlane, mobiusMap_cayleyGL]

namespace BubbleTree

variable {J₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {ħ : ℝ} {S : Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X} {m : ℝ}
  (T : BubbleTree L e Ω J₀ ħ S v w m)

/-- The value at the node towards the parent. -/
def value (i : T.vertex) : X := (T.parent i).elim (w 0) fun j => T.limit j (T.attach i)

/-- The value of the root. -/
theorem value_root : T.value T.root = w 0 := by simp [value, (T.parent_eq_none T.root).2 rfl]

/-- The value of a child. -/
theorem value_eq {i j : T.vertex} (h : T.parent i = some j) :
    T.value i = T.limit j (T.attach i) := by simp [value, h]

/-- The component at a vertex: the bubble in the chart of its side, closed up by the value. -/
def component (i : T.vertex) (x : OnePoint ℂ) : X :=
  sphereOfPlane (T.limit i) (T.value i) (sideChart (T.side i) • x)

/-- Read on the side the component is the bubble. -/
theorem component_planePoint (i : T.vertex) (z : ℝ × ℝ) :
    T.component i (sideChart (T.side i) • planePoint z) = T.limit i z := by
  rw [component, ← sideChart_inv_smul, inv_smul_smul]
  exact congrArg (T.limit i) (Complex.equivRealProdCLM.apply_symm_apply z)

/-- Towards the parent it takes the value. -/
theorem component_upNode (i : T.vertex) : T.component i (T.upNode i) = T.value i := by
  rw [component, upNode, ← sideChart_inv_smul, inv_smul_smul]
  rfl

/-- **Neighbours agree at their node.** -/
theorem component_downNode {i : T.vertex} (hi : i ≠ T.root) :
    T.component (T.parentFn i) (T.downNode i) = T.component i (T.upNode i) := by
  rw [downNode, component_planePoint, component_upNode, T.value_eq (T.parent_eq_some hi)]

/-- A half-plane component is the disc of its bubble. -/
theorem component_halfPlane {i : T.vertex} (hi : T.side i = halfPlane) :
    (fun z : ℂ => T.component i (z : OnePoint ℂ)) = discOfHalfPlane (T.limit i) (T.value i) := by
  rw [← sphereOfPlane_cayleyGL]
  funext z
  rw [component, hi, sideChart_halfPlane]

/-- A plane component is the sphere of its bubble. -/
theorem component_univ {i : T.vertex} (hi : T.side i = univ) :
    T.component i = sphereOfPlane (T.limit i) (T.value i) := by
  funext x
  rw [component, hi, sideChart_univ, one_smul]

/-- The bubbles are holomorphic, of finite energy, and tend to the values at infinity. -/
theorem limit_spec (he : IsInducing e) (i : T.vertex) :
    IsHolomorphicOn L J₀ (T.side i) univ (T.limit i) ∧
      energyOn Ω e (T.side i) (T.limit i) univ ≠ ⊤ ∧
      Tendsto (T.limit i) (cocompact (ℝ × ℝ) ⊓ 𝓟 (T.side i)) (𝓝 (T.value i)) := by
  rcases h : T.parent i with _ | j
  · obtain rfl := (T.parent_eq_none i).1 h
    exact ⟨T.node_root.holomorphic, T.node_root.energy_ne_top,
      T.value_root ▸ T.tendsto_limit_cocompact_root he⟩
  · exact ⟨(T.node i j h).holomorphic, (T.node i j h).energy_ne_top,
      T.value_eq h ▸ T.tendsto_limit_cocompact he h⟩

/-- A component constant on its domain has no energy. -/
theorem energyOn_eq_zero_of_component_const {i : T.vertex} {p : X}
    (hd : T.side i = halfPlane → ∀ z ∈ closedBall (0 : ℂ) 1, T.component i (z : OnePoint ℂ) = p)
    (hs : T.side i = univ → ∀ x, T.component i x = p) :
    energyOn Ω e (T.side i) (T.limit i) univ = 0 := by
  refine energyOn_eq_zero_of_eqOn_const (p := p) (T.isCurveSide i).isSideSet.isClosed isOpen_univ
    fun ζ hζ' => ?_
  have hζ := hζ'.1
  rw [← T.component_planePoint i ζ]
  rcases T.isCurveSide i with h | h
  · exact hs h _
  · rw [h] at hζ
    obtain ⟨z, hz, hedge, hin⟩ := exists_norm_cayley_planePoint hζ.1
    rw [h, sideChart_halfPlane, hz]
    refine hd h z (mem_closedBall_zero_iff.2 ?_)
    rcases (show (0 : ℝ) ≤ ζ.1 from hζ.1).eq_or_lt with h0 | h0
    · exact (hedge h0.symm).le
    · exact (hin h0).le

/-- **Stability.**  A component without energy has two children, or is on the half plane with a
child on the plane. -/
theorem stable_component (i : T.vertex) :
    energyOn Ω e (T.side i) (T.limit i) univ ≠ 0 ∨ 2 ≤ {c | c ≠ T.root ∧ T.parentFn c = i}.ncard ∨
      ∃ c, (c ≠ T.root ∧ T.parentFn c = i) ∧ T.side i = halfPlane ∧ T.side c = univ := by
  have hst : energyOn Ω e (T.side i) (T.limit i) univ ≠ 0 ∨ 2 ≤ (T.points i).card ∨
      ∃ z ∈ T.points i, z ∉ scalingCentres (T.side i) := by
    rcases h : T.parent i with _ | j
    · obtain rfl := (T.parent_eq_none i).1 h
      exact T.node_root.stable
    · exact (T.node i j h).stable
  rw [T.ncard_children i]
  refine hst.imp id (Or.imp id ?_)
  rintro ⟨z, hz, hzc⟩
  obtain ⟨c, ⟨hc, hcz⟩, -⟩ := T.existsUnique_child i z hz
  refine ⟨c, T.parent_eq_some_iff.1 hc, (T.isCurveSide i).resolve_left fun hu => hzc ?_,
    T.side_of_notMem c i hc (hcz ▸ hzc)⟩
  rw [hu, scalingCentres_univ]
  exact mem_univ z

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [T2Space X]
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **A disc component**, whose area is the energy of the bubble. -/
theorem isDisc_component (T : BubbleTree L e Ω (J none) ħ S v w m) (hset : IsCurveSetting L e Ω J)
    (hJ : IsAlmostComplexStructure (J none)) (hσ : σ.IsTamed (J none))
    (hΩσ : ∀ (x : X) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    {i : T.vertex} (hi : T.side i = halfPlane) :
    IsDisc (J none) L (fun z : ℂ => T.component i (z : OnePoint ℂ)) ∧
      σ.area (fun z : ℂ => T.component i (z : OnePoint ℂ)) (closedBall 0 1) =
        (energyOn Ω e (T.side i) (T.limit i) univ).toReal := by
  obtain ⟨hol, hE, hq⟩ := T.limit_spec hset.target.isClosedEmbedding.isInducing i
  rw [hi] at hol hE hq
  obtain ⟨u, hu, huv, hd, hA, h0⟩ := hset.exists_isDisc hJ hσ hΩσ hol hE
  rw [eq_of_tendsto_cocompact (Or.inr rfl) hu huv hq] at hd hA h0
  rw [T.component_halfPlane hi, hi, hA, ENNReal.toReal_ofReal h0]
  exact ⟨hd, rfl⟩

/-- **A sphere component**, whose area is the energy of the bubble. -/
theorem isSphere_component (T : BubbleTree L e Ω (J none) ħ S v w m)
    (hset : IsCurveSetting L e Ω J) (hJ : IsAlmostComplexStructure (J none))
    (hσ : σ.IsTamed (J none))
    (hΩσ : ∀ (x : X) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    {i : T.vertex} (hi : T.side i = univ) :
    IsSphere (J none) (T.component i) ∧
      σ.area (fun z : ℂ => T.component i (z : OnePoint ℂ)) univ =
        (energyOn Ω e (T.side i) (T.limit i) univ).toReal := by
  obtain ⟨hol, hE, hq⟩ := T.limit_spec hset.target.isClosedEmbedding.isInducing i
  rw [hi] at hol hE hq
  obtain ⟨u, hu, huv, hs, hA, h0⟩ := hset.exists_isSphere hJ hσ hΩσ hol hE
  rw [eq_of_tendsto_cocompact (Or.inl rfl) hu huv hq] at hs hA h0
  rw [T.component_univ hi, hi, hA, ENNReal.toReal_ofReal h0]
  exact ⟨hs, rfl⟩

end BubbleTree

end Symplectic.GromovCompactness
