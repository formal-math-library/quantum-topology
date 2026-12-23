/-
Every result of surgery on some of the null claspers is surgery on a full system of solid tori.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.TrivialState

/-!
# The states of a family of Y-claspers

For disjoint null claspers off a knot and a subset `S` of them, the state of `S` is the system of
six solid tori at each clasper: those of the clasper in `S`, and those of the trivial state
outside `S`.  All states share the leaves and the charts of the nodes.  The trivial states are
surgered away near the claspers, off the knot, so every result of simultaneous surgery on the
claspers in `S` is the result of the surgery along the state of `S`.

## Main definitions

* `SkeinStructure.NullType.stateTubes`: the solid tori of a state.

## Main results

* `SkeinStructure.NullType.exists_states`: the frames, and surgery along their states.
-/

open Set Function
open scoped Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- The solid tori of the state of `S`: at each clasper those of the clasper for a member of `S`
and those of the trivial state for the others. -/
def stateTubes {M : Type*} {m : ℕ} (node : Fin m → ℝ × ℂ → M)
    (leaf : Fin m → Fin 3 → ℝ × ℂ → M) (S : Finset (Fin m)) (x : Fin m × Fin 3 × Bool) :
    ℝ × ℂ → M :=
  stateTube (node x.1) (leaf x.1) (decide (x.1 ∈ S)) x.2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- Framed solid tori do not depend on the numbering. -/
theorem isFramedTubes_reindex {ι ι' : Type*} {κ : ι → ℝ × ℂ → M} (h : IsFramedTubes o κ)
    (e : ι' ≃ ι) : IsFramedTubes o fun x => κ (e x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨Finite.of_equiv _ e.symm, fun x => h2 _, fun x => h3 _, fun x x' q hq q' hq' =>
    (h4 _ _ q hq q' hq').trans (and_congr_left' e.injective.eq_iff)⟩

end General

/-- The solid tori of both states lie in every set which contains the charts. -/
theorem stateTube_mem {M : Type*} {node : ℝ × ℂ → M} {leaf : Fin 3 → ℝ × ℂ → M} {U : Set M}
    (hn : node '' nodeDomain ⊆ U) (hl : ∀ k, leaf k '' leafDomain ⊆ U) (act : Bool)
    (z : Fin 3 × Bool) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    stateTube node leaf act z (t, w) ∈ U := by
  obtain ⟨k, b⟩ := z
  obtain ⟨h1, h2⟩ := layeredTube_mem_nodeDomain k t hw
  cases b
  · cases act
    exacts [hn ⟨_, h1, rfl⟩, hn ⟨_, h2, rfl⟩]
  · exact hl k ⟨_, (stdTube_mem_leafDomain_of_norm_le_two t (by linarith)).1, rfl⟩


/-- The places of the solid tori: those outside `S`, then those in `S`. -/
def stateSplit {m : ℕ} (S : Finset (Fin m)) (β : Type*) :
    Fin m × β ≃ ({i // i ∉ S} × β) ⊕ (↥S × β) where
  toFun x := if h : x.1 ∈ S then Sum.inr (⟨x.1, h⟩, x.2) else Sum.inl (⟨x.1, h⟩, x.2)
  invFun := Sum.elim (fun y => (y.1.1, y.2)) fun y => (y.1.1, y.2)
  left_inv x := by
    by_cases h : x.1 ∈ S <;> simp [h]
  right_inv := by
    rintro (⟨⟨i, h⟩, b⟩ | ⟨⟨i, h⟩, b⟩) <;> simp [h]

/-- **The states.**  Disjoint null claspers off a knot have frames in disjoint open sets off the
knot such that all states are framed solid tori and every result of simultaneous surgery on a
subfamily is the result of the surgery along its state. -/
theorem exists_states {m : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {G : Fin m → GraphClasper (Manifold.sphereOrientation 3) K.carrier}
    (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsNullClasper K)
    (hd : Pairwise fun i i' => Disjoint (G i).carrier (G i').carrier) :
    ∃ (U : Fin m → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (node : Fin m → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (leaf : Fin m → Fin 3 → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (twist : Fin m → Fin 3 → Bool),
      (∀ i, IsOpen (U i)) ∧ (Pairwise fun i j => Disjoint (U i) (U j)) ∧ (∀ i t, K 0 t ∉ U i) ∧
      (∀ i, IsYFrame (Manifold.sphereOrientation 3) K.carrier (node i) (leaf i) (twist i)) ∧
      (∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i) ∧
      (∀ i k (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2),
        (∀ t, L 0 t = K 0 t) → (∀ t, L 1 t = leaf i k (stdTube (t, 0))) →
          L.sphereLinkingNumber 0 1 = 0) ∧
      (∀ S, IsFramedTubes (Manifold.sphereOrientation 3) (stateTubes node leaf S)) ∧
      ∀ (S : Finset (Fin m))
        (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        IsNullSurgeryResult K G S (Manifold.sphereOrientation 3) K' →
        ∃ (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (ν : Fin m × Fin 3 × Bool → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
          IsFramedSurgery (Manifold.sphereOrientation 3) (stateTubes node leaf S)
              (Manifold.sphereOrientation 3) f ν ∧
            (∀ t, K₁ 0 t = f (K 0 t)) ∧ K₁.IsotopicB K' := by
  have hdisk : ∀ i, (G i).numDiskLeaves = 0 := fun i => by
    obtain ⟨-, -, h⟩ := counts_of_isNullClasper (hG i)
    exact h
  obtain ⟨U, κ, hκ, hU, hK⟩ := exists_systems hdisk hd
  choose node leaf twist hF hn hl hlk e he using fun i => exists_isYFrame (hG i) (hκ i)
  choose νt ft St hSt hTt hEt using fun i => (hF i).exists_isSupportedExchange
  have hmem : ∀ i act z t (w : ℂ), ‖w‖ ≤ 1 → stateTube (node i) (leaf i) act z (t, w) ∈ U i :=
    fun i act z t w hw => stateTube_mem (hn i) (hl i) act z t hw
  have hStU : ∀ i, St i ⊆ U i := fun i =>
    (hSt i).trans (union_subset (hn i) (iUnion_subset (hl i)))
  have hTon : ∀ i, IsFramedTubes (Manifold.sphereOrientation 3)
      (stateTube (node i) (leaf i) true) := fun i =>
    isFramedTubes_congr (isFramedTubes_reindex (hκ i).isFramedTubes (e i))
      fun z t w hw => (he i z t w hw).symm
  have hT : ∀ S, IsFramedTubes (Manifold.sphereOrientation 3) (stateTubes node leaf S) := by
    intro S
    have hi : ∀ i, IsFramedTubes (Manifold.sphereOrientation 3)
        (stateTube (node i) (leaf i) (decide (i ∈ S))) := fun i => by
      cases decide (i ∈ S)
      exacts [hTt i, hTon i]
    exact isFramedTubes_reindex (isFramedTubes_sigma hi (fun i => hmem i _) hU)
      (Equiv.sigmaEquivProd (Fin m) (Fin 3 × Bool)).symm
  refine ⟨U, node, leaf, twist, fun i => (hκ i).isOpen, hU, hK, hF, fun i => ⟨hn i, hl i⟩, hlk, hT,
    fun S K' hres => ?_⟩
  obtain ⟨g, ν, K₁, hg, hK₁, hiso⟩ := exists_isFramedSurgery_systems hκ hU hK hres
  -- the claspers in the subfamily
  have hon : IsTubeExchange (Manifold.sphereOrientation 3)
      (fun x : ↥S × Fin 3 × Bool => stateTube (node x.1) (leaf x.1) true x.2)
      (fun x => ν ⟨x.1, e x.1 x.2⟩) g :=
    (IsTubeExchange.reindex ((Equiv.sigmaEquivProd (↥S) (Fin 3 × Bool)).symm.trans
      (Equiv.sigmaCongrRight fun i : S => e i)) hg.2).congr_tube
        fun x t w hw => (he x.1 x.2 t w hw.le).symm
  have hTS : IsFramedTubes (Manifold.sphereOrientation 3)
      (fun x : ↥S × Fin 3 × Bool => stateTube (node x.1) (leaf x.1) true x.2) :=
    isFramedTubes_congr (isFramedTubes_reindex hg.1 ((Equiv.sigmaEquivProd (↥S)
      (Fin 3 × Bool)).symm.trans (Equiv.sigmaCongrRight fun i : S => e i)))
      fun x t w hw => (he x.1 x.2 t w hw).symm
  -- the others
  obtain ⟨ν₀, f₀, hoff⟩ := exists_isSupportedExchange_family
    (ι := {i // i ∉ S}) (κ := fun i => stateTube (node i.1) (leaf i.1) false)
    (fun i => hEt i.1) fun i j hij b t w hw h => disjoint_left.1
      (hU fun h' => hij (Subtype.ext h')) (hStU _ h) (hmem _ _ b t w hw.le)
  have hS₀ : ∀ p, p ∈ ⋃ i : {i // i ∉ S}, St i.1 → ∃ i, i ∉ S ∧ p ∈ U i := fun p hp => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact ⟨i.1, i.2, hStU _ hi⟩
  have hboth := hoff.exchange.comp hon hoff.isClosed_cores hTS.isCompact_tubeCores.isClosed
    hoff.apply_of_notMem (fun x t => hoff.tube_mem x t 0 (by simp))
    (fun x q hq => hoff.nu_mem x hq)
    (fun y t w hw h => by
      obtain ⟨i, hi, hp⟩ := hS₀ _ h
      exact disjoint_left.1 (hU fun h' : i = y.1.1 => hi (h' ▸ y.1.2)) hp
        (hmem _ true y.2 t w hw.le))
    (fun y t w hw h0 => hTS.notMem_tubeCores y t h0 hw.le)
  refine ⟨g ∘ f₀, _, K₁, ⟨hT S, (hboth.reindex (stateSplit S _)).congr_tube fun x t w _ => ?_⟩,
    fun t => ?_, hiso⟩
  · by_cases hx : x.1 ∈ S <;> simp [stateTubes, stateSplit, hx]
  · rw [hK₁, comp_apply, hoff.apply_of_notMem _ fun h => ?_]
    obtain ⟨i, -, hi⟩ := hS₀ _ h
    exact hK i t hi

end SkeinStructure.NullType

end
