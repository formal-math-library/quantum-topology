/-
Meridians and parallels of the framed link of a clasper under homomorphisms of its group.
-/
import Canon.Lemmas.Clasper.SurgeryHomology
import Canon.Lemmas.StatementNotions.NullType.LeafLoop

/-!
# Killing the meridians and the parallels of a clasper

The result of surgery on a clasper has a fundamental group in which the parallels of the framed
link of the clasper die, in the group of the manifold its meridians die.  Here are the two
relations between these conditions that hold for every connected clasper without disk-leaves.

## Main results

* `StatementNotions.NullType.killsLoop_parallel`: if the leaves are null-homologous, a homomorphism
  with commutative image that kills the meridians kills the parallels.
* `StatementNotions.NullType.killsLoop_meridian`: a homomorphism that kills the meridians and the
  parallels at the nodes kills the meridians at the leaves.
-/

open Set Clasper FundamentalGroup
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.NullType

/-- A homomorphism with commutative image is trivial on the commutator subgroup. -/
theorem apply_eq_one_of_mem_commutator {G C : Type*} [Group G] [Group C] {ψ : G →* C}
    (hψ : ∀ g g', ψ g * ψ g' = ψ g' * ψ g) {g : G} (hg : g ∈ commutator G) : ψ g = 1 := by
  have h : commutator G ≤ ψ.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hψ a b
  exact h hg

/-! ### From the inner parallel at a leaf to the circle round the hole -/

/-- A family of closed curves in the model of a leaf, from the inner parallel of the solid torus to
the circle of radius `3 / 4` round the hole. -/
def leafSlide (u : ℝ) (z : Circle) : ℝ × ℂ :=
  ((1 - u) * (stdTube ((z : ℂ).arg, -1)).1,
    ((1 - u : ℝ) : ℂ) + ((39 / 20 * (1 - u) + 3 / 4 * u : ℝ) : ℂ) * z)

/-- The family is continuous. -/
theorem continuous_leafSlide : Continuous fun p : ℝ × Circle => leafSlide p.1 p.2 := by
  have h : Continuous fun p : ℝ × Circle => stdTube (((p.2 : Circle) : ℂ).arg, -1) :=
    continuous_stdTube_arg continuous_snd continuous_const
  exact ((continuous_const.sub continuous_fst).mul (continuous_fst.comp h)).prodMk (by fun_prop)

/-- The family starts with the inner parallel. -/
theorem leafSlide_zero (z : Circle) : leafSlide 0 z = stdTube ((z : ℂ).arg, -1) := by
  refine Prod.ext (by simp [leafSlide]) ?_
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  simp only [leafSlide, stdTube, h]
  norm_num

/-- The family ends with the circle round the hole. -/
theorem leafSlide_one (t : ℝ) : leafSlide 1 (Circle.exp t) = leafCircle t := by
  simp [leafSlide, leafCircle, Circle.coe_exp]

/-- The family stays in the domain of the chart of a leaf. -/
theorem leafSlide_mem_leafDomain {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (z : Circle) :
    leafSlide u z ∈ leafDomain := by
  have hh := abs_le.1 (stdTube_bounds (z : ℂ).arg (w := -1) (by simp)).1
  have hz : ‖((39 / 20 * (1 - u) + 3 / 4 * u : ℝ) : ℂ) * z‖ = 39 / 20 * (1 - u) + 3 / 4 * u := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hu : ‖((1 - u : ℝ) : ℂ)‖ = 1 - u := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨Or.inl ⟨?_, (norm_add_le _ _).trans_lt (by rw [hz, hu]; linarith)⟩, ?_⟩
  · show |(1 - u) * _| < 1
    rw [abs_lt]
    constructor <;> nlinarith
  · have h := norm_sub_norm_le (((39 / 20 * (1 - u) + 3 / 4 * u : ℝ) : ℂ) * (z : ℂ))
      (-((1 - u : ℝ) : ℂ))
    rw [norm_neg, hz, hu, sub_neg_eq_add, add_comm (_ * (z : ℂ))] at h
    exact lt_of_lt_of_le (by linarith) h

/-! ### Meridians and parallels -/

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The leaves of an atlas of star charts are null-homologous: the loops round their holes lie in
the commutator subgroup of the fundamental group. -/
def HasNullLeaves (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) : Prop :=
  ∀ (l : Fin nl) (ℓ : C(Circle, M)), (∀ t : ℝ, ℓ (Circle.exp t) = χ (Sum.inl l) (leafCircle t)) →
    ∀ (x : M) (g : FundamentalGroup M x), RepresentsLoop g ℓ → g ∈ commutator (FundamentalGroup M x)

variable [PathConnectedSpace M] (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {c : ℕ}
  {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) (e : Fin c ≃ Fin ne × Bool)
  (hT : ∀ (j : Fin c) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ), e j = ends x →
    ‖w‖ ≤ 1 → T j (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))

omit [PathConnectedSpace M] in
include h hT in
/-- The parallel of a component at a leaf is freely homotopic in the manifold to the circle round
the hole of the leaf. -/
theorem exists_homotopic_leafCircle {j : Fin c} {l : Fin nl} (hj : e j = ends (Sum.inl l))
    {ℓ : C(Circle, L.complementOf ∅)} (hℓ : ∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) :
    ∃ ℓ' : C(Circle, L.complementOf ∅), ℓ.Homotopic ℓ' ∧
      ∀ t : ℝ, (ℓ' (Circle.exp t) : M) = χ (Sum.inl l) (leafCircle t) := by
  have hmem : ∀ p : M, p ∈ L.complementOf ∅ := fun p =>
    (L.mem_complementOf ∅ p).2 fun i hi => absurd hi (Finset.notMem_empty i)
  have hc : Continuous fun p : I × Circle => χ (Sum.inl l) (leafSlide p.1 p.2) :=
    (h.1 (Sum.inl l)).continuousOn.comp_continuous
      (continuous_leafSlide.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)) fun p => leafSlide_mem_leafDomain p.1.2.1 p.1.2.2 p.2
  let F : C(I × Circle, L.complementOf ∅) := ⟨fun p => ⟨_, hmem _⟩, hc.subtype_mk _⟩
  refine ⟨F.comp ⟨fun z => (1, z), by fun_prop⟩, ?_, fun t =>
    congrArg (χ (Sum.inl l)) (leafSlide_one t)⟩
  refine (homotopic_parallel_neg T ∅ j hℓ (ℓ' := F.comp ⟨fun z => (0, z), by fun_prop⟩)
    fun z => ?_).trans ⟨{
      toContinuousMap := F
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }⟩
  show χ (Sum.inl l) (leafSlide ((0 : I) : ℝ) z) = _
  rw [hT j (Sum.inl l) _ (-1) hj (by simp), Icc.coe_zero, leafSlide_zero]
  exact congrArg _ (slotRot_zero_apply _).symm

include h hT in
/-- A homomorphism that kills the meridians kills the parallels at the nodes, which contract in the
chart of the node. -/
theorem killsLoop_parallel_node {b : L.complementOf Finset.univ} {C : Type*} [Group C]
    {ψ : FundamentalGroup (L.complementOf Finset.univ) b →* C}
    (hm : ∀ j, KillsLoop ψ (T.meridianOf Finset.univ j)) {j : Fin c} {v : Fin nn} {k : Fin 3}
    (hj : e j = ends (Sum.inr (Sum.inr (v, k)))) {ℓ : C(Circle, L.complementOf Finset.univ)}
    (hℓ : ∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) : KillsLoop ψ ℓ := by
  obtain ⟨ψ', rfl⟩ := T.exists_monoidHom_comp_map_inclusionOf (Finset.empty_subset Finset.univ) ψ
    fun i _ _ => hm i
  refine KillsLoop.comp_map _ (killsLoop_of_nullhomotopic _ (nullhomotopic_complementOf_empty
    (H := fun p => χ (Sum.inr (Sum.inr v))
      ((1 - (p.1 : ℝ)) • slotRot k (stdTube (((p.2 : Circle) : ℂ).arg, 1)))) ?_ ?_ ?_))
  · refine (h.1 (Sum.inr (Sum.inr v))).continuousOn.comp_continuous ?_ fun p => ?_
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((contDiff_slotRot k).continuous.comp
          (continuous_stdTube_arg continuous_snd continuous_const))
    · have hmem : slotRot k (stdTube (((p.2 : Circle) : ℂ).arg, 1)) ∈ nodeDomain :=
        slotRot_stdTube_mem_chartDomain_of_norm_le_two (nl := nl) (nd := nd)
          (Sum.inr (Sum.inr (v, k))) _ (by simp)
      exact smul_mem_nodeDomain hmem (sub_nonneg.2 p.1.2.2) (by linarith [p.1.2.1])
  · intro z
    show χ (Sum.inr (Sum.inr v)) ((1 - ((0 : unitInterval) : ℝ)) •
      slotRot k (stdTube (((z : Circle) : ℂ).arg, 1))) = (ℓ z : M)
    rw [hℓ z, hT j _ _ 1 hj (by simp)]
    simp [endConstituent, endSlot]
  · intro z
    simp

include h hT in
/-- **Null leaves: killing the meridians kills the parallels.**  If the leaves are null-homologous
and there are no disk-leaves, a homomorphism with commutative image that kills the meridians of the
framed link of the clasper kills its parallels. -/
theorem killsLoop_parallel (hd : nd = 0) (hχ : HasNullLeaves χ) {b : L.complementOf Finset.univ}
    {C : Type*} [Group C] {ψ : FundamentalGroup (L.complementOf Finset.univ) b →* C}
    (hψ : ∀ g g', ψ g * ψ g' = ψ g' * ψ g)
    (hm : ∀ j, KillsLoop ψ (T.meridianOf Finset.univ j)) (j : Fin c)
    {ℓ : C(Circle, L.complementOf Finset.univ)}
    (hℓ : ∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) : KillsLoop ψ ℓ := by
  rcases hx : ends.symm (e j) with l | d | ⟨v, k⟩
  · obtain ⟨ψ', rfl⟩ := T.exists_monoidHom_comp_map_inclusionOf (Finset.empty_subset Finset.univ) ψ
      fun i _ _ => hm i
    have hj : e j = ends (Sum.inl l) := by rw [← hx, ends.apply_symm_apply]
    obtain ⟨ℓ', hhom, hℓ'⟩ := exists_homotopic_leafCircle h T e hT hj
      (ℓ := (L.inclusionOf (Finset.empty_subset Finset.univ)).comp ℓ) hℓ
    refine KillsLoop.comp_map _ (KillsLoop.of_homotopic ?_ hhom.symm)
    let Ψ : L.complementOf ∅ ≃ₜ M :=
      (Homeomorph.setCongr L.coe_complementOf_empty).trans (Homeomorph.Set.univ M)
    obtain ⟨ψ'', rfl⟩ := exists_monoidHom_comp_map_homeomorph Ψ ψ'
    refine KillsLoop.comp_map _ fun g hg =>
      apply_eq_one_of_mem_commutator (fun g₁ g₂ => ?_)
        (hχ l ((Ψ : C(L.complementOf ∅, M)).comp ℓ') (fun t => hℓ' t) _ g hg)
    obtain ⟨g₁, rfl⟩ := (map_homeomorph_bijective Ψ _).2 g₁
    obtain ⟨g₂, rfl⟩ := (map_homeomorph_bijective Ψ _).2 g₂
    obtain ⟨g₁, rfl⟩ := T.map_inclusionOf_surjective (Finset.empty_subset Finset.univ) b g₁
    obtain ⟨g₂, rfl⟩ := T.map_inclusionOf_surjective (Finset.empty_subset Finset.univ) b g₂
    exact hψ g₁ g₂
  · exact (hd ▸ d).elim0
  · exact killsLoop_parallel_node h T e hT hm (by rw [← hx, ends.apply_symm_apply]) hℓ

/-- In a connected clasper with a node and without disk-leaves, the edge of a leaf ends at a
node. -/
theorem exists_ends_node (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 0 < nn)
    (l : Fin nl) : ∃ v k,
      ends (Sum.inr (Sum.inr (v, k))) = ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2) := by
  obtain ⟨v, k, hvk⟩ := exists_node_of_connected_incidenceGraph hcon hd hn l
    (y := ends.symm ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2)) (by simp) fun h' => by
      have := congrArg (fun y => (ends y).2) h'
      simp at this
  exact ⟨v, k, by rw [← hvk, ends.apply_symm_apply]⟩

include h hT in
/-- **The meridian at a leaf.**  If the edge of a leaf ends at a node and there are no disk-leaves, a
homomorphism that kills the meridians at the nodes and the parallel at this end of the edge kills
the meridian at the leaf. -/
theorem killsLoop_meridian_leaf (hd : nd = 0) {b : L.complementOf Finset.univ} {C : Type*} [Group C]
    {ψ : FundamentalGroup (L.complementOf Finset.univ) b →* C}
    (hm : ∀ j v k, e j = ends (Sum.inr (Sum.inr (v, k))) →
      KillsLoop ψ (T.meridianOf Finset.univ j)) {l : Fin nl} {v : Fin nn} {k : Fin 3}
    (hvk : ends (Sum.inr (Sum.inr (v, k))) = ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2))
    (hp : ∀ j, e j = ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2) →
      ∀ ℓ : C(Circle, L.complementOf Finset.univ),
        (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → KillsLoop ψ ℓ) {j : Fin c}
    (hj : e j = ends (Sum.inl l)) : KillsLoop ψ (T.meridianOf Finset.univ j) := by
  classical
  have : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  -- fill in the components at the nodes
  let S : Finset (Fin c) := Finset.univ.filter fun i => ∃ l : Fin nl, e i = ends (Sum.inl l)
  have hS : ∀ i, i ∈ S ↔ ∃ l : Fin nl, e i = ends (Sum.inl l) := fun i => by simp [S]
  obtain ⟨ψ₁, rfl⟩ := T.exists_monoidHom_comp_map_inclusionOf (Finset.subset_univ S) ψ
    fun i _ hi => by
      rcases hy : ends.symm (e i) with l' | d | ⟨v', k'⟩
      · exact absurd ((hS i).2 ⟨l', by rw [← hy, ends.apply_symm_apply]⟩) hi
      · exact (hd ▸ d).elim0
      · exact hm i v' k' (by rw [← hy, ends.apply_symm_apply])
  obtain ⟨lam, mu, hlam, hmu, hhom⟩ :=
    h.exists_homotopic_parallel_meridian T e hT v k S fun i hi => (hS i).1 hi
  obtain ⟨par, hpar⟩ := Manifold3.exists_parallel_complementOf_univ T
    (e.symm (ends (Sum.inr (Sum.inr (v, k))))) one_ne_zero
  have h1 : KillsLoop ψ₁ ((L.inclusionOf (Finset.subset_univ S)).comp par) :=
    KillsLoop.of_comp_map _ (hp _ ((e.apply_symm_apply _).trans hvk) par hpar)
  have h2 : ((L.inclusionOf (Finset.subset_univ S)).comp par).Homotopic lam :=
    homotopic_parallel_neg T S _ (fun z => hpar z) hlam
  have hj' : e.symm ((ends (Sum.inr (Sum.inr (v, k)))).1,
      !(ends (Sum.inr (Sum.inr (v, k)))).2) = j := by
    rw [hvk, Bool.not_not, ← hj, e.symm_apply_apply]
  rw [hj'] at hmu
  exact KillsLoop.comp_map _ (Manifold3.killsLoop_meridianOf_of_coe_eq T j
    ((h1.of_homotopic h2).of_homotopic hhom) hmu)

include h hT in
/-- **Killing the nodes kills the leaves.**  In a connected clasper with a node and without
disk-leaves, a homomorphism that kills the meridians and the parallels of the components at the
nodes kills all meridians. -/
theorem killsLoop_meridian (hcon : (incidenceGraph ends).Connected) (hd : nd = 0) (hn : 0 < nn)
    {b : L.complementOf Finset.univ} {C : Type*} [Group C]
    {ψ : FundamentalGroup (L.complementOf Finset.univ) b →* C}
    (hm : ∀ j v k, e j = ends (Sum.inr (Sum.inr (v, k))) →
      KillsLoop ψ (T.meridianOf Finset.univ j))
    (hp : ∀ j v k, e j = ends (Sum.inr (Sum.inr (v, k))) →
      ∀ ℓ : C(Circle, L.complementOf Finset.univ),
        (∀ z : Circle, (ℓ z : M) = T j ((z : ℂ).arg, 1)) → KillsLoop ψ ℓ) (j : Fin c) :
    KillsLoop ψ (T.meridianOf Finset.univ j) := by
  rcases hx : ends.symm (e j) with l | d | ⟨v, k⟩
  · obtain ⟨v, k, hvk⟩ := exists_ends_node hcon hd hn l
    exact killsLoop_meridian_leaf h T e hT hd hm hvk (fun i hi => hp i v k (hi.trans hvk.symm))
      (by rw [← hx, ends.apply_symm_apply])
  · exact (hd ▸ d).elim0
  · exact hm j v k (by rw [← hx, ends.apply_symm_apply])

end StatementNotions.NullType

end
