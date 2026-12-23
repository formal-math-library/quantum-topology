/-
The positive orderings of a smoothly triangulated surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.LiftedOrderings
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Coherence

/-!
# Positive orderings of a triangulated surface

The positive orderings of a smoothly triangulated oriented surface pick one of the two cyclic
orders of every triangle.  They are carried from one triangulated manifold to another by two
maps of a third one which preserve orientation at the points over the open simplex.

## Main results

* `isTriangleOrder_of_isSmoothlyOrientable`: the cyclic order of every triangle.
* `isPositiveOrdering_transfer`: the carried orderings.
-/

open Set Function Module TuraevViro
open scoped Manifold ContDiff Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Three vertices in a row have the set of the three. -/
theorem image_vecThree {α : Type*} [DecidableEq α] (a b c : α) :
    Finset.univ.image ![a, b, c] = {a, b, c} := by
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

/-- The positive orderings of a smooth triangulation of an oriented surface pick one cyclic order
of every triangle. -/
theorem isTriangleOrder_of_isSmoothlyOrientable {o : Manifold.Orientation I M}
    {T : TriangulationB M} (h : T.IsSmoothlyOrientable o id 2) :
    Surfaces.IsTriangleOrder T.complex.toPreAbstractSimplicialComplex
      {s | T.IsPositiveOrdering o s} := by
  have hodd : ∀ a b c : Fin T.numVertices, ![a, c, b] = ![a, b, c] ∘ Equiv.swap 1 2 :=
    fun a b c => funext fun i => by fin_cases i <;> rfl
  refine ⟨fun a b c hp => ?_, fun a b c hp => ?_, fun a b c hab hac hbc hf => ?_,
    fun a b c hp hq => ?_⟩
  · have e : ![b, c, a] = ![a, b, c] ∘ finRotate 3 := funext fun i => by fin_cases i <;> rfl
    rw [e]
    exact (TriangulationB.IsPositiveOrderingOver.comp_perm hp _).1 (by decide)
  · obtain ⟨hi, hs, -⟩ := hp
    rw [image_vecThree] at hs
    exact ⟨fun he => absurd (@hi 0 1 he) (by decide), fun he => absurd (@hi 0 2 he) (by decide),
      fun he => absurd (@hi 1 2 he) (by decide), hs⟩
  · obtain ⟨v, hv, hvp⟩ := (h _ hf).2 (Finset.card_eq_three.2 ⟨_, _, _, hab, hac, hbc, rfl⟩)
    have hτ : ∀ i, ∃ j, v j = ![a, b, c] i := fun i => by
      have : ![a, b, c] i ∈ Finset.univ.image v := by
        rw [hv, ← image_vecThree]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
      exact ⟨j, hj⟩
    choose τ hτ using hτ
    have hτi : Injective τ := fun i i' hii => by
      have h3 : (Finset.univ.image ![a, b, c]).card = (Finset.univ : Finset (Fin 3)).card := by
        rw [image_vecThree, Finset.card_eq_three.2 ⟨_, _, _, hab, hac, hbc, rfl⟩]
        rfl
      exact Finset.card_image_iff.1 h3 (Finset.mem_coe.2 (Finset.mem_univ i))
        (Finset.mem_coe.2 (Finset.mem_univ i')) (by rw [← hτ, ← hτ, hii])
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
    · exact Or.inl ((funext hτ : v ∘ σ = ![a, b, c]) ▸
        (TriangulationB.IsPositiveOrderingOver.comp_perm hvp σ).1 hsign)
    · refine Or.inr ?_
      have e : v ∘ (σ * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) = ![a, c, b] := by
        rw [hodd, ← (funext hτ : v ∘ σ = ![a, b, c])]
        rfl
      exact e ▸ (TriangulationB.IsPositiveOrderingOver.comp_perm hvp _).1
        (by rw [Equiv.Perm.sign_mul, hsign, Equiv.Perm.sign_swap (by decide)]; rfl)
  · refine not_isPositiveOrderingOver_neg (fun _ _ _ _ he => he) hq ?_
    rw [hodd]
    exact (TriangulationB.IsPositiveOrderingOver.comp_perm hp _).2
      (Equiv.Perm.sign_swap (by decide))

variable {M' L : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  [TopologicalSpace L] [ChartedSpace H L] [IsManifold I 1 L]
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}
  {oL : Manifold.Orientation I L} {T : TriangulationB M} {T' : TriangulationB M'} {d : ℕ}
  [NeZero d]

/-- **A positive ordering is carried over** by a local diffeomorphism `α` and a map `β` which
preserve orientation at the points over the open simplex and give its points in the two spaces. -/
theorem isPositiveOrdering_transfer {α : L → M} {β : L → M'} (hα : Injective α)
    {s : Fin (d + 1) → Fin T.numVertices} {s' : Fin (d + 1) → Fin T'.numVertices}
    (hs' : Injective s') (hmem' : Finset.univ.image s' ∈ T'.faces)
    (hgood : ∀ (t : TriangulationB.openSimplex d) hy hy', ∃ w : L,
      α w = T.toHomeomorph ⟨(stdSimplex.map s (TriangulationB.barycentric t) :
        Fin T.numVertices → ℝ), hy⟩ ∧
      β w = T'.toHomeomorph ⟨(stdSimplex.map s' (TriangulationB.barycentric t) :
        Fin T'.numVertices → ℝ), hy'⟩ ∧
      (IsLocalDiffeomorphAt I I ∞ α w ∧ oL.PreservesAt o α w) ∧
      IsLocalDiffeomorphAt I I ∞ β w ∧ oL.PreservesAt o' β w)
    (h : T.IsPositiveOrdering o s) : T'.IsPositiveOrdering o' s' := by
  obtain ⟨-, hs, F, hF, hFp⟩ := h
  choose G hGα hGβ hαd hβd using fun t => hgood t
    (T.complex.map_mem_realization s hs (fun j => Finset.mem_image_of_mem s (Finset.mem_univ j)) _)
    (T'.complex.map_mem_realization s' hmem'
      (fun j => Finset.mem_image_of_mem s' (Finset.mem_univ j)) _)
  have hαF : ∀ t, α (G t) = F t := fun t => (hGα t).trans (hF t).symm
  refine ⟨hs', hmem', β ∘ G, fun t => hGβ t, fun t => ?_⟩
  obtain ⟨⟨Ψ, hxΨ, hΨ⟩, hαo⟩ := hαd t
  have hαmd : MDifferentiableAt I I α (G t) := (hαd t).1.mdifferentiableAt (by simp)
  have hFd : MDifferentiableAt _ I F t := mdifferentiableAt_of_preservesAt (hFp t)
  have hFt : F t ∈ Ψ.target := by
    rw [← hαF t, hΨ hxΨ]
    exact Ψ.map_source' hxΨ
  have hev : G =ᶠ[𝓝 t] Ψ.symm ∘ F := by
    filter_upwards [hFd.continuousAt.preimage_mem_nhds (Ψ.open_target.mem_nhds hFt)] with u hu
    refine hα ((hαF u).trans ?_)
    exact ((Ψ.right_inv' hu).symm.trans (hΨ (Ψ.map_target' hu)).symm)
  have hΨd : MDifferentiableAt I I Ψ.symm (F t) :=
    (Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hFt)).mdifferentiableAt (by simp)
  have hGd : MDifferentiableAt _ I G t := (hΨd.comp t hFd).congr_of_eventuallyEq hev
  have hG : ((Manifold.Orientation.euclidean d).restrictOpens
      (TriangulationB.openSimplex d)).PreservesAt oL G t :=
    Manifold.Orientation.PreservesAt.of_comp_left (g := α) hαo
      ((hFp t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => (hαF u).symm)) hαmd hGd
  exact (hβd t).2.comp hG ((hβd t).1.mdifferentiableAt (by simp)) hGd

end ShortProofs.TuraevViroExtended
