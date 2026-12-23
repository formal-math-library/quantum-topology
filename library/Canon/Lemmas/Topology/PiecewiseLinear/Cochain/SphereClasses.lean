/-
Second cohomology of complexes homeomorphic to the boundary of a 4-simplex or a tetrahedron.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Invariance

/-!
# Classes of spheres

A cocycle of degree two on a 3-sphere is a coboundary.  On a 2-sphere the classes form a line, so
a function of cocycles that kills coboundaries and is not zero detects the coboundaries.

## Main results

* `SimplicialCochain.exists_linearEquiv_cohomology`: homeomorphic polyhedra have equal classes.
* `SimplicialCochain.mem_coboundaries_of_three_sphere`: the 3-sphere.
* `SimplicialCochain.mem_coboundaries_of_two_sphere`: the 2-sphere.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex

namespace SimplicialCochain

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {L : SimplicialComplex ℝ E} {M : SimplicialComplex ℝ F}

/-- Homeomorphic finite polyhedra have equal cohomology. -/
theorem exists_linearEquiv_cohomology (hL : L.faces.Finite) (hM : M.faces.Finite) {h : E → F}
    {h' : F → E} (hc : ContinuousOn h L.space) (hc' : ContinuousOn h' M.space)
    (hh : Set.MapsTo h L.space M.space) (hh' : Set.MapsTo h' M.space L.space)
    (hinv : Set.LeftInvOn h' h L.space) (hinv' : Set.LeftInvOn h h' M.space) (n : ℕ) :
    Nonempty (cohomology L ⊥ n ≃ₗ[ℝ] cohomology M ⊥ n) := by
  obtain ⟨δ, hδ, hf⟩ := exists_isApproximation hM (isCompact_space hL) hc hh
  obtain ⟨L₂, ⟨N, w, hw, hsub, hN, -, hwbij⟩, hL₂, hsp, -, hsmall⟩ :=
    exists_small_subdivision (IsClassSubdivision L ⊥ n)
      (fun _ h a b θ hab h0 h1 => h.splitEdge a b θ hab h0 h1) hL
      (isClassSubdivision_self (Set.empty_subset _)) hδ
  obtain ⟨f, hf⟩ := hf L₂ hsp.le hsmall
  have hN' : N.space = ∅ := hN.trans (Set.eq_empty_of_forall_notMem fun x hx =>
    let ⟨_, hs, _⟩ := mem_space_iff.1 hx
    (hs : _ ∈ (∅ : Set (Finset E))).elim)
  have hM' : (⊥ : SimplicialComplex ℝ F).space = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
    let ⟨_, hs, _⟩ := mem_space_iff.1 hx
    (hs : _ ∈ (∅ : Set (Finset F))).elim
  have hfbij := bijective_map_of_isApproximation (n := n) (L := N) (L' := (⊥ : SimplicialComplex ℝ F))
    hL₂ hM hsub (Set.empty_subset _) (hsp.symm ▸ hc) hc' (hsp.symm ▸ hh) (hsp.symm ▸ hh')
    (hsp.symm ▸ hinv) hinv' (fun x hx => by simp [hN'] at hx)
    (fun x hx => (hM' ▸ hx : x ∈ (∅ : Set F)).elim) hf
  exact ⟨(LinearEquiv.ofBijective _ hwbij).trans (LinearEquiv.ofBijective _ hfbij).symm⟩

variable {V : Finset F} (hV : ∀ s, s ∈ M.faces ↔ s.Nonempty ∧ s ⊆ V ∧ s ≠ V)
include hV

/-- On the proper faces of a simplex a cochain with coboundary zero at all tuples of its vertices
is a coboundary. -/
theorem mem_coboundaries_of_coboundary_eq_zero {z : F} (hz : z ∈ V) {ψ : (Fin 3 → F) → ℝ}
    (hψ : ψ ∈ cocycles M ⊥ 2)
    (h0 : ∀ u : Fin 4 → F, (∀ i, u i ∈ V) → coboundary F 2 ψ u = 0) :
    ψ ∈ coboundaries M ⊥ 1 := by
  classical
  refine ⟨fun y => if M.IsOrderedFace y then ψ (Fin.cons z y) else 0,
    ⟨(hψ.1.1.cons z).indicator isOrderedFace_comp_perm, fun y hy => if_neg hy,
      fun _ hy => hy.2.elim⟩, fun v hv => ?_⟩
  have hcons := coboundary_cons ψ z v
  rw [h0 _ fun i => Fin.cases (by simpa using hz)
    (fun k => by simpa using ((hV _).1 hv.2).2.1 (mem_image_of_mem v (mem_univ k))) i] at hcons
  rw [eq_of_sub_eq_zero hcons.symm, coboundary_apply, coboundary_apply]
  exact sum_congr rfl fun i _ => by
    rw [if_pos (isOrderedFace_comp hv Fin.succAbove_right_injective)]

/-- **The 3-sphere.** A cocycle on a complex homeomorphic to the proper faces of a 4-simplex is a
coboundary. -/
theorem mem_coboundaries_of_three_sphere (hL : L.faces.Finite) (hcard : V.card = 5) {h : E → F}
    {h' : F → E} (hc : ContinuousOn h L.space) (hc' : ContinuousOn h' M.space)
    (hh : Set.MapsTo h L.space M.space) (hh' : Set.MapsTo h' M.space L.space)
    (hinv : Set.LeftInvOn h' h L.space) (hinv' : Set.LeftInvOn h h' M.space)
    {ψ : (Fin 3 → E) → ℝ} (hψ : ψ ∈ cocycles L ⊥ 2) : ψ ∈ coboundaries L ⊥ 1 := by
  classical
  obtain ⟨z, hz⟩ := card_pos.1 (by rw [hcard]; norm_num : 0 < V.card)
  have hM : M.faces.Finite :=
    V.powerset.finite_toSet.subset fun s hs => mem_powerset.2 ((hV s).1 hs).2.1
  obtain ⟨e⟩ := exists_linearEquiv_cohomology hL hM hc hc' hh hh' hinv hinv' 1
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (e (Submodule.Quotient.mk ⟨ψ, hψ⟩))
  have haB : a.1 ∈ coboundaries M ⊥ 1 :=
    mem_coboundaries_of_coboundary_eq_zero hV hz a.2 fun u hu => by
      by_cases hi : Function.Injective u
      · refine a.2.2 u ⟨hi, (hV _).2 ⟨univ_nonempty.image _, ?_, fun he => ?_⟩⟩
        · exact image_subset_iff.2 fun i _ => hu i
        · have := congrArg card he
          rw [card_image_of_injective _ hi, hcard] at this
          simp at this
      · exact a.2.1.1.coboundary.eq_zero hi
  rw [(Submodule.Quotient.mk_eq_zero _).2 (show a ∈ (coboundaries M ⊥ 1).comap
    (cocycles M ⊥ 2).subtype from haB), eq_comm, LinearEquiv.map_eq_zero_iff] at ha
  have := (Submodule.Quotient.mk_eq_zero _).1 ha
  exact this

/-- **The 2-sphere.** On a complex homeomorphic to the proper faces of a tetrahedron a linear
function of cocycles that kills coboundaries and is not zero detects them. -/
theorem mem_coboundaries_of_two_sphere (hL : L.faces.Finite) (hcard : V.card = 4) {h : E → F}
    {h' : F → E} (hc : ContinuousOn h L.space) (hc' : ContinuousOn h' M.space)
    (hh : Set.MapsTo h L.space M.space) (hh' : Set.MapsTo h' M.space L.space)
    (hinv : Set.LeftInvOn h' h L.space) (hinv' : Set.LeftInvOn h h' M.space)
    {Λ : ((Fin 3 → E) → ℝ) →ₗ[ℝ] ℝ}
    (hΛ : ∀ d ∈ cocycles L ⊥ 2, d ∈ coboundaries L ⊥ 1 → Λ d = 0)
    {ψ₀ : (Fin 3 → E) → ℝ} (hψ₀ : ψ₀ ∈ cocycles L ⊥ 2) (hne : Λ ψ₀ ≠ 0)
    {ψ : (Fin 3 → E) → ℝ} (hψ : ψ ∈ cocycles L ⊥ 2) (h0 : Λ ψ = 0) :
    ψ ∈ coboundaries L ⊥ 1 := by
  classical
  obtain ⟨z, hz⟩ := card_pos.1 (by rw [hcard]; norm_num : 0 < V.card)
  have hM : M.faces.Finite :=
    V.powerset.finite_toSet.subset fun s hs => mem_powerset.2 ((hV s).1 hs).2.1
  obtain ⟨e⟩ := exists_linearEquiv_cohomology hL hM hc hc' hh hh' hinv hinv' 1
  obtain ⟨a₀, ha₀⟩ := Submodule.Quotient.mk_surjective _ (e (Submodule.Quotient.mk ⟨ψ₀, hψ₀⟩))
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (e (Submodule.Quotient.mk ⟨ψ, hψ⟩))
  let u₀ : Fin 4 → F := fun i => (V.equivFinOfCardEq hcard).symm i
  have hexact : ∀ b : cocycles M ⊥ 2, coboundary F 2 b.1 u₀ = 0 → b.1 ∈ coboundaries M ⊥ 1 :=
    fun b hb => mem_coboundaries_of_coboundary_eq_zero hV hz b.2 fun u hu => by
      let π : Fin 4 → Fin 4 := fun i => V.equivFinOfCardEq hcard ⟨u i, hu i⟩
      have hu' : u = u₀ ∘ π := funext fun i => by simp [u₀, π]
      by_cases hi : Function.Bijective π
      · have hb' := b.2.1.1.coboundary u₀ (Equiv.ofBijective π hi)
        rw [Equiv.coe_ofBijective, ← hu', hb, mul_zero] at hb'
        exact hb'
      · refine b.2.1.1.coboundary.eq_zero fun hu'' => hi (Finite.injective_iff_bijective.1 ?_)
        exact Function.Injective.of_comp (hu' ▸ hu'')
  have hb₀ : coboundary F 2 a₀.1 u₀ ≠ 0 := fun hb => hne (hΛ _ hψ₀ (by
    rw [(Submodule.Quotient.mk_eq_zero _).2 (show a₀ ∈ (coboundaries M ⊥ 1).comap
      (cocycles M ⊥ 2).subtype from hexact a₀ hb), eq_comm,
      LinearEquiv.map_eq_zero_iff] at ha₀
    have := (Submodule.Quotient.mk_eq_zero _).1 ha₀
    exact this))
  set r : ℝ := coboundary F 2 a.1 u₀ / coboundary F 2 a₀.1 u₀
  have hd : (a - r • a₀ : cocycles M ⊥ 2).1 ∈ coboundaries M ⊥ 1 := hexact _ (by
    rw [AddSubgroupClass.coe_sub, Submodule.coe_smul, map_sub, map_smul]
    simp [r, div_mul_cancel₀ _ hb₀])
  have hq := (Submodule.Quotient.mk_eq_zero _).2
    (show a - r • a₀ ∈ (coboundaries M ⊥ 1).comap (cocycles M ⊥ 2).subtype from hd)
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, ha, ha₀, ← map_smul, ← map_sub,
    LinearEquiv.map_eq_zero_iff, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero] at hq
  have hq' : ψ - r • ψ₀ ∈ coboundaries L ⊥ 1 := hq
  have h1 := hΛ _ (sub_mem hψ (Submodule.smul_mem _ r hψ₀)) hq'
  rw [map_sub, map_smul, h0, zero_sub, neg_eq_zero, smul_eq_mul] at h1
  rwa [(mul_eq_zero.1 h1).resolve_right hne, zero_smul, sub_zero] at hq'

end SimplicialCochain
