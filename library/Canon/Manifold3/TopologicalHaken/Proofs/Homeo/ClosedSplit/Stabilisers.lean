/-
Stabilisers and edges at a vertex of a tree with finitely many orbits of edges.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.Existence
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.VertexPresented
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.EndModel
import Canon.Lemmas.LowDimensionalTopology.Presentation.Finite
import Canon.Lemmas.GroupTheory.ExtensionPresented
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Stabilisers in an action with finitely many orbits of edges

Let a finitely presented group act on a tree without inversions, with finitely many orbits of
edges whose stabilisers are finitely presented.  Then the stabiliser of each vertex is finitely
presented, and the edges at a vertex have a finite list of representatives, one for each orbit of
the stabiliser.

## Main results

* `LowDimensionalTopology.ClosedSplit.exists_listed_stabilizer`
* `LowDimensionalTopology.ClosedSplit.exists_edge_reps`
* `LowDimensionalTopology.ClosedSplit.isFinitelyPresented_torusEnd`
-/

noncomputable section

open MulAction
open LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology.ClosedSplit

/-- The toral model is finitely presented. -/
theorem isFinitelyPresented_torusEnd : Group.IsFinitelyPresented TorusEnd := by
  let p : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ := MonoidHom.snd _ _
  let e : Multiplicative ℤ ≃* p.ker :=
    { toFun := fun a => ⟨(a, 1), rfl⟩
      invFun := fun z => z.1.1
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext rfl (MonoidHom.mem_ker.1 z.2).symm)
      map_mul' := fun a b => Subtype.ext (Prod.ext rfl (one_mul 1).symm) }
  have := Group.IsFinitelyPresented.equiv e
  have := Group.IsFinitelyPresented.of_ker_of_surjective p Prod.snd_surjective
  exact Group.IsFinitelyPresented.equiv
    (((AddEquiv.toMultiplicative (LinearEquiv.finTwoArrow ℤ ℤ).toAddEquiv).trans
      (MulEquiv.prodMultiplicative ℤ ℤ)).symm)

variable {O : Type} [Group O] {V : Type} [MulAction O V] {T : SimpleGraph V}

/-- A translate of a vertex has an isomorphic stabiliser. -/
theorem nonempty_stabilizer_equiv_smul (g : O) (v : V) :
    Nonempty (stabilizer O v ≃* stabilizer O (g • v)) :=
  ⟨(((stabilizer O v).equivMapOfInjective (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective)).trans
      (MulEquiv.subgroupCongr (stabilizer_smul_eq_stabilizer_map_conj g v).symm)⟩

/-- **The stabilisers of vertices have listed presentations.** -/
theorem exists_listed_stabilizer (hT : T.IsTree)
    (hadj : ∀ (g : O) {x y : V}, T.Adj x y → T.Adj (g • x) (g • y))
    (hinv : ∀ (g : O) ⦃x y : V⦄, T.Adj x y → g • x = y → g • y ≠ x)
    (hfin : ∃ s : Finset (V × V), ∀ x y, T.Adj x y → ∃ g : O, (g • x, g • y) ∈ s)
    (hO : Group.IsFinitelyPresented O)
    (hedge : ∀ x y, T.Adj x y →
      Group.IsFinitelyPresented ↥(stabilizer O x ⊓ stabilizer O y)) (v : V) :
    ∃ P : Presentation, Nonempty (listedGroup P ≃* stabilizer O v) := by
  obtain ⟨n, m, Γ, ⟨R⟩⟩ := GraphGroup.exists_realisation hT hadj hinv hfin
  obtain ⟨Φ, -, -⟩ := R.exists_mulEquiv hT hadj
  obtain ⟨w, g, rfl⟩ := R.pos_cover v
  have hincl : ∀ w, Nonempty (Γ.grp w ≃* stabilizer O (R.pos w)) := fun w =>
    ⟨(MonoidHom.ofInjective (R.incl_injective w)).trans (MulEquiv.subgroupCongr (R.range_incl w))⟩
  have hd : ∀ d, ∃ P : Presentation, Nonempty (listedGroup P ≃* Γ.edge d) := fun d => by
    refine isFinitelyPresented_iff_exists_listed.1 ?_
    have := hedge _ _ (R.adj d)
    let f : ↥(Γ.edge d) →* O := (R.incl (Γ.src d)).comp (Subgroup.inclusion (Γ.edge_le d))
    have hf : Function.Injective f :=
      (R.incl_injective _).comp (Subgroup.inclusion_injective _)
    have hrange : f.range =
        stabilizer O (R.pos (Γ.src d)) ⊓ stabilizer O (R.elem d • R.pos (Γ.tgt d)) := by
      refine Subgroup.ext fun z => ⟨?_, fun hz => ?_⟩
      · rintro ⟨a, rfl⟩
        exact ⟨R.incl_smul _ _, (R.edge_iff d ⟨a, Γ.edge_le d a.2⟩).1 a.2⟩
      · obtain ⟨a, rfl⟩ := R.exists_incl_eq hz.1
        exact ⟨⟨a, (R.edge_iff d a).2 hz.2⟩, rfl⟩
    exact Group.IsFinitelyPresented.equiv
      ((MulEquiv.subgroupCongr hrange.symm).trans (MonoidHom.ofInjective hf).symm)
  obtain ⟨P, ⟨e⟩⟩ := GraphGroup.exists_listed_grp Γ (isFinitelyPresented_iff_exists_listed.1
    (Group.IsFinitelyPresented.equiv Φ.symm)) hd w
  obtain ⟨i⟩ := hincl w
  obtain ⟨c⟩ := nonempty_stabilizer_equiv_smul g (R.pos w)
  exact ⟨P, ⟨(e.trans i).trans c⟩⟩

/-- **Representatives of the edges at a vertex**, one for each orbit of its stabiliser. -/
theorem exists_edge_reps
    (hfin : ∃ s : Finset (V × V), ∀ x y, T.Adj x y → ∃ g : O, (g • x, g • y) ∈ s) (v : V) :
    ∃ (n : ℕ) (a : Fin n → V), (∀ i, T.Adj v (a i)) ∧
      (∀ i j (g : stabilizer O v), g • a i = a j → i = j) ∧
      ∀ y, T.Adj v y → ∃ i, ∃ g : stabilizer O v, g • a i = y := by
  classical
  obtain ⟨s, hs⟩ := hfin
  let Q := orbitRel.Quotient (stabilizer O v) V
  let R : Set Q := {q | ∃ y, T.Adj v y ∧ Quotient.mk'' y = q}
  have hR : R.Finite := by
    -- an edge is placed by the listed edge it is carried to
    choose g hg using fun y : {y // T.Adj v y} => hs v y y.2
    refine ((s.finite_toSet.subset fun p (hp : p ∈ Set.range fun y : {y // T.Adj v y} =>
      (g y • v, g y • (y : V))) => ?_).dependent_image fun p hp =>
        (Quotient.mk'' (hp.choose : V) : Q)).subset ?_
    · obtain ⟨y, rfl⟩ := hp
      exact hg y
    · rintro q ⟨y, hy, rfl⟩
      have hp : (g ⟨y, hy⟩ • v, g ⟨y, hy⟩ • y) ∈ Set.range
          fun z : {y // T.Adj v y} => (g z • v, g z • (z : V)) := ⟨⟨y, hy⟩, rfl⟩
      refine ⟨_, hp, Quotient.sound ?_⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp.choose_spec
      refine ⟨⟨(g hp.choose)⁻¹ * g ⟨y, hy⟩, ?_⟩, ?_⟩
      · rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
        exact h1.symm
      · show ((g hp.choose)⁻¹ * g ⟨y, hy⟩) • y = _
        rw [mul_smul, inv_smul_eq_iff]
        exact h2.symm
  have := hR.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin R
  choose a ha ha' using fun i => (e.symm i).2
  refine ⟨n, a, ha, fun i j g hg => e.symm.injective (Subtype.ext ?_), fun y hy => ?_⟩
  · rw [← ha' i, ← ha' j]
    exact (Quotient.sound ⟨g, hg⟩ : (Quotient.mk'' (a j) : Q) = Quotient.mk'' (a i)).symm
  · refine ⟨e ⟨_, y, hy, rfl⟩, ?_⟩
    obtain ⟨g, hg⟩ := Quotient.eq''.1 (ha' (e ⟨_, y, hy, rfl⟩) |>.trans
      (congrArg Subtype.val (e.symm_apply_apply _))).symm
    exact ⟨g, hg⟩

end LowDimensionalTopology.ClosedSplit

end
