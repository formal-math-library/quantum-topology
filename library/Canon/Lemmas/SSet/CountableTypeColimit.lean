/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/Finite.lean
  Copyright (c) 2025 Joël Riou. Authors: Joël Riou
-/
import Canon.Lemmas.SSet.FilteredTypeColimit
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.Data.Countable.Basic

/-!
# Colimits of types over simplicial sets in which countable diagrams are null homotopic

Let `K` be a simplicial set with a small set of vertices in which every diagram with countably
many nondegenerate simplices is null homotopic, as in a `κ`-filtered quasi-category for an
uncountable `κ`, and let `α` be a universal compatible family on a diagram `p` of types indexed
by `K`.  Then every map from a countable type to the colimit factors through some `p k`, and two
factorisations through one `p k` become equal along an edge out of `k`.

## Main results

* `SSet.countable_N_iSup`: a countable union of finite subcomplexes has countably many
  nondegenerate simplices.
* `SSet.CountableTypeColimit.exists_factor`, `SSet.CountableTypeColimit.exists_edge_eq`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  InfinityCat

namespace SSet

set_option backward.isDefEq.respectTransparency false in
/-- A countable union of finite subcomplexes has countably many nondegenerate simplices. -/
theorem countable_N_iSup {X : SSet.{u}} {ι : Type*} [Countable ι] (A : ι → X.Subcomplex)
    [∀ i, SSet.Finite (A i : SSet.{u})] : Countable (⨆ i, A i : X.Subcomplex).toSSet.N := by
  refine Function.Surjective.countable (f := fun (⟨i, s⟩ : Σ (i : ι), (A i).toSSet.N) ↦
    N.mk ((Subcomplex.homOfLE (le_iSup A i)).app _ s.simplex)
      (by simpa only [nonDegenerate_iff_of_mono] using s.nonDegenerate)) ?_
  intro s
  obtain ⟨d, ⟨⟨s, h₁⟩, h₂⟩, rfl⟩ := s.mk_surjective
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at h₁
  obtain ⟨i, hi⟩ := h₁
  rw [Subcomplex.mem_nonDegenerate_iff] at h₂
  exact ⟨⟨i, N.mk ⟨s, hi⟩ (by rwa [Subcomplex.mem_nonDegenerate_iff])⟩, rfl⟩

namespace CountableTypeColimit

open FilteredTypeColimit

variable {K : SSet.{u + 1}} [Small.{u} (K _⦋0⦌)]
  (hK : ∀ (S : SSet.{u + 1}) [Countable S.N] (s : S ⟶ K),
    ∃ (v : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
  (p : K ⟶ nerve (Type u)) {a : Type u} (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a)
  (hu : ∀ (b : Type u) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b),
    (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) →
      ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k)

include hK hu in
omit [Small.{u} (K _⦋0⦌)] in
/-- A map from a countable type to the colimit factors through the value at some vertex. -/
theorem exists_factor {A : Type u} [Countable A]
    (hα : ∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k)
    (f : A ⟶ a) : ∃ (k : K _⦋0⦌) (g : A ⟶ nerveEquiv (p.app _ k)), g ≫ α k = f := by
  choose k y hy using fun z => exists_eq p α hu (f z)
  let R : K.Subcomplex := ⨆ z : A, Subcomplex.range (const (k z) : Δ[0] ⟶ K)
  have : Countable (R : SSet.{u + 1}).N := countable_N_iSup _
  obtain ⟨v, H, h₀, h₁⟩ := hK R R.ι
  have hmem : ∀ z, k z ∈ R.obj (op ⦋0⦌) := fun z =>
    le_iSup (fun z => Subcomplex.range (const (k z) : Δ[0] ⟶ K)) z _
      ⟨stdSimplex.obj₀Equiv.symm 0, InitialVertex.const_app_zero _ _⟩
  refine ⟨v, ↾fun z => push p (CommaNerveCat.toVertex H h₀ h₁ ⟨k z, hmem z⟩) (y z),
    ConcreteCategory.hom_ext _ _ fun z => ?_⟩
  exact (ConcreteCategory.congr_hom (hα (CommaNerveCat.toVertex H h₀ h₁ ⟨k z, hmem z⟩))
    (y z)).trans (hy z)

include hK hu in
/-- Two maps from a countable type to the value at a vertex with one composite to the colimit
become equal along an edge out of the vertex. -/
theorem exists_edge_eq {A : Type u} [Countable A] (k : K _⦋0⦌)
    (g g' : A ⟶ nerveEquiv (p.app _ k)) (h : g ≫ α k = g' ≫ α k) :
    ∃ (k' : K _⦋0⦌) (e : Edge k k'),
      g ≫ nerve.homEquiv (e.map p) = g' ≫ nerve.homEquiv (e.map p) := by
  choose m e e' he using fun z : A => exists_push_eq (fun S _ s => hK S s) p (eqvGen_of_eq p α hu
    (s := ⟨k, g z⟩) (t := ⟨k, g' z⟩) (ConcreteCategory.congr_hom h z))
  let B : Option (A × Bool) → K.Subcomplex := fun o => o.elim
    (Subcomplex.range (const k : Δ[0] ⟶ K))
    fun z => Subcomplex.range (yonedaEquiv.symm (cond z.2 (e z.1).edge (e' z.1).edge))
  have : ∀ o, SSet.Finite (B o : SSet.{u + 1}) := by
    rintro (_ | z) <;> dsimp only [B, Option.elim] <;> infer_instance
  let R : K.Subcomplex := ⨆ o, B o
  have : Countable (R : SSet.{u + 1}).N := countable_N_iSup B
  obtain ⟨v, H, h₀, h₁⟩ := hK R R.ι
  have hk : k ∈ R.obj (op ⦋0⦌) :=
    le_iSup B none _ ⟨stdSimplex.obj₀Equiv.symm 0, InitialVertex.const_app_zero _ _⟩
  have hmem : ∀ z : A × Bool, cond z.2 (e z.1).edge (e' z.1).edge ∈ R.obj (op ⦋1⦌) := fun z =>
    le_iSup B (some z) _ ⟨stdSimplex.objEquiv.symm (𝟙 _), yonedaEquiv_symm_app_id _⟩
  refine ⟨v, CommaNerveCat.toVertex H h₀ h₁ ⟨k, hk⟩, ConcreteCategory.hom_ext _ _ fun z => ?_⟩
  have hm : m z ∈ R.obj (op ⦋0⦌) := by
    have h' : K.map (SimplexCategory.δ (0 : Fin 2)).op (e z).edge ∈ R.obj (op ⦋0⦌) :=
      R.map _ (hmem (z, true))
    rwa [show K.map (SimplexCategory.δ (0 : Fin 2)).op (e z).edge = m z from (e z).tgt_eq] at h'
  have key : ∀ (c : Edge k (m z)) (hc : c.edge ∈ R.obj (op ⦋1⦌)) (y),
      push p (CommaNerveCat.toVertex H h₀ h₁ ⟨k, hk⟩) y =
        push p (CommaNerveCat.toVertex H h₀ h₁ ⟨m z, hm⟩) (push p c y) := fun c hc y =>
    (ConcreteCategory.congr_hom (CommaNerveCat.comp_toVertex.{u, u + 1} p H h₀ h₁
      (r := ⟨k, hk⟩) (r' := ⟨m z, hm⟩)
      (Edge.mk ⟨c.edge, hc⟩ (Subtype.ext c.src_eq) (Subtype.ext c.tgt_eq))) y).symm
  exact (key (e z) (hmem (z, true)) (g z)).trans ((congrArg _ (he z)).trans
    (key (e' z) (hmem (z, false)) (g' z)).symm)

end CountableTypeColimit

end SSet
