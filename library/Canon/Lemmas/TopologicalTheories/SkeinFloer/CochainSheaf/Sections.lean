/-
Sections of the sheaf of singular cochains over a paracompact open set.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Presheaf
import Canon.Lemmas.SingularCohomology.SmallCocycle
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.ShrinkingLemma

/-!
# Sections of the sheaf of singular cochains

Over a paracompact Hausdorff open set every section of the cochain sheaf is given by a cochain,
and two cochains give the same section exactly when they agree on the simplices that are small
for some open cover.  So on a space all of whose open sets are paracompact the sheaf is flasque.

## Main results

* `FarTopology.CochainSheaf.toSection_surjective`.
* `FarTopology.CochainSheaf.toSection_eq_zero_iff`.
* `FarTopology.CochainSheaf.isFlasque_cochainSheaf`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology Simplicial Set

noncomputable section

namespace FarTopology.CochainSheaf

variable {k : Type u} [CommRing k] {X : TopCat.{u}} {n : ℕ} {U : Opens X}

/-- The preimage in `U` of an open set. -/
abbrev traceSet (U W : Opens X) : Set U := (↑) ⁻¹' (W : Set X)

/-- Over a paracompact Hausdorff open set every section is given by a cochain. -/
theorem toSection_surjective [ParacompactSpace U] [T2Space U] :
    Function.Surjective (toSection k (n := n) U) := by
  intro s
  choose W hW hxW φ hφ using fun x : U => exists_cochain_locally s x.2
  obtain ⟨v, hvo, hvU, hvfin, hvW⟩ := precise_refinement (fun x : U => traceSet U (W x))
    (fun x => (W x).isOpen.preimage continuous_subtype_val)
    (iUnion_eq_univ_iff.2 fun y => ⟨y, hxW y⟩)
  obtain ⟨w, hwU, -, hwv⟩ :=
    exists_iUnion_eq_closure_subset hvo (fun y => hvfin.point_finite y) hvU
  classical
  let vtx : (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌ → U := fun σ =>
    SingularSimplex.toMap σ (stdSimplex.vertex 0)
  let Φ : singularCochain U k n := fun σ =>
    if h : ∃ i, (∀ t, (SingularSimplex.toMap σ t : X) ∈ W i) ∧ vtx σ ∈ closure (w i) then
      φ h.choose (liftSimplex (W h.choose) σ h.choose_spec.1) else 0
  refine ⟨Φ, eq_of_locally_eq fun x hx => ?_⟩
  let y : U := ⟨x, hx⟩
  -- the finitely many members whose closures contain the point
  let T : Set U := {i | y ∈ closure (w i)}
  have hTfin : T.Finite := (hvfin.point_finite y).subset fun i hi => hwv i hi
  have hlf : LocallyFinite fun i => closure (w i) := hvfin.subset hwv
  obtain ⟨j, hjw⟩ := mem_iUnion.1 (hwU.ge (mem_univ y))
  have hj : j ∈ T := subset_closure hjw
  have hyW : ∀ i ∈ T, x ∈ W i := fun i hi => hvW i (hwv i hi)
  -- the cochains agree near the point
  have hagree : ∀ i ∈ T, ∃ (N : Opens X) (hi : N ≤ W i) (hj : N ≤ W j), x ∈ N ∧
      cochainRes k hi (φ i) = cochainRes k hj (φ j) := by
    intro i hi
    have he : toSection k (W i ⊓ W j) (cochainRes k inf_le_left (φ i)) =
        toSection k (W i ⊓ W j) (cochainRes k inf_le_right (φ j)) := by
      rw [toSection_cochainRes, toSection_cochainRes, hφ, hφ, sectionRes_sectionRes,
        sectionRes_sectionRes]
    obtain ⟨N, hN, hxN, hres⟩ :=
      exists_cochainRes_eq he (show x ∈ W i ⊓ W j from ⟨hyW i hi, hyW j hj⟩)
    exact ⟨N, hN.trans inf_le_left, hN.trans inf_le_right, hxN, hres⟩
  choose N hNi hNj hxN hN using hagree
  -- a neighbourhood inside all of them that misses the other closures
  have hopen : IsOpen ((U : Set X) ∩ ((↑) '' (⋃ i ∈ Tᶜ, closure (w i))ᶜ) ∩
      ⋂ i : T, (N i.1 i.2 : Set X)) := by
    refine (U.isOpen.inter (U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ ?_)).inter
      (have := hTfin.to_subtype; isOpen_iInter_of_finite fun i : T => (N i.1 i.2).isOpen)
    rw [biUnion_eq_iUnion]
    exact ((hlf.comp_injective Subtype.val_injective).isClosed_iUnion
      fun i => isClosed_closure).isOpen_compl
  let M : Opens X := ⟨_, hopen⟩
  have hMU : M ≤ U := fun z hz => hz.1.1
  have hxM : x ∈ M := by
    refine ⟨⟨hx, y, ?_, rfl⟩, mem_iInter.2 fun i => hxN i.1 i.2⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun i hi h => hi h
  have hMj : M ≤ W j := fun z hz => hNj j hj (mem_iInter.1 hz.2 ⟨j, hj⟩)
  refine ⟨M, hMU, hxM, ?_⟩
  rw [← toSection_cochainRes, ← sectionRes_sectionRes hMj (hW j), ← hφ, ← toSection_cochainRes]
  refine congrArg _ (funext fun σ => ?_)
  rw [cochainRes_apply, cochainRes_apply]
  let σ' := singularSimplexMap n (incl hMU) σ
  have hσ' : ∀ t, (SingularSimplex.toMap σ' t : X) ∈ M := fun t => by
    rw [toMap_singularSimplexMap]
    exact (SingularSimplex.toMap σ t).2
  have hT : ∀ i, vtx σ' ∈ closure (w i) → i ∈ T := by
    intro i hi
    by_contra hiT
    obtain ⟨z, hz, he⟩ := (hσ' (stdSimplex.vertex 0)).1.2
    exact hz (mem_iUnion₂.2 ⟨i, hiT, (Subtype.val_injective he) ▸ hi⟩)
  have hex : ∃ i, (∀ t, (SingularSimplex.toMap σ' t : X) ∈ W i) ∧ vtx σ' ∈ closure (w i) := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hwU.ge (mem_univ (vtx σ')))
    have hiT := hT i (subset_closure hi)
    exact ⟨i, fun t => hNi i hiT (mem_iInter.1 (hσ' t).2 ⟨i, hiT⟩), subset_closure hi⟩
  show Φ σ' = _
  have hΦ : Φ σ' = φ hex.choose (liftSimplex (W hex.choose) σ' hex.choose_spec.1) := dif_pos hex
  rw [hΦ]
  have hiT : hex.choose ∈ T := hT _ hex.choose_spec.2
  have hMN : M ≤ N _ hiT := fun z hz => mem_iInter.1 hz.2 ⟨_, hiT⟩
  have e := congrFun (hN _ hiT) (singularSimplexMap n (incl hMN) σ)
  rw [cochainRes_apply, cochainRes_apply] at e
  rw [liftSimplex_singularSimplexMap hMU σ _ (hMN.trans (hNi _ hiT))]
  exact e

/-- A cochain gives the zero section exactly when it vanishes on the simplices that are small for
some open cover. -/
theorem toSection_eq_zero_iff (φ : singularCochain U k n) :
    toSection k U φ = 0 ↔ ∃ 𝒰 : Set (Set U), (∀ V ∈ 𝒰, IsOpen V) ∧ ⋃₀ 𝒰 = univ ∧
      IsVanishingOnSmall 𝒰 φ := by
  constructor
  · intro h
    choose W hW hxW hres using fun x : U =>
      exists_cochainRes_eq (φ := φ) (ψ := 0) (by rw [h, map_zero]) x.2
    refine ⟨range fun x => traceSet U (W x), ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact (W x).isOpen.preimage continuous_subtype_val
    · exact eq_univ_iff_forall.2 fun x => ⟨_, ⟨x, rfl⟩, hxW x⟩
    · rintro σ ⟨_, ⟨x, rfl⟩, hσ⟩
      have h0 := hres x
      rw [map_zero] at h0
      exact (cochainRes_eq_zero_iff (hW x) φ).1 h0 σ fun t => hσ ⟨t, rfl⟩
  · rintro ⟨𝒰, ho, hc, hφ⟩
    refine eq_of_locally_eq fun x hx => ?_
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (hc.ge (mem_univ (⟨x, hx⟩ : U)))
    let W : Opens X := ⟨(↑) '' V, U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (ho V hV)⟩
    have hWU : W ≤ U := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    refine ⟨W, hWU, ⟨_, hxV, rfl⟩, ?_⟩
    rw [map_zero, ← toSection_cochainRes]
    have h0 : cochainRes k hWU φ = 0 := by
      refine (cochainRes_eq_zero_iff hWU φ).2 fun σ hσ => hφ σ ⟨V, hV, ?_⟩
      rintro _ ⟨t, rfl⟩
      obtain ⟨z, hz, he⟩ := hσ t
      exact (Subtype.val_injective he) ▸ hz
    rw [h0, map_zero]

/-- Cochains of a smaller open set extend. -/
theorem cochainRes_surjective {W : Opens X} (h : W ≤ U) :
    Function.Surjective (cochainRes k (n := n) h) := by
  classical
  intro ψ
  refine ⟨fun σ => if hσ : ∀ t, (SingularSimplex.toMap σ t : X) ∈ W then
    ψ (liftSimplex W σ hσ) else 0, funext fun σ => ?_⟩
  rw [cochainRes_apply]
  have hσ : ∀ t, (SingularSimplex.toMap (singularSimplexMap n (incl h) σ) t : X) ∈ W := fun t => by
    rw [toMap_singularSimplexMap]
    exact (SingularSimplex.toMap σ t).2
  refine (dif_pos hσ).trans (congrArg ψ ?_)
  rw [liftSimplex_singularSimplexMap h σ hσ le_rfl]
  exact (SingularSimplex.ofMap_toMap _).symm.trans ((congrArg SingularSimplex.ofMap (by
    ext t; rfl)).trans (SingularSimplex.ofMap_toMap σ))

/-- On a space whose open sets are paracompact the cochain sheaf is flasque. -/
theorem isFlasque_cochainSheaf [T2Space X] (hX : ∀ V : Opens X, ParacompactSpace V) (n : ℕ) :
    (cochainSheaf k X n).IsFlasque := by
  refine ⟨fun {A B} i => (ModuleCat.epi_iff_surjective _).2 fun s => ?_⟩
  have := hX B.unop
  obtain ⟨φ, rfl⟩ := toSection_surjective (U := B.unop) s
  obtain ⟨ψ, rfl⟩ := cochainRes_surjective i.unop.le φ
  exact ⟨toSection k A.unop ψ, (toSection_cochainRes i.unop.le ψ).symm⟩

end FarTopology.CochainSheaf
