import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Complex.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SumOfSimples

/-!
# Coloured sums

For representations `P w` indexed by weights and colours with weights, the sum over the colours
has as units the identifications of summands of equal weight. With one colour more for a fixed
first factor it contains that factor and the sum of the others as complementary summands. A simple
has no morphisms to simples of other weights and only scalars to itself, so the units span the
endomorphisms of a sum of simples. At parameter one the action of Serre's Lie algebra makes a
representation a module that gives it back.

## Main definitions

* `Canon.WeightRepresentation.ColourPair`, `colourUnit`: pairs of colours of equal weight, units.
* `Canon.WeightRepresentation.fixedIncl`, `fixedProj`, `movingIncl`, `movingProj`: the summands.

## Main results

* `Canon.WeightRepresentation.IsHighest.exists_eq_smul`, `eq_zero_of_ne`
* `Canon.WeightRepresentation.Summands.mem_span_of_units`
* `Canon.WeightRepresentation.exists_iso_ofLieModule`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.WeightRepresentation

universe u

section Units

variable {I : Type} {D : CartanDatum I} {S : Type u} [CommRing S] {q : Sˣ}
  (P : (I → ℤ) → WeightRepresentation D.weightLattice q) {C : Type} (wt : C → I → ℤ)

/-- The pairs of colours of equal weight. -/
abbrev ColourPair : Type := {p : C × C // wt p.1 = wt p.2}

variable [Finite C] [DecidableEq C]

/-- The unit that carries one summand to another of the same weight. -/
def colourUnit (u : ColourPair wt) : piRep (fun c => P (wt c)) ⟶ piRep fun c => P (wt c) :=
  piProj (fun c => P (wt c)) u.1.1 ≫ eqToHom (congrArg P u.2) ≫ piIncl (fun c => P (wt c)) u.1.2

/-- The unit of a colour with itself is the projection on its summand. -/
theorem colourUnit_self (c : C) :
    colourUnit P wt ⟨(c, c), rfl⟩ =
      piProj (fun c => P (wt c)) c ≫ piIncl (fun c => P (wt c)) c := by
  simp [colourUnit]

end Units

section Option

variable {I : Type} {D : CartanDatum I} {X : Type} [AddCommGroup X] {RD : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} {R : Type} [Fintype R] [DecidableEq R]
  (P : Option R → WeightRepresentation RD q)

/-- The inclusion of the fixed summand. -/
def fixedIncl : P none ⟶ piRep P := piIncl P none

/-- The projection on the fixed summand. -/
def fixedProj : piRep P ⟶ P none := piProj P none

/-- The inclusion of the sum of the other summands. -/
def movingIncl : piRep (fun r => P (some r)) ⟶ piRep P :=
  piDesc fun r => piIncl P (some r)

/-- The projection on the sum of the other summands. -/
def movingProj : piRep P ⟶ piRep (fun r => P (some r)) where
  toLinearMap := LinearMap.pi fun r => LinearMap.proj (some r)
  map_mem _ _ hx r _ := hx (some r) trivial
  comm_E _ _ := rfl
  comm_F _ _ := rfl

/-- The entries of a vector of the sum of the other summands. -/
theorem movingIncl_apply_some (x : (piRep fun r => P (some r)).space) (r : R) :
    (movingIncl P).toLinearMap x (some r) = x r := by
  simp only [movingIncl, piDesc, LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, piIncl, LinearMap.single_apply]
  rw [Finset.sum_eq_single r (fun s _ h => Pi.single_eq_of_ne
      (M := fun c => (P c).space) (fun e => h (Option.some_injective _ e).symm) _)
    (fun h => absurd (Finset.mem_univ r) h)]
  exact Pi.single_eq_same (M := fun c => (P c).space) _ _

/-- The sum of the other summands is split off. -/
@[simp]
theorem movingIncl_movingProj : movingIncl P ≫ movingProj P = 𝟙 _ :=
  hom_ext (LinearMap.ext fun x => funext (movingIncl_apply_some P x))

/-- The fixed summand is split off. -/
@[simp]
theorem fixedIncl_fixedProj : fixedIncl P ≫ fixedProj P = 𝟙 _ :=
  piIncl_piProj_self P none

end Option

section Schur

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}
  {L L' : WeightRepresentation D.weightLattice q} {l l' : I → ℤ} {v : L.space}
  {φ : L.space →ₗ[k] k} {v' : L'.space} {φ' : L'.space →ₗ[k] k}

/-- A singular vector of a simple is, off the highest weight, zero. -/
theorem IsHighest.eq_zero_of_singular (h' : IsHighest L' l' v' φ') {μ : I → ℤ} (hμ : μ ≠ l')
    {x : L'.space} (hx : x ∈ singular L' μ) : x = 0 := by
  obtain ⟨hw, hE⟩ := mem_singular.1 hx
  refine h'.separating x fun y => ?_
  suffices ∀ z, z ∈ Submodule.span k {x} → φ' (L'.raise y z) = 0 from
    this x (Submodule.mem_span_singleton_self x)
  have key : ∀ y : RootDatum.TriangularModel.Pos D q, ∃ c : k, L'.raise y x = c • x := by
    intro y
    induction y using RootDatum.TriangularModel.Pos.induction with
    | algebraMap r => exact ⟨r, by simp [Module.algebraMap_end_apply]⟩
    | theta i => exact ⟨0, by rw [raise_theta, hE, zero_smul]⟩
    | mul a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨c', hc'⟩ := hb
      exact ⟨c' * c, by rw [map_mul, Module.End.mul_apply, hc', map_smul, hc, smul_smul]⟩
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨c', hc'⟩ := hb
      exact ⟨c + c', by rw [map_add, LinearMap.add_apply, hc, hc', add_smul]⟩
  intro z hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  obtain ⟨c, hc⟩ := key y
  rw [map_smul, map_smul, hc, map_smul, h'.apply_of_ne μ hμ x hw, smul_zero, smul_zero]

/-- Simples of different weights have no morphisms between them. -/
theorem IsHighest.eq_zero_of_ne (h : IsHighest L l v φ) (h' : IsHighest L' l' v' φ')
    (hne : l ≠ l') (f : L ⟶ L') : f = 0 :=
  h.hom_ext L' f 0 (h'.eq_zero_of_singular hne (mem_singular.2 ⟨f.map_mem _ _ h.mem,
    fun i => by rw [← f.comm_E, h.E_eq_zero, map_zero]⟩))

/-- A simple has only scalar endomorphisms. -/
theorem IsHighest.exists_eq_smul (hD : D.IsFiniteType) (h : IsHighest L l v φ) (f : L ⟶ L) :
    ∃ c : k, f = c • 𝟙 L := by
  refine ⟨φ (f.toLinearMap v), h.hom_ext L _ _ ?_⟩
  rw [smul_toLinearMap, LinearMap.smul_apply, id_toLinearMap, LinearMap.id_apply]
  exact h.eq_smul_top hD (f.map_mem l v h.mem)

variable {Z : WeightRepresentation D.weightLattice q} {R : Type} [Fintype R]

/-- On a sum of simples the units span the endomorphisms: given for each two summands of equal
weight one non-zero morphism between them, with the inclusions and projections. -/
theorem Summands.mem_span_of_units (S : Summands Z R) (hD : D.IsFiniteType)
    (hsum : ∀ z, ∑ r, (S.incl r).toLinearMap ((S.proj r).toLinearMap z) = z) {U : Type}
    (g : U → (Z ⟶ Z))
    (hg : ∀ r s, S.wt r = S.wt s → ∃ (u : U) (e : S.rep r ≅ S.rep s),
      g u = S.proj r ≫ e.hom ≫ S.incl s)
    (f : Z ⟶ Z) : f ∈ Submodule.span k (Set.range g) := by
  classical
  have hf : f = ∑ r, ∑ s, S.proj r ≫ (S.incl r ≫ f ≫ S.proj s) ≫ S.incl s := by
    refine hom_ext (LinearMap.ext fun z => ?_)
    let lin : (Z ⟶ Z) →+ Module.End k Z.space :=
      { toFun := Hom.toLinearMap, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change lin f z = lin (∑ r, ∑ s, S.proj r ≫ (S.incl r ≫ f ≫ S.proj s) ≫ S.incl s) z
    simp only [map_sum, LinearMap.sum_apply]
    change f.toLinearMap z = ∑ r, ∑ s, (S.incl s).toLinearMap ((S.proj s).toLinearMap
      (f.toLinearMap ((S.incl r).toLinearMap ((S.proj r).toLinearMap z))))
    simp only [hsum]
    rw [← map_sum, hsum]
  rw [hf]
  refine Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => ?_
  by_cases e : S.wt r = S.wt s
  · obtain ⟨u, i, hu⟩ := hg r s e
    obtain ⟨c, hc⟩ := (S.isHighest r).exists_eq_smul hD ((S.incl r ≫ f ≫ S.proj s) ≫ i.inv)
    have : S.incl r ≫ f ≫ S.proj s = c • i.hom := by
      have h1 := congrArg (fun m => m ≫ i.hom) hc
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h1
      rw [h1]
      exact hom_ext (LinearMap.ext fun z => map_smul i.hom.toLinearMap c z)
    rw [this]
    have e' : S.proj r ≫ (c • i.hom) ≫ S.incl s = c • g u := by
      rw [hu]
      exact hom_ext (LinearMap.ext fun z => (map_smul (S.incl s).toLinearMap c _))
    rw [e']
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨u, rfl⟩)
  · rw [(S.isHighest r).eq_zero_of_ne (S.isHighest s) e (S.incl r ≫ f ≫ S.proj s)]
    rw [show S.proj r ≫ (0 : S.rep r ⟶ S.rep s) ≫ S.incl s = 0 from
      hom_ext (LinearMap.ext fun z => map_zero (S.incl s).toLinearMap)]
    exact zero_mem _

end Schur

section One

open SerreAlgebra

variable {I : Type} [DecidableEq I] {D : CartanDatum I}
  (U : WeightRepresentation D.weightLattice (1 : ℂˣ)) (hD : D.IsFiniteType)

/-- A representation at parameter one, as a module by the action of Serre's Lie algebra, gives
back the representation. -/
theorem exists_iso_ofLieModule :
    letI := LieRingModule.compLieHom U.space (serreAction U)
    letI : LieModule ℂ (D.lieAlgebra ℂ) U.space := LieModule.compLieHom U.space (serreAction U)
    ∃ e : U ≅ ofLieModule U.space hD, ∀ x, e.hom.toLinearMap x = x := by
  let := LieRingModule.compLieHom U.space (serreAction U)
  let : LieModule ℂ (D.lieAlgebra ℂ) U.space := LieModule.compLieHom U.space (serreAction U)
  have hH : ∀ μ, ∀ x, x ∈ U.weightSpace μ ↔ x ∈ lieWeightSpace (D := D) U.space μ := fun μ x => by
    rw [mem_lieWeightSpace]
    refine ⟨fun hx i => ?_, fun h => mem_weightSpace_of_genH h⟩
    change serreAction U _ x = _
    rw [(serreAction_gen U i).1, U.weightScalar_apply _ hx]
  have hE : ∀ i x, U.E i x = (ofLieModule U.space hD).E i x := fun i x =>
    LinearMap.congr_fun (serreAction_gen U i).2.1.symm x
  have hF : ∀ i x, U.F i x = (ofLieModule U.space hD).F i x := fun i x =>
    LinearMap.congr_fun (serreAction_gen U i).2.2.symm x
  let f : U ⟶ ofLieModule U.space hD := ⟨LinearMap.id, fun μ x hx => (hH μ x).1 hx, hE, hF⟩
  let g : ofLieModule U.space hD ⟶ U :=
    ⟨LinearMap.id, fun μ x hx => (hH μ x).2 hx, fun i x => (hE i x).symm, fun i x => (hF i x).symm⟩
  exact ⟨⟨f, g, rfl, rfl⟩, fun _ => rfl⟩

end One

end Canon.WeightRepresentation

end
