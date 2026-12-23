/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ConstantComplex
import Canon.Lemmas.SatakeTheory.LoopCoproduct.CoproductWindows
import Canon.Lemmas.SatakeTheory.LoopCoproduct.CupReading

/-!
# The two coproducts agree

Let the cohomology of convolutions be read in classes on the products of loops and lattices, so that
classes on the affine Grassmannian act by their inverse images, and let products of classes detect
classes on these products. Then a coproduct for the multiplication of loops is the same as one for
the action on the cohomology of convolutions.

## Main definitions

* `SatakeTheory.ReadsOnWindows`, `SatakeTheory.DetectsOnWindows`

## Main results

* `SatakeTheory.isCoproduct_of_isLoopCoproduct`, `SatakeTheory.isLoopCoproduct_of_isCoproduct`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake DerivedCategory TopologicalSpace
open scoped CategoryTheory.MonoidalCategory TensorProduct DirectSum

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback
  smooth_latticeAmbient isProper_latticeAmbient smooth_prod smooth_graphAct smooth_graphAmbient
  smooth_graphLattice smooth_prod_fst smooth_prod_snd smooth_comp_left smooth_graphComp

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ]
  [_root_.Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal]

variable (P) in
/-- The map `W` from the cohomology of `A ⋆ B` reads cup products on the products of loops and
lattices of level `L`. -/
abbrev ReadsOnWindows {A B : ρ.SatakeCategory P} (L N b : ℕ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (loopFactors ρ N b))}
    (W : (ρ.cohomology P γ).obj (A ⊗ B) →ₗ[k] ∀ n, Ext (structureModule (loopFactors ρ N b)) M n) :
    Prop :=
  ReadsCupProducts P (R := loopFactors ρ N b) (windowPart ρ L N b)
    (graphComp ρ 0 b (N + b) ≫ graphLattice ρ 0 (N + b))
    (prod.fst ≫ graphLattice ρ b (N + b)) (prod.snd ≫ graphLattice ρ 0 b) W

section Iff

variable (hγ : ∀ n, IsFundamentalClass (γ n)) (hconv : ρ.IsConvolutionProduct P fun A B => A ⊗ B)
  (hmon : (ρ.cohomologyGrading P γ).IsMonoidal)
  {act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ)}
  (hact : ∀ a x, IsActionOf ρ γ P x.1
    (act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x)))
  {M : ρ.SatakeCategory P → ρ.SatakeCategory P → ∀ N b,
    SheafOfModules.{u} (differentialOperatorSheaf (loopFactors ρ N b))}
  {W : ∀ A B N b, (ρ.cohomology P γ).obj (A ⊗ B) →ₗ[k]
    ∀ n, Ext (structureModule (loopFactors ρ N b)) (M A B N b) n}
  (hW : ∀ A B, ∃ n, ∀ L N b, n ≤ L → L ≤ N → L ≤ b → ReadsOnWindows P L N b (W A B N b))

include hγ hconv hmon hact hW in
/-- A coproduct for the multiplication of loops is one for the action on convolutions. -/
theorem isCoproduct_of_isLoopCoproduct {y : TotalCohomology ρ γ}
    {t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ} (h : IsLoopCoproduct ρ γ y t) :
    IsCoproduct ρ γ P y t := by
  obtain ⟨r, p, q, x, x', rfl, h⟩ := h
  refine ⟨hconv, act, hact, fun A B => (forall_degree_iff hγ hmon hact x x' y A B).2 ?_⟩
  obtain ⟨n, hn⟩ := hW A B
  obtain ⟨n', h⟩ := h n
  obtain ⟨K, t, ht, hy⟩ := (hasCoproductOn_windowPart_iff ρ n (n + n') (n + n')).1
    (h (n + n') (n + n' + (n + n')) (by omega) (by omega))
  exact (hn n _ _ le_rfl (by omega) (by omega)).action_eq hact x x' y ht hy

/-- On the products of loops and lattices of level `L'` the products of classes of the objects in
`T` detect the restrictions of classes to level `L`. -/
def DetectsOnWindows (T : List (ρ.SatakeCategory P)) (L L' N b : ℕ)
    {M : ρ.SatakeCategory P → ρ.SatakeCategory P →
      SheafOfModules.{u} (differentialOperatorSheaf (loopFactors ρ N b))}
    (W : ∀ A B, (ρ.cohomology P γ).obj (A ⊗ B) →ₗ[k]
      ∀ n, Ext (structureModule (loopFactors ρ N b)) (M A B) n) : Prop :=
  ∀ {K K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (loopFactors ρ N b)))}
    {t : (singleFunctor _ 0).obj (structureModule (loopFactors ρ N b)) ⟶ K} {f : K ⟶ K'},
    IsConstantComplex (windowPart ρ L' N b) t → IsConstantComplex (windowPart ρ L N b) (t ≫ f) →
    ∀ (a : ℕ)
      (z : ShiftedHom ((singleFunctor _ 0).obj (structureModule (loopFactors ρ N b))) K (a : ℤ)),
      (∀ A ∈ T, ∀ B ∈ T, ∀ v : (ρ.cohomology P γ).obj A × (ρ.cohomology P γ).obj B,
        IsFamilyCup t z
          (W A B ((Functor.LaxMonoidal.μ (ρ.cohomology P γ) A B).hom (v.1 ⊗ₜ[k] v.2))) 0) →
      z ≫ f⟦(a : ℤ)⟧' = 0

include hγ hmon hW in
/-- A coproduct for the action on convolutions is one for the multiplication of loops. -/
theorem isLoopCoproduct_of_isCoproduct
    (hdet : ∀ L, ∃ (T : List (ρ.SatakeCategory P)) (n : ℕ), ∀ L', n ≤ L' →
      ∃ n', ∀ N b, n' ≤ N → n' ≤ b → DetectsOnWindows T L L' N b fun A B => W A B N b)
    {y : TotalCohomology ρ γ} {t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ}
    (h : IsCoproduct ρ γ P y t) : IsLoopCoproduct ρ γ y t := by
  obtain ⟨-, act, hact, h⟩ := h
  obtain ⟨r, x, x', rfl⟩ := exists_eq_sum_lof_tmul t
  refine ⟨r, fun i => (x i).1, fun i => (x' i).1, fun i => (x i).2, fun i => (x' i).2, rfl,
    fun L => ?_⟩
  obtain ⟨T, n, hT⟩ := hdet L
  choose m hm using hW
  obtain ⟨s, hs⟩ := (Set.Finite.image2 m T.finite_toSet T.finite_toSet).bddAbove
  obtain ⟨n', hn'⟩ := hT (n + s + L) (by omega)
  refine ⟨n + s + L + n', fun b c hb hc => ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, c = N + b := ⟨c - b, by omega⟩
  refine (hasCoproductOn_windowPart_iff ρ L N b).2 ?_
  have hR : smoothSeparated k (loopFactors ρ N b) :=
    smoothSeparated_prod (smoothSeparated_graphAmbient ρ b (N + b))
      (smoothSeparated_graphAmbient ρ 0 b)
  obtain ⟨_, _, _⟩ := id hR
  obtain ⟨K, t, ht⟩ := exists_isConstantComplex (loopFactors ρ N b) (windowPart ρ (n + s + L) N b)
  obtain ⟨K', t', ht'⟩ := exists_isConstantComplex (loopFactors ρ N b) (windowPart ρ L N b)
  have hL : windowPart ρ L N b ≤ windowPart ρ (n + s + L) N b := windowPart_mono ρ (by omega) N b
  obtain ⟨f, rfl, -⟩ := ht.2 K' (holonomicOn_mono hL _ ht'.1) t'
  refine ⟨K', t ≫ f, ht', isCoproductAlong_of_detect hR (smoothSeparated_latticeAmbient ρ (N + b))
    (smoothSeparated_latticeAmbient ρ b) (y := fun a => (y a).1 (N + b))
    (x := fun i => (x i).2.1 (N + b)) (x' := fun i => (x' i).2.1 b) ht
    (fun p hp => graphComp_mem_grassmannianPart ρ hp (by omega))
    (fun p hp => fst_mem_grassmannianPart ρ hp (by omega))
    (fun p hp => snd_mem_grassmannianPart ρ hp (by omega)) hL ht' fun a δ hδ => ?_⟩
  refine hn' N b (by omega) (by omega) ht ht' a δ fun A hA B hB v => ?_
  have hR := hm A B (n + s + L) N b ((hs ⟨A, hA, B, hB, rfl⟩).trans (by omega)) (by omega)
    (by omega)
  refine hδ hR.holonomic hR.isZeroOn
    (hR.isActedOn hact (fun i => (x i).2) (fun i => (x' i).2) y ht v.1 v.2) fun a => ?_
  refine (congrArg (W A B N b)
    ((forall_degree_iff hγ hmon hact _ _ y _ _).1 (h A B) a v.1 v.2)).trans ?_
  rw [map_sum]

end Iff

end SatakeTheory

end
