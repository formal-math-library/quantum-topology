import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw
import Canon.Lemmas.SatakeTheory.Existence.Haar.TensorClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalEquivalence
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.FieldProducts

/-!
# Tensor products of sheaves at points over fields

Over a dg algebra whose homology is a field in degree zero and vanishes elsewhere, the tensor
product of modules without homology in positive degrees has none.  So a tensor product of finitely
many sheaves has no values in positive degrees at such a point if this holds for the factors.

See more: Lurie, *Higher algebra*, Section 7.2.1.

## Main results

* `SatakeTheory.homologyVanishes_pairTensor`: the bound of a tensor product of two modules.
* `SatakeTheory.homologyVanishes_of_isTensorOf`: values of tensor products of sheaves.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : IsFieldAlgebra R)

include hR

omit [CharZero k] in
/-- **Künneth**: over a field nothing lies above the sum of bounds on two factors. -/
theorem homologyVanishes_pairTensor {M N : SemifreeModule R.1.obj} {a b : ℤ}
    (hM : ∀ n, a < n → M.toDGModule.HomologyVanishes n)
    (hN : ∀ n, b < n → N.toDGModule.HomologyVanishes n) {n : ℤ} (hn : a + b < n) :
    (pairTensor M N).toDGModule.HomologyVanishes n := by
  let α := FinPtd.fold.{u} 2
  let Q : Fin 1 → SemifreeModule R.1.obj := fun j =>
    semifreeTensor (𝟙 R.1.obj) (pairTuple M N).obj (Koszul.fibre α j)
  have hQ : Q 0 = pairTensor M N :=
    congrArg (semifreeTensor (𝟙 R.1.obj) (pairTuple M N).obj) (fibre_fold.{u} 2 0)
  have hK := isHomologyTensor_of_tensor (R := R.1) (M := (pairTuple M N).obj)
    (Q := fun j => (Q j).toDGModule) α
    (fun j => semifreeTensorMap (𝟙 R.1.obj) (pairTuple M N).obj (Koszul.fibre α j)) (0 : Fin 1)
    hR.1 (fun m hm a ha hd => have := hR.2 m hm; exists_primitive_of_subsingleton ha hd)
    (fibre_fold.{u} 2 0 ▸ Finset.univ_nonempty) (𝟙 _)
    (DGModule.quasiIsomorphisms_of_bijective Function.bijective_id fun _ y hy => ⟨y, hy, rfl⟩)
    fun _ => rfl
  rw [← hQ]
  refine hK.homologyVanishes (![a, b] : Fin 2 → ℤ) ?_ ?_
  · exact fun c _ => Fin.cases hM (Fin.cases hN fun i => i.elim0) (c : Fin 2)
  · refine lt_of_eq_of_lt ?_ hn
    refine (Finset.sum_congr (fibre_fold.{u} 2 0) fun _ _ => rfl).trans ?_
    exact Fin.sum_univ_two (![a, b] : Fin 2 → ℤ)

variable {X : Prestack k} {z : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
  (hz : (dgPoints.algebra X).app _ z = algebraVertex R)

include hz

/-- **A tensor product of sheaves has no values in positive degrees** at a point over a field when
its factors have none. -/
theorem homologyVanishes_of_isTensorOf {m : ℕ} {a : Fin m → (QCoh X : SSet.{u + 1}) _⦋0⦌}
    {t : (QCoh X : SSet.{u + 1}) _⦋0⦌} (ht : IsTensorOf (qcohProj X) (fun j => (a j).1) t.1)
    (ha : ∀ j (n : ℤ), 0 < n → ∀ i, ((valueTuple X (a j) z).obj i).toDGModule.HomologyVanishes n)
    {n : ℤ} (hn : 0 < n) : ∀ i, ((valueTuple X t z).obj i).toDGModule.HomologyVanishes n := by
  have key {x y : (QCoh X : SSet.{u + 1}) _⦋0⦌} (h : sheafClass x = sheafClass y) (n : ℤ) :
      (∀ i, ((valueTuple X x z).obj i).toDGModule.HomologyVanishes n) ↔
        ∀ i, ((valueTuple X y z).obj i).toDGModule.HomologyVanishes n :=
    forall_homologyVanishes_iff_of_hoObj_iso (sheafClass_eq_iff.1 h).some z n
  have hp : sheafClass t = ∏ j, sheafClass (a j) :=
    toSkeleton_eq_prod_of_isTensorOf (C := ⟨_, qcohProj X, isSymmetricMonoidal_qcoh X⟩) ht
  refine Finset.prod_induction (fun j => sheafClass (a j)) (fun c => ∀ x, sheafClass x = c →
    ∀ n : ℤ, 0 < n → ∀ i, ((valueTuple X x z).obj i).toDGModule.HomologyVanishes n)
      ?_ ?_ ?_ t hp n hn
  · intro c d hc hd x hx n hn
    obtain ⟨y, rfl⟩ := exists_sheafClass_eq c
    obtain ⟨y', rfl⟩ := exists_sheafClass_eq d
    obtain ⟨M, N, hM, hN, ⟨e⟩⟩ := Tori.exists_pairTensor_value hz hx
    have hv {s} {P : SemifreeModule R.1.obj} (hP : (pointValue hz).app _ s = moduleObject R P)
        (h : ∀ n : ℤ, 0 < n → ∀ i, ((valueTuple X s z).obj i).toDGModule.HomologyVanishes n)
        (n : ℤ) (hn : 0 < n) : P.toDGModule.HomologyVanishes n := by
      have := h n hn
      rw [valueTuple_eq_pointValue hz, hP, moduleOf_moduleObject] at this
      exact this 0
    rw [valueTuple_eq_pointValue hz]
    refine fun _ => homologyVanishes_moduleOf_of_iso e.symm ?_
    rw [moduleOf_moduleObject]
    exact homologyVanishes_pairTensor hR (hv hM (hc y rfl)) (hv hN (hd y' rfl)) (by lia)
  · intro x hx n hn
    refine (key (hx.trans (sheafClass_structureSheaf X).symm) n).2 ?_
    have e : valueTuple X (structureSheaf X) z = unitTuple R :=
      (tupleOf_structureSheaf X z).trans (congrArg (fun v => unitTuple (simplexAlgebra v 0)) hz)
    have := hR.2 n hn.ne'
    exact e ▸ fun _ => (SemifreeModule.homologyVanishes_unit_iff n).2 fun a ha hd =>
      exists_primitive_of_subsingleton ha hd
  · exact fun j _ x hx n hn => (key hx n).2 (ha j n hn)

end SatakeTheory

end
