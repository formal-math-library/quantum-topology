import Canon.Lemmas.ClassicalLanglands.Koszul.Peel
import Canon.Lemmas.ClassicalLanglands.Koszul.Reindex
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.ClosedRestriction
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceOperators

/-!
# Koszul complexes on the slices of a parameter

A module on which a coordinate acts injectively and its restriction to the zeros of this coordinate
have the same Koszul cohomology, up to a shift by one degree.

## Main results

* `SatakeTheory.CoarseFunctor.isExactAt_derivedPullback_iff`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedCategory
open SatakeTheory.CoarseFunctor.Joint (derivedPullback)

namespace SatakeTheory.CoarseFunctor

variable {k R A : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [CommRing A] [Algebra k A] {n : ℕ} {c : CoordinateSystem k R (Fin (n + 1))}
  {c' : CoordinateSystem k A (Fin n)} {f : R →ₐ[k] A}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The Koszul complex of a restriction to the zeros of the last coordinate.** -/
theorem isExactAt_derivedPullback_iff (hf : Function.Surjective f)
    (hker : RingHom.ker f = Ideal.span {c.coord (Fin.last n)})
    (hc' : ∀ i : Fin n, c'.coord i = f (c.coord i.castSucc))
    {L : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (hL : ∀ (q : ℤ) (x : (homologyFunctor (ModuleCat.{u} (differentialOperators k R)) q).obj L),
      mulOperator (k := k) (c.coord (Fin.last n)) • x = 0 → x = 0)
    (s : Set (Fin n)) (a : Fin n → k) (q : ℤ) (p : ℕ) :
    Koszul.IsExactAt (sliceEnd c' s a ((homologyFunctor (ModuleCat.{u} (differentialOperators k A))
        q).obj ((derivedPullback f).obj L))) Finset.univ p ↔
      Koszul.IsExactAt (sliceEnd c (Fin.castSucc '' s) (Fin.snoc a 0) ((homologyFunctor
        (ModuleCat.{u} (differentialOperators k R)) q).obj L)) Finset.univ (p + 1) := by
  obtain ⟨g, hg, hg', hg'', -⟩ := exists_homology_derivedPullback hf hker hL q
  let s' := Fin.castSucc '' s
  let a' : Fin (n + 1) → k := Fin.snoc a 0
  let M := (homologyFunctor (ModuleCat.{u} (differentialOperators k R)) q).obj L
  let N := (homologyFunctor (ModuleCat.{u} (differentialOperators k A)) q).obj
    ((derivedPullback f).obj L)
  let f' : Fin (n + 1) → Module.End ℤ N := Fin.snoc (sliceEnd c' s a N) 0
  let σ : Fin n ↪o Fin (n + 1) := Fin.castSuccOrderEmb
  have hσ : f' ∘ σ = sliceEnd c' s a N :=
    funext (Fin.snoc_castSucc (α := fun _ => Module.End ℤ N) 0 (sliceEnd c' s a N))
  have hend (x : M) : sliceEnd c s' a' M (Fin.last n) x =
      mulOperator (k := k) (c.coord (Fin.last n)) • x :=
    congrArg (· • x) (sliceOperator_of_notMem (c := c) (s := s') (a := a')
      fun ⟨i, _, hi⟩ => Fin.castSucc_ne_last i hi)
  have h0 (l : Fin (n + 1)) (hl : l ∉ Set.range σ) : f (c.coord l) = 0 := by
    obtain rfl | hl' := eq_or_ne l (Fin.last n)
    · exact hker.ge (Ideal.mem_span_singleton_self _)
    · exact (hl ⟨l.castPred hl', Fin.castSucc_castPred l hl'⟩).elim
  have h1 := Koszul.isExactAt_insert_iff_of_injective (f := sliceEnd c s' a' M) (f' := f')
    (s := Finset.univ.map σ.toEmbedding) (i := Fin.last n) (g := g.toIntLinearMap)
    (fun h => (Finset.mem_map.1 h).elim fun i hi => Fin.castSucc_ne_last i hi.2)
    (fun i _ j _ => (commute_sliceOperator s' a' i j).map (Module.toModuleEnd ℤ M))
    ((injective_iff_map_eq_zero _).2 fun x hx => hL q x ((hend x).symm.trans hx)) hg
    (Submodule.ext fun x => (hg' x).trans (exists_congr fun y => by rw [hend])) ?_ p
  · have huniv : insert (Fin.last n) (Finset.univ.map σ.toEmbedding) = Finset.univ :=
      (Finset.cons_eq_insert _ _ _).symm.trans (Fin.univ_castSuccEmb n).symm
    rw [← hσ, ← Koszul.isExactAt_map_iff, ← h1, huniv]
  · intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
    refine (congrArg (· ∘ₗ _) (congrFun hσ i)).trans (LinearMap.ext fun x => ?_)
    exact (hg'' _ _ (sliceOperator_comp (σ := σ.toEmbedding) h0 hc'
      (fun i => (Fin.castSucc_injective n).mem_set_image)
      (fun i => Fin.snoc_castSucc (α := fun _ => k) 0 a i) i) x).symm

end SatakeTheory.CoarseFunctor

end
