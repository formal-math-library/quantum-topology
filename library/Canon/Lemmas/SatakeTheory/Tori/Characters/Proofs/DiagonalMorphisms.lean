import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Determined
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres

/-!
# Morphisms out of sheaves supported on a diagonal

The diagonal of a surjection `ι → κ` is the part of the tuples of points indexed by `ι` where those
with the same image agree.  So morphisms out of a sheaf supported on it are those of its
restriction, also on a prestack over the tuples.  On the spread prestack every character on the
diagonal is the restriction of one whose sheaf is supported there.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.exists_iso_constantOn`: the diagonal as a part.
* `SatakeTheory.Tori.AcyclicOver.bijective_map_sheafPullback`: morphisms.
* `SatakeTheory.Tori.exists_characterFunctor_iso`: characters.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet AlgebraicGeometry
  DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

/-- Pullbacks have no homology over a locus if the sheaf has none. -/
theorem AcyclicOver.sheafPullback_obj {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k}
    {O : Set W.obj} {U V : Prestack k} {t : U ⟶ deRham W} {N : qcohHo.obj (op U)}
    (hN : AcyclicOver t O N) (f : V ⟶ U) : AcyclicOver (f ≫ t) O ((sheafPullback f).obj N) :=
  fun y hy n => (homologyVanishes_sheafPullback_iff f N y n).2 (hN _ hy n)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {ι κ : Type u} [Fintype ι] {φ : ι → κ} (hφ : Function.Surjective φ)

include hφ

/-- **The diagonal of a surjection** is the part where entries with the same image agree. -/
theorem exists_iso_constantOn :
    ∃ e : tuplesDeRham X κ ≅ subprestack (tuplesDeRham X ι) (subprestack.preimage_closed
        (cutOut_constantOn (Setoid.ker φ)).deRhamSet_closed (tuplesToPower X ι)),
      e.hom ≫ subprestackMap _ _ = tuplesDiagonal X φ := by
  obtain ⟨e, he⟩ := exists_iso_subprestack
    (isDiscreteLeftFibration_tuplesDiagonal X (Quotient.mk (Setoid.ker φ) : ι → Quotient _))
    (b := tuplesDiagonal X Quotient.out) (by
      rw [← tuplesDiagonal_comp, show Quotient.mk (Setoid.ker φ) ∘ Quotient.out = id from
        funext Quotient.out_eq, tuplesDiagonal_id])
    (subprestack.preimage_closed (cutOut_constantOn (Setoid.ker φ)).deRhamSet_closed
      (tuplesToPower X ι)) (range_tuplesDiagonal X _)
  let c := Setoid.quotientKerEquivOfSurjective φ hφ
  let i : tuplesDeRham X κ ≅ tuplesDeRham X (Quotient (Setoid.ker φ)) :=
    { hom := tuplesDiagonal X c
      inv := tuplesDiagonal X c.symm
      hom_inv_id := by rw [← tuplesDiagonal_comp, c.self_comp_symm, tuplesDiagonal_id]
      inv_hom_id := by rw [← tuplesDiagonal_comp, c.symm_comp_self, tuplesDiagonal_id] }
  exact ⟨i ≪≫ e, by rw [Iso.trans_hom, Category.assoc, he]; exact (tuplesDiagonal_comp X _ _).symm⟩

variable [CharZero k]

/-- **Morphisms out of a sheaf supported on a diagonal** are those of its restriction, also on a
prestack over the tuples. -/
theorem AcyclicOver.bijective_map_sheafPullback {U V : Prestack k} {p : U ⟶ tuplesDeRham X ι}
    {f : V ⟶ tuplesDeRham X κ} {b : V ⟶ U}
    (sq : IsPullback b.hom.left f.hom.left p.hom.left (tuplesDiagonal X φ).hom.left)
    {N : qcohHo.obj (op U)} (hN : AcyclicOver (p ≫ tuplesToPower X ι)
      (avoiding _ (constantOn X (Setoid.ker φ))) N) (G : qcohHo.obj (op U)) :
    Function.Bijective fun g : N ⟶ G => (sheafPullback b).map g := by
  obtain ⟨e, he⟩ := exists_iso_constantOn (X := X) hφ
  obtain ⟨E, hE, h⟩ := exists_sheafPullback_eq_of_isPullback _ e he sq
  have hr := hN.bijective_map (cutOut_constantOn (Setoid.ker φ)) G
  generalize restrictTo (p ≫ tuplesToPower X ι) (cutOut_constantOn (Setoid.ker φ)) = R at h hr
  rw [h]
  exact ((Functor.FullyFaithful.ofFullyFaithful E).map_bijective _ _).comp hr

/-- **Characters on a diagonal** are restrictions of characters with sheaves supported on it. -/
theorem exists_characterFunctor_iso {B : Prestack k} {Λ : Type u} [AddCommGroup Λ]
    (χ : Multiplicative Λ →* (SheafClasses B)ˣ) [Fintype κ] (l' : κ → Λ)
    (N' : qcohHo.obj (op (tuplesDeRham X κ))) :
    ∃ (l : ι → Λ) (N : qcohHo.obj (op (tuplesDeRham X ι))),
      AcyclicOver (tuplesToPower X ι) (avoiding _ (constantOn X (Setoid.ker φ))) N ∧
        Nonempty ((sheafPullback (spreadDiagonal X B φ)).obj ((characterFunctor X χ l).obj N) ≅
          (characterFunctor X χ l').obj N') := by
  classical
  obtain ⟨e, he⟩ := exists_iso_constantOn (X := X) hφ
  have := isEquivalence_sheafPullback_of_isIso e.hom
  obtain ⟨N, hN, ⟨i⟩⟩ := exists_acyclicOver_restrictTo_iso (tuplesToPower X ι)
    (cutOut_constantOn (Setoid.ker φ)) ((sheafPullback e.hom).objPreimage N')
  have iN : (sheafPullback (tuplesDiagonal X φ)).obj N ≅ N' :=
    eqToIso (congrArg (fun F : _ ⥤ _ => F.obj N)
      ((congrArg sheafPullback he.symm).trans (sheafPullback_comp _ _))) ≪≫
        (sheafPullback e.hom).mapIso i ≪≫ (sheafPullback e.hom).objObjPreimageIso N'
  -- the character at one entry of every fibre
  let l : ι → Λ := fun i => if Function.surjInv hφ (φ i) = i then l' (φ i) else 0
  have hl : (fun c => ∑ i with φ i = c, l i) = l' := funext fun c =>
    (Finset.sum_eq_single_of_mem (Function.surjInv hφ c) (by simp [Function.surjInv_eq hφ c])
      fun i hi hne => if_neg fun h => hne (h.symm.trans (by rw [(Finset.mem_filter.1 hi).2]))).trans
        (by simp [Function.surjInv_eq hφ c])
  obtain ⟨θ⟩ := nonempty_line_comp_sheafPullback_iso
    (show spreadDiagonal X B φ ≫ spreadProj X B ι = spreadProj X B κ ≫ tuplesDiagonal X φ from
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_spreadDiagonal X B hφ).w))
    (characterClass X χ ι (.ofAdd l) : SheafClasses _)
  have hc := congrArg Units.val (pullbackClass_spreadDiagonal X χ φ l)
  rw [hl] at hc
  exact ⟨l, N, hN, ⟨θ.app N ≪≫ eqToIso (congrArg (fun c => (tensorClass c).obj
    ((sheafPullback (spreadProj X B κ)).obj _)) hc) ≪≫ (characterFunctor X χ l').mapIso iN⟩⟩

end SatakeTheory.Tori

end
