import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Existence
import Canon.Lemmas.SatakeTheory.Existence.PointwiseTensor.TupleTransport

/-!
# Objects over two copies of a tuple are determined by their members

In a coCartesian family `q : X ⟶ S × N(Fin_*)` of symmetric monoidal infinity-categories maps to
objects over two copies of the tuples are naturally equivalent as soon as their members over either
copy are.

## Main results

* `InfinityCat.areNaturallyEquivalentOver_of_members`
* `InfinityCat.PointwiseTensor.areNaturallyEquivalentOver_of_copies`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace InfinityCat

/-- Pairs over the base whose members are naturally equivalent are naturally equivalent. -/
theorem areNaturallyEquivalentOver_of_members {E E' B P K : SSet.{u}} {p : E ⟶ B} {p' : E' ⟶ B}
    {a : P ⟶ E} {b : P ⟶ E'} (hp : IsCoCartesianFibration p) (hp' : IsCoCartesianFibration p')
    (sq : IsPullback a b p p') {f g : K ⟶ P} (h : AreNaturallyEquivalentOver p (f ≫ a) (g ≫ a))
    (h' : AreNaturallyEquivalentOver p' (f ≫ b) (g ≫ b)) :
    AreNaturallyEquivalentOver (a ≫ p) f g := by
  obtain ⟨v, hv, hv₀, hv₁⟩ :=
    (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hp).1 h
  obtain ⟨w, hw, hw₀, hw₁⟩ :=
    (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hp').1 h'
  have e : v ≫ p = w ≫ p' := by
    rw [hv.comp_eq, hw.comp_eq, Category.assoc, Category.assoc, sq.w]
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy
    (hp.comp_of_isPullback hp' sq)).2 ⟨sq.lift v w e, ⟨?_, fun k => ?_⟩, sq.hom_ext ?_ ?_,
      sq.hom_ext ?_ ?_⟩
  · rw [sq.lift_fst_assoc, hv.comp_eq, Category.assoc]
  · refine isCoCartesianEdge_comp_of_isPullback sq ?_ ?_
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst]
      exact hv.component k
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_snd]
      exact hw.component k
  · rw [Category.assoc, sq.lift_fst, hv₀]
  · rw [Category.assoc, sq.lift_snd, hw₀]
  · rw [Category.assoc, sq.lift_fst, hv₁]
  · rw [Category.assoc, sq.lift_snd, hw₁]

namespace PointwiseTensor

variable {X S K : SSet.{u}} [Quasicategory S] {q : X ⟶ S ⊗ NFin.{u}} (hq : IsCoCartesianFamily q)
  {g : K ⟶ S ⊗ NFin.{u}}

include hq

/-- **Objects over two copies are determined by their members.** -/
theorem areNaturallyEquivalentOver_of_copies {c c' : K ⟶ X} {m m' : Fin 2 → (K ⟶ X)}
    (h : ∀ j, IsTupleTransport q g (copy j) c (m j))
    (h' : ∀ j, IsTupleTransport q g (copy j) c' (m' j))
    (hm : ∀ j, AreNaturallyEquivalentOver q (m j) (m' j)) : AreNaturallyEquivalentOver q c c' := by
  have := quasicategory_tensor_NFin S
  have := hq.1.1
  have hw : pullback.fst q (doubleMap S) ≫ q = doubledProj q ≫ doubleMap S := pullback.condition
  choose R Θ hR using fun j : Fin 2 =>
    PointwiseTensor.exists_operation hq.1 (doubledProj q) (copy.{u} j) _ hw
  let F : doubled q ⟶ Limits.pullback q q :=
    pullback.lift (R 0) (R 1) ((hR 0).finish_comp.trans (hR 1).finish_comp.symm)
  have hF₀ : F ≫ pullback.fst q q = R 0 := pullback.lift_fst _ _ _
  have hF₁ : F ≫ pullback.snd q q = R 1 := pullback.lift_snd _ _ _
  have hsrc : IsCoCartesianFibration (doubledProj q) :=
    hq.1.of_isPullback (IsPullback.of_hasPullback _ _)
  have htgt : IsCoCartesianFibration (pairsProj q) :=
    hq.1.comp_of_isPullback hq.1 (IsPullback.of_hasPullback q q)
  have := htgt.1
  have := hsrc.1
  obtain ⟨J, N, -, hJ, ⟨hN₀, hN₁, hN, hNi⟩, -⟩ :=
    (isEquivalence_toPairs hq hR hF₀ hF₁).exists_inverse_over_isofibration
      (isIsofibration_of_isCoCartesianFibration hsrc) (toPairs_proj hR hF₀)
  have hNe : AreNaturallyEquivalentOver (doubledProj q) (F ≫ J) (𝟙 _) :=
    areNaturallyEquivalentOver_of_transformation N hN₀ hN₁
      (by rw [hN, Category.assoc, hJ, toPairs_proj hR hF₀]) hNi
  -- the maps to the objects over two copies, with their members
  have hc {d : K ⟶ X} {n : Fin 2 → (K ⟶ X)} (hd : ∀ j, IsTupleTransport q g (copy j) d (n j)) :
      ∃ f : K ⟶ doubled q, f ≫ pullback.fst q (doubleMap S) = d ∧
        ∀ j, AreNaturallyEquivalentOver q (f ≫ R j) (n j) := by
    obtain ⟨f, hf, hfg⟩ : ∃ f : K ⟶ doubled q, f ≫ pullback.fst q (doubleMap S) = d ∧
        f ≫ doubledProj q = g :=
      ⟨pullback.lift d g (hd 0).start_comp, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    refine ⟨f, hf, fun j => ?_⟩
    have h := ((hR j).precomp f).isTupleTransport
    rw [hf, hfg] at h
    exact h.equivalent hq.1 (hd j) (CatTransfer.areNaturallyEquivalentOver_rfl d)
  obtain ⟨f, rfl, hf⟩ := hc h
  obtain ⟨f', rfl, hf'⟩ := hc h'
  have hR' (j : Fin 2) : AreNaturallyEquivalentOver q (f ≫ R j) (f' ≫ R j) :=
    CatTransfer.areNaturallyEquivalentOver_trans hq.1 (hf j)
      (CatTransfer.areNaturallyEquivalentOver_trans hq.1 (hm j)
        (CatTransfer.areNaturallyEquivalentOver_symm hq.1 (hf' j)))
  have hF : AreNaturallyEquivalentOver (pairsProj q) (f ≫ F) (f' ≫ F) :=
    areNaturallyEquivalentOver_of_members hq.1 hq.1 (IsPullback.of_hasPullback q q)
      (by rw [Category.assoc, Category.assoc, hF₀]; exact hR' 0)
      (by rw [Category.assoc, Category.assoc, hF₁]; exact hR' 1)
  have key (f : K ⟶ doubled q) : AreNaturallyEquivalentOver (doubledProj q) ((f ≫ F) ≫ J) f := by
    simpa using CatTransfer.areNaturallyEquivalentOver_comp_left f hNe
  obtain ⟨v, v₀, v₁, hv, hvi⟩ := (CatTransfer.areNaturallyEquivalentOver_trans hsrc
    (CatTransfer.areNaturallyEquivalentOver_symm hsrc (key f))
      (CatTransfer.areNaturallyEquivalentOver_trans hsrc
        (CatTransfer.areNaturallyEquivalentOver_comp_right J hJ hF) (key f'))
          ).exists_invertibleTransformation
  have : Quasicategory X := quasicategory_of_innerFibration q
  have : Quasicategory (doubled q) := quasicategory_of_innerFibration (doubledProj q)
  refine areNaturallyEquivalentOver_of_transformation (v ≫ pullback.fst q (doubleMap S))
    (by rw [reassoc_of% v₀]) (by rw [reassoc_of% v₁]) ?_ (hvi.image _)
  rw [Category.assoc, hw, reassoc_of% hv, Category.assoc, hw]

end PointwiseTensor

end InfinityCat

end
