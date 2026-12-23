import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.Families
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.NestedBoxes
import Canon.Lemmas.PointedMorita.BoxLabels
import Canon.Lemmas.PointedMorita.Positions

/-!
# Constructible factorization algebras on Euclidean space from algebras on basic boxes

A box is basic for a stratification of `ℝⁿ` if it meets at most one hyperplane perpendicular to each
axis. An algebra over the families of basic boxes that inverts the renumberings which keep flats
extends to a factorization algebra on `ℝⁿ` that is constructible for the stratification, and
constructible factorization algebras invert these renumberings.

## Main definitions

* `FactorizationHomology.Stratification.basicBoxes`

## Main results

* `FactorizationHomology.Stratification.exists_constructible_of_boxes`
* `FactorizationHomology.Stratification.isCoCartesianEdge_of_constructible`
-/

universe u

open CategoryTheory SSet Simplicial Opposite TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

/-- A box is basic if and only if each of its sides contains at most one hyperplane. -/
theorem RnBox.isBasic_iff {n : ℕ} {K : Fin n → SimplexCategory} {s : ∀ d, Fin (K d).len → ℝ}
    {c : RnBox n} : c.IsBasic s ↔ ∀ d i j, s d i ∈ Set.Ioo (c.lo d) (c.hi d) →
      s d j ∈ Set.Ioo (c.lo d) (c.hi d) → i = j := by
  refine forall_congr' fun d => ?_
  have h : (stopLabel (s d) (c.hi d) : ℕ) = startLabel (s d) (c.lo d) +
      (Finset.univ.filter fun i => s d i ∈ Set.Ioo (c.lo d) (c.hi d)).card := by
    show (Finset.univ.filter fun i => s d i < c.hi d).card =
      (Finset.univ.filter fun i => s d i ≤ c.lo d).card + _
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      have := c.lo_lt_hi d
      simp only [Finset.mem_filter_univ, Finset.mem_union, Set.mem_Ioo]
      constructor
      · exact fun h => (le_or_gt (s d i) (c.lo d)).imp_right fun h' => ⟨h', h⟩
      · rintro (h | h)
        exacts [h.trans_lt this, h.2]
    · simp only [Finset.disjoint_filter, Set.mem_Ioo]
      exact fun i _ h h' => h.not_gt h'.1
  rw [h, Nat.add_le_add_iff_left, Finset.card_le_one]
  simp only [Finset.mem_filter_univ]
  exact ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩

namespace Stratification

variable {n m : ℕ} (X : Stratification n m) (𝒯 : Set (Set (Fin n)))

/-- The boxes that meet at most one hyperplane perpendicular to each axis. -/
def basicBoxes : Set (RnBox n) :=
  {b | b.IsBasic (K := fun d => X.index (Fin.castAdd m d.castSucc)) X.cut}

/-- The coordinates of the hyperplanes perpendicular to an axis. -/
def marks (d : Fin n) : Finset ℝ :=
  Finset.univ.image (X.cut d)

/-- Basic boxes form a basis. -/
theorem isBoxBasis_basicBoxes : IsBoxBasis X.basicBoxes where
  lower _ _ h hb := RnBox.IsBasic.of_le hb h
  exists_mem x := by
    have hU : IsOpen (⋂ d, ⋂ i, ⋂ _ : X.cut d i ≠ x d,
        (fun y : Fin n → ℝ => y d) ⁻¹' {X.cut d i}ᶜ) :=
      isOpen_iInter_of_finite fun d => isOpen_iInter_of_finite fun i =>
        isOpen_iInter_of_finite fun _ => isOpen_compl_singleton.preimage (continuous_apply d)
    obtain ⟨c, hc, h⟩ := RnBox.exists_mem_subset hU
      (Set.mem_iInter₂.2 fun d i => Set.mem_iInter.2 fun h => h.symm)
    have key : ∀ d i, X.cut d i ∈ Set.Ioo (c.lo d) (c.hi d) → X.cut d i = x d := fun d i hi => by
      by_contra hne
      refine Set.mem_iInter.1 (Set.mem_iInter₂.1 (h (a := Function.update c.center d (X.cut d i))
        fun j _ => ?_) d i) hne (Function.update_self _ _ _)
      by_cases hj : j = d
      · subst hj
        simpa using hi
      · simpa [hj] using c.center_mem j trivial
    exact ⟨c, RnBox.isBasic_iff.2 fun d i j hi hj => (X.strictMono_cut d).injective
      ((key d i hi).trans (key d j hj).symm), hc ▸ c.center_mem⟩

/-- A basic box meets at most one flat. -/
theorem meetsOnce_of_mem_basicBoxes : ∀ b ∈ X.basicBoxes, b.MeetsOnce X.marks 𝒯 := by
  intro b hb T _ _ d _ s hs s' hs' h₁ h₂ h₃ h₄
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs'
  exact congrArg _ (RnBox.isBasic_iff.1 hb d i j ⟨h₁, h₂⟩ ⟨h₃, h₄⟩)

variable {C : SymmetricMonoidalInfinityCategory.{u + 1}}
  (hC : IsGood C.proj)
  {W : SSet.{u + 1}} (i : W ≅ boxPart.{u + 1} X.basicBoxes)

include hC

/-- **Algebras on basic boxes extend to constructible factorization algebras.** -/
theorem exists_constructible_of_boxes (E : W ⟶ C.total)
    (hE : E ≫ C.proj = i.hom ≫ boxPartι _ ≫ OpenFam.proj _)
    (hsel : ∀ ⦃U V : (BoxTuple.allIn X.basicBoxes).FullSubcategory⦄ (f : U ⟶ V),
      BoxTuple.IsSelection f.hom →
        IsCoCartesianEdge C.proj (E.app _ (i.inv.app _ (selectionEdge f))))
    (hre : ∀ ⦃U V : (BoxTuple.allIn X.basicBoxes).FullSubcategory⦄ (f : U ⟶ V),
      BoxTuple.keepsFlats X.marks 𝒯 f.hom →
        IsCoCartesianEdge C.proj (E.app _ (i.inv.app _ (selectionEdge f)))) :
    ∃ F : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total,
      (IsFactorizationAlgebra C F ∧ ∀ (U V : Opens (ULift.{u + 1} (Fin n → ℝ))) (h : U ≤ V),
        IsOpenBox U → IsOpenBox V → X.MeetSameFlats 𝒯 U V → IsInvertibleEdge (Edge.mk'
          (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h)))))) ∧
        AreNaturallyEquivalentOver C.proj ((i.hom ≫ boxPartι _) ≫ F) E := by
  obtain ⟨F, hF, hlev, e⟩ := exists_factorizationAlgebra_of_boxBasis i hC X.isBoxBasis_basicBoxes
    (X.meetsOnce_of_mem_basicBoxes 𝒯) E hE hsel hre
  refine ⟨F, ⟨hF, fun U V h hU hV hUV => ?_⟩, e⟩
  obtain ⟨a, rfl⟩ := hU.exists_eq
  obtain ⟨c, rfl⟩ := hV.exists_eq
  have h' : (⟨a.set, a.isOpen_set⟩ : Opens (Fin n → ℝ)) ≤ ⟨c.set, c.isOpen_set⟩ :=
    (BoxesIn.liftOpens n).le_iff_le.1 h
  refine hlev h' (BoxesInOne.isWeakEquivalence_level_of_le X.isBoxBasis_basicBoxes
    (X.meetsOnce_of_mem_basicBoxes 𝒯) (RnBox.set_subset_iff.1 h') fun T hT x hx hxT => ?_)
  obtain ⟨y, hy, e⟩ := (hUV T hT ⟨x⟩ fun d hd => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hxT d hd)
    exact ⟨i, hi⟩).2 ⟨⟨x⟩, hx, fun _ _ => rfl⟩
  exact ⟨y.down, hy, e⟩

omit hC in
/-- A constructible factorization algebra sends the renumberings of basic boxes that keep flats to
coCartesian edges. -/
theorem isCoCartesianEdge_of_constructible
    {F : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total}
    (hF : IsOperadMap (OpenFam.proj _) C.proj F)
    (hc : ∀ (U V : Opens (ULift.{u + 1} (Fin n → ℝ))) (h : U ≤ V), IsOpenBox U → IsOpenBox V →
      X.MeetSameFlats 𝒯 U V → IsInvertibleEdge (Edge.mk'
        (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h))))))
    {U V : (BoxTuple.allIn X.basicBoxes).FullSubcategory} (f : U ⟶ V)
    (hf : BoxTuple.keepsFlats X.marks 𝒯 f.hom) :
    IsCoCartesianEdge C.proj (F.app _ (selectionEdge f).1) := by
  refine isCoCartesianEdge_selectionEdge_of_reindexing hF f hf.1 fun a b h => ?_
  have key : ∀ c : RnBox n, IsOpenBox.{u + 1} c.openSet := fun c =>
    ⟨c.lo, c.hi, c.lo_lt_hi, rfl⟩
  refine hc _ _ _ (key _) (key _) fun T hT x hx =>
    ⟨fun ⟨y, hy, e⟩ => ⟨y, RnBox.set_mono (f.hom.2.1 a b h) hy, e⟩, fun ⟨y, hy, e⟩ => ?_⟩
  have hx' : ∀ d ∈ T, x.down d ∈ X.marks d := fun d hd =>
    let ⟨i, hi⟩ := hx d hd
    Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩
  have hb : (V.obj.box b).Meets X.marks T := fun d hd =>
    ⟨x.down d, hx' d hd, e d hd ▸ (hy d trivial).1, e d hd ▸ (hy d trivial).2⟩
  have ha := hf.2 a b h T hT hb
  have hab := f.hom.2.1 a b h
  classical
  refine ⟨⟨fun d => if d ∈ T then x.down d else (U.obj.box a).center d⟩, fun d _ => ?_,
    fun d hd => if_pos hd⟩
  by_cases hd : d ∈ T
  · obtain ⟨s, hs, h₁, h₂⟩ := ha d hd
    obtain rfl : s = x.down d := X.meetsOnce_of_mem_basicBoxes 𝒯 _ (V.property b) T hT hb d hd s hs
      _ (hx' d hd) ((hab d).1.trans_lt h₁) (h₂.trans_le (hab d).2) (e d hd ▸ (hy d trivial).1)
      (e d hd ▸ (hy d trivial).2)
    simpa [hd] using ⟨h₁, h₂⟩
  · simpa [hd] using (U.obj.box a).center_mem d trivial

end Stratification

end FactorizationHomology

end
