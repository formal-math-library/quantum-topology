import Canon.Lemmas.MainEquivalence.FieldPoints.Retracts
import Canon.Lemmas.MainEquivalence.LeviWeights.LowerParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordColours
import Canon.Lemmas.MainEquivalence.Reducible.SplitCones

/-!
# Words and their highest parts

Let each label of a word project to a part of one weight, which contains all vectors of at least
this weight, and let the sum of these weights be zero.  Then the word of the labels projects to that
of the parts, and the cone of this map is built from colours of negative weight.

## Main results

* `SatakeTheory.MainEquivalence.prop_obj_labelWords`: words of pure labels.
* `SatakeTheory.MainEquivalence.trW_map_labelWords`: the projection to the highest part.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor
  _root_.MainEquivalence ClassicalLanglands HopfAlgebra

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  [ConnectedSpace (PrimeSpectrum B)] {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {BM : Prestack k}
  {ηM : classifyingPoints k B ⟶ BM.obj} (hB : IsReductive k B) {G : _}
  (hG : IsRealisation ηM G) {n : ℕ}

include hB

/-- **Words of pure labels** lie in each thick subcategory that contains the colours of the same
weight. -/
theorem prop_obj_labelWords {Q : ObjectProperty (StableHomotopy (isStableCategory_qcoh
      (localSystems X BM)))} [Q.IsClosedUnderFiniteProducts] [Q.IsStableUnderRetracts] {b : ℤ}
    {a : Fin n → ℤ} (h : ∀ E, IsWeightColour X ηM ζ (b + ∑ j, a j) E → Q E)
    {U : FDComod.{u, u} k B} {W : Fin n → FDComod.{u, u} k B} (hU : HasWeight ζ b U)
    (hW : ∀ j, HasWeight ζ (a j) (W j)) (x : point k ⟶ schemeDeRham X)
    (P : sheafColours (pointTuples X n)) :
    Q ((ofSheafColours _).obj ((labelWords x hG.sheaves (𝟭 _) n).obj ((U, W), P))) := by
  have := hG.additive_sheaves
  have := additive_ofSheafColours (localSystems X BM)
  obtain ⟨m, U', i, r, hU', hr⟩ := hU.exists_simpleParts hB
  choose J W' i' r' hW' hr' using fun j => (hW j).exists_simpleParts hB
  have key : ∑ t, _ = 𝟙 _ := isSumFor_labelWords (x := x) (V := hG.sheaves) (E := 𝟭 _)
    (ofSheafColours (localSystems X BM)) hr hr' P
  simp only [Functor.map_comp] at key
  refine ObjectProperty.prop_of_sum_eq_id (fun t => h _ ?_) key
  obtain ⟨N, E, hE, ⟨j⟩⟩ := exists_isColour_labelWords x hG.sheaves (𝟭 _)
    (U' t.1, fun j => W' j (t.2 j)) P
  obtain ⟨m, V, w, v, N', hV, hw, hc⟩ := hE.isWeightColour_tensor_value (fun j =>
    ⟨(hW' j (t.2 j)).1, (hW' j (t.2 j)).2, hG.isRepresentationClass_sheaves _⟩)
      ⟨(hU' t.1).1, (hU' t.1).2, hG.isRepresentationClass_sheaves _⟩ x
  exact ⟨m, V, w, v, N', hV, hw, (exists_isUniversalArrowTo_iff (Iso.refl _) j.symm).1 hc⟩

/-- **Words and their highest parts** differ by words of smaller weight. -/
theorem trW_map_labelWords (hζ : IsCentralCocharacter ζ) {b : ℤ}
    {a : Fin n → ℤ} (h₀ : b + ∑ j, a j = 0) {U U₀ : FDComod.{u, u} k B}
    {W W₀ : Fin n → FDComod.{u, u} k B} {i : U₀ ⟶ U} {p : U ⟶ U₀} (hp : i ≫ p = 𝟙 U₀)
    (hU₀ : HasWeight ζ b U₀)
    (hU : ∀ c, b ≤ c → FDComod.weightSpace ζ U c ≤ LinearMap.range (FDComod.Hom.toLinearMap i))
    {i' : W₀ ⟶ W} {p' : W ⟶ W₀} (hp' : i' ≫ p' = 𝟙 W₀) (hW₀ : ∀ j, HasWeight ζ (a j) (W₀ j))
    (hW : ∀ j c, a j ≤ c →
      FDComod.weightSpace ζ (W j) c ≤ LinearMap.range (FDComod.Hom.toLinearMap (i' j)))
    (x : point k ⟶ schemeDeRham X) (P : sheafColours (pointTuples X n)) :
    (ObjectProperty.localizingClosure.{u} fun E : StableHomotopy (isStableCategory_qcoh
      (localSystems X BM)) => ∃ d < 0, IsWeightColour X ηM ζ d E).trW
        ((ofSheafColours _).map ((labelWords x hG.sheaves (𝟭 _) n).map
          (Prod.mkHom (Prod.mkHom p p') (𝟙 P)))) := by
  classical
  have := hG.additive_sheaves
  have := additive_ofSheafColours (localSystems X BM)
  obtain ⟨S, _, V, u, r, w, hV, hw₀, hw, hr₀, hr⟩ := exists_lowerParts hζ hp hU₀ hU
  choose S' _ V' u' r' w' hV' hw₀' hw' hr₀' hr' using fun j =>
    exists_lowerParts hζ (congrFun hp' j) (hW₀ j) (hW j)
  let F := labelWords x hG.sheaves (𝟭 _) n ⋙ ofSheafColours (localSystems X BM)
  let f : F.obj ((U, W), P) ⟶ F.obj ((U₀, W₀), P) := F.map (Prod.mkHom (Prod.mkHom p p') (𝟙 P))
  let s : F.obj ((U₀, W₀), P) ⟶ F.obj ((U, W), P) := F.map (Prod.mkHom (Prod.mkHom i i') (𝟙 P))
  have hs : s ≫ f = 𝟙 _ := (F.map_comp _ _).symm.trans ((congrArg F.map
    (Prod.ext (Prod.ext hp hp') (Category.comp_id (𝟙 P)))).trans (F.map_id ((U₀, W₀), P)))
  obtain ⟨Z, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  refine ObjectProperty.trW.mk _ hT fun Q hQ hSQ => ?_
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BM)) (isCocomplete_qcoh (localSystems X BM))
  have := ObjectProperty.IsLocalizing.isStableUnderRetracts Q
  have key : ∑ t, _ = 𝟙 _ := isSumFor_labelWords (x := x) (V := hG.sheaves) (E := 𝟭 _)
    (ofSheafColours (localSystems X BM)) hr hr' P
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (none, fun _ => none)] at key
  simp only [Functor.map_comp] at key
  refine ObjectProperty.prop_obj₃_of_sum (P := Q)
    (J := { t : Option S × ∀ j, Option (S' j) // t ≠ (none, fun _ => none) })
    (Z := fun t => F.obj ((V t.1.1, fun j => V' j (t.1.2 j)), P)) (fun t => ?_) hT hs
    (a := fun t => F.map ((r t.1.1, fun j => r' j (t.1.2 j)), 𝟙 P))
    (b := fun t => F.map ((u t.1.1, fun j => u' j (t.1.2 j)), 𝟙 P)) (Eq.trans ?_ key)
  · have hle (o : Option S) : w o ≤ b := Option.casesOn o hw₀.le fun c => (hw c).le
    have hle' (j) (o : Option (S' j)) : w' j o ≤ a j :=
      Option.casesOn o (hw₀' j).le fun c => (hw' j c).le
    refine prop_obj_labelWords hB hG (fun E hE => hSQ _ ⟨_, ?_, hE⟩) (hV _) (fun j => hV' j _) x P
    rw [← h₀]
    obtain ⟨⟨o, q⟩, ht⟩ := t
    rcases o with _ | c
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 fun h => ht (congrArg (Prod.mk none) h)
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hj
      exact add_lt_add_of_le_of_lt (hle _) (Finset.sum_lt_sum (fun j _ => hle' j (q j))
        ⟨j, Finset.mem_univ j, (congrArg (w' j) hc).trans_lt (hw' j c)⟩)
    · exact add_lt_add_of_lt_of_le (hw c) (Finset.sum_le_sum fun j _ => hle' j (q j))
  · refine congrArg (· + _) ((F.map_comp _ _).symm.trans (Eq.trans (congrArg F.map ?_)
      (F.map_comp _ _)))
    exact Prod.ext (Prod.ext hr₀.symm (funext fun j => (hr₀' j).symm)) rfl

end SatakeTheory.MainEquivalence

end
