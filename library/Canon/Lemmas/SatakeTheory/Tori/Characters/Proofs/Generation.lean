import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterClass
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DiagonalParts
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DistinctPushforward
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineFunctor
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Rigidity
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SupportedSheaves
import Canon.Lemmas.SatakeTheory.Tori.Characters.Representatives

/-!
# Characters detect sheaves on the spread prestack

A sheaf on `B_{X^J}` without maps from the sheaves `O(l) ⊗ p^* N`, for `l` a family of characters
and `N` a sheaf on the tuples of points, is zero, as soon as the same holds over the tuples of
distinct points of every finite set.

## Main results

* `SatakeTheory.Tori.isZero_restrictTo_of_characterFunctor`: diagonals;
* `SatakeTheory.Tori.isZero_of_characterFunctor`: the spread prestack.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

/-- An object without extensions by objects that a triangulated functor kills is recovered from its
value by a fully faithful right adjoint. -/
theorem isIso_unit_of_eq_zero {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ]
    [HasShift D ℤ] [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R) [R.Full]
    [R.Faithful] [F.CommShift ℤ] [F.IsTriangulated] {Z : C}
    (h : ∀ (K : C) (f : K ⟶ Z⟦(1 : ℤ)⟧), IsZero (F.obj K) → f = 0) : IsIso (adj.unit.app Z) := by
  obtain ⟨K, g, d, hT⟩ := distinguished_cocone_triangle (adj.unit.app Z)
  have := adj.counit_isIso_of_R_fully_faithful
  have hi : IsIso (F.map (adj.unit.app Z)) :=
    @isIso_of_comp_hom_eq_id _ _ _ _ _ (NatIso.isIso_app_of_isIso adj.counit (F.obj Z)) _
      (adj.left_triangle_components Z)
  have hK : IsZero (F.obj K) := (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hT)).2 hi
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ hT (𝟙 K) ((Category.id_comp d).trans (h K d hK))
  have hs' : s = 0 := (adj.homEquiv K (F.obj Z)).symm.injective (hK.eq_of_src _ _)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 ((IsZero.iff_id_eq_zero K).2
    (hs.trans ((congrArg (· ≫ _) hs').trans zero_comp)))

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) {B : Prestack k}
  {Λ : Type u} [AddCommGroup Λ] (χ : Multiplicative Λ →* (SheafClasses B)ˣ) {J : Type u}
  [Fintype J]

/-- **Restriction to a diagonal** of a sheaf without maps from characters is zero when sheaves on
the prestack of the classes are detected by characters. -/
theorem isZero_restrictTo_of_characterFunctor [IsProper X.hom] (r : Setoid J) [Fintype (Quotient r)]
    {Z : qcohHo.obj (op (spreadPrestack X B J))}
    (hZ : ∀ l N, Subsingleton ((characterFunctor X χ l).obj N ⟶ Z))
    (h : ∀ Z' : qcohHo.obj (op (spreadPrestack X B (Quotient r))),
      (∀ l N, Subsingleton ((characterFunctor X χ l).obj N ⟶ Z')) → IsZero Z') :
    IsZero ((restrictTo (spreadProj X B J ≫ tuplesToPower X J) (cutOut_constantOn r)).obj Z) := by
  classical
  obtain ⟨E, hE, e⟩ := exists_sheafPullback_spreadDiagonal_eq (X := X) B r
  obtain ⟨E', hE', e'⟩ := exists_sheafPullback_tuplesDiagonal_eq (X := X) r
  refine IsZero.of_full_of_faithful_of_isZero E _ ?_
  have hΔ := congrArg (fun F : _ ⥤ _ => F.obj Z) e
  refine hΔ ▸ h _ fun l' N' => ?_
  let _ : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Equiv.injective _)
  obtain ⟨l, rfl⟩ := (bijective_sum_class r).2 l'
  obtain ⟨N, hN, ⟨i⟩⟩ := exists_acyclicOver_restrictTo_iso (tuplesToPower X J)
    (cutOut_constantOn r) (E'.objPreimage N')
  have iN : (sheafPullback (tuplesDiagonal X (Quotient.mk r : J → Quotient r))).obj N ≅ N' :=
    eqToIso (congrArg (fun F : _ ⥤ _ => F.obj N) e') ≪≫ E'.mapIso i ≪≫ E'.objObjPreimageIso N'
  have hs := ((hN.line (p := spreadProj X B J) (cutOut_constantOn r)
    (characterClass X χ J (.ofAdd l.1))).subsingleton_restrictTo_iff (cutOut_constantOn r)).2
      (hZ l.1 N)
  obtain ⟨θ⟩ := nonempty_line_comp_sheafPullback_iso
    (show spreadDiagonal X B (Quotient.mk r : J → Quotient r) ≫ spreadProj X B J =
      spreadProj X B (Quotient r) ≫ tuplesDiagonal X (Quotient.mk r) from
        ObjectProperty.hom_ext _ (Over.OverMorphism.ext
          (isPullback_spreadDiagonal X B Quotient.mk_surjective).w))
    (characterClass X χ J (.ofAdd l.1) : SheafClasses _)
  have hc := congrArg Units.val (pullbackClass_spreadDiagonal X χ (Quotient.mk r) l.1)
  have hF : ∀ F : _ ⥤ qcohHo.obj (op (spreadPrestack X B (Quotient r))),
      F = restrictTo (spreadProj X B J ≫ tuplesToPower X J) (cutOut_constantOn r) ⋙ E →
        Subsingleton (F.obj ((characterFunctor X χ l.1).obj N) ⟶ F.obj Z) := by
    rintro _ rfl
    exact (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm.subsingleton
  have hN' := hF _ e
  let ψ : (characterFunctor X χ _).obj N' ≅ (sheafPullback (spreadDiagonal X B
      (Quotient.mk r : J → Quotient r))).obj ((characterFunctor X χ l.1).obj N) :=
    (characterFunctor X χ _).mapIso iN.symm ≪≫ eqToIso (congrArg (fun c => (tensorClass c).obj
      ((sheafPullback (spreadProj X B (Quotient r))).obj _)) hc).symm ≪≫ (θ.app N).symm
  exact ψ.homFromEquiv.subsingleton

omit [CharZero k] in
/-- Tuples of distinct points stay such when labels are left out. -/
theorem tuplesDiagonal_mem_distinctPoints {ι κ : Type u} {φ : ι → κ} (hφ : Function.Injective φ)
    {v : (tuplesDeRham X κ).points _⦋0⦌} (hv : v ∈ distinctPoints X κ) :
    (Hom.points (tuplesDiagonal X φ)).app _ v ∈ distinctPoints X ι := by
  let p := animatedAlgebras.reducedPiZero k
  obtain ⟨s, x, rfl⟩ : ∃ s x, v = elementsOverVertex p (tupleFunctor X κ) s x :=
    ⟨_, exists_eq_elementsOverVertex p (tupleFunctor X κ) v rfl⟩
  refine Set.mem_of_eq_of_mem (elementsOverMap_mk p (tupleDiagonal X φ) s x)
    (elementsOverVertex_mem_distinctPoints.2 fun K f hK => ?_)
  exact (elementsOverVertex_mem_distinctPoints.1 hv K f hK).comp hφ

variable {Y : Prestack k} {q : Y ⟶ tuplesDeRham X J}

/-- A sheaf that is zero over tuples of distinct points has no homology on the open stratum. -/
theorem acyclicOver_exactPart_bot {C : qcohHo.obj (op Y)}
    (hC : IsZero ((sheafPullback (subprestackMap Y
      (subprestack.preimage_closed distinctPoints_closed q))).obj C)) :
    AcyclicOver (q ≫ tuplesToPower X J) (exactPart (constantOn X) (avoidingOn X J) ⊥) C := by
  intro y hy n
  obtain ⟨v, hv, hvy⟩ := exists_distinct_of_mem_exactPart ⊥ hy
  have hP := subprestack.preimage_closed distinctPoints_closed q
  let w : (subprestack Y hP).points _⦋0⦌ := ⟨y.1.1, (vertex_mem_fullSubcomplex_iff _).2
    (Set.mem_preimage.2 (Set.mem_of_eq_of_mem hvy.symm
      (tuplesDiagonal_mem_distinctPoints X (fun _ _ h => Quotient.exact h) hv)))⟩
  obtain ⟨z, -, rfl⟩ := Types.exists_of_isPullback ((isPullback_dgPointsMap
    (subprestackMap Y hP)).map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) w y rfl
  exact (homologyVanishes_sheafPullback_iff _ C z n).1
    ((isZero_iff_forall_homologyVanishes _).1 hC z n)

/-- Over the tuples of distinct points, the characters are restrictions. -/
theorem exists_distinctCharacterFunctor_iso [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (m : J → Λ) (N : qcohHo.obj (op (distinctTuples X J))) :
    ∃ N', Nonempty ((distinctCharacterFunctor X χ m).obj N ≅
      (sheafPullback (distinctSpreadInclusion X B J)).obj ((characterFunctor X χ m).obj N')) := by
  obtain ⟨R, -, adj, hR, hR'⟩ := exists_pushforward_subprestackMap (Y := tuplesDeRham X J)
    distinctPoints_closed (isAffineMorphism_dgPointsMap_distinctInclusion X J)
  have := @Adjunction.counit_isIso_of_R_fully_faithful _ _ _ _ _ _ adj hR hR'
  obtain ⟨θ⟩ := nonempty_line_comp_sheafPullback_iso
    (subprestack.map_ι distinctPoints_closed (spreadProj X B J)
      (subprestack.preimage_closed distinctPoints_closed (spreadProj X B J)) fun _ h => h).symm
    (characterClass X χ J (.ofAdd m) : SheafClasses (spreadPrestack X B J))
  exact ⟨_, ⟨(distinctCharacterFunctor X χ m).mapIso (asIso (adj.counit.app N)).symm ≪≫
    (θ.app _).symm⟩⟩

section Triangulated

variable [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]

include hψ in
/-- A sheaf that is zero on the smaller diagonals has no extensions by sheaves that are zero over
the tuples of distinct points. -/
theorem eq_zero_of_isZero_distinct [IsProper X.hom] {C Z : qcohHo.obj (op Y)}
    (hS : ∀ r : Setoid J, ⊥ < r → IsZero ((restrictTo (q ≫ tuplesToPower X J)
      (cutOut_constantOn r)).obj Z))
    (hC : IsZero ((sheafPullback (subprestackMap Y
      (subprestack.preimage_closed distinctPoints_closed q))).obj C)) (f : C ⟶ Z⟦(1 : ℤ)⟧) :
    f = 0 := by
  have : Finite (Setoid J) := Finite.of_injective (fun r : Setoid J => r.r)
    fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun₂ h i j)
  have hz : ∀ r : Setoid J, ⊥ < r → ∀ m : ℤ, IsZero ((restrictTo (q ≫ tuplesToPower X J)
      (cutOut_constantOn r)).obj (Z⟦m⟧)) := fun r hr m =>
    (((restrictTo (q ≫ tuplesToPower X J)
      (cutOut_constantOn r)).commShiftIso m).app Z).isZero_iff.2
        ((shiftFunctor _ m).map_isZero (hS r hr))
  have h := (subsingleton_restrictTo_of_lt hψ cutOut_constantOn constantOn_sup ⊥
    (acyclicOver_exactPart_bot X hC) (G := Z)
      fun r hr m _ => ⟨fun a b => (hz r hr m).eq_of_tgt a b⟩).2 f
        fun r hr => (hz r hr 1).eq_of_tgt _ _
  have := isEquivalence_restrictTo_univ (t := q ≫ tuplesToPower X J)
    (cutOut_constantOn (⊥ : Setoid J)) (Set.eq_univ_of_forall fun _ {_ _} hij => congrArg _ hij)
  exact (restrictTo (q ≫ tuplesToPower X J)
    (cutOut_constantOn (⊥ : Setoid J))).map_injective (h.trans (Functor.map_zero _ _ _).symm)

end Triangulated

/-- **Characters detect sheaves on the spread prestack** when they do over the tuples of distinct
points of every finite set. -/
theorem isZero_of_characterFunctor [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (hD : ∀ (K : Type u) [Fintype K] (G : qcohHo.obj (op (distinctSpread X B K))),
      (∀ m N, Subsingleton ((distinctCharacterFunctor X χ m).obj N ⟶ G)) → IsZero G)
    {Z : qcohHo.obj (op (spreadPrestack X B J))}
    (hZ : ∀ l N, Subsingleton ((characterFunctor X χ l).obj N ⟶ Z)) : IsZero Z := by
  induction h : Fintype.card J using Nat.strong_induction_on generalizing J with | h n ih => ?_
  have hS : ∀ r : Setoid J, ⊥ < r → IsZero ((restrictTo (spreadProj X B J ≫ tuplesToPower X J)
      (cutOut_constantOn r)).obj Z) := fun r hr => by
    have := Fintype.ofFinite (Quotient r)
    refine isZero_restrictTo_of_characterFunctor X χ r hZ fun Z' hZ' => ih _ ?_ hZ' rfl
    exact h ▸ Fintype.card_lt_of_surjective_not_injective _ Quotient.mk_surjective fun hinj =>
      hr.not_ge fun _ _ hij => hinj (Quotient.sound hij)
  obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨R, -, adj, hR, hR'⟩ := exists_pushforward_distinct_preimage (spreadProj X B J)
  have h₁ := @isIso_unit_of_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ adj hR hR' _ _ Z
    fun K f hK => eq_zero_of_isZero_distinct X hψ hS hK f
  have h₂ : IsZero ((sheafPullback (distinctSpreadInclusion X B J)).obj Z) := hD J _ fun m N => by
    obtain ⟨N', ⟨e⟩⟩ := exists_distinctCharacterFunctor_iso X χ m N
    exact (e.homFromEquiv.trans ((adj.homEquiv _ _).trans
      (asIso (adj.unit.app Z)).homToEquiv.symm)).subsingleton_congr.2 (hZ m N')
  exact (IsZero.iff_id_eq_zero Z).2 ((asIso (adj.unit.app Z)).homToEquiv.injective
    ((adj.homEquiv _ _).symm.injective (h₂.eq_of_src _ _)))

end SatakeTheory.Tori

end
