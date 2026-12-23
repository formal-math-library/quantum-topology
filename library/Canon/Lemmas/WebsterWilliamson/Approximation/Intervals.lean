import Canon.Lemmas.CategoryTheory.Triangulated.FullUpTo
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedVanishing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.OneDegree

/-!
# Exact functors that are fully faithful on complexes in an interval

Let `G` be an exact functor of abelian categories and `P` a class of objects such that, in the
derived category, `G` is bijective on the maps to the objects in `P` from complexes in degrees at
most `n`. Then `G` is fully faithful on the complexes with cohomology in `P` in an interval of
length less than `n`, and the image consists of the complexes in this interval whose cohomology
comes from `P`. The inverse image along a map with `n`-acyclic fibres is an example.

## Main results

* `WebsterWilliamson.isFullUpTo_of_cohomologyProperty`
* `WebsterWilliamson.exists_mapDerivedPlus_iso`
-/

open CategoryTheory Limits DerivedCategory Pretriangulated Triangulated
  StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

/-- The lowest truncation of a complex is its lowest cohomology. -/
theorem nonempty_truncLE_iso_homology {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (K : Plus A) (d : ℤ) (hd : K.IsGE d) : Nonempty ((Plus.TStructure.t.truncLE d).obj K ≅
      ((Plus.singleFunctor A 0).obj ((Plus.homologyFunctor A d).obj K))⟦-d⟧) := by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  have : Plus.IsLE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsLE _ _)
  have : Plus.IsGE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsGE _ _)
  obtain ⟨W, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (Plus.ι.obj ((t.truncLE d).obj K)) d
  obtain ⟨i⟩ := nonempty_homology_truncLE_iso K le_rfl (c := d)
  let i' : W ≅ (Plus.homologyFunctor A d).obj K :=
    ((singleFunctorCompHomologyFunctorIso _ d).app W).symm ≪≫
      ((homologyFunctor _ d).mapIso e).symm ≪≫ i
  exact ⟨Plus.ι.preimageIso (Y := (Plus.singleFunctor _ d).obj W) e ≪≫
    ((Plus.singleFunctors _).shiftIso (-d) d 0 (by lia)).symm.app W ≪≫
      (shiftFunctor _ (-d)).mapIso ((Plus.singleFunctor _ 0).mapIso i')⟩

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {G : A ⥤ B} [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] {P : ObjectProperty A} [IsClosedUnderExact P] [P.ContainsZero] {n : ℤ}
  (h : ∀ S, P S → Plus.TStructure.t.IsFullUpTo G.mapDerivedPlus n ((Plus.singleFunctor A 0).obj S))

include h

/-- Let an exact functor be fully faithful for maps to the objects in `P` up to degree `n`. Then it
is fully faithful for maps to the bounded complexes in degrees at least `a` with cohomology in `P`
up to degree `n + a`. -/
theorem isFullUpTo_of_cohomologyProperty {K : Plus A} (hK : cohomologyProperty P K) {a b : ℤ}
    (ha : K.IsGE a) (hb : K.IsLE b) :
    Plus.TStructure.t.IsFullUpTo G.mapDerivedPlus (n + a) K := by
  let t : TStructure (Plus A) := Plus.TStructure.t
  obtain ⟨N, hN⟩ : ∃ N : ℕ, b < a + N := ⟨(b + 1 - a).toNat, by lia⟩
  induction N generalizing K a with
  | zero => exact t.isFullUpTo_of_isZero (t.isZero K b a (by lia))
  | succ N ih =>
    obtain ⟨W, hW, ⟨e⟩⟩ := exists_truncLE_iso hK ha
    have h₁ := ((h W hW).shift (-a) (n + a) (by lia)).of_iso e.symm
    have h₂ := (ih (cohomologyProperty_truncGT hK a) (a := a + 1) (inferInstanceAs (t.IsGE _ _))
      (inferInstanceAs (t.IsLE _ _)) (by lia)).of_le (m' := n + a) (by lia)
    exact h₁.ext₂ (t.triangleLEGT_distinguished a K) h₂

/-- Let an exact functor `G` be fully faithful for maps to the objects in `P` up to degree `n`. Then
a bounded complex in an interval of length less than `n` is the image of a complex with cohomology
in `P`, if the cohomology is the image of objects in `P`. -/
theorem exists_mapDerivedPlus_iso {N : Plus B}
    (hN : ∀ j, P.map G ((Plus.homologyFunctor B j).obj N)) {a b : ℤ} (ha : N.IsGE a)
    (hb : N.IsLE b) (hab : b < n + a) : ∃ K : Plus A, cohomologyProperty P K ∧ K.IsGE a ∧
      K.IsLE b ∧ Nonempty (G.mapDerivedPlus.obj K ≅ N) := by
  let t : TStructure (Plus A) := Plus.TStructure.t
  let t' : TStructure (Plus B) := Plus.TStructure.t
  have hP (S : B) (hS : IsZero S) : P.map G S :=
    let ⟨Z, hZ, hZ'⟩ := P.exists_prop_of_containsZero
    ⟨Z, hZ', ⟨(G.map_isZero hZ).iso hS⟩⟩
  have hz {N : Plus B} {a : ℤ} (ha : N.IsGE a) (hb : N.IsLE b) (hab : b < a) : ∃ K : Plus A,
      cohomologyProperty P K ∧ K.IsGE a ∧ K.IsLE b ∧ Nonempty (G.mapDerivedPlus.obj K ≅ N) :=
    let ⟨K, hK, hK'⟩ := (cohomologyProperty P).exists_prop_of_containsZero
    ⟨K, hK', t.isGE_of_isZero hK a, t.isLE_of_isZero hK b,
      ⟨(G.mapDerivedPlus.map_isZero hK).iso (t'.isZero N b a hab)⟩⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, b < a + M := ⟨(b + 1 - a).toNat, by lia⟩
  induction M generalizing N a with
  | zero => exact hz ha hb (by lia)
  | succ M ih =>
    obtain hba | hba := lt_or_ge b a
    · exact hz ha hb hba
    have h₀ : Plus.IsGE ((t'.truncGT a).obj N) (a + 1) := inferInstanceAs (t'.IsGE _ _)
    obtain ⟨K, hK, hKa, hKb, ⟨e₃⟩⟩ := ih (N := (t'.truncGT a).obj N) (a := a + 1) (fun j ↦ by
      obtain hj | hj := le_or_gt j a
      · exact hP _ (Plus.isZero_homology_of_isGE _ (a + 1) j (by lia))
      · exact (P.map G).prop_of_iso (nonempty_homology_truncGT_iso N hj).some.symm (hN j)) h₀
          (inferInstanceAs (t'.IsLE _ _)) (by lia) (by lia)
    obtain ⟨S, hS, ⟨s⟩⟩ := hN a
    obtain ⟨i⟩ := nonempty_truncLE_iso_homology N a ha
    let L : Plus A := ((Plus.singleFunctor A 0).obj S)⟦-a⟧
    let e₁ : G.mapDerivedPlus.obj L ≅ (t'.truncLE a).obj N :=
      (G.mapDerivedPlus.commShiftIso (-a)).app _ ≪≫ (shiftFunctor _ (-a)).mapIso
        ((singlePlusIso G).app S ≪≫ (Plus.singleFunctor B 0).mapIso s) ≪≫ i.symm
    have hL : t.IsFullUpTo G.mapDerivedPlus (n + a - 1) (L⟦(1 : ℤ)⟧) :=
      ((h S hS).shift (-a) (n + a) (by lia)).shift 1 (n + a - 1) (by lia)
    obtain ⟨K', f, g, δ, hT, e⟩ := G.mapDerivedPlus.exists_triangle_iso
      (t'.triangleLEGT_distinguished a N) e₁ e₃ (hL.surjective K (t.isLE_of_le K b _))
    have h₁ : t.IsGE ((Plus.singleFunctor A 0).obj S) 0 := inferInstanceAs (Plus.IsGE _ _)
    have h₂ : t.IsLE ((Plus.singleFunctor A 0).obj S) 0 := inferInstanceAs (Plus.IsLE _ _)
    have h₁ : t.IsGE L a := t.isGE_shift _ 0 (-a) a
    have h₂ : t.IsLE L a := t.isLE_shift _ 0 (-a) a
    refine ⟨K', (cohomologyProperty P).ext_of_isTriangulatedClosed₂ _ hT
      ((cohomologyProperty P).le_shift (-a) _ fun j ↦ prop_homologyFunctor_obj le_rfl
        (ObjectProperty.le_triangEnvelope _ _ (P.prop_map_obj _ hS)) j) hK,
      t.isGE₂ _ hT a h₁ (t.isGE_of_ge K a (a + 1)), t.isLE₂ _ hT b (t.isLE_of_le L a b) hKb, e⟩

end WebsterWilliamson
