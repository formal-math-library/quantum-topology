import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Generated

/-!
# Complexes in a subcategory that contains their cohomology

## Main result

* `WebsterWilliamson.prop_of_homology`: a triangulated subcategory contains a complex, if it
  contains its cohomology.
-/

open CategoryTheory Limits DerivedCategory

namespace WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- The truncations of a complex have its cohomology. -/
theorem nonempty_homology_trunc_iso (K : Plus A) (d : ℤ) :
    Nonempty ((Plus.homologyFunctor A d).obj ((Plus.TStructure.t.truncLE d).obj K) ≅
      (Plus.homologyFunctor A d).obj K) ∧ ∀ j > d, Nonempty ((Plus.homologyFunctor A j).obj K ≅
        (Plus.homologyFunctor A j).obj ((Plus.TStructure.t.truncGT d).obj K)) := by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  have : Plus.IsLE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsLE _ _)
  have : Plus.IsGE ((t.truncGT d).obj K) (d + 1) := inferInstanceAs (t.IsGE _ _)
  have hT := Plus.ι.map_distinguished _ (t.triangleLEGT_distinguished d K)
  have h₁ (j : ℤ) (hj : d < j) := Plus.isZero_homology_of_isLE ((t.truncLE d).obj K) d j hj
  have h₃ (j : ℤ) (hj : j ≤ d) :=
    Plus.isZero_homology_of_isGE ((t.truncGT d).obj K) (d + 1) j (by lia)
  constructor
  · have : Epi ((Plus.homologyFunctor A d).map ((t.truncLEι d).app K)) :=
      (HomologySequence.epi_homologyMap_mor₁_iff _ hT d).2 ((h₃ d le_rfl).eq_of_tgt _ _)
    have : Mono ((Plus.homologyFunctor A d).map ((t.truncLEι d).app K)) :=
      (HomologySequence.mono_homologyMap_mor₁_iff _ hT (d - 1) d).2 ((h₃ _ (by lia)).eq_of_src _ _)
    have := isIso_of_mono_of_epi ((Plus.homologyFunctor A d).map ((t.truncLEι d).app K))
    exact ⟨asIso ((Plus.homologyFunctor A d).map ((t.truncLEι d).app K))⟩
  · intro j hj
    have : Mono ((Plus.homologyFunctor A j).map ((t.truncGTπ d).app K)) :=
      (HomologySequence.mono_homologyMap_mor₂_iff _ hT j).2 ((h₁ j hj).eq_of_src _ _)
    have : Epi ((Plus.homologyFunctor A j).map ((t.truncGTπ d).app K)) :=
      (HomologySequence.epi_homologyMap_mor₂_iff _ hT j (j + 1)).2 ((h₁ _ (by lia)).eq_of_tgt _ _)
    have := isIso_of_mono_of_epi ((Plus.homologyFunctor A j).map ((t.truncGTπ d).app K))
    exact ⟨asIso ((Plus.homologyFunctor A j).map ((t.truncGTπ d).app K))⟩

/-- Let a triangulated subcategory contain the cohomology objects of a complex and all complexes
with cohomology in `P`. If the cohomology in large degrees lies in `P`, then it contains the
complex. -/
theorem prop_of_homology {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    {T : ObjectProperty (Plus A)} [T.IsTriangulated] [T.IsClosedUnderIsomorphisms]
    (hP : cohomologyProperty P ≤ T) {n : ℤ} {K : Plus A}
    (hn : ∀ j > n, P ((Plus.homologyFunctor A j).obj K))
    (hK : ∀ j, T ((Plus.singleFunctor A 0).obj ((Plus.homologyFunctor A j).obj K))) : T K := by
  let t : Triangulated.TStructure (Plus A) := Plus.TStructure.t
  obtain ⟨m, hm⟩ : ∃ m : ℕ, K.IsGE (n + 1 - m) := by
    obtain ⟨a, ha⟩ := K.property
    have : t.IsGE K a := (K.isGE_ι_obj_iff a).1 ha
    exact ⟨(n + 1 - a).toNat, t.isGE_of_ge K _ a (by lia)⟩
  induction m generalizing K with
  | zero =>
    have : K.IsGE (n + 1) := by simpa using hm
    exact hP _ fun j ↦ (lt_or_ge n j).elim (hn j) fun hj ↦
      P.prop_of_isZero (Plus.isZero_homology_of_isGE K (n + 1) j (by lia))
  | succ m ih =>
    let d : ℤ := n + 1 - ((m + 1 : ℕ) : ℤ)
    obtain ⟨⟨e⟩, e'⟩ := nonempty_homology_trunc_iso K d
    have : K.IsGE d := hm
    have : Plus.IsLE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsLE _ _)
    have : Plus.IsGE ((t.truncLE d).obj K) d := inferInstanceAs (t.IsGE _ _)
    have : Plus.IsGE ((t.truncGT d).obj K) (d + 1) := inferInstanceAs (t.IsGE _ _)
    refine T.ext_of_isTriangulatedClosed₂ _ (t.triangleLEGT_distinguished d K) ?_
      (ih (fun j hj ↦ ?_) (fun j ↦ ?_) ?_)
    · obtain ⟨W, ⟨i⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE
        (Plus.ι.obj ((t.truncLE d).obj K)) d
      exact T.prop_of_iso (Plus.ι.preimageIso (Y := (Plus.singleFunctor _ d).obj W) i ≪≫
        ((Plus.singleFunctors _).shiftIso (-d) d 0 (by lia)).symm.app W).symm
          (T.le_shift (-d) _ (T.prop_of_iso ((Plus.singleFunctor A 0).mapIso (e.symm ≪≫
            (homologyFunctor _ d).mapIso i ≪≫ (singleFunctorCompHomologyFunctorIso _ d).app W))
              (hK d)))
    · exact P.prop_of_iso (e' j (by lia)).some (hn j hj)
    · exact (lt_or_ge d j).elim
        (fun hj ↦ T.prop_of_iso ((Plus.singleFunctor A 0).mapIso (e' j hj).some) (hK j)) fun hj ↦
          T.prop_of_isZero ((Plus.singleFunctor A 0).map_isZero
            (Plus.isZero_homology_of_isGE ((t.truncGT d).obj K) (d + 1) j (by lia)))
    · have : n + 1 - (m : ℤ) = d + 1 := by lia
      rwa [this]

end WebsterWilliamson
