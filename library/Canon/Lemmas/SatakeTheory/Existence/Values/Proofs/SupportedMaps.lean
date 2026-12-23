import Canon.Lemmas.LanglandsSatake.Convolution.DerivedSupportedSections
import Canon.Lemmas.SatakeTheory.Existence.Values.LowestCohomology
import Canon.Lemmas.SatakeTheory.Existence.Values.Purity.Proofs.SupportedComplexes

/-!
# Maps from complexes with cohomology in a class

Let composition with a map of complexes bounded below be bijective on the maps from all objects of a
class, placed in one degree.  If each complex has a universal map from a complex with cohomology in
the class, composition is bijective on the maps from all such complexes.

## Main results

* `SatakeTheory.bijective_comp_of_single`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory

universe w v u

namespace SatakeTheory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {T : ObjectProperty A} (hT : ∀ {M N : A} (i : M ⟶ N) [Mono i], T N → T M)

include hT

/-- The cohomology of a truncation is that of the complex or zero. -/
theorem withCohomology_truncLT {K : DerivedCategory A} (hK : withCohomology T K) (n : ℤ) :
    withCohomology T ((TStructure.t.truncLT n).obj K) := fun i => by
  have h₁ : ((TStructure.t.truncLT n).obj K).IsLE (n - 1) :=
    inferInstanceAs (TStructure.t.IsLE _ (n - 1))
  have h₃ : ((TStructure.t.truncGE n).obj K).IsGE n := inferInstanceAs (TStructure.t.IsGE _ n)
  have hT' := TStructure.t.triangleLTGE_distinguished n K
  have : Mono ((homologyFunctor A i).map ((TStructure.t.truncLTι n).app K)) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ hT' (i - 1) i (by lia)).2 (by
      rcases lt_or_ge (i - 1) n with h | h
      · exact (isZero_of_isGE ((TStructure.t.truncGE n).obj K) n (i - 1) h).eq_of_src _ _
      · exact (isZero_of_isLE ((TStructure.t.truncLT n).obj K) (n - 1) i (by lia)).eq_of_tgt _ _)
  exact hT ((homologyFunctor A i).map ((TStructure.t.truncLTι n).app K)) (hK i)

/-- If there are no maps from objects of the class in one degree to a complex bounded below, there
are none from complexes with cohomology in the class, where such maps have a universal source. -/
theorem eq_zero_of_withCohomology {C C' : DerivedCategory A} (m : ℤ) [C.IsGE m]
    (h : ∀ M, T M → ∀ (n : ℤ) (f : (singleFunctor A n).obj M ⟶ C), f = 0)
    (hC' : withCohomology T C') (u : C' ⟶ C)
    (hu : ∀ Q, withCohomology T Q → Function.Bijective fun f : Q ⟶ C' => f ≫ u)
    {Q : DerivedCategory A} (hQ : withCohomology T Q) (f : Q ⟶ C) : f = 0 := by
  have hle (n : ℤ) (hn : m ≤ n) : C'.IsGE n := by
    induction n, hn using Int.leInduction with
    | base =>
      refine (TStructure.t.isGE_iff_isZero_truncLT_obj m C').2 ((IsZero.iff_id_eq_zero _).2 ?_)
      refine TStructure.t.to_truncLT_obj_ext ?_
      refine (hu _ (withCohomology_truncLT hT hC' m)).1 ?_
      have h₁ : TStructure.t.IsLE ((TStructure.t.truncLT m).obj C') (m - 1) := inferInstance
      exact (TStructure.t.zero_of_isLE_of_isGE _ (m - 1) m (by lia) h₁ ‹_›).trans
        (TStructure.t.zero_of_isLE_of_isGE _ (m - 1) m (by lia) h₁ ‹_›).symm
    | succ n hn ih =>
      obtain ⟨H, τ, ⟨e⟩, hτ⟩ := exists_lowestCohomology C' n
      have hH : T H := hT e.hom (hC' n)
      have h0 : τ = 0 := (hu _ ((withCohomology_singleFunctor_iff hT n).2 hH)).1
        ((h H hH n _).trans (h H hH n _).symm)
      have hz : IsZero H := IsZero.of_full_of_faithful_of_isZero (singleFunctor A n) H
        ((IsZero.iff_id_eq_zero _).2 (hτ _ (by rw [h0, comp_zero])))
      exact (isGE_iff _ _).2 fun i hi => by
        rcases (Int.lt_add_one_iff.1 hi).lt_or_eq with hi | rfl
        · exact isZero_of_isGE C' n i hi
        · exact hz.of_iso e.symm
  have hz : IsZero C' := (isZero_iff_homology _).2 fun n =>
    have := hle (max m (n + 1)) (le_max_left _ _)
    isZero_of_isGE C' (max m (n + 1)) n (by lia)
  obtain ⟨g, rfl⟩ := (hu Q hQ).2 f
  exact (congrArg (· ≫ u) (hz.eq_of_tgt g 0)).trans zero_comp

/-- The class of the cohomology passes to shifts. -/
theorem withCohomology_shift {K : DerivedCategory A} (hK : withCohomology T K) (a : ℤ) :
    withCohomology T (K⟦a⟧) := fun n =>
  let i : (homologyFunctor A n).obj (K⟦a⟧) ≅ (homologyFunctor A (a + n)).obj K :=
    ((homologyFunctor A 0).shiftIso a n (a + n) rfl).app K
  hT i.hom (hK (a + n))

/-- **Maps from complexes with cohomology in a class**: if composition with a map of complexes
bounded below is bijective on the maps from objects of the class in one degree, it is so on the maps
from complexes with cohomology in the class. -/
theorem bijective_comp_of_single {R K : DerivedCategory A} (c : R ⟶ K) (m : ℤ) [R.IsGE m] [K.IsGE m]
    (h : ∀ M, T M → ∀ n : ℤ, Function.Bijective fun f : (singleFunctor A n).obj M ⟶ R => f ≫ c)
    (hcol : ∀ C : DerivedCategory A, ∃ (C' : DerivedCategory A) (u : C' ⟶ C), withCohomology T C' ∧
      ∀ Q, withCohomology T Q → Function.Bijective fun f : Q ⟶ C' => f ≫ u)
    {Q : DerivedCategory A} (hQ : withCohomology T Q) :
    Function.Bijective fun f : Q ⟶ R => f ≫ c := by
  obtain ⟨C, a, b, hT'⟩ := distinguished_cocone_triangle c
  have hC : C.IsGE (m - 1) := (isGE_iff _ _).2 fun i hi =>
    (HomologySequence.exact₃ _ hT' i (i + 1) rfl).isZero_of_both_zeros
      ((isZero_of_isGE K m i (by lia)).eq_of_src _ _)
      ((isZero_of_isGE R m (i + 1) (by lia)).eq_of_tgt _ _)
  have hz (M) (hM : T M) (n : ℤ) (f : (singleFunctor A n).obj M ⟶ C) : f = 0 := by
    have hb : f ≫ b = 0 := by
      let e := ((singleFunctors A).shiftIso 1 n (n + 1) (by lia)).app M
      obtain ⟨g, hg⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective (e.hom ≫ f ≫ b)
      have hg0 : g ≫ c = 0 := (shiftFunctor _ (1 : ℤ)).map_injective (by
        rw [Functor.map_comp, hg, Functor.map_zero, Category.assoc, Category.assoc]
        exact (congrArg (fun z => e.hom ≫ f ≫ z) (comp_distTriang_mor_zero₃₁ _ hT')).trans
          ((congrArg (e.hom ≫ ·) comp_zero).trans comp_zero))
      have hg1 : g = 0 := (h M hM (n + 1)).1 (hg0.trans zero_comp.symm)
      exact (cancel_epi e.hom).1 (by rw [← hg, hg1, Functor.map_zero, comp_zero])
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₃ _ hT' f hb
    obtain ⟨g, rfl⟩ := (h M hM n).2 g
    exact (Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT')).trans comp_zero)
  obtain ⟨C', u, hC', hu⟩ := hcol C
  have h0 (Q) (hQ : withCohomology T Q) : Subsingleton (Q ⟶ C) :=
    subsingleton_of_forall_eq 0 (eq_zero_of_withCohomology hT (m - 1) hz hC' u hu hQ)
  exact bijective_comp_mor₁_of_subsingleton _ hT' (h0 Q hQ) (h0 _ (withCohomology_shift hT hQ 1))

end SatakeTheory

end
