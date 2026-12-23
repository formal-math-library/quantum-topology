import Canon.Lemmas.Algebra.Homology.AlternatingCech.Complexes
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Inclusion
import Canon.Lemmas.Algebra.Homology.TotalDifferential
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Tactic.Linarith.Frontend

/-!
# Alternating Čech complexes of total complexes of bicomplexes

A functor to diagrams whose values preserve coproducts sends the total complex of a bicomplex to
the diagram of total complexes.  So the alternating Čech complex of a total complex is the total
complex of the bicomplex whose columns are built by applying the alternating Čech complex to the
bicomplex in the first direction, compatibly with shifts.

## Main results

* `KernelCalculus.CategoryTheory.AlternatingCech.bicomplexTotalIso`: the natural isomorphism.
-/

universe w v v' u u'

open CategoryTheory Limits ComplexShape

noncomputable section

namespace KernelCalculus.CategoryTheory.AlternatingCech

open _root_.CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {E : Type u'} [Category.{v'} E] [Preadditive E]
  {A : Type u} [Category.{v} A] [Preadditive A]
  (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive] {U : Finset (Finset ι)} (hU : IsUpperFamily U)

omit [LinearOrder ι] in
instance : (system Φ).Additive where
  map_add {K L f g} := NatTrans.ext (funext fun s ↦ HomologicalComplex.hom_ext _ _ fun p ↦ by
    change (Φ.map (f.f p + g.f p)).app s = (Φ.map (f.f p)).app s + (Φ.map (g.f p)).app s
    rw [Functor.map_add, NatTrans.app_add])

variable [HasFiniteProducts A]

omit [LinearOrder ι] in
instance {α : Type*} (c : ComplexShape α) : HasFiniteProducts (HomologicalComplex A c) :=
  ⟨fun _ ↦ inferInstance⟩

/-- The bicomplex obtained by applying the functor in every bidegree, as a system. -/
@[reducible] def columnSystem (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) :
    Finset ι ⥤ HomologicalComplex₂ A (up ℤ) (up ℤ) :=
  (system (system Φ)).obj X

/-- The bicomplex whose first direction is the alternating Čech complex. -/
@[reducible] def cechBicomplex (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) :
    HomologicalComplex₂ A (up ℤ) (up ℤ) :=
  (totalOn (system Φ) hU).obj X

variable [∀ X : HomologicalComplex₂ E (up ℤ) (up ℤ), X.HasTotal (up ℤ)]
  [∀ X : HomologicalComplex₂ A (up ℤ) (up ℤ), X.HasTotal (up ℤ)]

/-- The part of the comparison at a column, a subset and a degree. -/
def columnComparison (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) (n b : ℤ) (s : Finset ι)
    (p : ℤ) : (obj (columnSystem Φ X) U n).X b ⟶ (Φ.obj ((X.total (up ℤ)).X p)).obj s :=
  (proj (columnSystem Φ X) U n s (p - b)).f b ≫
    (Φ.map (X.ιTotal (up ℤ) (p - b) b p (sub_add_cancel p b))).app s

omit [∀ X : HomologicalComplex₂ A (up ℤ) (up ℤ), X.HasTotal (up ℤ)] in
lemma columnComparison_eq (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) (n b : ℤ) (s : Finset ι)
    (p a : ℤ) (h : a + b = p) :
    columnComparison (U := U) Φ X n b s p =
      (proj (columnSystem Φ X) U n s a).f b ≫ (Φ.map (X.ιTotal (up ℤ) a b p h)).app s := by
  obtain rfl : a = p - b := by omega
  rfl

/-- The comparison in one degree. -/
def bicomplexTotalHom (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) (m : ℤ) :
    ((cechBicomplex Φ hU X).total (up ℤ)).X m ⟶
      obj ((system Φ).obj (X.total (up ℤ))) U m :=
  (cechBicomplex Φ hU X).totalDesc fun n b _ ↦
    liftHom m fun s p ↦ columnComparison Φ X n b s p

@[reassoc]
lemma ι_bicomplexTotalHom_proj (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) {n b m : ℤ}
    (h : n + b = m) (s : Finset ι) (p : ℤ) :
    (cechBicomplex Φ hU X).ιTotal (up ℤ) n b m h ≫ bicomplexTotalHom Φ hU X m ≫
        proj ((system Φ).obj (X.total (up ℤ))) U m s p =
      columnComparison Φ X n b s p := by
  rw [bicomplexTotalHom, HomologicalComplex₂.ι_totalDesc_assoc]
  refine liftHom_proj_of _ (fun s p hsp ↦ ?_) s p
  rw [columnComparison, proj_eq_zero fun ⟨hs, hp⟩ ↦ hsp ⟨hs, by omega⟩,
    HomologicalComplex.zero_f]
  exact zero_comp

omit [LinearOrder ι] in
lemma columnSign {n a : ℤ} {s : Finset ι} (h : a + (s.card : ℤ) = n + 1) :
    levelSign s * (a.negOnePow : ℤ) = (n.negOnePow : ℤ) := by
  rw [levelSign, ← Units.val_mul, ← Int.negOnePow_add,
    show 1 - (s.card : ℤ) + a = n + 2 * (1 - (s.card : ℤ)) by omega, Int.negOnePow_add,
    Int.negOnePow_two_mul, mul_one]

omit [∀ X : HomologicalComplex₂ A (up ℤ) (up ℤ), X.HasTotal (up ℤ)] in
include hU in
lemma columnComparison_d (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) (n b : ℤ) (s : Finset ι)
    (p : ℤ) :
    (d (columnSystem Φ X) U n (n + 1)).f b ≫ columnComparison Φ X (n + 1) b s p =
      (∑ i ∈ s, FinsetComplex.sign i s • (columnComparison Φ X n b (s.erase i) p ≫
          (Φ.obj ((X.total (up ℤ)).X p)).map (homOfLE (Finset.erase_subset i s)))) +
        levelSign s • ((proj (columnSystem Φ X) U n s (p - b - 1)).f b ≫
          (Φ.map ((X.d (p - b - 1) (p - b)).f b ≫
            X.ιTotal (up ℤ) (p - b) b p (sub_add_cancel p b))).app s) := by
  refine ((Category.assoc _ _ _).symm.trans (eq_whisker
    (congrArg (fun f : obj (columnSystem Φ X) U n ⟶ ((columnSystem Φ X).obj s).X (p - b) ↦ f.f b)
      (d_proj hU n s (p - b))) _)).trans ?_
  change (HomologicalComplex.eval A (up ℤ) b).map (dComp (columnSystem Φ X) U n s (p - b)) ≫ _ = _
  rw [dComp, Functor.map_add, Functor.map_sum]
  simp only [Functor.map_zsmul]
  refine (Preadditive.add_comp _ _ _ _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    refine (Preadditive.zsmul_comp _ _ _).trans (congrArg (_ • ·) ?_)
    exact (Category.assoc _ _ _).trans ((whisker_eq _
      ((Φ.map (X.ιTotal (up ℤ) (p - b) b p (sub_add_cancel p b))).naturality _)).trans
        (Category.assoc _ _ _).symm)
  · refine (Preadditive.zsmul_comp _ _ _).trans (congrArg (_ • ·) ?_)
    exact (Category.assoc _ _ _).trans (whisker_eq _ ((NatTrans.comp_app _ _ s).symm.trans
      (NatTrans.congr_app (Φ.map_comp _ _).symm s)))

/-- The comparison, a map of complexes. -/
def bicomplexTotalMap (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) :
    (cechBicomplex Φ hU X).total (up ℤ) ⟶ (totalOn Φ hU).obj (X.total (up ℤ)) where
  f := bicomplexTotalHom Φ hU X
  comm' m m' hm := by
    obtain rfl : m + 1 = m' := hm
    refine HomologicalComplex₂.total.hom_ext _ fun n b h ↦ hom_ext fun s _ p _ ↦ ?_
    change n + b = m at h
    have hl : ((cechBicomplex Φ hU X).ιTotal (up ℤ) n b m h ≫ bicomplexTotalHom Φ hU X m ≫
        d ((system Φ).obj (X.total (up ℤ))) U m (m + 1)) ≫
          proj ((system Φ).obj (X.total (up ℤ))) U (m + 1) s p =
        (∑ i ∈ s, FinsetComplex.sign i s • (columnComparison Φ X n b (s.erase i) p ≫
          (Φ.obj ((X.total (up ℤ)).X p)).map (homOfLE (Finset.erase_subset i s)))) +
        levelSign s • (columnComparison Φ X n b s (p - 1) ≫
          (Φ.map ((X.total (up ℤ)).d (p - 1) p)).app s) := by
      rw [Category.assoc, Category.assoc, d_proj hU, dComp]
      simp only [Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_zsmul]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ congrArg (_ • ·) ?_)
        (congrArg (_ • ·) ?_)
      · exact ((whisker_eq _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
          (eq_whisker (ι_bicomplexTotalHom_proj Φ hU X h _ _) _)
      · exact ((whisker_eq _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
          (eq_whisker (ι_bicomplexTotalHom_proj Φ hU X h _ _) _)
    have hr : (((cechBicomplex Φ hU X).ιTotal (up ℤ) n b m h ≫
        ((cechBicomplex Φ hU X).total (up ℤ)).d m (m + 1)) ≫ bicomplexTotalHom Φ hU X (m + 1)) ≫
          proj ((system Φ).obj (X.total (up ℤ))) U (m + 1) s p =
        (d (columnSystem Φ X) U n (n + 1)).f b ≫ columnComparison Φ X (n + 1) b s p +
        (n.negOnePow : ℤ) • ((obj (columnSystem Φ X) U n).d b (b + 1) ≫
          columnComparison Φ X n (b + 1) s p) := by
      rw [HomologicalComplex₂.ι_total_d _ n (n + 1) b m (m + 1) rfl h rfl]
      simp only [Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc,
        ι_bicomplexTotalHom_proj]
      rfl
    refine hl.trans (Eq.trans ?_ (hr.symm.trans (eq_whisker (Category.assoc _ _ _) _)))
    rw [columnComparison_d Φ hU, add_assoc]
    refine congrArg (_ + ·) ?_
    rw [columnComparison_eq Φ X n b s (p - 1) (p - b - 1) (by omega),
      columnComparison_eq Φ X n (b + 1) s p (p - b - 1) (by omega)]
    refine (congrArg (levelSign s • ·) ((Category.assoc _ _ _).trans (whisker_eq _
      (((NatTrans.comp_app _ _ s).symm.trans (NatTrans.congr_app (Φ.map_comp _ _).symm s)).trans
        (NatTrans.congr_app (congrArg Φ.map
          (HomologicalComplex₂.ι_total_d X (p - b - 1) (p - b) b (p - 1) p
          (by omega) (by omega) (by omega))) s))))).trans ?_
    rw [Functor.map_add, Functor.map_zsmul, NatTrans.app_add, NatTrans.app_zsmul]
    refine (congrArg (levelSign s • ·) (Preadditive.comp_add _ _ _ _ _ _)).trans ?_
    refine (smul_add _ _ _).trans ?_
    refine congrArg₂ (· + ·) rfl ((congrArg (levelSign s • ·)
      (Preadditive.comp_zsmul _ _ _)).trans ((smul_smul _ _ _).trans ?_))
    by_cases hn : p - b - 1 + (s.card : ℤ) = n + 1
    · rw [columnSign hn]
      refine congrArg (_ • ·) ((whisker_eq _ ((NatTrans.congr_app (Φ.map_comp _ _) s).trans
        (NatTrans.comp_app _ _ s))).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((eq_whisker
        ((proj (columnSystem Φ X) U n s (p - b - 1)).comm b (b + 1)) _).trans
          (Category.assoc _ _ _))
    · rw [proj_eq_zero fun h ↦ hn h.2, HomologicalComplex.zero_f, HomologicalComplex.zero_f]
      exact ((congrArg (_ • ·) zero_comp).trans (smul_zero _)).trans
        ((congrArg (_ • ·) ((whisker_eq _ zero_comp).trans comp_zero)).trans (smul_zero _)).symm

section Iso

variable [∀ (s : Finset ι) (J : Type),
  PreservesColimitsOfShape (Discrete J) (Φ ⋙ (evaluation (Finset ι) A).obj s)]

omit [LinearOrder ι] [HasFiniteProducts A]
  [∀ X : HomologicalComplex₂ A (up ℤ) (up ℤ), X.HasTotal (up ℤ)] in
/-- The value at a subset of a total complex is the coproduct of the values of the summands. -/
def valueIsColimit (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) (s : Finset ι) (p : ℤ) :
    IsColimit (Cofan.mk ((Φ.obj ((X.total (up ℤ)).X p)).obj s)
      fun i : {ab : ℤ × ℤ // π (up ℤ) (up ℤ) (up ℤ) ab = p} ↦
        (Φ.map (X.ιTotal (up ℤ) i.1.1 i.1.2 p i.2)).app s) :=
  isColimitCofanMkObjOfIsColimit (Φ ⋙ (evaluation (Finset ι) A).obj s) _ _
    (X.toGradedObject.isColimitCofanMapObj _ p)

/-- The part of the inverse comparison at one subset. -/
def splitHom (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) (m : ℤ) (s : Finset ι) :
    (Φ.obj ((X.total (up ℤ)).X (m + 1 - (s.card : ℤ)))).obj s ⟶
      ((cechBicomplex Φ hU X).total (up ℤ)).X m :=
  Cofan.IsColimit.desc (valueIsColimit Φ X s (m + 1 - (s.card : ℤ))) fun i ↦
    (incl (columnSystem Φ X) U (i.1.1 + (s.card : ℤ) - 1) s i.1.1).f i.1.2 ≫
      (cechBicomplex Φ hU X).ιTotal (up ℤ) (i.1.1 + (s.card : ℤ) - 1) i.1.2 m (by
        have h : i.1.1 + i.1.2 = m + 1 - (s.card : ℤ) := i.2
        change i.1.1 + (s.card : ℤ) - 1 + i.1.2 = m
        omega)

lemma ι_splitHom (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) (s : Finset ι) {m n a b : ℤ}
    (h : a + b = m + 1 - (s.card : ℤ)) (hn : a + (s.card : ℤ) = n + 1) :
    (Φ.map (X.ιTotal (up ℤ) a b (m + 1 - (s.card : ℤ)) h)).app s ≫ splitHom Φ hU X m s =
      (incl (columnSystem Φ X) U n s a).f b ≫
        (cechBicomplex Φ hU X).ιTotal (up ℤ) n b m (show n + b = m by omega) := by
  obtain rfl : n = a + (s.card : ℤ) - 1 := by omega
  exact Cofan.IsColimit.fac (valueIsColimit Φ X s (m + 1 - (s.card : ℤ))) _ ⟨(a, b), h⟩

/-- The inverse comparison in one degree. -/
def bicomplexTotalInv (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) (m : ℤ) :
    obj ((system Φ).obj (X.total (up ℤ))) U m ⟶ ((cechBicomplex Φ hU X).total (up ℤ)).X m :=
  ∑ s ∈ U, proj ((system Φ).obj (X.total (up ℤ))) U m s (m + 1 - (s.card : ℤ)) ≫
    splitHom Φ hU X m s

lemma bicomplexTotalHom_inv_id (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) (m : ℤ) :
    bicomplexTotalHom Φ hU X m ≫ bicomplexTotalInv Φ hU X m = 𝟙 _ := by
  refine HomologicalComplex₂.total.hom_ext _ fun n b h ↦ ?_
  change n + b = m at h
  have hs : ∀ s ∈ U, (cechBicomplex Φ hU X).ιTotal (up ℤ) n b m h ≫
      bicomplexTotalHom Φ hU X m ≫
        proj ((system Φ).obj (X.total (up ℤ))) U m s (m + 1 - (s.card : ℤ)) ≫
          splitHom Φ hU X m s =
      (proj (columnSystem Φ X) U n s (n + 1 - (s.card : ℤ)) ≫
        incl (columnSystem Φ X) U n s (n + 1 - (s.card : ℤ))).f b ≫
          (cechBicomplex Φ hU X).ιTotal (up ℤ) n b m h := by
    intro s _
    refine ((whisker_eq _ (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      (eq_whisker ((ι_bicomplexTotalHom_proj Φ hU X h _ _).trans
        (columnComparison_eq Φ X n b s _ (n + 1 - (s.card : ℤ)) (by omega))) _))).trans ?_
    exact ((Category.assoc _ _ _).trans ((whisker_eq _
      (ι_splitHom Φ hU X s (n := n) (by omega) (by omega))))).trans
        (Category.assoc _ _ _).symm
  rw [bicomplexTotalInv, Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_congr rfl hs,
    Category.comp_id]
  refine (Preadditive.sum_comp _ _ _).symm.trans ?_
  refine (eq_whisker ((Functor.map_sum (HomologicalComplex.eval A (up ℤ) b) _ _).symm.trans
    ((congrArg _ (sum_proj_incl (columnSystem Φ X) U n)).trans
      ((HomologicalComplex.eval A (up ℤ) b).map_id _))) _).trans ?_
  exact Category.id_comp _

lemma bicomplexTotalInv_hom_id (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) (m : ℤ) :
    bicomplexTotalInv Φ hU X m ≫ bicomplexTotalHom Φ hU X m = 𝟙 _ := by
  refine hom_ext fun t ht q hq ↦ ?_
  obtain rfl : q = m + 1 - (t.card : ℤ) := by omega
  rw [bicomplexTotalInv, Preadditive.sum_comp, Preadditive.sum_comp, Category.id_comp,
    Finset.sum_eq_single t]
  · refine (eq_whisker (Category.assoc _ _ _) _).trans ((Category.assoc _ _ _).trans ?_)
    refine (whisker_eq _ ?_).trans (Category.comp_id _)
    refine Cofan.IsColimit.hom_ext (valueIsColimit Φ X t _) _ _ fun ⟨⟨a, b⟩, h⟩ ↦ ?_
    change a + b = m + 1 - (t.card : ℤ) at h
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine ((whisker_eq _ (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((eq_whisker (ι_splitHom Φ hU X t (n := a + (t.card : ℤ) - 1) h (by omega)) _).trans
        ((Category.assoc _ _ _).trans (whisker_eq _
          ((ι_bicomplexTotalHom_proj Φ hU X _ _ _).trans
            (columnComparison_eq Φ X _ b t _ a h))))))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((eq_whisker ((congrArg
      (fun f : _ ⟶ ((columnSystem Φ X).obj t).X a ↦ f.f b) (incl_proj ht (by omega)))) _).trans
        (Category.id_comp _))
  · intro s _ hst
    refine (eq_whisker (Category.assoc _ _ _) _).trans ((Category.assoc _ _ _).trans ?_)
    refine (whisker_eq _ ?_).trans comp_zero
    refine Cofan.IsColimit.hom_ext (valueIsColimit Φ X s _) _ _ fun ⟨⟨a, b⟩, h⟩ ↦ ?_
    change a + b = m + 1 - (s.card : ℤ) at h
    refine Eq.trans ?_ comp_zero.symm
    refine ((whisker_eq _ (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((eq_whisker (ι_splitHom Φ hU X s (n := a + (s.card : ℤ) - 1) h (by omega)) _).trans
        ((Category.assoc _ _ _).trans (whisker_eq _
          (ι_bicomplexTotalHom_proj Φ hU X _ _ _)))))).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((eq_whisker ((congrArg
      (fun f : _ ⟶ ((columnSystem Φ X).obj t).X _ ↦ f.f b)
        (incl_proj_of_ne _ fun e ↦ hst e.1))) _).trans zero_comp)
  · exact fun h ↦ absurd ht h

/-- **The alternating Čech complex of a total complex is a total complex.** -/
def bicomplexTotalAppIso (X : HomologicalComplex₂ E (up ℤ) (up ℤ)) :
    (cechBicomplex Φ hU X).total (up ℤ) ≅ (totalOn Φ hU).obj (X.total (up ℤ)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m ↦ ⟨bicomplexTotalHom Φ hU X m, bicomplexTotalInv Φ hU X m,
      bicomplexTotalHom_inv_id Φ hU X m, bicomplexTotalInv_hom_id Φ hU X m⟩)
    (bicomplexTotalMap Φ hU X).comm'

omit [∀ X : HomologicalComplex₂ A (up ℤ) (up ℤ), X.HasTotal (up ℤ)]
  [∀ (s : Finset ι) (J : Type),
    PreservesColimitsOfShape (Discrete J) (Φ ⋙ (evaluation (Finset ι) A).obj s)] in
lemma columnComparison_natural {X Y : HomologicalComplex₂ E (up ℤ) (up ℤ)} (f : X ⟶ Y)
    (n b : ℤ) (s : Finset ι) (p : ℤ) :
    (mapObj U ((system (system Φ)).map f) n).f b ≫ columnComparison Φ Y n b s p =
      columnComparison Φ X n b s p ≫
        (Φ.map ((HomologicalComplex₂.total.map f (up ℤ)).f p)).app s := by
  refine ((Category.assoc _ _ _).symm.trans ((eq_whisker (congrArg
    (fun g : obj (columnSystem Φ X) U n ⟶ ((columnSystem Φ Y).obj s).X (p - b) ↦ g.f b)
      (mapObj_proj _ n s (p - b))) _).trans (Category.assoc _ _ _))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine whisker_eq _ ?_
  exact ((NatTrans.comp_app _ _ s).symm.trans (NatTrans.congr_app ((Φ.map_comp _ _).symm.trans
    ((congrArg Φ.map (HomologicalComplex₂.ιTotal_map X Y f (up ℤ) (p - b) b p
      (sub_add_cancel p b)).symm).trans (Φ.map_comp _ _))) s)).trans (NatTrans.comp_app _ _ s)

/-- The comparison, natural in the bicomplex. -/
def bicomplexTotalIso :
    totalOn (system Φ) hU ⋙ HomologicalComplex₂.totalFunctor A (up ℤ) (up ℤ) (up ℤ) ≅
      HomologicalComplex₂.totalFunctor E (up ℤ) (up ℤ) (up ℤ) ⋙ totalOn Φ hU :=
  NatIso.ofComponents (bicomplexTotalAppIso Φ hU) fun {X Y} f ↦
    HomologicalComplex.hom_ext _ _ fun m ↦ HomologicalComplex₂.total.hom_ext _ fun n b h ↦
      hom_ext fun s _ p _ ↦ by
        change n + b = m at h
        change ((cechBicomplex Φ hU X).ιTotal (up ℤ) n b m h ≫
            (HomologicalComplex₂.total.map ((totalOn (system Φ) hU).map f) (up ℤ)).f m ≫
              bicomplexTotalHom Φ hU Y m) ≫
                proj ((system Φ).obj (HomologicalComplex₂.total Y (up ℤ))) U m s p =
          ((cechBicomplex Φ hU X).ιTotal (up ℤ) n b m h ≫ bicomplexTotalHom Φ hU X m ≫
            mapObj U ((system Φ).map (HomologicalComplex₂.total.map f (up ℤ))) m) ≫
              proj ((system Φ).obj (HomologicalComplex₂.total Y (up ℤ))) U m s p
        refine ((Category.assoc _ _ _).trans ((whisker_eq _ (Category.assoc _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans ((eq_whisker
            (HomologicalComplex₂.ιTotal_map _ _ _ (up ℤ) n b m h) _).trans
              ((Category.assoc _ _ _).trans
              (whisker_eq _ (ι_bicomplexTotalHom_proj Φ hU Y h s p))))))).trans ?_
        refine (columnComparison_natural Φ f n b s p).trans ?_
        exact ((Category.assoc _ _ _).trans ((whisker_eq _ ((Category.assoc _ _ _).trans
          ((whisker_eq _ (mapObj_proj ((system Φ).map (HomologicalComplex₂.total.map f (up ℤ)))
            m s p)).trans (Category.assoc _ _ _).symm))).trans
            ((Category.assoc _ _ _).symm.trans
              (eq_whisker (ι_bicomplexTotalHom_proj Φ hU X h s p) _)))).symm

end Iso

end KernelCalculus.CategoryTheory.AlternatingCech
