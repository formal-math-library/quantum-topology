/-
Sheaves whose pushforward is a sheaf.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProjectiveLine
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SndSystemSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TotalisationNatural
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PushforwardAt
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Sheaves whose pushforward is a sheaf

Let `M` be a sheaf on `X × Y` and `N` one on `Y` with maps to the restrictions of `M` to the
charts of `X`, agreeing on their intersections.  If at every open and weight of `Y` every family of
sections agreeing on intersections comes from exactly one section of `N`, and over every open of
`Y` the Čech complex of `M` has no cohomology in positive degrees, then the derived pushforward of
`M` is `N`.

## Main results

* `GradedRingDiagram.isZero_of_subsingleton_tot`: a module without sections over opens vanishes.
* `GradedRingDiagram.nonempty_pushforwardSnd_single_iso`: the criterion.
-/

open CategoryTheory KernelCalculus.CategoryTheory Limits

noncomputable section

universe v v' v'' u u' u''

namespace KernelCalculus.CategoryTheory.AlternatingCech

open _root_.CategoryTheory.AlternatingCech

variable {ι : Type} [LinearOrder ι] [Fintype ι] {E : Type u'} [Category.{v'} E]
  {A : Type u} [Category.{v} A] {B : Type u''} [Category.{v''} B]

/-- Where the Čech complex of the images has no homology, a functor that preserves homology kills
that of the ordered complex. -/
theorem isZero_map_homology_complex_of_abelian [Abelian E] [Abelian A] [Abelian B]
    (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive] {Φ' : E ⥤ Finset ι ⥤ B} [Φ'.Additive]
    (T : A ⥤ B) [T.Additive] [T.PreservesHomology]
    (e : Φ ⋙ (Functor.whiskeringRight _ _ _).obj T ≅ Φ') (H : E) (q : ℕ)
    (h : IsZero (((totalOn Φ' (isUpperFamily_nonemptyFamily ι)).obj
      ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj H)).homology (q : ℤ))) :
    IsZero (T.obj ((FinsetComplex.complex (Φ.obj H)).homology q)) := by
  obtain ⟨i⟩ := homology_totalOn_single_iso Φ (Iso.refl H) (Int.natCast_nonneg q)
  rw [show ((q : ℤ) - 0).toNat = q by simp] at i
  refine (h.of_iso ?_).of_iso (T.mapIso i.symm)
  exact ((((totalOn Φ (isUpperFamily_nonemptyFamily ι)).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj H)).sc (q : ℤ)).mapHomologyIso
        T).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ (q : ℤ)).mapIso
      ((totalOnPostcompIso Φ (isUpperFamily_nonemptyFamily ι) T).app _ ≪≫
        (totalOnIso (isUpperFamily_nonemptyFamily ι) e).app _)

/-- The same for any way of adding maps that comes from abelian categories. -/
theorem isZero_map_homology_complex [pE : Preadditive E] [HasZeroObject E] [pA : Preadditive A]
    [HasFiniteProducts A] [CategoryWithHomology A] [pB : Preadditive B] [HasFiniteProducts B]
    [CategoryWithHomology B] (hE : ∃ a : Abelian E, a.toPreadditive = pE)
    (hA : ∃ a : Abelian A, a.toPreadditive = pA) (hB : ∃ a : Abelian B, a.toPreadditive = pB)
    (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive] {Φ' : E ⥤ Finset ι ⥤ B} [Φ'.Additive]
    (T : A ⥤ B) [T.Additive] [T.PreservesHomology]
    (e : Φ ⋙ (Functor.whiskeringRight _ _ _).obj T ≅ Φ') (H : E) (q : ℕ) {S : Finset ι ⥤ A}
    (hS : Φ.obj H = S) (h : IsZero (((totalOn Φ' (isUpperFamily_nonemptyFamily ι)).obj
      ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj H)).homology (q : ℤ))) :
    IsZero (T.obj ((FinsetComplex.complex S).homology q)) := by
  subst hS
  obtain ⟨aE, rfl⟩ := hE
  obtain ⟨aA, rfl⟩ := hA
  obtain ⟨aB, rfl⟩ := hB
  exact isZero_map_homology_complex_of_abelian Φ T e H q h

/-- The homology in degree zero of the ordered complex is a kernel of its first differential. -/
theorem nonempty_homology_complex_zero_iso [pA : Preadditive A] [HasFiniteProducts A]
    [CategoryWithHomology A] (hA : ∃ a : Abelian A, a.toPreadditive = pA) (S : Finset ι ⥤ A)
    {N : A} (u : N ⟶ FinsetComplex.obj S 0) (hu : Mono u) (w : u ≫ FinsetComplex.d S 0 = 0)
    (hw : (ShortComplex.mk u (FinsetComplex.d S 0) w).Exact) :
    Nonempty ((FinsetComplex.complex S).homology 0 ≅ N) := by
  obtain ⟨aA, rfl⟩ := hA
  let K := FinsetComplex.complex S
  have hg : (K.sc' 0 0 1).g = FinsetComplex.d S 0 := FinsetComplex.complex_d _ 0
  have hf : (K.sc' 0 0 1).f = 0 := K.shape 0 0 (by simp)
  let c : KernelFork (K.sc' 0 0 1).g := KernelFork.ofι u (by rw [hg]; exact w)
  have hc : IsLimit c := KernelFork.IsLimit.ofι' u _ fun {W} f hfg =>
    ⟨hw.lift f (by rw [hg] at hfg; exact hfg), hw.lift_f f _⟩
  exact ⟨ShortComplex.homologyMapIso (K.isoSc' 0 0 1 (by simp) (by simp)) ≪≫
    (ShortComplex.LeftHomologyData.ofIsLimitKernelFork _ hf c hc).homologyIso⟩

end KernelCalculus.CategoryTheory.AlternatingCech

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

/-- A module whose sums of sections over all weights vanish is zero. -/
theorem isZero_of_subsingleton_tot {P : Type} [Preorder P] {X : GradedRingDiagram P}
    (H : X.Modules) (h : ∀ U, Subsingleton (Tot H U)) : IsZero H := by
  let E : ShortComplex X.Modules := ShortComplex.mk (0 : H ⟶ H) (0 : H ⟶ H) comp_zero
  have hE : E.Exact := exact_of_evalAt fun A => by
    rw [ShortComplex.moduleCat_exact_iff]
    intro (x : H.obj.obj A) _
    have := h A.pos
    obtain rfl : x = 0 :=
      DirectSum.of_injective (β := fun d => H.obj.obj (⟨A.pos, d⟩ : X.Site)) A.wt
        (Subsingleton.elim _ _)
    exact ⟨0, map_zero _⟩
  rw [ShortComplex.exact_iff_isZero_homology] at hE
  exact hE.of_iso ((ShortComplex.HomologyData.ofZeros E rfl rfl).left.homologyIso).symm

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}

/-- The restrictions of a sheaf on the product to the intersections of charts. -/
@[reducible] def pushforwardSystem (M : (X.prod Y).Modules) : Finset ι ⥤ Y.Modules :=
  (sndSystem chartPos fun hS h => chartPos_mono hS h).obj M

/-- In positive degrees the ordered complex is that of the pushforward. -/
theorem isZero_homology_complex_of_cech (M : (X.prod Y).Modules) {q : ℕ}
    (h : ∀ V, IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).homology (q : ℤ))) :
    IsZero ((FinsetComplex.complex (pushforwardSystem M)).homology q) :=
  isZero_of_subsingleton_tot _ fun V => ModuleCat.subsingleton_of_isZero
    (M := (totFunctor (X := Y) V).obj _)
    (AlternatingCech.isZero_map_homology_complex (by exact ⟨inferInstance, rfl⟩)
      (by exact ⟨inferInstance, rfl⟩) (by exact ⟨inferInstance, rfl⟩)
      (sndSystem (X := X) (Y := Y) chartPos fun hS h => chartPos_mono hS h) (totFunctor (X := Y) V)
      (sndSectionsIso (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V) M q rfl (h V))

variable {M : (X.prod Y).Modules} {N : Y.Modules} (η : ∀ j : ι, N ⟶ (pushforwardSystem M).obj {j})

/-- Values of composites. -/
theorem evalAt_map_map {A : Y.Site} {F G H : Y.Modules} (f : F ⟶ G) (g : G ⟶ H)
    (x : (evalAt A).obj F) :
    (evalAt A).map g ((evalAt A).map f x) = (evalAt A).map (f ≫ g) x :=
  rfl

/-- The cochain of degree zero of a family of maps to the restrictions to the charts. -/
def toCochainZero : N ⟶ FinsetComplex.obj (pushforwardSystem M) 0 :=
  Pi.lift fun s => η (Finset.card_pos.1 (s.2.ge.trans_lt' zero_lt_one)).choose ≫
    FinsetComplex.trans (pushforwardSystem M) (Finset.singleton_subset_iff.2
      (Finset.card_pos.1 (s.2.ge.trans_lt' zero_lt_one)).choose_spec)

omit [LinearOrder ι] in
theorem toCochainZero_proj (j : ι) :
    toCochainZero η ≫ FinsetComplex.proj (pushforwardSystem M) 0 {j} = η j := by
  rw [toCochainZero, FinsetComplex.proj, dif_pos (Finset.card_singleton j), Pi.lift_π]
  generalize_proofs h₁ h₂ h₃
  have hk : h₂.choose = j := Finset.mem_singleton.1 h₂.choose_spec
  revert h₃
  rw [hk]
  intro h₃
  rw [show FinsetComplex.trans (pushforwardSystem M) h₃ = 𝟙 _ from
    (pushforwardSystem M).map_id _, Category.comp_id]

variable (hη : ∀ j j' : ι,
  η j ≫ FinsetComplex.trans (pushforwardSystem M) (show {j} ⊆ ({j, j'} : Finset ι) by simp) =
    η j' ≫ FinsetComplex.trans (pushforwardSystem M) (show {j'} ⊆ ({j, j'} : Finset ι) by simp))

include hη in
theorem toCochainZero_comp_d : toCochainZero η ≫ FinsetComplex.d (pushforwardSystem M) 0 = 0 := by
  refine FinsetComplex.hom_ext _ fun t ht => ?_
  obtain ⟨a, b, hab, rfl⟩ : ∃ a b, a < b ∧ t = {a, b} := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp ht
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, rfl⟩
    · exact ⟨y, x, h, Finset.pair_comm x y⟩
  have hsigna : FinsetComplex.sign a ({a, b} : Finset ι) = 1 := by
    simp [FinsetComplex.sign, Finset.filter_insert, Finset.filter_singleton, lt_asymm hab]
  have hsignb : FinsetComplex.sign b ({a, b} : Finset ι) = -1 := by
    simp [FinsetComplex.sign, Finset.filter_insert, Finset.filter_singleton, hab]
  rw [zero_comp, Category.assoc, FinsetComplex.d_proj _ 0 ht, Finset.sum_pair hab.ne, hsigna,
    hsignb, one_smul, neg_one_smul,
    FinsetComplex.proj_trans_congr _ 0 (Finset.erase_insert (by simp [hab.ne])),
    FinsetComplex.proj_trans_congr _ 0 (show ({a, b} : Finset ι).erase b = {a} by
      ext i; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hi => hi.2.resolve_right hi.1, fun hi => ⟨hi ▸ hab.ne, Or.inl hi⟩⟩),
    Preadditive.comp_add, Preadditive.comp_neg, ← Category.assoc, ← Category.assoc,
    toCochainZero_proj, toCochainZero_proj, ← sub_eq_add_neg, sub_eq_zero]
  exact (hη a b).symm

/-- The value of a projection of a cochain of degree zero. -/
@[reducible] def componentZero (A : Y.Site) (j : ι)
    (y : (evalAt A).obj (FinsetComplex.obj (pushforwardSystem M) 0)) :
    (evalAt A).obj ((pushforwardSystem M).obj {j}) :=
  (evalAt A).map (FinsetComplex.proj (pushforwardSystem M) 0 {j}) y

omit [LinearOrder ι] in
theorem componentZero_ext {A : Y.Site}
    {y y' : (evalAt A).obj (FinsetComplex.obj (pushforwardSystem M) 0)}
    (h : ∀ j, componentZero A j y = componentZero A j y') : y = y' := by
  refine (ProjectiveLine.bijective_components _ A).1 (funext fun s => ?_)
  obtain ⟨s, hs⟩ := s
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hs
  have := h j
  rwa [componentZero, componentZero, FinsetComplex.proj, dif_pos hs] at this

variable (hinj : ∀ (A : Y.Site) (x : (evalAt A).obj N),
    (∀ j, (evalAt A).map (η j) x = 0) → x = 0)
  (hglue : ∀ (A : Y.Site) (s : ∀ j : ι, (evalAt A).obj ((pushforwardSystem M).obj {j})),
    (∀ j j', (evalAt A).map (FinsetComplex.trans (pushforwardSystem M)
        (show {j} ⊆ ({j, j'} : Finset ι) by simp)) (s j) =
      (evalAt A).map (FinsetComplex.trans (pushforwardSystem M)
        (show {j'} ⊆ ({j, j'} : Finset ι) by simp)) (s j')) →
      ∃ x, ∀ j, (evalAt A).map (η j) x = s j)

/-- The augmented beginning of the ordered complex. -/
@[reducible] def zeroSequence : ShortComplex Y.Modules :=
  ShortComplex.mk (toCochainZero η) (FinsetComplex.d (pushforwardSystem M) 0)
    (toCochainZero_comp_d η hη)

include hinj in
omit [LinearOrder ι] in
theorem mono_toCochainZero_app (A : Y.Site) :
    Function.Injective ((evalAt A).map (toCochainZero η)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => hinj A x fun j => ?_
  rw [← toCochainZero_proj η j, Functor.map_comp, ConcreteCategory.comp_apply]
  exact (congrArg _ hx).trans (map_zero _)

include hglue in
theorem exact_zeroSequence : (zeroSequence η hη).Exact := by
  refine exact_of_evalAt fun A => ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro y hy
  obtain ⟨x, hx⟩ : ∃ x, ∀ j, (evalAt A).map (η j) x = componentZero A j y := by
    refine hglue A (fun j => componentZero A j y) fun j j' => ?_
    rcases eq_or_ne j j' with rfl | hne
    · rfl
    have key : ∀ a b : ι, a < b →
        (evalAt A).map (FinsetComplex.trans (pushforwardSystem M)
            (show {b} ⊆ ({a, b} : Finset ι) by simp)) (componentZero A b y) =
          (evalAt A).map (FinsetComplex.trans (pushforwardSystem M)
            (show {a} ⊆ ({a, b} : Finset ι) by simp)) (componentZero A a y) := by
      intro a b hab
      have h := congrArg ((evalAt A).map (FinsetComplex.proj (pushforwardSystem M) 1 {a, b})) hy
      replace h := h.trans (map_zero _)
      replace h : (evalAt A).map (FinsetComplex.d (pushforwardSystem M) 0 ≫
          FinsetComplex.proj (pushforwardSystem M) 1 {a, b}) y = 0 :=
        (evalAt_map_map (FinsetComplex.d (pushforwardSystem M) 0) _ y).symm.trans h
      rw [FinsetComplex.d_proj _ 0 (Finset.card_pair hab.ne), Finset.sum_pair hab.ne] at h
      rw [show FinsetComplex.sign a ({a, b} : Finset ι) = 1 by
          simp [FinsetComplex.sign, Finset.filter_insert, Finset.filter_singleton, lt_asymm hab],
        show FinsetComplex.sign b ({a, b} : Finset ι) = -1 by
          simp [FinsetComplex.sign, Finset.filter_insert, Finset.filter_singleton, hab],
        one_smul, neg_one_smul,
        FinsetComplex.proj_trans_congr _ 0 (Finset.erase_insert (by simp [hab.ne])),
        FinsetComplex.proj_trans_congr _ 0 (show ({a, b} : Finset ι).erase b = {a} by
          ext i; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hi => hi.2.resolve_right hi.1, fun hi => ⟨hi ▸ hab.ne, Or.inl hi⟩⟩),
        Functor.map_add, Functor.map_neg, Functor.map_comp, Functor.map_comp] at h
      exact sub_eq_zero.1 ((sub_eq_add_neg _ _).trans h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (key j j' hlt).symm
    · have h := key j' j hlt
      have e : ({j', j} : Finset ι) ⊆ {j, j'} := (Finset.pair_comm j' j).le
      have h' := congrArg ((evalAt A).map (FinsetComplex.trans (pushforwardSystem M) e)) h
      exact ((congrArg (fun g => (evalAt A).map g (componentZero A j y))
          (FinsetComplex.trans_comp (pushforwardSystem M)
            (show {j} ⊆ ({j', j} : Finset ι) by simp) e)).symm.trans h').trans
        (congrArg (fun g => (evalAt A).map g (componentZero A j' y))
          (FinsetComplex.trans_comp (pushforwardSystem M)
            (show {j'} ⊆ ({j', j} : Finset ι) by simp) e))
  refine ⟨x, componentZero_ext fun j => ?_⟩
  rw [← hx j]
  show (evalAt A).map _ ((evalAt A).map (toCochainZero η) x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, toCochainZero_proj]

include η hη hinj hglue in
/-- The cohomology in degree zero of the ordered complex. -/
theorem nonempty_homology_complex_zero_iso :
    Nonempty ((FinsetComplex.complex (pushforwardSystem M)).homology 0 ≅ N) := by
  have hmono : Mono (toCochainZero η) := by
    have h : (ShortComplex.mk (0 : N ⟶ N) (toCochainZero η) zero_comp).Exact := by
      refine exact_of_evalAt fun A => ?_
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      exact ⟨0, (map_zero _).trans
        (mono_toCochainZero_app η hinj A (hx.trans (map_zero _).symm)).symm⟩
    exact (ShortComplex.exact_iff_mono _ rfl).1 h
  exact AlternatingCech.nonempty_homology_complex_zero_iso (by exact ⟨inferInstance, rfl⟩) _
    (toCochainZero η) hmono (toCochainZero_comp_d η hη) (exact_zeroSequence η hη hglue)

include η hη hinj hglue in
/-- **Criterion**: the derived pushforward of `M` is `N`. -/
theorem nonempty_pushforwardSnd_single_iso
    (hvan : ∀ (V : Q) (q : ℕ), 1 ≤ q → IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).homology (q : ℤ))) :
    Nonempty ((derivedPushforwardSnd X Y).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj N) := by
  let D := (derivedPushforwardSnd X Y).obj ((DerivedCategory.singleFunctor _ 0).obj M)
  have e (q : ℕ) : Nonempty ((DerivedCategory.homologyFunctor Y.Modules (q : ℤ)).obj D ≅
      (FinsetComplex.complex (pushforwardSystem M)).homology q) :=
    nonempty_homology_pushforwardSnd_iso M q rfl
  have : D.IsGE 0 := (DerivedCategory.isGE_iff D 0).2 fun n hn =>
    isZero_homology_pushforwardSnd_of_neg M hn
  have : D.IsLE 0 := (DerivedCategory.isLE_iff D 0).2 fun n hn => by
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    obtain ⟨i⟩ := e q
    exact (isZero_homology_complex_of_cech M fun V => hvan V q (by omega)).of_iso i
  obtain ⟨H, ⟨eD⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE D 0
  obtain ⟨i⟩ := e 0
  obtain ⟨i₀⟩ := nonempty_homology_complex_zero_iso η hη hinj hglue
  let eH : H ≅ N :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso Y.Modules 0).app H).symm ≪≫
      (DerivedCategory.homologyFunctor Y.Modules 0).mapIso eD.symm ≪≫ i ≪≫ i₀
  exact ⟨eD ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso eH⟩

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
