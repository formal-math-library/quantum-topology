/-
A functor additive in each variable applied to tuples of bounded complexes: the total complex.
-/
import Canon.Lemmas.StatementNotions.KirbyComplexColours.TupleMatrices
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# The total complex of a tuple of complexes

For a functor `Φ` additive in each variable, the sum of all values at the tuples of summands of
the terms carries a differential of degree one; its homogeneous parts form a bounded complex,
functorially in chain maps, and homotopic chain maps go to homotopic ones.

## Main definitions

* `FoamCat.KirbyComplexes.totalDiff`: the differential on the whole sum.
* `FoamCat.KirbyComplexes.totalComplex`: the complex of its homogeneous parts.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits

namespace FoamCat.KirbyComplexes

variable {r : ℕ} {C : Type u} [Category.{v} C] [Preadditive C]
  {E : Type u'} [Category.{v'} E] [Preadditive E] {Φ : (Fin r → C) ⥤ E} (hΦ : AdditiveInEach Φ)

/-- All terms of a tuple of complexes, each summand with its degree. -/
abbrev flatTuple : (Fin r → Strict C) ⥤ (Fin r → GradedMat C) :=
  Functor.pi fun _ : Fin r => flat C

/-- The sum of all values at tuples of summands of the terms. -/
abbrev bigTotal : (Fin r → Strict C) ⥤ Mat_ E :=
  flatTuple ⋙ gradedTuple hΦ

variable {hΦ} (X : Fin r → Strict C)

/-- The tuples of places of total degree `n`. -/
abbrev LevelIndex (n : ℤ) : Type :=
  {z : ∀ j, Place (X j) // ∑ j, ((z j).1 : ℤ) = n}

variable (Φ) in
/-- The part of total degree `n`. -/
def level (n : ℤ) : Mat_ E where
  ι := LevelIndex X n
  fintype := Fintype.ofFinite _
  X z := Φ.obj fun j => (flatObj (X j)).mat.X (z.1 j)

variable (hΦ) in
/-- The inclusion of a part. -/
def levelIncl (n : ℤ) : level Φ X n ⟶ (bigTotal hΦ).obj X :=
  fun z s => (𝟙 ((bigTotal hΦ).obj X) : (bigTotal hΦ).obj X ⟶ _) z.1 s

variable (hΦ) in
/-- The projection to a part. -/
def levelProj (n : ℤ) : (bigTotal hΦ).obj X ⟶ level Φ X n :=
  fun s z => (𝟙 ((bigTotal hΦ).obj X) : (bigTotal hΦ).obj X ⟶ _) s z.1

variable {X}

/-- A matrix out of a part consists of the rows there. -/
theorem levelIncl_comp_apply {T : Mat_ E} {n : ℤ} (M : (bigTotal hΦ).obj X ⟶ T)
    (z : LevelIndex X n) (t : T.ι) : (levelIncl hΦ X n ≫ M) z t = M z.1 t :=
  congrFun (congrFun (Category.id_comp M) z.1) t

/-- A matrix into a part consists of the columns there. -/
theorem comp_levelProj_apply {T : Mat_ E} {n : ℤ} (M : T ⟶ (bigTotal hΦ).obj X)
    (t : T.ι) (z : LevelIndex X n) : (M ≫ levelProj hΦ X n) t z = M t z.1 :=
  congrFun (congrFun (Category.comp_id M) t) z.1

/-- The entries between two parts. -/
theorem levelIncl_comp_levelProj_apply {Y : Fin r → Strict C} {n m : ℤ}
    (M : (bigTotal hΦ).obj X ⟶ (bigTotal hΦ).obj Y) (z : LevelIndex X n) (w : LevelIndex Y m) :
    (levelIncl hΦ X n ≫ M ≫ levelProj hΦ Y m) z w = M z.1 w.1 := by
  rw [← Category.assoc]
  exact (comp_levelProj_apply (levelIncl hΦ X n ≫ M) z w).trans (levelIncl_comp_apply M z w.1)

/-- A part is a direct summand. -/
theorem levelIncl_levelProj (n : ℤ) :
    levelIncl hΦ X n ≫ levelProj hΦ X n = 𝟙 (level Φ X n) := by
  refine Mat_.hom_ext _ _ fun z w => ?_
  rw [← Category.id_comp (levelProj hΦ X n)]
  refine (levelIncl_comp_levelProj_apply (𝟙 ((bigTotal hΦ).obj X)) z w).trans ?_
  by_cases h : z = w
  · subst h
    exact (Mat_.id_apply_self _ _).trans (Mat_.id_apply_self (level Φ X n) z).symm
  · exact (Mat_.id_apply_of_ne _ _ _ fun e => h (Subtype.ext e)).trans
      (Mat_.id_apply_of_ne (level Φ X n) z w h).symm

/-- A matrix raising the total degree by a given amount. -/
def IsHomogeneous {Y : Fin r → Strict C} (M : (bigTotal hΦ).obj X ⟶ (bigTotal hΦ).obj Y)
    (c : ℤ) : Prop :=
  ∀ (s : ∀ j, Place (X j)) (t : ∀ j, Place (Y j)),
    ∑ j, ((t j).1 : ℤ) ≠ (∑ j, ((s j).1 : ℤ)) + c → M s t = 0

/-- A homogeneous matrix takes a part only to the part of the right degree. -/
@[reassoc]
theorem IsHomogeneous.levelIncl_comp {Y : Fin r → Strict C}
    {M : (bigTotal hΦ).obj X ⟶ (bigTotal hΦ).obj Y} {c n m : ℤ} (hM : IsHomogeneous M c)
    (h : n + c = m) :
    levelIncl hΦ X n ≫ M ≫ levelProj hΦ Y m ≫ levelIncl hΦ Y m = levelIncl hΦ X n ≫ M := by
  refine Mat_.hom_ext _ _ fun z t => ?_
  have e : levelIncl hΦ X n ≫ M ≫ levelProj hΦ Y m ≫ levelIncl hΦ Y m =
      (levelIncl hΦ X n ≫ M ≫ levelProj hΦ Y m) ≫ levelIncl hΦ Y m := by
    simp only [Category.assoc]
  refine (congrFun (congrFun e z) t).trans ((Mat_.comp_apply _ _ z t).trans ?_)
  refine Eq.trans ?_ (levelIncl_comp_apply M z t).symm
  by_cases ht : ∑ j, ((t j).1 : ℤ) = m
  · let w : (level Φ Y m).ι := ⟨t, ht⟩
    refine (Finset.sum_eq_single w (fun v _ hv => ?_)
      fun hw => absurd (Finset.mem_univ _) hw).trans ?_
    rotate_left
    · refine (congrArg (· ≫ _) (levelIncl_comp_levelProj_apply M z w)).trans ?_
      exact (congrArg (M z.1 t ≫ ·) (Mat_.id_apply_self ((bigTotal hΦ).obj Y) t)).trans
        (Category.comp_id _)
    · exact (congrArg (_ ≫ ·) (Mat_.id_apply_of_ne ((bigTotal hΦ).obj Y) v.1 t
        fun e => hv (Subtype.ext e))).trans
        comp_zero
  · refine (Finset.sum_eq_zero fun v _ => ?_).trans
      (hM z.1 t (by rw [z.2, h]; exact ht)).symm
    exact (congrArg (_ ≫ ·) (Mat_.id_apply_of_ne ((bigTotal hΦ).obj Y) v.1 t
      fun e : v.1 = t => ht (e ▸ v.2))).trans
      comp_zero

/-- Between parts of the wrong degrees a homogeneous matrix vanishes. -/
theorem IsHomogeneous.between_eq_zero {Y : Fin r → Strict C}
    {M : (bigTotal hΦ).obj X ⟶ (bigTotal hΦ).obj Y} {c n m : ℤ} (hM : IsHomogeneous M c)
    (h : n + c ≠ m) : levelIncl hΦ X n ≫ M ≫ levelProj hΦ Y m = 0 := by
  refine Mat_.hom_ext _ _ fun z w => ?_
  refine (levelIncl_comp_levelProj_apply M z w).trans ?_
  exact hM z.1 w.1 (by rw [z.2, w.2]; exact h.symm)

variable (hΦ) in
/-- A tuple of matrices of given degrees gives a homogeneous one. -/
theorem isHomogeneous_map {Y : Fin r → Strict C}
    (f : flatTuple.obj X ⟶ flatTuple.obj Y) (c : Fin r → ℤ)
    (hf : ∀ j, IsOfDegree (f j) (c j)) :
    IsHomogeneous (hΦ := hΦ) ((gradedTuple hΦ).map f) (∑ j, c j) :=
  fun s t h => gradedTuple_map_eq_zero hΦ f c hf s t h

variable (hΦ) in
/-- A tuple of chain maps gives a homogeneous matrix of degree zero. -/
theorem isHomogeneous_bigTotal {Y : Fin r → Strict C} (f : X ⟶ Y) :
    IsHomogeneous ((bigTotal hΦ).map f) 0 := by
  have := isHomogeneous_map hΦ (flatTuple.map f) (fun _ => 0)
    fun j => isOfDegree_flat_map (f j)
  rwa [Finset.sum_const_zero] at this

section Differential

/-- The sign before the place `i`, the differential there and the identity after it. -/
def koszulAt (Y : Strict C) (j i : Fin r) : flatObj Y ⟶ flatObj Y :=
  if j < i then degreeSign Y else if j = i then differential Y else 𝟙 (flatObj Y)

/-- Before the place: the sign. -/
theorem koszulAt_of_lt {Y : Strict C} {j i : Fin r} (h : j < i) :
    koszulAt Y j i = degreeSign Y :=
  if_pos h

/-- At the place: the differential. -/
theorem koszulAt_self {Y : Strict C} {i : Fin r} : koszulAt Y i i = differential Y :=
  (if_neg (lt_irrefl i)).trans (if_pos rfl)

/-- After the place: the identity. -/
theorem koszulAt_of_gt {Y : Strict C} {j i : Fin r} (h : i < j) :
    koszulAt Y j i = 𝟙 (flatObj Y) :=
  (if_neg (lt_asymm h)).trans (if_neg h.ne')

/-- Its degree. -/
theorem isOfDegree_koszulAt (Y : Strict C) (j i : Fin r) :
    IsOfDegree (koszulAt Y j i) (if j = i then 1 else 0) := by
  rcases lt_trichotomy j i with h | h | h
  · rw [koszulAt_of_lt h, if_neg h.ne]
    exact isOfDegree_degreeSign
  · subst h
    rw [koszulAt_self, if_pos rfl]
    exact isOfDegree_differential
  · rw [koszulAt_of_gt h, if_neg h.ne']
    exact isOfDegree_id _

/-- It is natural in chain maps. -/
theorem flatMap_comp_koszulAt {Y Z : Strict C} (f : Y ⟶ Z) (j i : Fin r) :
    flatMap f ≫ koszulAt Z j i = koszulAt Y j i ≫ flatMap f := by
  unfold koszulAt
  split_ifs
  · exact flatMap_comp_degreeSign _
  · exact flatMap_comp_differential _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

variable (X) (i : Fin r)

/-- The signs before the place `i`, the differential there and identities after it. -/
def koszul : flatTuple.obj X ⟶ flatTuple.obj X := fun j => koszulAt (X j) j i

/-- It is natural in tuples of chain maps. -/
theorem flatTuple_comp_koszul {Y : Fin r → Strict C} (f : X ⟶ Y) :
    flatTuple.map f ≫ koszul Y i = koszul X i ≫ flatTuple.map f :=
  funext fun j => flatMap_comp_koszulAt (f j) j i

variable (hΦ) in
/-- The differential on the whole sum. -/
def totalDiff : (bigTotal hΦ).obj X ⟶ (bigTotal hΦ).obj X :=
  ∑ i, (gradedTuple hΦ).map (koszul X i)

variable (hΦ) in
/-- It has degree one. -/
theorem isHomogeneous_totalDiff : IsHomogeneous (totalDiff hΦ X) 1 := by
  intro s t h
  let entry : ((bigTotal hΦ).obj X ⟶ (bigTotal hΦ).obj X) →+
      (((bigTotal hΦ).obj X).X s ⟶ ((bigTotal hΦ).obj X).X t) :=
    AddMonoidHom.mk' (fun M => M s t) fun _ _ => rfl
  show entry (totalDiff hΦ X) = 0
  rw [totalDiff, map_sum]
  refine Finset.sum_eq_zero fun i _ =>
    isHomogeneous_map hΦ _ _ (fun j => isOfDegree_koszulAt (X j) j i) s t ?_
  rwa [Finset.sum_ite_eq' Finset.univ i fun _ => (1 : ℤ), if_pos (Finset.mem_univ i)]

variable (hΦ) in
/-- It commutes with tuples of chain maps. -/
@[reassoc]
theorem bigTotal_comp_totalDiff {Y : Fin r → Strict C} (f : X ⟶ Y) :
    (bigTotal hΦ).map f ≫ totalDiff hΦ Y = totalDiff hΦ X ≫ (bigTotal hΦ).map f := by
  simp only [totalDiff, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (((gradedTuple hΦ).map_comp _ _).symm.trans
    (congrArg (gradedTuple hΦ).map (flatTuple_comp_koszul X i f))).trans
      ((gradedTuple hΦ).map_comp _ _)

end Differential

/-- Two tuples that agree but for one entry of opposite sign give opposite matrices. -/
theorem gradedTuple_map_eq_neg {O O' : Fin r → GradedMat C} (f g : O ⟶ O') (i : Fin r)
    (hi : (f i).hom = -(g i).hom) (hj : ∀ j, j ≠ i → f j = g j) :
    (gradedTuple hΦ).map f = -(gradedTuple hΦ).map g := by
  have hf : (fun j => (f j).hom : (fun j => (O j).mat) ⟶ fun j => (O' j).mat) =
      Function.update (fun j => (g j).hom) i ((-1 : ℤ) • (g i).hom) := by
    funext j
    rcases eq_or_ne j i with rfl | h
    · rw [Function.update_self, hi, neg_one_zsmul]
    · rw [Function.update_of_ne h, hj j h]
  show (tupleMatrix hΦ).map (fun j => (f j).hom : (fun j => (O j).mat) ⟶ fun j => (O' j).mat) =
    -(tupleMatrix hΦ).map (fun j => (g j).hom : (fun j => (O j).mat) ⟶ fun j => (O' j).mat)
  rw [hf, (additiveInEach_tupleMatrix hΦ).map_update_zsmul, Function.update_eq_self,
    neg_one_zsmul]

/-- The differential squares to zero. -/
theorem totalDiff_comp_self : totalDiff hΦ X ≫ totalDiff hΦ X = 0 := by
  classical
  simp only [totalDiff, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [← Functor.map_comp]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ hp e => hp ?_)
    (fun _ _ => Finset.mem_univ _) fun _ _ => rfl
  · obtain ⟨a, b⟩ := p
    rcases eq_or_ne a b with rfl | hab
    · have hz : (gradedTuple hΦ).map (koszul X a ≫ koszul X a) = 0 :=
        (additiveInEach_tupleMatrix hΦ).map_eq_zero _ a (by
          show (koszulAt (X a) a a ≫ koszulAt (X a) a a).hom = 0
          rw [koszulAt_self]
          exact differential_comp_self)
      simp only [hz, add_zero]
    · have anti : ∀ a b : Fin r, a < b →
          (gradedTuple hΦ).map (koszul X a ≫ koszul X b) =
            -(gradedTuple hΦ).map (koszul X b ≫ koszul X a) := by
        intro a b hab
        refine gradedTuple_map_eq_neg _ _ a ?_ fun j hj => ?_
        · show (koszulAt (X a) a a ≫ koszulAt (X a) a b).hom =
            -(koszulAt (X a) a b ≫ koszulAt (X a) a a).hom
          rw [koszulAt_self, koszulAt_of_lt hab]
          exact differential_comp_degreeSign
        · show koszulAt (X j) j a ≫ koszulAt (X j) j b = koszulAt (X j) j b ≫ koszulAt (X j) j a
          rcases lt_trichotomy j a with h | h | h
          · rw [koszulAt_of_lt h, koszulAt_of_lt (h.trans hab)]
          · exact absurd h hj
          · rw [koszulAt_of_gt h, Category.id_comp, Category.comp_id]
      dsimp only
      rcases lt_or_gt_of_ne hab with h | h
      · rw [anti a b h, add_neg_cancel]
      · rw [anti b a h, neg_add_cancel]
  · obtain ⟨a, b⟩ := p
    obtain rfl : b = a := congrArg Prod.fst e
    exact (additiveInEach_tupleMatrix hΦ).map_eq_zero _ b (by
      show (koszulAt (X b) b b ≫ koszulAt (X b) b b).hom = 0
      rw [koszulAt_self]
      exact differential_comp_self)

section Complex

variable (hΦ) (X)

/-- **The total complex.** -/
def totalComplex : CochainComplex (Mat_ E) ℤ where
  X := level Φ X
  d n m := levelIncl hΦ X n ≫ totalDiff hΦ X ≫ levelProj hΦ X m
  shape _ _ h := (isHomogeneous_totalDiff hΦ X).between_eq_zero h
  d_comp_d' n m l h _ := by
    simp only [Category.assoc]
    rw [(isHomogeneous_totalDiff hΦ X).levelIncl_comp_assoc h,
      reassoc_of% totalDiff_comp_self (hΦ := hΦ) (X := X), zero_comp, comp_zero]

variable {X} in
/-- The chain map of a tuple of chain maps. -/
def totalMap {Y : Fin r → Strict C} (f : X ⟶ Y) : totalComplex hΦ X ⟶ totalComplex hΦ Y where
  f n := levelIncl hΦ X n ≫ (bigTotal hΦ).map f ≫ levelProj hΦ Y n
  comm' n m h := by
    simp only [totalComplex, Category.assoc]
    rw [(isHomogeneous_bigTotal hΦ f).levelIncl_comp_assoc (add_zero n),
      (isHomogeneous_totalDiff hΦ X).levelIncl_comp_assoc h,
      ← Category.assoc ((bigTotal hΦ).map f), bigTotal_comp_totalDiff, Category.assoc]

/-- The total complex, as a functor of tuples of chain maps. -/
def totalChain : (Fin r → Strict C) ⥤ CochainComplex (Mat_ E) ℤ where
  obj := totalComplex hΦ
  map := totalMap hΦ
  map_id X := HomologicalComplex.hom_ext _ _ fun n => by
    show levelIncl hΦ X n ≫ (bigTotal hΦ).map (𝟙 X) ≫ levelProj hΦ X n = 𝟙 (level Φ X n)
    rw [(bigTotal hΦ).map_id, Category.id_comp, levelIncl_levelProj]
  map_comp {X Y Z} f g := HomologicalComplex.hom_ext _ _ fun n => by
    show _ = (levelIncl hΦ X n ≫ (bigTotal hΦ).map f ≫ levelProj hΦ Y n) ≫
      (levelIncl hΦ Y n ≫ (bigTotal hΦ).map g ≫ levelProj hΦ Z n)
    simp only [Category.assoc]
    rw [(isHomogeneous_bigTotal hΦ f).levelIncl_comp_assoc (add_zero n),
      ← Functor.map_comp_assoc]
    rfl

/-- The total complex of bounded complexes is bounded. -/
theorem isBounded_totalComplex : (totalComplex hΦ X).IsBounded := by
  refine (Set.finite_range fun z : ∀ j, Place (X j) => ∑ j, ((z j).1 : ℤ)).subset fun n hn => ?_
  by_contra hne
  refine hn ((IsZero.iff_id_eq_zero _).2 (Mat_.hom_ext _ _ fun z _ => ?_))
  exact absurd ⟨z.1, z.2⟩ hne

end Complex

end FoamCat.KirbyComplexes

end
