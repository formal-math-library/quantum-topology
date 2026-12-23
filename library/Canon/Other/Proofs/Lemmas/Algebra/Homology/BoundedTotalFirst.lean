import Canon.Other.Proofs.Lemmas.Algebra.Homology.BoundedTotalComplex

/-!
# The total complex as a functor of the bounded complex

The summands of the total complex of a bifunctor `F` on a bounded complex `A`, with their
inclusions and projections. For complexes that vanish outside their finite sets of degrees, a
map of bounded complexes gives a map of total complexes, natural in the second complex, and
homotopic maps give homotopic maps; so homotopy equivalent bounded complexes give isomorphic
functors on the homotopy category. A bounded complex in degree `0` gives the functor of its term.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.BoundedTotal

variable {C₁ C₂ C : Type*} [Category C₁] [Category C₂] [Category C] [Preadditive C₁]
  [Preadditive C₂] [Preadditive C] [HasFiniteBiproducts C]
  (F : C₁ ⥤ C₂ ⥤ C) [F.Additive] [∀ X, (F.obj X).Additive]
  (A : CochainComplex C₁ ℤ) (J : Finset ℤ)

omit [Preadditive C₂] [HasFiniteBiproducts C] [∀ X, (F.obj X).Additive] in
lemma isZero_obj {X : C₁} (h : IsZero X) (Y : C₂) : IsZero ((F.obj X).obj Y) :=
  (IsZero.iff_id_eq_zero _).2 <| by
    rw [← NatTrans.id_app, ← F.map_id, h.eq_of_src (𝟙 X) 0, F.map_zero]
    rfl

/-- The inclusion of the summand of a pair of degrees, zero if they do not add up to `k` or the
first is not in `J`. -/
def incl (K : CochainComplex C₂ ℤ) (j m k : ℤ) :
    (F.obj (A.X j)).obj (K.X m) ⟶ (total F A J K).X k :=
  if h : j ∈ J then (F.obj (A.X j)).map (diagonal K m (k - j)) ≫
      biproduct.ι (fun i : J => (F.obj (A.X i)).obj (K.X (k - i))) ⟨j, h⟩
  else 0

/-- The projection to the summand of a pair of degrees, zero if they do not add up to `k` or the
first is not in `J`. -/
def proj (K : CochainComplex C₂ ℤ) (j m k : ℤ) :
    (total F A J K).X k ⟶ (F.obj (A.X j)).obj (K.X m) :=
  if h : j ∈ J then biproduct.π (fun i : J => (F.obj (A.X i)).obj (K.X (k - i))) ⟨j, h⟩ ≫
      (F.obj (A.X j)).map (diagonal K (k - j) m)
  else 0

variable {A J}

lemma incl_of_notMem (K : CochainComplex C₂ ℤ) {j : ℤ} (h : j ∉ J) (m k : ℤ) :
    incl F A J K j m k = 0 :=
  dif_neg h

lemma incl_eq_ι (K : CochainComplex C₂ ℤ) (k : ℤ) (j : J) :
    incl F A J K j (k - j) k =
      biproduct.ι (fun i : J => (F.obj (A.X i)).obj (K.X (k - i))) j := by
  refine (dif_pos j.2).trans ?_
  rw [diagonal_self, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

lemma proj_eq_π (K : CochainComplex C₂ ℤ) (k : ℤ) (j : J) :
    proj F A J K j (k - j) k =
      biproduct.π (fun i : J => (F.obj (A.X i)).obj (K.X (k - i))) j := by
  refine (dif_pos j.2).trans ?_
  rw [diagonal_self, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

lemma incl_proj (K : CochainComplex C₂ ℤ) {j m k : ℤ} (hj : j ∈ J) (h : j + m = k) :
    incl F A J K j m k ≫ proj F A J K j m k = 𝟙 _ := by
  obtain rfl : m = k - j := by omega
  rw [incl_eq_ι F K k ⟨j, hj⟩, proj_eq_π F K k ⟨j, hj⟩]
  exact biproduct.ι_π_self _ _

lemma incl_proj_self (hA : ∀ j ∉ J, IsZero (A.X j)) (K : CochainComplex C₂ ℤ) {j m k : ℤ}
    (h : j + m = k) : incl F A J K j m k ≫ proj F A J K j m k = 𝟙 _ := by
  by_cases hj : j ∈ J
  · exact incl_proj F K hj h
  · exact (isZero_obj F (hA j hj) _).eq_of_src _ _

lemma incl_proj_of_ne (K : CochainComplex C₂ ℤ) {j j' : ℤ} (h : j ≠ j') (m m' k : ℤ) :
    incl F A J K j m k ≫ proj F A J K j' m' k = 0 := by
  unfold incl proj
  by_cases hj : j ∈ J <;> by_cases hj' : j' ∈ J
  · rw [dif_pos hj, dif_pos hj']
    refine (Category.assoc _ _ _).trans ?_
    erw [biproduct.ι_π_ne_assoc _ (fun e => h (congrArg Subtype.val e))]
    simp
  all_goals simp [hj, hj']

lemma sum_proj_incl (K : CochainComplex C₂ ℤ) (k : ℤ) :
    ∑ j : J, proj F A J K j (k - j) k ≫ incl F A J K j (k - j) k = 𝟙 _ := by
  simp only [incl_eq_ι, proj_eq_π]
  exact biproduct.total

/-- Maps out of a term of the total complex are equal if they are equal on all summands. -/
lemma hom_ext {K : CochainComplex C₂ ℤ} {k : ℤ} {Z : C} {f g : (total F A J K).X k ⟶ Z}
    (h : ∀ j m : ℤ, j ∈ J → j + m = k →
      incl F A J K j m k ≫ f = incl F A J K j m k ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← sum_proj_incl F K k, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, Category.assoc, h j (k - j) j.2 (by omega)]

lemma incl_d (K : CochainComplex C₂ ℤ) {j m k : ℤ} (hj : j ∈ J) (h : j + m = k) :
    incl F A J K j m k ≫ (total F A J K).d k (k + 1) =
      (F.obj (A.X j)).map (K.d m (m + 1)) ≫ incl F A J K j (m + 1) (k + 1) +
        m.negOnePow •
          ((F.map (A.d j (j + 1))).app (K.X m) ≫ incl F A J K (j + 1) m (k + 1)) := by
  obtain rfl : m = k - j := by omega
  rw [total_d, incl_eq_ι F K k ⟨j, hj⟩]
  refine Eq.trans ?_ (differential_comp_desc F (total F A J K)
    (fun i l k _ => incl F A J K i l k) (fun i l k _ hi => incl_of_notMem F K hi l k) k ⟨j, hj⟩)
  have e : biproduct.desc (fun i : J => incl F A J K i (k + 1 - i) (k + 1)) =
      𝟙 (term F A J K (k + 1)) :=
    biproduct.hom_ext' _ _ fun i => by
      rw [biproduct.ι_desc, incl_eq_ι]
      exact (Category.comp_id _).symm
  erw [e, Category.comp_id]
  rfl

lemma incl_d' (hA : ∀ j ∉ J, IsZero (A.X j)) (K : CochainComplex C₂ ℤ) {j m k : ℤ}
    (h : j + m = k) :
    incl F A J K j m k ≫ (total F A J K).d k (k + 1) =
      (F.obj (A.X j)).map (K.d m (m + 1)) ≫ incl F A J K j (m + 1) (k + 1) +
        m.negOnePow •
          ((F.map (A.d j (j + 1))).app (K.X m) ≫ incl F A J K (j + 1) m (k + 1)) := by
  by_cases hj : j ∈ J
  · exact incl_d F K hj h
  · exact (isZero_obj F (hA j hj) _).eq_of_src _ _

@[reassoc]
lemma incl_map {K L : CochainComplex C₂ ℤ} (f : K ⟶ L) {j m k : ℤ} (h : j + m = k) :
    incl F A J K j m k ≫ (map F f).f k =
      (F.obj (A.X j)).map (f.f m) ≫ incl F A J L j m k := by
  by_cases hj : j ∈ J
  · obtain rfl : m = k - j := by omega
    rw [incl_eq_ι F K k ⟨j, hj⟩, incl_eq_ι F L k ⟨j, hj⟩]
    exact biproduct.ι_map (fun i : J => (F.obj (A.X i)).map (f.f (k - i))) _
  · rw [incl_of_notMem F K hj, incl_of_notMem F L hj]
    simp

section First

variable {A' A'' : CochainComplex C₁ ℤ} {J' J'' : Finset ℤ} (hA : ∀ j ∉ J, IsZero (A.X j))
  (hA' : ∀ j ∉ J', IsZero (A'.X j))

variable (J J') in
/-- A map of bounded complexes on one term. -/
def mapTerm (f : A ⟶ A') (K : CochainComplex C₂ ℤ) (k : ℤ) :
    (total F A J K).X k ⟶ (total F A' J' K).X k :=
  biproduct.desc fun j : J =>
    (F.map (f.f j)).app (K.X (k - j)) ≫ incl F A' J' K j (k - j) k

include hA in
lemma incl_mapTerm (f : A ⟶ A') (K : CochainComplex C₂ ℤ) {j m k : ℤ} (h : j + m = k) :
    incl F A J K j m k ≫ mapTerm F J J' f K k =
      (F.map (f.f j)).app (K.X m) ≫ incl F A' J' K j m k := by
  by_cases hj : j ∈ J
  · obtain rfl : m = k - j := by omega
    rw [incl_eq_ι F K k ⟨j, hj⟩]
    exact biproduct.ι_desc _ _
  · exact (isZero_obj F (hA j hj) _).eq_of_src _ _

include hA hA' in
lemma mapTerm_comm (f : A ⟶ A') (K : CochainComplex C₂ ℤ) (k : ℤ) :
    mapTerm F J J' f K k ≫ (total F A' J' K).d k (k + 1) =
      (total F A J K).d k (k + 1) ≫ mapTerm F J J' f K (k + 1) := by
  refine hom_ext F fun j m hj h => ?_
  rw [← Category.assoc, incl_mapTerm F hA f K h, Category.assoc, incl_d' F hA' K h,
    ← Category.assoc, incl_d F K hj h]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_units_smul,
    Linear.units_smul_comp, Category.assoc]
  rw [incl_mapTerm F hA f K (by omega), incl_mapTerm F hA f K (by omega),
    NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc,
    ← F.map_comp, ← F.map_comp, f.comm]

/-- The map of total complexes of a map of the bounded complexes. -/
def mapFirst (f : A ⟶ A') (K : CochainComplex C₂ ℤ) : total F A J K ⟶ total F A' J' K where
  f := mapTerm F J J' f K
  comm' := by
    rintro k _ rfl
    exact mapTerm_comm F hA hA' f K k

lemma mapFirst_id (K : CochainComplex C₂ ℤ) : mapFirst F hA hA (𝟙 A) K = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun k => hom_ext F fun j m _ h => ?_
  refine (incl_mapTerm F hA (𝟙 A) K h).trans ?_
  simp

lemma mapFirst_comp (hA'' : ∀ j ∉ J'', IsZero (A''.X j)) (f : A ⟶ A') (g : A' ⟶ A'')
    (K : CochainComplex C₂ ℤ) :
    mapFirst F hA hA'' (f ≫ g) K = mapFirst F hA hA' f K ≫ mapFirst F hA' hA'' g K := by
  refine HomologicalComplex.hom_ext _ _ fun k => hom_ext F fun j m _ h => ?_
  refine (incl_mapTerm F hA (f ≫ g) K h).trans ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  show _ = incl F A J K j m k ≫ mapTerm F J J' f K k ≫ mapTerm F J' J'' g K k
  rw [← Category.assoc (incl F A J K j m k), incl_mapTerm F hA f K h, Category.assoc,
    incl_mapTerm F hA' g K h, F.map_comp, NatTrans.comp_app, Category.assoc]

lemma map_mapFirst (f : A ⟶ A') {K L : CochainComplex C₂ ℤ} (g : K ⟶ L) :
    map F g ≫ mapFirst F hA hA' f L = mapFirst F hA hA' f K ≫ map F g := by
  refine HomologicalComplex.hom_ext _ _ fun k => hom_ext F fun j m _ h => ?_
  show incl F A J K j m k ≫ (map F g).f k ≫ mapTerm F J J' f L k =
    incl F A J K j m k ≫ mapTerm F J J' f K k ≫ (map F g).f k
  rw [incl_map_assoc F g h, ← Category.assoc (incl F A J K j m k), incl_mapTerm F hA f L h,
    incl_mapTerm F hA f K h, Category.assoc, incl_map F g h, NatTrans.naturality_assoc]

variable (J J') in
/-- The part of a homotopy of the bounded complexes. -/
def homotopyHomFirst {f g : A ⟶ A'} (h : Homotopy f g) (K : CochainComplex C₂ ℤ) (k k' : ℤ) :
    (total F A J K).X k ⟶ (total F A' J' K).X k' :=
  biproduct.desc fun j : J => (k - j).negOnePow •
    ((F.map (h.hom j (j + (k' - k)))).app (K.X (k - j)) ≫
      incl F A' J' K (j + (k' - k)) (k - j) k')

include hA in
lemma incl_homotopyHomFirst {f g : A ⟶ A'} (h : Homotopy f g) (K : CochainComplex C₂ ℤ)
    {j l m k k' : ℤ} (hk : j + m = k) (hk' : l + m = k') :
    incl F A J K j m k ≫ homotopyHomFirst F J J' h K k k' =
      m.negOnePow • ((F.map (h.hom j l)).app (K.X m) ≫ incl F A' J' K l m k') := by
  by_cases hj : j ∈ J
  · obtain rfl : m = k - j := by omega
    obtain rfl : l = j + (k' - k) := by omega
    rw [incl_eq_ι F K k ⟨j, hj⟩]
    exact biproduct.ι_desc _ _
  · exact (isZero_obj F (hA j hj) _).eq_of_src _ _

/-- Homotopic maps of the bounded complexes give homotopic maps. -/
def mapFirstHomotopy {f g : A ⟶ A'} (h : Homotopy f g) (K : CochainComplex C₂ ℤ) :
    Homotopy (mapFirst F hA hA' f K) (mapFirst F hA hA' g K) where
  hom := homotopyHomFirst F J J' h K
  zero k k' hk := hom_ext F fun j m _ hm => by
    rw [incl_homotopyHomFirst F hA h K hm (show j + (k' - k) + m = k' by omega),
      h.zero j (j + (k' - k)) fun e => hk (by
        change j + (k' - k) + 1 = j at e
        show k' + 1 = k
        omega)]
    simp
  comm k := by
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    rw [dNext_eq (C := total F A J K) (D := total F A' J' K) (homotopyHomFirst F J J' h K)
        (show (ComplexShape.up ℤ).Rel (k + 1) (k + 1 + 1) from rfl),
      prevD_eq (C := total F A J K) (D := total F A' J' K) (homotopyHomFirst F J J' h K)
        (show (ComplexShape.up ℤ).Rel k (k + 1) from rfl)]
    refine hom_ext F fun j m hj hm => ?_
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hc := h.comm (j + 1)
    rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel (j + 1) (j + 1 + 1) from rfl),
      prevD_eq h.hom (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl)] at hc
    show incl F A J K (j + 1) m (k + 1) ≫ mapTerm F J J' f K (k + 1) =
      incl F A J K (j + 1) m (k + 1) ≫ (_ + _ + mapTerm F J J' g K (k + 1))
    simp only [Preadditive.comp_add]
    rw [incl_mapTerm F hA f K hm, incl_mapTerm F hA g K hm,
      ← Category.assoc (incl F A J K (j + 1) m (k + 1)), incl_d F K hj hm,
      ← Category.assoc (incl F A J K (j + 1) m (k + 1)),
      incl_homotopyHomFirst F hA h K hm (show j + m = k by omega)]
    simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc]
    rw [incl_d' F hA' K (show j + m = k by omega),
      incl_homotopyHomFirst F hA h K (show j + 1 + (m + 1) = k + 1 + 1 by omega)
        (show j + (m + 1) = k + 1 by omega),
      incl_homotopyHomFirst F hA h K (show j + 1 + 1 + m = k + 1 + 1 by omega)
        (show j + 1 + m = k + 1 by omega),
      hc, Int.negOnePow_succ]
    simp only [Preadditive.comp_add, Linear.comp_units_smul, smul_add, smul_smul,
      Int.units_mul_self, one_smul, Units.neg_smul, Preadditive.comp_neg,
      F.map_add, F.map_comp, NatTrans.app_add, NatTrans.comp_app, Preadditive.add_comp,
      Category.assoc, NatTrans.naturality_assoc]
    abel

/-- Homotopy equivalent bounded complexes give homotopy equivalent total complexes. -/
def mapFirstHomotopyEquiv (e : HomotopyEquiv A A') (K : CochainComplex C₂ ℤ) :
    HomotopyEquiv (total F A J K) (total F A' J' K) where
  hom := mapFirst F hA hA' e.hom K
  inv := mapFirst F hA' hA e.inv K
  homotopyHomInvId := (Homotopy.ofEq (mapFirst_comp F hA hA' hA _ _ K).symm).trans
    ((mapFirstHomotopy F hA hA e.homotopyHomInvId K).trans
      (Homotopy.ofEq (mapFirst_id F hA K)))
  homotopyInvHomId := (Homotopy.ofEq (mapFirst_comp F hA' hA hA' _ _ K).symm).trans
    ((mapFirstHomotopy F hA' hA' e.homotopyInvHomId K).trans
      (Homotopy.ofEq (mapFirst_id F hA' K)))

/-- The natural transformation of the functors on the homotopy category of a map of the bounded
complexes. -/
def functorMap (f : A ⟶ A') : functor F A J ⟶ functor F A' J' where
  app X := (HomotopyCategory.quotient C _).map (mapFirst F hA hA' f X.as)
  naturality X Y g := by
    obtain ⟨K⟩ := X
    obtain ⟨L⟩ := Y
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C₂ _).map_surjective g
    exact ((HomotopyCategory.quotient C _).map_comp _ _).symm.trans
      ((congrArg _ (map_mapFirst F hA hA' f g)).trans
        ((HomotopyCategory.quotient C _).map_comp _ _))

/-- Homotopy equivalent bounded complexes give isomorphic functors on the homotopy category. -/
def functorIso (e : HomotopyEquiv A A') : functor F A J ≅ functor F A' J' :=
  NatIso.ofComponents
    (fun X => HomotopyCategory.isoOfHomotopyEquiv (mapFirstHomotopyEquiv F hA hA' e X.as))
    fun g => (functorMap F hA hA' e.hom).naturality g

end First

section Singleton

/-- On a bounded complex in degree `0` the total complex is the image under its term. -/
def singletonIso (K : CochainComplex C₂ ℤ) :
    total F A {0} K ≅ ((F.obj (A.X 0)).mapHomologicalComplex _).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k =>
      { hom := proj F A {0} K 0 k k
        inv := incl F A {0} K 0 k k
        hom_inv_id := hom_ext F fun j m hj h => by
          obtain rfl := Finset.mem_singleton.1 hj
          obtain rfl : m = k := by omega
          show incl F A {0} K 0 m m ≫ proj F A {0} K 0 m m ≫ incl F A {0} K 0 m m =
            incl F A {0} K 0 m m ≫ 𝟙 _
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
            (incl_proj F K hj (zero_add _))).trans
              ((Category.id_comp _).trans (Category.comp_id _).symm))
        inv_hom_id := incl_proj F K (Finset.mem_singleton_self 0) (zero_add k) })
    (by
      rintro k _ rfl
      refine hom_ext F fun j m hj h => ?_
      obtain rfl := Finset.mem_singleton.1 hj
      obtain rfl : m = k := by omega
      show incl F A {0} K 0 m m ≫ proj F A {0} K 0 m m ≫ (F.obj (A.X 0)).map (K.d m (m + 1)) =
        incl F A {0} K 0 m m ≫ (total F A {0} K).d m (m + 1) ≫ proj F A {0} K 0 (m + 1) (m + 1)
      rw [← Category.assoc, incl_proj F K hj (zero_add _), ← Category.assoc,
        incl_d F K hj (zero_add _),
        incl_of_notMem F K (show (0 : ℤ) + 1 ∉ ({0} : Finset ℤ) by simp),
        comp_zero, smul_zero, add_zero, Category.id_comp, Category.assoc,
        incl_proj F K hj (zero_add _), Category.comp_id])

lemma map_singletonIso {K L : CochainComplex C₂ ℤ} (g : K ⟶ L) :
    map F (A := A) g ≫ (singletonIso F L).hom =
      (singletonIso F K).hom ≫ ((F.obj (A.X 0)).mapHomologicalComplex _).map g := by
  refine HomologicalComplex.hom_ext _ _ fun k => hom_ext F fun j m hj h => ?_
  obtain rfl := Finset.mem_singleton.1 hj
  obtain rfl : m = k := by omega
  show incl F A {0} K 0 m m ≫ (map F g).f m ≫ proj F A {0} L 0 m m =
    incl F A {0} K 0 m m ≫ proj F A {0} K 0 m m ≫ (F.obj (A.X 0)).map (g.f m)
  rw [incl_map_assoc F g (zero_add m), incl_proj F L hj (zero_add _), ← Category.assoc,
    incl_proj F K hj (zero_add _), Category.id_comp, Category.comp_id]

variable (A) in
/-- On a bounded complex in degree `0` the functor is that of its term. -/
def functorSingletonIso :
    functor F A {0} ≅ (F.obj (A.X 0)).mapHomotopyCategory (ComplexShape.up ℤ) :=
  NatIso.ofComponents
    (fun X => (HomotopyCategory.quotient C _).mapIso (singletonIso F X.as))
    fun {X Y} g => by
      obtain ⟨K⟩ := X
      obtain ⟨L⟩ := Y
      obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C₂ _).map_surjective g
      exact ((HomotopyCategory.quotient C _).map_comp _ _).symm.trans
        ((congrArg _ (map_singletonIso F g)).trans
          ((HomotopyCategory.quotient C _).map_comp _ _))

end Singleton

instance functor_additive : (functor F A J).Additive where
  map_add {X Y f g} := by
    obtain ⟨K⟩ := X
    obtain ⟨L⟩ := Y
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient C₂ _).map_surjective f
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C₂ _).map_surjective g
    have e : map F (A := A) (J := J) (f + g) = map F f + map F g := by
      ext k : 1
      refine hom_ext F fun j m _ h => ?_
      rw [incl_map F (f + g) h]
      show _ = incl F A J K j m k ≫ ((map F f).f k + (map F g).f k)
      rw [Preadditive.comp_add, incl_map F f h, incl_map F g h, HomologicalComplex.add_f_apply,
        Functor.map_add, Preadditive.add_comp]
    exact (congrArg (functor F A J).map
      ((HomotopyCategory.quotient C₂ _).map_add (f := f) (g := g)).symm).trans
        ((congrArg (HomotopyCategory.quotient C _).map e).trans
          (HomotopyCategory.quotient C _).map_add)

end Canon.BoundedTotal

end
