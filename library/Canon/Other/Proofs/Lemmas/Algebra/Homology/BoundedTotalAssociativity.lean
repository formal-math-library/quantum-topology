import Canon.Other.Proofs.Lemmas.Algebra.Homology.BoundedTotalFirst
import Mathlib.CategoryTheory.Functor.Trifunctor

/-!
# Associativity of total complexes

For bifunctors `F`, `G`, `M`, `H` with a natural isomorphism `H (M (a, b), c) ≅ G (a, F (b, c))`,
taking the total complex with a bounded complex `A` under `F` and then with a bounded complex
`A'` under `G` is taking it with the total complex of `A'` and `A` under `M`, by `H`, naturally
in the last complex.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.BoundedTotal

variable {C₁ C₂ C C₃ D E : Type*} [Category C₁] [Category C₂] [Category C] [Category C₃]
  [Category D] [Category E] {F : C₁ ⥤ C₂ ⥤ C} {G : C₃ ⥤ C ⥤ E} {M : C₃ ⥤ C₁ ⥤ D}
  {H : D ⥤ C₂ ⥤ E} (α : bifunctorComp₁₂ M H ≅ bifunctorComp₂₃ G F)

section Components

variable {a a' : C₃} {b b' : C₁} {c c' : C₂}

/-- A component of the associativity. -/
abbrev assocApp (a : C₃) (b : C₁) (c : C₂) :
    (H.obj ((M.obj a).obj b)).obj c ⟶ (G.obj a).obj ((F.obj b).obj c) :=
  ((α.hom.app a).app b).app c

/-- A component of the inverse of the associativity. -/
abbrev assocAppInv (a : C₃) (b : C₁) (c : C₂) :
    (G.obj a).obj ((F.obj b).obj c) ⟶ (H.obj ((M.obj a).obj b)).obj c :=
  ((α.inv.app a).app b).app c

@[reassoc]
lemma assocApp_inv : assocApp α a b c ≫ assocAppInv α a b c = 𝟙 _ :=
  congrArg (fun f => ((NatTrans.app f a).app b).app c) α.hom_inv_id

@[reassoc]
lemma assocAppInv_hom : assocAppInv α a b c ≫ assocApp α a b c = 𝟙 _ :=
  congrArg (fun f => ((NatTrans.app f a).app b).app c) α.inv_hom_id

@[reassoc]
lemma assocApp_natural_first (u : a ⟶ a') :
    (H.map ((M.map u).app b)).app c ≫ assocApp α a' b c =
      assocApp α a b c ≫ (G.map u).app ((F.obj b).obj c) :=
  congrArg (fun f : (bifunctorComp₁₂ M H).obj a ⟶ (bifunctorComp₂₃ G F).obj a' =>
    (f.app b).app c) (α.hom.naturality u)

@[reassoc]
lemma assocApp_natural_second (v : b ⟶ b') :
    (H.map ((M.obj a).map v)).app c ≫ assocApp α a b' c =
      assocApp α a b c ≫ (G.obj a).map ((F.map v).app c) :=
  congrArg (fun f => NatTrans.app f c) ((α.hom.app a).naturality v)

@[reassoc]
lemma assocApp_natural_third (w : c ⟶ c') :
    (H.obj ((M.obj a).obj b)).map w ≫ assocApp α a b c' =
      assocApp α a b c ≫ (G.obj a).map ((F.obj b).map w) :=
  ((α.hom.app a).app b).naturality w

end Components

variable [Preadditive C₁] [Preadditive C₂] [Preadditive C] [Preadditive C₃] [Preadditive D]
  [Preadditive E] [HasFiniteBiproducts C] [HasFiniteBiproducts D] [HasFiniteBiproducts E]
  [F.Additive] [∀ X, (F.obj X).Additive] [G.Additive] [∀ X, (G.obj X).Additive]
  [M.Additive] [∀ X, (M.obj X).Additive] [H.Additive] [∀ X, (H.obj X).Additive]
  {A : CochainComplex C₁ ℤ} {J : Finset ℤ} (hA : ∀ j ∉ J, IsZero (A.X j))
  (A' : CochainComplex C₃ ℤ) (J' : Finset ℤ) {J'' : Finset ℤ}
  (hJ'' : ∀ a ∈ J', ∀ b ∈ J, a + b ∈ J'') (K : CochainComplex C₂ ℤ)

variable (A J) in
/-- The map from a term of the one total complex to a term of the other. -/
def assocTerm (i j k : ℤ) :
    (H.obj ((total M A' J' A).X i)).obj (K.X j) ⟶ (total G A' J' (total F A J K)).X k :=
  ∑ a : J', (H.map (proj M A' J' A a (i - a) i)).app (K.X j) ≫ assocApp α _ _ _ ≫
    (G.obj (A'.X a)).map (incl F A J K (i - a) j (k - a)) ≫
      incl G A' J' (total F A J K) a (k - a) k

variable (A J) in
/-- The map back. -/
def assocTermInv (i j k : ℤ) :
    (total G A' J' (total F A J K)).X k ⟶ (H.obj ((total M A' J' A).X i)).obj (K.X j) :=
  ∑ a : J', proj G A' J' (total F A J K) a (k - a) k ≫
    (G.obj (A'.X a)).map (proj F A J K (i - a) j (k - a)) ≫ assocAppInv α _ _ _ ≫
      (H.map (incl M A' J' A a (i - a) i)).app (K.X j)

variable {A' J' K}

omit [Preadditive C₂] [HasFiniteBiproducts E] [∀ X, (H.obj X).Additive] in
lemma hom_ext_first {i : ℤ} {c : C₂} {Z : E}
    {f g : (H.obj ((total M A' J' A).X i)).obj c ⟶ Z}
    (h : ∀ a b : ℤ, a ∈ J' → a + b = i →
      (H.map (incl M A' J' A a b i)).app c ≫ f = (H.map (incl M A' J' A a b i)).app c ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← NatTrans.id_app, ← H.map_id,
    ← sum_proj_incl M A i, H.map_sum, NatTrans.app_sum, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [H.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc, h a (i - a) a.2 (by omega)]

omit [∀ X, (H.obj X).Additive] in
@[reassoc]
lemma incl_assocTerm {a b p i j k : ℤ} (h : a + b = i) (hp : a + p = k) :
    (H.map (incl M A' J' A a b i)).app (K.X j) ≫ assocTerm α A J A' J' K i j k =
      assocApp α _ _ _ ≫ (G.obj (A'.X a)).map (incl F A J K b j p) ≫
        incl G A' J' (total F A J K) a p k := by
  obtain rfl : b = i - a := by omega
  obtain rfl : p = k - a := by omega
  by_cases ha : a ∈ J'
  · rw [assocTerm, Preadditive.comp_sum, sum_eq_single ⟨a, ha⟩ fun a' hne => ?_]
    · rw [← NatTrans.comp_app_assoc, ← H.map_comp, incl_proj M A ha h, H.map_id,
        NatTrans.id_app, Category.id_comp]
    · rw [← NatTrans.comp_app_assoc, ← H.map_comp,
        incl_proj_of_ne M A fun e => hne (Subtype.ext e.symm), H.map_zero]
      exact zero_comp
  · rw [incl_of_notMem M A ha, incl_of_notMem G _ ha, H.map_zero]
    simp

omit [H.Additive] [∀ X, (H.obj X).Additive] in
include hA in
lemma incl_assocTermInv {a b p i j k : ℤ} (ha : a ∈ J') (h : a + b = i) (hp : a + p = k)
    (hb : b + j = p) :
    (G.obj (A'.X a)).map (incl F A J K b j p) ≫ incl G A' J' (total F A J K) a p k ≫
        assocTermInv α A J A' J' K i j k =
      assocAppInv α _ _ _ ≫ (H.map (incl M A' J' A a b i)).app (K.X j) := by
  obtain rfl : b = i - a := by omega
  obtain rfl : p = k - a := by omega
  rw [assocTermInv, Preadditive.comp_sum, sum_eq_single ⟨a, ha⟩ fun a' hne => ?_]
  · rw [← Category.assoc (incl G A' J' _ _ _ _), incl_proj G (total F A J K) ha hp,
      Category.id_comp, ← Functor.map_comp_assoc, incl_proj_self F hA K hb,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [← Category.assoc (incl G A' J' _ _ _ _),
      incl_proj_of_ne G _ fun e => hne (Subtype.ext e.symm), zero_comp]

include hJ'' in
lemma sum_proj_incl_shift {a : ℤ} (ha : a ∈ J') (k : ℤ) :
    ∑ i : J'', proj F A J K (i - a) (k - i) (k - a) ≫ incl F A J K (i - a) (k - i) (k - a) =
      𝟙 ((total F A J K).X (k - a)) := by
  refine hom_ext F fun b m hb h => ?_
  rw [Preadditive.comp_sum, Category.comp_id,
    sum_eq_single ⟨a + b, hJ'' a ha b hb⟩ fun i hne => ?_]
  · have key : ∀ b' m', b' = b → m' = m → incl F A J K b m (k - a) ≫
        proj F A J K b' m' (k - a) ≫ incl F A J K b' m' (k - a) = incl F A J K b m (k - a) := by
      rintro b' m' rfl rfl
      rw [← Category.assoc, incl_proj F K hb h, Category.id_comp]
    exact key _ _ (show a + b - a = b by omega) (show k - (a + b) = m by omega)
  · rw [← Category.assoc, incl_proj_of_ne F K fun e => hne (Subtype.ext (by
      show (i : ℤ) = a + b
      omega)), zero_comp]

omit [∀ X, (H.obj X).Additive] in
include hA in
lemma assocTerm_comp_d {i j k : ℤ} (h : i + j = k) :
    assocTerm α A J A' J' K i j k ≫ (total G A' J' (total F A J K)).d k (k + 1) =
      (H.obj ((total M A' J' A).X i)).map (K.d j (j + 1)) ≫
          assocTerm α A J A' J' K i (j + 1) (k + 1) +
        j.negOnePow • ((H.map ((total M A' J' A).d i (i + 1))).app (K.X j) ≫
          assocTerm α A J A' J' K (i + 1) j (k + 1)) := by
  refine hom_ext_first fun a b ha hab => ?_
  by_cases hb : b ∈ J
  · obtain ⟨p, hp⟩ : ∃ p, a + p = k := ⟨k - a, by omega⟩
    rw [incl_assocTerm_assoc α hab hp, incl_d G (total F A J K) ha hp]
    simp only [Preadditive.comp_add, Linear.comp_units_smul]
    rw [← NatTrans.naturality_assoc, ← Functor.map_comp_assoc,
      incl_d F K hb (show b + j = p by omega), ← NatTrans.comp_app_assoc, ← H.map_comp,
      incl_d M A ha hab]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Units.smul_def,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp, Functor.map_add, Functor.map_zsmul,
      Functor.map_comp, NatTrans.app_add, NatTrans.app_zsmul, NatTrans.comp_app, Category.assoc,
      smul_add, smul_smul, NatTrans.naturality_assoc]
    rw [← (H.map (incl M A' J' A a b i)).naturality_assoc,
      incl_assocTerm α hab (show a + (p + 1) = k + 1 by omega),
      incl_assocTerm α (show a + (b + 1) = i + 1 by omega) (show a + (p + 1) = k + 1 by omega),
      incl_assocTerm α (show a + 1 + b = i + 1 by omega) (show a + 1 + p = k + 1 by omega),
      assocApp_natural_third_assoc, assocApp_natural_second_assoc, assocApp_natural_first_assoc,
      ← Units.val_mul, ← Int.negOnePow_add, show j + b = p by omega]
    abel
  · exact (isZero_obj H ((M.obj (A'.X a)).map_isZero (hA b hb)) _).eq_of_src _ _

include hA hJ'' in
/-- The total complex with a bounded complex followed by that with another is the total complex
with the total complex of the two. -/
def assocIso (K : CochainComplex C₂ ℤ) :
    total H (total M A' J' A) J'' K ≅ total G A' J' (total F A J K) :=
  isoOfDecomposition (F := H) (A := total M A' J' A) (J := J'') (K := K)
    (total G A' J' (total F A J K))
    (fun i j k _ => assocTerm α A J A' J' K i j k)
    (fun i j k _ => assocTermInv α A J A' J' K i j k)
    (fun i j k h hi => hom_ext_first fun a b ha hab => by
      rw [incl_assocTerm α hab (show a + (k - a) = k by omega),
        incl_of_notMem F K fun hb => hi (hab ▸ hJ'' a ha b hb)]
      simp)
    (fun i j k h => hom_ext_first fun a b ha hab => by
      rw [incl_assocTerm_assoc α hab (show a + (k - a) = k by omega),
        incl_assocTermInv α hA ha hab (by omega) (by omega), assocApp_inv_assoc,
        Category.comp_id])
    (fun i j i' j' k h h' hne => hom_ext_first fun a b ha hab => by
      rw [incl_assocTerm_assoc α hab (show a + (k - a) = k by omega), comp_zero, assocTermInv,
        Preadditive.comp_sum, sum_eq_single ⟨a, ha⟩ fun a' ha' => ?_]
      · rw [← Category.assoc (incl G A' J' _ _ _ _), incl_proj G (total F A J K) ha (by omega),
          Category.id_comp, ← Functor.map_comp_assoc, incl_proj_of_ne F K (by
            show b ≠ i' - a
            omega), Functor.map_zero, zero_comp, comp_zero]
      · rw [← Category.assoc (incl G A' J' _ _ _ _),
          incl_proj_of_ne G _ fun e => ha' (Subtype.ext e.symm), zero_comp])
    (fun k => by
      simp only [assocTermInv, Preadditive.sum_comp, Category.assoc]
      rw [Finset.sum_comm, ← sum_proj_incl G (total F A J K) k]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e : ∀ i : J'', assocAppInv α (A'.X a) (A.X (i - a)) (K.X (k - i)) ≫
          (H.map (incl M A' J' A a (i - a) i)).app (K.X (k - i)) ≫
            assocTerm α A J A' J' K i (k - i) k =
          (G.obj (A'.X a)).map (incl F A J K (i - a) (k - i) (k - a)) ≫
            incl G A' J' (total F A J K) a (k - a) k := fun i => by
        rw [incl_assocTerm α (show (a : ℤ) + (i - a) = i by omega)
          (show (a : ℤ) + (k - a) = k by omega), assocAppInv_hom_assoc]
      simp only [e, ← Functor.map_comp_assoc]
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum,
        sum_proj_incl_shift hJ'' a.2 k, CategoryTheory.Functor.map_id, Category.id_comp])
    (fun i j k h => assocTerm_comp_d α hA h)

include hA in
lemma incl_assocIso {i j k : ℤ} (hi : i ∈ J'') (h : i + j = k) :
    incl H (total M A' J' A) J'' K i j k ≫ (assocIso α hA hJ'' K).hom.f k =
      assocTerm α A J A' J' K i j k := by
  obtain rfl : j = k - i := by omega
  rw [incl_eq_ι H K k ⟨i, hi⟩]
  exact biproduct.ι_desc (fun i' : J'' => assocTerm α A J A' J' K i' (k - i') k) ⟨i, hi⟩

/-- The associativity is natural in the last complex. -/
lemma map_assocIso {L : CochainComplex C₂ ℤ} (g : K ⟶ L) :
    map H g ≫ (assocIso α hA (A' := A') hJ'' L).hom =
      (assocIso α hA (A' := A') hJ'' K).hom ≫ map G (map F g) := by
  refine HomologicalComplex.hom_ext _ _ fun k => hom_ext H fun i j hi h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, incl_map_assoc H g h,
    incl_assocIso α hA hJ'' hi h, ← Category.assoc (incl H _ _ _ _ _ _),
    incl_assocIso α hA hJ'' hi h]
  refine hom_ext_first fun a b ha hab => ?_
  rw [← NatTrans.naturality_assoc, incl_assocTerm α hab (show a + (k - a) = k by omega),
    incl_assocTerm_assoc α hab (show a + (k - a) = k by omega),
    incl_map G (map F g) (show a + (k - a) = k by omega), assocApp_natural_third_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, incl_map F g (by omega)]

include hA hJ'' in
/-- The functor of a bounded complex followed by that of another is the functor of their total
complex. -/
def functorCompIso :
    functor F A J ⋙ functor G A' J' ≅ functor H (total M A' J' A) J'' :=
  NatIso.ofComponents
    (fun X => (HomotopyCategory.quotient E _).mapIso (assocIso α hA (A' := A') hJ'' X.as).symm)
    fun {X Y} g => by
      obtain ⟨K⟩ := X
      obtain ⟨L⟩ := Y
      obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C₂ _).map_surjective g
      have e : map G (map F g) ≫ (assocIso α hA (A' := A') hJ'' L).inv =
          (assocIso α hA (A' := A') hJ'' K).inv ≫ map H g := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, map_assocIso]
      exact ((HomotopyCategory.quotient E _).map_comp _ _).symm.trans
        ((congrArg _ e).trans ((HomotopyCategory.quotient E _).map_comp _ _))

end Canon.BoundedTotal

end
