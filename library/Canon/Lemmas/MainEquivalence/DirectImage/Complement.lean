import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.CategoryTheory.UniversalArrowShift
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Exact functors whose two adjoints agree up to a shift

Let an exact functor `P` have a left adjoint `L` and a right adjoint `R`, and let `c : F ⟶ P N` be
the universal arrow, so that `N` is `L F`.  If every morphism `P W ⟶ P N` is uniquely the sum of one
through `c` and one in the image of `P`, then `R F` is a complement of `L F` in `R P L F`.  For
pullback along a projective line `R P` is the sum of the identity and a shift, and then `R F` is
this shift of `L F`.  The condition holds for all `F` if it does for compact generators.

## Main definitions and results

* `CategoryTheory.Functor.IsComplement`: the condition.
* `CategoryTheory.Functor.isComplement_of_compact_generators`: the criterion.
* `CategoryTheory.Functor.IsComplement.of_distinguished`: the case of a localisation of `P N` that
  sees all morphisms to `N`.
* `CategoryTheory.Functor.isComplement_of_parts`: the case of a part of `P N`.
-/

universe w

namespace CategoryTheory.Functor

open Category Limits Pretriangulated Triangulated

section Preadditive

variable {S T : Type*} [Category* S] [Category* T] [Preadditive T] (P : S ⥤ T)

/-- Every morphism `P W ⟶ P N` is uniquely the sum of one through `c` and one in the image of
`P`. -/
def IsComplement {F : T} {N : S} (c : F ⟶ P.obj N) : Prop :=
  ∀ W : S, Function.Bijective fun x : (P.obj W ⟶ F) × (W ⟶ N) => x.1 ≫ c + P.map x.2

variable {P}

/-- The condition in terms of a right adjoint. -/
theorem isComplement_iff_isIso [Preadditive S] [HasBinaryBiproducts S] [P.Additive] {R : T ⥤ S}
    (adj : P ⊣ R) {F : T} {N : S} (c : F ⟶ P.obj N) :
    P.IsComplement c ↔ IsIso (biprod.desc (R.map c) (adj.unit.app N)) := by
  have := adj.right_adjoint_additive
  let e (W : S) : (P.obj W ⟶ F) × (W ⟶ N) ≃ (W ⟶ R.obj F ⊞ N) :=
    { toFun x := biprod.lift (adj.homEquiv _ _ x.1) x.2
      invFun f := ((adj.homEquiv _ _).symm (f ≫ biprod.fst), f ≫ biprod.snd)
      left_inv x := by simp
      right_inv f := by ext <;> simp }
  have h (W : S) : Function.Bijective (fun x : (P.obj W ⟶ F) × (W ⟶ N) => x.1 ≫ c + P.map x.2) ↔
      Function.Bijective fun f : W ⟶ R.obj F ⊞ N =>
        f ≫ biprod.desc (R.map c) (adj.unit.app N) := by
    refine ((adj.homEquiv W (P.obj N)).bijective.of_comp_iff' _).symm.trans
      ((iff_of_eq (congrArg Function.Bijective (funext fun x => ?_))).trans
        (Function.Bijective.of_comp_iff _ (e W).bijective))
    simp [e, Adjunction.homEquiv_unit, biprod.lift_desc]
  refine ⟨fun hc => isIso_of_yoneda_map_bijective _ fun W => (h W).1 (hc W), fun hc W =>
    (h W).2 ?_⟩
  exact ((yoneda.mapIso (asIso (biprod.desc (R.map c) (adj.unit.app N)))).app
    (.op W)).toEquiv.bijective

end Preadditive

section Sum

variable {S T : Type*} [Category* S] [Category* T] [Preadditive S] [HasBinaryBiproducts S]
  (R L : T ⥤ S)

/-- The sum of two functors. -/
noncomputable def biprodFunctor : T ⥤ S where
  obj X := R.obj X ⊞ L.obj X
  map f := biprod.map (R.map f) (L.map f)

instance [Preadditive T] [R.Additive] [L.Additive] : (biprodFunctor R L).Additive where
  map_add {X Y f g} :=
    show biprod.map (R.map (f + g)) (L.map (f + g)) =
      biprod.map (R.map f) (L.map f) + biprod.map (R.map g) (L.map g) by ext <;> simp

instance (J : Type*) [Category* J] [PreservesColimitsOfShape J R] [PreservesColimitsOfShape J L] :
    PreservesColimitsOfShape J (biprodFunctor R L) where
  preservesColimit {K} := ⟨fun {c} hc => by
    let hR := isColimitOfPreserves R hc
    let hL := isColimitOfPreserves L hc
    let i : R ⟶ biprodFunctor R L :=
      { app _ := biprod.inl, naturality _ _ _ := (biprod.inl_map _ _).symm }
    let j : L ⟶ biprodFunctor R L :=
      { app _ := biprod.inr, naturality _ _ _ := (biprod.inr_map _ _).symm }
    let a (s : Cocone (K ⋙ biprodFunctor R L)) := (Cocone.precompose (whiskerLeft K i)).obj s
    let b (s : Cocone (K ⋙ biprodFunctor R L)) := (Cocone.precompose (whiskerLeft K j)).obj s
    refine ⟨⟨fun s => biprod.desc (hR.desc (a s)) (hL.desc (b s)), fun s l => ?_, fun s m hm => ?_⟩⟩
    · refine biprod.hom_ext' _ _ ?_ ?_
      · exact (biprod.inl_map_assoc _ _ _).trans
          ((congrArg _ (biprod.inl_desc _ _)).trans (hR.fac (a s) l))
      · exact (biprod.inr_map_assoc _ _ _).trans
          ((congrArg _ (biprod.inr_desc _ _)).trans (hL.fac (b s) l))
    · refine biprod.hom_ext' _ _ ?_ ?_
      · refine (hR.uniq (a s) _ fun l => ?_).trans (biprod.inl_desc _ _).symm
        exact (biprod.inl_map_assoc _ _ _).symm.trans (congrArg _ (hm l))
      · refine (hL.uniq (b s) _ fun l => ?_).trans (biprod.inr_desc _ _).symm
        exact (biprod.inr_map_assoc _ _ _).symm.trans (congrArg _ (hm l))⟩

end Sum

section Triangulated

open ZeroObject

variable {S T : Type*} [Category* S] [Category* T] [Preadditive S]
  [HasShift T ℤ] [HasZeroObject T] [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T]

/-- The objects all of whose shifts are inverted by a natural transformation of functors that are
exact on distinguished triangles form a triangulated subcategory. -/
theorem _root_.CategoryTheory.NatTrans.isTriangulated_shiftInvertible_of_exact {F G : T ⥤ S}
    [F.Additive] [G.Additive] (τ : F ⟶ G)
    (hF : ∀ t ∈ distTriang T, ∀ {Z : S} (g : Z ⟶ F.obj t.obj₂), g ≫ F.map t.mor₂ = 0 →
      ∃ h : Z ⟶ F.obj t.obj₁, g = h ≫ F.map t.mor₁)
    (hG : ∀ t ∈ distTriang T, ∀ {Z : S} (g : Z ⟶ G.obj t.obj₂), g ≫ G.map t.mor₂ = 0 →
      ∃ h : Z ⟶ G.obj t.obj₁, g = h ≫ G.map t.mor₁) : τ.shiftInvertible.IsTriangulated where
  exists_zero := ⟨0, isZero_zero T, fun n =>
    ⟨0, (F.map_isZero ((shiftFunctor T n).map_isZero (isZero_zero T))).eq_of_src _ _,
      (G.map_isZero ((shiftFunctor T n).map_isZero (isZero_zero T))).eq_of_src _ _⟩⟩
  isStableUnderShiftBy m :=
    { le_shift := fun X h n =>
        (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorAdd T m n).app X)).1 (h (m + n)) }
  ext₂' t ht h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun n => by
    have hS := Triangle.shift_distinguished t ht n
    refine τ.isIso_app_obj₂_of_exact hF hG hS ?_ (h₁ n) (h₃ n) ?_
    · exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorAdd T n (-1)).app _)).1 (h₃ _)
    · exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorAdd T n 1).app _)).1 (h₁ _)

end Triangulated

/-- Exactness of a sum. -/
theorem exists_lift_biprod {S : Type*} [Category* S] [Preadditive S] [HasBinaryBiproducts S]
    {A A' A'' B B' B'' Z : S} {a : A ⟶ A'} {a' : A' ⟶ A''} {b : B ⟶ B'} {b' : B' ⟶ B''}
    (ha : ∀ g : Z ⟶ A', g ≫ a' = 0 → ∃ h, g = h ≫ a)
    (hb : ∀ g : Z ⟶ B', g ≫ b' = 0 → ∃ h, g = h ≫ b) (g : Z ⟶ A' ⊞ B')
    (hg : g ≫ biprod.map a' b' = 0) : ∃ h, g = h ≫ biprod.map a b := by
  obtain ⟨x, hx⟩ := ha (g ≫ biprod.fst) (by rw [assoc, ← biprod.map_fst, reassoc_of% hg, zero_comp])
  obtain ⟨y, hy⟩ := hb (g ≫ biprod.snd) (by rw [assoc, ← biprod.map_snd, reassoc_of% hg, zero_comp])
  exact ⟨biprod.lift x y, by ext <;> simp [hx, hy]⟩

section Adjoints

variable {S T : Type*} [Category* S] [Category* T] [Preadditive T] {P : S ⥤ T}

/-- The condition does not depend on the universal arrow. -/
theorem IsComplement.of_isUniversalArrowTo {F : T} {N N' : S} {c : F ⟶ P.obj N} {c' : F ⟶ P.obj N'}
    (h : P.IsComplement c) (hc : P.IsUniversalArrowTo c) (hc' : P.IsUniversalArrowTo c') :
    P.IsComplement c' := by
  obtain ⟨φ, hφ : c ≫ P.map φ = c'⟩ := (hc N').2 c'
  obtain ⟨ψ, hψ : c' ≫ P.map ψ = c⟩ := (hc' N).2 c
  have h₁ : φ ≫ ψ = 𝟙 N := (hc N).1 (by simp [reassoc_of% hφ, hψ])
  have h₂ : ψ ≫ φ = 𝟙 N' := (hc' N').1 (by simp [reassoc_of% hψ, hφ])
  intro W
  let e : N ≅ N' := ⟨φ, ψ, h₁, h₂⟩
  let E : (P.obj W ⟶ F) × (W ⟶ N) ≃ (P.obj W ⟶ F) × (W ⟶ N') :=
    (Equiv.refl _).prodCongr e.homToEquiv
  refine (Function.Bijective.of_comp_iff _ E.bijective).1
    ((iff_of_eq (congrArg Function.Bijective (funext fun x => ?_))).1
      (((P.mapIso e).homToEquiv (Z := P.obj W)).bijective.comp (h W)))
  simp [E, e, hφ]

variable [HasShift S ℤ] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [P.CommShift ℤ]

/-- The condition passes to translates. -/
theorem IsComplement.shift {F : T} {N : S} {c : F ⟶ P.obj N} (hc : P.IsComplement c) (n : ℤ) :
    P.IsComplement (c⟦n⟧' ≫ (P.commShiftIso n).inv.app N) := by
  intro W
  let i : (W⟦-n⟧)⟦n⟧ ≅ W := (shiftFunctorCompIsoId S (-n) n (by omega)).app W
  let j : (P.obj (W⟦-n⟧))⟦n⟧ ≅ P.obj W := ((P.commShiftIso n).app _).symm ≪≫ P.mapIso i
  let σ := Functor.FullyFaithful.ofFullyFaithful (shiftFunctor T n)
  let σ' := Functor.FullyFaithful.ofFullyFaithful (shiftFunctor S n)
  let E : (P.obj (W⟦-n⟧) ⟶ F) × (W⟦-n⟧ ⟶ N) ≃ (P.obj W ⟶ F⟦n⟧) × (W ⟶ N⟦n⟧) :=
    (σ.homEquiv.trans (j.homCongr (Iso.refl _))).prodCongr
      (σ'.homEquiv.trans (i.homCongr (Iso.refl _)))
  let E' : (P.obj (W⟦-n⟧) ⟶ P.obj N) ≃ (P.obj W ⟶ P.obj (N⟦n⟧)) :=
    σ.homEquiv.trans (j.homCongr ((P.commShiftIso n).app N).symm)
  refine (Function.Bijective.of_comp_iff _ E.bijective).1
    ((iff_of_eq (congrArg Function.Bijective (funext fun x => ?_))).1
      (E'.bijective.comp (hc (W⟦-n⟧))))
  simp [E, E', j, σ, σ']

end Adjoints

section Triangulated

variable {S T : Type*} [Category* S] [Category* T] [HasShift S ℤ] [Preadditive S] [HasShift T ℤ]
  [HasZeroObject T] [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {P : S ⥤ T}

omit [HasShift S ℤ] [HasShift T ℤ] [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] in
/-- An object without maps from the image of `P` and to it. -/
theorem isComplement_of_isZero [P.PreservesZeroMorphisms] {F : T} {N : S} (hN : IsZero N)
    (hF : ∀ (W : S) (f : P.obj W ⟶ F), f = 0) (c : F ⟶ P.obj N) : P.IsComplement c := fun W =>
  ⟨fun _ _ _ => Prod.ext ((hF W _).trans (hF W _).symm) (hN.eq_of_tgt _ _), fun _ =>
    ⟨0, (P.map_isZero hN).eq_of_tgt _ _⟩⟩

/-- The condition for the first object of a triangle over `P N`, if maps from the image of `P` to
the third one are those to `N`. -/
theorem IsComplement.of_distinguished [P.CommShift ℤ] [P.Additive] {A C : T} {N : S}
    {a : A ⟶ P.obj N} {b : P.obj N ⟶ C} {d : C ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a b d ∈ distTriang T)
    (h : ∀ W : S, Function.Bijective fun f : W ⟶ N => P.map f ≫ b) : P.IsComplement a := by
  have hab : a ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hbd : b ≫ d = 0 := comp_distTriang_mor_zero₂₃ _ hT
  refine fun W => ⟨fun x y e => ?_, fun f => ?_⟩
  · have h₁ : (x.1 - y.1) ≫ a + P.map (x.2 - y.2) = 0 := by
      simp only [Preadditive.sub_comp, P.map_sub] at e ⊢
      rw [sub_add_sub_comm, sub_eq_zero]
      exact e
    have h₂ : x.2 - y.2 = 0 := (h W).1 (by
      simpa [hab] using congrArg (· ≫ b) h₁)
    rw [h₂, P.map_zero, add_zero] at h₁
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ _ hT ((shiftFunctor T (1 : ℤ)).map (x.1 - y.1))
      ((Functor.map_comp _ _ _).symm.trans ((congrArg _ h₁).trans (Functor.map_zero _ _ _)))
    obtain ⟨w, hw⟩ := (h (W⟦(1 : ℤ)⟧)).2 ((P.commShiftIso (1 : ℤ)).hom.app W ≫ g)
    have h₃ : (x.1 - y.1)⟦(1 : ℤ)⟧' = 0 := by
      rw [← cancel_epi ((P.commShiftIso (1 : ℤ)).hom.app W), comp_zero]
      refine (congrArg (_ ≫ ·) hg).trans ((assoc _ _ _).symm.trans
        ((congrArg (· ≫ d) hw.symm).trans ?_))
      simp [hbd]
    exact Prod.ext (sub_eq_zero.1 ((shiftFunctor T (1 : ℤ)).map_injective
      (h₃.trans (Functor.map_zero _ _ _).symm))) (sub_eq_zero.1 h₂)
  · obtain ⟨y, hy⟩ := (h W).2 (f ≫ b)
    obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ _ hT (f - P.map y)
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 hy.symm))
    exact ⟨(x, y), (congrArg (· + P.map y) hx.symm).trans (sub_add_cancel _ _)⟩

variable [HasZeroObject S] [∀ n : ℤ, (shiftFunctor S n).Additive] [Pretriangulated S]
  [P.CommShift ℤ] [P.IsTriangulated] [CategoryTheory.IsTriangulated T] [HasCoproducts.{w} T]
  [LocallySmall.{w} T] {L R : T ⥤ S} (adjL : L ⊣ P) (adjR : P ⊣ R)
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) P]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R]

include adjL adjR

/-- **The condition for all universal arrows** if it holds for compact generators. -/
theorem isComplement_of_compact_generators {ι : Type w} (G : ι → T)
    (hG : ∀ (i : ι) (n : ℤ), CompactLocalizing.finitelySupported.{w} T ((G i)⟦n⟧))
    (hgen : ∀ X : T, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (h : ∀ i, ∃ (N : S) (c : G i ⟶ P.obj N), P.IsUniversalArrowTo c ∧ P.IsComplement c)
    {F : T} {N : S} {c : F ⟶ P.obj N} (hc : P.IsUniversalArrowTo c) : P.IsComplement c := by
  have := hasBinaryBiproducts_of_finite_biproducts S
  let := adjL.leftAdjointCommShift ℤ
  have := adjL.commShift_of_rightAdjoint ℤ
  have := adjL.isTriangulated_leftAdjoint
  let := adjR.rightAdjointCommShift ℤ
  have := adjR.commShift_of_leftAdjoint ℤ
  have := adjR.isTriangulated_rightAdjoint
  have := adjL.leftAdjoint_preservesColimits
  let τ : R.biprodFunctor L ⟶ L ⋙ P ⋙ R :=
    { app F := biprod.desc (R.map (adjL.unit.app F)) (adjR.unit.app (L.obj F))
      naturality F F' f := by
        change biprod.map (R.map f) (L.map f) ≫ biprod.desc _ _ =
          biprod.desc _ _ ≫ R.map (P.map (L.map f))
        refine biprod.hom_ext' _ _ ?_ ?_
        · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, ← R.map_comp,
            ← R.map_comp]
          exact congrArg R.map (adjL.unit.naturality f)
        · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
          exact adjR.unit.naturality (L.map f) }
  have := τ.isTriangulated_shiftInvertible_of_exact (fun t ht Z g hg => exists_lift_biprod
    (NatTrans.exists_lift_of_comp_map_eq_zero R ht) (NatTrans.exists_lift_of_comp_map_eq_zero L ht)
    g hg) fun t ht Z g hg => NatTrans.exists_lift_of_comp_map_eq_zero (L ⋙ P ⋙ R) ht g hg
  have (J : Type w) := τ.isClosedUnderColimitsOfShape_shiftInvertible (Discrete J)
  have hτ (X : T) : IsIso (τ.app X) ↔ P.IsComplement (adjL.unit.app X) :=
    (isComplement_iff_isIso adjR _).symm
  have key := CompactLocalizing.prop_of_compact_generators τ.shiftInvertible G hG (fun i n => by
    obtain ⟨N, c, hc, hc'⟩ := h i
    exact (hτ _).2 ((hc'.shift n).of_isUniversalArrowTo (hc.shift n)
      (adjL.isUniversalArrowTo_unit _))) hgen F 0
  exact ((hτ F).1 ((NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero T ℤ).app F)).1 key)
    ).of_isUniversalArrowTo (adjL.isUniversalArrowTo_unit _) hc

end Triangulated

section Parts

variable {S T S₁ S₂ : Type*} [Category* S] [Category* T] [Category* S₁] [Category* S₂]
  [HasShift S ℤ] [HasShift T ℤ] [HasShift S₁ ℤ] [HasShift S₂ ℤ] [HasZeroObject T] [HasZeroObject S₁]
  [HasZeroObject S₂] [Preadditive S] [Preadditive T] [Preadditive S₁] [Preadditive S₂]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [∀ n : ℤ, (shiftFunctor S₁ n).Additive]
  [∀ n : ℤ, (shiftFunctor S₂ n).Additive] [Pretriangulated T] [Pretriangulated S₁]
  [Pretriangulated S₂] {P : S ⥤ T} [P.CommShift ℤ] [P.Additive] (i : T ⥤ S₁) [i.CommShift ℤ]
  [i.IsTriangulated] (j : T ⥤ S₂) [j.CommShift ℤ] [j.IsTriangulated]

/-- **The condition for a part of `P N`** that `i` sees, if `j` sees the rest, and if `P` followed
by either of them is fully faithful. -/
theorem isComplement_of_parts (hi : (P ⋙ i).FullyFaithful) (hj : (P ⋙ j).FullyFaithful)
    {A C : T} {N : S} {a : A ⟶ P.obj N} {b : P.obj N ⟶ C} {d : C ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a b d ∈ distTriang T) (hA : IsZero (j.obj A)) (hC : IsZero (i.obj C))
    (hA' : ∀ G : T, Function.Bijective fun f : A ⟶ G => i.map f)
    (hC' : ∀ F : T, Function.Bijective fun f : F ⟶ C => j.map f) :
    P.IsUniversalArrowTo a ∧ P.IsComplement a := by
  have ha : IsIso (i.map a) := (Triangle.isZero₃_iff_isIso₁ _ (i.map_distinguished _ hT)).1 hC
  have hb : IsIso (j.map b) := (Triangle.isZero₁_iff_isIso₂ _ (j.map_distinguished _ hT)).1 hA
  refine ⟨fun W => ?_, .of_distinguished hT fun W => ?_⟩
  · refine (Function.Bijective.of_comp_iff' (hA' (P.obj W)) _).1 ?_
    have h := ((asIso (i.map a)).symm.homFromEquiv (Z := i.obj (P.obj W))).bijective.comp
      (hi.homEquiv (X := N) (Y := W)).bijective
    refine (iff_of_eq (congrArg Function.Bijective (funext fun f => ?_))).1 h
    simp
  · refine (Function.Bijective.of_comp_iff' (hC' (P.obj W)) _).1 ?_
    have h := ((asIso (j.map b)).homToEquiv (Z := j.obj (P.obj W))).bijective.comp
      (hj.homEquiv (X := W) (Y := N)).bijective
    refine (iff_of_eq (congrArg Function.Bijective (funext fun f => ?_))).1 h
    simp

end Parts

end CategoryTheory.Functor
