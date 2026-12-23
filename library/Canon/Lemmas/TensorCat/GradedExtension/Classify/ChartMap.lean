/-
Charts carried along an equivalence of extensions.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Chart
import Canon.Lemmas.TensorCat.GradedExtension.Component

/-!
# Charts and equivalences

A monoidal functor between extensions that fixes `C` is a functor of bimodule categories.  It
carries a comparison to a comparison with the same associativity isomorphisms, so an equivalence
of extensions carries a chart over some data to a chart over the same data.

* `TensorCat.GradedExtension.inclBimod`: the functor as a functor of bimodule categories.
* `TensorCat.GradedExtension.Comparison.push`: the comparison carried along it.
* `TensorCat.GradedExtension.exists_chart_of_isEquivalent`: equivalent extensions have charts over
  the same data.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w t v' u'

namespace GradedExtension

open Functor.LaxMonoidal Functor.OplaxMonoidal

section Monoidal

variable {A B : Type*} [Category A] [MonoidalCategory A] [Category B] [MonoidalCategory B]
  (F : A ⥤ B) [F.Monoidal]

theorem map_associator_comp {a x b : A} {a' b' : B} (p : F.obj a ⟶ a') (r : F.obj b ⟶ b') :
    F.map (α_ a x b).hom ≫ (δ F a (x ⊗ b) ≫ p ▷ F.obj (x ⊗ b)) ≫
        a' ◁ (δ F x b ≫ F.obj x ◁ r) =
      (δ F (a ⊗ x) b ≫ F.obj (a ⊗ x) ◁ r) ≫ (δ F a x ≫ p ▷ F.obj x) ▷ b' ≫
        (α_ a' (F.obj x) b').hom := by
  simp only [Category.assoc]
  rw [← whisker_exchange, comp_whiskerRight_assoc, whisker_exchange_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, ← Functor.OplaxMonoidal.associativity_assoc]
  monoidal

theorem map_balancing {X P Q' Y β : A} {β' : B} (p : F.obj β ⟶ β') {Z : A} {f : Z ⟶ P}
    {i : P ⟶ X ⊗ Q'} {L : Q' ⟶ β ⊗ Y} {X₁ : A} {i' : Z ⟶ X₁ ⊗ Y} {R : X₁ ⟶ X ⊗ β}
    (h : f ≫ i ≫ X ◁ L = i' ≫ R ▷ Y ≫ (α_ X β Y).hom) :
    F.map f ≫ (F.map i ≫ δ F X Q') ≫ F.obj X ◁ (F.map L ≫ δ F β Y ≫ p ▷ F.obj Y) =
      (F.map i' ≫ δ F X₁ Y) ≫ (F.map R ≫ δ F X β ≫ F.obj X ◁ p) ▷ F.obj Y ≫
        (α_ (F.obj X) β' (F.obj Y)).hom := by
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    δ_natural_right_assoc, δ_natural_left_assoc, associator_naturality_middle]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, Functor.OplaxMonoidal.associativity_assoc]

theorem map_left {X Y β Q' : A} {β' : B} (p : F.obj β ⟶ β') {Z P X₁ : A} {f : Z ⟶ P}
    {L : P ⟶ β ⊗ Q'} {i : Q' ⟶ X ⊗ Y} {i' : Z ⟶ X₁ ⊗ Y} {L' : X₁ ⟶ β ⊗ X}
    (h : f ≫ L ≫ β ◁ i = i' ≫ L' ▷ Y ≫ (α_ β X Y).hom) :
    F.map f ≫ (F.map L ≫ δ F β Q' ≫ p ▷ F.obj Q') ≫ β' ◁ (F.map i ≫ δ F X Y) =
      (F.map i' ≫ δ F X₁ Y) ≫ (F.map L' ≫ δ F β X ≫ p ▷ F.obj X) ▷ F.obj Y ≫
        (α_ β' (F.obj X) (F.obj Y)).hom := by
  simp only [Category.assoc]
  rw [← whisker_exchange, MonoidalCategory.whiskerLeft_comp_assoc, δ_natural_right_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc,
    ← Functor.OplaxMonoidal.associativity_assoc, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc, δ_natural_left_assoc, associator_naturality_left]

theorem map_right {X Y β Q' : A} {β' : B} (p : F.obj β ⟶ β') {Z P Y₁ : A} {f : Z ⟶ P}
    {R : P ⟶ Q' ⊗ β} {i : Q' ⟶ X ⊗ Y} {i' : Z ⟶ X ⊗ Y₁} {R' : Y₁ ⟶ Y ⊗ β}
    (h : f ≫ R ≫ i ▷ β = i' ≫ X ◁ R' ≫ (α_ X Y β).inv) :
    F.map f ≫ (F.map R ≫ δ F Q' β ≫ F.obj Q' ◁ p) ≫ (F.map i ≫ δ F X Y) ▷ β' =
      (F.map i' ≫ δ F X Y₁) ≫ F.obj X ◁ (F.map R' ≫ δ F Y β ≫ F.obj Y ◁ p) ≫
        (α_ (F.obj X) (F.obj Y) β').inv := by
  simp only [Category.assoc]
  rw [whisker_exchange, comp_whiskerRight_assoc, δ_natural_left_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h, Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc,
    ← Functor.OplaxMonoidal.associativity_inv_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, δ_natural_right_assoc,
    associator_inv_naturality_right]

end Monoidal

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E E' : GradedExtension C G} (F : E.total.carrier ⥤ E'.total.carrier) [F.Monoidal]
  (hF : IsRightExactLinear k F) (α : E.incl ⋙ F ≅ E'.incl)

section Incl

/-- The isomorphism `F (ι c ⊗ x) ≅ ι' c ⊗ F x`. -/
def inclLeftIso (c : C.carrier) (x : E.total.carrier) :
    F.obj (E.incl.obj c ⊗ x) ≅ E'.incl.obj c ⊗ F.obj x :=
  (Functor.Monoidal.μIso F _ _).symm ≪≫ whiskerRightIso (α.app c) (F.obj x)

/-- The isomorphism `F (x ⊗ ι c) ≅ F x ⊗ ι' c`. -/
def inclRightIso (x : E.total.carrier) (c : C.carrier) :
    F.obj (x ⊗ E.incl.obj c) ≅ F.obj x ⊗ E'.incl.obj c :=
  (Functor.Monoidal.μIso F _ _).symm ≪≫ whiskerLeftIso (F.obj x) (α.app c)

theorem inclLeftIso_hom (c : C.carrier) (x : E.total.carrier) :
    (inclLeftIso F α c x).hom = δ F (E.incl.obj c) x ≫ α.hom.app c ▷ F.obj x :=
  rfl

theorem inclRightIso_hom (x : E.total.carrier) (c : C.carrier) :
    (inclRightIso F α x c).hom = δ F x (E.incl.obj c) ≫ F.obj x ◁ α.hom.app c :=
  rfl

variable [NatTrans.IsMonoidal α.hom]

theorem hom_app_comp_δ (c c' : C.carrier) :
    α.hom.app (c ⊗ c') ≫ δ E'.incl c c' =
      F.map (δ E.incl c c') ≫ δ F (E.incl.obj c) (E.incl.obj c') ≫
        (α.hom.app c ⊗ₘ α.hom.app c') := by
  rw [← cancel_epi (μ (E.incl ⋙ F) c c'), NatTrans.IsMonoidal.tensor_assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, Functor.LaxMonoidal.comp_μ, Category.assoc,
    ← Functor.map_comp_assoc, Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id,
    Category.id_comp, Functor.Monoidal.μ_δ_assoc]

theorem hom_app_comp_η :
    α.hom.app (𝟙_ C.carrier) ≫ η E'.incl = F.map (η E.incl) ≫ η F := by
  rw [← cancel_epi (ε (E.incl ⋙ F)), NatTrans.IsMonoidal.unit_assoc,
    Functor.Monoidal.ε_η, Functor.LaxMonoidal.comp_ε, Category.assoc,
    ← Functor.map_comp_assoc, Functor.Monoidal.ε_η, CategoryTheory.Functor.map_id,
    Category.id_comp, Functor.Monoidal.ε_η]

/-- The functor commutes with the left actions of `C`. -/
@[instance_reducible]
def inclLeftLinear :
    letI := E.leftAction; letI := E'.leftAction
    F.LeftLinear C.carrier :=
  letI := E.leftAction
  letI := E'.leftAction
  leftLinearOfLineator F (inclLeftIso F α)
    (fun {c c'} f m => by
      change F.map (E.incl.map f ▷ m) ≫ _ = _ ≫ E'.incl.map f ▷ F.obj m
      rw [inclLeftIso_hom, inclLeftIso_hom, ← δ_natural_left_assoc, Category.assoc,
        ← comp_whiskerRight, ← comp_whiskerRight]
      exact congrArg (δ F _ _ ≫ · ▷ _) (α.hom.naturality f))
    (fun c {m m'} f => by
      change F.map (E.incl.obj c ◁ f) ≫ _ = _ ≫ E'.incl.obj c ◁ F.map f
      rw [inclLeftIso_hom, inclLeftIso_hom, ← δ_natural_right_assoc, whisker_exchange,
        Category.assoc])
    (fun c c' m => by
      change _ ≫ δ E'.incl c c' ▷ F.obj m ≫ (α_ _ _ _).hom =
        F.map (δ E.incl c c' ▷ m ≫ (α_ _ _ _).hom) ≫
          (inclLeftIso F α c (E.incl.obj c' ⊗ m)).hom ≫
            E'.incl.obj c ◁ (inclLeftIso F α c' m).hom
      rw [inclLeftIso_hom, inclLeftIso_hom, inclLeftIso_hom, Category.assoc,
        ← comp_whiskerRight_assoc, hom_app_comp_δ, Functor.map_comp, comp_whiskerRight_assoc,
        comp_whiskerRight_assoc, δ_natural_left_assoc, Category.assoc, Category.assoc,
        MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc, associator_naturality_middle,
        associator_naturality_left_assoc, Functor.OplaxMonoidal.associativity_assoc,
        whiskerLeft_comp, ← whisker_exchange_assoc]
      rfl)
    (fun m => by
      change _ ≫ η E'.incl ▷ F.obj m ≫ (λ_ _).hom = F.map (η E.incl ▷ m ≫ (λ_ m).hom)
      rw [inclLeftIso_hom, Category.assoc, ← comp_whiskerRight_assoc, hom_app_comp_η,
        comp_whiskerRight_assoc, δ_natural_left_assoc,
        Functor.map_comp]
      simp)

/-- The functor commutes with the right actions of `C`. -/
@[instance_reducible]
def inclRightLinear :
    letI := E.rightAction; letI := E'.rightAction
    F.RightLinear C.carrier :=
  letI := E.rightAction
  letI := E'.rightAction
  rightLinearOfLineator F (inclRightIso F α)
    (fun m {c c'} f => by
      change F.map (m ◁ E.incl.map f) ≫ _ = _ ≫ F.obj m ◁ E'.incl.map f
      rw [inclRightIso_hom, inclRightIso_hom, ← δ_natural_right_assoc, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (δ F _ _ ≫ _ ◁ ·) (α.hom.naturality f))
    (fun {m m'} f c => by
      change F.map (f ▷ E.incl.obj c) ≫ _ = _ ≫ F.map f ▷ E'.incl.obj c
      rw [inclRightIso_hom, inclRightIso_hom, ← δ_natural_left_assoc, ← whisker_exchange,
        Category.assoc])
    (fun m c c' => by
      change _ ≫ F.obj m ◁ δ E'.incl c c' ≫ (α_ _ _ _).inv =
        F.map (m ◁ δ E.incl c c' ≫ (α_ _ _ _).inv) ≫
          (inclRightIso F α (m ⊗ E.incl.obj c) c').hom ≫
            (inclRightIso F α m c).hom ▷ E'.incl.obj c'
      rw [inclRightIso_hom, inclRightIso_hom, inclRightIso_hom, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hom_app_comp_δ, Functor.map_comp,
        MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
        δ_natural_right_assoc, Category.assoc, Category.assoc,
        MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_inv_naturality_right, associator_inv_naturality_middle_assoc,
        Functor.OplaxMonoidal.associativity_inv_assoc, comp_whiskerRight,
        ← whisker_exchange, ← whisker_exchange_assoc])
    (fun m => by
      change _ ≫ F.obj m ◁ η E'.incl ≫ (ρ_ _).hom = F.map (m ◁ η E.incl ≫ (ρ_ m).hom)
      rw [inclRightIso_hom, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        hom_app_comp_η, MonoidalCategory.whiskerLeft_comp_assoc, δ_natural_right_assoc,
        Functor.map_comp]
      simp)

/-- A monoidal functor that fixes `C`, as a functor of bimodule categories. -/
def inclBimod : E.toBimod ⟶ E'.toBimod where
  toFunctor := F
  leftLinear := inclLeftLinear F α
  rightLinear := inclRightLinear F α
  isRightExactLinear := hF
  middle c _ d := map_associator_comp F (α.hom.app c) (α.hom.app d)

end Incl

variable [NatTrans.IsMonoidal α.hom]

section Comparison

variable {M N Q : FinBimodCat k C C}

/-- The comparison carried along a monoidal functor that fixes `C`. -/
def Comparison.push {c : FinBimodCat.Composite M N Q} {a : M ⟶ E.toBimod} {b : N ⟶ E.toBimod}
    {q : Q ⟶ E.toBimod} (κ : Comparison c a b q) :
    Comparison c (a ≫ inclBimod F hF α) (b ≫ inclBimod F hF α) (q ≫ inclBimod F hF α) where
  iso u v := F.mapIso (κ.iso u v) ≪≫ (Functor.Monoidal.μIso F _ _).symm
  naturality_left {u u'} f v := by
    change F.map ((intoTotal q).map _) ≫ F.map (κ.iso u' v).hom ≫ δ F _ _ =
      (F.map (κ.iso u v).hom ≫ δ F _ _) ≫ F.map ((intoTotal a).map f) ▷ _
    rw [← Functor.map_comp_assoc, κ.naturality_left, Functor.map_comp_assoc, Category.assoc,
      δ_natural_left]
  naturality_right u {v v'} f := by
    change F.map ((intoTotal q).map _) ≫ F.map (κ.iso u v').hom ≫ δ F _ _ =
      (F.map (κ.iso u v).hom ≫ δ F _ _) ≫ _ ◁ F.map ((intoTotal b).map f)
    rw [← Functor.map_comp_assoc, κ.naturality_right, Functor.map_comp_assoc, Category.assoc,
      δ_natural_right]
  balancing u β v := map_balancing F (α.hom.app β) (κ.balancing u β v)
  left d u v := map_left F (α.hom.app d) (κ.left d u v)
  right u v d := map_right F (α.hom.app d) (κ.right u v d)

variable {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C}
  {cP : FinBimodCat.Composite M₁ M₂ M₁₂} {cX : FinBimodCat.Composite M₁₂ M₃ X}
  {cQ : FinBimodCat.Composite M₂ M₃ M₂₃} {cY : FinBimodCat.Composite M₁ M₂₃ X}
  {a₁ : M₁ ⟶ E.toBimod} {a₂ : M₂ ⟶ E.toBimod} {a₃ : M₃ ⟶ E.toBimod}
  {aP : M₁₂ ⟶ E.toBimod} {aQ : M₂₃ ⟶ E.toBimod} {q : X ⟶ E.toBimod}
  (kP : Comparison cP a₁ a₂ aP) (kX : Comparison cX aP a₃ q)
  (kQ : Comparison cQ a₂ a₃ aQ) (kY : Comparison cY a₁ aQ q)
  [(intoTotal q).Full] [(intoTotal q).Faithful]
  [(intoTotal (q ≫ inclBimod F hF α)).Full] [(intoTotal (q ≫ inclBimod F hF α)).Faithful]

/-- Comparisons carried along the functor give the same associativity isomorphism. -/
theorem Comparison.assocIso_push :
    Comparison.assocIso (kP.push F hF α) (kX.push F hF α) (kQ.push F hF α) (kY.push F hF α) =
      Comparison.assocIso kP kX kQ kY :=
  BimodClass.AssocIso.ext' fun u v x => by
    apply (intoTotal (q ≫ inclBimod F hF α)).map_injective
    let i := (kY.push F hF α).iso u _ ≪≫ whiskerLeftIso
      ((intoTotal (a₁ ≫ inclBimod F hF α)).obj u) ((kQ.push F hF α).iso v x)
    rw [← cancel_mono i.hom]
    refine (Comparison.map_assocMap _ _ _ _ u v x).trans ?_
    change (F.map (kX.iso _ x).hom ≫ δ F _ _) ≫
        (F.map (kP.iso u v).hom ≫ δ F _ _) ▷ F.obj ((intoTotal a₃).obj x) ≫ (α_ _ _ _).hom =
      F.map ((intoTotal q).map (Comparison.assocMap kP kX kQ kY u v x).hom) ≫
        (F.map (kY.iso u _).hom ≫ δ F _ _) ≫
          F.obj ((intoTotal a₁).obj u) ◁ (F.map (kQ.iso v x).hom ≫ δ F _ _)
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, δ_natural_right_assoc,
      δ_natural_left_assoc]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      Category.assoc, Comparison.map_assocMap, Functor.map_comp, Functor.map_comp, Category.assoc,
      Functor.map_comp, Category.assoc, Category.assoc, ← Functor.OplaxMonoidal.associativity]

end Comparison

omit [F.Monoidal] in
/-- A functor of extensions that maps components to components reflects them when it is
faithful. -/
theorem component_of_map_mem (hF : IsRightExactLinear k F) [F.Faithful]
    (hd : ∀ (g : G) (x : E.total.carrier), E.grading.component g x →
      E'.grading.component g (F.obj x))
    {g : G} {y : E.total.carrier} (hy : E'.grading.component g (F.obj y)) :
    E.grading.component g y := by
  classical
  obtain ⟨_, -, -⟩ := hF
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := E.grading.exists_decomposition y
  refine GradedFamily.of_iso _ E.grading.biproduct_mem e.symm
    (E.grading.biproduct_mem g b hb fun j => ?_)
  by_cases hj : d j = g
  · exact hj ▸ hY j
  · refine GradedFamily.of_isZero _ E.grading.biproduct_mem g
      ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
    have h0 : b.ι j ≫ e.inv = 0 := F.map_injective
      ((E'.grading.eq_zero_of_ne hj (hd _ _ (hY j)) hy _).trans (F.map_zero _ _).symm)
    have h2 : b.ι j = 0 := by rw [← cancel_mono e.inv, h0, Limits.zero_comp]
    rw [← Limits.bicone_ι_π_self b j, h2, Limits.zero_comp]

end GradedExtension

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E E' : GradedExtension C G} {J : Type u'} [Category.{v'} J] {deg : ∀ {a b : J}, (a ⟶ b) → G}
  {D : (brauerPicardClass k C).NerveData J}

/-- Equivalent extensions have charts over the same data. -/
theorem exists_chart_of_isEquivalent (h : E.IsEquivalent E') (K : E.Chart deg D) :
    Nonempty (E'.Chart deg D) := by
  obtain ⟨F, _, ⟨hadd, hlin, -, -, hcol⟩, _, hd, α, _⟩ := h
  have hF : IsRightExactLinear k F := ⟨hadd, hlin, hcol⟩
  let T := inclBimod F hF α
  have hfull : ∀ {a b : J} (f : a ⟶ b), (intoTotal (K.map f ≫ T)).Full := fun f => by
    change (intoTotal (K.map f) ⋙ F).Full
    infer_instance
  have hfaith : ∀ {a b : J} (f : a ⟶ b), (intoTotal (K.map f ≫ T)).Faithful := fun f => by
    change (intoTotal (K.map f) ⋙ F).Faithful
    infer_instance
  refine ⟨
    { map := fun f => K.map f ≫ T
      full := fun f => hfull f
      faithful := fun f => hfaith f
      essImage := fun f x => ?_
      cmp := fun p => (K.cmp p).push F hF α
      assoc_eq := fun {a b c d f g l fg gl m} p q p' q' => ?_ }⟩
  · constructor
    · intro hx
      have hy : E'.grading.component _ (F.obj (F.objPreimage x)) :=
        GradedFamily.of_iso _ E'.grading.biproduct_mem (F.objObjPreimageIso x).symm hx
      obtain ⟨u, ⟨e⟩⟩ := (K.essImage f _).1 (component_of_map_mem F hF hd hy)
      exact ⟨u, ⟨F.mapIso e ≪≫ F.objObjPreimageIso x⟩⟩
    · rintro ⟨u, ⟨e⟩⟩
      exact GradedFamily.of_iso _ E'.grading.biproduct_mem e
        (hd _ _ ((K.essImage f _).2 (Functor.obj_mem_essImage _ u)))
  · have := hfull m
    have := hfaith m
    exact (Comparison.assocIso_push F hF α _ _ _ _).trans (K.assoc_eq p q p' q')

end GradedExtension

end TensorCat

end
