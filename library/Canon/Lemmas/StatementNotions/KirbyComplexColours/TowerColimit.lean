/-
Sequences of bounded complexes with isomorphic formal colimits degree by degree.
-/
import Canon.Lemmas.FoamCategories.Indization.Extension
import Canon.Lemmas.FoamCategories.Indization.Preadditive
import Canon.Lemmas.StatementNotions.KirbyComplexColours.GradedMatrices
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Formal colimits of sequences of bounded complexes

A map between the degreewise formal colimits of two sequences of bounded complexes lifts, stage
by stage, to chain maps to later stages, and two lifts agree at a later stage.  So the formal
colimit in the homotopy category depends only on the degreewise one, naturally.

## Main results

* `FoamCat.KirbyComplexes.nonempty_iso_classColim`: isomorphic degreewise colimits give
  isomorphic colimits in the homotopy category.
-/

noncomputable section

universe u w

open CategoryTheory CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive

namespace FoamCat.KirbyComplexes

variable {V : Type u} [Category.{0} V] [Preadditive V]

local instance yonedaMatAdditive : (Ind.yoneda (C := Mat_ V)).Additive :=
  Indization.yoneda_additive

variable (V) in
/-- A bounded complex up to homotopy. -/
def strictClass : Strict V ⥤ BoundedHomotopyCategory (Mat_ V) where
  obj X := X
  map f := ObjectProperty.homMk
    ((HomotopyCategory.quotient (Mat_ V) (ComplexShape.up ℤ)).map f.hom)
  map_id X := ObjectProperty.hom_ext _
    ((HomotopyCategory.quotient (Mat_ V) (ComplexShape.up ℤ)).map_id (cx X))
  map_comp f g := ObjectProperty.hom_ext _
    ((HomotopyCategory.quotient (Mat_ V) (ComplexShape.up ℤ)).map_comp f.hom g.hom)

variable (V) in
/-- A bounded complex as a complex of ind-objects. -/
abbrev indComplex : Strict V ⥤ CochainComplex (Ind (Mat_ V)) ℤ :=
  inducedFunctor _ ⋙ (Ind.yoneda (C := Mat_ V)).mapHomologicalComplex (ComplexShape.up ℤ)

variable (V) in
/-- The degreewise formal colimit of a sequence. -/
abbrev towerColimit : (ℕ ⥤ Strict V) ⥤ CochainComplex (Ind (Mat_ V)) ℤ :=
  (Functor.whiskeringRight ℕ _ _).obj (indComplex V) ⋙ colim

variable (V) in
/-- The formal colimit of a sequence in the homotopy category. -/
abbrev classColim : (ℕ ⥤ Strict V) ⥤ Ind (BoundedHomotopyCategory (Mat_ V)) :=
  (Functor.whiskeringRight ℕ _ _).obj (strictClass V ⋙ Ind.yoneda) ⋙ colim

variable {P P' P'' : ℕ ⥤ Strict V}

/-- The stage inclusions. -/
abbrev stageι (P : ℕ ⥤ Strict V) (l : ℕ) :
    (indComplex V).obj (P.obj l) ⟶ (towerColimit V).obj P :=
  colimit.ι (P ⋙ indComplex V) l

/-- The stage inclusion in one degree. -/
abbrev stageιX (P : ℕ ⥤ Strict V) (l : ℕ) (n : ℤ) :
    Ind.yoneda.obj ((cx (P.obj l)).X n) ⟶ ((towerColimit V).obj P).X n :=
  (stageι P l).f n

/-- Stage inclusions in one degree commute with the transition maps. -/
theorem map_stageιX (P : ℕ ⥤ Strict V) {l m : ℕ} (h : l ⟶ m) (n : ℤ) :
    Ind.yoneda.map ((P.map h).hom.f n) ≫ stageιX P m n = stageιX P l n :=
  HomologicalComplex.congr_hom (colimit.w (P ⋙ indComplex V) h) n

/-- A degree of the degreewise colimit is the colimit of the degrees. -/
def isColimitStageιX (P : ℕ ⥤ Strict V) (n : ℤ) :
    IsColimit ((HomologicalComplex.eval (Ind (Mat_ V)) (ComplexShape.up ℤ) n).mapCocone
      (colimit.cocone (P ⋙ indComplex V))) :=
  isColimitOfPreserves _ (colimit.isColimit _)

/-- Maps to a stage that agree in the colimit agree at a later stage. -/
theorem exists_comp_map_eq {l : ℕ} {n : ℤ} {a : Mat_ V} (u v : a ⟶ (cx (P.obj l)).X n)
    (h : Ind.yoneda.map u ≫ stageιX P l n = Ind.yoneda.map v ≫ stageιX P l n) :
    ∃ (m : ℕ) (hm : l ≤ m),
      u ≫ (P.map (homOfLE hm)).hom.f n = v ≫ (P.map (homOfLE hm)).hom.f n := by
  obtain ⟨m, t, ht⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (coyoneda.obj (.op (Ind.yoneda.obj a))) (isColimitStageιX P n))
    (Ind.yoneda.map u : Ind.yoneda.obj a ⟶ Ind.yoneda.obj ((cx (P.obj l)).X n))
    (Ind.yoneda.map v)).1 h
  refine ⟨m, leOfHom t, Ind.yoneda.map_injective ?_⟩
  rw [Subsingleton.elim (homOfLE (leOfHom t)) t, Functor.map_comp, Functor.map_comp]
  exact ht

/-- A stage of a chain map between degreewise colimits: a chain map to a stage. -/
def IsLift (φ : (towerColimit V).obj P ⟶ (towerColimit V).obj P') (l m : ℕ)
    (g : P.obj l ⟶ P'.obj m) : Prop :=
  ∀ n, Ind.yoneda.map (g.hom.f n) ≫ stageιX P' m n = stageιX P l n ≫ φ.f n

/-- A lift may be moved to a later stage. -/
theorem IsLift.comp_map {φ : (towerColimit V).obj P ⟶ (towerColimit V).obj P'} {l m m' : ℕ}
    {g : P.obj l ⟶ P'.obj m} (hg : IsLift φ l m g) (h : m ⟶ m') :
    IsLift φ l m' (g ≫ P'.map h) := by
  intro n
  show Ind.yoneda.map (g.hom.f n ≫ (P'.map h).hom.f n) ≫ _ = _
  rw [Functor.map_comp, Category.assoc, map_stageιX, hg n]

/-- Transition maps of the first sequence keep lifts. -/
theorem IsLift.map_comp {φ : (towerColimit V).obj P ⟶ (towerColimit V).obj P'} {l l' m : ℕ}
    {g : P.obj l' ⟶ P'.obj m} (hg : IsLift φ l' m g) (h : l ⟶ l') :
    IsLift φ l m (P.map h ≫ g) := by
  intro n
  show Ind.yoneda.map ((P.map h).hom.f n ≫ g.hom.f n) ≫ _ = _
  rw [Functor.map_comp, Category.assoc, hg n, ← Category.assoc, map_stageιX]

/-- Chain maps between degreewise colimits lift. -/
theorem exists_isLift (φ : (towerColimit V).obj P ⟶ (towerColimit V).obj P') (l : ℕ) :
    ∃ (m : ℕ) (g : P.obj l ⟶ P'.obj m), IsLift φ l m g := by
  classical
  let s := (finite_support (P.obj l)).toFinset
  have hs : ∀ n ∉ s, IsZero ((cx (P.obj l)).X n) := fun n hn =>
    not_not.1 fun h => hn ((finite_support (P.obj l)).mem_toFinset.2 h)
  have comp : ∀ n, ∃ (m : ℕ) (g : (cx (P.obj l)).X n ⟶ (cx (P'.obj m)).X n),
      Ind.yoneda.map g ≫ stageιX P' m n = stageιX P l n ≫ φ.f n := fun n => by
    obtain ⟨m, g, hg⟩ := Indization.exists_hom_stage (isColimitStageιX P' n)
      (stageιX P l n ≫ φ.f n)
    exact ⟨m, Ind.yoneda.preimage g,
      (congrArg (· ≫ stageιX P' m n) (Functor.map_preimage _ _)).trans hg⟩
  choose k g hg using comp
  let M := s.sup k
  let g₁ (n : ℤ) : (cx (P.obj l)).X n ⟶ (cx (P'.obj M)).X n :=
    if h : n ∈ s then g n ≫ (P'.map (homOfLE (Finset.le_sup (f := k) h))).hom.f n else 0
  have hg₁ : ∀ n, Ind.yoneda.map (g₁ n) ≫ stageιX P' M n = stageιX P l n ≫ φ.f n := by
    intro n
    by_cases h : n ∈ s
    · rw [show g₁ n = _ from dif_pos h, Functor.map_comp, Category.assoc, map_stageιX, hg]
    · exact (Functor.map_isZero (Ind.yoneda (C := Mat_ V)) (hs n h)).eq_of_src _ _
  have sq : ∀ n, Ind.yoneda.map (g₁ n ≫ (cx (P'.obj M)).d n (n + 1)) ≫ stageιX P' M (n + 1) =
      Ind.yoneda.map ((cx (P.obj l)).d n (n + 1) ≫ g₁ (n + 1)) ≫ stageιX P' M (n + 1) := by
    intro n
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hg₁]
    have h₁ : Ind.yoneda.map ((cx (P'.obj M)).d n (n + 1)) ≫ stageιX P' M (n + 1) =
        stageιX P' M n ≫ ((towerColimit V).obj P').d n (n + 1) :=
      ((stageι P' M).comm n (n + 1)).symm
    have h₂ : stageιX P l n ≫ ((towerColimit V).obj P).d n (n + 1) =
        Ind.yoneda.map ((cx (P.obj l)).d n (n + 1)) ≫ stageιX P l (n + 1) :=
      (stageι P l).comm n (n + 1)
    rw [h₁, ← Category.assoc, hg₁, Category.assoc, φ.comm, ← Category.assoc, h₂, Category.assoc]
  choose k' hk' heq using fun n => exists_comp_map_eq _ _ (sq n)
  let m := M ⊔ s.sup k'
  let t : P'.obj M ⟶ P'.obj m := P'.map (homOfLE le_sup_left)
  refine ⟨m, InducedCategory.homMk { f := fun n => g₁ n ≫ t.hom.f n, comm' := ?_ }, fun n => ?_⟩
  · intro n n' h
    obtain rfl : n + 1 = n' := h
    by_cases hn : n ∈ s
    · rw [Category.assoc, t.hom.comm, ← Category.assoc, ← Category.assoc]
      have ht : t = P'.map (homOfLE (hk' n)) ≫
          P'.map (homOfLE ((Finset.le_sup (f := k') hn).trans le_sup_right)) :=
        (congrArg P'.map (Subsingleton.elim _ _)).trans (P'.map_comp _ _)
      rw [ht]
      show (_ ≫ _ ≫ _) = _ ≫ _ ≫ _
      rw [← Category.assoc, heq n, Category.assoc]
    · exact (hs n hn).eq_of_src _ _
  · show Ind.yoneda.map (g₁ n ≫ t.hom.f n) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, map_stageιX, hg₁]

/-- Two lifts agree at a later stage. -/
theorem IsLift.exists_eq {φ : (towerColimit V).obj P ⟶ (towerColimit V).obj P'} {l m : ℕ}
    {g g' : P.obj l ⟶ P'.obj m} (hg : IsLift φ l m g) (hg' : IsLift φ l m g') :
    ∃ (m' : ℕ) (h : m ⟶ m'), g ≫ P'.map h = g' ≫ P'.map h := by
  classical
  let s := (finite_support (P.obj l)).toFinset
  choose k hk heq using fun n => exists_comp_map_eq _ _ ((hg n).trans (hg' n).symm)
  refine ⟨m ⊔ s.sup k, homOfLE le_sup_left,
    InducedCategory.hom_ext (HomologicalComplex.hom_ext _ _ fun n => ?_)⟩
  by_cases hn : n ∈ s
  · have ht : P'.map (homOfLE (le_sup_left : m ≤ m ⊔ s.sup k)) = P'.map (homOfLE (hk n)) ≫
        P'.map (homOfLE ((Finset.le_sup (f := k) hn).trans le_sup_right)) :=
      (congrArg P'.map (Subsingleton.elim _ _)).trans (P'.map_comp _ _)
    rw [ht]
    show g.hom.f n ≫ _ ≫ _ = g'.hom.f n ≫ _ ≫ _
    rw [← Category.assoc, heq n, Category.assoc]
  · exact (not_not.1 fun h => hn ((finite_support (P.obj l)).mem_toFinset.2 h) :
      IsZero ((cx (P.obj l)).X n)).eq_of_src _ _

/-- The stage inclusions into the colimit in the homotopy category. -/
abbrev classι (P : ℕ ⥤ Strict V) (l : ℕ) :
    Ind.yoneda.obj ((strictClass V).obj (P.obj l)) ⟶ (classColim V).obj P :=
  colimit.ι (P ⋙ strictClass V ⋙ Ind.yoneda) l

/-- A chain map to a stage as a map to the colimit in the homotopy category. -/
abbrev liftClass {l m : ℕ} (g : P.obj l ⟶ P'.obj m) :
    Ind.yoneda.obj ((strictClass V).obj (P.obj l)) ⟶ (classColim V).obj P' :=
  Ind.yoneda.map ((strictClass V).map g) ≫ classι P' m

/-- A lift moved to a later stage gives the same map. -/
theorem liftClass_comp_map {l m m' : ℕ} (g : P.obj l ⟶ P'.obj m) (h : m ⟶ m') :
    liftClass (g ≫ P'.map h) = liftClass g := by
  show Ind.yoneda.map ((strictClass V).map (g ≫ P'.map h)) ≫ _ = _
  rw [Functor.map_comp, Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (colimit.w (P' ⋙ strictClass V ⋙ Ind.yoneda) h)

/-- All lifts give the same map. -/
theorem IsLift.liftClass_eq {φ : (towerColimit V).obj P ⟶ (towerColimit V).obj P'} {l m m' : ℕ}
    {g : P.obj l ⟶ P'.obj m} {g' : P.obj l ⟶ P'.obj m'} (hg : IsLift φ l m g)
    (hg' : IsLift φ l m' g') : liftClass g = liftClass g' := by
  obtain ⟨M, h, he⟩ := (hg.comp_map (homOfLE (le_max_left m m'))).exists_eq
    (hg'.comp_map (homOfLE (le_max_right m m')))
  rw [← liftClass_comp_map g (homOfLE (le_max_left m m')), ← liftClass_comp_map _ h, he,
    liftClass_comp_map, liftClass_comp_map]

/-- The map of colimits in the homotopy category of a map of degreewise colimits. -/
def classDesc (φ : (towerColimit V).obj P ⟶ (towerColimit V).obj P') :
    (classColim V).obj P ⟶ (classColim V).obj P' :=
  colimit.desc (P ⋙ strictClass V ⋙ Ind.yoneda)
    { pt := (classColim V).obj P'
      ι :=
        { app := fun l => liftClass (exists_isLift φ l).choose_spec.choose
          naturality := fun l l' h => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine Eq.trans ?_
              (((exists_isLift φ l').choose_spec.choose_spec.map_comp h).liftClass_eq
                (exists_isLift φ l).choose_spec.choose_spec)
            show _ = Ind.yoneda.map ((strictClass V).map (P.map h ≫ _)) ≫ _
            rw [Functor.map_comp, Functor.map_comp, Category.assoc]
            rfl } }

/-- It is given by any lift. -/
theorem classι_classDesc {φ : (towerColimit V).obj P ⟶ (towerColimit V).obj P'} {l m : ℕ}
    {g : P.obj l ⟶ P'.obj m} (hg : IsLift φ l m g) :
    classι P l ≫ classDesc φ = liftClass g :=
  (colimit.ι_desc _ _).trans ((exists_isLift φ l).choose_spec.choose_spec.liftClass_eq hg)

/-- It is functorial. -/
theorem classDesc_comp (φ : (towerColimit V).obj P ⟶ (towerColimit V).obj P')
    (ψ : (towerColimit V).obj P' ⟶ (towerColimit V).obj P'') :
    classDesc (φ ≫ ψ) = classDesc φ ≫ classDesc ψ := by
  refine colimit.hom_ext fun l => ?_
  obtain ⟨m, g, hg⟩ := exists_isLift φ l
  obtain ⟨p, g', hg'⟩ := exists_isLift ψ m
  have h : IsLift (φ ≫ ψ) l p (g ≫ g') := fun n => by
    show Ind.yoneda.map (g.hom.f n ≫ g'.hom.f n) ≫ _ = stageιX P l n ≫ φ.f n ≫ ψ.f n
    rw [Functor.map_comp, Category.assoc, hg' n, ← Category.assoc, hg n, Category.assoc]
  refine (classι_classDesc h).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine Eq.trans ?_ (congrArg (· ≫ classDesc ψ) (classι_classDesc hg)).symm
  show _ = (_ ≫ classι P' m) ≫ classDesc ψ
  rw [Category.assoc, classι_classDesc hg']
  show Ind.yoneda.map ((strictClass V).map (g ≫ g')) ≫ _ = _
  rw [Functor.map_comp, Functor.map_comp, Category.assoc]

/-- On maps of sequences it is the map of colimits. -/
theorem classDesc_map (α : P ⟶ P') :
    classDesc ((towerColimit V).map α) = (classColim V).map α := by
  refine colimit.hom_ext fun l => ?_
  have h : IsLift ((towerColimit V).map α) l l (α.app l) := fun n =>
    (HomologicalComplex.congr_hom
      (ι_colimMap (Functor.whiskerRight α (indComplex V)) l) n).symm
  exact (classι_classDesc h).trans
    (ι_colimMap (Functor.whiskerRight α (strictClass V ⋙ Ind.yoneda)) l).symm

/-- **Naturally isomorphic degreewise colimits give naturally isomorphic colimits in the
homotopy category.** -/
theorem nonempty_iso_classColim {𝒳 : Type*} [Category 𝒳] {F F' : 𝒳 ⥤ (ℕ ⥤ Strict V)}
    (β : F ⋙ towerColimit V ≅ F' ⋙ towerColimit V) :
    Nonempty (F ⋙ classColim V ≅ F' ⋙ classColim V) := by
  have hid : ∀ P : ℕ ⥤ Strict V, classDesc (𝟙 ((towerColimit V).obj P)) = 𝟙 _ := fun P => by
    rw [← (towerColimit V).map_id, classDesc_map]
    exact (classColim V).map_id P
  refine ⟨NatIso.ofComponents (fun x =>
    { hom := classDesc (β.hom.app x)
      inv := classDesc (β.inv.app x)
      hom_inv_id := by
        rw [← classDesc_comp, β.hom_inv_id_app]
        exact hid _
      inv_hom_id := by
        rw [← classDesc_comp, β.inv_hom_id_app]
        exact hid _ }) fun {x y} f => ?_⟩
  show (classColim V).map (F.map f) ≫ classDesc (β.hom.app y) =
    classDesc (β.hom.app x) ≫ (classColim V).map (F'.map f)
  rw [← classDesc_map, ← classDesc_map, ← classDesc_comp, ← classDesc_comp]
  exact congrArg classDesc (β.hom.naturality f)

end FoamCat.KirbyComplexes

end
