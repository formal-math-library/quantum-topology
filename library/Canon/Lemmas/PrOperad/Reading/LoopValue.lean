/-
The value of a loop that becomes contractible between two morphisms.
-/
import Canon.Lemmas.PrOperad.Reading.Laws

/-!
# The value of a whiskered loop

* `cellApp_map_eq_id_of_contractible`: if a map on an operadic nerve sends a loop at a morphism to
  an automorphism and the loop becomes contractible between two further morphisms, then so does
  the automorphism become trivial between their values.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

universe w

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {k : Type w} [CommRing k]

/-- In data on the whole nerve, the cell of a loop that becomes contractible between two
morphisms becomes trivial between their readings. -/
theorem cellApp_map_readPath_of_contractible {C' : Type (w + 2)} [Category.{w + 1} C']
    [∀ X Y : C', TopologicalSpace (X ⟶ Y)] {P : NervePart U hC C'}
    (D : CellMap k (P.sub : SSet.{w + 2})) {X Y Z T : {X : C' // P.mem X}} {f : X.1 ⟶ Y.1}
    {l : Y.1 ⟶ Z.1} {g : Z.1 ⟶ T.1} (γ : Path l l)
    (hnull : (pathPostcomp P.continuous_comp (pathPrecomp P.continuous_comp f γ (h := f ≫ l)
        (h' := f ≫ l) rfl rfl) g (h := (f ≫ l) ≫ g) (h' := (f ≫ l) ≫ g) rfl rfl).Homotopic
      (Path.refl _))
    (x : (readObj D X).total) :
    (Hom.functor (readHom D g)).map
      (cellApp (readPath D γ) ((Hom.functor (readHom D f)).obj x)) = 𝟙 _ := by
  have e₁ := readComp_natural_right D f γ (h := f ≫ l) (h' := f ≫ l) rfl rfl
  have e₂ := readComp_natural_left D (pathPrecomp P.continuous_comp f γ (h := f ≫ l)
    (h' := f ≫ l) rfl rfl) g (h := (f ≫ l) ≫ g) (h' := (f ≫ l) ≫ g) rfl rfl
  rw [readPath_congr D hnull, readPath_refl, Category.id_comp] at e₂
  have e₃ : whiskerRight (readPath D (pathPrecomp P.continuous_comp f γ (h := f ≫ l)
      (h' := f ≫ l) rfl rfl)) (readHom D g) = 𝟙 _ :=
    (cancel_epi (readComp D (f ≫ l) g ((f ≫ l) ≫ g) rfl)).1
      ((Category.comp_id _).trans e₂).symm
  have a₁ := congrArg (fun z => (Hom.functor (readHom D g)).map (cellApp z x)) e₁
  have a₃ := congrArg (fun z => cellApp z x) e₃
  simp only [cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_id,
    Functor.map_comp] at a₁ a₃
  erw [a₃, Category.id_comp] at a₁
  have hiso : IsIso (cellApp (readComp D f l (f ≫ l) rfl) x) := inferInstanceAs (IsIso
    ((readComp D f l (f ≫ l) rfl).1.hom.app x))
  exact (cancel_epi ((Hom.functor (readHom D g)).map (cellApp (readComp D f l (f ≫ l) rfl) x))).1
    ((((Hom.functor (readHom D g)).map_comp _ _).symm.trans a₁.symm).trans
      (Category.comp_id _).symm)

/-- The same for morphisms that are the readings. -/
theorem cellApp_map_eq_id_of_readings {C' : Type (w + 2)} [Category.{w + 1} C']
    [∀ X Y : C', TopologicalSpace (X ⟶ Y)] {P : NervePart U hC C'}
    (D : CellMap k (P.sub : SSet.{w + 2})) {X Y Z T : {X : C' // P.mem X}} {f : X.1 ⟶ Y.1}
    {l : Y.1 ⟶ Z.1} {g : Z.1 ⟶ T.1} (γ : Path l l) {A B B' E : PrOp.Fam.{w} k} {f' : A ⟶ B}
    {l' : B ⟶ B'} {g' : B' ⟶ E} {q : l' ⟶ l'}
    (hf : (⟨_, _, readHom D f⟩ : Arr k) = ⟨A, B, f'⟩)
    (hg : (⟨_, _, readHom D g⟩ : Arr k) = ⟨B', E, g'⟩)
    (hT : D.tri (partTriangle l (𝟙 Z.1) (γ.cast rfl (Category.comp_id _))) =
      ⟨B, B', B', l', 𝟙 B', l', q⟩)
    (hnull : (pathPostcomp P.continuous_comp (pathPrecomp P.continuous_comp f γ (h := f ≫ l)
        (h' := f ≫ l) rfl rfl) g (h := (f ≫ l) ≫ g) (h' := (f ≫ l) ≫ g) rfl rfl).Homotopic
      (Path.refl _))
    (x : A.total) :
    (Hom.functor g').map (cellApp q ((Hom.functor f').obj x)) = 𝟙 _ := by
  obtain ⟨eY, eZ, -, hl, -, -, hq'⟩ := Tri.mk.inj hT
  subst eY eZ
  obtain rfl := eq_of_heq hl
  obtain ⟨eX, -, hf'⟩ := Arr.mk.inj hf
  subst eX
  obtain rfl := eq_of_heq hf'
  obtain ⟨-, eT, hg'⟩ := Arr.mk.inj hg
  subst eT
  obtain rfl := eq_of_heq hg'
  have hγ : readPath D γ = q := by
    refine eq_of_heq (HEq.trans ?_ hq')
    change HEq _ (readCell D _ _ _)
    rw [readCell_eq D (Category.comp_id _) _ γ (Path.Homotopic.refl _), readComp_id_right]
    exact (heq_comp_eqToHom_iff _ _ _).2 HEq.rfl
  rw [← hγ]
  exact cellApp_map_readPath_of_contractible D γ hnull x

/-- A loop that a map on an operadic nerve sends to an automorphism and that becomes contractible
between two morphisms gives an automorphism that is trivial between their values. -/
theorem cellApp_map_eq_id_of_contractible {𝔽 : OperadicNerve U hC ⟶ PrOp.{w} k}
    {X Y Z T : OperadicNerve.Fam U hC} {f : X ⟶ Y} {l : Y ⟶ Z} {g : Z ⟶ T} (γ : Path l l)
    {A B B' E : PrOp.Fam.{w} k} {f' : A ⟶ B} {l' : B ⟶ B'} {g' : B' ⟶ E} {q : l' ⟶ l'}
    (hf : 𝔽.app _ (OperadicNerve.edge f) = PrOp.edge f')
    (hg : 𝔽.app _ (OperadicNerve.edge g) = PrOp.edge g')
    (hq : 𝔽.app _ (OperadicNerve.homotopy γ) = PrOp.homotopy q)
    (hnull : (pathPostcomp OperadicNerve.Fam.continuous_comp_hom
        (pathPrecomp OperadicNerve.Fam.continuous_comp_hom f γ (h := f ≫ l) (h' := f ≫ l) rfl rfl)
        g (h := (f ≫ l) ≫ g) (h' := (f ≫ l) ≫ g) rfl rfl).Homotopic (Path.refl _))
    (x : A.total) :
    (Hom.functor g').map (cellApp q ((Hom.functor f').obj x)) = 𝟙 _ := by
  refine cellApp_map_eq_id_of_readings (P := fullPart fun _ => True)
    (CellMap.ofHom ((fullPart (U := U) (hC := hC) fun _ => True).sub.ι ≫ 𝔽)) (X := ⟨X, trivial⟩)
    (Y := ⟨Y, trivial⟩) (Z := ⟨Z, trivial⟩) (T := ⟨T, trivial⟩) γ
    (CellMap.arr_eq_of_app_edge _ _ f' hf) (CellMap.arr_eq_of_app_edge _ _ g' hg)
    (CellMap.tri_eq_of_app_triangle _ _ l' (𝟙 B') q (Eq.trans ?_ hq)) hnull x
  exact congrArg (fun z => 𝔽.app (op ⦋2⦌) z)
    (congrArg (OperadicNerve.triangle l (𝟙 Z)) (Path.ext (funext fun _ => rfl)))

end FactorizationHomology.Bridge

end
