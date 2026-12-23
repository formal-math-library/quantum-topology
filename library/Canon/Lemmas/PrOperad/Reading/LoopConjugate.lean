/-
The value of a whiskered loop that is a loop elsewhere carried along a path.
-/
import Canon.Lemmas.PrOperad.Reading.LoopValue

/-!
# The value of a loop carried along a path

* `exists_cellApp_map_eq_conj`: if a map on an operadic nerve sends two loops to automorphisms and
  the first, between two further morphisms, becomes a double reverse of the second carried along a
  path, then so are the values related.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

universe w

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {k : Type w} [CommRing k] {C' : Type (w + 2)} [Category.{w + 1} C']
  [∀ X Y : C', TopologicalSpace (X ⟶ Y)] {P : NervePart U hC C'}
  (D : CellMap k (P.sub : SSet.{w + 2})) {X Y Z T : {X : C' // P.mem X}}

/-- A reversed path is read as the inverse isomorphism. -/
theorem readPath_symm {f g : X.1 ⟶ Y.1} (σ : Path f g) :
    readPath D σ.symm = Groupoid.inv (readPath D σ) := by
  have h : readPath D σ ≫ readPath D σ.symm = 𝟙 _ :=
    ((readPath_trans D σ σ.symm).symm.trans (readPath_congr D (Path.Homotopic.trans_symm σ))).trans
      (readPath_refl D f)
  calc readPath D σ.symm
      = (Groupoid.inv (readPath D σ) ≫ readPath D σ) ≫ readPath D σ.symm := by
        rw [Groupoid.inv_comp, Category.id_comp]
    _ = _ := by rw [Category.assoc, h, Category.comp_id]

/-- The loop of a morphism is read as the automorphism of its triangle. -/
theorem readPath_eq_of_tri {l : Y.1 ⟶ Z.1} (γ : Path l l) {B B' : PrOp.Fam.{w} k} {l' : B ⟶ B'}
    {q : l' ⟶ l'} (hT : D.tri (partTriangle l (𝟙 Z.1) (γ.cast rfl (Category.comp_id _))) =
      ⟨B, B', B', l', 𝟙 B', l', q⟩) :
    (⟨_, _, readHom D l⟩ : Arr k) = ⟨B, B', l'⟩ ∧ HEq (readPath D γ) q := by
  obtain ⟨eY, eZ, -, hl, -, -, hq'⟩ := Tri.mk.inj hT
  subst eY eZ
  obtain rfl := eq_of_heq hl
  refine ⟨rfl, HEq.trans ?_ hq'⟩
  change HEq _ (readCell D _ _ _)
  rw [readCell_eq D (Category.comp_id _) _ γ (Path.Homotopic.refl _), readComp_id_right]
  exact (heq_comp_eqToHom_iff _ _ _).2 HEq.rfl

/-- In data on the whole nerve, a loop that is between two morphisms the double reverse of another
carried along a path has as cell there the double inverse of the other's cell, conjugated. -/
theorem exists_cellApp_map_readPath_eq_conj {f : X.1 ⟶ Y.1} {l : Y.1 ⟶ Z.1} {g : Z.1 ⟶ T.1}
    {h : X.1 ⟶ T.1} (γ : Path l l) (δ : Path h h) (α : Path ((f ≫ l) ≫ g) h)
    (hhom : (pathPostcomp P.continuous_comp (pathPrecomp P.continuous_comp f γ (h := f ≫ l)
        (h' := f ≫ l) rfl rfl) g (h := (f ≫ l) ≫ g) (h' := (f ≫ l) ≫ g) rfl rfl).Homotopic
      ((α.trans (δ.symm.trans δ.symm)).trans α.symm))
    (x : (readObj D X).total) :
    ∃ v : (Hom.functor (readHom D h)).obj x ≅
        (Hom.functor (readHom D g)).obj
          ((Hom.functor (readHom D l)).obj ((Hom.functor (readHom D f)).obj x)),
      v.hom ≫ (Hom.functor (readHom D g)).map
          (cellApp (readPath D γ) ((Hom.functor (readHom D f)).obj x)) =
        cellApp (Groupoid.inv (readPath D δ) ≫ Groupoid.inv (readPath D δ)) x ≫ v.hom := by
  set Δ := Groupoid.inv (readPath D δ) ≫ Groupoid.inv (readPath D δ)
  have e₁ := readComp_natural_right D f γ (h := f ≫ l) (h' := f ≫ l) rfl rfl
  have e₂ := readComp_natural_left D (pathPrecomp P.continuous_comp f γ (h := f ≫ l)
    (h' := f ≫ l) rfl rfl) g (h := (f ≫ l) ≫ g) (h' := (f ≫ l) ≫ g) rfl rfl
  rw [readPath_congr D hhom, readPath_trans, readPath_trans, readPath_trans, readPath_symm,
    readPath_symm] at e₂
  set A := readPath D α
  have e₃ : (Groupoid.inv A ≫ readComp D (f ≫ l) g ((f ≫ l) ≫ g) rfl) ≫
      whiskerRight (readPath D (pathPrecomp P.continuous_comp f γ (h := f ≫ l) (h' := f ≫ l)
        rfl rfl)) (readHom D g) =
      Δ ≫ Groupoid.inv A ≫ readComp D (f ≫ l) g ((f ≫ l) ≫ g) rfl := by
    rw [Category.assoc, ← e₂]
    simp only [Category.assoc, Δ]
    rw [← Category.assoc (Groupoid.inv A) A, Groupoid.inv_comp, Category.id_comp]
  have a₁ := congrArg (fun z => cellApp z x) e₁
  have a₃ := congrArg (fun z => cellApp z x) e₃
  simp only [cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight] at a₁ a₃
  have hE : IsIso (cellApp (readComp D (f ≫ l) g ((f ≫ l) ≫ g) rfl) x) := inferInstanceAs (IsIso
    ((readComp D (f ≫ l) g ((f ≫ l) ≫ g) rfl).1.hom.app x))
  have hA : IsIso (cellApp (Groupoid.inv A) x) := inferInstanceAs (IsIso
    ((Groupoid.inv A).1.hom.app x))
  have hC' : IsIso (cellApp (readComp D f l (f ≫ l) rfl) x) := inferInstanceAs (IsIso
    ((readComp D f l (f ≫ l) rfl).1.hom.app x))
  set G := Hom.functor (readHom D g)
  set p₁ := cellApp (readComp D f l (f ≫ l) rfl) x
  set p₂ := cellApp (readComp D (f ≫ l) g ((f ≫ l) ≫ g) rfl) x
  set u := cellApp (Groupoid.inv A) x
  have m₁ := (G.map_comp _ _).symm.trans ((congrArg G.map a₁).trans (G.map_comp _ _))
  refine ⟨@asIso _ _ _ _ u hA ≪≫ @asIso _ _ _ _ p₂ hE ≪≫ G.mapIso (@asIso _ _ _ _ p₁ hC'), ?_⟩
  change (u ≫ p₂ ≫ G.map p₁) ≫ _ = cellApp Δ x ≫ u ≫ p₂ ≫ G.map p₁
  exact ((Category.assoc _ _ _).trans (congrArg (u ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (p₂ ≫ ·) m₁.symm).trans (Category.assoc _ _ _).symm)))).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G.map p₁)
        ((Category.assoc _ _ _).symm.trans a₃))).trans
          ((Category.assoc _ _ _).trans (congrArg (cellApp Δ x ≫ ·) (Category.assoc _ _ _))))

/-- The same for morphisms that are the readings. -/
theorem exists_cellApp_map_eq_conj_of_readings {f : X.1 ⟶ Y.1} {l : Y.1 ⟶ Z.1} {g : Z.1 ⟶ T.1}
    {h : X.1 ⟶ T.1} (γ : Path l l) (δ : Path h h) (α : Path ((f ≫ l) ≫ g) h)
    (hhom : (pathPostcomp P.continuous_comp (pathPrecomp P.continuous_comp f γ (h := f ≫ l)
        (h' := f ≫ l) rfl rfl) g (h := (f ≫ l) ≫ g) (h' := (f ≫ l) ≫ g) rfl rfl).Homotopic
      ((α.trans (δ.symm.trans δ.symm)).trans α.symm))
    {A B B' E : PrOp.Fam.{w} k} {f' : A ⟶ B} {l' : B ⟶ B'} {g' : B' ⟶ E} {q : l' ⟶ l'}
    {h' : A ⟶ E} {r : h' ⟶ h'}
    (hf : (⟨_, _, readHom D f⟩ : Arr k) = ⟨A, B, f'⟩)
    (hg : (⟨_, _, readHom D g⟩ : Arr k) = ⟨B', E, g'⟩)
    (hγ : D.tri (partTriangle l (𝟙 Z.1) (γ.cast rfl (Category.comp_id _))) =
      ⟨B, B', B', l', 𝟙 B', l', q⟩)
    (hδ : D.tri (partTriangle h (𝟙 T.1) (δ.cast rfl (Category.comp_id _))) =
      ⟨A, E, E, h', 𝟙 E, h', r⟩)
    (x : A.total) :
    ∃ v : (Hom.functor h').obj x ≅
        (Hom.functor g').obj ((Hom.functor l').obj ((Hom.functor f').obj x)),
      v.hom ≫ (Hom.functor g').map (cellApp q ((Hom.functor f').obj x)) =
        cellApp (Groupoid.inv r ≫ Groupoid.inv r) x ≫ v.hom := by
  obtain ⟨hl, hq⟩ := readPath_eq_of_tri D γ hγ
  obtain ⟨hh, hr⟩ := readPath_eq_of_tri D δ hδ
  obtain ⟨eY, eZ, hl'⟩ := Arr.mk.inj hl
  subst eY eZ
  obtain rfl := eq_of_heq hl'
  obtain ⟨eX, -, hf'⟩ := Arr.mk.inj hf
  subst eX
  obtain rfl := eq_of_heq hf'
  obtain ⟨-, eT, hg'⟩ := Arr.mk.inj hg
  subst eT
  obtain rfl := eq_of_heq hg'
  obtain ⟨-, -, hh'⟩ := Arr.mk.inj hh
  obtain rfl := eq_of_heq hh'
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hr
  exact exists_cellApp_map_readPath_eq_conj D γ δ α hhom x

/-- A loop that a map on an operadic nerve sends to an automorphism and that is between two
morphisms the double reverse of a second loop carried along a path gives there the double inverse
of the automorphism of the second, conjugated. -/
theorem exists_cellApp_map_eq_conj {𝔽 : OperadicNerve U hC ⟶ PrOp.{w} k}
    {X Y Z T : OperadicNerve.Fam U hC} {f : X ⟶ Y} {l : Y ⟶ Z} {g : Z ⟶ T} {h : X ⟶ T}
    (γ : Path l l) (δ : Path h h) (α : Path ((f ≫ l) ≫ g) h)
    {A B B' E : PrOp.Fam.{w} k} {f' : A ⟶ B} {l' : B ⟶ B'} {g' : B' ⟶ E} {q : l' ⟶ l'}
    {h' : A ⟶ E} {r : h' ⟶ h'}
    (hf : 𝔽.app _ (OperadicNerve.edge f) = PrOp.edge f')
    (hg : 𝔽.app _ (OperadicNerve.edge g) = PrOp.edge g')
    (hq : 𝔽.app _ (OperadicNerve.homotopy γ) = PrOp.homotopy q)
    (hr : 𝔽.app _ (OperadicNerve.homotopy δ) = PrOp.homotopy r)
    (hhom : (pathPostcomp OperadicNerve.Fam.continuous_comp_hom
        (pathPrecomp OperadicNerve.Fam.continuous_comp_hom f γ (h := f ≫ l) (h' := f ≫ l) rfl rfl)
        g (h := (f ≫ l) ≫ g) (h' := (f ≫ l) ≫ g) rfl rfl).Homotopic
      ((α.trans (δ.symm.trans δ.symm)).trans α.symm))
    (x : A.total) :
    ∃ v : (Hom.functor h').obj x ≅
        (Hom.functor g').obj ((Hom.functor l').obj ((Hom.functor f').obj x)),
      v.hom ≫ (Hom.functor g').map (cellApp q ((Hom.functor f').obj x)) =
        cellApp (Groupoid.inv r ≫ Groupoid.inv r) x ≫ v.hom := by
  refine exists_cellApp_map_eq_conj_of_readings (P := fullPart fun _ => True)
    (CellMap.ofHom ((fullPart (U := U) (hC := hC) fun _ => True).sub.ι ≫ 𝔽)) (X := ⟨X, trivial⟩)
    (Y := ⟨Y, trivial⟩) (Z := ⟨Z, trivial⟩) (T := ⟨T, trivial⟩) γ δ α hhom
    (CellMap.arr_eq_of_app_edge _ _ f' hf) (CellMap.arr_eq_of_app_edge _ _ g' hg)
    (CellMap.tri_eq_of_app_triangle _ _ l' (𝟙 B') q (Eq.trans ?_ hq))
    (CellMap.tri_eq_of_app_triangle _ _ h' (𝟙 E) r (Eq.trans ?_ hr)) x
  · exact congrArg (fun z => 𝔽.app (op ⦋2⦌) z)
      (congrArg (OperadicNerve.triangle l (𝟙 Z)) (Path.ext (funext fun _ => rfl)))
  · exact congrArg (fun z => 𝔽.app (op ⦋2⦌) z)
      (congrArg (OperadicNerve.triangle h (𝟙 T)) (Path.ext (funext fun _ => rfl)))

end FactorizationHomology.Bridge

end
