import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Pointwise
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.JoinPointCone

/-!
# Left extensions from pointwise colimits

A section over `D₀` with values in quasicategories has a left extension along a full, faithful
functor `j : D₀ ⥤ D` injective on objects when, at each object `d` outside the image, the diagram
it gives in the value at the base of `d` has a colimit cocone that stays one after every arrow out
of that base.

## Main results

* `Canon.NerveSection.exists_leftExtension_of_colimits`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open scoped CategoryTheory.Join

universe u

namespace Canon.NerveSplit

variable {D D₀ : Type} [SmallCategory D] [SmallCategory D₀] (j : D₀ ⥤ D)

/-- The objects in the image of a functor. -/
def rangeObjects : ObjectProperty D := fun e ↦ e ∈ Set.range j.obj

/-- An object of `D₀` over `d`, as an object of the image over `d`. -/
def overOf (d : D) : CostructuredArrow j d ⥤ Prefix (rangeObjects j) d where
  obj x := CostructuredArrow.mk
    (Y := (⟨j.obj x.left, ⟨_, rfl⟩⟩ : (rangeObjects j).FullSubcategory)) x.hom
  map f := CostructuredArrow.homMk (ObjectProperty.homMk (j.map f.left)) (CostructuredArrow.w f)
  map_id x := by
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    exact j.map_id _
  map_comp f g := by
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    exact j.map_comp _ _

/-- The cone on a cell over an object is the prism on the objects over it. -/
theorem joinCone_glue {n : ℕ} (σ : ComposableArrows D n) :
    JoinFill.joinCone _ n ⋙ Join.mapPair (overOf j σ.left) (𝟭 (Fin (n + 1))) ⋙
      glue (rangeObjects j) σ = NerveSection.commaProj j σ.left := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨e, x⟩
    match e with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨e, x⟩ ⟨e', y⟩ ⟨h, f⟩
    let Q := Join.mapPair (overOf j σ.left) (𝟭 (Fin (n + 1))) ⋙ glue (rangeObjects j) σ
    match e, e' with
    | 0, 0 => exact heq_of_eq ((congrArg Q.map (Category.id_comp
        ((Join.inclLeft _ _).map f))).trans (Category.id_comp (j.map f.left)).symm)
    | 0, 1 => exact heq_of_eq ((congrArg Q.map (Subsingleton.elim
        (α := Join.left x ⟶ Join.right (0 : Fin (n + 1))) (Join.edge x 0 ≫ 𝟙 _)
          (Join.edge x 0))).trans
          (congrArg (x.hom ≫ ·) (σ.map_id 0)))
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact heq_of_eq (((congrArg Q.map (Category.id_comp
        (𝟙 (Join.right (0 : Fin (n + 1)))))).trans (Q.map_id _)).trans
          (Category.id_comp (𝟙 σ.left)).symm)

/-- A functor takes equal arrows between equal objects to equal arrows. -/
theorem map_heq {C E : Type} [SmallCategory C] [SmallCategory E] (F : C ⥤ E) {a a' b b' : C}
    {u : a ⟶ b} {v : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : HEq u v) :
    HEq (F.map u) (F.map v) := by
  subst ha hb
  obtain rfl := eq_of_heq h
  rfl

variable [j.Full] [j.Faithful]

/-- An object of the image over `d`, as an object of `D₀` over `d`. -/
noncomputable def overParts (d : D) : Prefix (rangeObjects j) d ⥤ CostructuredArrow j d where
  obj c := CostructuredArrow.mk (Y := c.left.property.choose)
    (eqToHom c.left.property.choose_spec ≫ (c.hom : c.left.obj ⟶ d))
  map {c c'} f := CostructuredArrow.homMk (j.preimage (eqToHom c.left.property.choose_spec ≫
      f.left.hom ≫ eqToHom c'.left.property.choose_spec.symm)) (by
    have h : f.left.hom ≫ (c'.hom : c'.left.obj ⟶ d) = c.hom := CostructuredArrow.w f
    simp only [CostructuredArrow.mk_hom_eq_self, Functor.map_preimage, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, h])
  map_id c := by
    ext
    exact j.map_injective (by simp)
  map_comp f g := by
    ext
    exact j.map_injective (by simp)

/-- The second passage gives the objects of the image back. -/
theorem overParts_overOf (d : D) : overParts j d ⋙ overOf j d = 𝟭 _ := by
  have key : ∀ {x y : (rangeObjects j).FullSubcategory} (h : x = y),
      (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
    rintro x _ rfl
    rfl
  have hobj : ∀ c, (overParts j d ⋙ overOf j d).obj c = c := fun c ↦ by
    refine CostructuredArrow.obj_ext _ _
      (ObjectProperty.FullSubcategory.ext (by exact c.left.property.choose_spec)) ?_
    exact congrArg (· ≫ _) (key _)
  have key' : ∀ {x y : Prefix (rangeObjects j) d} (h : x = y), (eqToHom h).left.hom =
      eqToHom (congrArg (fun z : Prefix (rangeObjects j) d ↦ z.left.obj) h) := by
    rintro x _ rfl
    rfl
  refine CategoryTheory.Functor.ext hobj fun c c' f ↦ ?_
  apply CostructuredArrow.hom_ext
  apply ObjectProperty.hom_ext
  simp [overOf, overParts]
  exact (congrArg₂ (fun u v ↦ u ≫ f.left.hom ≫ v) (key' (hobj c)) (key' (hobj c').symm)).symm

/-- For a functor injective on objects, the first passage gives the objects of `D₀` back. -/
theorem overOf_overParts (hj : Function.Injective j.obj) (d : D) :
    overOf j d ⋙ overParts j d = 𝟭 _ := by
  have hobj : ∀ x, (overOf j d ⋙ overParts j d).obj x = x := fun x ↦ by
    refine CostructuredArrow.obj_ext _ _ (hj ((overOf j d).obj x).left.property.choose_spec) ?_
    exact congrArg (· ≫ x.hom) (eqToHom_map j _)
  have key : ∀ {a b : CostructuredArrow j d} (h : a = b), j.map (eqToHom h).left =
      eqToHom (congrArg (fun z : CostructuredArrow j d ↦ j.obj z.left) h) := by
    rintro a _ rfl
    exact j.map_id _
  refine CategoryTheory.Functor.ext hobj fun x x' f ↦ ?_
  apply CostructuredArrow.hom_ext
  refine j.map_injective ?_
  simp [overOf, overParts]
  exact (congrArg₂ (fun u v ↦ u ≫ j.map f.left ≫ v) (key (hobj x)) (key (hobj x').symm)).symm

end Canon.NerveSplit

namespace Canon.NerveSection

open NerveSplit

variable {I D D₀ : Type} [SmallCategory I] [SmallCategory D] [SmallCategory D₀] {G : D ⥤ I}
  {F : I ⥤ SSet.{u}}

/-- Left extensions exist where the pointwise colimits do and are kept by the arrows of the
base. -/
theorem exists_leftExtension_of_colimits (hF : ∀ i, SSet.Quasicategory (F.obj i)) (j : D₀ ⥤ D)
    [j.Full] [j.Faithful] (hj : Function.Injective j.obj)
    (t₀ : NerveSection (nerveMap j ≫ nerveMap G) F)
    (hcolim : ∀ d ∉ Set.range j.obj, ∃ (z : (F.obj (G.obj d)) _⦋0⦌)
      (H : SSet.Homotopy (leftDiagram j d t₀) (SSet.const z)),
      ∀ (c : I) (h : G.obj d ⟶ c),
        SSet.IsColimitCylinder (H.h ≫ F.map h) ((F.map h).app _ z)) :
    ∃ t : NerveSection (nerveMap G) F, t.IsLeftExtended j ∧
      ∀ {m} (x : (nerve D₀).obj m), HEq (t.app ((nerveMap j).app m x)) (t₀.app x) := by
  classical
  let P₀ := rangeObjects j
  let P : (nerve D).Subcomplex := SSet.Subcomplex.range (nerveMap j)
  have hP : ∀ {l : ℕ} (x : ComposableArrows D l), (∀ k, P₀ (x.obj k)) → x ∈ P.obj (op ⦋l⦌) :=
    fun x h ↦ exists_chain_eq j x h
  have hPobj : ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve D).obj m), x ∈ P.obj m →
      ∀ l, P₀ ((show ComposableArrows D m.unop.len from x).obj l) := by
    rintro m _ ⟨y, rfl⟩ l
    exact ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ := exists_of_cover (p := nerveMap G) (F := F) (fun _ : Unit ↦ nerveMap j)
    (Q := P) (fun _ {m} y ↦ ⟨y, rfl⟩) (fun {m} x ⟨y, hy⟩ ↦ ⟨(), y, hy⟩) (fun _ ↦ t₀)
    fun _ _ {m} y y' e ↦ app_congr_heq t₀
      (eq_of_comp_faithful (G := j) (fun l ↦ hj (Functor.congr_obj e l)) e)
  choose z H hH using hcolim
  have hcone := fun d hd ↦
    haveI := hF (G.obj d)
    JoinFill.exists_cone (X := F.obj (G.obj d)) (H d hd).h (z d hd) (H d hd).h₁
  choose K hKleft hKpt hKcol using hcone
  let g : ∀ σ : Cell P₀ 0,
      SSet.uliftFunctor.{u, 0}.obj (nerve σ.source) ⟶ F.obj (G.obj σ.chain.right) := fun σ ↦
    SSet.uliftFunctor.{u, 0}.map (nerveMap (Join.mapPair (overParts j σ.chain.left) (𝟭 (Fin 1)))) ≫
      K σ.chain.left σ.2
  have hg : ∀ (σ : Cell P₀ 0) {m : SimplexCategoryᵒᵖ} (y : (nerve σ.source).obj m)
      (hy : σ.map.app m y ∈ (stage P₀ P 0).obj m),
      (g σ).app m ⟨y⟩ = (F.map (G.map ((glue P₀ σ.chain).map
        (toTop (y : ComposableArrows σ.source m.unop.len).right)))).app m (s₀.app ⟨_, hy⟩) := by
    intro σ m y hy
    have hleft : ∀ l, (show ComposableArrows σ.source m.unop.len from y).obj l ∈
        Set.range (Join.inclLeft (Prefix P₀ σ.chain.left) (Fin 1)).obj := fun l ↦ by
      have hl := hPobj _ hy l
      change P₀ ((glue P₀ σ.chain).obj
        ((show ComposableArrows σ.source m.unop.len from y).obj l)) at hl
      generalize (show ComposableArrows σ.source m.unop.len from y).obj l = w at hl ⊢
      cases w with
      | left c => exact ⟨c, rfl⟩
      | right r =>
        obtain rfl : r = 0 := Fin.ext (by omega)
        exact absurd hl σ.2
    obtain ⟨y', rfl⟩ := exists_chain_eq _ _ hleft
    let x : ComposableArrows (CostructuredArrow j σ.chain.left) m.unop.len :=
      y' ⋙ overParts j σ.chain.left
    have e₁ : (Join.inclLeft (Prefix P₀ σ.chain.left) (Fin 1)) ⋙
        Join.mapPair (overParts j σ.chain.left) (𝟭 (Fin 1)) =
          overParts j σ.chain.left ⋙ Join.inclLeft _ _ :=
      CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
    have hΨ : overOf j σ.chain.left ⋙ Join.inclLeft (Prefix P₀ σ.chain.left) (Fin 1) ⋙
        glue P₀ σ.chain = CostructuredArrow.proj j σ.chain.left ⋙ j :=
      CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
    have e₂ : Join.inclLeft (Prefix P₀ σ.chain.left) (Fin 1) ⋙ glue P₀ σ.chain =
        overParts j σ.chain.left ⋙ CostructuredArrow.proj _ _ ⋙ j := by
      calc Join.inclLeft (Prefix P₀ σ.chain.left) (Fin 1) ⋙ glue P₀ σ.chain
          = (overParts j σ.chain.left ⋙ overOf j σ.chain.left) ⋙
              Join.inclLeft (Prefix P₀ σ.chain.left) (Fin 1) ⋙ glue P₀ σ.chain := by
            rw [overParts_overOf]
            rfl
        _ = _ := congrArg (overParts j σ.chain.left ⋙ ·) hΨ
    refine (congrArg (fun w : ComposableArrows _ _ ↦ (K σ.chain.left σ.2).app m ⟨w⟩)
      (congrArg (y' ⋙ ·) e₁ : _ = x ⋙ Join.inclLeft _ _)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((hKleft σ.chain.left σ.2).trans (H σ.chain.left σ.2).h₀) m) ⟨x⟩).trans ?_
    refine Eq.trans (congrArg ((F.map (G.map x.right.hom)).app m)
      (hs₀ () (x ⋙ CostructuredArrow.proj _ _ : (nerve D₀).obj m)).symm) ?_
    refine map_app_congr s₀ (x := ⟨(nerveMap j).app m (x ⋙ CostructuredArrow.proj _ _),
      ⟨_, rfl⟩⟩) (y := ⟨_, hy⟩) (Subtype.ext (congrArg (y' ⋙ ·) e₂).symm) ?_
    refine map_heq G y'.right.left.property.choose_spec rfl ?_
    refine (eqToHom_comp_heq _ _).trans (heq_of_eq ?_)
    exact ((congrArg (y'.right.hom ≫ ·) ((congrArg σ.chain.map (Subsingleton.elim _ _)).trans
      (σ.chain.map_id 0))).trans (Category.comp_id _)).symm
  obtain ⟨s₁, hs₁, hs₁g⟩ := exists_stage_succ (n := 0) P hP s₀ g hg
  let P₁ := stage P₀ P 1
  have hP₁ : ∀ {l : ℕ} (x : ComposableArrows D l), (∀ k, P₀ (x.obj k)) →
      x ∈ P₁.obj (op ⦋l⦌) := fun x h ↦ stage_mono P (Nat.zero_le 1) _ (hP x h)
  have hcell : ∀ (d : D) (hd : d ∉ Set.range j.obj), ∃ σ : Cell P₀ 0, σ.chain.left = d := fun d hd ↦
    ⟨⟨⟨ComposableArrows.mk₀ d, by simp; trivial⟩, hd⟩, rfl⟩
  have hcomma : ∀ (σ : Cell P₀ 0) {m : SimplexCategoryᵒᵖ}
      (w : ComposableArrows (Fin 2 × CostructuredArrow j σ.chain.left) m.unop.len),
      (w ⋙ commaProj j σ.chain.left : ComposableArrows D m.unop.len) =
        σ.map.app m (w ⋙ JoinFill.joinCone _ 0 ⋙
          Join.mapPair (overOf j σ.chain.left) (𝟭 (Fin 1))
            : ComposableArrows σ.source m.unop.len) :=
    fun σ {m} w ↦ (congrArg (w ⋙ ·) (joinCone_glue j σ.chain)).symm
  have hmem : ∀ (d : D), d ∉ Set.range j.obj → ∀ {m : SimplexCategoryᵒᵖ}
      (w : ComposableArrows (Fin 2 × CostructuredArrow j d) m.unop.len),
      (w ⋙ commaProj j d : ComposableArrows D m.unop.len) ∈ P₁.obj m := fun d hd {m} w ↦ by
    obtain ⟨σ, rfl⟩ := hcell d hd
    rw [hcomma σ w]
    exact cell_mem_stage P Nat.zero_lt_one σ _
  let L : ∀ d, d ∉ Set.range j.obj →
      (nerve (Fin 2 × CostructuredArrow j d) ⟶ (P₁ : SSet)) := fun d hd ↦
    SSet.Subcomplex.lift (nerveMap (commaProj j d)) (by
      rintro m _ ⟨w, rfl⟩
      exact hmem d hd w)
  let T : ∀ d, d ∉ Set.range j.obj → NerveSection (nerveMap (commaProj j d ⋙ G)) F :=
    fun d hd ↦ s₁.pullback (L d hd)
  have harrow : ∀ {n : ℕ} (σ : ComposableArrows D n)
      (w : Fin 2 × CostructuredArrow j σ.left),
      HEq ((glue P₀ σ).map (toTop ((JoinFill.joinCone _ n ⋙
        Join.mapPair (overOf j σ.left) (𝟭 (Fin (n + 1)))).obj w)))
        ((commaToConst j σ.left).app w ≫ σ.map (homOfLE (Fin.zero_le (Fin.last n)))) := by
    rintro n σ ⟨e, x⟩
    match e with
    | 0 => exact HEq.rfl
    | 1 => exact heq_of_eq (Category.id_comp _).symm
  have hT : ∀ d hd, atObject j d (T d hd) =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (JoinFill.joinCone _ 0)) ≫ K d hd := fun d hd ↦ by
    obtain ⟨σ, rfl⟩ := hcell d hd
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨w⟩ ↦ ?_
    let w' : ComposableArrows (Fin 2 × CostructuredArrow j σ.chain.left) m.unop.len := w
    let y : ComposableArrows σ.source m.unop.len := w' ⋙ JoinFill.joinCone _ 0 ⋙
      Join.mapPair (overOf j σ.chain.left) (𝟭 (Fin 1))
    have e : w' ⋙ JoinFill.joinCone _ 0 = y ⋙ Join.mapPair (overParts j σ.chain.left) (𝟭 _) :=
      (congrArg ((w' ⋙ JoinFill.joinCone _ 0) ⋙ ·)
        (mapPair_retraction (overOf_overParts j hj σ.chain.left))).symm
    refine Eq.trans ?_ ((hs₁g σ (m := m) y).trans
      (congrArg (fun c : ComposableArrows _ _ ↦ (K σ.chain.left hd).app m ⟨c⟩) e.symm))
    refine map_app_congr s₁ (x := ⟨_, hmem σ.chain.left hd w'⟩)
      (y := ⟨_, cell_mem_stage P Nat.zero_lt_one σ y⟩) (Subtype.ext (hcomma σ w')) ?_
    refine map_heq G (Functor.congr_obj (hcomma σ w') (Fin.last _)) rfl ?_
    refine ((harrow σ.chain w'.right).trans (heq_of_eq ?_)).symm
    exact (congrArg (_ ≫ ·) ((congrArg σ.chain.map (Subsingleton.elim _ _)).trans
      (σ.chain.map_id 0))).trans (Category.comp_id _)
  have hzmem : ∀ d, d ∉ Set.range j.obj →
      (ComposableArrows.mk₀ d : (nerve D).obj (op ⦋0⦌)) ∈ P₁.obj (op ⦋0⦌) := fun d hd ↦ by
    obtain ⟨σ, rfl⟩ := hcell d hd
    have e : (ComposableArrows.mk₀ σ.chain.left : (nerve D).obj (op ⦋0⦌)) =
        σ.map.app (op ⦋0⦌) (ComposableArrows.mk₀ (Join.right 0)) := ComposableArrows.ext₀ rfl
    exact Set.mem_of_eq_of_mem e (cell_mem_stage P Nat.zero_lt_one σ (m := op ⦋0⦌) _)
  have hpt : ∀ d hd, s₁.app ⟨_, hzmem d hd⟩ = z d hd := fun d hd ↦ by
    obtain ⟨σ, rfl⟩ := hcell d hd
    let y : ComposableArrows σ.source 0 := ComposableArrows.mk₀ (Join.right 0)
    have e : (ComposableArrows.mk₀ σ.chain.left : (nerve D).obj (op ⦋0⦌)) =
        σ.map.app (op ⦋0⦌) y := ComposableArrows.ext₀ rfl
    refine Eq.trans ?_ (((hs₁g σ (m := op ⦋0⦌) y).trans
      (congrArg (fun c : ComposableArrows _ 0 ↦ (K σ.chain.left hd).app (op ⦋0⦌) ⟨c⟩)
        (ComposableArrows.ext₀ rfl))).trans (hKpt σ.chain.left hd))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) _) _).symm.trans
      (map_app_congr s₁ (x := ⟨_, hzmem _ hd⟩)
        (y := ⟨_, cell_mem_stage P Nat.zero_lt_one σ (m := op ⦋0⦌) y⟩) (Subtype.ext e) ?_)
    refine heq_of_eq ((G.map_id _).symm.trans (congrArg G.map ?_))
    exact ((congrArg σ.chain.map (Subsingleton.elim _ _)).trans (σ.chain.map_id 0)).symm
  obtain ⟨t, ht⟩ := exists_section P₁ hP₁ s₁ fun n σ f hf ↦ by
    have := hF (G.obj σ.chain.right)
    have hsub : ∀ {l} (y : (nerve σ.source).obj l), σ.map.app l y ∈ P₁.obj l →
        y ∈ ((stage P₀ P₁ n).preimage σ.map).obj l := fun y hy ↦
      stage_mono P₁ (Nat.zero_le n) _ hy
    obtain rfl | ⟨m, rfl⟩ : n = 0 ∨ ∃ m, n = m + 1 :=
      n.eq_zero_or_pos.imp_right fun h ↦ ⟨n - 1, by omega⟩
    · exact ⟨SSet.uliftFunctor.{u, 0}.map (SSet.Subcomplex.lift (𝟙 _)
        (fun l y _ ↦ hsub y (cell_mem_stage P Nat.zero_lt_one σ y))) ≫ f, rfl⟩
    have hiff : ∀ {l : SimplexCategoryᵒᵖ} (y : (nerve σ.source).obj l),
        y ∈ ((stage P₀ P₁ (m + 1)).preimage σ.map).obj l ↔
          ¬Covers (y : ComposableArrows σ.source l.unop.len) := fun {l} y ↦ by
      refine ⟨fun hy hc ↦ ?_, fun hc ↦ mem_stage_of_not_covers P₁ hP₁ σ _ hc⟩
      have h := mem_of_covers P hP σ _ hc
        (stage_mono P (Nat.succ_le_succ (Nat.zero_le m)) _ (mem_of_covers P₁ hP₁ σ _ hc hy))
      obtain ⟨t, ht⟩ := hc 0
      have := hPobj _ h t
      change P₀ ((glue P₀ σ.chain).obj _) at this
      rw [ht] at this
      exact σ.2 this
    let J := CostructuredArrow j σ.chain.left
    let π := nerveMap (Join.mapPair (overOf j σ.chain.left) (𝟭 (Fin (m + 1 + 1))))
    let ρ := nerveMap (Join.mapPair (overParts j σ.chain.left) (𝟭 (Fin (m + 1 + 1))))
    have hπ : ∀ l y, y ∈ (joinBoundary J (m + 1)).obj l → π.app l y ∈
        ((stage P₀ P₁ (m + 1)).preimage σ.map).obj l := fun l y ⟨i, hi⟩ ↦
      (hiff _).2 fun hc ↦ (hc i).elim fun t ht ↦ hi t (mapPair_obj_eq_right.1 ht)
    refine exists_of_retraction π ρ
      (fun l w ↦ ((Functor.assoc _ _ _).trans
        (congrArg ((show ComposableArrows σ.source l.unop.len from w) ⋙ ·)
          (mapPair_retraction (overParts_overOf j σ.chain.left)))).trans (Functor.comp_id _)) hπ
      (fun l w hw ↦ ?_) f fun f' hf' ↦ ?_
    · obtain ⟨i, hi⟩ := not_forall.1 ((hiff w).1 hw)
      exact ⟨i, fun t e ↦ hi ⟨t, mapPair_obj_eq_right.1 e⟩⟩
    let h := G.map (σ.chain.map (homOfLE (Fin.zero_le (Fin.last (m + 1)))))
    have hcomma' : ∀ {l : SimplexCategoryᵒᵖ} (w : ComposableArrows (Fin 2 × J) l.unop.len),
        σ.map.app l (π.app l ((JoinFill.coneIncl.app l w).1)) =
          (w ⋙ commaProj j σ.chain.left : ComposableArrows D l.unop.len) := fun {l} w ↦
      ((congrArg (fun C ↦ (w ⋙ C) ⋙ Join.mapPair (overOf j σ.chain.left) (𝟭 _) ⋙ glue P₀ σ.chain)
        (JoinFill.coneFunctor_eq m)).trans rfl).trans
          (congrArg (w ⋙ ·) (joinCone_glue j σ.chain))
    have hmap : SSet.uliftFunctor.{u, 0}.map JoinFill.coneIncl ≫ f' =
        atObject j σ.chain.left (T σ.chain.left σ.2) ≫ F.map h := by
      refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨w⟩ ↦ ?_
      let w' : ComposableArrows (Fin 2 × J) l.unop.len := w
      have hy := Set.mem_of_eq_of_mem (hcomma' w') (hmem σ.chain.left σ.2 w')
      refine (hf' l _).trans ((hf ⟨_, hπ l _ (JoinFill.coneIncl.app l w).2⟩ hy).trans ?_)
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) l) _)
      refine map_app_congr s₁ (x := ⟨_, hy⟩) (y := ⟨_, hmem σ.chain.left σ.2 w'⟩)
        (Subtype.ext (hcomma' w')) ?_
      refine HEq.trans ?_ (heq_of_eq (G.map_comp _ _))
      refine map_heq G (Functor.congr_obj (hcomma' w') (Fin.last _)) rfl ?_
      have := harrow σ.chain w'.right
      rw [← JoinFill.coneFunctor_eq m] at this
      exact this
    have hvert : f'.app _ (JoinFill.firstVertex (J := J) (n := m)) =
        (F.map h).app (op ⦋0⦌) (z σ.chain.left σ.2) := by
      let y : ((joinBoundary J (m + 1) : SSet.{0})).obj (op ⦋0⦌) :=
        (JoinFill.firstVertex.{u} (J := J) (n := m)).down
      have e : σ.map.app _ (π.app _ y.1) =
          (ComposableArrows.mk₀ σ.chain.left : (nerve D).obj (op ⦋0⦌)) :=
        ComposableArrows.ext₀ rfl
      have hy := Set.mem_of_eq_of_mem e (hzmem σ.chain.left σ.2)
      refine (hf' _ y).trans ((hf ⟨_, hπ _ _ y.2⟩ hy).trans ?_)
      refine Eq.trans ?_ (congrArg ((F.map h).app (op ⦋0⦌)) (hpt σ.chain.left σ.2))
      exact map_app_congr s₁ (x := ⟨_, hy⟩) (y := ⟨_, hzmem σ.chain.left σ.2⟩)
        (Subtype.ext e) HEq.rfl
    have hcol : SSet.IsColimitCylinder (nerveCylinder _ ≫
        atObject j σ.chain.left (T σ.chain.left σ.2) ≫ F.map h)
          ((F.map h).app _ (z σ.chain.left σ.2)) := by
      rw [hT, Category.assoc]
      exact hKcol _ σ.2 (F.map h) (hH _ σ.2 _ h)
    rw [← hmap] at hcol
    rw [← hvert] at hcol
    obtain ⟨H', hH', hcol'⟩ := hcol.exists_homotopy
    exact JoinFill.exists_extension_joinBoundary f' H' hH' hcol'
  refine ⟨t, isLeftExtended_of_atObject t fun d c h ↦ ?_, fun {m} x ↦ ?_⟩
  · have := hF c
    by_cases hd : d ∈ Set.range j.obj
    · obtain ⟨d₀, rfl⟩ := hd
      exact isColimitCylinder_atObject_obj t d₀ h
    have e : atObject j d (t.pullback (nerveMap (commaProj j d))) = atObject j d (T d hd) :=
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨w⟩ ↦
        congrArg (fun v ↦ (F.map _).app m v) (ht ((L d hd).app m w))
    rw [show t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d) = z d hd from
      (ht ⟨_, hzmem d hd⟩).trans (hpt d hd), e, hT, Category.assoc]
    exact hKcol d hd (F.map h) (hH d hd c h)
  · exact (heq_of_eq (ht ⟨_, stage_mono P (Nat.zero_le 1) m ⟨x, rfl⟩⟩)).trans
      ((heq_of_eq (hs₁ ⟨_, ⟨x, rfl⟩⟩)).trans (heq_of_eq (hs₀ () x)))

end Canon.NerveSection
