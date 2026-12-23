import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtended
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Prefix
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.JoinFill

/-!
# Extending sections over a product with a chain

Let `j : D₀ ⥤ D` be full and faithful. A section with values in quasicategories over the chains of
`[k] × D` that miss a level, or lie over the image of `j`, extends to all chains as soon as it is
left extended along `j` at level `0`.

## Main results

* `Canon.NerveSplit.exists_extension_product`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open scoped CategoryTheory.Join

universe u

namespace Canon.NerveSplit

/-- A map on a subcomplex extends when it does after passing to a complex retracting onto it. -/
theorem exists_of_retraction {Y Z : SSet.{0}} {S : Z.Subcomplex} {T : Y.Subcomplex} (π : Y ⟶ Z)
    (ρ : Z ⟶ Y) (hρ : ∀ m z, π.app m (ρ.app m z) = z)
    (hπ : ∀ m y, y ∈ T.obj m → π.app m y ∈ S.obj m)
    (hS : ∀ m z, z ∈ S.obj m → ρ.app m z ∈ T.obj m) {X : SSet.{u}}
    (f : SSet.uliftFunctor.{u, 0}.obj (S : SSet.{0}) ⟶ X)
    (h : ∀ f' : SSet.uliftFunctor.{u, 0}.obj (T : SSet.{0}) ⟶ X,
      (∀ m (y : (T : SSet).obj m), f'.app m ⟨y⟩ = f.app m ⟨⟨π.app m y.1, hπ m y.1 y.2⟩⟩) →
        ∃ g, SSet.uliftFunctor.{u, 0}.map T.ι ≫ g = f') :
    ∃ g, SSet.uliftFunctor.{u, 0}.map S.ι ≫ g = f := by
  obtain ⟨g, hg⟩ := h (SSet.uliftFunctor.{u, 0}.map
    (SSet.Subcomplex.lift (T.ι ≫ π) (by rintro m _ ⟨y, rfl⟩; exact hπ m _ y.2)) ≫ f)
    fun _ _ ↦ rfl
  refine ⟨SSet.uliftFunctor.{u, 0}.map ρ ≫ g, ?_⟩
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z⟩ ↦ ?_)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg m) ⟨⟨_, hS m _ z.2⟩⟩).trans
    (congrArg (fun w ↦ f.app m ⟨w⟩) (Subtype.ext (hρ m z.1)))

/-- Retractions of the left part of a join give retractions of the join. -/
theorem mapPair_retraction {A B C : Type} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    {Φ : A ⥤ B} {Ψ : B ⥤ A} (h : Φ ⋙ Ψ = 𝟭 A) :
    Join.mapPair Φ (𝟭 C) ⋙ Join.mapPair Ψ (𝟭 C) = 𝟭 (A ⋆ C) := by
  have hobj : ∀ a, Ψ.obj (Φ.obj a) = a := Functor.congr_obj h
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro (a | c)
    exacts [congrArg Join.left (hobj a), rfl]
  intro x y f
  induction f using Join.homInduction with
  | left x y f =>
    have key : ∀ {p q p' q' : A} (u : p ⟶ q) (u' : p' ⟶ q'), p = p' → q = q' → HEq u u' →
        HEq ((Join.inclLeft A C).map u) ((Join.inclLeft A C).map u') := by
      rintro p q _ _ u u' rfl rfl h
      obtain rfl := eq_of_heq h
      rfl
    exact key _ _ (hobj x) (hobj y) (Functor.hcongr_hom h f)
  | right x y f => exact HEq.rfl
  | edge a c =>
    have key : ∀ {p p' : A}, p = p' → HEq (Join.edge p c) (Join.edge p' c) := by
      rintro p _ rfl
      rfl
    exact key (hobj a)

/-- A map of joins that is the identity on the right keeps the right objects apart. -/
theorem mapPair_obj_eq_right {A B C : Type} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    {Φ : A ⥤ B} {x : A ⋆ C} {i : C} :
    (Join.mapPair Φ (𝟭 C)).obj x = Join.right i ↔ x = Join.right i := by
  cases x with
  | left c => exact ⟨nofun, nofun⟩
  | right r => exact ⟨fun h ↦ congrArg Join.right (Join.right.inj h :), fun h ↦ by rw [h]; rfl⟩

variable {D D₀ : Type} [SmallCategory D] [SmallCategory D₀] (k : ℕ) (j : D₀ ⥤ D)

/-- The chains of the product that miss a level, and those over the image of `j`. -/
def frame : (nerve (Fin (k + 1) × D)).Subcomplex where
  obj m := {x | (∃ i, ∀ l, ((show ComposableArrows (Fin (k + 1) × D) m.unop.len from x).obj l).1 ≠
      i) ∨
    ∀ l, imageObjects k j ((show ComposableArrows (Fin (k + 1) × D) m.unop.len from x).obj l)}
  map g _ hx := hx.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, fun l ↦ hi (g.unop.toOrderHom l)⟩)
    fun h ↦ Or.inr fun l ↦ h (g.unop.toOrderHom l)

/-- The bottom level. -/
def atBottom : D ⥤ Fin (k + 1) × D := ((Functor.const D).obj 0).prod' (𝟭 D)

variable {k}

/-- The chains at the bottom level miss the top one. -/
theorem bottom_mem (hk : 0 < k) {m : SimplexCategoryᵒᵖ} (x : (nerve D).obj m) :
    (nerveMap (atBottom k)).app m x ∈ (frame k j).obj m :=
  Or.inl ⟨Fin.last k, fun _ h ↦ hk.ne (congrArg Fin.val h)⟩

variable {j}

theorem mem_stage_iff {n l : ℕ} (σ : Cell (imageObjects k j) n)
    (y : ComposableArrows σ.source l) :
    (y ⋙ glue (imageObjects k j) σ.chain : ComposableArrows _ l) ∈
        (stage (imageObjects k j) (frame k j) n).obj (op ⦋l⦌) ↔
      ¬Covers y ∨ ∃ i, ∀ t, ((glue (imageObjects k j) σ.chain).obj (y.obj t)).1 ≠ i := by
  have hP : ∀ {l : ℕ} (x : ComposableArrows (Fin (k + 1) × D) l),
      (∀ t, imageObjects k j (x.obj t)) → x ∈ (frame k j).obj (op ⦋l⦌) := fun x h ↦ Or.inr h
  constructor
  · intro h
    by_cases hy : Covers y
    · obtain h | h := mem_of_covers (frame k j) hP σ y hy h
      · exact Or.inr h
      · obtain ⟨t, ht⟩ := hy 0
        have := h t
        rw [show (y ⋙ glue (imageObjects k j) σ.chain).obj t =
          (glue (imageObjects k j) σ.chain).obj (y.obj t) from rfl, ht] at this
        exact absurd this σ.2
    · exact Or.inl hy
  · rintro (h | h)
    · exact mem_stage_of_not_covers (frame k j) hP σ y h
    · exact stage_mono (frame k j) (Nat.zero_le n) _ (Or.inl h)

theorem fst_le {n : ℕ} (σ : Cell (imageObjects k j) n) (r : Fin (n + 1)) :
    σ.chain.left.1 ≤ (σ.chain.obj r).1 :=
  (σ.chain.map (homOfLE (Fin.zero_le r))).1.le

theorem fst_prefix_le {n : ℕ} (σ : Cell (imageObjects k j) n)
    (c : Prefix (imageObjects k j) σ.chain.left) : c.left.obj.1 ≤ σ.chain.left.1 :=
  (c.hom : c.left.obj ⟶ σ.chain.left).1.le

/-- A section on the frame extends when the cells with all higher levels hit extend. -/
theorem mem_stage_of_missed {n l : ℕ} (σ : Cell (imageObjects k j) n) {i : Fin (k + 1)}
    (hi : σ.chain.left.1 ≤ i) (hσ : ∀ r, (σ.chain.obj r).1 ≠ i)
    (y : ComposableArrows σ.source l) :
    (y ⋙ glue (imageObjects k j) σ.chain : ComposableArrows _ l) ∈
      (stage (imageObjects k j) (frame k j) n).obj (op ⦋l⦌) := by
  refine (mem_stage_iff σ y).2 (Or.inr ⟨i, fun t e ↦ ?_⟩)
  cases ht : y.obj t with
  | left c =>
    rw [ht] at e
    exact hσ 0 (le_antisymm hi (e ▸ fst_prefix_le σ c))
  | right r =>
    rw [ht] at e
    exact hσ r e

variable [j.Full] [j.Faithful] {I : Type} [SmallCategory I] {G : D ⥤ I} {F : I ⥤ SSet.{u}}

/-- The values of a section at equal simplices push forward alike along the same arrow. -/
theorem map_app_congr {X : SSet.{0}} {p : X ⟶ nerve I} (s : NerveSection p F)
    {m : SimplexCategoryᵒᵖ} {x y : X.obj m} (e : x = y) {c : I}
    {α : (NerveSection.chain p x).right ⟶ c} {β : (NerveSection.chain p y).right ⟶ c}
    (h : HEq α β) : (F.map α).app m (s.app x) = (F.map β).app m (s.app y) := by
  subst e
  obtain rfl := eq_of_heq h
  rfl

/-- At a cell starting at level `0` that hits every level, the values at the joins extend, by the
colimit at its first object. -/
theorem exists_extension_zero (hk : 0 < k)
    (s₀ : NerveSection ((frame k j).ι ≫ nerveMap (CategoryTheory.Prod.snd _ _ ⋙ G)) F)
    (t : NerveSection (nerveMap G) F) (ht : t.IsLeftExtended j)
    (hs₀ : ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve D).obj m),
      HEq (t.app x) (s₀.app ⟨_, bottom_mem j hk x⟩))
    {m : ℕ} (σ : Cell (imageObjects k j) (m + 1)) (hb : σ.chain.left.1 = 0)
    (hhit : ∀ i, ∃ r, (σ.chain.obj r).1 = i)
    [SSet.Quasicategory (F.obj (G.obj σ.chain.right.2))]
    (f : SSet.uliftFunctor.{u, 0}.obj
        ((stage (imageObjects k j) (frame k j) (m + 1)).preimage σ.map : SSet) ⟶
      F.obj (G.obj σ.chain.right.2))
    (hf : ∀ {l : SimplexCategoryᵒᵖ}
      (y : ((stage (imageObjects k j) (frame k j) (m + 1)).preimage σ.map : SSet).obj l)
      (hy : σ.map.app l y.1 ∈ (frame k j).obj l),
      f.app l ⟨y⟩ = (F.map (G.map ((glue (imageObjects k j) σ.chain).map
        (toTop (y.1 : ComposableArrows σ.source l.unop.len).right)).2)).app l
          (s₀.app ⟨_, hy⟩)) :
    ∃ g, SSet.uliftFunctor.{u, 0}.map
      ((stage (imageObjects k j) (frame k j) (m + 1)).preimage σ.map).ι ≫ g = f := by
  let J := CostructuredArrow j σ.chain.left.2
  let Ψ : J ⥤ Prefix (imageObjects k j) σ.chain.left :=
    (𝟭 J).prod' ((Functor.const J).obj 0) ⋙ prefixOf j σ.chain.left
  let Φ : Prefix (imageObjects k j) σ.chain.left ⥤ J :=
    prefixParts j σ.chain.left ⋙ CategoryTheory.Prod.fst _ _
  have hsub : Subsingleton (Fin ((σ.chain.left.1 : ℕ) + 1)) :=
    ⟨fun a b ↦ Fin.ext (by
      have h₀ : (σ.chain.left.1 : ℕ) = 0 := congrArg Fin.val hb
      omega)⟩
  have hΦΨ : Φ ⋙ Ψ = 𝟭 _ := by
    refine Eq.trans ?_ (prefixParts_prefixOf j σ.chain.left)
    have h : CategoryTheory.Prod.fst J (Fin ((σ.chain.left.1 : ℕ) + 1)) ⋙
        (𝟭 J).prod' ((Functor.const J).obj 0) = 𝟭 _ := by
      refine CategoryTheory.Functor.ext (fun w ↦ Prod.ext rfl (Subsingleton.elim _ _))
        fun w w' φ ↦ CategoryTheory.Prod.hom_ext ?_ (Subsingleton.elim _ _)
      simp
    exact congrArg (fun z ↦ prefixParts j σ.chain.left ⋙ z ⋙ prefixOf j σ.chain.left) h
  let π := nerveMap (Join.mapPair Ψ (𝟭 (Fin (m + 1 + 1))))
  let ρ := nerveMap (Join.mapPair Φ (𝟭 (Fin (m + 1 + 1))))
  have hπ : ∀ l y, y ∈ (joinBoundary J (m + 1)).obj l → π.app l y ∈
      ((stage (imageObjects k j) (frame k j) (m + 1)).preimage σ.map).obj l := by
    rintro l y ⟨i, hi⟩
    refine (mem_stage_iff σ _).2 (Or.inl fun hc ↦ ?_)
    obtain ⟨t, ht⟩ := hc i
    exact hi t (mapPair_obj_eq_right.1 ht)
  refine exists_of_retraction π ρ
    (fun l z ↦ ((Functor.assoc _ _ _).trans
      (congrArg ((show ComposableArrows σ.source l.unop.len from z) ⋙ ·)
        (mapPair_retraction hΦΨ))).trans (Functor.comp_id _)) hπ
    (fun l z hz ↦ ?_) f fun f' hf' ↦ ?_
  · obtain hn | ⟨i, hi⟩ := (mem_stage_iff σ (show ComposableArrows σ.source l.unop.len from z)).1 hz
    · obtain ⟨i, hi⟩ := not_forall.1 hn
      exact ⟨i, fun t e ↦ hi ⟨t, mapPair_obj_eq_right.1 e⟩⟩
    · obtain ⟨r, hr⟩ := hhit i
      refine ⟨r, fun t e ↦ hi t ?_⟩
      rw [mapPair_obj_eq_right.1 e]
      exact hr
  let W := JoinFill.coneFunctor (J := J) (n := m) ⋙ Join.mapPair Ψ (𝟭 (Fin (m + 1 + 1)))
  have hcone : W ⋙ glue (imageObjects k j) σ.chain =
      NerveSection.commaProj j σ.chain.left.2 ⋙ atBottom k := by
    refine CategoryTheory.Functor.ext ?_ ?_
    · rintro ⟨e, x⟩
      fin_cases e <;> exact Prod.ext (Fin.ext (by first | rfl | exact congrArg Fin.val hb)) rfl
    · have hid : ∀ v : (0 : Fin (m + 1 + 1)) ⟶ 0, (σ.chain.map v).2 = 𝟙 σ.chain.left.2 :=
        fun v ↦ by rw [Subsingleton.elim v (𝟙 _), σ.chain.map_id]; rfl
      have hconj : ∀ {A B : D} (v : A ⟶ B), 𝟙 A ≫ (v ≫ 𝟙 B) ≫ 𝟙 B = v := fun v ↦ by simp
      have hconj' : ∀ {A B : D} (v : A ⟶ B), 𝟙 A ≫ (𝟙 A ≫ v) ≫ 𝟙 B = v := fun v ↦ by simp
      rintro ⟨e, x⟩ ⟨e', x'⟩ φ
      refine CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) ?_
      simp only [CategoryTheory.prod_comp, eqToHom_snd]
      fin_cases e <;> fin_cases e'
      · exact (hconj' (j.map φ.2.left)).symm
      · exact (congrArg (x.hom ≫ ·) (hid _)).trans
          ((Category.comp_id _).trans (hconj x.hom).symm)
      · exact absurd (show (1 : Fin 2) ≤ 0 from φ.1.le) (by decide)
      · exact (hid _).trans (hconj' (𝟙 σ.chain.left.2)).symm
  have hG : NerveSection.commaProj j σ.chain.left.2 ⋙ G =
      W ⋙ glue (imageObjects k j) σ.chain ⋙ CategoryTheory.Prod.snd _ _ ⋙ G :=
    (congrArg (· ⋙ CategoryTheory.Prod.snd _ _ ⋙ G) hcone).symm
  have hnat : ∀ {p q : σ.source} (v : p ⟶ q),
      G.map ((glue (imageObjects k j) σ.chain).map v).2 ≫
          G.map ((glue (imageObjects k j) σ.chain).map (toTop q)).2 =
        G.map ((glue (imageObjects k j) σ.chain).map (toTop p)).2 := fun {p q} v ↦
    ((G.map_comp _ _).symm.trans (congrArg G.map (congrArg (fun z ↦ z.2)
      ((glue (imageObjects k j) σ.chain).map_comp v (toTop q))).symm :)).trans
      (congrArg (fun z ↦ G.map ((glue (imageObjects k j) σ.chain).map z).2)
        (eq_toTop (v ≫ toTop q)))
  let β₀ : W ⋙ glue (imageObjects k j) σ.chain ⋙ CategoryTheory.Prod.snd _ _ ⋙ G ⟶
      (Functor.const _).obj (G.obj σ.chain.right.2) :=
    { app := fun w ↦ G.map ((glue (imageObjects k j) σ.chain).map (toTop (W.obj w))).2
      naturality := fun w w' φ ↦ Eq.trans (hnat (W.map φ)) (Category.comp_id _).symm }
  obtain ⟨H, hH, hcol⟩ := ht σ.chain.left.2 _
    (G.map (σ.chain.map (homOfLE (Fin.zero_le (Fin.last (m + 1))))).2)
    (eqToHom hG ≫ β₀) fun x ↦ by
      rw [NatTrans.comp_app, eqToHom_app]
      exact eqToHom_comp_heq _ _
  have hmap : SSet.uliftFunctor.{u, 0}.map JoinFill.coneIncl ≫ f' =
      NerveSection.pushforwardNerve (G := NerveSection.commaProj j σ.chain.left.2 ⋙ G)
        (t.pullback (nerveMap (NerveSection.commaProj j σ.chain.left.2))) (eqToHom hG ≫ β₀) := by
    refine NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨z⟩ ↦ ?_)
    let z' : ComposableArrows (Fin 2 × J) l.unop.len := z
    have e : σ.map.app l (π.app l ((JoinFill.coneIncl.app l z).1)) =
        (nerveMap (atBottom k)).app l
          ((nerveMap (NerveSection.commaProj j σ.chain.left.2)).app l z) :=
      congrArg (z' ⋙ ·) hcone
    have hy := Set.mem_of_eq_of_mem e (bottom_mem j hk _)
    refine (hf' l _).trans ((hf ⟨_, hπ l _ (JoinFill.coneIncl.app l z).2⟩ hy).trans ?_)
    show _ = (F.map ((eqToHom hG ≫ β₀).app z'.right)).app l
      ((t.pullback (nerveMap (NerveSection.commaProj j σ.chain.left.2))).app z)
    refine (map_app_congr s₀ (x := ⟨σ.map.app l (π.app l ((JoinFill.coneIncl.app l z).1)), hy⟩)
      (y := ⟨_, bottom_mem j hk
        ((nerveMap (NerveSection.commaProj j σ.chain.left.2)).app l z)⟩) (Subtype.ext e)
      (β := (eqToHom hG ≫ β₀).app z'.right) ?_).trans
        (congrArg _ (eq_of_heq (hs₀ _)).symm)
    rw [NatTrans.comp_app, eqToHom_app]
    exact (eqToHom_comp_heq _ _).symm
  have hpt : f'.app _ (JoinFill.firstVertex (J := J) (n := m)) =
      (F.map (G.map (σ.chain.map (homOfLE (Fin.zero_le (Fin.last (m + 1))))).2)).app (op ⦋0⦌)
        (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ σ.chain.left.2)) := by
    let y : ((joinBoundary J (m + 1) : SSet.{0})).obj (op ⦋0⦌) :=
      (JoinFill.firstVertex.{u} (J := J) (n := m)).down
    have e : σ.map.app _ (π.app _ y.1) =
        (nerveMap (atBottom k)).app (op ⦋0⦌) (ComposableArrows.mk₀ σ.chain.left.2) :=
      ComposableArrows.ext₀ (Prod.ext (hb.trans rfl) rfl)
    have hy := Set.mem_of_eq_of_mem e (bottom_mem j hk _)
    refine (hf' _ y).trans ((hf ⟨_, hπ _ _ y.2⟩ hy).trans ?_)
    exact (map_app_congr s₀ (x := ⟨σ.map.app _ (π.app _ y.1), hy⟩)
      (y := ⟨_, bottom_mem j hk (m := op ⦋0⦌) (ComposableArrows.mk₀ σ.chain.left.2)⟩)
      (Subtype.ext e) HEq.rfl).trans (congrArg _ (eq_of_heq (hs₀ _)).symm)
  have key : ∀ (φ : SSet.uliftFunctor.{u, 0}.obj (nerve (Fin 2 × J)) ⟶
      F.obj (G.obj σ.chain.right.2)) (_ : φ = NerveSection.pushforwardNerve
        (G := NerveSection.commaProj j σ.chain.left.2 ⋙ G)
        (t.pullback (nerveMap (NerveSection.commaProj j σ.chain.left.2))) (eqToHom hG ≫ β₀))
      (z : (F.obj (G.obj σ.chain.right.2)) _⦋0⦌) (_ : z =
        (F.map (G.map (σ.chain.map (homOfLE (Fin.zero_le (Fin.last (m + 1))))).2)).app (op ⦋0⦌)
          (t.app (m := op ⦋0⦌) (ComposableArrows.mk₀ σ.chain.left.2))),
      ∃ H : SSet.Homotopy (SSet.ι₀ ≫ nerveCylinder.{u} J ≫ φ) (SSet.const z),
        H.h = nerveCylinder.{u} J ≫ φ ∧
          SSet.IsColimitCocone_o (SSet.coconeSpace_o.ofHomotopy H) := by
    rintro _ rfl _ rfl
    exact ⟨H, hH, hcol⟩
  obtain ⟨H', hH', hcol'⟩ := key _ hmap _ hpt
  exact JoinFill.exists_extension_joinBoundary f' H' hH' hcol'

/-- At a cell starting above level `0` that hits every higher level, the values at the joins
extend. -/
theorem exists_extension_pos {n : ℕ} (σ : Cell (imageObjects k j) n)
    (hb : 0 < (σ.chain.left.1 : ℕ))
    (hhit : ∀ i, σ.chain.left.1 ≤ i → ∃ r, (σ.chain.obj r).1 = i)
    {X : SSet.{u}} [SSet.Quasicategory X]
    (f : SSet.uliftFunctor.{u, 0}.obj
      ((stage (imageObjects k j) (frame k j) n).preimage σ.map : SSet) ⟶ X) :
    ∃ g, SSet.uliftFunctor.{u, 0}.map
      ((stage (imageObjects k j) (frame k j) n).preimage σ.map).ι ≫ g = f := by
  let J := CostructuredArrow j σ.chain.left.2
  let π := nerveMap (Join.mapPair (prefixOf j σ.chain.left) (𝟭 (Fin (n + 1))))
  let ρ := nerveMap (Join.mapPair (prefixParts j σ.chain.left) (𝟭 (Fin (n + 1))))
  refine exists_of_retraction (T := prefixBoundary J (σ.chain.left.1 : ℕ) n) π ρ
    (fun l z ↦ ((Functor.assoc _ _ _).trans
      (congrArg ((show ComposableArrows σ.source l.unop.len from z) ⋙ ·)
        (mapPair_retraction (prefixParts_prefixOf j σ.chain.left)))).trans (Functor.comp_id _))
    (fun l y hy ↦ ?_) (fun l z hz ↦ ?_) f fun f' _ ↦ exists_extension_prefixBoundary J hb f'
  · refine (mem_stage_iff σ _).2 ?_
    obtain ⟨i, hi⟩ | ⟨i, hi⟩ := hy
    · refine Or.inl fun hc ↦ ?_
      obtain ⟨t, ht⟩ := hc i
      exact hi t (mapPair_obj_eq_right.1 ht)
    · refine Or.inr ⟨⟨i, i.2.trans (σ.chain.left.1).2⟩, fun t e ↦ ?_⟩
      change ((glue (imageObjects k j) σ.chain).obj ((Join.mapPair (prefixOf j σ.chain.left)
        (𝟭 (Fin (n + 1)))).obj ((show ComposableArrows _ l.unop.len from y).obj t))).1 = _ at e
      generalize hy' : (show ComposableArrows _ l.unop.len from y).obj t = w at e
      cases w with
      | left c => exact hi t c hy' (Fin.ext (congrArg Fin.val e :))
      | right r =>
        exact absurd (Fin.le_def.1 (fst_le σ r))
          (not_le.2 (lt_of_eq_of_lt (congrArg Fin.val e :) i.2))
  · obtain hn | ⟨i, hi⟩ := (mem_stage_iff σ (show ComposableArrows σ.source l.unop.len from z)).1 hz
    · obtain ⟨i, hi⟩ := not_forall.1 hn
      exact Or.inl ⟨i, fun t e ↦ hi ⟨t, mapPair_obj_eq_right.1 e⟩⟩
    · by_cases hle : σ.chain.left.1 ≤ i
      · obtain ⟨r, hr⟩ := hhit i hle
        refine Or.inl ⟨r, fun t e ↦ hi t ?_⟩
        rw [mapPair_obj_eq_right.1 e]
        exact hr
      · refine Or.inr ⟨⟨i, Fin.lt_def.1 (not_le.1 hle)⟩, fun t a e e₂ ↦ hi t ?_⟩
        change (Join.mapPair (prefixParts j σ.chain.left) (𝟭 (Fin (n + 1)))).obj
          ((show ComposableArrows σ.source l.unop.len from z).obj t) = _ at e
        generalize (show ComposableArrows σ.source l.unop.len from z).obj t = w at e ⊢
        cases w with
        | left c =>
          obtain rfl : (prefixParts j σ.chain.left).obj c = a := Join.left.inj e
          exact Fin.ext (congrArg Fin.val e₂ :)
        | right r => exact absurd e.symm (JoinFill.left_ne_right _ _)

/-- A section on the frame of a product with a chain, left extended at the bottom level, extends to
the product. -/
theorem exists_extension_product (hF : ∀ i, SSet.Quasicategory (F.obj i)) (hk : 0 < k)
    (s₀ : NerveSection ((frame k j).ι ≫ nerveMap (CategoryTheory.Prod.snd _ _ ⋙ G)) F)
    (t : NerveSection (nerveMap G) F) (ht : t.IsLeftExtended j)
    (hs₀ : ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve D).obj m),
      HEq (t.app x) (s₀.app ⟨_, bottom_mem j hk x⟩)) :
    ∃ s : NerveSection (nerveMap (CategoryTheory.Prod.snd (Fin (k + 1)) D ⋙ G)) F,
      ∀ {m : SimplexCategoryᵒᵖ} (x : (frame k j : SSet).obj m), s.app x.1 = s₀.app x := by
  refine exists_section (frame k j) (fun x h ↦ Or.inr h) s₀ fun n σ f hf ↦ ?_
  have := hF (G.obj σ.chain.right.2)
  by_cases hmiss : ∃ i, σ.chain.left.1 ≤ i ∧ ∀ r, (σ.chain.obj r).1 ≠ i
  · obtain ⟨i, hi, hσ⟩ := hmiss
    have htop : ∀ l (y : (nerve σ.source).obj l),
        y ∈ ((stage (imageObjects k j) (frame k j) n).preimage σ.map).obj l := fun l y ↦
      mem_stage_of_missed σ hi hσ (show ComposableArrows σ.source l.unop.len from y)
    exact ⟨SSet.uliftFunctor.{u, 0}.map (SSet.Subcomplex.lift (𝟙 _)
      (fun l y _ ↦ htop l y)) ≫ f, rfl⟩
  push Not at hmiss
  obtain hb | hb := Nat.eq_zero_or_pos (σ.chain.left.1 : ℕ)
  · have hb' : σ.chain.left.1 = 0 := Fin.ext hb
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.2 (by
      obtain ⟨r, hr⟩ := hmiss (Fin.last k) (Fin.le_last _)
      by_contra h₀
      obtain rfl : r = 0 := Fin.ext (by omega)
      exact hk.ne (congrArg Fin.val (hb'.symm.trans hr)))
    exact exists_extension_zero hk s₀ t ht hs₀ σ hb' (fun i ↦ hmiss i (hb' ▸ Fin.zero_le i)) f hf
  · exact exists_extension_pos σ hb hmiss f

end Canon.NerveSplit
