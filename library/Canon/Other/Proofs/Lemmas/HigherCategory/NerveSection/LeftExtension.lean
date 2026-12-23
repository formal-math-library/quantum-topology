import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Extension
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.ProductExtension

/-!
# Left extensions of sections with parameters

Let `j : D₀ ⥤ D` be full, faithful and injective on objects. Families over `B` of sections over
`D₀` with values in quasicategories, each having a left extension, extend to families of left
extended sections over `D`, agreeing with a given such family over a subobject `A` of `B`.

## Main results

* `Canon.NerveSection.exists_leftExtension`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I D D₀ : Type} [SmallCategory I] [SmallCategory D] [SmallCategory D₀]

/-- A constant simplex has its vertex as every vertex. -/
theorem const_map_vertex {X Y : SSet.{0}} {m : SimplexCategoryᵒᵖ} (b : Y _⦋0⦌) (x : X.obj m) :
    Y.map (SimplexCategory.const ⦋0⦌ m.unop 0).op ((SSet.const b : X ⟶ Y).app m x) = b := by
  change Y.map _ (Y.map (m.unop.const ⦋0⦌ 0).op b) = b
  rw [← Y.map_comp_apply, ← op_comp,
    Subsingleton.elim (SimplexCategory.const ⦋0⦌ m.unop 0 ≫ m.unop.const ⦋0⦌ 0) (𝟙 _), op_id,
    Y.map_id_apply]

/-- The simplices of the skeleton of dimension `0` are constant. -/
theorem exists_eq_const {X Y : SSet.{0}} {m : SimplexCategoryᵒᵖ} {z : Y.obj m}
    (hz : z ∈ (Y.skeleton 1).obj m) (x : X.obj m) :
    ∃ b, z = (SSet.const b : X ⟶ Y).app m x := by
  rw [show Y.skeleton 1 = _ from Y.skeleton_succ 0, SSet.skeleton_zero, bot_sup_eq,
    Subfunctor.iSup_obj, Set.mem_iUnion] at hz
  obtain ⟨y, hy⟩ := hz
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
  exact ⟨y.1, hf.symm.trans (congrArg (fun f ↦ Y.map f.op y.1) (Subsingleton.elim f _))⟩

/-- The product of a simplex with the nerve of `D`, as chains. -/
def toChains (m : ℕ) :
    (Δ[m] : SSet.{0}) ⊗ nerve D ⟶ nerve (Fin (m + 1) × D) where
  app k := ↾fun y ↦ Functor.prod' (SSet.stdSimplex.objEquiv y.1).toOrderHom.monotone.functor
    (show ComposableArrows D k.unop.len from y.2)

/-- The chains of a product with a chain, as simplices of the product. -/
def ofChains (m : ℕ) :
    nerve (Fin (m + 1) × D) ⟶ (Δ[m] : SSet.{0}) ⊗ nerve D where
  app k := ↾fun y ↦ (SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun l ↦ ((show ComposableArrows (Fin (m + 1) × D) k.unop.len from y).obj l).1,
        fun _ _ h ↦ ((show ComposableArrows (Fin (m + 1) × D) k.unop.len from y).map
          (homOfLE h)).1.le⟩),
    (nerveMap (CategoryTheory.Prod.snd (Fin (m + 1)) D)).app k y)

theorem ofChains_toChains {m : ℕ} {k : SimplexCategoryᵒᵖ}
    (y : ((Δ[m] : SSet.{0}) ⊗ nerve D).obj k) : (ofChains m).app k ((toChains m).app k y) = y :=
  Prod.ext (SSet.stdSimplex.objEquiv.symm_apply_eq.2
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))) rfl

/-- A chain of objects in the image of a full functor lies in the image of its nerve. -/
theorem exists_chain_eq (j : D₀ ⥤ D) [j.Full] [j.Faithful] {l : ℕ} (x : ComposableArrows D l)
    (h : ∀ t, x.obj t ∈ Set.range j.obj) : ∃ z : ComposableArrows D₀ l, z ⋙ j = x := by
  choose o ho using h
  refine ⟨{ obj := o
            map := fun {a b} f ↦ j.preimage (eqToHom (ho a) ≫ x.map f ≫ eqToHom (ho b).symm)
            map_id := fun a ↦ j.map_injective (by simp)
            map_comp := fun f g ↦ j.map_injective (by simp) }, ?_⟩
  exact CategoryTheory.Functor.ext ho fun a b f ↦ Functor.map_preimage _ _

variable {G : D ⥤ I} {F : I ⥤ SSet.{u}}

/-- A family of left extensions on the vertices and the given values on a subobject and on `D₀`
extends over each simplex of positive dimension. -/
theorem exists_extension_simplex (hF : ∀ i, SSet.Quasicategory (F.obj i)) (j : D₀ ⥤ D) [j.Full]
    [j.Faithful] {m : ℕ} (hm : 0 < m)
    (b : NerveSection ((∂Δ[m].unionProd (SSet.Subcomplex.range (nerveMap j)) :
      ((Δ[m] : SSet.{0}) ⊗ nerve D).Subcomplex).ι ≫ snd _ _ ≫ nerveMap G) F)
    (t : NerveSection (nerveMap G) F) (ht : t.IsLeftExtended j)
    (htb : ∀ {k : SimplexCategoryᵒᵖ} (x : (nerve D).obj k)
      (h : (ofChains m).app k ((nerveMap (NerveSplit.atBottom m)).app k x) ∈
        (∂Δ[m].unionProd (SSet.Subcomplex.range (nerveMap j))).obj k),
      HEq (t.app x) (b.app ⟨_, h⟩)) :
    ∃ s : NerveSection (snd (Δ[m] : SSet.{0}) (nerve D) ≫ nerveMap G) F,
      ∀ {k : SimplexCategoryᵒᵖ} (y : ((∂Δ[m].unionProd (SSet.Subcomplex.range (nerveMap j)) :
        ((Δ[m] : SSet.{0}) ⊗ nerve D).Subcomplex) : SSet).obj k), s.app y.1 = b.app y := by
  let S : ((Δ[m] : SSet.{0}) ⊗ nerve D).Subcomplex :=
    ∂Δ[m].unionProd (SSet.Subcomplex.range (nerveMap j))
  have hS : ∀ {k : SimplexCategoryᵒᵖ} (z : (nerve (Fin (m + 1) × D)).obj k),
      z ∈ (NerveSplit.frame m j).obj k → (ofChains m).app k z ∈ S.obj k := fun {k} z hz ↦ by
    obtain ⟨i, hi⟩ | h := hz
    · refine Or.inr ⟨fun hs ↦ ?_, trivial⟩
      obtain ⟨l, hl⟩ := hs i
      exact hi l hl
    · obtain ⟨w, hw⟩ := exists_chain_eq j
        (show ComposableArrows D k.unop.len from (nerveMap (CategoryTheory.Prod.snd _ D)).app k z)
        fun l ↦ h l
      exact Or.inl ⟨trivial, w, hw⟩
  have hS' : ∀ {k : SimplexCategoryᵒᵖ} (y : ((Δ[m] : SSet.{0}) ⊗ nerve D).obj k),
      y ∈ S.obj k → (toChains m).app k y ∈ (NerveSplit.frame m j).obj k := fun {k} y hy ↦ by
    obtain ⟨-, w, hw⟩ | ⟨h, -⟩ := hy
    · refine Or.inr fun l ↦ ?_
      show (show ComposableArrows D k.unop.len from y.2).obj l ∈ Set.range j.obj
      exact ⟨_, Functor.congr_obj hw l⟩
    · obtain ⟨i, hi⟩ := not_forall.1 h
      exact Or.inl ⟨i, fun l e ↦ hi ⟨l, e⟩⟩
  let φ : (NerveSplit.frame m j : SSet) ⟶ (S : SSet) :=
    SSet.Subcomplex.lift ((NerveSplit.frame m j).ι ≫ ofChains m)
      (by rintro k _ ⟨z, rfl⟩; exact hS _ z.2)
  obtain ⟨s', hs'⟩ := NerveSplit.exists_extension_product (k := m) hF hm (b.pullback φ) t ht
    fun x ↦ htb x _
  refine ⟨s'.pullback (toChains m), fun {k} y ↦ eq_of_heq ?_⟩
  exact (heq_of_eq (hs' ⟨_, hS' y.1 y.2⟩)).trans
    (app_congr_heq b (Subtype.ext (ofChains_toChains y.1)))

/-- Left extensions with parameters exist. -/
theorem exists_leftExtension (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (j : D₀ ⥤ D) [j.Full] [j.Faithful] (hj : Function.Injective j.obj) {A B : SSet.{0}} (i : A ⟶ B)
    [Mono i] (sA : NerveSection (fst (nerve D) A ≫ nerveMap G) F)
    (sB : NerveSection ((nerveMap j ▷ B) ≫ fst (nerve D) B ≫ nerveMap G) F)
    (hAB : ∀ {m} (x : (nerve D₀ ⊗ A).obj m), HEq (sA.app ((nerveMap j ▷ A).app m x))
      (sB.app ((nerve D₀ ◁ i).app m x)))
    (hA : ∀ a : A _⦋0⦌, (sA.pullback (lift (𝟙 _) (SSet.const a))).IsLeftExtended j)
    (hB : ∀ b : B _⦋0⦌, ∃ t : NerveSection (nerveMap G) F, t.IsLeftExtended j ∧
      ∀ {m} (x : (nerve D₀).obj m), HEq (t.app ((nerveMap j).app m x))
        (sB.app ((lift (𝟙 _) (SSet.const b) : nerve D₀ ⟶ nerve D₀ ⊗ B).app m x))) :
    ∃ s : NerveSection (fst (nerve D) B ≫ nerveMap G) F,
      (∀ {m} (x : (nerve D ⊗ A).obj m), HEq (s.app ((nerve D ◁ i).app m x)) (sA.app x)) ∧
      (∀ {m} (x : (nerve D₀ ⊗ B).obj m), HEq (s.app ((nerveMap j ▷ B).app m x)) (sB.app x)) ∧
      ∀ b : B _⦋0⦌, (s.pullback (lift (𝟙 _) (SSet.const b))).IsLeftExtended j := by
  classical
  have hinj : ∀ {m} {x x' : A.obj m}, i.app m x = i.app m x' → x = x' := fun h ↦
    (mono_iff_injective _).1 inferInstance h
  have hjinj : ∀ {m : SimplexCategoryᵒᵖ} {x x' : (nerve D₀).obj m},
      (nerveMap j).app m x = (nerveMap j).app m x' → x = x' := fun {m x x'} h ↦
    NerveSplit.eq_of_comp_faithful (G := j) (fun l ↦ hj (Functor.congr_obj h l)) h
  have hvert : ∀ b : B _⦋0⦌, ∃ t : NerveSection (nerveMap G) F, t.IsLeftExtended j ∧
      (∀ {m} (x : (nerve D₀).obj m), HEq (t.app ((nerveMap j).app m x))
        (sB.app ((lift (𝟙 _) (SSet.const b) : nerve D₀ ⟶ nerve D₀ ⊗ B).app m x))) ∧
      ∀ (a : A _⦋0⦌), i.app _ a = b → ∀ {m} (x : (nerve D).obj m),
        HEq (t.app x) (sA.app ((lift (𝟙 _) (SSet.const a) : nerve D ⟶ nerve D ⊗ A).app m x)) := by
    intro b
    by_cases h : ∃ a, i.app _ a = b
    · obtain ⟨a, rfl⟩ := h
      refine ⟨sA.pullback (lift (𝟙 _) (SSet.const a)), hA a, fun {m} x ↦ ?_, fun a' ha' {m} x ↦ ?_⟩
      · refine HEq.trans (hAB (x, (SSet.const a : nerve D₀ ⟶ A).app m x)) (app_congr_heq sB ?_)
        refine Prod.ext rfl ?_
        exact NatTrans.naturality_apply i (m.unop.const ⦋0⦌ 0).op a
      · rw [hinj ha']
        rfl
    · obtain ⟨t, ht, ht'⟩ := hB b
      exact ⟨t, ht, fun x ↦ ht' x, fun a ha ↦ absurd ⟨a, ha⟩ h⟩
  choose tb htb htb₀ htbA using hvert
  let κ := Option (Option (B _⦋0⦌))
  let Y : κ → SSet.{0}
    | none => nerve D ⊗ A
    | some none => nerve D₀ ⊗ B
    | some (some _) => nerve D
  let φ : ∀ o, Y o ⟶ B ⊗ nerve D
    | none => lift (snd _ _ ≫ i) (fst _ _)
    | some none => lift (snd _ _) (fst _ _ ≫ nerveMap j)
    | some (some b) => lift (SSet.const b) (𝟙 _)
  let t : ∀ o, NerveSection (φ o ≫ snd B (nerve D) ≫ nerveMap G) F
    | none => sA
    | some none => sB
    | some (some b) => tb b
  let A' : B.Subcomplex := SSet.Subcomplex.range i ⊔ B.skeleton 1
  let K : (nerve D).Subcomplex := SSet.Subcomplex.range (nerveMap j)
  have hab : ∀ {m} (x : (nerve D ⊗ A).obj m) (z : (nerve D₀ ⊗ B).obj m),
      (φ none).app m x = (φ (some none)).app m z → HEq (sA.app x) (sB.app z) := fun {m} x z e ↦ by
    refine (app_congr_heq sA (Prod.ext (congrArg Prod.snd e :) rfl :
      x = (nerveMap j ▷ A).app m (z.1, x.2))).trans ((hAB (z.1, x.2)).trans (app_congr_heq sB ?_))
    exact Prod.ext rfl (congrArg Prod.fst e :)
  have hav : ∀ {m} (x : (nerve D ⊗ A).obj m) (b : B _⦋0⦌) (y : (nerve D).obj m),
      (φ none).app m x = (φ (some (some b))).app m y → HEq (sA.app x) ((tb b).app y) := by
    intro m x b y e
    let a := A.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x.2
    have e₁ : i.app m x.2 = (SSet.const b : nerve D ⟶ B).app m y := congrArg Prod.fst e
    have ha : i.app _ a = b := (NatTrans.naturality_apply i _ x.2).trans
      ((congrArg (B.map _) e₁).trans (const_map_vertex b y))
    refine ((htbA b a ha y).trans (app_congr_heq sA ?_)).symm
    refine Prod.ext (congrArg Prod.snd e :).symm (hinj ?_)
    refine (NatTrans.naturality_apply i _ a).trans (Eq.trans ?_ e₁.symm)
    exact congrArg (B.map _) ha
  have hbv : ∀ {m} (z : (nerve D₀ ⊗ B).obj m) (b : B _⦋0⦌) (y : (nerve D).obj m),
      (φ (some none)).app m z = (φ (some (some b))).app m y →
        HEq (sB.app z) ((tb b).app y) := fun {m} z b y e ↦ by
    refine HEq.symm (((app_congr_heq (tb b) (congrArg Prod.snd e :).symm).trans
      (htb₀ b z.1)).trans (app_congr_heq sB ?_))
    exact Prod.ext rfl (congrArg Prod.fst e :).symm
  obtain ⟨s₀, hs₀⟩ := exists_of_cover (p := snd B (nerve D) ≫ nerveMap G) (F := F) φ
    (Q := A'.unionProd K)
    (fun o {m} y ↦ match o, y with
      | none, y => Or.inr ⟨Or.inl ⟨y.2, rfl⟩, trivial⟩
      | some none, y => Or.inl ⟨trivial, y.1, rfl⟩
      | some (some b), y => Or.inr ⟨Or.inr ((B.skeleton 1).map _ (SSet.mem_skeleton _ _
          Nat.zero_lt_one)), trivial⟩)
    (fun {m} z hz ↦ by
      obtain ⟨-, w, hw⟩ | ⟨⟨a, ha⟩ | h, -⟩ := hz
      · exact ⟨some none, (w, z.1), Prod.ext rfl hw⟩
      · exact ⟨none, (z.2, a), Prod.ext ha rfl⟩
      · obtain ⟨b, hb⟩ := exists_eq_const (X := nerve D) h z.2
        exact ⟨some (some b), z.2, Prod.ext hb.symm rfl⟩)
    t (fun o o' {m} y y' e ↦ match o, o', y, y', e with
      | none, none, y, y', e => app_congr_heq sA
          (Prod.ext (congrArg Prod.snd e :) (hinj (congrArg Prod.fst e :)))
      | none, some none, y, y', e => hab y y' e
      | none, some (some b), y, y', e => hav y b y' e
      | some none, none, y, y', e => (hab y' y e.symm).symm
      | some none, some none, y, y', e => app_congr_heq sB
          (Prod.ext (hjinj (congrArg Prod.snd e :)) (congrArg Prod.fst e :))
      | some none, some (some b), y, y', e => hbv y b y' e
      | some (some b), none, y, y', e => (hav y' b y e.symm).symm
      | some (some b), some none, y, y', e => (hbv y' b y e.symm).symm
      | some (some b), some (some b'), y, y', e => by
        obtain rfl : b = b' := (const_map_vertex b y).symm.trans
          ((congrArg (B.map _) (congrArg Prod.fst e :)).trans (const_map_vertex b' y'))
        exact app_congr_heq (tb b) (congrArg Prod.snd e :))
  obtain ⟨T, hT, -⟩ := exists_extension_cells (A := A') (K := K)
    (r := snd B (nerve D) ≫ nerveMap G) s₀ (fun _ _ ↦ True) fun m x _ hxA c hc ↦ by
      have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
        subst h
        exact hxA (Or.inr (SSet.mem_skeleton _ _ Nat.zero_lt_one))
      let b₀ : B _⦋0⦌ := B.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op x
      obtain ⟨s, hs⟩ := exists_extension_simplex (G := G) (F := F) hF j hm c (tb b₀) (htb b₀)
        fun {k} z h ↦ by
          have e : (cellHom (nerve D) x).app k
              ((ofChains m).app k ((nerveMap (NerveSplit.atBottom m)).app k z)) =
              (φ (some (some b₀))).app k z := by
            refine Prod.ext ?_ rfl
            show B.map _ x = B.map _ (B.map _ x)
            rw [← B.map_comp_apply, ← op_comp]
            exact congrArg (fun f ↦ B.map f.op x) (SimplexCategory.Hom.ext _ _ rfl)
          have h' : (cellHom (nerve D) x).app k _ ∈ (A'.unionProd K).obj k :=
            Set.mem_of_eq_of_mem e (Or.inr ⟨Or.inr ((B.skeleton 1).map _
              (SSet.mem_skeleton _ _ Nat.zero_lt_one)), trivial⟩)
          exact ((heq_of_eq (hs₀ (some (some b₀)) z)).symm.trans
            (app_congr_heq s₀ (Subtype.ext e.symm))).trans (heq_of_eq (hc ⟨_, h⟩ h').symm)
      exact ⟨s, trivial, fun y ↦ hs y⟩
  have hT' : ∀ o {m} (y : (Y o).obj m), HEq (T.app ((φ o).app m y)) ((t o).app y) := fun o {m} y ↦
    (heq_of_eq (hT ⟨_, _⟩)).trans (heq_of_eq (hs₀ o y))
  refine ⟨T.pullback (lift (snd (nerve D) B) (fst (nerve D) B)), fun x ↦ hT' none x,
    fun x ↦ hT' (some none) x, fun b ↦ ?_⟩
  have hb : (T.pullback (lift (snd (nerve D) B) (fst (nerve D) B))).pullback
      (lift (𝟙 _) (SSet.const b)) = tb b :=
    NerveSection.ext (funext fun m ↦ funext fun y ↦ eq_of_heq (hT' (some (some b)) y))
  exact hb ▸ htb b

end Canon.NerveSection
