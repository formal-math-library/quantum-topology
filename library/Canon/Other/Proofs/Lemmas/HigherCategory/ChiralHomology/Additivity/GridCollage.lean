import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.GridSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence
import Mathlib.AlgebraicTopology.Quasicategory.StrictSegal
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# The collage of partial grids and little discs

In the opposite category of little discs, the collage of partial grids has as simplices the
simplices of little discs with a chain of partial grids below their first vertices, the others
being pure discs. It is a quasicategory; its vertices are partial grids and finite sets of discs,
and its slice over `m` discs on the partial grids is the slice of arrows from `m` discs into
partial grids.

## Main definitions

* `Canon.PartialGrid.collage`, with `gridsIncl`, `discsIncl` and `levelsIncl`
* `Canon.PartialGrid.fromGridSlice`

## Main results

* `Canon.PartialGrid.quasicategory_collage`
* `Canon.PartialGrid.isIso_fromGridSlice`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon

namespace PartialGrid

open CategoryTheory.WithTerminal (incl)

variable {n : ℕ}

/-- A chain none of whose objects is the added one is a chain in the category. -/
theorem exists_comp_incl {C : Type} [SmallCategory C] {J : Type} [Category J]
    (F : J ⥤ WithTerminal C) (h : ∀ j, F.obj j ≠ WithTerminal.star) : ∃ G : J ⥤ C,
    G ⋙ incl = F := by
  have hof : ∀ j, ∃ X : C, incl.obj X = F.obj j := fun j ↦ by
    rcases hj : F.obj j with X | _
    · exact ⟨X, rfl⟩
    · exact absurd hj (h j)
  choose X hX using hof
  refine ⟨{
    obj := X
    map := fun f ↦ (incl : C ⥤ WithTerminal C).preimage
      (eqToHom (hX _) ≫ F.map f ≫ eqToHom (hX _).symm)
    map_id := fun j ↦ incl.map_injective (by simp)
    map_comp := fun f g ↦ incl.map_injective (by simp) }, ?_⟩
  exact CategoryTheory.Functor.ext hX fun i j f ↦ (incl : C ⥤ WithTerminal C).map_preimage _

/-- Chains in a category are determined by their chains in the category with the added object. -/
theorem eq_of_comp_incl_eq {C : Type} [SmallCategory C] {J : Type} [Category J] {F G : J ⥤ C}
    (h : F ⋙ incl = G ⋙ incl) : F = G :=
  CategoryTheory.Functor.hext (fun j ↦ WithTerminal.of.inj (Functor.congr_obj h j))
    fun _ _ f ↦ Functor.hcongr_hom h f

variable (n) in
/-- The nerve of the opposite category of little discs. -/
noncomputable abbrev opDiscs : SSet.{0} :=
  SimplicialNerve (ForgetEnrichment SSet.{0} (LittleDiscs n)ᵒᵖ)

variable (n) in
/-- The collage of partial grids and little discs. -/
noncomputable def collage :
    (opDiscs n ⊗ nerve (WithTerminal (PartialGrid n)ᵒᵖ)).Subcomplex where
  obj m := {x | ∀ (a : SimplexCategory) (g : a ⟶ m.unop)
    (τ : (nerve (PartialGrid n)ᵒᵖ).obj (op a)),
      (nerve (WithTerminal (PartialGrid n)ᵒᵖ)).map g.op x.2 =
        (nerveMap incl).app (op a) τ →
      (opDiscs n).map g.op x.1 = (toLittleDiscs n).op.ofNerve.app (op a) τ}
  map {m m'} f x hx a g τ h := by
    refine ((opDiscs n).map_comp_apply f g.op x.1).symm.trans (hx a (g ≫ f.unop) τ ?_)
    exact ((nerve _).map_comp_apply f g.op x.2).trans h

variable (n) in
/-- Partial grids in the collage. -/
noncomputable def gridsIncl : nerve (PartialGrid n)ᵒᵖ ⟶ (collage n : SSet.{0}) :=
  SSet.Subcomplex.lift
    (CartesianMonoidalCategory.lift (toLittleDiscs n).op.ofNerve (nerveMap incl)) (by
      rintro m - ⟨τ, rfl⟩ a g τ' h
      obtain rfl : τ' = (nerve (PartialGrid n)ᵒᵖ).map g.op τ :=
        (eq_of_comp_incl_eq (C := (PartialGrid n)ᵒᵖ)
          ((NatTrans.naturality_apply (nerveMap incl) g.op τ).trans h)).symm
      exact (NatTrans.naturality_apply (toLittleDiscs n).op.ofNerve g.op τ).symm)

variable (n) in
/-- Little discs in the collage. -/
noncomputable def discsIncl : opDiscs n ⟶ (collage n : SSet.{0}) :=
  SSet.Subcomplex.lift
    (CartesianMonoidalCategory.lift (𝟙 _)
      { app := fun _ ↦ ↾fun _ ↦ (Functor.const _).obj WithTerminal.star
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }) (by
      rintro m - ⟨z, rfl⟩ a g τ h
      exact absurd (Functor.congr_obj h (0 : Fin (a.len + 1))) (fun e ↦ nomatch e))

/-- The arrows to the added object. -/
def toStar (C : Type) [SmallCategory C] :
    (incl : C ⥤ WithTerminal C) ⟶ (Functor.const C).obj .star where
  app _ := WithTerminal.starTerminal.from _
  naturality _ _ _ := WithTerminal.starTerminal.hom_ext _ _

/-- A category at level `0` and the added object at level `1`. -/
def levels (C : Type) [SmallCategory C] : C × Fin 2 ⥤ WithTerminal C :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (toStar C)).flip

theorem level_eq_zero_of_ne_star {C : Type} [SmallCategory C] (x : C × Fin 2)
    (h : (levels C).obj x ≠ .star) : x.2 = 0 := by
  obtain ⟨X, i⟩ := x
  fin_cases i
  · rfl
  · exact absurd rfl h

/-- A chain at level `0` is the chain in the category. -/
theorem eq_fst_of_comp_levels {C : Type} [SmallCategory C] {J : Type} [Category J]
    (F : J ⥤ C × Fin 2) {G : J ⥤ C} (e : F ⋙ levels C = G ⋙ incl) :
    G = F ⋙ CategoryTheory.Prod.fst _ _ := by
  have h₀ : ∀ j, (F.obj j).2 = 0 := fun j ↦ level_eq_zero_of_ne_star _ fun hj ↦
    nomatch (Functor.congr_obj e j).symm.trans hj
  refine eq_of_comp_incl_eq (e.symm.trans ?_)
  refine CategoryTheory.Functor.hext (fun j ↦ ?_) fun i j f ↦ ?_
  · show (levels C).obj ((F.obj j).1, (F.obj j).2) = _
    rw [h₀ j]
    rfl
  · have key : ∀ {x y : C × Fin 2} (g : x ⟶ y), x.2 = 0 → y.2 = 0 →
        (levels C).map g ≍ (incl : C ⥤ WithTerminal C).map g.1 := by
      rintro ⟨X, a⟩ ⟨Y, b⟩ g rfl rfl
      exact heq_of_eq ((congrArg (incl.map g.1 ≫ ·)
        (congrArg (fun u ↦ NatTrans.app u Y)
          ((ComposableArrows.mk₁ (toStar C)).map_id (0 : Fin 2)))).trans (Category.comp_id _))
    exact key (F.map f) (h₀ i) (h₀ j)

variable (n) in
/-- Chains of partial grids at two levels in the collage, pure discs at level `1`. -/
noncomputable def levelsIncl :
    nerve ((PartialGrid n)ᵒᵖ × Fin 2) ⟶ (collage n : SSet.{0}) :=
  SSet.Subcomplex.lift (CartesianMonoidalCategory.lift
    (nerveMap (CategoryTheory.Prod.fst _ _) ≫ (toLittleDiscs n).op.ofNerve)
    (nerveMap (levels (PartialGrid n)ᵒᵖ))) (by
      rintro m - ⟨x, rfl⟩ a g τ h
      let x' : ComposableArrows ((PartialGrid n)ᵒᵖ × Fin 2) a.len := (nerve _).map g.op x
      obtain rfl : τ = x' ⋙ CategoryTheory.Prod.fst _ _ :=
        eq_fst_of_comp_levels x' ((NatTrans.naturality_apply (nerveMap (levels _)) g.op x).trans h)
      exact ((NatTrans.naturality_apply (toLittleDiscs n).op.ofNerve g.op
        (x ⋙ CategoryTheory.Prod.fst _ _)).symm :))

/-- The collage is a quasicategory. -/
instance quasicategory_collage : SSet.Quasicategory (collage n : SSet.{0}) :=
  SSet.quasicategory_of_filler _ fun k i σ₀ h₀ hk ↦ by
    obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling h₀ hk (σ₀ ≫ (collage n).ι)
    let x : (opDiscs n ⊗ nerve (WithTerminal (PartialGrid n)ᵒᵖ)).obj (op ⦋k + 2⦌) :=
      SSet.yonedaEquiv σ
    have hx : ∀ j (h : j ≠ i), (σ₀.app _ (SSet.horn.face i j h)).1 =
        (opDiscs n ⊗ nerve (WithTerminal (PartialGrid n)ᵒᵖ)).δ j x := fun j h ↦ by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) _).trans ?_
      refine Eq.trans (congrArg (σ.app _) ?_)
        (NatTrans.naturality_apply σ (SimplexCategory.δ j).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
      refine SSet.stdSimplex.objEquiv.injective ?_
      ext z : 3
      rfl
    by_cases hstar : (x.2 : ComposableArrows _ (k + 2)).obj (Fin.last _) = WithTerminal.star
    · refine ⟨⟨x, fun a g τ h ↦ ?_⟩, fun j hj ↦ Subtype.ext (hx j hj).symm⟩
      have hl : ∀ l, g.toOrderHom l ≠ Fin.last _ := fun l e ↦ by
        have := Functor.congr_obj h l
        change (x.2 : ComposableArrows _ (k + 2)).obj (g.toOrderHom l) = _ at this
        rw [e, hstar] at this
        exact nomatch this
      have hj : Fin.last (k + 2) ≠ i := hk.ne'
      obtain ⟨g', rfl⟩ : ∃ g' : a ⟶ ⦋k + 1⦌, g' ≫ SimplexCategory.δ (Fin.last _) = g :=
        ⟨_, SimplexCategory.factor_δ_spec g _ hl⟩
      have hm := (σ₀.app _ (SSet.horn.face i _ hj)).2 a g' τ (by
        rw [hx _ hj]
        exact ((nerve _).map_comp_apply (SimplexCategory.δ (Fin.last _)).op g'.op x.2).symm.trans h)
      rw [hx _ hj] at hm
      exact ((opDiscs n).map_comp_apply (SimplexCategory.δ (Fin.last _)).op g'.op x.1).trans hm
    · obtain ⟨τ, hτ⟩ := exists_comp_incl (x.2 : ComposableArrows _ (k + 2)) fun j hj ↦ hstar
        (match e : (x.2 : ComposableArrows _ (k + 2)).obj (Fin.last _) with
          | .star => rfl
          | .of X => by
            have f := (x.2 : ComposableArrows _ (k + 2)).map (homOfLE (Fin.le_last j))
            rw [hj, e] at f
            exact PEmpty.elim f)
      refine ⟨(gridsIncl n).app _ τ, fun j h ↦ Subtype.ext ?_⟩
      refine Eq.trans ?_ (hx j h).symm
      have hm := (σ₀.app _ (SSet.horn.face i j h)).2 ⦋k + 1⦌ (𝟙 _)
        ((nerve (PartialGrid n)ᵒᵖ).δ j τ) (by
          rw [hx j h]
          refine ((nerve _).map_id_apply _ _).trans ?_
          exact (congrArg ((nerve (WithTerminal (PartialGrid n)ᵒᵖ)).δ j) hτ.symm).trans
            (NatTrans.naturality_apply (nerveMap incl) (SimplexCategory.δ j).op τ).symm)
      rw [hx j h, op_id, (opDiscs n).map_id_apply] at hm
      refine Prod.ext ?_ ?_
      · exact ((NatTrans.naturality_apply (toLittleDiscs n).op.ofNerve
          (SimplexCategory.δ j).op τ).symm.trans hm.symm)
      · exact congrArg ((nerve (WithTerminal (PartialGrid n)ᵒᵖ)).δ j) hτ

/-- The vertices of partial grids. -/
def IsGrid (x : (collage n : SSet.{0}) _⦋0⦌) : Prop :=
  (x.1.2 : ComposableArrows (WithTerminal (PartialGrid n)ᵒᵖ) 0).obj 0 ≠ WithTerminal.star

/-- A simplex all whose vertices are partial grids is one of partial grids. -/
theorem exists_gridsIncl {a : SimplexCategoryᵒᵖ} (σ : (collage n : SSet.{0}).obj a)
    (h : ∀ j, (σ.1.2 : ComposableArrows (WithTerminal (PartialGrid n)ᵒᵖ) a.unop.len).obj j ≠
      WithTerminal.star) : ∃ τ, (gridsIncl n).app a τ = σ := by
  obtain ⟨τ, hτ⟩ := exists_comp_incl _ h
  refine ⟨τ, Subtype.ext (Prod.ext ?_ hτ)⟩
  have := σ.2 a.unop (𝟙 _) τ (((nerve _).map_id_apply _ _).trans hτ.symm)
  rw [op_id, (opDiscs n).map_id_apply] at this
  exact this.symm

section Slice

open RelativeExtension RelativeJoin

variable {m : SegalGamma}

/-- The positions of a chain followed by one more vertex. -/
def appendPositions (k : ℕ) : Fin (k + 1 + 1) ⥤ Fin (k + 1) × Fin 2 :=
  (Monotone.functor (f := fun i : Fin (k + 1 + 1) ↦ (⟨min (i : ℕ) k,
      Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (k + 1))) fun i j h ↦
        Fin.le_def.2 (min_le_min_right k (Fin.le_def.1 h))).prod'
    (Monotone.functor (f := fun i : Fin (k + 1 + 1) ↦ if (i : ℕ) ≤ k then (0 : Fin 2) else 1)
      fun i j h ↦ by
        have := Fin.le_def.1 h
        dsimp only
        split_ifs with h₁ h₂ h₂
        exacts [le_rfl, Fin.zero_le _, absurd (this.trans h₂) h₁, le_rfl])

/-- A chain followed by the added object. -/
def appendStar {C : Type} [SmallCategory C] {k : ℕ} (τ : ComposableArrows C k) :
    ComposableArrows (WithTerminal C) (k + 1) :=
  appendPositions k ⋙ τ.prod (𝟭 (Fin 2)) ⋙ levels C

theorem appendStar_obj_of_le {C : Type} [SmallCategory C] {k : ℕ} (τ : ComposableArrows C k)
    {i : Fin (k + 1 + 1)} (h : (i : ℕ) ≤ k) :
    (appendStar τ).obj i = .of (τ.obj ⟨i, Nat.lt_succ_of_le h⟩) := by
  show (levels C).obj (τ.obj ⟨min (i : ℕ) k, _⟩, if (i : ℕ) ≤ k then (0 : Fin 2) else 1) = _
  rw [if_pos h]
  exact congrArg (fun j ↦ WithTerminal.of (τ.obj j)) (Fin.ext (min_eq_left h))

theorem appendStar_obj_last {C : Type} [SmallCategory C] {k : ℕ} (τ : ComposableArrows C k) :
    (appendStar τ).obj (Fin.last _) = .star := by
  show (levels C).obj (_, if ((Fin.last (k + 1) : Fin (k + 1 + 1)) : ℕ) ≤ k then (0 : Fin 2)
    else 1) = _
  rw [if_neg (by simp)]
  rfl

/-- Before the added object the chain is the given one. -/
theorem initialFace_appendStar {C : Type} [SmallCategory C] {k : ℕ} (τ : ComposableArrows C k) :
    (SSet.overVertex.initialFace ⦋k⦌).toOrderHom.monotone.functor ⋙ appendStar τ = τ ⋙ incl := by
  let F : Fin (k + 1) ⥤ C × Fin 2 :=
    (SSet.overVertex.initialFace ⦋k⦌).toOrderHom.monotone.functor ⋙ appendPositions k ⋙
      τ.prod (𝟭 (Fin 2))
  have h₀ : ∀ j, (F.obj j).2 = 0 := fun j ↦ if_pos (Nat.le_of_lt_succ j.isLt)
  obtain ⟨G, hG⟩ := exists_comp_incl (F ⋙ levels C) fun j e ↦ by
    have : (levels C).obj ((F.obj j).1, (F.obj j).2) = .star := e
    rw [h₀ j] at this
    exact nomatch this
  refine hG.symm.trans (congrArg (· ⋙ incl) ((eq_fst_of_comp_levels F hG.symm).trans ?_))
  have hj : ∀ j : Fin (k + 1), (⟨min (j : ℕ) k, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
      Fin (k + 1)) = j := fun j ↦ Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))
  refine CategoryTheory.Functor.hext (fun j ↦ congrArg τ.obj (hj j)) fun i j f ↦ ?_
  have key : ∀ {p p' q q' : Fin (k + 1)} (u : p ⟶ q) (u' : p' ⟶ q'),
      p = p' → q = q' → τ.map u ≍ τ.map u' := by
    rintro p _ q _ u u' rfl rfl
    rw [Subsingleton.elim u u']
  exact key _ _ (hj i) (hj j)

/-- Chains ending at the added object are known by their chains before it. -/
theorem eq_appendStar {C : Type} [SmallCategory C] {k : ℕ}
    (c : ComposableArrows (WithTerminal C) (k + 1)) (τ : ComposableArrows C k)
    (hl : c.obj (Fin.last _) = .star)
    (h : (SSet.overVertex.initialFace ⦋k⦌).toOrderHom.monotone.functor ⋙ c = τ ⋙ incl) :
    c = appendStar τ := by
  have hobj : ∀ i, c.obj i = (appendStar τ).obj i := fun i ↦ by
    by_cases hi : (i : ℕ) ≤ k
    · rw [appendStar_obj_of_le τ hi]
      exact Functor.congr_obj h ⟨i, Nat.lt_succ_of_le hi⟩
    · obtain rfl : i = Fin.last _ :=
        Fin.ext (by have := i.isLt; rw [Fin.val_last]; omega)
      rw [hl, appendStar_obj_last]
  refine CategoryTheory.Functor.hext hobj fun i j f ↦ ?_
  by_cases hj : (j : ℕ) ≤ k
  · exact Functor.hcongr_hom (h.trans (initialFace_appendStar τ).symm)
      (homOfLE (show (⟨i, Nat.lt_succ_of_le
        ((Fin.le_def.1 f.le).trans hj)⟩ : Fin (k + 1)) ≤ ⟨j, Nat.lt_succ_of_le hj⟩ from
          Fin.le_def.2 (Fin.le_def.1 f.le)))
  · obtain rfl : j = Fin.last _ := Fin.ext (by have := j.isLt; rw [Fin.val_last]; omega)
    have key : ∀ {a b : WithTerminal C} (_ : a = b) {a' b' : WithTerminal C} (_ : a' = b')
        (_ : b' = .star) (u : a ⟶ a') (v : b ⟶ b'), u ≍ v := by
      rintro a _ rfl a' _ rfl rfl u v
      rw [WithTerminal.starTerminal.hom_ext u v]
    exact key (hobj i) (hobj _) (appendStar_obj_last τ) _ _

theorem appendStar_mem {k : ℕ} {z : (opDiscs n) _⦋k + 1⦌}
    {τ : ComposableArrows (PartialGrid n)ᵒᵖ k}
    (h : (opDiscs n).map (SSet.overVertex.initialFace ⦋k⦌).op z =
      (toLittleDiscs n).op.ofNerve.app (op ⦋k⦌) τ) :
    (z, appendStar τ) ∈ (collage n).obj (op ⦋k + 1⦌) := fun a g τ' e ↦ by
  have hl : ∀ l, (g.toOrderHom l : ℕ) ≤ k := fun l ↦ by
    by_contra hlt
    have e' : (appendStar τ).obj (g.toOrderHom l) = .of (τ'.obj l) := Functor.congr_obj e l
    rw [show (g.toOrderHom l : Fin (k + 1 + 1)) = Fin.last (k + 1) from Fin.ext (by
      have : (g.toOrderHom l : ℕ) < k + 1 + 1 := (g.toOrderHom l).isLt
      show (g.toOrderHom l : ℕ) = k + 1
      omega), appendStar_obj_last] at e'
    exact nomatch e'
  let g' : a ⟶ ⦋k⦌ := SimplexCategory.Hom.mk
    ⟨fun l ↦ (⟨g.toOrderHom l, Nat.lt_succ_of_le (hl l)⟩ : Fin (k + 1)),
      fun l l' hll ↦ Fin.le_def.2 (Fin.le_def.1 (g.toOrderHom.monotone hll))⟩
  have hg : g' ≫ SSet.overVertex.initialFace ⦋k⦌ = g := SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ ↦ Fin.ext rfl))
  obtain rfl : τ' = (nerve _).map g'.op τ := by
    refine eq_of_comp_incl_eq (e.symm.trans (Eq.trans ?_
      (congrArg (g'.toOrderHom.monotone.functor ⋙ ·) (initialFace_appendStar τ))))
    rfl
  rw [← hg, op_comp, (opDiscs n).map_comp_apply, h]
  exact (NatTrans.naturality_apply (toLittleDiscs n).op.ofNerve g'.op τ).symm

variable (n m) in
/-- A set of discs as a vertex of the collage in a larger universe. -/
noncomputable abbrev discsPoint : (SSet.uliftFunctor.{u, 0}.obj (collage n : SSet.{0})) _⦋0⦌ :=
  ⟨(discsIncl n).app _ (discsVertex n m)⟩

theorem map_appendStar {C : Type} [SmallCategory C] {a b : SimplexCategory} (g : b ⟶ a)
    (τ : ComposableArrows C a.len) :
    (nerve (WithTerminal C)).map (SSet.overVertex.extendLast g).op (appendStar τ) =
      appendStar (g.toOrderHom.monotone.functor ⋙ τ) := by
  refine eq_appendStar _ _ ?_ ?_
  · exact (congrArg (appendStar τ).obj (SSet.overVertex.extendLast_last g)).trans
      (appendStar_obj_last τ)
  · have h : (SSet.overVertex.initialFace ⦋b.len⦌).toOrderHom.monotone.functor ⋙
          (SSet.overVertex.extendLast g).toOrderHom.monotone.functor =
        g.toOrderHom.monotone.functor ⋙
          (SSet.overVertex.initialFace ⦋a.len⦌).toOrderHom.monotone.functor :=
      CategoryTheory.Functor.ext (fun l ↦ SSet.overVertex.extendLast_castSucc g l)
        fun _ _ _ ↦ Subsingleton.elim _ _
    exact (congrArg (fun F ↦ F ⋙ appendStar τ) h).trans
      (congrArg (fun F ↦ g.toOrderHom.monotone.functor ⋙ F) (initialFace_appendStar τ))

variable (n m) in
/-- An arrow into a chain of partial grids as a simplex of the collage. -/
noncomputable def joinSimplex {a : SimplexCategoryᵒᵖ} (x : (gridSlice n m : SSet.{0}).obj a) :
    (collage n : SSet.{0}).obj (op (joinObj 0 a.unop)) :=
  ⟨(x.1.1.1, appendStar x.1.2), appendStar_mem x.2⟩

theorem map_rightIncl_joinSimplex {a : SimplexCategoryᵒᵖ}
    (x : (gridSlice n m : SSet.{0}).obj a) :
    (collage n : SSet.{0}).map (rightIncl 0 a.unop).op (joinSimplex n m x) =
      (discsIncl n).app _ (discsVertex n m) := by
  rw [rightIncl_zero_eq_const]
  exact Subtype.ext (Prod.ext x.1.1.2 (ComposableArrows.ext₀ (appendStar_obj_last _)))

theorem isGrid_joinSimplex {a : SimplexCategoryᵒᵖ} (x : (gridSlice n m : SSet.{0}).obj a)
    (i : Fin (a.unop.len + 1)) :
    IsGrid ((collage n : SSet.{0}).map (vertexMap (RelativeJoin.left (n := 0) i)).op
      (joinSimplex n m x)) := fun e ↦
  nomatch (appendStar_obj_of_le x.1.2 (i := RelativeJoin.left (n := 0) i)
    (Nat.le_of_lt_succ i.isLt)).symm.trans e

theorem map_joinSimplex {a b : SimplexCategoryᵒᵖ} (g : a ⟶ b)
    (x : (gridSlice n m : SSet.{0}).obj a) :
    joinSimplex n m ((gridSlice n m : SSet.{0}).map g x) =
      (collage n : SSet.{0}).map (joinMap 0 g.unop).op (joinSimplex n m x) := by
  rw [joinMap_zero_eq_extendLast]
  exact Subtype.ext (Prod.ext rfl (map_appendStar g.unop x.1.2).symm)

variable (n m) in
/-- The arrows into partial grids as simplices of the collage over a set of discs. -/
noncomputable def fromGridSlice :
    SSet.uliftFunctor.{u, 0}.obj (gridSlice n m : SSet.{0}) ⟶
      overSimplex (fun v : (SSet.uliftFunctor.{u, 0}.obj (collage n : SSet.{0})) _⦋0⦌ ↦
        IsGrid v.down) (discsPoint.{u} n m) where
  app _ := ↾fun x ↦ ⟨⟨joinSimplex n m x.down⟩,
    congrArg ULift.up (map_rightIncl_joinSimplex x.down), fun i ↦ isGrid_joinSimplex x.down i⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (congrArg ULift.up (map_joinSimplex g x.down))

instance isIso_fromGridSlice : IsIso (fromGridSlice.{u} n m) := by
  have : ∀ a, IsIso ((fromGridSlice.{u} n m).app a) := fun a ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun x y h ↦ ?_, fun σ ↦ ?_⟩
    · have h' := congrArg (fun s ↦ s.1.down.1) h
      refine ULift.ext _ _ (Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h' :)) ?_))
      refine eq_of_comp_incl_eq ?_
      exact (initialFace_appendStar _).symm.trans ((congrArg (fun q ↦
        (SSet.overVertex.initialFace a.unop).toOrderHom.monotone.functor ⋙ q.2) h').trans
        (initialFace_appendStar _))
    · let c : ComposableArrows (WithTerminal (PartialGrid n)ᵒᵖ) (a.unop.len + 1) := σ.1.down.1.2
      obtain ⟨τ, hτ⟩ := exists_comp_incl
        ((SSet.overVertex.initialFace a.unop).toOrderHom.monotone.functor ⋙ c) fun i ↦ σ.2.2 i
      have hlast : c.obj (Fin.last _) = WithTerminal.star := by
        have h := congrArg (fun s ↦ (s.down.1.2 :
          ComposableArrows (WithTerminal (PartialGrid n)ᵒᵖ) 0).obj 0) σ.2.1
        rw [rightIncl_zero_eq_const] at h
        exact h
      have hz := σ.1.down.2 a.unop (SSet.overVertex.initialFace a.unop) τ hτ.symm
      refine ⟨⟨⟨(⟨σ.1.down.1.1, ?_⟩, τ), hz⟩⟩, Subtype.ext (ULift.ext _ _ (Subtype.ext
        (Prod.ext rfl (eq_appendStar c τ hlast hτ.symm).symm)))⟩
      have h := congrArg (fun s ↦ s.down.1.1) σ.2.1
      rw [rightIncl_zero_eq_const] at h
      exact h
  exact NatIso.isIso_of_isIso_app _

end Slice

end PartialGrid

end Canon
