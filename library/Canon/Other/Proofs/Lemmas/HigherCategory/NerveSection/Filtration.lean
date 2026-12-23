import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Attach
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Split

/-!
# Extending sections over a nerve cell by cell

Outside a subcomplex holding the chains of a full subcategory the nerve of a category is filtered
by the dimension of the nondegenerate chain at which a chain leaves the subcategory. Each step
attaches nerves of joins, so a section extends to the whole nerve as soon as the pushed forward
values on those joins extend.

## Main definitions

* `Canon.NerveSplit.Cell`, `Canon.NerveSplit.stage`

## Main results

* `Canon.NerveSplit.exists_stage_succ`, `Canon.NerveSplit.exists_section`
-/

open CategoryTheory Opposite Simplicial
open scoped CategoryTheory.Join

universe u

namespace Canon.NerveSplit

variable {E : Type} [SmallCategory E] (P₀ : ObjectProperty E)

/-- The nondegenerate chains starting outside the full subcategory. -/
abbrev Cell (n : ℕ) : Type :=
  {σ : (nerve E).nonDegenerate n // ¬P₀ (σ.1 : ComposableArrows E n).left}

variable {P₀}

/-- The chain of a cell. -/
abbrev Cell.chain {n : ℕ} (σ : Cell P₀ n) : ComposableArrows E n := σ.1.1

/-- The join attached along a cell. -/
abbrev Cell.source {n : ℕ} (σ : Cell P₀ n) : Type := Prefix P₀ σ.chain.left ⋆ Fin (n + 1)

/-- The attaching map of a cell. -/
abbrev Cell.map {n : ℕ} (σ : Cell P₀ n) : nerve σ.source ⟶ nerve E := nerveMap (glue P₀ σ.chain)

/-- The last point of the right side of a join receives a map from everywhere. -/
def toTop {C : Type} [SmallCategory C] {n : ℕ} :
    ∀ z : C ⋆ Fin (n + 1), z ⟶ Join.right (Fin.last n)
  | .left c => Join.edge c _
  | .right r => (Join.inclRight C (Fin (n + 1))).map (homOfLE (Fin.le_last r))

/-- The last point of the right side is terminal. -/
theorem eq_toTop {C : Type} [SmallCategory C] {n : ℕ} {z : C ⋆ Fin (n + 1)}
    (f : z ⟶ Join.right (Fin.last n)) : f = toTop z := by
  cases z with
  | left c => exact Subsingleton.elim (α := Join.left c ⟶ Join.right (Fin.last n)) _ _
  | right r => exact congrArg ULift.up (Subsingleton.elim (α := r ⟶ Fin.last n) f.down _)

variable (P₀) (P : (nerve E).Subcomplex)

/-- The subcomplex with the cells of dimension less than the given one attached. -/
def stage : ℕ → (nerve E).Subcomplex
  | 0 => P
  | n + 1 => stage n ⊔ ⨆ σ : Cell P₀ n, SSet.Subcomplex.range σ.map

variable {P₀}

/-- The stages increase. -/
theorem stage_mono {k n : ℕ} (h : k ≤ n) : stage P₀ P k ≤ stage P₀ P n :=
  monotone_nat_of_le_succ (fun _ ↦ le_sup_left) h

/-- The cells of smaller dimension lie in a stage. -/
theorem cell_mem_stage {k n : ℕ} (h : k < n) (σ : Cell P₀ k) {m : SimplexCategoryᵒᵖ}
    (y : (nerve σ.source).obj m) : σ.map.app m y ∈ (stage P₀ P n).obj m := by
  refine stage_mono P h m ?_
  simp only [stage, Subfunctor.max_obj, Subfunctor.iSup_obj]
  exact Or.inr (Set.mem_iUnion.2 ⟨σ, y, rfl⟩)

variable (hP : ∀ {l : ℕ} (x : ComposableArrows E l), (∀ k, P₀ (x.obj k)) → x ∈ P.obj (op ⦋l⦌))

include hP in
/-- A chain which does not cover the right side of a cell lies in the stage of its dimension. -/
theorem mem_stage_of_not_covers {n l : ℕ} (σ : Cell P₀ n) (y : ComposableArrows σ.source l)
    (hy : ¬Covers y) :
    (y ⋙ glue P₀ σ.chain : ComposableArrows E l) ∈ (stage P₀ P n).obj (op ⦋l⦌) := by
  classical
  by_cases h : ∀ k, P₀ ((glue P₀ σ.chain).obj (y.obj k))
  · exact stage_mono P (Nat.zero_le n) _ (hP _ h)
  obtain ⟨k, τ, z, -, hτ, hz, e⟩ :=
    exists_eq_glue (P₀ := P₀) (y ⋙ glue P₀ σ.chain : ComposableArrows E l) (not_forall.1 h)
  suffices hk : k < n by
    have := cell_mem_stage P hk (⟨τ, hτ⟩ : Cell P₀ k) (m := op ⦋l⦌) z
    exact e ▸ this
  obtain ⟨a, ha, hna, hlt⟩ := exists_first_right hτ hz
  obtain ⟨r₀, hr₀⟩ : ∃ r, y.obj a = Join.right r := by
    cases hc : y.obj a with
    | right r => exact ⟨r, rfl⟩
    | left c =>
      refine absurd c.left.2 fun hc' ↦ hna ?_
      rw [show (glue P₀ (τ.1 : ComposableArrows E k)).obj (z.obj a) =
        (glue P₀ σ.chain).obj (y.obj a) from Functor.congr_obj e a, hc]
      exact hc'
  have hlt' : ∀ j < a, ∀ r, z.obj j ≠ Join.right r := fun j hj r ej ↦ by
    obtain ⟨r', hr', e'⟩ := exists_eq_right z hj.le ej
    obtain rfl : r' = 0 := Join.right.inj (e'.symm.trans ha)
    obtain rfl : r = 0 := le_antisymm hr' (Fin.zero_le _)
    exact hna (by have := hlt j hj; rw [ej] at this; rwa [ha])
  let g : ⦋l - a⦌ ⟶ ⦋l⦌ := SimplexCategory.Hom.mk
    ⟨fun i : Fin (l - a + 1) ↦ (⟨a + i, by omega⟩ : Fin (l + 1)),
      fun i j h ↦ Fin.le_def.2 (Nat.add_le_add_left (Fin.le_def.1 h) _)⟩
  obtain ⟨f, hzf, ef, hf⟩ := exists_suffix ha g fun _ ↦ rfl
  obtain ⟨r, hyr, er, -⟩ := exists_suffix hr₀ g fun _ ↦ rfl
  have := hf hz hlt'
  have heq : (nerve E).map f.op τ.1 = (nerve E).map r.op σ.1.1 :=
    ef.symm.trans ((congrArg ((nerve E).map g.op) e).trans er)
  obtain ⟨⟨hs⟩⟩ := isSplitEpi_of_epi f
  have hm : Mono (hs.section_ ≫ r) := (nerve E).mono_of_nonDegenerate τ _ σ.1.1 (by
    rw [op_comp, Functor.map_comp_apply, ← heq, ← Functor.map_comp_apply, ← op_comp,
      SplitEpi.id, op_id, Functor.map_id_apply])
  refine (SimplexCategory.len_le_of_mono (hs.section_ ≫ r)).lt_of_ne fun (hkn : k = n) ↦ hy ?_
  subst hkn
  have hsurj : Function.Surjective (hs.section_ ≫ r).toOrderHom :=
    Finite.injective_iff_surjective.1 (SimplexCategory.mono_iff_injective.1 hm)
  intro i
  obtain ⟨t, ht⟩ := hsurj i
  exact ⟨g.toOrderHom (hs.section_.toOrderHom t), (hyr _).trans (congrArg Join.right ht)⟩

include hP in
/-- A covering chain of a cell lies in the stage of its dimension only by lying in the subcomplex
at the start. -/
theorem mem_of_covers {n l : ℕ} (σ : Cell P₀ n) (y : ComposableArrows σ.source l) (hy : Covers y)
    (h : (y ⋙ glue P₀ σ.chain : ComposableArrows E l) ∈ (stage P₀ P n).obj (op ⦋l⦌)) :
    (y ⋙ glue P₀ σ.chain : ComposableArrows E l) ∈ P.obj (op ⦋l⦌) := by
  suffices key : ∀ k ≤ n, (y ⋙ glue P₀ σ.chain : ComposableArrows E l) ∈
      (stage P₀ P k).obj (op ⦋l⦌) →
        (y ⋙ glue P₀ σ.chain : ComposableArrows E l) ∈ P.obj (op ⦋l⦌) from key n le_rfl h
  intro k
  induction k with
  | zero => exact fun _ h ↦ h
  | succ k ih =>
    intro hk h
    simp only [stage, Subfunctor.max_obj, Subfunctor.iSup_obj] at h
    obtain h | h := h
    · exact ih (Nat.le_of_succ_le hk) h
    · obtain ⟨τ, z, e⟩ := Set.mem_iUnion.1 h
      by_cases hz : Covers (z : ComposableArrows τ.source l)
      · have := congrArg Sigma.fst
          (Sigma.mk.inj_iff.1 (glue_unique τ.1 σ.1 τ.2 σ.2 hz hy e)).1
        exact absurd this (Nat.ne_of_lt (Nat.lt_of_succ_le hk))
      · exact ih (Nat.le_of_succ_le hk)
          ((congrArg (fun w ↦ w ∈ (stage P₀ P k).obj (op ⦋l⦌)) e).mp
            (mem_stage_of_not_covers P hP τ z hz))

include hP in
/-- A section on a stage extends to the next one along maps on the cells agreeing with it. -/
theorem exists_stage_succ {I : Type} [SmallCategory I] {G : E ⥤ I} {F : I ⥤ SSet.{u}} {n : ℕ}
    (s : NerveSection ((stage P₀ P n).ι ≫ nerveMap G) F)
    (g : ∀ σ : Cell P₀ n,
      SSet.uliftFunctor.{u, 0}.obj (nerve σ.source) ⟶ F.obj (G.obj σ.chain.right))
    (hg : ∀ (σ : Cell P₀ n) {m : SimplexCategoryᵒᵖ} (y : (nerve σ.source).obj m)
      (hy : σ.map.app m y ∈ (stage P₀ P n).obj m),
      (g σ).app m ⟨y⟩ = (F.map (G.map ((glue P₀ σ.chain).map
        (toTop (y : ComposableArrows σ.source m.unop.len).right)))).app m (s.app ⟨_, hy⟩)) :
    ∃ s' : NerveSection ((stage P₀ P (n + 1)).ι ≫ nerveMap G) F,
      (∀ {m : SimplexCategoryᵒᵖ} (x : (stage P₀ P n : SSet).obj m),
        s'.app ⟨x.1, stage_mono P (Nat.le_succ n) m x.2⟩ = s.app x) ∧
      ∀ (σ : Cell P₀ n) {m : SimplexCategoryᵒᵖ} (y : (nerve σ.source).obj m),
        (F.map (G.map ((glue P₀ σ.chain).map
          (toTop (y : ComposableArrows σ.source m.unop.len).right)))).app m
            (s'.app ⟨_, cell_mem_stage P (Nat.lt_succ_self n) σ y⟩) = (g σ).app m ⟨y⟩ := by
  classical
  have cell : ∀ σ : Cell P₀ n, ∃ t : NerveSection (σ.map ≫ nerveMap G) F,
      (∀ {m : SimplexCategoryᵒᵖ} (y : (nerve σ.source).obj m)
        (h : σ.map.app m y ∈ (stage P₀ P n).obj m), t.app y = s.app ⟨_, h⟩) ∧
      ∀ {m : SimplexCategoryᵒᵖ} (y : (nerve σ.source).obj m),
        (F.map (G.map ((glue P₀ σ.chain).map
          (toTop (y : ComposableArrows σ.source m.unop.len).right)))).app m (t.app y) =
            (g σ).app m ⟨y⟩ := fun σ ↦ by
    let S := (stage P₀ P n).preimage σ.map
    let α : ∀ {m : SimplexCategoryᵒᵖ} (y : (nerve σ.source).obj m),
        (NerveSection.chain (σ.map ≫ nerveMap G) y).right ⟶ G.obj σ.chain.right := fun {m} y ↦
      G.map ((glue P₀ σ.chain).map (toTop (y : ComposableArrows σ.source m.unop.len).right))
    have hα : ∀ {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m') (y : (nerve σ.source).obj m),
        α ((nerve σ.source).map a y) =
          NerveSection.lastHom (σ.map ≫ nerveMap G) a y ≫ α y := fun {m m'} a y ↦ by
      let z : ComposableArrows σ.source m.unop.len := y
      show G.map ((glue P₀ σ.chain).map (toTop (z.obj (a.unop.toOrderHom (Fin.last _))))) =
        (eqToHom _ ≫ G.map ((glue P₀ σ.chain).map (z.map _))) ≫
          G.map ((glue P₀ σ.chain).map (toTop z.right))
      refine Eq.trans ?_ (congrArg (· ≫ _) (Category.id_comp _).symm)
      exact ((congrArg (fun p ↦ G.map ((glue P₀ σ.chain).map p)) (eq_toTop _).symm).trans
        (congrArg G.map ((glue P₀ σ.chain).map_comp _ _))).trans (G.map_comp _ _)
    let t₀ : NerveSection (S.ι ≫ σ.map ≫ nerveMap G) F :=
      s.pullback (Subfunctor.lift (S.ι ≫ σ.map) (by
        rintro m - ⟨y, rfl⟩
        exact y.2))
    have hiso : ∀ {m : SimplexCategoryᵒᵖ} (y : (nerve σ.source).obj m), y ∉ S.obj m →
        ∃ e : (NerveSection.chain (σ.map ≫ nerveMap G) y).right = G.obj σ.chain.right,
          α y = eqToHom e := by
      intro m y hy
      let z : ComposableArrows σ.source m.unop.len := y
      have hz : Covers z := by
        by_contra h
        exact hy (mem_stage_of_not_covers P hP σ z h)
      obtain ⟨k, hk⟩ := hz (Fin.last n)
      obtain ⟨r, hr, hlast⟩ := exists_eq_right z (Fin.le_last k) hk
      obtain rfl : r = Fin.last n := le_antisymm (Fin.le_last r) hr
      refine ⟨congrArg (fun w ↦ G.obj ((glue P₀ σ.chain).obj w)) hlast, ?_⟩
      show G.map ((glue P₀ σ.chain).map (toTop z.right)) = _
      exact (congrArg (fun p ↦ G.map ((glue P₀ σ.chain).map p))
        (eq_toTop (eqToHom hlast)).symm).trans
          ((congrArg G.map (eqToHom_map _ hlast)).trans (eqToHom_map G _))
    obtain ⟨t, ht, ht'⟩ := NerveSection.exists_of_map (q := σ.map ≫ nerveMap G) t₀ α hα hiso (g σ)
      fun {m} y ↦ hg σ y.1 y.2
    exact ⟨t, fun {_} y h ↦ ht ⟨y, h⟩, fun {_} y ↦ ht' y⟩
  choose t ht ht' using cell
  obtain ⟨s', hs', hst⟩ := NerveSection.exists_attach (p := nerveMap G) (F := F)
    (fun σ : Cell P₀ n ↦ σ.map) (P := stage P₀ P n) (Q := stage P₀ P (n + 1)) le_sup_left
    (fun σ {_} y ↦ cell_mem_stage P (Nat.lt_succ_self n) σ y)
    (fun {_} x hx ↦ by
      simp only [stage, Subfunctor.max_obj, Subfunctor.iSup_obj] at hx
      obtain hx | hx := hx
      · exact Or.inl hx
      · obtain ⟨σ, y, rfl⟩ := Set.mem_iUnion.1 hx
        exact Or.inr ⟨σ, y, rfl⟩)
    s t (fun σ {_} y h ↦ ht σ y h) fun σ σ' {m} y y' e h ↦ by
      have hy : Covers (y : ComposableArrows σ.source m.unop.len) := by
        by_contra hc
        exact h (mem_stage_of_not_covers P hP σ y hc)
      have hy' : Covers (y' : ComposableArrows σ'.source m.unop.len) := by
        by_contra hc
        exact h (e ▸ mem_stage_of_not_covers P hP σ' y' hc)
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 (glue_unique σ.1 σ'.1 σ.2 σ'.2 hy hy' e)
      obtain rfl : σ = σ' := Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 h₁).2)
      exact congrArg (Sigma.mk σ) (eq_of_heq h₂)
  exact ⟨s', hs', fun σ {m} y ↦ (congrArg _ (hst σ y)).trans (ht' σ y)⟩

include hP in
/-- A section on a subcomplex holding the chains of the full subcategory extends to the nerve when
at each cell the values pushed forward to its last object extend over the join. -/
theorem exists_section {I : Type} [SmallCategory I] {G : E ⥤ I} {F : I ⥤ SSet.{u}}
    (s₀ : NerveSection (P.ι ≫ nerveMap G) F)
    (hcell : ∀ (n : ℕ) (σ : Cell P₀ n)
      (f : SSet.uliftFunctor.{u, 0}.obj ((stage P₀ P n).preimage σ.map : SSet) ⟶
        F.obj (G.obj σ.chain.right)),
      (∀ {m : SimplexCategoryᵒᵖ} (y : ((stage P₀ P n).preimage σ.map : SSet).obj m)
        (hy : σ.map.app m y.1 ∈ P.obj m),
        f.app m ⟨y⟩ = (F.map (G.map ((glue P₀ σ.chain).map
          (toTop (y.1 : ComposableArrows σ.source m.unop.len).right)))).app m
            (s₀.app ⟨_, hy⟩)) →
      ∃ g : SSet.uliftFunctor.{u, 0}.obj (nerve σ.source) ⟶ F.obj (G.obj σ.chain.right),
        SSet.uliftFunctor.{u, 0}.map ((stage P₀ P n).preimage σ.map).ι ≫ g = f) :
    ∃ s : NerveSection (nerveMap G) F,
      ∀ {m : SimplexCategoryᵒᵖ} (x : (P : SSet).obj m), s.app x.1 = s₀.app x := by
  classical
  let Φ : ∀ n, NerveSection ((stage P₀ P n).ι ≫ nerveMap G) F → Prop := fun n s ↦
    ∀ {m : SimplexCategoryᵒᵖ} (x : (P : SSet).obj m),
      s.app ⟨x.1, stage_mono P (Nat.zero_le n) m x.2⟩ = s₀.app x
  have step : ∀ n (s : NerveSection ((stage P₀ P n).ι ≫ nerveMap G) F), Φ n s →
      ∃ s' : NerveSection ((stage P₀ P (n + 1)).ι ≫ nerveMap G) F, Φ (n + 1) s' ∧
        ∀ {m : SimplexCategoryᵒᵖ} (x : (stage P₀ P n : SSet).obj m),
          s'.app ⟨x.1, stage_mono P (Nat.le_succ n) m x.2⟩ = s.app x := fun n s hs ↦ by
    have cell : ∀ σ : Cell P₀ n,
        ∃ g : SSet.uliftFunctor.{u, 0}.obj (nerve σ.source) ⟶ F.obj (G.obj σ.chain.right),
          ∀ {m : SimplexCategoryᵒᵖ} (y : (nerve σ.source).obj m)
            (hy : σ.map.app m y ∈ (stage P₀ P n).obj m),
            g.app m ⟨y⟩ = (F.map (G.map ((glue P₀ σ.chain).map
              (toTop (y : ComposableArrows σ.source m.unop.len).right)))).app m
                (s.app ⟨_, hy⟩) := fun σ ↦ by
      let S := (stage P₀ P n).preimage σ.map
      let α : ∀ {m : SimplexCategoryᵒᵖ} (y : (nerve σ.source).obj m),
          (NerveSection.chain (σ.map ≫ nerveMap G) y).right ⟶ G.obj σ.chain.right := fun {m} y ↦
        G.map ((glue P₀ σ.chain).map (toTop (y : ComposableArrows σ.source m.unop.len).right))
      have hα : ∀ {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m') (y : (nerve σ.source).obj m),
          α ((nerve σ.source).map a y) =
            NerveSection.lastHom (σ.map ≫ nerveMap G) a y ≫ α y := fun {m m'} a y ↦ by
        let z : ComposableArrows σ.source m.unop.len := y
        show G.map ((glue P₀ σ.chain).map (toTop (z.obj (a.unop.toOrderHom (Fin.last _))))) =
          (eqToHom _ ≫ G.map ((glue P₀ σ.chain).map (z.map _))) ≫
            G.map ((glue P₀ σ.chain).map (toTop z.right))
        refine Eq.trans ?_ (congrArg (· ≫ _) (Category.id_comp _).symm)
        exact ((congrArg (fun p ↦ G.map ((glue P₀ σ.chain).map p)) (eq_toTop _).symm).trans
          (congrArg G.map ((glue P₀ σ.chain).map_comp _ _))).trans (G.map_comp _ _)
      let t₀ : NerveSection (S.ι ≫ σ.map ≫ nerveMap G) F :=
        s.pullback (Subfunctor.lift (S.ι ≫ σ.map) (by
          rintro m - ⟨y, rfl⟩
          exact y.2))
      let f := t₀.pushforward (fun y ↦ α y.1) fun a y ↦ hα a y.1
      obtain ⟨g, hg⟩ := hcell n σ f fun {m} y hy ↦ congrArg _ (hs ⟨_, hy⟩)
      exact ⟨g, fun {m} y hy ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hg m) ⟨⟨y, hy⟩⟩⟩
    choose g hg using cell
    obtain ⟨s', hs', -⟩ := exists_stage_succ P hP s g hg
    exact ⟨s', fun {m} x ↦ (hs' ⟨x.1, stage_mono P (Nat.zero_le n) m x.2⟩).trans (hs x), hs'⟩
  obtain ⟨s, hs, -⟩ := NerveSection.exists_of_stages (stage P₀ P)
    (fun n ↦ stage_mono P (Nat.le_succ n)) (Q := ⊤) (fun _ ↦ le_top)
    (fun {m} x _ ↦ by
      let z : ComposableArrows E m.unop.len := x
      by_cases h : ∀ k, P₀ (z.obj k)
      · exact ⟨0, hP z h⟩
      · obtain ⟨k, τ, y, -, hτ, -, e⟩ := exists_eq_glue (P₀ := P₀) z (not_forall.1 h)
        have hy := cell_mem_stage P (Nat.lt_succ_self k) (⟨τ, hτ⟩ : Cell P₀ k) (m := m) y
        exact ⟨k + 1, (congrArg (fun w ↦ w ∈ (stage P₀ P (k + 1)).obj m) e).mp hy⟩)
    Φ s₀ (fun {_} x ↦ rfl) step
  exact ⟨⟨fun {m} x ↦ s.app ⟨x, trivial⟩, fun g x ↦ s.compat g ⟨x, trivial⟩⟩, hs⟩

end Canon.NerveSplit
