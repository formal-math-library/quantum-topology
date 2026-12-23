import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.SatakeTheory.Tori.Lift.Coreflection
import Canon.Lemmas.SatakeTheory.Tori.Lift.Levels

/-!
# Extension over outer horns of a fibred category

In the base change of a fibred category to a chain the objects of level `1` are pulled back to
level `0`.  By transport along these cartesian arrows a map to the total space of a coCartesian
fibration extends from the chains that miss a level other than `0` to all chains, if it sends
cartesian arrows between the first two levels to coCartesian edges, and so does the extension.

## Main definitions and results

* `SatakeTheory.LevelCategory.collapse`: pullback from level `1` to level `0`.
* `SatakeTheory.LevelCategory.missing`: the chains that miss a level other than a given one.
* `SatakeTheory.LevelCategory.exists_extension_missing_zero`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite FieldTheoryResults
  InfinityCat

namespace SatakeTheory.LevelCategory

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {n : ℕ}

section Collapse

variable {c : ComposableArrows O (n + 1)} {π : D ⥤ O} [π.IsFibered]

/-- Objects of level `1` have a pullback to level `0`. -/
theorem exists_collapse (x : LevelCategory c π) : ∃ (y : LevelCategory c π) (v : y ⟶ x),
    (x.fst = 1 → y.fst = 0 ∧ π.IsCartesian (c.map v.fst) v.snd) ∧
      (x.fst ≠ 1 → Arrow.mk v = Arrow.mk (𝟙 x)) := by
  by_cases hx : x.fst = 1
  · obtain ⟨y, v, hy, hv⟩ := exists_pull x (Fin.zero_le x.fst)
    exact ⟨y, v, fun _ => ⟨hy, hv⟩, fun h => absurd hx h⟩
  · exact ⟨x, 𝟙 x, fun h => absurd h hx, fun _ => rfl⟩

/-- The pullback to level `0` of an object of level `1`, and other objects themselves. -/
noncomputable def collapseObj (x : LevelCategory c π) : LevelCategory c π :=
  (exists_collapse x).choose

/-- The arrow from the pullback. -/
noncomputable def collapseHom (x : LevelCategory c π) : collapseObj x ⟶ x :=
  (exists_collapse x).choose_spec.choose

theorem collapseHom_of_eq {x : LevelCategory c π} (hx : x.fst = 1) :
    (collapseObj x).fst = 0 ∧ π.IsCartesian (c.map (collapseHom x).fst) (collapseHom x).snd :=
  (exists_collapse x).choose_spec.choose_spec.1 hx

theorem collapseHom_of_ne {x : LevelCategory c π} (hx : x.fst ≠ 1) :
    Arrow.mk (collapseHom x) = Arrow.mk (𝟙 x) :=
  (exists_collapse x).choose_spec.choose_spec.2 hx

theorem collapseObj_fst_ne (x : LevelCategory c π) {l : Fin (n + 2)} (hl : l ≠ 0)
    (h : l = 1 ∨ x.fst ≠ l) : (collapseObj x).fst ≠ l := by
  by_cases hx : x.fst = 1
  · rw [(collapseHom_of_eq hx).1]
    exact hl.symm
  · rw [show collapseObj x = x from congrArg Comma.left (collapseHom_of_ne hx)]
    rcases h with rfl | h
    exacts [hx, h]

/-- The arrow from the pullback is universal among the arrows from levels other than `1`. -/
theorem existsUnique_comp_collapseHom {x z : LevelCategory c π} (g : z ⟶ x) (hz : z.fst ≠ 1) :
    ∃! k : z ⟶ collapseObj x, k ≫ collapseHom x = g := by
  by_cases hx : x.fst = 1
  · have := (collapseHom_of_eq hx).2
    refine existsUnique_comp_eq (collapseHom x) g ?_
    rw [(collapseHom_of_eq hx).1]
    have h := (fst_le g).trans hx.le
    have h' := lt_of_le_of_ne h hz
    exact Fin.le_def.2 (Nat.lt_succ_iff.1 (by simpa [Fin.lt_def] using h'))
  · have : IsIso (collapseHom x) :=
      (congrArg (fun a : Arrow (LevelCategory c π) => IsIso a.hom) (collapseHom_of_ne hx)).mpr
        (inferInstanceAs (IsIso (𝟙 x)))
    exact ⟨g ≫ inv (collapseHom x), by simp, fun k hk => by rw [← hk]; simp⟩

theorem collapseObj_fst_ne_one (x : LevelCategory c π) : (collapseObj x).fst ≠ 1 :=
  collapseObj_fst_ne x one_ne_zero (Or.inl rfl)

variable (c π) in
/-- Pullback from level `1` to level `0`, as a functor. -/
noncomputable def collapse : LevelCategory c π ⥤ LevelCategory c π where
  obj := collapseObj
  map {x _} f := (existsUnique_comp_collapseHom (collapseHom x ≫ f)
    (collapseObj_fst_ne_one x)).choose
  map_id x := (existsUnique_comp_collapseHom _ (collapseObj_fst_ne_one x)).unique
    (existsUnique_comp_collapseHom (collapseHom x ≫ 𝟙 x) (collapseObj_fst_ne_one x)).choose_spec.1
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  map_comp {x y z} f g := (existsUnique_comp_collapseHom _ (collapseObj_fst_ne_one x)).unique
    (existsUnique_comp_collapseHom (collapseHom x ≫ f ≫ g)
      (collapseObj_fst_ne_one x)).choose_spec.1 (by
      have h₁ := (existsUnique_comp_collapseHom (collapseHom x ≫ f)
        (collapseObj_fst_ne_one x)).choose_spec.1
      have h₂ := (existsUnique_comp_collapseHom (collapseHom y ≫ g)
        (collapseObj_fst_ne_one y)).choose_spec.1
      dsimp only at h₁ h₂ ⊢
      rw [Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc])

variable (c π) in
/-- The transformation from the pullbacks to the objects. -/
noncomputable def collapseTrans : collapse c π ⟶ 𝟭 (LevelCategory c π) where
  app := collapseHom
  naturality {x _} f := (existsUnique_comp_collapseHom (collapseHom x ≫ f)
    (collapseObj_fst_ne_one x)).choose_spec.1

end Collapse

section Missing

variable (c : ComposableArrows O n) (π : D ⥤ O) (i : Fin (n + 1))

/-- The chains that miss a level other than `i`. -/
def missing : (nerve (LevelCategory c π)).Subcomplex :=
  (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).preimage (toSimplex c π)

variable {c π i}

/-- Membership in the chains that miss a level. -/
theorem mem_missing_iff {m : SimplexCategoryᵒᵖ} {x : (nerve (LevelCategory c π)).obj m} :
    x ∈ (missing c π i).obj m ↔ ∃ l ≠ i, ∀ t,
      ((x : ComposableArrows (LevelCategory c π) m.unop.len).obj t).fst ≠ l := by
  change Set.range _ ∪ {i} ≠ Set.univ ↔ _
  rw [Set.ne_univ_iff_exists_notMem]
  refine exists_congr fun l => ?_
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists]
  exact and_comm

end Missing

section Extension

variable {c : ComposableArrows O (n + 1)} {π : D ⥤ O} [π.IsFibered] {X : SSet.{u}}
  {p : X ⟶ nerve D}

/-- The pullback of a cartesian arrow between the first two levels is invertible. -/
theorem isIso_collapse_map {x y : LevelCategory c π} (f : x ⟶ y) (hx : x.fst = 0) (hy : y.fst = 1)
    [π.IsCartesian (c.map f.fst) f.snd] : IsIso ((collapse c π).map f) := by
  have hx₁ : x.fst ≠ 1 := by rw [hx]; exact zero_ne_one
  have : IsIso (collapseHom x) :=
    (congrArg (fun a : Arrow (LevelCategory c π) => IsIso a.hom) (collapseHom_of_ne hx₁)).mpr
      (inferInstanceAs (IsIso (𝟙 x)))
  let r : collapseObj x ⟶ collapseObj y := (collapse c π).map f
  have hf : r ≫ collapseHom y = collapseHom x ≫ f := (collapseTrans c π).naturality f
  obtain ⟨k, hk, -⟩ := existsUnique_comp_eq f (collapseHom y)
    (by rw [(collapseHom_of_eq hy).1]; exact Fin.zero_le _)
  refine ⟨(k ≫ inv (collapseHom x) : collapseObj y ⟶ collapseObj x), ?_, ?_⟩
  · change r ≫ k ≫ inv (collapseHom x) = 𝟙 (collapseObj x)
    rw [← cancel_mono (collapseHom x), Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]
    obtain ⟨k', -, hk'⟩ := existsUnique_comp_eq f (collapseHom x ≫ f) (fst_le (collapseHom x))
    exact (hk' _ (by dsimp only at hk ⊢; rw [Category.assoc, hk, hf])).trans (hk' _ rfl).symm
  · change (k ≫ inv (collapseHom x)) ≫ r = 𝟙 (collapseObj y)
    obtain ⟨k', -, hk'⟩ := existsUnique_comp_collapseHom (collapseHom y) (collapseObj_fst_ne_one y)
    refine (hk' _ ?_).trans (hk' _ (Category.id_comp _)).symm
    dsimp only at hk ⊢
    rw [Category.assoc, Category.assoc, hf, IsIso.inv_hom_id_assoc, hk]

omit [π.IsFibered] in
/-- A map sends isomorphisms between objects of level `0` to coCartesian edges. -/
theorem isCoCartesianEdge_of_isIso (hp : InnerFibration p) (w : (missing c π 0 : SSet.{u}) ⟶ X)
    {x y : LevelCategory c π} (f : x ⟶ y) [IsIso f] (hx : x.fst = 0) (hy : y.fst = 0)
    (h : (ComposableArrows.mk₁ f : (nerve (LevelCategory c π)) _⦋1⦌) ∈
      (missing c π 0).obj (op ⦋1⦌)) : IsCoCartesianEdge p (w.app _ ⟨_, h⟩) := by
  let Q : ObjectProperty (LevelCategory c π) := fun z => z.fst = 0
  let φ : nerve Q.FullSubcategory ⟶ (missing c π 0 : SSet.{u}) :=
    Subcomplex.lift (nerveMap Q.ι) (by
      rintro m _ ⟨z, rfl⟩
      refine mem_missing_iff.2 ⟨1, one_ne_zero, fun t => ?_⟩
      have : (((z : ComposableArrows Q.FullSubcategory m.unop.len).obj t).obj).fst = 0 :=
        ((z : ComposableArrows Q.FullSubcategory m.unop.len).obj t).property
      change (((z : ComposableArrows Q.FullSubcategory m.unop.len).obj t).obj).fst ≠ 1
      rw [this]
      exact zero_ne_one)
  let g : (⟨x, hx⟩ : Q.FullSubcategory) ⟶ ⟨y, hy⟩ := ObjectProperty.homMk f
  have : IsIso g := by
    have : IsIso (Q.ι.map g) := inferInstanceAs (IsIso f)
    exact isIso_of_fully_faithful Q.ι g
  obtain ⟨I⟩ := isInvertibleEdge_nerve_mk₁ g
  have hI := isCoCartesianEdge_of_isInvertibleEdge hp
    ((Edge.mk (ComposableArrows.mk₁ g) rfl rfl).map (φ ≫ w)) ⟨(I.map (φ ≫ w)).ofEq rfl⟩
  refine (congrArg (fun z => IsCoCartesianEdge p (w.app _ z)) (Subtype.ext ?_)).mp hI
  exact nerveMap_app_mk₁ Q.ι g

/-- **Extension over outer horns.** -/
theorem exists_extension_missing_zero (hp : IsCoCartesianFibration p)
    (w : (missing c π 0 : SSet.{u}) ⟶ X)
    (hw : w ≫ p = (missing c π 0).ι ≫ nerveMap (StrictPullback.π₂ c π))
    (hc : ∀ {x y : LevelCategory c π} (f : x ⟶ y)
      (h : (ComposableArrows.mk₁ f : (nerve (LevelCategory c π)) _⦋1⦌) ∈
        (missing c π 0).obj (op ⦋1⦌)), x.fst = 0 → y.fst = 1 → π.IsCartesian (c.map f.fst) f.snd →
      IsCoCartesianEdge p (w.app _ ⟨_, h⟩)) :
    ∃ G : nerve (LevelCategory c π) ⟶ X, (missing c π 0).ι ≫ G = w ∧
      G ≫ p = nerveMap (StrictPullback.π₂ c π) ∧ ∀ {x y : LevelCategory c π} (f : x ⟶ y),
        x.fst = 0 → y.fst = 1 → π.IsCartesian (c.map f.fst) f.snd →
          IsCoCartesianEdge p (G.app _ (ComposableArrows.mk₁ f)) := by
  obtain ⟨G, hG, hGp, hGc⟩ := exists_extension_of_transformation hp (collapseTrans c π)
    (missing c π 0) (fun m x => mem_missing_iff.2 ⟨1, one_ne_zero, fun t =>
      collapseObj_fst_ne_one _⟩)
    (fun m x hx => by
      obtain ⟨l, hl, hl'⟩ := mem_missing_iff.1 hx
      refine mem_missing_iff.2 ⟨l, hl, fun t => ?_⟩
      change ((transformationFunctor (collapseTrans c π)).obj
        (stdSimplex.asOrderHom x.2 t, (x.1 : ComposableArrows _ m.unop.len).obj t)).fst ≠ l
      generalize stdSimplex.asOrderHom x.2 t = a
      match a with
      | 0 => exact collapseObj_fst_ne _ hl (Or.inr (hl' t))
      | 1 => exact hl' t)
    (nerveMap (StrictPullback.π₂ c π)) w hw (fun x h => by
      by_cases hx : x.fst = 1
      · exact hc (collapseHom x) h (collapseHom_of_eq hx).1 hx (collapseHom_of_eq hx).2
      · let e : (missing c π 0 : SSet.{u}) _⦋1⦌ := ⟨_, h⟩
        have he : e = (missing c π 0 : SSet.{u}).σ 0 ((missing c π 0 : SSet.{u}).δ 1 e) := by
          have h₁ : (ComposableArrows.mk₁ (collapseHom x) : (nerve (LevelCategory c π)) _⦋1⦌) =
              ComposableArrows.mk₁ (𝟙 x) :=
            congrArg (fun a : Arrow (LevelCategory c π) => ComposableArrows.mk₁ a.hom)
              (collapseHom_of_ne hx)
          have h₂ : (ComposableArrows.mk₁ (𝟙 x) : (nerve (LevelCategory c π)) _⦋1⦌) =
              (nerve (LevelCategory c π)).σ 0
                ((nerve (LevelCategory c π)).δ 1 (ComposableArrows.mk₁ (𝟙 x))) :=
            (nerve.σ₀_mk₀_eq x).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))
          exact Subtype.ext (h₁.trans (h₂.trans (by rw [← h₁]; rfl)))
        exact (congrArg (fun z => IsCoCartesianEdge p (w.app _ z)) he).mpr
          (isCoCartesianEdge_app_σ hp.1 w _))
  refine ⟨G, hG, hGp, fun {x y} f hx hy hf => hGc _ ?_⟩
  have := isIso_collapse_map f hx hy
  have hx₁ : x.fst ≠ 1 := by rw [hx]; exact zero_ne_one
  have key := isCoCartesianEdge_of_isIso hp.1 w ((collapse c π).map f)
    ((congrArg StrictPullback.fst (congrArg Comma.left (collapseHom_of_ne hx₁) :)).trans hx)
    (collapseHom_of_eq hy).1 (mem_missing_iff.2 ⟨1, one_ne_zero, fun t => by
      match t with
      | 0 => exact collapseObj_fst_ne_one _
      | 1 => exact collapseObj_fst_ne_one _⟩)
  refine (congrArg (fun z => IsCoCartesianEdge p (w.app _ z)) (Subtype.ext ?_)).mp key
  exact (nerveMap_app_mk₁ (collapse c π) f).symm

end Extension

end SatakeTheory.LevelCategory
