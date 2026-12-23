import Canon.Lemmas.PointedMorita.BoxLabels
import Canon.Lemmas.PointedMorita.Proofs.BasicExtension

/-!
# Maps of tuples of boxes that keep the labels

An algebra on tuples of basic boxes may depend, on aligned families, on the families of cells only.
Then it sends to coCartesian edges all maps that forget some boxes and put each other box into one
of its own with the same labels.

## Main results

* `FactorizationHomology.BoxTuple.isCoCartesianEdge_of_sameLabels`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory} {s : ∀ d, Fin (K d).len → ℝ}

/-- A map from one cell to one cell that keeps the labels is an isomorphism. -/
theorem CellFamily.isIso_of_subsingleton {p q : CellFamily.{u} K} (f : p ⟶ q)
    [Subsingleton (Fin p.card)] [Subsingleton (Fin q.card)] {a b} (hab : f.1 a = some b)
    (h : ∀ d, p.lo a d = q.lo b d ∧ p.hi a d = q.hi b d) : IsIso f := by
  refine ⟨⟨fun _ => some a, fun c c' hc d => ?_, fun _ _ _ _ _ _ d _ => ?_⟩, ?_, ?_⟩
  · obtain rfl := Subsingleton.elim b c
    obtain rfl := Subsingleton.elim a c'
    exact ⟨(h d).1.le, (h d).2.ge⟩
  · exact (congrArg (p.row · d) (Subsingleton.elim _ _)).le
  · refine hom_ext (funext fun c => ?_)
    obtain rfl := Subsingleton.elim a c
    exact (congrArg (Option.bind · _) hab).trans rfl
  · refine hom_ext (funext fun c => ?_)
    obtain rfl := Subsingleton.elim b c
    exact hab

namespace BoxTuple

theorem subsingleton_of_eq_single {T : BoxTuple n} {c : RnBox n} (h : T = (single c).obj) :
    Subsingleton (Fin T.card) ∧ ∀ a, T.box a = c := by
  subst h
  exact ⟨Fin.subsingleton_one, fun _ => rfl⟩

variable {Q : Type u} [Category.{0} Q] {e : Q ⥤ BoxTuple n}

/-- The arrow to one box forgets all others. -/
theorem isSome_map_iff {b c : Q} {r : b ⟶ c} {j : Fin (e.obj b).card}
    {h : (indexOf.{u} e).obj c = FinPtd.of 1}
    (hr : (indexOf.{u} e).map r ≫ eqToHom h = FinPtd.rho.{u} (e.obj b).card j) (k) :
    ((e.map r).1 k).isSome ↔ k = j := by
  have key {x y z : FinPtd.{u}} (f : x ⟶ y) (h : y = z) (k) :
      ((f ≫ eqToHom h) k).isSome ↔ (f k).isSome := by
    subst h
    simp
  refine (key ((indexOf.{u} e).map r) h k).symm.trans ?_
  rw [hr]
  by_cases hk : k = j
  · exact iff_of_true (Option.isSome_iff_exists.2 ⟨_, if_pos hk⟩) hk
  · exact iff_of_false (fun h => Option.isSome_iff_ne_none.1 h (if_neg hk)) hk

variable [e.Full] [e.Faithful] (hb : ∀ b, IsBasic s (e.obj b))
  (he : ∀ T, IsBasic s T → ∃ b, e.obj b = T)
  {V : SSet.{u}} {q : V ⟶ NFin.{u}} [hq : IsSymmetricMonoidal q]
  {M : nerve (CellFamily.IsBasic.{u} (K := K)).FullSubcategory ⟶ V}
  {F : nerve Q ⟶ V} (hF : IsOperadMap (nerveMap (indexOf.{u} e)) q F)
  (hFM : nerveMap (IsAligned.inverseImage e).ι ≫ F = nerveMap (alignedCells e hb) ≫ M)

include he hF hFM

/-- An algebra on tuples of basic boxes that only sees the cells of aligned families sends the maps
to coCartesian edges that forget some boxes and put the others into boxes with the same labels. -/
theorem isCoCartesianEdge_of_sameLabels {b c : Q} (f : b ⟶ c)
    (hf : ∀ j, ∃! i, (e.map f).1 i = some j)
    (hl : ∀ i j, (e.map f).1 i = some j → ((e.obj b).box i).SameLabels s ((e.obj c).box j)) :
    IsCoCartesianEdge q (F.app _ (ComposableArrows.mk₁ f)) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hFq {d : SimplexCategoryᵒᵖ} (x : (nerve Q).obj d) :
      q.app d (F.app d x) = (nerveMap (indexOf.{u} e)).app d x :=
    congrArg (fun φ : nerve Q ⟶ NFin.{u} ↦ φ.app d x) hF.1
  refine hq.isCoCartesianEdge_of_rho ((nerve.edgeMk f).map F) (n := (e.obj c).card)
    ((hFq _).trans (ComposableArrows.ext₀ rfl)) fun j => ?_
  obtain ⟨c', r, ι, hιr, hc', h, hr⟩ := exists_toBox e he (hb c) j
  obtain ⟨i, hi, hi'⟩ := hf j
  obtain ⟨b', r', ι', hιr', hb', h', hr'⟩ := exists_toBox e he (hb b) i
  have hco {x y : Q} {r : x ⟶ y} {ι : y ⟶ x} (h : ι ≫ r = 𝟙 y) {k}
      (hr : (nerveMap (indexOf.{u} e)).app (op ⦋1⦌) (ComposableArrows.mk₁ r) =
        (NFin.rho (e.obj x).card k).edge) :
      IsCoCartesianEdge q ((nerve.edgeMk r).map F).edge :=
    (hF.2 _ ⟨(congrArg NFin.IsInertEdge hr).mpr (NFin.isInertEdge_rho _ k),
      isCoCartesianEdge_of_comp_eq_id (indexOf.{u} e) h⟩).2
  refine ⟨_, (nerve.edgeMk r).map F, (nerve.edgeMk (f ≫ r)).map F, hco hιr (edge_eq_rho e hr),
    (hFq _).trans (edge_eq_rho e hr), ((nerve.nonempty_compStruct_iff f r _).2 rfl).map (·.map F),
    ?_⟩
  have hr₁ := isSome_map_iff hr
  have hr₁' := isSome_map_iff hr'
  obtain ⟨hc₁, hc₂⟩ := subsingleton_of_eq_single hc'
  obtain ⟨hb₁, hb₂⟩ := subsingleton_of_eq_single hb'
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hr₁' i).2 rfl)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((hr₁ j).2 rfl)
  have hx' : (e.map ι').1 x = some i := by
    obtain ⟨k, hk, hk'⟩ := Option.bind_eq_some_iff.1 (congrFun (congrArg Subtype.val
      ((e.map_comp ι' r').symm.trans ((congrArg e.map hιr').trans (e.map_id b')))) x)
    rwa [(hr₁' k).1 (Option.isSome_iff_exists.2 ⟨_, hk'⟩)] at hk
  have hg : (e.map (ι' ≫ f ≫ r)).1 x = some y := by
    rw [e.map_comp, e.map_comp]
    exact Option.bind_eq_some_iff.2 ⟨i, hx', Option.bind_eq_some_iff.2 ⟨j, hi, hy⟩⟩
  have hfr : r' ≫ ι' ≫ f ≫ r = f ≫ r := by
    refine e.map_injective (BoxTuple.hom_ext (funext fun a => ?_))
    rw [e.map_comp r', e.map_comp f r]
    change ((e.map r').1 a).bind _ = ((e.map f).1 a).bind _
    by_cases ha : a = i
    · subst ha
      exact (congrArg (Option.bind · _) hx).trans (hg.trans
        ((congrArg (Option.bind · _) hi).trans hy).symm)
    · rw [Option.not_isSome_iff_eq_none.1 fun h => ha ((hr₁' a).1 h)]
      refine (Option.eq_none_iff_forall_ne_some.2 fun z hz => ha ?_).symm
      obtain ⟨k, hk, hz⟩ := Option.bind_eq_some_iff.1 hz
      obtain rfl := (hr₁ k).1 (Option.isSome_iff_exists.2 ⟨z, hz⟩)
      exact hi' a hk
  have hb'Y : IsAligned (e.obj b') := hb' ▸ (single _).property
  have hc'Y : IsAligned (e.obj c') := hc' ▸ (single _).property
  let g : (⟨b', hb'Y⟩ : (IsAligned.inverseImage e).FullSubcategory) ⟶ ⟨c', hc'Y⟩ :=
    ObjectProperty.homMk (ι' ≫ f ≫ r)
  have hg' : IsIso ((alignedCells e hb).map g) := by
    have hl := hl i j hi
    rw [← hb₂ x, ← hc₂ y] at hl
    have : Subsingleton (Fin (CellFamily.IsBasic.ι.obj ((alignedCells.{u} e hb).obj
      ⟨b', hb'Y⟩)).card) := hb₁
    have : Subsingleton (Fin (CellFamily.IsBasic.ι.obj ((alignedCells.{u} e hb).obj
      ⟨c', hc'Y⟩)).card) := hc₁
    have : IsIso (CellFamily.IsBasic.ι.map ((alignedCells.{u} e hb).map g)) :=
      CellFamily.isIso_of_subsingleton _ (a := x) (b := y) hg hl
    exact isIso_of_reflects_iso _ CellFamily.IsBasic.ι
  have hFg : IsCoCartesianEdge q ((nerve.edgeMk (ι' ≫ f ≫ r)).map F).edge := by
    have e₁ := congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) hFM
    have e₂ : F.app (op ⦋1⦌) (ComposableArrows.mk₁ (ι' ≫ f ≫ r)) =
        M.app (op ⦋1⦌) (ComposableArrows.mk₁ ((alignedCells e hb).map g)) :=
      (congrArg (F.app _) (InfinityCat.nerveMap_app_mk₁
        (IsAligned.inverseImage e).ι g).symm).trans
        (e₁.trans (congrArg (M.app _) (InfinityCat.nerveMap_app_mk₁ _ _)))
    exact (congrArg (IsCoCartesianEdge q) e₂).mpr (isCoCartesianEdge_of_isInvertibleEdge hin _
      ((isInvertibleEdge_iff_edge _).1 ((isInvertibleEdge_edgeMk_of_isIso _).map M)))
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff r' _ _).2 hfr
  exact (t.map F).d₁ ▸ IsCoCartesianEdge.long_of_triangle hin (t.map F).simplex
    ((t.map F).d₂.symm ▸ hco hιr' (edge_eq_rho e hr')) ((t.map F).d₀.symm ▸ hFg)

end BoxTuple

end FactorizationHomology
