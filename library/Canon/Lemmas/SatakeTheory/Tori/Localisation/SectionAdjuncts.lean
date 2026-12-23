import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionAdjunction
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FibreValues

/-!
# Values of the adjuncts of arrows of sections

Let `π : D ⥤ O` be a fibred category and consider an adjunction over `N(D)`.  The adjunct of an
arrow of sections along `π` has the adjuncts of the values as its values.  So it is invertible if
they are.

## Main results

* `SatakeTheory.SectionFamily.fibreEval_map`, `SatakeTheory.SectionFamily.fibreEval_mapHomotopy`:
  values of composites of sections with maps and with homotopies.
* `SatakeTheory.SectionFamily.isIso_homEquiv_of_fibreValue`: invertible adjuncts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SatakeTheory.SectionFamily

open SSet.Truncated (HomotopyCategory)

section Values

variable {S T E E' K : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T} {p' : E' ⟶ T} {s : S _⦋0⦌}
  {k : SimplexCategoryᵒᵖ} (X : (fibre (proj t p) s : SSet.{u}).obj k)
  (y : (fibre t s : SSet.{u}).obj k)

/-- Simplices of two fibres over one vertex lie over the same simplex. -/
theorem app_fibre_eq : t.app k y.1 = (proj t p).app k X.1 :=
  (congrArg (fun f : (fibre t s : SSet.{u}) ⟶ S => f.app k y) (fibre_ι_comp t s)).trans
    (congrArg (fun f : (fibre (proj t p) s : SSet.{u}) ⟶ S => f.app k X)
      (fibre_ι_comp (proj t p) s)).symm

/-- The values of sections over a vertex, composed with a map. -/
theorem fibreEval_map {f : E ⟶ E'} (hf : f ≫ p' = p) :
    (fibreEval t p' s).app k ((fibreMap (map f hf) (map_proj f hf) s).app k X, y) =
      f.app k ((fibreEval t p s).app k (X, y)) :=
  eval_map_app f hf X.1 y.1 (app_fibre_eq X y) (app_fibre_eq X y)

/-- The values of sections over a vertex, composed with a homotopy. -/
theorem fibreEval_mapHomotopy {h : E ⊗ K ⟶ E'} {hh : h ≫ p' = fst E K ≫ p}
    {v : (fibre (proj t p) s : SSet.{u}) ⊗ K ⟶ fibre (proj t p') s}
    (hv : v ≫ (fibre (proj t p') s).ι = (fibre (proj t p) s).ι ▷ K ≫ mapHomotopy h hh)
    (z : K.obj k) :
    (fibreEval t p' s).app k (v.app k (X, z), y) = h.app k ((fibreEval t p s).app k (X, y), z) := by
  have e : (v.app k (X, z)).1 = (mapHomotopy h hh).app k (X.1, z) :=
    congrArg (fun f : (fibre (proj t p) s : SSet.{u}) ⊗ K ⟶ sectionFamily t p' =>
      f.app k (X, z)) hv
  exact (eval_congr e rfl (app_fibre_eq (v.app k (X, z)) y) (app_fibre_eq X y)).trans
    (eval_mapHomotopy h hh X.1 z y.1 (app_fibre_eq X y) (app_fibre_eq X y))

end Values

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π : D ⥤ O} [π.IsFibered]
  {M N : SSet.QCat.{u}} {m : M.obj ⟶ nerve D} {n : N.obj ⟶ nerve D} {F : M ⟶ N} {G : N ⟶ M}
  {adj : InfinityCat.Adjunction F G} (hadj : adj.IsOver m n) {s : (nerve O) _⦋0⦌}
  [InnerFibration (proj (nerveMap π) m)] [InnerFibration (proj (nerveMap π) n)]

/-- **Adjuncts of arrows of sections have the adjuncts of the values as values.**  So the adjunct of
an arrow of sections is invertible if the adjuncts of all its values are. -/
theorem isIso_homEquiv_of_fibreValue (hm : IsCoCartesianFibration m)
    (a : InfinityCat.Adjunction
        (ObjectProperty.homMk (fibreMap (map F.hom hadj.1) (map_proj _ _) s) :
          (⟨_, quasicategory_fibre (proj (nerveMap π) m) s⟩ : SSet.QCat.{u}) ⟶
            ⟨_, quasicategory_fibre (proj (nerveMap π) n) s⟩)
        (ObjectProperty.homMk (fibreMap (map G.hom hadj.2.1) (map_proj _ _) s)))
    (ha : a.unit ≫ (fibre (proj (nerveMap π) m) s).ι =
      (fibre (proj (nerveMap π) m) s).ι ▷ Δ[1] ≫ mapHomotopy adj.unit hadj.2.2.1)
    {V : (fibre (proj (nerveMap π) m) s : SSet.{u}) _⦋0⦌}
    {W : (fibre (proj (nerveMap π) n) s : SSet.{u}) _⦋0⦌}
    (e : Edge ((fibreMap (map F.hom hadj.1) (map_proj _ _) s).app _ V) W)
    (h : ∀ x : (fibre (nerveMap π) s : SSet.{u}) _⦋0⦌,
      ∃ e' : Edge (F.hom.app _ ((fibreValue x).app _ V).1) ((fibreValue x).app _ W).1,
        e'.edge = (e.map (fibreValue x)).edge.1 ∧
          IsIso (adj.homotopyCategoryAdjunction.homEquiv
            (HomotopyCategory.mk ((fibreValue x).app _ V).1)
            (HomotopyCategory.mk ((fibreValue x).app _ W).1)
            (HomotopyCategory.homMk e'.toTruncated))) :
    IsIso (a.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk V) (HomotopyCategory.mk W)
      (HomotopyCategory.homMk e.toTruncated)) := by
  have := hm.1
  have := quasicategory_of_innerFibration m
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (E := (fibre (proj (nerveMap π) m) s : SSet.{u}))
    (x := V) (y := (fibreMap (map G.hom hadj.2.1) (map_proj _ _) s).app _ W)
    (a.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk V) (HomotopyCategory.mk W)
      (HomotopyCategory.homMk e.toTruncated))
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff
    (TwoCells.componentEdge (f := 𝟙 _) (g := _ ≫ _) a.unit a.ι₀_unit a.ι₁_unit V)
    (e.map (fibreMap (map G.hom hadj.2.1) (map_proj _ _) s)) b).2
      ((a.homotopyCategoryAdjunction.homEquiv_unit _ _ _).symm.trans hb.symm)
  rw [← hb]
  refine (isInvertibleEdge_iff_isIso_class b).1 (isInvertibleEdge_of_fibreValue hm b fun x => ?_)
  obtain ⟨e', he', hi⟩ := h x
  let P : (fibre (proj (nerveMap π) m) s : SSet.{u}) ⟶ M.obj := fibreValue x ≫ (fibre m _).ι
  let x₀ : (fibre (nerveMap π) s : SSet.{u}) _⦋0⦌ :=
    (SSet.const x : Δ[0] ⟶ _).app _ (SSet.yonedaEquiv (𝟙 _))
  let x₁ : (fibre (nerveMap π) s : SSet.{u}) _⦋1⦌ :=
    (SSet.const x : Δ[1] ⟶ _).app _ (SSet.yonedaEquiv (𝟙 _))
  let b' : Edge ((fibreValue x).app _ V).1 (G.hom.app _ ((fibreValue x).app _ W).1) :=
    Edge.mk (b.map P).edge (b.map P).src_eq ((b.map P).tgt_eq.trans (fibreEval_map W x₀ hadj.2.1))
  have k : Edge.CompStruct (TwoCells.componentEdge (f := 𝟙 M) (g := F ≫ G) adj.unit adj.ι₀_unit
      adj.ι₁_unit ((fibreValue x).app _ V).1) (e'.map G.hom) b' := (c.map P).ofEq
    ((fibreEval_mapHomotopy _ x₁ ha _).trans (congrArg (fun t => adj.unit.app _ (t, _))
      (NatTrans.naturality_apply P (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op V)))
    ((fibreEval_map e.edge x₁ hadj.2.1).trans (congrArg (G.hom.app _) he'.symm)) rfl
  have hb' : IsInvertibleEdge b' := by
    refine (isInvertibleEdge_iff_isIso_class b').2 ((congrArg (fun t => IsIso t) ?_).mp hi)
    exact (adj.homotopyCategoryAdjunction.homEquiv_unit _ _ _).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨k⟩)
  obtain ⟨I⟩ := hb'.nonempty_invStruct
  exact CoreKan.isInvertibleEdge_of_invStruct (IsCoCartesianEdge.invStruct_fibre _
    (isCoCartesianEdge_of_isInvertibleEdge hm.1 b' ⟨I.ofEq rfl⟩)).some

end SatakeTheory.SectionFamily
