import Canon.Lemmas.Checks.PointedMorita.OpenLifts
import Canon.Lemmas.Checks.PointedMorita.Proofs.PointedComposites
import Canon.Lemmas.Checks.PointedMorita.Proofs.UnionSquares
import Canon.Lemmas.Checks.Proofs.PointedMorita.GridAlgebras
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.PointedMorita.Proofs.CofinalComposites
import Canon.Lemmas.PointedMorita.Proofs.CutCofinal
import Canon.Lemmas.PointedMorita.Proofs.CutUnions

/-!
# Factorization algebras restrict to composite algebras

Let hyperplanes perpendicular to the axes cut `ℝⁿ`, with the shape `K`.  The value of a
factorization algebra at a box is the colimit of its values at the complements of finitely many
slabs between the hyperplanes, and these are the tensor products of the values at the boxes between
the slabs.  So an algebra of shape `K` with the values of a factorization algebra on all grids is
composite.

If a factorization algebra does not change between boxes that meet the same hyperplanes, at most one
in each direction, then the same holds for all boxes, and there is such an algebra of shape `K`.

## Main results

* `FactorizationHomology.isConstantOnBoxes`: the values at boxes with given labels.
* `FactorizationHomology.isComposite_of_grids`: algebras with the values of a factorization algebra
  are composite.
* `FactorizationHomology.exists_isComposite`: they exist.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory TopologicalSpace InfinityCat Limits
open Checks.PointedMorita

noncomputable section

namespace FactorizationHomology

/-- A transformation to a constant functor followed by an equality of its values. -/
theorem nerveHomotopy_comp_eqToHom {I J : Type u} [Category.{0} I] [Category.{0} J] {F : I ⥤ J}
    {X Y : J} (α : F ⟶ (Functor.const I).obj X) (e : X = Y) :
    nerveHomotopy (α ≫ (Functor.const I).map (eqToHom e)) = nerveHomotopy α := by
  subst e
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]

namespace OpenFam

variable {X : Type u} [TopologicalSpace X] {U V W : OpenFam X}

/-- A family with one member. -/
theorem eq_single (hV : V.card = 1) {U : Opens X} (h : ∀ i, V.mem i = U) : V = single.obj U := by
  obtain ⟨n, f⟩ := V
  obtain rfl : n = 1 := hV
  exact congrArg (OpenFam.mk 1) (funext h)

/-- There is only one morphism to a family with one member that forgets no member. -/
theorem hom_ext_of_card (hV : V.card = 1) {f g : U ⟶ V} (hf : ∀ i, f.1 i ≠ none)
    (hg : ∀ i, g.1 i ≠ none) : f = g :=
  Subtype.ext (funext fun i => by
    have : Subsingleton (Fin V.card) := hV ▸ inferInstance
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (hg i)
    rw [hj, hk, Subsingleton.elim j k])

/-- A morphism followed by an equality of families forgets no further member. -/
theorem comp_eqToHom_ne_none {f : U ⟶ V} (e : V = W) {i} (h : f.1 i ≠ none) :
    (f ≫ eqToHom e).1 i ≠ none := by
  subst e
  rwa [eqToHom_refl, Category.comp_id]

end OpenFam

variable {n : ℕ} {K : Fin n → SimplexCategory} {a b : ∀ d, Fin ((K d).len + 1) → ℝ}
  {y z : ∀ d, Fin ((K d).len + 1) → ℕ → ℝ} {lo hi lo' hi' : Fin n → ℝ}
  {C : SymmetricMonoidalInfinityCategory.{u}}
  {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total}

namespace IsCutBox

variable {ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of K}
  (h : IsCutBox a b y z (lowerEnd.{u} ξ) (upperEnd.{u} ξ) lo hi)

/-- The family of the whole box. -/
theorem toFam_grid : Grid.toFam.obj h.grid = OpenFam.single.obj (openBox lo hi) :=
  OpenFam.eq_single (DeltaN.numCells_corolla.{u} n) fun _ => rfl

/-- The inclusions in the whole box of the unions of the boxes between the slabs. -/
abbrev cutTop (_ : IsCutBox a b y z (lowerEnd.{u} ξ) (upperEnd.{u} ξ) lo hi) :=
  sliceTop.{u} (openBox lo hi) (cutSlab y z (lowerEnd.{u} ξ) (upperEnd.{u} ξ))

/-- The union of the boxes between the slabs, then the whole box, is the cocone of grids. -/
theorem cutUnion_comp : h.cutUnion ≫ h.cutTop ≫
      (Functor.const _).map (eqToHom h.toFam_grid.symm) = (Grid.toFam.mapCocone h.cutCocone).ι :=
  NatTrans.ext (funext fun κ => OpenFam.hom_ext_of_card (DeltaN.numCells_corolla.{u} n)
    (fun _ => OpenFam.comp_eqToHom_ne_none (f := h.cutUnion.app κ ≫ h.cutTop.app κ) _
      (Option.some_ne_none _)) fun i =>
        DeltaN.cut_map_ne_none_of_isActive (f := (h.cutCocone.ι.app κ).1.left)
          ((cutFactorisation ξ).obj κ.unop).2.1 i)

/-- The boxes between the slabs, their union and the whole box. -/
def cutPrism : nerve CutSet.{u}ᵒᵖ ⊗ Δ[2] ⟶ nerve (OpenFam (ULift.{u} (Fin n → ℝ))) :=
  nervePrism h.cutUnion (h.cutTop ≫ (Functor.const _).map (eqToHom h.toFam_grid.symm))

/-- The long side of `cutPrism` is the cocone of grids over the whole box. -/
theorem δ_one_cutPrism : nerve CutSet.{u}ᵒᵖ ◁ stdSimplex.δ 1 ≫ h.cutPrism =
      nerveCocone h.cutCocone ≫ nerveMap Grid.toFam := by
  rw [cutPrism, δ_one_nervePrism, cutUnion_comp, nerveCocone_comp_nerveMap]
  rfl

/-- The last side of `cutPrism` is the inclusion of the union in the whole box. -/
theorem δ_zero_cutPrism :
    nerve CutSet.{u}ᵒᵖ ◁ stdSimplex.δ 0 ≫ h.cutPrism = nerveHomotopy h.cutTop := by
  rw [cutPrism, δ_zero_nervePrism, nerveHomotopy_comp_eqToHom]

include h in
/-- **The value at a box is a colimit of tensor products.**  If `M` has the values of a
factorization algebra on all grids, its value at `ξ` is the colimit of its values at the
factorisations of `ξ`. -/
theorem exists_isColimitCocone {D : SSet.{u}} {p : D ⟶ NDelta.{u} n} {t : D ⟶ C.total}
    (hF : IsFactorizationAlgebra C F) (ht : IsCutPullback C.proj p t) {M : NDelta.over.{u} K ⟶ D}
    (hM : M ≫ p = NDelta.overProj _)
    (hE : AreNaturallyEquivalentOver C.proj
      (nerveMap (Grid.toOver (a := a) (b := b)) ≫ M ≫ t) (nerveMap Grid.toFam ≫ F)) :
    ∃ k' x, ComparisonTheorems.CompositeAlgebra.FactorsThrough p
      (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M) k' ∧ IsColimitCocone k' x := by
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  obtain ⟨k', c, hk, -, hc⟩ := exists_isColimitCocone_sliceTop (openBox lo hi) hF
    (finite_cutSlab h.slabs)
  refine exists_isColimitCocone_of_restrict hq ht hM isCofinal_cutFactorisation
    (W := h.cutPrism ≫ F) (h := k') (x := c) ?_ (fun κ => ?_) ?_ hc
  · have e := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveCocone h.cutCocone)
      (CatTransfer.areNaturallyEquivalentOver_symm hq hE)
    rw [← Category.assoc, ← δ_one_cutPrism, ← Category.assoc (nerveCocone _),
      nerveCocone_cutCocone] at e
    simpa only [Category.assoc] using e
  · obtain ⟨κ, rfl⟩ := nerveEquiv.symm.surjective κ
    have e : SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const (nerveEquiv.symm κ))
        (𝟙 Δ[1]) ≫ nerve CutSet.{u}ᵒᵖ ◁ stdSimplex.δ 2 ≫ h.cutPrism ≫ F) =
          F.app (op ⦋1⦌) (ComposableArrows.mk₁ (h.cutUnion.app κ)) := by
      rw [← Category.assoc (nerve _ ◁ _), cutPrism, δ_two_nervePrism]
      exact (component_comp _ _ _).trans (congrArg (F.app _) (component_nerveHomotopy _ κ))
    rw [e]
    exact h.isCoCartesianEdge_cutUnion hF κ.unop
  · rw [← Category.assoc, δ_zero_cutPrism, hk]

end IsCutBox

/-! ### Boxes with the same labels -/

variable {i j : ∀ d, Fin ((K d).len + 1)}

/-- The values of `F` at boxes with the labels `i` and `j` do not change when the box gets
larger. -/
def IsConstantOnBoxes (a b : ∀ d, Fin ((K d).len + 1) → ℝ) (i j : ∀ d, Fin ((K d).len + 1))
    (F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total) : Prop :=
  ∀ ⦃lo hi lo' hi' : Fin n → ℝ⦄, IsLabelledBox a b i j lo hi → IsLabelledBox a b i j lo' hi' →
    ∀ (hlo : lo' ≤ lo) (hhi : hi ≤ hi'), IsInvertibleEdge (Edge.mk' (F.app _ (ComposableArrows.mk₁
      (OpenFam.single.map (homOfLE (openBox_mono hlo hhi))))))

/-- If the values at the boxes of all cells do not change, the morphisms of grids that enlarge the
boxes go to equivalences. -/
theorem Grid.isInvertibleEdge_toFam (hF : IsOperadMap (OpenFam.proj _) C.proj F)
    {g g' : Grid.{u} K a b} (f : g ⟶ g') (hf : Grid.Enlarges f)
    (H : ∀ c : DeltaN.Cell g.shape, IsConstantOnBoxes a b
      (fun d => (g.over.hom d).toOrderHom (c d).castSucc)
      (fun d => (g.over.hom d).toOrderHom (c d).succ) F) :
    IsInvertibleEdge (Edge.mk' (F.app _ (ComposableArrows.mk₁ (Grid.toFam.map f)))) := by
  have hg := g.isLabelledBox
  have hg' := g'.isLabelledBox
  obtain ⟨⟨X, U⟩, hU⟩ := g
  obtain ⟨⟨Y, U'⟩, hU'⟩ := g'
  obtain ⟨h, hf⟩ := hf
  obtain rfl : Y = X := h
  obtain ⟨f, hfU⟩ := f
  obtain rfl : f = 𝟙 Y := hf
  have hf' (d) (l : Fin (Y.left.shape d).len) := hfU d l l (HigherCat.cutIndex_id _)
  exact isInvertibleEdge_app_of_members hF _ (Equiv.refl _)
    (fun i => congrFun ((DeltaN.cut n).map_id (op Y.left)) i) fun i =>
      H _ (hg i) (hg' i) (fun d => (hf' d _).1) fun d => (hf' d _).2

namespace IsCutBox

theorem stop_le_stop (h : IsCutBox a b y z i j lo hi) (h' : IsCutBox a b y z i j lo' hi')
    (hlo : lo' ≤ lo) (κ d e) : h'.stop κ d e ≤ h.stop κ d e := by
  rw [stop, stop, cutStop, cutStop]
  split_ifs
  exacts [hlo d, le_rfl]

theorem start_le_start (h : IsCutBox a b y z i j lo hi) (h' : IsCutBox a b y z i j lo' hi')
    (hhi : hi ≤ hi') (κ d e) : h.start κ d e ≤ h'.start κ d e := by
  rw [start, start, cutStart, cutStart]
  split_ifs
  exacts [hhi d, le_rfl]

variable {ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of K}
  (h : IsCutBox a b y z (lowerEnd.{u} ξ) (upperEnd.{u} ξ) lo hi)
  (h' : IsCutBox a b y z (lowerEnd.{u} ξ) (upperEnd.{u} ξ) lo' hi')

/-- A larger box has larger parts between the slabs. -/
def cutGridMap (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (κ : CutSet.{u}) :
    h.cutGridObj κ ⟶ h'.cutGridObj κ :=
  ⟨𝟙 _, fun d l l' hl => by
    obtain rfl : l = l' := Fin.succ_injective _ ((HigherCat.cutIndex_id _).symm.trans hl)
    exact ⟨h.stop_le_stop h' hlo _ d _, h.start_le_start h' hhi _ d _⟩⟩

end IsCutBox

/-- **The values at boxes.**  If the values of a factorization algebra at boxes do not change when
the box gets larger and meets the same hyperplanes, at most one in each direction, then the same
holds for all boxes. -/
theorem isConstantOnBoxes (hF : IsFactorizationAlgebra C F) (hab : ∀ d v, a d v < b d v)
    (hs : ∀ d v v', v < v' → b d v ≤ a d v')
    (H : ∀ i j : ∀ d, Fin ((K d).len + 1), (∀ d, (j d : ℕ) ≤ i d + 1) → IsConstantOnBoxes a b i j F)
    (i j : ∀ d, Fin ((K d).len + 1)) : IsConstantOnBoxes a b i j F := by
  intro lo hi lo' hi' h h' hlo hhi
  choose y z hy using fun d => exists_isSlabs (hab d)
  replace h : IsCutBox a b y z i j lo hi := ⟨h, hs, hy⟩
  replace h' : IsCutBox a b y z i j lo' hi' := ⟨h', hs, hy⟩
  obtain ⟨ξ, rfl, rfl⟩ : ∃ ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of K, lowerEnd.{u} ξ = i ∧
      upperEnd.{u} ξ = j := ⟨fun d => SimplexCategory.mkOfLe (i d) (j d) (h.le d), rfl, rfl⟩
  refine isInvertibleEdge_of_sliceCut hF _ (finite_cutSlab (i := lowerEnd.{u} ξ)
    (j := upperEnd.{u} ξ) hy) fun κ => isInvertibleEdge_of_square hF.1.1
      (f := Grid.toFam.map (h.cutGridMap h' hlo hhi κ)) (u := h.cutUnion.app (op κ))
        (v := h'.cutUnion.app (op κ)) ?_ (Grid.isInvertibleEdge_toFam hF.1 _ ⟨rfl, rfl⟩ fun c =>
          H _ _ fun d => ((cutFactorisation ξ).obj κ).2.2.1 d (c d))
            (h.isCoCartesianEdge_cutUnion hF κ) (h'.isCoCartesianEdge_cutUnion hF κ)
  refine Subtype.ext (funext fun i => ?_)
  have hi : (Grid.toFam.map (h.cutGridMap h' hlo hhi κ)).1 i = some i :=
    congrFun ((DeltaN.cut n).map_id (op ((cutShape ξ).obj κ))) i
  change some (0 : Fin 1) = Option.bind ((Grid.toFam.map (h.cutGridMap h' hlo hhi κ)).1 i) fun _ =>
    some 0
  rw [hi]
  rfl

/-! ### Composite algebras -/

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {U : V ⟶ C.total} {D : SSet.{u}} {p : D ⟶ NDelta.{u} n}
  {t : D ⟶ V} {F' : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ V} {M : NDelta.over.{u} K ⟶ D}

/-- **Factorization algebras restrict to composite algebras.**  An algebra of shape `K` of pointed
objects is composite if its values on all grids are those of a factorization algebra. -/
theorem isComposite_of_grids (hab : ∀ d v, a d v < b d v) (hs : ∀ d v v', v < v' → b d v ≤ a d v')
    (h : IsPointedObjects C.proj q U) (hF : IsFactorizationAlgebra C (F' ≫ U))
    (ht : IsCutPullback q p t) (hp : IsDeltaMonoidal n p)
    (hg : ∀ (i : Fin n) (E : SSet.{u}) (r : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p i r → HasGoodRelativeTensorProducts r)
    (hM : IsDeltaAlg (NDelta.overProj K) p M) (hE : AreNaturallyEquivalentOver q
      (nerveMap (Grid.toOver (a := a) (b := b)) ≫ M ≫ t) (nerveMap Grid.toFam ≫ F')) :
    DeltaAlg.IsComposite p K M := by
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  refine ⟨hp, hg, hM, fun ξ => ?_⟩
  have sq : IsCutPullback C.proj _ _ :=
    IsPullback.of_hasPullback (C := SSet.{u}) (Z := NFin.{u}) _ (NDelta.cut n)
  obtain ⟨N, hN, hN'⟩ : ∃ N, N ≫ _ = (M ≫ t) ≫ U ∧ N ≫ _ = NDelta.overProj.{u} K :=
    ⟨sq.lift ((M ≫ t) ≫ U) (NDelta.overProj _) (by
      rw [Category.assoc, h.2.1.1, Category.assoc, ht.w, reassoc_of% hM.1]), sq.lift_fst _ _ _,
        sq.lift_snd _ _ _⟩
  choose y z hy using fun d => exists_isSlabs (hab d)
  obtain ⟨lo, hi, hξ⟩ := exists_isLabelledBox hab hs (lowerEnd_le ξ)
  have hbox : IsCutBox a b y z (lowerEnd.{u} ξ) (upperEnd.{u} ξ) lo hi := ⟨hξ, hs, hy⟩
  obtain ⟨k', x, ⟨G, e₁, e₂, e₀⟩, hx⟩ := h.exists_isColimitCocone_of_forget hq sq ht hN' hM.1
    (by rw [hN, Category.assoc]; exact .refl _ _) (hbox.exists_isColimitCocone hF sq hN' (by
      rw [hN]
      simpa only [Category.assoc] using
        hE.comp_of_comm (q := C.proj) U (𝟙 _) (h.2.1.1.trans (Category.comp_id _).symm)))
  exact ⟨G, k', x, e₁, e₂, e₀, hx⟩

/-- **A factorization algebra gives a composite algebra.**  If the values of a factorization algebra
at boxes do not change when the box gets larger and meets the same hyperplanes, at most one in each
direction, then for every pointing there is a composite algebra of shape `K` of pointed objects with
the same values on all grids. -/
theorem exists_isComposite (hab : ∀ d v, a d v < b d v) (hs : ∀ d v v', v < v' → b d v ≤ a d v')
    (h : IsPointedObjects C.proj q U) (hF : IsFactorizationAlgebra C (F' ≫ U))
    (H : ∀ i j : ∀ d, Fin ((K d).len + 1), (∀ d, (j d : ℕ) ≤ i d + 1) →
      IsConstantOnBoxes a b i j (F' ≫ U))
    (ht : IsCutPullback q p t) (hp : IsDeltaMonoidal n p)
    (hg : ∀ (i : Fin n) (E : SSet.{u}) (r : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p i r → HasGoodRelativeTensorProducts r) :
    ∃ M : NDelta.over.{u} K ⟶ D, DeltaAlg.IsComposite p K M ∧
      AreNaturallyEquivalentOver q (nerveMap (Grid.toOver (a := a) (b := b)) ≫ M ≫ t)
        (nerveMap Grid.toFam ≫ F') := by
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  have mono (c : ∀ d, Fin ((K d).len + 1) → ℝ) (hc : ∀ d v v', v < v' → c d v ≤ c d v')
      (d : Fin n) : Monotone (c d) :=
    fun v v' h => h.eq_or_lt.elim (fun h => (congrArg (c d) h).le) (hc d v v')
  have hF' : IsOperadMap (OpenFam.proj _) q F' := IsPointedObjects.isOperadMap_of_comp h hF.1
  obtain ⟨M, hM, hE⟩ := Grid.exists_isDeltaAlg hab
    (mono a fun d v v' h => (hab d v).le.trans (hs d v v' h))
    (mono b fun d v v' h => (hs d v v' h).trans (hab d v').le) h.1.isCoCartesianFibration ht hF'
    fun g g' f hf => h.isInvertibleEdge_of_app C.isSymmetricMonoidal
      (Grid.isInvertibleEdge_toFam hF.1 f hf fun _ =>
        isConstantOnBoxes hF hab hs H _ _).nonempty_invStruct
  exact ⟨M, isComposite_of_grids hab hs h hF ht hp hg hM hE, hE⟩

end FactorizationHomology
