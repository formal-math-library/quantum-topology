/-
The members of the pairs with a fixed second member.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.PairTensor
import Canon.Lemmas.PrTensor.Proofs.PrOp2.PairFunctor
import Canon.Lemmas.PrTensor.Proofs.PrOp2.SymmetricMonoidal

/-!
# The pairs with a fixed second member in the first row

In the first row of the category of operators of locally presentable linear categories, the pairs
with second member `V` form a functor to the fibre over `{*, 1, 2}`, with the first member and `V`
as its members.

* `PrTensor.PrOp2.toFirstRow`: the isomorphism between the Duskin nerve of locally presentable
  linear categories and the infinity-category underlying the first row.
* `PrTensor.PrOp2.pairRow`: the pairs with second member `V`, with members
  `areNaturallyEquivalent_pairRow_fst` and `areNaturallyEquivalent_pairRow_snd`.
-/

universe u w

open CategoryTheory Bicategory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat HigherCat Published2.DuskinNerve
open ComparisonTheorems.TCPresentation (baseMap cellEdge cellVertex cellEdge_map duskinMap
  duskinMap_cellEdge duskinMap_cellVertex firstRow firstRow_cellEdge rowsProj_app_cellEdge)

noncomputable section

namespace PrTensor.PrOp2

section

variable {C : Type*} [Category C] {p : C} {m n : p ⟶ p}

/-- A composite of identities. -/
private theorem id_comp_id_eq (hm : m = 𝟙 p) : 𝟙 p ≫ 𝟙 p = m ≫ 𝟙 p ≫ 𝟙 p := by
  simp [hm]

/-- A composite of identities. -/
private theorem id_comp_id_eq_five (hm : m = 𝟙 p) (hn : n = 𝟙 p) :
    𝟙 p ≫ 𝟙 p = m ≫ 𝟙 p ≫ 𝟙 p ≫ 𝟙 p ≫ n ≫ 𝟙 p := by
  simp [hm, hn]

/-- Two composites of identities. -/
private theorem id_comp_id_comp_id (p : C) :
    (𝟙 p ≫ 𝟙 p) ≫ 𝟙 p = 𝟙 p ≫ 𝟙 p ≫ 𝟙 p ≫ 𝟙 p ≫ 𝟙 p ≫ 𝟙 p := by
  simp

end

variable {k : Type w} [Field k] (V : Pr.{w, w, w + 1} k)

/-- The components of an equality of 1-cells. -/
theorem eqToHom_natTrans_app_apply {X Y : PrOp2.{w} k} {f g : X ⟶ Y} (h : f = g) (x : X.total)
    (j : Fin Y.size) : (eqToHom h).natTrans.app x j =
      eqToHom (congrArg (fun f : X ⟶ Y => f.functor.obj x j) h) := by
  subst h
  rfl

/-- The projection of a pair to its first member, as a transformation. -/
def fstTrans : (pairPseudofunctor V).toPseudofunctor.StrongTrans
    (onePseudofunctor (k := k)).toPseudofunctor where
  app C := Hom.proj (pair C V) (0 : Fin 2)
  naturality _ := isoMk (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)
  naturality_naturality _ := hom₂_ext (NatTrans.ext (funext fun _ => funext fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm))
  naturality_id C := hom₂_ext (NatTrans.ext (funext fun x => funext fun _ =>
    id_comp_id_eq (eqToHom_natTrans_app_apply ((pairPseudofunctor V).map_id C) x (0 : Fin 2))))
  naturality_comp _ G := hom₂_ext (NatTrans.ext (funext fun _ => funext fun _ =>
    id_comp_id_eq_five rfl (G.functor.map_id _)))

open ComparisonTheorems.TCPresentation in
/-- The projection of pairs to their common second member, as a transformation to a constant
diagram. -/
def sndTrans {K : SSet.{u}} (X : Diagram K (Pr.{w, w, w + 1} k)) :
    (⟨mapDiagram (pairPseudofunctor V) X⟩ : Diagrams K (PrOp2 k)) ⟶
      Diagrams.const K (one V) where
  app x := Hom.proj (pair (X.obj x) V) (1 : Fin 2)
  naturality _ := isoMk (Iso.refl _) ((Category.id_comp _).trans (Category.comp_id _).symm)
  naturality_comp _ := hom₂_ext (NatTrans.ext (funext fun x => funext fun _ =>
    id_comp_id_comp_id (x (1 : Fin 2))))

/-! ### The first row -/

variable (k) in
/-- Families of a fixed size, with maps over the identity, lie in a fibre of the first row. -/
theorem duskinMap_comp_rowProj
    {F : StrictlyUnitaryPseudofunctor (Pr.{w, w, w + 1} k) (PrOp2.{w} k)} {n : ℕ}
    (h : ∀ {C D : Pr.{w, w, w + 1} k} (f : C ⟶ D), ComposableArrows.mk₁
      (baseMap (proj k) (F.map f)) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{w + 2} n))) :
    (duskinMap F ≫ firstRow _) ≫ rowProj k ⦋0⦌ = SSet.const (NFin.pt n) := by
  have : IsStrictSegal NFin.{w + 2} := inferInstanceAs (nerve FinPtd.{w + 2}).IsStrictSegal
  refine hom_ext_of_app_one fun e => ?_
  obtain ⟨C, D, f, rfl⟩ : ∃ (C D : Pr.{w, w, w + 1} k) (f : C ⟶ D), cellEdge f = e :=
    ⟨_, _, _, cellEdge_map e⟩
  refine (congrArg (fun e => (rowProj k ⦋0⦌).app _ ((firstRow _).app _ e))
    (duskinMap_cellEdge F f)).trans ((congrArg ((rowProj k ⦋0⦌).app _) (firstRow_cellEdge _)).trans
      ((rowsProj_app_cellEdge _ _ _).trans ((h f).trans ?_)))
  exact ComposableArrows.ext₁ rfl rfl rfl

variable (k) in
/-- The isomorphism between the Duskin nerve of locally presentable linear categories and the
infinity-category underlying the first row. -/
def toFirstRow : duskinNerve (Pr.{w, w, w + 1} k) ⟶ underlying (rowProj k ⦋0⦌) :=
  firstRow _ ≫ toUnderlying k ⦋0⦌

variable (k) in
/-- The infinity-category underlying the first row is the Duskin nerve of the bicategory of locally
presentable linear categories. -/
instance isIso_toFirstRow : IsIso (toFirstRow k) :=
  inferInstanceAs (IsIso (firstRow _ ≫ toUnderlying k ⦋0⦌))

variable (k) in
/-- A category in the first row is the family with this category as its only member. -/
theorem toFirstRow_comp_ι : toFirstRow k ≫ (underlying (rowProj k ⦋0⦌)).ι =
    duskinMap onePseudofunctor ≫ firstRow _ := by
  ext n X
  refine Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun _ => heq_of_eq (Iso.ext
    (NatTrans.ext (funext fun _ => ?_)))
  exact (Category.id_comp _).symm

/-! ### Homotopies over a map of indices -/

section

open ComparisonTheorems.TCPresentation

variable {K : SSet.{w + 2}} {X Y : Diagrams K (PrOp2.{w} k)} {F : X ⟶ Y}
  {c : K ⊗ Δ[1] ⟶ duskinNerve (PrOp2.{w} k)} {m n : ℕ}

/-- The homotopy of a transformation lies over a map of indices if its ends and its 1-cells do. -/
theorem comp_rowProj_eq_snd (hc : IsReadAs c F) (f : Edge (NFin.pt.{w + 2} m) (NFin.pt n))
    (h₀ : (ι₀ ≫ c ≫ firstRow _) ≫ rowProj k ⦋0⦌ = SSet.const (NFin.pt m))
    (h₁ : (ι₁ ≫ c ≫ firstRow _) ≫ rowProj k ⦋0⦌ = SSet.const (NFin.pt n))
    (h : ∀ x, ComposableArrows.mk₁ (baseMap (proj k) (F.app x)) = f.edge) :
    (c ≫ firstRow _) ≫ rowProj k ⦋0⦌ = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge := by
  refine eq_snd_comp_of_edges (D := FinPtd.{w + 2}) f h₀ h₁ fun x => ?_
  exact (SSet.yonedaEquiv_comp _ (rowProj k ⦋0⦌)).trans ((congrArg ((rowProj k ⦋0⦌).app _)
    (hc.component_firstRow x)).trans ((rowsProj_app_cellEdge _ _ _).trans (h x)))

/-- The homotopy of a transformation whose 1-cells have universal coordinates is coCartesian. -/
theorem isCoCartesianTransformation_of_isUniversalHom (hc : IsReadAs c F)
    (f : Edge (NFin.pt.{w + 2} m) (NFin.pt n))
    (h₀ : (ι₀ ≫ c ≫ firstRow _) ≫ rowProj k ⦋0⦌ = SSet.const (NFin.pt m))
    (h₁ : (ι₁ ≫ c ≫ firstRow _) ≫ rowProj k ⦋0⦌ = SSet.const (NFin.pt n))
    (h : ∀ x, ComposableArrows.mk₁ (baseMap (proj k) (F.app x)) = f.edge)
    (hF : ∀ x, IsUniversalHom (F.app x)) :
    IsCoCartesianTransformation (rowProj k ⦋0⦌) f.edge (c ≫ firstRow _) := by
  refine ⟨comp_rowProj_eq_snd hc f h₀ h₁ h, fun x => ?_⟩
  rw [hc.component_firstRow]
  exact (hF x).isCoCartesianEdge (op fun _ => ⦋0⦌)

end

/-! ### The pairs with a fixed second member -/

/-- The pairs with second member `V`, as a functor to the fibre over `{*, 1, 2}`. -/
def pairRow : duskinNerve (Pr.{w, w, w + 1} k) ⟶ fibre (rowProj k ⦋0⦌) (NFin.pt 2) :=
  Subcomplex.lift (duskinMap (pairPseudofunctor V) ≫ firstRow _)
    (range_le_fibre _ _ _ (duskinMap_comp_rowProj k fun _ => rfl))

/-- The first member of the pair `(C, V)` is `C`. -/
theorem areNaturallyEquivalent_pairRow_fst
    {G : (fibre (rowProj k ⦋0⦌) (NFin.pt 2) : SSet.{w + 2}) ⟶ fibre (rowProj k ⦋0⦌) (NFin.pt 1)}
    (hG : IsAssociatedFunctor (rowProj k ⦋0⦌) (NFin.rho 2 0) G) :
    AreNaturallyEquivalent (pairRow V ≫ G) (toFirstRow k) := by
  have hp := (isSymmetricMonoidal_rowsProj k (op fun _ => ⦋0⦌)).isCoCartesianFibration
  obtain ⟨c, h₀, h₁, hc⟩ := ComparisonTheorems.TCPresentation.exists_homotopy (fstTrans V)
  refine hG.areNaturallyEquivalent_comp_of_transformation hp (h := c ≫ firstRow _)
    (isCoCartesianTransformation_of_isUniversalHom hc _ ?_ ?_ (fun _ => rfl)
      fun _ => isUniversalHom_proj _ _)
      ((congrArg (· ≫ firstRow _) h₀).trans (Subcomplex.lift_ι _ _).symm)
      ((congrArg (· ≫ firstRow _) h₁).trans (toFirstRow_comp_ι k).symm)
  · exact (congrArg (fun φ => (φ ≫ firstRow _) ≫ rowProj k ⦋0⦌) h₀).trans
      (duskinMap_comp_rowProj k fun _ => rfl)
  · exact (congrArg (fun φ => (φ ≫ firstRow _) ≫ rowProj k ⦋0⦌) h₁).trans
      (duskinMap_comp_rowProj k fun _ => rfl)

/-- The vertex of a category in the first row. -/
theorem toFirstRow_cellVertex : ((toFirstRow k).app _ (cellVertex V)).1 =
    (firstRow _).app _ (cellVertex (one V)) :=
  (congrArg (fun φ => φ.app _ (cellVertex V)) (toFirstRow_comp_ι k)).trans
    (congrArg ((firstRow _).app _) (duskinMap_cellVertex _ _))

open ComparisonTheorems.TCPresentation in
/-- The second member of the pair `(C, V)` is `V`. -/
theorem areNaturallyEquivalent_pairRow_snd
    {G : (fibre (rowProj k ⦋0⦌) (NFin.pt 2) : SSet.{w + 2}) ⟶ fibre (rowProj k ⦋0⦌) (NFin.pt 1)}
    (hG : IsAssociatedFunctor (rowProj k ⦋0⦌) (NFin.rho 2 1) G) :
    AreNaturallyEquivalent (pairRow V ≫ G) (SSet.const ((toFirstRow k).app _ (cellVertex V))) := by
  have hp := (isSymmetricMonoidal_rowsProj k (op fun _ => ⦋0⦌)).isCoCartesianFibration
  obtain ⟨c, h₀, h₁, hc⟩ := exists_isReadAs (sndTrans V (universalDiagram _))
  rw [homEquiv_mapDiagram_universalDiagram] at h₀
  have hy : ι₁ ≫ c ≫ firstRow _ = (SSet.const ((toFirstRow k).app _ (cellVertex V)) :
      duskinNerve (Pr.{w, w, w + 1} k) ⟶ _) ≫ (underlying (rowProj k ⦋0⦌)).ι :=
    (congrArg (· ≫ firstRow _) (h₁.trans (homEquiv_const _))).trans ((const_comp _ _).trans
      ((congrArg SSet.const (toFirstRow_cellVertex V).symm).trans
        (const_comp ((toFirstRow k).app _ (cellVertex V)) (underlying (rowProj k ⦋0⦌)).ι).symm))
  refine hG.areNaturallyEquivalent_comp_of_transformation hp (h := c ≫ firstRow _)
    (isCoCartesianTransformation_of_isUniversalHom hc _ ?_ ?_ (fun _ => rfl)
      fun _ => isUniversalHom_proj _ _)
      ((congrArg (· ≫ firstRow _) h₀).trans (Subcomplex.lift_ι _ _).symm) hy
  · exact (congrArg (fun φ => (φ ≫ firstRow _) ≫ rowProj k ⦋0⦌) h₀).trans
      (duskinMap_comp_rowProj k fun _ => rfl)
  · rw [hy, Category.assoc, fibre_ι_comp, comp_const]

end PrTensor.PrOp2

end
