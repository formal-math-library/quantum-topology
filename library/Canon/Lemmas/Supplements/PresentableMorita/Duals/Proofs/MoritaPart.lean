import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.BindingPart
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ClosedArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ReadBackwards

/-!
# Closed sets of 1-morphisms as closed sets of edges of cells

In the cells of degree one in two directions of the Morita category, the 1-morphisms of a set that
contains the data of duals form a closed set of edges, in which every object with its identity in
the set has a dual.

## Main results

* `Supplements.IsClosedUnderDuals.isClosedSet`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.GammaFibred
open HigherCat.PointedMorita
open Canon (bindingShape bindingMap)
open Canon.FoldGrid (fstCollapse bindingShape_len_le_one)

noncomputable section

namespace Supplements

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}}

/-- The edges of the cells of degree one that come from the given 1-morphisms. -/
def cellEdges (P : Set (SSet.π₀ (moritaLevel S 1 1 0))) :
    Set (SSet.π₀ ((((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma)) _⦋1⦌) _⦋0⦌)) :=
  SSet.mapπ₀ (toCells S ((1 : ℕ) : SegalGamma) 1 0) '' P

/-- The identification of 1-morphisms with edges of cells is invertible. -/
theorem isIso_toCells (q : SegalGamma) (a b : ℕ) : IsIso (toCells S q a b) := by
  have := isIso_cellShapeHom a b
  have : IsIso (Prod.mkHom (𝟙 (toCanonGamma.obj q)) (cellShapeHom a b).op) :=
    (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (𝟙 _)),
      inferInstanceAs (IsIso (cellShapeHom a b).op)⟩
  exact inferInstanceAs (IsIso ((S.moritaGamma 2).map _))

/-- An edge of cells comes from the given 1-morphisms exactly when its 1-morphism is one. -/
theorem mk_toCells_mem_cellEdges_iff {P : Set (SSet.π₀ (moritaLevel S 1 1 0))}
    {x : moritaLevel S 1 1 0 _⦋0⦌} :
    SSet.π₀.mk ((toCells S ((1 : ℕ) : SegalGamma) 1 0).app _ x) ∈ cellEdges P ↔
      SSet.π₀.mk x ∈ P := by
  have := isIso_toCells (S := S) ((1 : ℕ) : SegalGamma) 1 0
  have h : Function.Injective (SSet.mapπ₀ (toCells S ((1 : ℕ) : SegalGamma) 1 0)) :=
    Function.LeftInverse.injective (g := SSet.mapπ₀ (inv (toCells S ((1 : ℕ) : SegalGamma) 1 0)))
      fun c => by rw [← SSet.mapπ₀_comp_apply, IsIso.hom_inv_id, SSet.mapπ₀_id_apply]
  exact h.mem_set_image (a := SSet.π₀.mk x)

/-- The identification of chains of 1-morphisms with chains of edges keeps restrictions. -/
theorem levelMap_toCells {q : SegalGamma} {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (w : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌) :
    levelMap θ ((toCells S q a 0).app (op ⦋0⦌) w) =
      (toCells S q a' 0).app (op ⦋0⦌) (S.restrictPoint (bindingMap θ (𝟙 _)) w) := by
  have h : ((((moritaCells S 2 1).obj q).map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((toCells S q a 0).app (op ⦋0⦌) w) =
        (toCells S q a' 0).app (op ⦋0⦌) (S.restrictPoint (bindingMap θ (𝟙 _)) w) := by
    simpa using toCells_map_apply S (𝟙 q) θ (𝟙 ⦋0⦌) w
  exact h

/-- The identification of 1-morphisms with edges of cells keeps maps of finite pointed sets. -/
theorem mapPoint_toCells {q q' : SegalGamma} (f : q ⟶ q') {a : ℕ}
    (w : ((S.moritaGamma 2).obj (toCanonGamma.obj q, op (bindingShape a 0))) _⦋0⦌) :
    mapPoint ((moritaCells S 2 1).map f) ((toCells S q a 0).app (op ⦋0⦌) w) =
      (toCells S q' a 0).app (op ⦋0⦌)
        (((S.moritaGamma 2).map (Prod.mkHom (toCanonGamma.map f) (𝟙 _))).app _ w) := by
  have h : ((((moritaCells S 2 1).map f).app (op ⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((toCells S q a 0).app (op ⦋0⦌) w) =
        (toCells S q' a 0).app (op ⦋0⦌) (((S.moritaGamma 2).map
          (Prod.mkHom (toCanonGamma.map f) (𝟙 _))).app _ w) := by
    simpa [bindingMap_id] using toCells_map_apply S f (𝟙 ⦋a⦌) (𝟙 ⦋0⦌) w
  exact h

variable {hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2)}
  {P : Set (SSet.π₀ (moritaLevel S 1 1 0))} (hP : IsClosedUnderDuals S hgood P)

include hP in
/-- The edges of cells that come from a set closed under duals form a closed set. -/
theorem IsClosedUnderDuals.isClosedSet : IsClosedSet (moritaCells S 2 1) (cellEdges P) where
  comp t := by
    obtain ⟨w, rfl⟩ := surjective_toCells S ((1 : ℕ) : SegalGamma) 2 0 t
    simp only [levelMap_toCells]
    exact fun h h' => mk_toCells_mem_cellEdges_iff.2
      (hP.comp w (mk_toCells_mem_cellEdges_iff.1 h) (mk_toCells_mem_cellEdges_iff.1 h'))
  tensor k w h := by
    obtain ⟨w, rfl⟩ := surjective_toCells S (k : SegalGamma) 1 0 w
    rw [mapPoint_toCells]
    exact mk_toCells_mem_cellEdges_iff.2
      (hP.tensor k w fun β => mk_toCells_mem_cellEdges_iff.1 (mapPoint_toCells _ w ▸ h β))

/-- Reversal fixes the identification of indices. -/
theorem revHom_cellShapeHom (σ : Fin 3 → Bool) (a b : ℕ) :
    Canon.MultiSimplex.revHom σ (cellShapeHom a b) = cellShapeHom a b := by
  funext i
  by_cases h : σ i = true
  · rw [Canon.MultiSimplex.revHom_pos σ _ h]
    match i with
    | 0 => exact SimplexCategory.rev.map_id ⦋a⦌
    | 1 => exact SimplexCategory.rev.map_id ⦋b⦌
    | 2 => exact SimplexCategory.rev.map_id ⦋0⦌
  · exact Canon.MultiSimplex.revHom_neg σ _ h

/-- Reading backwards commutes with the identification of chains with cells. -/
theorem revLevel_toCells (σ : Fin 3 → Bool) (hσ : σ (Fin.last 2) = false) (q : SegalGamma)
    (a b : ℕ) :
    toCells S q a b ≫ S.revLevel σ hσ _ _ = S.revLevel σ hσ _ _ ≫ toCells S q a b := by
  have h := (S.revMoritaGamma σ hσ).hom.naturality
    (Prod.mkHom (𝟙 (toCanonGamma.obj q)) (cellShapeHom a b).op)
  refine Eq.trans ?_ h
  refine congrArg (· ≫ S.revLevel σ hσ _ _) (congrArg (S.moritaGamma 2).map (Prod.ext rfl ?_))
  exact congrArg Quiver.Hom.op (revHom_cellShapeHom σ a b).symm

/-- An endomorphism of the ground diagram acts on the chains of points. -/
theorem groundEndo_groundPoint' {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}
    (hA : IsSegalDiagram A) (σ : ground A ⟶ ground A) {n : ℕ}
    (z : levelPoint (A.obj ((1 : ℕ) : SegalGamma)) n) :
    (groundEndo hA σ).ob (groundPoint hA z) = groundPoint hA
      ((((σ.app ((1 : ℕ) : SegalGamma)).app (op ⦋n⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z) :=
  rfl

/-- The reversal of the ground of the cells of degree one is the reading backwards in the second
direction. -/
theorem bindingReversal_groundPoint {a : ℕ}
    (x : ((S.moritaGamma 2).obj (toCanonGamma.obj ((1 : ℕ) : SegalGamma),
      op (bindingShape a 0))) _⦋0⦌) :
    (bindingReversal S hgood).ob (groundPoint (isSegalDiagram_bindingCells S hgood)
        ((toCells S ((1 : ℕ) : SegalGamma) a 0).app (op ⦋0⦌) x)) =
      groundPoint (isSegalDiagram_bindingCells S hgood)
        ((toCells S ((1 : ℕ) : SegalGamma) a 0).app (op ⦋0⦌)
          ((S.revLevel (secondDirection 1 3) (decide_eq_false (Nat.ne_of_gt one_lt_two)) _ _).app _
            x)) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (revLevel_toCells (S := S)
      (secondDirection 1 3) (decide_eq_false (Nat.ne_of_gt one_lt_two)) ((1 : ℕ) : SegalGamma) a 0)
        (op ⦋0⦌)) x
  exact (groundEndo_groundPoint' _ _ _).trans (congrArg (groundPoint _) h)

include hP in
/-- The edges of a 1-morphism of a set closed under duals lie in the set. -/
theorem IsClosedUnderDuals.restrictPoint_mem {x : moritaLevel S 1 1 0 _⦋0⦌}
    (h : SSet.π₀.mk x ∈ P) (θ : ⦋1⦌ ⟶ ⦋1⦌) :
    SSet.π₀.mk (S.restrictPoint (bindingMap θ (𝟙 ⦋0⦌)) x) ∈ P := by
  rcases SimplexCategory.eq_of_one_to_one θ with ⟨i, rfl⟩ | rfl
  · have e := hP.ends x i h
    simp only [moritaId, moritaEnd, restrictPoint_restrictPoint] at e
    refine (congrArg (fun g => SSet.π₀.mk (S.restrictPoint g x) ∈ P) ?_).mp e
    funext j
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  · rw [bindingMap_id]
    have e : S.restrictPoint (𝟙 (bindingShape 1 0)) x = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        ((S.moritaGamma 2).map_id (Canon.SegalGamma.mk 1, op (bindingShape 1 0))) (op ⦋0⦌)) x
    exact (congrArg (fun t => SSet.π₀.mk t ∈ P) e).mpr h

include hP in
/-- The family of a 1-morphism of the set has its total edges in the set. -/
theorem IsClosedUnderDuals.hasTotalsIn {x : moritaLevel S 1 1 0 _⦋0⦌} (h : SSet.π₀.mk x ∈ P) :
    HasTotalsIn (isSegalDiagram_bindingCells S hgood) (cellEdges P)
      (groundFamily (isSegalDiagram_bindingCells S hgood)
        ((toCells S ((1 : ℕ) : SegalGamma) 1 0).app (op ⦋0⦌) x)) :=
  (hasTotalsIn_groundFamily_iff _ _).2 fun θ =>
    (congrArg (fun t => SSet.π₀.mk t ∈ cellEdges P) (levelMap_toCells θ x)).mpr
      (mk_toCells_mem_cellEdges_iff.2 (hP.restrictPoint_mem h θ))

variable (hgood) in
/-- The family of an object has its total edges in a set exactly when its identity does. -/
theorem hasTotalsIn_object_iff {x : moritaLevel S 1 0 0 _⦋0⦌} :
    HasTotalsIn (isSegalDiagram_bindingCells S hgood) (cellEdges P)
      (groundFamily (isSegalDiagram_bindingCells S hgood)
        ((toCells S ((1 : ℕ) : SegalGamma) 0 0).app (op ⦋0⦌) x)) ↔
      SSet.π₀.mk (moritaId x) ∈ P := by
  have e : ∀ θ : ⦋1⦌ ⟶ ⦋0⦌, SSet.π₀.mk (levelMap θ
      ((toCells S ((1 : ℕ) : SegalGamma) 0 0).app (op ⦋0⦌) x)) ∈ cellEdges P ↔
        SSet.π₀.mk (moritaId x) ∈ P := fun θ => by
    rw [Subsingleton.elim θ (SimplexCategory.σ 0)]
    exact (congrArg (fun t => SSet.π₀.mk t ∈ cellEdges P)
      (levelMap_toCells (SimplexCategory.σ 0) x)).to_iff.trans mk_toCells_mem_cellEdges_iff
  rw [hasTotalsIn_groundFamily_iff]
  exact ⟨fun h => (e _).1 (h (SimplexCategory.σ 0)), fun h θ => (e θ).2 h⟩

/-- Restriction along a map of indices of a chain read backwards. -/
theorem restrictPoint_revLevel (σ : Fin 3 → Bool) (hσ : σ (Fin.last 2) = false)
    {q : Canon.SegalGamma} {v v' : Canon.MultiSimplex 3} (g : v' ⟶ v)
    (x : ((S.moritaGamma 2).obj (q, op v)) _⦋0⦌) :
    S.restrictPoint g ((S.revLevel σ hσ q v).app (op ⦋0⦌) x) =
      (S.revLevel σ hσ q v').app (op ⦋0⦌)
        (S.restrictPoint (Canon.MultiSimplex.revHom σ g) x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app ((S.revMoritaGamma σ hσ).hom.naturality
    (Prod.mkHom (𝟙 q) g.op : (q, op v) ⟶ (q, op v'))) (op ⦋0⦌)) x).symm

include hP in
/-- The reverse of an object with identity in the set has its identity in the set. -/
theorem IsClosedUnderDuals.moritaId_revLevel_mem (σ : Fin 3 → Bool) (hσ : σ (Fin.last 2) = false)
    {x : moritaLevel S 1 0 0 _⦋0⦌} (h : SSet.π₀.mk (moritaId x) ∈ P) :
    SSet.π₀.mk (moritaId ((S.revLevel σ hσ _ _).app (op ⦋0⦌) x)) ∈ P := by
  refine (congrArg (fun t => SSet.π₀.mk t ∈ P) (restrictPoint_revLevel σ hσ fstCollapse x)).mpr ?_
  have e : Canon.MultiSimplex.revHom σ fstCollapse = fstCollapse := by
    funext i
    match i with
    | 0 => exact Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _
    | 1 => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
    | 2 => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  rw [e]
  exact hP.reverse σ hσ _ h

/-- **Objects with identity in the set have duals there**, the partner being the reverse. -/
theorem IsClosedUnderDuals.exists_duals (K : PointPairs (bindingReversal S hgood))
    (hcap : ∀ z, K.cap (a := 0) zero_le_one z = pointCap S (n := 2) one_le_two hgood (j := 1)
      one_pos one_lt_two (a := 0) zero_le_one z)
    (hcup : ∀ z, K.cup (a := 0) zero_le_one z = pointCup S (n := 2) one_le_two hgood (j := 1)
      one_pos one_lt_two (a := 0) zero_le_one z)
    (O : (hP.isClosedSet.isPart (isSegalDiagram_bindingCells S hgood)).part.Ob 0)
    (hO : K.reversal.IsPoint O.1) :
    ∃ D : (Ground.part (hP.isClosedSet.isPart (isSegalDiagram_bindingCells S hgood))).Duals O,
      D.σB.1 = K.reversal.σ.ob O.1 ∧ D.duals.e = K.reversal.cap O.1 := by
  obtain ⟨O, hO'⟩ := O
  obtain ⟨-, z, rfl⟩ := hO
  obtain ⟨x, rfl⟩ := surjective_toCells S ((1 : ℕ) : SegalGamma) 0 0 z
  obtain ⟨c⟩ := Canon.FoldGrid.exists_discData x
  refine hP.isClosedSet.exists_duals_of_pairs K _ hO' ?_
  rw [hcap, hcup]
  have hx : SSet.π₀.mk (moritaId x) ∈ P := (hasTotalsIn_object_iff hgood).1 hO'
  obtain ⟨L, a₁, a₂, hLE, a₁s, a₁t, a₂s, a₂t, g, hLp⟩ := exists_bindingData_pointCap S hgood x c
  obtain ⟨M, b₁, b₂, hME, b₁s, b₁t, b₂s, b₂t, g', hMo⟩ := exists_bindingData_pointCup S hgood x c
  obtain ⟨w, hw⟩ := exists_groundEndo_eq_ofPoint S hgood x
  obtain ⟨d₀, -⟩ := Mor.exists_eq_ofArrow (hasSegalEquivalences_hoFunctor
    (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood))) a₂ a₂s (a₂t.trans hw)
  obtain ⟨H⟩ := exists_horizontalSnake_of_discData S hgood c w d₀ a₁ a₂ b₁ b₂ g g' a₁s a₂s b₁s b₂s
    (a₁t.trans (groundPoint_eq_ofPoint _ (cellPointOfShape S x))) (a₂t.trans hw) (b₁t.trans hw)
    (b₂t.trans (groundPoint_eq_ofPoint _ (cellPointOfShape S x)))
  have edge : ∀ {E : (groundCalculus (isSegalDiagram_bindingCells S hgood)).Ob 1}
      {y : moritaLevel S 1 1 0 _⦋0⦌},
        E = Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 1 y) → SSet.π₀.mk y ∈ P →
          HasTotalsIn (isSegalDiagram_bindingCells S hgood) (cellEdges P)
            (WeakCalculus.Family.of E) := by
    rintro _ y rfl hy
    exact (congrArg (fun E => HasTotalsIn (isSegalDiagram_bindingCells S hgood) (cellEdges P)
      (WeakCalculus.Family.of E)) (groundPoint_eq_ofPoint _ _)).mp (hP.hasTotalsIn hy)
  have hσ : HasTotalsIn (isSegalDiagram_bindingCells S hgood) (cellEdges P)
      (WeakCalculus.Family.of ((bindingReversal S hgood).ob
        (groundPoint (isSegalDiagram_bindingCells S hgood) (cellPointOfShape S x)))) :=
    (congrArg (fun E => HasTotalsIn (isSegalDiagram_bindingCells S hgood) (cellEdges P)
      (WeakCalculus.Family.of E)) (bindingReversal_groundPoint x)).mpr
        ((hasTotalsIn_object_iff hgood).2 (hP.moritaId_revLevel_mem _ _ hx))
  have path : ∀ {γ : moritaLevel S 1 1 0 _⦋1⦌} {s t : moritaLevel S 1 1 0 _⦋0⦌},
      (moritaLevel S 1 1 0).δ 1 γ = s → (moritaLevel S 1 1 0).δ 0 γ = t →
        SSet.π₀.mk t ∈ P → SSet.π₀.mk s ∈ P := by
    rintro γ _ _ rfl rfl h
    exact (SSet.π₀.sound (SSet.Edge.mk' γ)) ▸ h
  have hL := edge hLE (by
    obtain ⟨γ, -, h₁, h₀, -⟩ := c.exists_path_edgeFst hgood
    exact path h₁ h₀ (hP.cap x hx))
  have hM := edge hME (by
    obtain ⟨γ, -, h₁, h₀, -⟩ := c.exists_path_edgeFstRev hgood
    exact path h₁ h₀ (hP.cup x hx))
  intro hs hs'
  refine hP.isClosedSet.exists_duals_of_bindingData L M
    ((src_pointCap S (n := 2) one_le_two hgood (j := 1) one_pos one_lt_two (a := 0)
      zero_le_one (cellPointOfShape S x)).trans
      ((groundHom _).ob_ten _ _).symm)
    (tgt_pointCap S (n := 2) one_le_two hgood (j := 1) one_pos one_lt_two (a := 0)
      zero_le_one (cellPointOfShape S x))
    (src_pointCup S (n := 2) one_le_two hgood (j := 1) one_pos one_lt_two (a := 0)
      zero_le_one (cellPointOfShape S x))
    ((tgt_pointCup S (n := 2) one_le_two hgood (j := 1) one_pos one_lt_two (a := 0)
      zero_le_one (cellPointOfShape S x)).trans
      ((groundHom _).ob_ten _ _).symm) hs hs' ?_ hO' hσ hL hM
  rw [hLE, hME, hLp, hMo, hw, groundPoint_eq_ofPoint _ (cellPointOfShape S x)]
  exact H

include hP in
/-- **Left adjoints in the set**: a pinned edge of cells that comes from the set is the third edge
of a chain with a unit and a counit, all of whose edges come from the set. -/
theorem IsClosedUnderDuals.hasTriangleDataIn :
    HasTriangleDataIn ((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma)) (cellEdges P) 2 3 := by
  intro hW c hc
  obtain ⟨x, hx⟩ := surjective_toCells S ((1 : ℕ) : SegalGamma) 1 0
    (mapPoint (pinnedι ((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma))) c)
  have hxP : SSet.π₀.mk x ∈ P := mk_toCells_mem_cellEdges_iff.1 (hx ▸ hc)
  refine IsClosedSet.exists_isTriangleData (isSegalDiagram_bindingCells S hgood) hP.isClosedSet
    (pointPairs S one_le_two hgood one_pos one_lt_two).reversal
    (hP.exists_duals _ (pointPairs_cap S one_le_two hgood one_pos one_lt_two _)
      (pointPairs_cup S one_le_two hgood one_pos one_lt_two _)) hW c ⟨le_rfl, _, rfl⟩ ?_ ?_
  · exact hx ▸ hP.hasTotalsIn hxP
  · have e : (bindingReversal S hgood).families.ob (n := 1) (groundFamily _ (mapPoint
        (pinnedι ((moritaCells S 2 1).obj ((1 : ℕ) : SegalGamma))) c)) =
          groundFamily (isSegalDiagram_bindingCells S hgood)
            ((toCells S ((1 : ℕ) : SegalGamma) 1 0).app (op ⦋0⦌) ((S.revLevel
              (secondDirection 1 3) (decide_eq_false (Nat.ne_of_gt one_lt_two)) _ _).app _ x)) :=
      hx ▸ ((bindingReversal S hgood).family_of _).trans
        (congrArg WeakCalculus.Family.of (bindingReversal_groundPoint x))
    exact (congrArg (HasTotalsIn _ _) e).mpr (hP.hasTotalsIn (hP.reverse _ _ _ hxP))

end Supplements
