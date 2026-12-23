import Canon.Other.Proofs.HigherCategory.Morita.Pointed
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.UnitPaths
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.OneSmash
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCells
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.CommaSection
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.DesignatedLift
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.PointedLift
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CellTuples

/-!
# Extending an algebra to grids with empty cells

An algebra over `(Δ^op)^n`, `n ≥ 1`, extends to partial grids: at the empty cells it takes the unit,
its value at the grid without cells. On full grids it is the given one.

## Main results

* `Canon.EnAlgebra.exists_partialGrid`
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

namespace PartialGrid

/-- The partial grid of one disc of a partial grid. -/
noncomputable def single (X : PartialGrid n) (s : Fin X.size.card) : PartialGrid n where
  index := MultiSimplex.one n
  coord i _ := X.coord i (finPiFinEquiv.symm (X.cell s) i)
  radius := X.radius
  radius_pos := X.radius_pos
  spaced _ (e e' : Fin 1) h := absurd h (Subsingleton.elim e e').not_lt
  size := SegalGamma.mk 1
  cell _ := finPiFinEquiv fun _ ↦ (0 : Fin 1)
  cell_injective _ _ _ := Subsingleton.elim (α := Fin 1) _ _
  inside _ := X.inside s

/-- The map onto one disc. -/
noncomputable def toSingle (X : PartialGrid n) (s : Fin X.size.card) : X ⟶ single X s :=
  ⟨MultiSimplex.cellMap (finPiFinEquiv.symm (X.cell s)), fun s' γ h ↦ by
    obtain rfl : s' = s := X.cell_injective (finPiFinEquiv.symm.injective (funext fun i ↦
      (MultiSimplex.covers_cellMap_iff _ i _ _).1
        ((SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1 h i)))
    exact ⟨(0 : Fin 1), finPiFinEquiv.symm.injective (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _),
      by simp [centre, single]⟩⟩

theorem occupiedMap_toSingle (X : PartialGrid n) (s : Fin X.size.card) :
    occupiedMap (toSingle X s) = SegalGamma.proj X.size.card s := by
  refine SegalGamma.Hom.ext (funext fun s' ↦ Option.ext fun (t : Fin 1) ↦ ?_)
  obtain rfl := Subsingleton.elim t 0
  rw [show (SegalGamma.proj X.size.card s).toFun s' = if s' = s then some 0 else none from rfl]
  refine (occupiedMap_eq_some_iff _ _ _).trans
    ((SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).trans
      ⟨fun h ↦ if_pos (X.cell_injective (finPiFinEquiv.symm.injective (funext fun i ↦
        (MultiSimplex.covers_cellMap_iff _ i _ _).1 (h i)))),
      fun h i ↦ (MultiSimplex.covers_cellMap_iff _ i _ _).2 ?_⟩)
  by_cases hs : s' = s
  · rw [hs]
  · rw [if_neg hs] at h
    cases h

/-- A linear order collapsed onto one edge around one of its edges. -/
def collapse {a : SimplexCategory} (c : Fin a.len) : a ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun x ↦ if x ≤ c.castSucc then (0 : Fin 2) else 1
      monotone' := fun x y h ↦ by
        show (if x ≤ c.castSucc then (0 : Fin 2) else 1) ≤ if y ≤ c.castSucc then (0 : Fin 2) else 1
        split_ifs with hx hy hy
        exacts [le_refl (0 : Fin 2), Fin.zero_le _, absurd (h.trans hy) hx, le_refl (1 : Fin 2)] }

theorem eq_of_covers_collapse {a : SimplexCategory} {c j : Fin a.len} {z : Fin 1}
    (h : SegalGamma.Covers (collapse c) j z) : j = c := by
  obtain rfl := Subsingleton.elim z 0
  have h₁ : ((if j.castSucc ≤ c.castSucc then (0 : Fin 2) else 1 : Fin 2) : ℕ) ≤ 0 := h.1
  have h₂ : 0 < ((if j.succ ≤ c.castSucc then (0 : Fin 2) else 1 : Fin 2) : ℕ) := h.2
  apply Fin.ext
  split_ifs at h₁ h₂ <;>
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_one] at * <;> omega

/-- One disc inside its grid, the other cells empty. -/
noncomputable def fromSingle (X : PartialGrid n) (s : Fin X.size.card) : single X s ⟶ X :=
  ⟨fun i ↦ collapse (finPiFinEquiv.symm (X.cell s) i), fun _ _ h ↦
    ⟨s, finPiFinEquiv.symm.injective (funext fun i ↦
      (eq_of_covers_collapse ((SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1 h i)).symm),
      by simp [centre, single]⟩⟩

theorem ofSimplicesHom_comp_proj {a b : MultiSimplex n} (θ : a ⟶ b)
    {z : Fin (∏ i, (a i).len)} {γ : Fin (∏ i, (b i).len)}
    (h : ∀ β, (∀ i, SegalGamma.Covers (θ i) (finPiFinEquiv.symm z i)
      (finPiFinEquiv.symm β i)) ↔ β = γ) :
    SegalGamma.ofSimplicesHom θ ≫ SegalGamma.proj _ z = SegalGamma.proj _ γ := by
  refine SegalGamma.Hom.ext (funext fun β ↦ Option.ext fun (r : Fin 1) ↦ ?_)
  obtain rfl := Subsingleton.elim r 0
  show ((SegalGamma.ofSimplicesHom θ).toFun β).bind (SegalGamma.proj _ z).toFun = some 0 ↔
    (if β = γ then some (0 : Fin 1) else none) = some 0
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, hx, hx'⟩
    obtain rfl : x = z := by
      by_contra hne
      simp [SegalGamma.proj, hne] at hx'
    rw [if_pos ((h β).1 ((SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1 hx))]
  · intro hβ
    refine ⟨z, (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2 ((h β).2 ?_), if_pos rfl⟩
    by_contra hne
    rw [if_neg hne] at hβ
    cases hβ

/-- An arrow onto one disc restricts on that disc to one over an inert map of multi-simplices. -/
theorem isInert_fromSingle_comp {X Y : PartialGrid n} {t : Fin Y.size.card}
    (h : X ⟶ single Y t) {s : Fin X.size.card} (hs : (occupiedMap h).toFun s = some (0 : Fin 1)) :
    MultiSimplex.IsInert ((fromSingle X s ≫ h).1 : MultiSimplex.one n ⟶ MultiSimplex.one n) := by
  intro i (j : Fin 1)
  obtain rfl := Subsingleton.elim j 0
  have hi := (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1
    ((occupiedMap_eq_some_iff h s (0 : Fin 1)).1 hs) i
  let c : Fin (X.index i).len := finPiFinEquiv.symm (X.cell s) i
  have h₀ : ((h.1 i).toOrderHom (Fin.castSucc (0 : Fin 1)) : ℕ) ≤ c := by
    convert hi.1 using 4
    exact congrArg Fin.castSucc (Subsingleton.elim (α := Fin 1) _ _)
  have h₁ : (c : ℕ) < ((h.1 i).toOrderHom (Fin.succ (0 : Fin 1)) : ℕ) := by
    convert hi.2 using 4
    exact congrArg Fin.succ (Subsingleton.elim (α := Fin 1) _ _)
  show ((if (h.1 i).toOrderHom (Fin.succ (0 : Fin 1)) ≤ c.castSucc then (0 : Fin 2) else 1 :
      Fin 2) : ℕ) =
    ((if (h.1 i).toOrderHom (Fin.castSucc (0 : Fin 1)) ≤ c.castSucc then (0 : Fin 2) else 1 :
      Fin 2) : ℕ) + 1
  rw [if_neg (fun hle ↦ absurd (Fin.le_def.1 hle) (Nat.not_le.2 h₁)), if_pos (Fin.le_def.2 h₀)]
  rfl

variable {O : SegalGamma} {e : (S.diagram.obj O) _⦋0⦌}
  (u : NerveSection (nerveMap (𝟭 (PartialGrid n))) (SSet.commaDiagram (insertUnits S O e)))

/-- The objects at the occupied cells of a section of designated paths. -/
noncomputable def occupiedSection : NerveSection (nerveMap (occupied n)) S.diagram :=
  ((u.push (SSet.commaDiagramStart _)).push (Functor.whiskerLeft (occupied n)
    (SSet.pointedDiagram.forget S.diagram (S.pointing O e)))).ofComp

/-- The paths of a section, forgetting the units. -/
noncomputable def cellPaths :
    NerveSection (nerveMap (CategoryTheory.Prod.fst (PartialGrid n) (Fin 2) ⋙ 𝟭 _))
      ((toBase n ⋙ SegalGamma.ofSimplices n) ⋙ S.diagram) :=
  (NerveSection.pathFamily u).push (Functor.whiskerLeft (toBase n ⋙ SegalGamma.ofSimplices n)
    (SSet.pointedDiagram.forget S.diagram (S.pointing O e)))

/-- An arrow of partial grids at one time. -/
abbrev atLevel (i : Fin 2) {X W : PartialGrid n} (k : X ⟶ W) :
    ((X, i) : PartialGrid n × Fin 2) ⟶ (W, i) :=
  (k, 𝟙 i)

/-- The vertical arrow over a partial grid. -/
abbrev vertical (X : PartialGrid n) : ((X, 0) : PartialGrid n × Fin 2) ⟶ (X, 1) :=
  (𝟙 X, homOfLE (Fin.zero_le 1))

theorem arrowValue_vertical (X : PartialGrid n) :
    (cellPaths u).arrowValue (vertical X) = (underlyingObjects S O e _).app _
      (track X (u.app (m := op ⦋0⦌) (ComposableArrows.mk₀ X))) := by
  refine congrArg ((underlyingObjects S O e _).app (op ⦋1⦌)) ?_
  let x' : (nerve (PartialGrid n)).obj (op ⦋1⦌) :=
    ComposableArrows.mk₁ (vertical X) ⋙ CategoryTheory.Prod.fst _ _
  have ht : NerveSection.timeSimplex (D := PartialGrid n)
      (ComposableArrows.mk₁ (vertical X) : ComposableArrows _ 1) = SSet.stdSimplex.objMk₁.{u} 1 :=
    SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
  have h := NerveSection.map_pathValue_of_eq u (SimplexCategory.σ 0).op
    (ComposableArrows.mk₀ X : (nerve (PartialGrid n)).obj (op ⦋0⦌)) (y := x')
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (a := 𝟙 X) ((Category.id_comp _).trans (Category.id_comp _)).symm
    (SSet.stdSimplex.objMk₁.{u} 1)
  show u.pathValue x' (NerveSection.timeSimplex _) = _
  rw [ht]
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app
    ((cellObjects S O e).map_id X) _) _).symm.trans h).trans ?_
  exact congrArg ((SSet.commaSpace.cylinder _).app _) (Prod.ext rfl
    (SSet.stdSimplex.objEquiv.injective (Category.comp_id _).symm))

variable (hu : ∀ X : PartialGrid n, IsDesignated X (u.app (m := op ⦋0⦌) (ComposableArrows.mk₀ X)))
  (htop : ∀ {X W : PartialGrid n} (k : X ⟶ W), MultiSimplex.IsInert k.1 →
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((cellPaths u).arrowValue (atLevel 1 k))))

include hu htop in
/-- Over an inert map of multi-simplices keeping an occupied cell the values there are
equivalent. -/
theorem isEquivalenceEdge_proj_of_isInert {X W : PartialGrid n} (k : X ⟶ W)
    (hk : MultiSimplex.IsInert k.1) {s : Fin X.size.card} {t : Fin W.size.card}
    (hst : SegalGamma.ofSimplicesHom k.1 ≫ SegalGamma.proj _ (W.cell t) =
      SegalGamma.proj _ (X.cell s)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.diagram.map (SegalGamma.proj W.size.card t)).app _
      ((occupiedSection u).arrowValue k))) := by
  have := S.isQuasicategory (SegalGamma.mk 1)
  let T := cellPaths u
  let pr := S.diagram.map (SegalGamma.proj _ (W.cell t))
  have hvert : ∀ (V : PartialGrid n) (r : Fin V.size.card), SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      ((S.diagram.map (SegalGamma.proj _ (V.cell r))).app _ (T.arrowValue (vertical V)))) := by
    intro V r
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (SSet.isEquivalenceEdge_mk'_app (hu V) (S.diagram.map (SegalGamma.proj V.size.card r)))
    refine Eq.trans ?_ (congrArg (fun z ↦ (S.diagram.map _).app _ z) (arrowValue_vertical u V).symm)
    rw [← V.lookupHom_comp_proj, S.diagram.map_comp]
    exact congrArg (fun z ↦ (S.diagram.map (SegalGamma.proj V.size.card r)).app _ z)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((SSet.pointedDiagram.forget S.diagram (S.pointing O e)).naturality V.lookupHom) _) _)
  let bot := atLevel 0 k
  let top := atLevel 1 k
  have hsq : bot ≫ vertical W = vertical X ≫ top :=
    Prod.ext ((Category.comp_id k).trans (Category.id_comp k).symm) (Subsingleton.elim _ _)
  obtain ⟨w, w₀, w₁, w₂⟩ := T.exists_triangle (vertical X) top
  obtain ⟨v, v₀, v₁, v₂⟩ := T.exists_triangle bot (vertical W)
  have h₁ : SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' (pr.app _ (T.arrowValue (vertical X ≫ top)))) := by
    rw [← w₁]
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
      (NatTrans.naturality_apply pr _ _).symm
      ((isEquivalenceEdge_triangle_left (pr.app _ w) ?_).1 ?_)
    · refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ (hvert X s)
      rw [← hst, S.diagram.map_comp]
      exact ((NatTrans.naturality_apply pr _ _).symm.trans (congrArg (pr.app _) w₂)).symm
    · exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
        ((congrArg (pr.app _) w₀.symm).trans (NatTrans.naturality_apply pr _ _))
        (SSet.isEquivalenceEdge_mk'_app (htop k hk) pr)
  rw [← hsq, ← v₁] at h₁
  replace h₁ := SSet.isEquivalenceEdge_of_edge_eq (e' := SSet.Edge.mk' _)
    (NatTrans.naturality_apply pr _ _) h₁
  have h₂ := (isEquivalenceEdge_triangle _ (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
    ((congrArg (pr.app _) v₀.symm).trans (NatTrans.naturality_apply pr _ _)) (hvert W t))).2 h₁
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ h₂
  refine ((NatTrans.naturality_apply pr _ _).symm.trans (congrArg (pr.app _) (v₂.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (((toBase n ⋙ SegalGamma.ofSimplices n) ⋙ S.diagram).map_id W) _) _)))).trans ?_
  let x' : (nerve (PartialGrid n)).obj (op ⦋1⦌) :=
    ComposableArrows.mk₁ bot ⋙ CategoryTheory.Prod.fst _ _
  have ht : NerveSection.timeSimplex (D := PartialGrid n)
      (ComposableArrows.mk₁ bot : ComposableArrows _ 1) = SSet.stdSimplex.const.{u} 1 0 _ :=
    SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
  have hstart : T.arrowValue bot =
      (S.diagram.map W.cellHom).app _ ((occupiedSection u).app x') := by
    show (underlyingObjects S O e _).app _ (u.pathValue x' (NerveSection.timeSimplex _)) = _
    rw [ht, NerveSection.pathValue_zero]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((SSet.pointedDiagram.forget S.diagram (S.pointing O e)).naturality W.cellHom) _) _
  rw [hstart]
  refine Eq.trans ?_ (NerveSection.map_app_congr (occupiedSection u)
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm :
      x' = ComposableArrows.mk₁ k) _ _ (Category.id_comp _).symm)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) _)
      _).symm.trans ?_
  refine congrArg (fun a ↦ (S.diagram.map a).app _ _) ?_
  exact (congrArg (W.cellHom ≫ ·) (W.lookupHom_comp_proj t).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) W.cellHom_comp_lookupHom).trans
      (Category.id_comp _)))

include hu htop in
/-- Arrows onto one disc, the image of one disc only, are carried to equivalences. -/
theorem isEquivalenceEdge_single {X Y : PartialGrid n} {t : Fin Y.size.card} (h : X ⟶ single Y t)
    {s : Fin X.size.card} (hh : occupiedMap h = SegalGamma.proj X.size.card s) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((occupiedSection u).arrowValue h)) := by
  have h₁ : ∀ {V W : PartialGrid n} {r : Fin W.size.card} (k : V ⟶ single W r),
      MultiSimplex.IsInert k.1 → ∀ q, SegalGamma.ofSimplicesHom k.1 ≫
        SegalGamma.proj _ ((single W r).cell (0 : Fin 1)) = SegalGamma.proj _ (V.cell q) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((occupiedSection u).arrowValue k)) :=
    fun {_ _ _} k hk q hq ↦ S.isEquivalenceEdge_of_proj (SegalGamma.mk 1) _ fun (β : Fin 1) ↦ by
      obtain rfl := Subsingleton.elim β 0
      exact isEquivalenceEdge_proj_of_isInert u hu htop k hk hq
  have hcell : ∀ {V : PartialGrid n} (r : Fin V.size.card),
      SegalGamma.ofSimplicesHom (toSingle V r).1 ≫
          SegalGamma.proj _ ((single V r).cell (0 : Fin 1)) =
        SegalGamma.proj _ (V.cell r) := fun {V} r ↦ by
    refine ofSimplicesHom_comp_proj _ fun β ↦ ?_
    exact ⟨fun hβ ↦ finPiFinEquiv.symm.injective (funext fun i ↦
        (MultiSimplex.covers_cellMap_iff _ i _ _).1 (hβ i)),
      fun e i ↦ (MultiSimplex.covers_cellMap_iff _ i _ _).2 (by rw [e])⟩
  have hone : ∀ {V W : PartialGrid n} {q : Fin V.size.card} {r : Fin W.size.card}
      (k : single V q ⟶ single W r), MultiSimplex.IsInert k.1 →
      SegalGamma.ofSimplicesHom k.1 ≫ SegalGamma.proj _ ((single W r).cell (0 : Fin 1)) =
        SegalGamma.proj _ ((single V q).cell (0 : Fin 1)) := fun {V W q r} k hk ↦ by
    refine ofSimplicesHom_comp_proj _ fun β ↦ ⟨fun _ ↦
      finPiFinEquiv.symm.injective (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _),
      fun _ i ↦ ?_⟩
    have hi : ((k.1 i).toOrderHom (Fin.succ (0 : Fin 1)) : ℕ) =
      ((k.1 i).toOrderHom (Fin.castSucc (0 : Fin 1)) : ℕ) + 1 := hk i (0 : Fin 1)
    have h2 : ((k.1 i).toOrderHom (Fin.succ (0 : Fin 1)) : ℕ) < 2 :=
      ((k.1 i).toOrderHom _).2
    have hz : finPiFinEquiv.symm ((single W r).cell (0 : Fin 1)) i = (0 : Fin 1) :=
      Subsingleton.elim (α := Fin 1) _ _
    have hb : ((finPiFinEquiv.symm β i : Fin 1) : ℕ) = 0 := Nat.lt_one_iff.1 (Fin.is_lt _)
    rw [hz]
    unfold SegalGamma.Covers
    omega
  let g := fromSingle X s
  have hX := h₁ (toSingle X s) (MultiSimplex.isInert_cellMap _) s (hcell s)
  have hkX : MultiSimplex.IsInert (g ≫ toSingle X s).1 :=
    isInert_fromSingle_comp _ (by rw [occupiedMap_toSingle]; exact if_pos rfl)
  have hgh : MultiSimplex.IsInert (g ≫ h).1 :=
    isInert_fromSingle_comp _ (by rw [hh]; exact if_pos rfl)
  have := (NerveSection.isEquivalenceEdge_comp_iff_of_right (fun X ↦ S.isQuasicategory X)
    (occupiedSection u) g (toSingle X s) hX).2 (h₁ _ hkX (0 : Fin 1) (hone _ hkX))
  obtain ⟨w, w₀, w₁, w₂⟩ := (occupiedSection u).exists_triangle g h
  have : SSet.Quasicategory (S.diagram.obj ((occupied n).obj (single Y t))) :=
    S.isQuasicategory _
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) w₀
    ((isEquivalenceEdge_triangle_left w ?_).2
      (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) w₁.symm
          (h₁ _ hgh (0 : Fin 1) (hone _ hgh))))
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ ‹SSet.IsEquivalenceEdge_o _›
  exact (congrArg (fun a ↦ (S.diagram.map a).app _ _)
    ((occupiedMap_toSingle X s).trans hh.symm)).trans w₂.symm

include hu htop in
/-- The edges over inert maps of occupied cells are carried to equivalences. -/
theorem isEquivalenceEdge_occupiedSection {X Y : PartialGrid n} (g : X ⟶ Y)
    (hg : SegalGamma.IsInert (occupiedMap g)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((occupiedSection u).arrowValue g)) := by
  refine S.isEquivalenceEdge_of_proj Y.size _ fun t ↦ ?_
  obtain ⟨s, hs, huniq⟩ := hg t
  have hh : occupiedMap (g ≫ toSingle Y t) = SegalGamma.proj X.size.card s := by
    refine ((occupied n).map_comp g (toSingle Y t)).trans ?_
    show occupiedMap g ≫ occupiedMap (toSingle Y t) = _
    rw [occupiedMap_toSingle]
    refine SegalGamma.Hom.ext (funext fun s' ↦ ?_)
    show ((occupiedMap g).toFun s').bind (SegalGamma.proj Y.size.card t).toFun = _
    by_cases h : s' = s
    · subst h
      simp [hs, SegalGamma.proj]
    · rcases h' : (occupiedMap g).toFun s' with - | t'
      · simp [SegalGamma.proj, h]
      · have : t' ≠ t := fun e ↦ h (huniq s' (e ▸ h'))
        simp [SegalGamma.proj, h, this]
  have hk := isEquivalenceEdge_single u hu htop (toSingle Y t) (occupiedMap_toSingle Y t)
  have := (NerveSection.isEquivalenceEdge_comp_iff_of_right (fun X ↦ S.isQuasicategory X)
    (occupiedSection u) g (toSingle Y t) hk).2 (isEquivalenceEdge_single u hu htop _ hh)
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ this
  exact congrArg (fun a ↦ (S.diagram.map a).app _ _) (occupiedMap_toSingle Y t)

end PartialGrid

namespace EnAlgebra

/-- The algebra with values read at the cells. -/
noncomputable def atCells (A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))) :
    EnAlgebra (SegalGamma.ofSimplices n ⋙ S.diagram) :=
  EnAlgebra.map A (S.oneLabel n)

/-- The unit of an algebra, at the grid without cells. -/
noncomputable def unitValue (A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))) :
    (S.diagram.obj ((SegalGamma.ofSimplices n).obj (op (MultiSimplex.zero n)))) _⦋0⦌ :=
  A.atCells.1.app (m := op ⦋0⦌) (ComposableArrows.mk₀ (op (MultiSimplex.zero n)))

variable (hn : 1 ≤ n) (A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1)))

include hn in
theorem card_cells_zero :
    ((SegalGamma.ofSimplices n).obj (op (MultiSimplex.zero n))).card = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) rfl

/-- The grid without cells is initial in `(Δ^op)^n`. -/
def isInitialZero (n : ℕ) : IsInitial (op (MultiSimplex.zero n) : (MultiSimplex n)ᵒᵖ) :=
  IsInitial.ofUniqueHom (fun k ↦ (MultiSimplex.toZero k.unop).op) fun _ _ ↦
    Quiver.Hom.unop_inj (funext fun _ ↦ SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))

/-- The algebra in the objects under its unit, over partial grids. -/
noncomputable def underUnit : NerveSection (nerveMap (𝟭 (PartialGrid n)))
    (PartialGrid.cellObjects (n := n) S _ A.unitValue) :=
  (NerveSection.pointedLift (isInitialZero n)
    ({ app := fun k ↦ (S.pointing _ A.unitValue).app ((SegalGamma.ofSimplices n).obj k)
       naturality := fun _ _ f ↦
        (S.pointing _ A.unitValue).naturality ((SegalGamma.ofSimplices n).map f) } :
      (Functor.const _).obj Δ[0] ⟶ SegalGamma.ofSimplices n ⋙ S.diagram)
    A.atCells.1 fun _ ↦ congrArg (fun a ↦ SSet.yonedaEquiv.symm
      ((S.diagram.map a).app _ A.unitValue)) (SegalGamma.Hom.ext (funext fun i ↦
        (card_cells_zero hn ▸ i : Fin 0).elim0))).alongFunctor (PartialGrid.toBase n)

theorem exists_unitPaths :
    ∃ u : NerveSection (nerveMap (𝟭 (PartialGrid n)))
        (SSet.commaDiagram (PartialGrid.insertUnits S _ A.unitValue)),
      (∀ x : (nerve (PartialGrid n)) _⦋0⦌, PartialGrid.IsDesignated _ (u.app x)) ∧
      ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve (PartialGrid n)).obj m),
        (u.push (SSet.commaDiagramEnd _)).app x = (A.underUnit hn).app x := by
  choose z hz hzt using fun x : (nerve (PartialGrid n)) _⦋0⦌ ↦
    PartialGrid.exists_designated (card_cells_zero hn) _ ((A.underUnit hn).app x)
  obtain ⟨u, hu, hut⟩ := NerveSection.exists_lift_of_designated (SSet.commaDiagramEnd _)
    (A.underUnit hn) (fun X ↦ {r | PartialGrid.IsDesignated X r}) z hz hzt
    fun X _ a b hab ha ↦ PartialGrid.exists_filler_comma (card_cells_zero hn) X a b hab ha
  exact ⟨u, fun x ↦ (hu x).symm ▸ hz x, hut⟩

theorem cellHom_ofGrid (X : GridDiscs n) : ((PartialGrid.ofGrid n).obj X).cellHom = 𝟙 _ := rfl

theorem lookupHom_ofGrid (X : GridDiscs n) : ((PartialGrid.ofGrid n).obj X).lookupHom = 𝟙 _ :=
  (Category.id_comp _).symm.trans ((PartialGrid.ofGrid n).obj X).cellHom_comp_lookupHom

include hn in
/-- An algebra extends to partial grids, with units at the empty cells: on full grids it is the
given one and it is coCartesian over inert maps of occupied cells. -/
theorem exists_partialGrid :
    ∃ B : NerveSection (nerveMap (PartialGrid.occupied n)) S.diagram,
      (∀ e : (nerve (PartialGrid n)) _⦋1⦌,
        SegalGamma.IsInert ((PartialGrid.occupied n).map (e : ComposableArrows _ 1).hom) →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (B.app e))) ∧
      (B.pullback (nerveMap (PartialGrid.ofGrid n))).IsEquivalentTo fun {m} c ↦
        (S.diagram.map (SegalGamma.oneSmash _)).app m
          (A.1.app (m := m) (c ⋙ GridDiscs.toBase n)) := by
  obtain ⟨u, hu, hut⟩ := A.exists_unitPaths hn
  let Fg := SSet.pointedDiagram.forget S.diagram (S.pointing _ A.unitValue)
  have htop : ∀ {X W : PartialGrid n} (k : X ⟶ W), MultiSimplex.IsInert k.1 →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        ((PartialGrid.cellPaths u).arrowValue (PartialGrid.atLevel 1 k))) := fun {X W} k hk ↦ by
    let x : (nerve (PartialGrid n)).obj (op ⦋1⦌) :=
      ComposableArrows.mk₁ (PartialGrid.atLevel 1 k) ⋙ CategoryTheory.Prod.fst _ _
    have ht : NerveSection.timeSimplex (D := PartialGrid n)
        (ComposableArrows.mk₁ (PartialGrid.atLevel 1 k) : ComposableArrows _ 1) =
          SSet.stdSimplex.const.{u} 1 1 _ :=
      SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
      (A.atCells.2 (x ⋙ PartialGrid.toBase n) (isStronglyCocartesian_id _) hk)
    show _ = (Fg.app _).app _ (u.pathValue x (NerveSection.timeSimplex _))
    rw [ht, NerveSection.pathValue_one, hut]
    rfl
  have hu' : ∀ X : PartialGrid n,
      PartialGrid.IsDesignated X (u.app (m := op ⦋0⦌) (ComposableArrows.mk₀ X)) :=
    fun X ↦ hu (ComposableArrows.mk₀ X)
  refine ⟨PartialGrid.occupiedSection u, fun e he ↦ ?_, ?_⟩
  · obtain ⟨X, Y, g, rfl⟩ := (e : ComposableArrows (PartialGrid n) 1).mk₁_surjective
    exact PartialGrid.isEquivalenceEdge_occupiedSection u hu' htop g he
  let time : ∀ {m : SimplexCategoryᵒᵖ}, (Δ[1] : SSet.{0}).obj m → (Δ[1] : SSet.{u}).obj m :=
    fun e ↦ SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv e)
  refine ⟨{
    app := fun {m} z ↦ (Fg.app _).app m
      (u.pathValue (m := m) (z.1 ⋙ PartialGrid.ofGrid n) (time z.2))
    compat := fun {m m'} g z ↦ ?_ }, fun {m} x ↦ ?_, fun {m} x ↦ ?_, fun x ↦ ?_⟩
  · refine Eq.trans ?_ ((congrArg ((Fg.app _).app m')
      (u.pathValue_compat g (z.1 ⋙ PartialGrid.ofGrid n) (time z.2))).trans
        (NatTrans.naturality_apply (Fg.app _) g _))
    let l : (PartialGrid.ofGrid n).obj ((nerve _).map g z.1).right ⟶
        (PartialGrid.ofGrid n).obj z.1.right :=
      NerveSection.lastHom (nerveMap (𝟭 _)) g (z.1 ⋙ PartialGrid.ofGrid n : (nerve _).obj m)
    have hl : (PartialGrid.occupied n).map l =
        (SegalGamma.ofSimplices n).map ((PartialGrid.toBase n).map l) := by
      obtain ⟨f, hf⟩ := PartialGrid.ofGrid_full n l
      rw [← hf]
      exact PartialGrid.occupiedMap_ofGrid f
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Fg.naturality ((SegalGamma.ofSimplices n).map ((PartialGrid.toBase n).map l))) m') _).symm
    refine congrArg (fun a ↦ (S.diagram.map a).app m' _) (Eq.trans ?_ hl)
    show _ = (PartialGrid.occupied n).map (eqToHom _ ≫ (PartialGrid.ofGrid n).map _)
    rw [CategoryTheory.Functor.map_comp]
    exact (congrArg (· ≫ _) (eqToHom_map (PartialGrid.occupied n) _)).symm
  · have ht : time (SSet.stdSimplex.const 1 0 m) = SSet.stdSimplex.const.{u} 1 0 m :=
      SSet.stdSimplex.ext _ _ fun _ ↦ rfl
    show (Fg.app _).app m (u.pathValue (m := m) (x ⋙ PartialGrid.ofGrid n) (time _)) = _
    rw [ht]
    refine (congrArg ((Fg.app _).app m) (NerveSection.pathValue_zero u _)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Fg.naturality ((PartialGrid.ofGrid n).obj x.right).cellHom) _) _).trans ?_
    rw [cellHom_ofGrid]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_id _) _) _
  · have ht : time (SSet.stdSimplex.const 1 1 m) = SSet.stdSimplex.const.{u} 1 1 m :=
      SSet.stdSimplex.ext _ _ fun _ ↦ rfl
    show (Fg.app _).app m (u.pathValue (m := m) (x ⋙ PartialGrid.ofGrid n) (time _)) = _
    rw [ht]
    exact congrArg ((Fg.app _).app m) ((NerveSection.pathValue_one u _).trans (hut _))
  · obtain ⟨X₀, rfl⟩ := ComposableArrows.mk₀_surjective (x : ComposableArrows _ 0)
    let X : PartialGrid n := (PartialGrid.ofGrid n).obj X₀
    have ht : time (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = SSet.stdSimplex.objMk₁.{u} 1 :=
      SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl
    let y : (nerve (PartialGrid n)).obj (op ⦋1⦌) :=
      ((nerve (GridDiscs n)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (ComposableArrows.mk₀ X₀) :
        ComposableArrows _ 1) ⋙ PartialGrid.ofGrid n
    have h := NerveSection.map_pathValue_of_eq u (SimplexCategory.σ 0).op
      (ComposableArrows.mk₀ X : (nerve (PartialGrid n)).obj (op ⦋0⦌)) (y := y)
      (ComposableArrows.ext₁ rfl rfl
        (((PartialGrid.ofGrid n).map_id _).trans
          ((Category.id_comp _).trans (Category.comp_id _)).symm))
      (a := 𝟙 X) ((Category.id_comp _).trans (Category.id_comp _)).symm
      (SSet.stdSimplex.objMk₁.{u} 1)
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ (hu' X)
    show _ = (Fg.app _).app _ (u.pathValue y (time _))
    rw [ht]
    refine Eq.trans ?_ (congrArg ((Fg.app _).app _) (h.symm.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((PartialGrid.cellObjects S _ A.unitValue).map_id X) _) _)))
    refine (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Fg.naturality X.lookupHom) _) _).trans ?_
    rw [lookupHom_ofGrid]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_id _) _) _).trans
      (congrArg ((Fg.app _).app _) (congrArg ((SSet.commaSpace.cylinder _).app _) (Prod.ext rfl
        (SSet.stdSimplex.objEquiv.injective (Category.comp_id (SimplexCategory.σ (0 : Fin 1)))))))

end EnAlgebra

end Canon
