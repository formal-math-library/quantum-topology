import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Path
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.CellAdjoints
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomNFold

/-!
# Cells with adjoints: maps, products and spaces of morphisms

Having a right, or a left, adjoint passes to images and products of cells. In an injectively
fibrant space whose degeneracies out of the objects are weak equivalences where the first index
vanishes, a cell with adjoints has them as a cell of the space of morphisms between its ends; so an
injectively fibrant `n`-fold Segal space all whose cells have adjoints has adjoints.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

namespace Canon

/-- The images of a vertex under a map respect components. -/
private theorem π₀_app_congr {S T : SSet.{0}} (f : S ⟶ T) {a b : S _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) : SSet.π₀.mk (f.app _ a) = SSet.π₀.mk (f.app _ b) :=
  (SSet.mapπ₀_mk f a).symm.trans ((congrArg (SSet.mapπ₀ f) h).trans (SSet.mapπ₀_mk f b))

/-- Postcomposition sends the vertex of a map to that of the composite. -/
private theorem ihom_map_ihomVertex {A S T : SSet.{0}} (u : A ⟶ S) (f : S ⟶ T) :
    ((ihom A).map f).app _ (ihomVertex u) = ihomVertex (u ≫ f) := by
  rw [ihomVertex, ← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right, Category.assoc]
  rfl

/-- The ends of a path given by an edge. -/
private theorem edgeHom_app_ends {S : SSet.{0}} {a b : S _⦋0⦌} (ε : SSet.Edge a b) :
    (SSet.yonedaEquiv.symm ε.edge).app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = a ∧
      (SSet.yonedaEquiv.symm ε.edge).app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = b := by
  have e₁ : SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) :=
    SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl)
  have e₀ : SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) :=
    SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl)
  rw [e₁, e₀, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
    SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact ⟨ε.src_eq, ε.tgt_eq⟩

namespace MultiSimplicialSpace

/-- A property of 1-morphisms which passes to images and pairs, and which the 1-morphisms between
two points have. -/
structure IsPairStable (P : ∀ {m : ℕ} {X : MultiSimplicialSpace.{0} (m + 2)} {x y : X.Object},
    (Hom x y).Object → Prop) : Prop where
  /-- It passes to images. -/
  map : ∀ {m : ℕ} {X Y : MultiSimplicialSpace.{0} (m + 2)} (F : X ⟶ Y) {x y : X.Object}
    {f : (Hom x y).Object}, P f → P (Object.map (mapHom F x y) f)
  /-- It passes to pairs. -/
  pair : ∀ {m : ℕ} {X K : MultiSimplicialSpace.{0} (m + 2)} {x y : X.Object} {a b : K.Object}
    {f : (Hom x y).Object} {k : (Hom a b).Object}, P f → P k → P (pairMorphism f k)
  /-- The 1-morphisms between two points have it. -/
  edge : ∀ {m : ℕ} (c d : Bool), P (twoPoints.edge (n := m) c d)

/-- Having a right adjoint passes to images and pairs. -/
theorem isPairStable_right : IsPairStable fun f ↦ ∃ g, IsAdjointPair f g where
  map F _ _ _ := fun ⟨_, h⟩ ↦ ⟨_, h.map F⟩
  pair := fun ⟨_, h⟩ ⟨_, h'⟩ ↦ ⟨_, h.pair h'⟩
  edge c d := ⟨_, twoPoints.isAdjointPair_edge c d⟩

/-- Having a left adjoint passes to images and pairs. -/
theorem isPairStable_left : IsPairStable fun f ↦ ∃ g, IsAdjointPair g f where
  map F _ _ _ := fun ⟨_, h⟩ ↦ ⟨_, h.map F⟩
  pair := fun ⟨_, h⟩ ⟨_, h'⟩ ↦ ⟨_, h.pair h'⟩
  edge c d := ⟨_, twoPoints.isAdjointPair_edge d c⟩

variable {P : ∀ {m : ℕ} {X : MultiSimplicialSpace.{0} (m + 2)} {x y : X.Object},
  (Hom x y).Object → Prop}

/-- The property of a 1-morphism given up to a path of its ends. -/
theorem holdsAt_one_iff {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 2)}
    {c : (X.obj (op (MultiSimplex.cell 1 (n + 2)))) _⦋0⦌} :
    HoldsAt P 1 X c ↔ ∃ (x y : X.Object) (f : (Hom x y).Object),
      SSet.π₀.mk f.1 = SSet.π₀.mk c ∧ P f := by
  rw [HoldsAt]

/-- The property of a higher morphism is one of a cell in a space of morphisms. -/
theorem holdsAt_succ_iff {k n : ℕ} {X : MultiSimplicialSpace.{0} (n + 1)}
    {c : (X.obj (op (MultiSimplex.cell (k + 2) (n + 1)))) _⦋0⦌} :
    HoldsAt P (k + 2) X c ↔ ∃ (x y : X.Object)
      (d : ((Hom x y).obj (op (MultiSimplex.cell (k + 1) n))) _⦋0⦌),
      SSet.π₀.mk (((homι x y).app _).app _ d) = SSet.π₀.mk c ∧ HoldsAt P (k + 1) (Hom x y) d := by
  rw [HoldsAt]

/-- The image of a cell with the property has it. -/
theorem HoldsAt.map (hP : IsPairStable P) {k n : ℕ} {X Y : MultiSimplicialSpace.{0} n}
    (F : X ⟶ Y) {c : (X.obj (op (MultiSimplex.cell k n))) _⦋0⦌} (h : HoldsAt P k X c) :
    HoldsAt P k Y ((F.app _).app _ c) := by
  induction k generalizing n with
  | zero => exact trivial
  | succ k ih =>
    match k, n with
    | 0, 0 => exact trivial
    | 0, 1 => exact trivial
    | _ + 1, 0 => exact trivial
    | 0, _ + 2 =>
      obtain ⟨x, y, f, hf, h⟩ := holdsAt_one_iff.1 h
      exact holdsAt_one_iff.2 ⟨_, _, _, π₀_app_congr (F.app _) hf, hP.map F h⟩
    | _ + 1, _ + 1 =>
      obtain ⟨x, y, d, hd, h⟩ := holdsAt_succ_iff.1 h
      exact holdsAt_succ_iff.2 ⟨_, _, _, π₀_app_congr (F.app _) hd, ih (mapHom F x y) h⟩

/-- Cells with the property give a pair with it. -/
theorem HoldsAt.pair (hP : IsPairStable P) {k n : ℕ} {X Y : MultiSimplicialSpace.{0} n}
    {c : (X.obj (op (MultiSimplex.cell k n))) _⦋0⦌}
    {c' : (Y.obj (op (MultiSimplex.cell k n))) _⦋0⦌} (h : HoldsAt P k X c)
    (h' : HoldsAt P k Y c') : HoldsAt P k (X ⊗ Y) (c, c') := by
  induction k generalizing n with
  | zero => exact trivial
  | succ k ih =>
    match k, n with
    | 0, 0 => exact trivial
    | 0, 1 => exact trivial
    | _ + 1, 0 => exact trivial
    | 0, _ + 2 =>
      obtain ⟨x, y, f, hf, h⟩ := holdsAt_one_iff.1 h
      obtain ⟨a, b, g, hg, h'⟩ := holdsAt_one_iff.1 h'
      exact holdsAt_one_iff.2 ⟨_, _, pairMorphism f g, π₀_mk_pair hf hg, hP.pair h h'⟩
    | _ + 1, _ + 1 =>
      obtain ⟨x, y, d, hd, h⟩ := holdsAt_succ_iff.1 h
      obtain ⟨a, b, e, he, h'⟩ := holdsAt_succ_iff.1 h'
      exact holdsAt_succ_iff.2
        ⟨_, _, _, π₀_mk_pair hd he, HoldsAt.map hP (pairHom x y a b) (ih h h')⟩

/-- A 1-morphism in the component of one with the property has it. -/
theorem of_holdsAt_one (hP : IsPairStable P) {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 2)}
    (hX : IsInjectivelyFibrant X) {x y : X.Object} {f : (Hom x y).Object}
    (h : HoldsAt P 1 X f.1) : P f := by
  obtain ⟨x₀, y₀, f₀, hf, h⟩ := holdsAt_one_iff.1 h
  exact induction_of_π₀_eq (motive := fun _ _ f ↦ P f) hX (𝟙 X) f₀ f hf fun L ↦
    hP.map L (hP.pair h (hP.edge false true))

/-- Cells of spaces of morphisms in one component are the two ends of a cell of paths between paths
of objects, where degeneracy out of the objects is a weak equivalence. -/
theorem exists_hom_pathDiagram {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 1)}
    (hX : IsInjectivelyFibrant X) {c : MultiSimplex n}
    (hs : IsWeakEquivalence (X.map (MultiSimplex.toZero ((MultiSimplex.cons n).obj (⦋0⦌, c))).op))
    {x' y' x y : X.Object} (d' : ((Hom x' y').obj (op c)) _⦋0⦌)
    (d : ((Hom x y).obj (op c)) _⦋0⦌)
    (hd : SSet.π₀.mk (((homι x' y').app _).app _ d') =
      SSet.π₀.mk (((homι x y).app _).app _ d)) :
    ∃ (u v : Object (X := (pathDiagram X : MultiSimplicialSpace.{0} (n + 1))))
      (e : ((Hom u v).obj (op c)) _⦋0⦌),
      (u.map (pathDiagram.eval X 0) = x' ∧ v.map (pathDiagram.eval X 0) = y' ∧
        (((mapHom (pathDiagram.eval X 0) u v).app _).app _ e).1 = d'.1) ∧
      u.map (pathDiagram.eval X 1) = x ∧ v.map (pathDiagram.eval X 1) = y ∧
        (((mapHom (pathDiagram.eval X 1) u v).app _).app _ e).1 = d.1 := by
  let B := X.obj (op ((MultiSimplex.cons n).obj (⦋0⦌, c)))
  let E := (X.slice.obj (op ⦋1⦌)).obj (op c)
  let O := X.obj (op (MultiSimplex.zero (n + 1)))
  let s : O ⟶ B := X.map (MultiSimplex.toZero ((MultiSimplex.cons n).obj (⦋0⦌, c))).op
  let p : E ⟶ B ⊗ B := lift (X.sourceMap.app (op c)) (X.targetMap.app (op c))
  have : Fibration p := fibration_source_target hX c
  have : SSet.KanComplex O := hX.kanComplex_obj _
  have : SSet.KanComplex B := hX.kanComplex_obj _
  have : SSet.KanComplex (B ⊗ B) := kanComplex_tensor
  have : SSet.KanComplex (O ⊗ O) := kanComplex_tensor
  let Q := pullback p (s ⊗ₘ s)
  have : Fibration (pullback.snd p (s ⊗ₘ s)) := fibration_pullback_snd p _
  have : SSet.KanComplex Q := isFibrant_of_fibration (pullback.snd p (s ⊗ₘ s))
  have hQ : IsWeakEquivalence (pullback.fst p (s ⊗ₘ s)) :=
    IsWeakEquivalence.of_isPullback (hs.tensorHom hs) (IsPullback.of_hasPullback p (s ⊗ₘ s))
  have vertex : ∀ (u v : X.Object) (e : ((Hom u v).obj (op c)) _⦋0⦌), ∃ q : Q _⦋0⦌,
      (pullback.fst p (s ⊗ₘ s)).app _ q = e.1 ∧
        (pullback.snd p (s ⊗ₘ s)).app _ q = (show (O ⊗ O : SSet.{0}) _⦋0⦌ from (u, v)) := by
    intro u v e
    let q : (Δ[0] : SSet.{0}) ⟶ Q := pullback.lift (SSet.yonedaEquiv.symm e.1)
      (SSet.yonedaEquiv.symm (show (O ⊗ O : SSet.{0}) _⦋0⦌ from (u, v)))
      (SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        obtain ⟨a, ha⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.2.1
        obtain ⟨b, hb⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 e.2.2
        obtain rfl : a = 𝟙 _ := Subsingleton.elim _ _
        obtain rfl : b = 𝟙 _ := Subsingleton.elim _ _
        exact Prod.ext (ha.symm.trans (Functor.map_id_apply _ _ _))
          (hb.symm.trans (Functor.map_id_apply _ _ _))))
    exact ⟨SSet.yonedaEquiv q,
      by rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply],
      by rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]⟩
  obtain ⟨q', hq', hq₀'⟩ := vertex x' y' d'
  obtain ⟨q, hq, hq₀⟩ := vertex x y d
  obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq (hQ.bijective_mapπ₀.1
    (show SSet.mapπ₀ (pullback.fst p (s ⊗ₘ s)) (SSet.π₀.mk q') =
        SSet.mapπ₀ _ (SSet.π₀.mk q) by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hq', hq]; exact hd))
  let H : (Δ[1] : SSet.{0}) ⟶ Q := SSet.yonedaEquiv.symm ε.edge
  have hH : ∀ {T : SSet.{0}} (r : Q ⟶ T),
      (H ≫ r).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = r.app _ q' ∧
        (H ≫ r).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = r.app _ q := fun r ↦
    ⟨congrArg (r.app _) (edgeHom_app_ends ε).1, congrArg (r.app _) (edgeHom_app_ends ε).2⟩
  -- the path of cells as a cell of paths between paths of objects
  let γ : (Δ[1] : SSet.{0}) ⟶ O := H ≫ pullback.snd p _ ≫ fst _ _
  let δ : (Δ[1] : SSet.{0}) ⟶ O := H ≫ pullback.snd p _ ≫ snd _ _
  let W : MultiSimplicialSpace.{0} (n + 1) := pathDiagram X
  let u : W.Object := ihomVertex γ
  let v : W.Object := ihomVertex δ
  let m : ((W.slice.obj (op ⦋1⦌)).obj (op c)) _⦋0⦌ := ihomVertex (H ≫ pullback.fst p _)
  have hends : (W.sourceMap.app (op c)).app _ m = objectSimplex u c ∧
      (W.targetMap.app (op c)).app _ m = objectSimplex v c := by
    constructor <;>
      refine (ihom_map_ihomVertex _ _).trans ((congrArg ihomVertex ?_).trans
        (ihom_map_ihomVertex _ s).symm) <;>
      simp only [γ, δ, Category.assoc] <;>
      refine (Category.assoc _ _ _).trans (congrArg (H ≫ ·) ?_)
    · exact (congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_fst _ _).symm).trans
        ((pullback.condition_assoc _).trans (congrArg (_ ≫ ·)
          (CartesianMonoidalCategory.tensorHom_fst _ _)))
    · exact (congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_snd _ _).symm).trans
        ((pullback.condition_assoc _).trans (congrArg (_ ≫ ·)
          (CartesianMonoidalCategory.tensorHom_snd _ _)))
  let e : ((Hom u v).obj (op c)) _⦋0⦌ := ⟨m,
    (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨𝟙 _, (Functor.map_id_apply _ _ _).trans hends.1.symm⟩,
    (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨𝟙 _, (Functor.map_id_apply _ _ _).trans hends.2.symm⟩⟩
  have hev : ∀ (i : Fin 2) {T : SSet.{0}} (w : (Δ[1] : SSet.{0}) ⟶ T),
      (evalVertex (SSet.stdSimplex.obj₀Equiv.symm i) T).app _ (ihomVertex w) =
        w.app _ (SSet.stdSimplex.obj₀Equiv.symm i) := fun i _ w ↦ evalVertex_ihomVertex w _
  have hsnd : ∀ (i : Fin 2) (z : Q _⦋0⦌) (a b : X.Object),
      (H ≫ pullback.snd p (s ⊗ₘ s)).app _ (SSet.stdSimplex.obj₀Equiv.symm i) =
        (pullback.snd p (s ⊗ₘ s)).app _ z →
      (pullback.snd p (s ⊗ₘ s)).app _ z = (show (O ⊗ O : SSet.{0}) _⦋0⦌ from (a, b)) →
      u.map (pathDiagram.eval X i) = a ∧ v.map (pathDiagram.eval X i) = b := fun i z a b h₁ h₂ ↦
    ⟨(hev i γ).trans (congrArg Prod.fst (h₁.trans h₂)),
      (hev i δ).trans (congrArg Prod.snd (h₁.trans h₂))⟩
  obtain ⟨hx', hy'⟩ := hsnd 0 q' x' y' (hH _).1 hq₀'
  obtain ⟨hx, hy⟩ := hsnd 1 q x y (hH _).2 hq₀
  exact ⟨u, v, e, ⟨hx', hy', (hev 0 _).trans ((hH _).1.trans hq')⟩, hx, hy,
    (hev 1 _).trans ((hH _).2.trans hq)⟩

/-- Where degeneracy out of the objects is a weak equivalence, some map of spaces of morphisms
carries a cell to the component of any other in one component of the whole space. -/
theorem exists_map_hom_of_π₀_eq {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 1)}
    (hX : IsInjectivelyFibrant X) {c : MultiSimplex n}
    (hs : IsWeakEquivalence (X.map (MultiSimplex.toZero ((MultiSimplex.cons n).obj (⦋0⦌, c))).op))
    {x' y' x y : X.Object} (d' : ((Hom x' y').obj (op c)) _⦋0⦌)
    (d : ((Hom x y).obj (op c)) _⦋0⦌)
    (hd : SSet.π₀.mk (((homι x' y').app _).app _ d') =
      SSet.π₀.mk (((homι x y).app _).app _ d)) :
    ∃ Φ : Hom x' y' ⟶ Hom x y, SSet.π₀.mk ((Φ.app _).app _ d') = SSet.π₀.mk d := by
  obtain ⟨u, v, e, ⟨rfl, rfl, he'⟩, rfl, rfl, he⟩ := exists_hom_pathDiagram hX hs d' d hd
  obtain rfl := Subtype.ext he'
  obtain rfl := Subtype.ext he
  have hW := pathDiagram.isInjectivelyFibrant hX
  obtain ⟨g, -, hg⟩ := exists_levelwise_inverse
    (isLevelwiseWeakEquivalence_mapHom
      (pathDiagram.isLevelwiseWeakEquivalence_eval hX.kanComplex_obj 0)
      hW.kanComplex_obj hX.kanComplex_obj (fun k ↦ fibration_source_target hW k.unop)
      (fun k ↦ fibration_source_target hX k.unop) u v)
    (isInjectivelyFibrant_hom (x := u) (y := v) hW)
  have := (isInjectivelyFibrant_hom (x := u) (y := v) hW).kanComplex_obj (op c)
  have hge : SSet.π₀.mk ((g.app (op c)).app _
      (((mapHom (pathDiagram.eval X 0) u v).app (op c)).app _ e)) = SSet.π₀.mk e := by
    have := isHomotopic_iff_π₀.1 ((hg (op c)).precomp (SSet.yonedaEquiv.symm e))
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  exact ⟨g ≫ mapHom (pathDiagram.eval X 1) u v,
    π₀_app_congr ((mapHom (pathDiagram.eval X 1) u v).app (op c)) hge⟩

/-- A cell of a space of morphisms has the property when it has it as a cell of the whole space,
where degeneracy out of the objects is a weak equivalence. -/
theorem HoldsAt.homLift (hP : IsPairStable P) {k n : ℕ} {X : MultiSimplicialSpace.{0} (n + 1)}
    (hX : IsInjectivelyFibrant X)
    (hs : IsWeakEquivalence (X.map (MultiSimplex.toZero
      ((MultiSimplex.cons n).obj (⦋0⦌, MultiSimplex.cell (k + 1) n))).op))
    {x y : X.Object} {d : ((Hom x y).obj (op (MultiSimplex.cell (k + 1) n))) _⦋0⦌}
    (h : HoldsAt P (k + 2) X (((homι x y).app _).app _ d)) :
    HoldsAt P (k + 1) (Hom x y) d := by
  obtain ⟨x', y', d', hd, h⟩ := holdsAt_succ_iff.1 h
  obtain ⟨Φ, hΦ⟩ := exists_map_hom_of_π₀_eq hX hs d' d hd
  exact HoldsAt.congr hΦ (HoldsAt.map hP Φ h)

/-- The image of a cell with both adjoints has both. -/
theorem HasAdjointsAt.map {k n : ℕ} {X Y : MultiSimplicialSpace.{0} n} (F : X ⟶ Y)
    {c : (X.obj (op (MultiSimplex.cell k n))) _⦋0⦌} (h : HasAdjointsAt k X c) :
    HasAdjointsAt k Y ((F.app _).app _ c) :=
  ⟨HoldsAt.map isPairStable_right F h.1, HoldsAt.map isPairStable_left F h.2⟩

/-- Cells with both adjoints give a pair with both. -/
theorem HasAdjointsAt.pair {k n : ℕ} {X Y : MultiSimplicialSpace.{0} n}
    {c : (X.obj (op (MultiSimplex.cell k n))) _⦋0⦌}
    {c' : (Y.obj (op (MultiSimplex.cell k n))) _⦋0⦌} (h : HasAdjointsAt k X c)
    (h' : HasAdjointsAt k Y c') : HasAdjointsAt k (X ⊗ Y) (c, c') :=
  ⟨HoldsAt.pair isPairStable_right h.1 h'.1, HoldsAt.pair isPairStable_left h.2 h'.2⟩

/-- In an injectively fibrant `n`-fold Segal space a cell of a space of morphisms with both
adjoints as a cell of the whole has both there. -/
theorem HasAdjointsAt.homLift {k n : ℕ} {X : MultiSimplicialSpace.{0} (n + 1)}
    (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace) {x y : X.Object}
    {d : ((Hom x y).obj (op (MultiSimplex.cell (k + 1) n))) _⦋0⦌}
    (h : HasAdjointsAt (k + 2) X (((homι x y).app _).app _ d)) :
    HasAdjointsAt (k + 1) (Hom x y) d :=
  ⟨HoldsAt.homLift isPairStable_right hX (isWeakEquivalence_map_toZero hN rfl) h.1,
    HoldsAt.homLift isPairStable_left hX (isWeakEquivalence_map_toZero hN rfl) h.2⟩

/-- A 1-morphism of an injectively fibrant space in the component of one with both adjoints has
both. -/
theorem HasAdjointsAt.exists_adjoints {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 2)}
    (hX : IsInjectivelyFibrant X) {x y : X.Object} {f : (Hom x y).Object}
    (h : HasAdjointsAt 1 X f.1) : (∃ g, IsAdjointPair f g) ∧ ∃ g, IsAdjointPair g f :=
  ⟨of_holdsAt_one isPairStable_right hX h.1, of_holdsAt_one isPairStable_left hX h.2⟩

/-- An injectively fibrant `n`-fold Segal space has adjoints when all its `k`-morphisms have, for
`1 ≤ k < n`. -/
theorem hasAdjoints_of_forall {n : ℕ} {X : MultiSimplicialSpace.{0} n}
    (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    (h : ∀ k, 1 ≤ k → k < n → ∀ c, HasAdjointsAt k X c) : X.HasAdjoints := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    cases n with
    | zero => exact trivial
    | succ n =>
      refine ⟨fun x y f ↦ (h 1 le_rfl (by omega) f.1).exists_adjoints hX, fun x y ↦
        ih (isInjectivelyFibrant_hom x y hX) (hN.hom hX x y) fun k hk hkn d ↦ ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact HasAdjointsAt.homLift hX hN (h (k + 2) (by omega) (by omega) _)

end MultiSimplicialSpace

end Canon
