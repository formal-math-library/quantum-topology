import Canon.Other.Proofs.HigherCategory.SegalSpace.ClosedCell
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointPair
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.VerticalEdges

/-!
# Iterated endomorphisms of an injectively fibrant space

A cell of a space of endomorphisms is an iterated endomorphism of the ambient space, and an edge
of cells with constant boundary is an edge in such a space. Restriction of cells to their boundary
is a Kan fibration when the space is injectively fibrant.
-/

open CategoryTheory Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Canon

namespace MultiSimplicialSpace

open MultiSimplex

variable {n : ℕ}

/-- All simplices of one degree of the subcomplex of a vertex are equal. -/
theorem eq_of_mem_ofSimplex {S : SSet.{0}} {v : S _⦋0⦌} {m : SimplexCategoryᵒᵖ} {s t : S.obj m}
    (hs : s ∈ (SSet.Subcomplex.ofSimplex v).obj m) (ht : t ∈ (SSet.Subcomplex.ofSimplex v).obj m) :
    s = t := by
  obtain ⟨f, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  obtain ⟨g, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 ht
  rw [Subsingleton.elim f g]

/-- A map takes the subcomplex of a vertex to that of its image. -/
theorem app_mem_ofSimplex {S T : SSet.{0}} (F : S ⟶ T) {v : S _⦋0⦌} {w : T _⦋0⦌}
    (h : F.app _ v = w) {m : SimplexCategoryᵒᵖ} {s : S.obj m}
    (hs : s ∈ (SSet.Subcomplex.ofSimplex v).obj m) :
    F.app m s ∈ (SSet.Subcomplex.ofSimplex w).obj m := by
  obtain ⟨f, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
    ⟨f, ((NatTrans.naturality_apply F f.op v).trans (congrArg _ h)).symm⟩

/-- Maps of multi-simplices act compositely. -/
theorem map_map_apply (X : MultiSimplicialSpace.{0} n) {k k' k'' : MultiSimplex n} (g : k'' ⟶ k')
    (f : k' ⟶ k) {m : SimplexCategoryᵒᵖ} (σ : (X.obj (op k)).obj m) :
    (X.map g.op).app m ((X.map f.op).app m σ) = (X.map (g ≫ f).op).app m σ :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp f.op g.op) m) σ).symm

variable {X : MultiSimplicialSpace.{0} (n + 1)}

/-- The passage from `([1], …, [1])` to the cells of a slice. -/
abbrev toCons (n : ℕ) : ones (n + 1) ⟶ (MultiSimplex.cons n).obj (⦋1⦌, ones n) :=
  Fin.cases (𝟙 _) fun _ ↦ 𝟙 _

/-- The passage back. -/
abbrev ofCons (n : ℕ) : (MultiSimplex.cons n).obj (⦋1⦌, ones n) ⟶ ones (n + 1) :=
  Fin.cases (𝟙 _) fun _ ↦ 𝟙 _

/-- Cells of a space of morphisms as cells of the ambient space. -/
def homCellMap (x y : X.Object) : (Hom x y).obj (op (ones n)) ⟶ X.obj (op (ones (n + 1))) :=
  (homι x y).app (op (ones n)) ≫
    X.map (Quiver.Hom.op (V := MultiSimplex (n + 1)) (toCons n))

/-- Distinct cells of a space of morphisms are distinct cells. -/
theorem homCellMap_injective (x y : X.Object) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((homCellMap x y).app m) := by
  intro u v h
  apply Subtype.ext
  have e := congrArg ((X.map (Quiver.Hom.op (V := MultiSimplex (n + 1)) (ofCons n))).app m) h
  replace e := (map_map_apply X (ofCons n) (toCons n) u.1).symm.trans
    (e.trans (map_map_apply X (ofCons n) (toCons n) v.1))
  have hi : (ofCons n ≫ toCons n) = 𝟙 ((MultiSimplex.cons n).obj (⦋1⦌, ones n)) :=
    funext fun i ↦ by
      cases i using Fin.cases <;> (change 𝟙 ⦋1⦌ ≫ 𝟙 ⦋1⦌ = 𝟙 ⦋1⦌; exact Category.id_comp _)
  rw [hi] at e
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id (op _)) m) u.1).symm.trans
    (e.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id (op _)) m) v.1))

/-- A map of the later directions acts on the cells of a space of morphisms. -/
theorem map_homCellMap (x y : X.Object) (g : ones n ⟶ ones n) (G : ones (n + 1) ⟶ ones (n + 1))
    (h₀ : G 0 = 𝟙 _) (hs : ∀ i, G i.succ = g i) {m : SimplexCategoryᵒᵖ}
    (u : ((Hom x y).obj (op (ones n))).obj m) :
    (X.map G.op).app m ((homCellMap x y).app m u) =
      (homCellMap x y).app m (((Hom x y).map g.op).app m u) := by
  change (X.map G.op).app m ((X.map (toCons n).op).app m u.1) = (X.map (toCons n).op).app m
    ((X.map ((MultiSimplex.cons n).map ((𝟙 ⦋1⦌, g) : (⦋1⦌, ones n) ⟶ (⦋1⦌, ones n))).op).app m u.1)
  refine (map_map_apply X _ _ _).trans (Eq.trans ?_ (map_map_apply X _ _ _).symm)
  refine congrArg (fun q : ones (n + 1) ⟶ _ ↦ (X.map q.op).app m u.1) (funext fun i ↦ ?_)
  cases i using Fin.cases with
  | zero =>
    change G 0 ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [h₀]
  | succ i =>
    change G i.succ ≫ 𝟙 _ = 𝟙 _ ≫ g i
    rw [hs]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The face of a cell of a space of morphisms at an end of the first direction is degenerate. -/
theorem map_collapseAt_zero (x y : X.Object) (j : Fin 2) {m : SimplexCategoryᵒᵖ}
    (u : ((Hom x y).obj (op (ones n))).obj m) :
    (X.map (collapseAt 0 j).op).app m ((homCellMap x y).app m u) ∈
      (SSet.Subcomplex.ofSimplex (degenerate (if j = 0 then x else y) (ones (n + 1)))).obj m := by
  let q : ones (n + 1) ⟶ (MultiSimplex.cons n).obj (⦋0⦌, ones n) :=
    Fin.cases (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) fun _ ↦ 𝟙 _
  suffices h : (X.map (collapseAt 0 j ≫ toCons n).op).app m u.1 ∈
      (SSet.Subcomplex.ofSimplex (degenerate (if j = 0 then x else y) (ones (n + 1)))).obj m from
    (congrArg (· ∈ _) (map_map_apply X (collapseAt 0 j) (toCons n) u.1)).mpr h
  have key : ∀ (z : X.Object) (d : Fin 2) (hd : SimplexCategory.const ⦋1⦌ ⦋1⦌ j =
      SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ d),
      (((X.slice.map (SimplexCategory.δ d).op).app (op (ones n))).app m u.1) ∈
        (SSet.Subcomplex.ofSimplex (objectSimplex z (ones n))).obj m →
      (X.map (collapseAt 0 j ≫ toCons n).op).app m u.1 ∈
        (SSet.Subcomplex.ofSimplex (degenerate z (ones (n + 1)))).obj m := by
    intro z d hd hz
    have e : collapseAt 0 j ≫ toCons n = q ≫ (MultiSimplex.cons n).map
        ((SimplexCategory.δ d, 𝟙 _) : (⦋0⦌, ones n) ⟶ (⦋1⦌, ones n)) := funext fun i ↦ by
      cases i using Fin.cases with
      | zero =>
        change collapseAt 0 j 0 ≫ 𝟙 _ = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ d
        rw [← hd]
        simp [collapseAt]
      | succ i =>
        change collapseAt 0 j i.succ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
        simp [collapseAt, Fin.succ_ne_zero]
    rw [e]
    exact (congrArg (· ∈ _) (map_map_apply X q _ u.1)).mp
      (app_mem_ofSimplex (X.map q.op) (map_degenerate_self z q) hz)
  fin_cases j
  · exact key x 1 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))) u.2.1
  · exact key y 0 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))) u.2.2

/-- An iterated endomorphism of a space of endomorphisms is one of the ambient space. -/
theorem homCellMap_mem (x : X.Object) {m : SimplexCategoryᵒᵖ}
    {u : ((Hom x x).obj (op (ones n))).obj m}
    (hu : u ∈ (Hom x x).iteratedEndomorphisms.obj m) :
    (homCellMap x x).app m u ∈ X.iteratedEndomorphisms.obj m := by
  intro i j
  cases i using Fin.cases with
  | zero =>
    have e : collapseFrom (0 : Fin (n + 1)) = collapseFrom 0 ≫ collapseAt 0 0 := funext fun l ↦ by
      change _ = collapseFrom 0 l ≫ collapseAt 0 0 l
      by_cases hl : l = 0 <;> simp [collapseFrom, collapseAt, hl]
    have h0 := map_collapseAt_zero x x 0 u
    have hj := map_collapseAt_zero x x j u
    rw [ite_self] at h0 hj
    refine eq_of_mem_ofSimplex hj ?_
    rw [e, ← map_map_apply]
    exact app_mem_ofSimplex _ (map_degenerate_self x _) h0
  | succ i =>
    rw [map_homCellMap x x (collapseAt i j) _ (if_neg (Fin.succ_ne_zero i).symm)
        (fun l ↦ by simp [collapseAt]),
      map_homCellMap x x (collapseFrom i) _ (if_pos (Fin.succ_pos i))
        (fun l ↦ by simp [collapseFrom, Fin.succ_lt_succ_iff]), hu i j]

/-- A cell whose faces at the ends of the first direction are degenerate on `x` is a cell of the
endomorphisms of `x`. -/
theorem exists_homCellMap_eq (x : X.Object) {m : SimplexCategoryᵒᵖ}
    (s : (X.obj (op (ones (n + 1)))).obj m)
    (h : ∀ j, (X.map (collapseAt 0 j).op).app m s ∈
      (SSet.Subcomplex.ofSimplex (degenerate x (ones (n + 1)))).obj m) :
    ∃ u, (homCellMap x x).app m u = s := by
  let q : (MultiSimplex.cons n).obj (⦋0⦌, ones n) ⟶ ones (n + 1) :=
    Fin.cases (SimplexCategory.δ (0 : Fin 2)) fun _ ↦ 𝟙 _
  refine ⟨⟨(X.map (ofCons n).op).app m s, ?_⟩, ?_⟩
  · have key : ∀ (d : Fin 2) (j : Fin 2), SimplexCategory.δ d =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋1⦌ j →
        (((X.slice.map (SimplexCategory.δ d).op).app (op (ones n))).app m
          ((X.map (ofCons n).op).app m s)) ∈
          (SSet.Subcomplex.ofSimplex (objectSimplex x (ones n))).obj m := by
      intro d j hd
      change (X.map _).app m ((X.map _).app m s) ∈ _
      have e : (MultiSimplex.cons n).map ((SimplexCategory.δ d, 𝟙 _) :
          (⦋0⦌, ones n) ⟶ (⦋1⦌, ones n)) ≫ ofCons n = q ≫ collapseAt 0 j := funext fun i ↦ by
        cases i using Fin.cases with
        | zero =>
          change SimplexCategory.δ d ≫ 𝟙 _ = SimplexCategory.δ (0 : Fin 2) ≫ collapseAt 0 j 0
          rw [Category.comp_id, hd]
          simp [collapseAt]
        | succ i =>
          change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ collapseAt 0 j i.succ
          simp [collapseAt, Fin.succ_ne_zero]
      refine (congrArg (· ∈ _) (map_map_apply X _ _ s)).mpr ?_
      refine (congrArg (fun g : _ ⟶ ones (n + 1) ↦ (X.map g.op).app m s ∈ _) e).mpr ?_
      exact (congrArg (· ∈ _) (map_map_apply X q _ s)).mp
        (app_mem_ofSimplex (X.map q.op) (map_degenerate_self x q) (h j))
    exact ⟨key 1 0 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
        fin_cases i; rfl))),
      key 0 1 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
        fin_cases i; rfl)))⟩
  · change (X.map _).app m ((X.map _).app m s) = s
    rw [map_map_apply, show (toCons n ≫ ofCons n) = 𝟙 (ones (n + 1)) from
      funext fun i ↦ by
        cases i using Fin.cases <;> (change 𝟙 ⦋1⦌ ≫ 𝟙 ⦋1⦌ = 𝟙 ⦋1⦌; exact Category.id_comp _)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id (op (ones (n + 1)))) m) s

/-- The identity of an object, fully degenerate, is the degenerate cell of the object. -/
theorem homCellMap_degenerate_identity (x : X.Object) :
    (homCellMap x x).app _ (degenerate (identity x) (ones n)) = degenerate x (ones (n + 1)) :=
  (map_map_apply X _ _ _).trans ((map_map_apply X _ _ x).trans rfl)

end MultiSimplicialSpace

namespace MultiSimplicialSpace

open MultiSimplex

variable {n : ℕ} (X : MultiSimplicialSpace.{0} n)

/-- Degeneracy of objects, into the iterated endomorphisms. -/
def degenerateMap : X.obj (op (MultiSimplex.zero n)) ⟶ (X.iteratedEndomorphisms : SSet.{0}) :=
  SSet.Subcomplex.lift (X.map (toZero (ones n)).op) fun m ↦ by
    rintro _ ⟨σ, rfl⟩ i j
    rw [map_map_apply, map_map_apply]
    rfl

/-- The arrows that factor through a face of `([1], …, [1])`. -/
def onesBoundary (n : ℕ) : Subfunctor (coyoneda.obj (op (op (ones n)))) where
  obj j := {f | ∃ (i : Fin n) (e : Fin 2) (g : op (ones n) ⟶ j), (collapseAt i e).op ≫ g = f}
  map a := by
    rintro _ ⟨i, e, g, rfl⟩
    exact ⟨i, e, g ≫ a, (Category.assoc _ _ _).symm⟩

/-- Restriction of the cells of degree one in every direction to their boundary. -/
def restrictBoundary :
    X.obj (op (ones n)) ⟶
      mapSpace ((onesBoundary n).toFunctor ⋙ Functor.const SimplexCategoryᵒᵖ) X :=
  (mapSpace.evalCorep (op (ones n)) X).inv ≫
    mapSpace.precomp (Functor.whiskerRight (onesBoundary n).ι _) X

/-- Into an injectively fibrant space this restriction is a Kan fibration. -/
theorem fibration_restrictBoundary (hX : IsInjectivelyFibrant X) :
    Fibration X.restrictBoundary := by
  have : Mono (Functor.whiskerRight (onesBoundary n).ι (Functor.const SimplexCategoryᵒᵖ) :
      _ ⟶ mapSpace.corep (op (ones n))) :=
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun j ↦ by
      have : ∀ l, Mono (((Functor.whiskerRight (onesBoundary n).ι
          (Functor.const SimplexCategoryᵒᵖ)).app j).app l) := fun l ↦
        (mono_iff_injective _).2 Subtype.val_injective
      exact NatTrans.mono_of_mono_app _
  have := mapSpace.fibration_precomp
    (Functor.whiskerRight (onesBoundary n).ι (Functor.const SimplexCategoryᵒᵖ) :
      _ ⟶ mapSpace.corep (op (ones n))) hX
  rw [restrictBoundary]
  infer_instance

variable {X}

/-- Cells restrict equally to the boundary exactly when they have the same faces. -/
theorem restrictBoundary_eq_iff {m : SimplexCategoryᵒᵖ}
    {s t : (X.obj (op (ones n))).obj m} :
    X.restrictBoundary.app m s = X.restrictBoundary.app m t ↔
      ∀ i j, (X.map (collapseAt i j).op).app m s = (X.map (collapseAt i j).op).app m t := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have e := congrArg (fun φ ↦ (φ.app (op (ones n))).app m
      (⟨(collapseAt i j).op, i, j, 𝟙 _, Category.comp_id _⟩,
        SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))) h
    change (X.map (collapseAt i j).op).app m ((X.obj _).map
        (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 m.unop))).op s) =
      (X.map (collapseAt i j).op).app m ((X.obj _).map
        (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 m.unop))).op t) at e
    simp only [Equiv.apply_symm_apply, op_id, Functor.map_id_apply] at e
    exact e
  · refine NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun ⟨⟨f, i, e, g, hf⟩, τ⟩ ↦ ?_)
    subst hf
    change (X.map ((collapseAt i e).op ≫ g)).app l ((X.obj _).map _ s) =
      (X.map ((collapseAt i e).op ≫ g)).app l ((X.obj _).map _ t)
    simp only [Functor.map_comp]
    change (X.map g).app l ((X.map _).app l ((X.obj _).map (SSet.stdSimplex.objEquiv τ).op s)) =
      (X.map g).app l ((X.map _).app l ((X.obj _).map (SSet.stdSimplex.objEquiv τ).op t))
    rw [NatTrans.naturality_apply (X.map (collapseAt i e).op),
      NatTrans.naturality_apply (X.map (collapseAt i e).op), h i e]

/-- An iterated endomorphism has the faces of its restriction to the source end of a direction
after which it is degenerate. -/
theorem map_collapseAt_collapseFrom {m : SimplexCategoryᵒᵖ} {s : (X.obj (op (ones n))).obj m}
    (hs : s ∈ X.iteratedEndomorphisms.obj m) (l : Fin n) (hl : ∀ i, i ≤ l) (i : Fin n) (j : Fin 2) :
    (X.map (collapseAt i j).op).app m ((X.map (collapseFrom l).op).app m s) =
      (X.map (collapseAt i j).op).app m s := by
  rw [hs i j]
  rcases eq_or_ne i l with rfl | hi
  · rw [map_map_apply]
    refine congrArg (fun q : ones n ⟶ ones n ↦ (X.map q.op).app m s) (funext fun r ↦ ?_)
    change collapseAt i j r ≫ collapseFrom i r = collapseFrom i r
    by_cases hr : r = i
    · subst hr
      simp [collapseFrom, collapseAt]
    · simp [collapseAt, hr, lt_of_le_of_ne (hl r) hr, collapseFrom]
  · have hil : i < l := lt_of_le_of_ne (hl i) hi
    rw [map_map_apply, show collapseAt i j ≫ collapseFrom l = collapseFrom l ≫ collapseAt i j from
      funext fun r ↦ ?_, ← map_map_apply, hs i j, map_map_apply]
    · refine congrArg (fun q : ones n ⟶ ones n ↦ (X.map q.op).app m s) (funext fun r ↦ ?_)
      change collapseFrom l r ≫ collapseFrom i r = collapseFrom i r
      by_cases hr : r < i
      · simp [collapseFrom, hr, hr.trans hil]
      · by_cases hr' : r < l <;> simp [collapseFrom, hr, hr']
    · change collapseAt i j r ≫ collapseFrom l r = collapseFrom l r ≫ collapseAt i j r
      by_cases hr : r = i
      · subst hr
        simp [collapseFrom, hil]
      · simp [collapseAt, hr]

/-- A map takes iterated endomorphisms to such. -/
theorem map_mem_iteratedEndomorphisms {Y : MultiSimplicialSpace.{0} n} (F : X ⟶ Y)
    {m : SimplexCategoryᵒᵖ} {s : (X.obj (op (ones n))).obj m}
    (hs : s ∈ X.iteratedEndomorphisms.obj m) :
    (F.app _).app m s ∈ Y.iteratedEndomorphisms.obj m := fun i j ↦ by
  have nat : ∀ g : ones n ⟶ ones n, (Y.map g.op).app m ((F.app _).app m s) =
      (F.app _).app m ((X.map g.op).app m s) := fun g ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality g.op) m) s).symm
  rw [nat, nat, hs i j]

/-- A cell with the boundary of an iterated endomorphism is one. -/
theorem mem_iteratedEndomorphisms_of_boundary {m : SimplexCategoryᵒᵖ}
    {s t : (X.obj (op (ones n))).obj m} (ht : t ∈ X.iteratedEndomorphisms.obj m)
    (h : ∀ i j, (X.map (collapseAt i j).op).app m s = (X.map (collapseAt i j).op).app m t) :
    s ∈ X.iteratedEndomorphisms.obj m := fun i j ↦ by
  have e : collapseFrom i ≫ collapseAt i 0 = collapseFrom i := funext fun r ↦ by
    change collapseFrom i r ≫ collapseAt i 0 r = collapseFrom i r
    by_cases hr : r = i <;> simp [collapseAt, collapseFrom, hr]
  have k : ∀ w : (X.obj (op (ones n))).obj m, (X.map (collapseFrom i).op).app m w =
      (X.map (collapseFrom i).op).app m ((X.map (collapseAt i 0).op).app m w) := fun w ↦ by
    rw [map_map_apply, e]
  rw [h i j, k s, h i 0, ← k t, ht i j]

end MultiSimplicialSpace

namespace MultiSimplicialSpace

open MultiSimplex

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 1)}

/-- The iterated endomorphisms of a space of endomorphisms in those of the ambient space. -/
def homEndMap (x : X.Object) :
    ((Hom x x).iteratedEndomorphisms : SSet.{0}) ⟶ (X.iteratedEndomorphisms : SSet.{0}) :=
  SSet.Subcomplex.lift ((Hom x x).iteratedEndomorphisms.ι ≫ homCellMap x x) fun _ ↦ by
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    exact homCellMap_mem x hu

/-- An edge of cells with constant boundary on a cell of a space of endomorphisms is the image of
such an edge in that space. -/
theorem exists_edge_of_boundary (x : X.Object) (u : ((Hom x x).obj (op (ones n))) _⦋0⦌)
    (h : (X.obj (op (ones (n + 1)))) _⦋1⦌)
    (hb : ∀ i j, (X.map (collapseAt i j).op).app _ h = (X.map (collapseAt i j).op).app _
      ((X.obj _).σ 0 ((homCellMap x x).app _ u)))
    (h₁ : (X.obj _).δ 1 h = (homCellMap x x).app _ u) :
    ∃ h' : ((Hom x x).obj (op (ones n))) _⦋1⦌,
      (homCellMap x x).app _ h' = h ∧ ((Hom x x).obj _).δ 1 h' = u ∧
      ∀ i j, ((Hom x x).map (collapseAt i j).op).app _ h' =
        ((Hom x x).map (collapseAt i j).op).app _ (((Hom x x).obj _).σ 0 u) := by
  have nσ : (homCellMap x x).app _ (((Hom x x).obj _).σ 0 u) =
      (X.obj _).σ 0 ((homCellMap x x).app _ u) :=
    NatTrans.naturality_apply (homCellMap x x) (SimplexCategory.σ (0 : Fin 1)).op u
  obtain ⟨h', rfl⟩ := exists_homCellMap_eq x h fun j ↦ by
    rw [hb 0 j, ← nσ]
    have := map_collapseAt_zero x x j (((Hom x x).obj _).σ 0 u)
    rwa [ite_self] at this
  refine ⟨h', rfl, homCellMap_injective x x _ ?_, fun i j ↦ homCellMap_injective x x _ ?_⟩
  · exact ((app_δ (homCellMap x x) 1 h').trans h₁)
  · rw [← map_homCellMap x x (collapseAt i j) (collapseAt i.succ j)
        (if_neg (Fin.succ_ne_zero i).symm) (fun l ↦ by simp [collapseAt]),
      ← map_homCellMap x x (collapseAt i j) (collapseAt i.succ j)
        (if_neg (Fin.succ_ne_zero i).symm) (fun l ↦ by simp [collapseAt]), nσ]
    exact hb i.succ j

end MultiSimplicialSpace

end Canon
