import Canon.InfinityCat.Models.TypeProductsMonoidal
import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.InfinityCat.CutBaseChange

/-!
# Algebras of composition of chains in the types with products

A family `v` of objects of a category `K`, indexed by `[r]`, gives an algebra over the objects
over `[r]` in the types with the cartesian product: a cell `{i, i + 1}` of `ξ : [m] ⟶ [r]` goes
to the type of morphisms from `v (ξ i)` to `v (ξ (i + 1))`, and a morphism composes the chains
that it covers.  For `K` with objects `0`, `1`, `2` this is a pair of bimodules over a common
algebra, with arbitrary, not necessarily commutative, actions.

## Main definitions and results

* `FoundationalLemmas.Chain.seg`: the composite of a segment of a chain.
* `FoundationalLemmas.Chain.functor`: the functor to the families of types.
* `FoundationalLemmas.Chain.alg`: the algebra over the cellular objects over `[r]`;
  `FoundationalLemmas.Chain.isDeltaAlg_alg`.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

noncomputable section

namespace FoundationalLemmas

namespace Chain

section Segment

variable {K : Type} [Category.{0} K] {m : ℕ} {v : Fin (m + 1) → K} {S : Fin m → Prop}

/-- Every cell between `a` and `b` satisfies `S`. -/
abbrev Covers (S : Fin m → Prop) (a b : Fin (m + 1)) : Prop :=
  ∀ c : Fin m, a ≤ c.castSucc → c.succ ≤ b → S c

/-- A smaller segment of a covered segment is covered. -/
theorem Covers.mono {a a' b b' : Fin (m + 1)} (h : Covers S a b) (ha : a ≤ a') (hb : b' ≤ b) :
    Covers S a' b' :=
  fun c h₁ h₂ => h c (ha.trans h₁) (h₂.trans hb)

/-- The composite from `v a` to `v b` of a chain of morphisms given on the cells in `S`. -/
def seg (x : ∀ c : Fin m, S c → (v c.castSucc ⟶ v c.succ)) (a : Fin (m + 1)) :
    (b : Fin (m + 1)) → a ≤ b → Covers S a b → (v a ⟶ v b) :=
  Fin.induction (fun h _ => eqToHom (congrArg v (le_antisymm h (Fin.zero_le a))))
    fun c ih h hS => if hc : a ≤ c.castSucc then
      ih hc (hS.mono le_rfl (Fin.castSucc_le_succ c)) ≫ x c (hS c hc le_rfl)
    else eqToHom (congrArg v (le_antisymm h (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hc))))

variable (x : ∀ c : Fin m, S c → (v c.castSucc ⟶ v c.succ))

/-- A segment that ends one cell later has one more factor. -/
theorem seg_succ {a : Fin (m + 1)} (c : Fin m) (hc : a ≤ c.castSucc) (h : a ≤ c.succ)
    (hS : Covers S a c.succ) :
    seg x a c.succ h hS =
      seg x a c.castSucc hc (hS.mono le_rfl (Fin.castSucc_le_succ c)) ≫ x c (hS c hc le_rfl) := by
  unfold seg
  rw [Fin.induction_succ, dif_pos hc]

/-- An empty segment is an identity. -/
theorem seg_self (a : Fin (m + 1)) (h : a ≤ a) (hS : Covers S a a) :
    seg x a a h hS = 𝟙 (v a) := by
  induction a using Fin.cases with
  | zero => rfl
  | succ c =>
    unfold seg
    rw [Fin.induction_succ, dif_neg (not_le.2 Fin.castSucc_lt_succ)]
    rfl

/-- A segment of one cell is the morphism of that cell. -/
theorem seg_single (c : Fin m) (h : c.castSucc ≤ c.succ) (hS : Covers S c.castSucc c.succ) :
    seg x c.castSucc c.succ h hS = x c (hS c le_rfl le_rfl) := by
  rw [seg_succ x c le_rfl, seg_self, Category.id_comp]

/-- Consecutive segments compose. -/
theorem seg_trans (a b : Fin (m + 1)) : ∀ (d : Fin (m + 1)) (hab : a ≤ b) (hbd : b ≤ d)
    (hS : Covers S a d),
    seg x a d (hab.trans hbd) hS =
      seg x a b hab (hS.mono le_rfl hbd) ≫ seg x b d hbd (hS.mono hab le_rfl) := by
  refine Fin.induction ?_ ?_
  · intro hab hbd hS
    obtain rfl := le_antisymm hbd (Fin.zero_le b)
    rw [seg_self, Category.comp_id]
  · intro c ih hab hbd hS
    rcases le_or_gt b c.castSucc with hc | hc
    · rw [seg_succ x c (hab.trans hc), seg_succ x c hc,
        ih hab hc (hS.mono le_rfl (Fin.castSucc_le_succ c)), Category.assoc]
    · obtain rfl := le_antisymm hbd (Fin.castSucc_lt_iff_succ_le.1 hc)
      rw [seg_self, Category.comp_id]

/-- The segments of a chain do not depend on the set of cells on which it is given. -/
theorem seg_restrict {T : Fin m → Prop} (hT : ∀ c, T c → S c) (a : Fin (m + 1)) :
    ∀ (b : Fin (m + 1)) (h : a ≤ b) (hb : Covers T a b),
      seg (fun c hc => x c (hT c hc)) a b h hb =
        seg x a b h fun c h₁ h₂ => hT c (hb c h₁ h₂) := by
  refine Fin.induction ?_ ?_
  · intro h hb
    rfl
  · intro c ih h hb
    rcases le_or_gt a c.castSucc with hc | hc
    · rw [seg_succ _ c hc, seg_succ x c hc, ih hc]
    · obtain rfl := le_antisymm h (Fin.castSucc_lt_iff_succ_le.1 hc)
      rw [seg_self, seg_self]

/-- A segment of the chain of the composites along a monotone map is the segment of the
original chain between the images. -/
theorem seg_reindex {k : ℕ} {w : Fin (k + 1) → K} {T : Fin k → Prop}
    (y : ∀ c : Fin k, T c → (w c.castSucc ⟶ w c.succ)) (g : Fin (k + 1) →o Fin (m + 1))
    (hw : ∀ i, w i = v (g i)) (hTS : ∀ c, T c → Covers S (g c.castSucc) (g c.succ))
    (hy : ∀ c hc, y c hc = eqToHom (hw _) ≫
      seg x (g c.castSucc) (g c.succ) (g.monotone (Fin.castSucc_le_succ c)) (hTS c hc) ≫
        eqToHom (hw _).symm) (a : Fin (k + 1)) :
    ∀ (b : Fin (k + 1)) (h : a ≤ b) (hT : Covers T a b) (hS : Covers S (g a) (g b)),
      seg y a b h hT =
        eqToHom (hw a) ≫ seg x (g a) (g b) (g.monotone h) hS ≫ eqToHom (hw b).symm := by
  refine Fin.induction ?_ ?_
  · intro h hT hS
    obtain rfl := le_antisymm h (Fin.zero_le a)
    simp [seg_self]
  · intro c ih h hT hS
    rcases le_or_gt a c.castSucc with hc | hc
    · rw [seg_succ y c hc, ih hc _ (hS.mono le_rfl (g.monotone (Fin.castSucc_le_succ c))),
        hy, seg_trans x (g a) (g c.castSucc) (g c.succ) (g.monotone hc)
          (g.monotone (Fin.castSucc_le_succ c)) hS]
      simp
    · obtain rfl := le_antisymm h (Fin.castSucc_lt_iff_succ_le.1 hc)
      simp [seg_self]

end Segment

variable {K : Type} [Category.{0} K] {I : Fin 1 → SimplexCategory}

/-- The cell of index `i` of a shape, by its coordinate. -/
def cell {I : Fin 1 → SimplexCategory} (i : Fin (DeltaN.numCells I)) : Fin (I 0).len :=
  (DeltaN.cellEquiv I).symm i 0

/-- The index of a cell of a shape. -/
def num {I : Fin 1 → SimplexCategory} (c : Fin (I 0).len) : Fin (DeltaN.numCells I) :=
  DeltaN.cellEquiv I fun k => (Subsingleton.elim (0 : Fin 1) k) ▸ c

/-- The cell of the index of a cell is that cell. -/
theorem cell_num (c : Fin (I 0).len) : cell (num c) = c := by
  simp [cell, num]

/-- The index of the cell of an index is that index. -/
theorem num_cell (i : Fin (DeltaN.numCells I)) : num (cell i) = i := by
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv I).surjective i
  refine congrArg (DeltaN.cellEquiv I) (funext fun k => ?_)
  obtain rfl : k = 0 := Subsingleton.elim _ _
  simp [cell]

/-- The cut functor on a morphism of shapes, as a partial map of the indices of the cells. -/
def cutMap {X Y : DeltaN.{1} 1} (f : X ⟶ Y) (i : Fin (DeltaN.numCells Y.shape)) :
    Option (Fin (DeltaN.numCells X.shape)) :=
  (DeltaN.cut 1).map f.op i

/-- An identity keeps every index. -/
theorem cutMap_id (X : DeltaN.{1} 1) : cutMap (𝟙 X) = fun i => some i :=
  (DeltaN.cut 1).map_id (op X)

/-- The partial maps of indices compose. -/
theorem cutMap_comp {X Y Z : DeltaN.{1} 1} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : Fin (DeltaN.numCells Z.shape)) : cutMap (f ≫ g) i = (cutMap g i).bind (cutMap f) :=
  congrFun ((DeltaN.cut 1).map_comp g.op f.op) i

/-- A morphism of shapes sends an index to another exactly when the image of the second cell
contains the first. -/
theorem cut_map_eq_some_iff {X Y : DeltaN.{1} 1} (f : X ⟶ Y)
    (i : Fin (DeltaN.numCells Y.shape)) (j : Fin (DeltaN.numCells X.shape)) :
    cutMap f i = some j ↔
      (f 0).toOrderHom (cell j).castSucc ≤ (cell i).castSucc ∧
        (cell i).succ ≤ (f 0).toOrderHom (cell j).succ := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv Y.shape).surjective i
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv X.shape).surjective j
  refine (DeltaN.cut_map_eq_some_iff f c d).trans ?_
  simp only [cell, Equiv.symm_apply_apply]
  exact ⟨fun h => h 0, fun h k => by obtain rfl : k = 0 := Subsingleton.elim _ _; exact h⟩

variable (v : Fin ((I 0).len + 1) → K)

/-- The object at a point of an object over `I`. -/
abbrev at' (X : Over (DeltaN.of.{1} I)) (i : Fin ((X.left.shape 0).len + 1)) : K :=
  v ((X.hom 0).toOrderHom i)

/-- The family of morphism types of the cells of an object over `I`. -/
abbrev famObj (X : Over (DeltaN.of.{1} I)) : TypeProd :=
  ⟨DeltaN.numCells X.left.shape,
    fun i => at' v X (cell i).castSucc ⟶ at' v X (cell i).succ⟩

variable {v}

/-- A tuple of morphisms on some of the cells, indexed by the coordinates of the cells. -/
def edges {X : Over (DeltaN.of.{1} I)} {P : Fin (DeltaN.numCells X.left.shape) → Prop}
    (x : ∀ i, P i → (famObj v X).mem i) (c : Fin (X.left.shape 0).len) (h : P (num c)) :
    at' v X c.castSucc ⟶ at' v X c.succ :=
  eqToHom (by rw [cell_num]) ≫ x (num c) h ≫ eqToHom (by rw [cell_num])

/-- The morphism at the cell of an index. -/
theorem edges_cell {X : Over (DeltaN.of.{1} I)} {P : Fin (DeltaN.numCells X.left.shape) → Prop}
    (x : ∀ i, P i → (famObj v X).mem i) (i : Fin (DeltaN.numCells X.left.shape)) (h : P i) :
    edges x (cell i) ((num_cell i).symm ▸ h) = x i h := by
  have key : ∀ (i' : Fin (DeltaN.numCells X.left.shape)) (_ : i' = i) (h' : P i')
      (e₁ : at' v X (cell i).castSucc = at' v X (cell i').castSucc)
      (e₂ : at' v X (cell i').succ = at' v X (cell i).succ),
      eqToHom e₁ ≫ x i' h' ≫ eqToHom e₂ = x i h := by
    rintro i' rfl h' e₁ e₂
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact key _ (num_cell i) _ _ _

/-- A segment of one cell, between objects equal to the ends of the cell. -/
theorem eqToHom_seg_edges {X : Over (DeltaN.of.{1} I)}
    {P : Fin (DeltaN.numCells X.left.shape) → Prop} (x : ∀ i, P i → (famObj v X).mem i)
    (i : Fin (DeltaN.numCells X.left.shape)) (hi : P i) {a b : Fin ((X.left.shape 0).len + 1)}
    (ha : a = (cell i).castSucc) (hb : b = (cell i).succ) (h : a ≤ b)
    (hS : Covers (fun c => P (num c)) a b) {k l : K} (e₁ : k = at' v X a) (e₂ : at' v X b = l) :
    eqToHom e₁ ≫ seg (edges x) a b h hS ≫ eqToHom e₂ =
      eqToHom (e₁.trans (congrArg (at' v X) ha)) ≫ x i hi ≫
        eqToHom ((congrArg (at' v X) hb).symm.trans e₂) := by
  subst ha hb
  rw [seg_single, edges_cell x i hi]

omit [Category.{0} K] in
/-- A morphism of objects over `I` preserves the objects at the points. -/
theorem at'_map {X Y : (Over (DeltaN.of.{1} I))ᵒᵖ} (f : X ⟶ Y)
    (i : Fin ((Y.unop.left.shape 0).len + 1)) :
    at' v Y.unop i = at' v X.unop ((f.unop.left 0).toOrderHom i) :=
  congrArg (fun φ : Y.unop.left ⟶ DeltaN.of.{1} I => v ((φ 0).toOrderHom i))
    (Over.w f.unop).symm

/-- The cells between the ends of the image of a cell go to that cell. -/
theorem covers_map {X Y : (Over (DeltaN.of.{1} I))ᵒᵖ} (f : X ⟶ Y)
    (j : Fin (DeltaN.numCells Y.unop.left.shape)) :
    Covers (fun c => cutMap f.unop.left (num c) = some j)
      ((f.unop.left 0).toOrderHom (cell j).castSucc)
      ((f.unop.left 0).toOrderHom (cell j).succ) := fun c h₁ h₂ => by
  refine (cut_map_eq_some_iff _ _ _).2 ?_
  rw [cell_num]
  exact ⟨h₁, h₂⟩

variable (v)

/-- The morphism of families of a morphism of objects over `I`: composition of the chains
covered by the cells of the target. -/
def famMap {X Y : (Over (DeltaN.of.{1} I))ᵒᵖ} (f : X ⟶ Y) :
    famObj v X.unop ⟶ famObj v Y.unop :=
  ⟨cutMap f.unop.left, fun j x => eqToHom (at'_map f _) ≫
    seg (edges (P := fun i => cutMap f.unop.left i = some j) x)
      _ _ ((f.unop.left 0).toOrderHom.monotone (Fin.castSucc_le_succ _))
      (covers_map f j) ≫ eqToHom (at'_map f _).symm⟩

/-- The composition of chains as a functor on the objects over `I`. -/
def functor : (Over (DeltaN.of.{1} I))ᵒᵖ ⥤ TypeProd where
  obj X := famObj v X.unop
  map f := famMap v f
  map_id X := by
    refine TypeProd.hom_ext (cutMap_id X.unop.left) fun j x => ?_
    refine (eqToHom_seg_edges x j (congrFun (cutMap_id X.unop.left) j) rfl rfl _ _ _ _).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  map_comp {X Y Z} f g := by
    refine TypeProd.hom_ext (funext (cutMap_comp g.unop.left f.unop.left)) fun j x => ?_
    let S : Fin (X.unop.left.shape 0).len → Prop := fun c =>
      cutMap (f ≫ g).unop.left (num c) = some j
    let e : ∀ c, S c → (at' v X.unop c.castSucc ⟶ at' v X.unop c.succ) :=
      edges (P := fun i => cutMap (f ≫ g).unop.left i = some j) x
    have hsub : ∀ c (_ : cutMap g.unop.left (num c) = some j) (c' : Fin _),
        cutMap f.unop.left (num c') = some (num c) → S c' := by
      intro c hc c' hc'
      change (DeltaN.cut 1).map (f.unop.left.op ≫ g.unop.left.op) (num c') = some j
      rw [(DeltaN.cut 1).map_comp]
      change (cutMap f.unop.left (num c')).bind _ = _
      rw [hc']
      exact hc
    have key : ∀ (c d : Fin (Y.unop.left.shape 0).len) (_ : d = c)
        (hc : cutMap g.unop.left (num c) = some j)
        (x₁ : ∀ c', cutMap f.unop.left (num c') = some (num c) →
          (at' v X.unop c'.castSucc ⟶ at' v X.unop c'.succ))
        (_ : ∀ c' h, x₁ c' h = e c' (hsub c hc c' h))
        (h₁ : (f.unop.left 0).toOrderHom d.castSucc ≤ (f.unop.left 0).toOrderHom d.succ)
        (hS₁ : Covers (fun c' => cutMap f.unop.left (num c') = some (num c))
          ((f.unop.left 0).toOrderHom d.castSucc) ((f.unop.left 0).toOrderHom d.succ))
        (h₂ : (f.unop.left 0).toOrderHom c.castSucc ≤ (f.unop.left 0).toOrderHom c.succ)
        (hS₂ : Covers S ((f.unop.left 0).toOrderHom c.castSucc)
          ((f.unop.left 0).toOrderHom c.succ))
        (e₁ : at' v Y.unop c.castSucc = at' v Y.unop d.castSucc)
        (e₂ : at' v Y.unop d.succ = at' v Y.unop c.succ),
        eqToHom e₁ ≫ (eqToHom (at'_map f _) ≫ seg x₁ _ _ h₁ hS₁ ≫
            eqToHom (at'_map f _).symm) ≫ eqToHom e₂ =
          eqToHom (at'_map f _) ≫ seg e _ _ h₂ hS₂ ≫ eqToHom (at'_map f _).symm := by
      rintro c d rfl hc x₁ hx₁ h₁ hS₁ h₂ hS₂ e₁ e₂
      obtain rfl : x₁ = fun c' h => e c' (hsub d hc c' h) :=
        funext fun c' => funext fun h => hx₁ c' h
      rw [seg_restrict e (hsub d hc)]
      simp
    let y : ∀ c, cutMap g.unop.left (num c) = some j →
        (at' v Y.unop c.castSucc ⟶ at' v Y.unop c.succ) :=
      edges (P := fun i => cutMap g.unop.left i = some j) fun k hk => (famMap v f).map k fun i hi =>
        x i ((cutMap_comp g.unop.left f.unop.left i).trans (by
          rw [show cutMap f.unop.left i = some k from hi]; exact hk))
    have hTS : ∀ c, cutMap g.unop.left (num c) = some j → Covers S
        ((f.unop.left 0).toOrderHom c.castSucc) ((f.unop.left 0).toOrderHom c.succ) := by
      intro c hc c' h₁ h₂
      refine hsub c hc c' (covers_map f (num c) c' ?_ ?_) <;> rw [cell_num] <;> assumption
    have hy := seg_reindex e y (f.unop.left 0).toOrderHom (at'_map f) hTS
      (fun c hc => key c _ (cell_num c) hc _ (fun _ _ => rfl) _ _ _ _ _ _)
      ((g.unop.left 0).toOrderHom (cell j).castSucc) ((g.unop.left 0).toOrderHom (cell j).succ)
      ((g.unop.left 0).toOrderHom.monotone (Fin.castSucc_le_succ _)) (covers_map g j)
      (covers_map (f ≫ g) j)
    refine Eq.trans ?_ (congrArg (fun φ => eqToHom (at'_map g _) ≫ φ ≫
      eqToHom (at'_map g _).symm) hy).symm
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl

/-- The composition of chains on the cellular objects over `I`, into the types with
products. -/
def alg : NDelta.cellOver.{1} I ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1) :=
  pullback.lift (nerveMap ((DeltaN.cellular.{1} I).ι.op ⋙ functor v))
    (NDelta.cellOverProj I) rfl

/-- The algebra of chains, followed by the projection to families, is the nerve of the
composition of chains. -/
theorem alg_fst : alg v ≫ pullback.fst _ _ =
    nerveMap ((DeltaN.cellular.{1} I).ι.op ⋙ functor v) :=
  pullback.lift_fst _ _ _

/-- The composition of chains is an algebra: over an inert morphism each product has one
factor, and the composite of a segment of one cell is its morphism. -/
theorem isDeltaAlg_alg :
    IsDeltaAlg (NDelta.cellOverProj I) (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) (alg v) := by
  refine ⟨pullback.lift_snd _ _ _, fun e _ hin => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  apply IsCoCartesianEdge.of_isPullback
    (IsPullback.of_hasPullback TypeProd.proj (NDelta.cut.{1} 1))
  have h1 : (pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app _
      ((alg v).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((functor v).map ((DeltaN.cellular.{1} I).ι.op.map f)) :=
    (congrArg (fun φ : NDelta.cellOver.{1} I ⟶ nerve TypeProd =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (alg_fst v)).trans (nerveMap_app_mk₁ _ f)
  rw [h1]
  refine TypeProd.isCoCartesianEdge_of_bijective _ fun j => ?_
  have hin' : DeltaN.IsInert ((DeltaN.cellular.{1} I).ι.op.map f).unop.left := hin
  generalize (DeltaN.cellular.{1} I).ι.op.map f = g at hin' ⊢
  generalize (DeltaN.cellular.{1} I).ι.op.obj X = A at g hin' ⊢
  generalize (DeltaN.cellular.{1} I).ι.op.obj Y = B at g hin' j ⊢
  obtain ⟨i, hi, hu⟩ := DeltaN.existsUnique_cut_map_eq_some_of_isInert hin' j
  have hc := (cut_map_eq_some_iff g.unop.left i j).1 hi
  have hlo : (g.unop.left 0).toOrderHom (cell j).castSucc = (cell i).castSucc := by
    by_contra hne
    have hlt := lt_of_le_of_ne hc.1 hne
    obtain ⟨c, hc'⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (hlt.trans_le (Fin.le_last _)))
    have hci : num c = i := hu _ (covers_map g j c hc'.symm.le
      (((Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.1 (hc'.le.trans hc.1)))).trans hc.2))
    exact hne (hc'.symm.trans (congrArg Fin.castSucc ((cell_num c).symm.trans (congrArg cell hci))))
  have hhi : (g.unop.left 0).toOrderHom (cell j).succ = (cell i).succ := by
    by_contra hne
    have hlt := lt_of_le_of_ne hc.2 (Ne.symm hne)
    obtain ⟨c, hc'⟩ := Fin.exists_succ_eq.2 (ne_of_gt ((Fin.succ_pos _).trans hlt))
    have hci : num c = i := hu _ (covers_map g j c
      (hc.1.trans (Fin.castSucc_le_castSucc_iff.2 (Fin.succ_le_succ_iff.1 (hc.2.trans hc'.ge))))
      hc'.le)
    exact hne (hc'.symm.trans (congrArg Fin.succ ((cell_num c).symm.trans (congrArg cell hci))))
  constructor
  · intro x y h
    funext k hk
    obtain rfl := hu k hk
    have h' := (eqToHom_seg_edges x k hi hlo hhi _ _ _ _).symm.trans
      (h.trans (eqToHom_seg_edges y k hi hlo hhi _ _ _ _))
    exact (cancel_mono _).1 ((cancel_epi _).1 h')
  · intro z
    have e₁ : at' v A.unop (cell i).castSucc = at' v B.unop (cell j).castSucc :=
      ((at'_map g _).trans (congrArg (at' v A.unop) hlo)).symm
    have e₂ : at' v B.unop (cell j).succ = at' v A.unop (cell i).succ :=
      (at'_map g _).trans (congrArg (at' v A.unop) hhi)
    let x : ∀ k, cutMap g.unop.left k = some j → (famObj v A.unop).mem k :=
      fun k hk => (hu k hk).symm ▸ (eqToHom e₁ ≫ z ≫ eqToHom e₂)
    refine ⟨x, ?_⟩
    refine (eqToHom_seg_edges x i hi hlo hhi _ _ _ _).trans ?_
    simp only [x, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (eqToHom_trans _ _)).trans
      (Category.comp_id _))

end Chain

end FoundationalLemmas
