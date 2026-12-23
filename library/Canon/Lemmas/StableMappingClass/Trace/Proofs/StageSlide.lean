import Canon.Lemmas.StableMappingClass.Trace.Proofs.Arrows
import Canon.Lemmas.StableMappingClass.Trace.Proofs.Cone

/-!
# Slides on the stages of a tower

A natural family of slides over a base moves the incoming ends of the chains that end high up in a
tower. It commutes with prolonging, so it gives a map of the parts of the colimit.

## Main definitions

* `StableMappingClass.Trace.slideChain`: a chain of length one slid.
* `StableMappingClass.Trace.SlideFamily`, `StableMappingClass.Trace.SlideFamily.map`.

## Main results

* `StableMappingClass.Trace.SlideFamily.map_stage`,
  `StableMappingClass.Trace.precompose_stage`.
-/

open Bundle CategoryTheory Simplicial Opposite Limits HigherBord CobordismProgram Set
open CobordismProgram.Bisimplicial CobordismProgram.LongManifold
open StableMappingClass.TimeBounded StableMappingClass.GroupCompletion
open SSet (baseChange.complex)

noncomputable section

namespace StableMappingClass.Trace

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l m : ℕ}

/-- The operator of the first edge of a chain of length two. -/
theorem front_one : front 1 = SimplexCategory.δ (2 : Fin 3) := rfl

/-- The operator of the second edge of a chain of length two. -/
theorem lastEdge_one : lastEdge 1 = SimplexCategory.δ (0 : Fin 3) := by
  ext i
  fin_cases i <;> rfl

/-- The operator of the long edge of a chain of length two. -/
theorem extendLast_front_zero : extendLast (front 0) = SimplexCategory.δ (1 : Fin 3) := by
  ext i
  fin_cases i <;> rfl

/-- The beginning of an edge is its first vertex. -/
theorem extendLast_δ_one : extendLast (SimplexCategory.δ (1 : Fin 2)) =
    SimplexCategory.δ (1 : Fin 3) := by
  ext i
  fin_cases i <;> rfl

/-- The graph of a slide. -/
def slideGraph (D : SlideData l) (q b : ExtSimplex l → ℝ) (L : Set (GraphInf F E 1 l)) :
    Set (GraphInf F E 1 l) :=
  graphMove D.map D.slope L ∩ {z | q (graphParam z) ≤ graphTime z ∧ graphTime z ≤ b (graphParam z)}

namespace SlideData

variable {D : SlideData l} {A A' B : CobObj F E d l} {W : Bordism A B}

/-- The slid bordism, starting at a given family with the same manifolds. -/
def bordismFrom (e : A.cylinder = A'.cylinder) (h : D.Applies W A'.time) : Bordism A' B where
  graph := (bordism h).graph
  time_lt := (bordism h).time_lt
  time_le_graphTime := (bordism h).time_le_graphTime
  graphTime_le_time := (bordism h).graphTime_le_time
  collar_left := by
    have := (bordism h).collar_left
    simpa only [retime, e] using this
  collar_right := (bordism h).collar_right
  isFamily := (bordism h).isFamily

end SlideData

/-- A slide applies to a chain of length one and a new incoming family. -/
structure CanSlide (D : SlideData l) (A' : BoundedObj F E d l) (x : BoundedChain F E d 1 l) :
    Prop where
  /-- The manifolds are the same. -/
  cylinder_eq : (chainObj x 0).cylinder = A'.obj.obj.cylinder
  /-- The new start is not after the pivot. -/
  le_pivot : ∀ s, A'.obj.obj.time s ≤ D.pivot s
  /-- The translated new start is not after the old one. -/
  sub_le : ∀ s, A'.obj.obj.time s - D.amount s ≤ (chainObj x 0).time s
  /-- The chain goes on until the transition is over. -/
  pivot_add_le : ∀ s, D.pivot s + D.length ≤ (chainObj x 1).time s
  /-- The chain is not an identity. -/
  time_lt : ∀ s, (chainObj x 0).time s < (chainObj x 1).time s

/-- A chain that increases the times is a bordism with positive boundary. -/
theorem exists_bordism {x : BoundedChain F E d 1 l}
    (h : ∀ s, (chainObj x 0).time s < (chainObj x 1).time s) :
    ∃ W : Bordism (chainObj x 0) (chainObj x 1), x.hom.hom.hom = CobHom.bordism W ∧
      PositiveBoundary.IsPositiveBordism W := by
  obtain ⟨W, hW⟩ := CobHom.exists_bordism_of_time_ne x.hom.hom.hom
    fun e => (h (ExtSimplex.vertex 0)).ne (congrFun e _)
  exact ⟨W, hW, (hW ▸ x.hom.hom.property :)⟩

variable {D : SlideData l} {A' : BoundedObj F E d l} {x : BoundedChain F E d 1 l}

/-- The slide applies to the bordism of the chain. -/
theorem CanSlide.applies (h : CanSlide D A' x)
    (W : Bordism (chainObj x 0) (chainObj x 1)) : D.Applies W A'.obj.obj.time where
  smooth := A'.obj.obj.isSmooth_time
  le_pivot := h.le_pivot
  sub_le := h.sub_le
  pivot_add_le := h.pivot_add_le

/-- A chain of length one slid. -/
def slideChain (h : CanSlide D A' x) : BoundedChain F E d 1 l :=
  ComposableArrows.mk₁ (⟨⟨CobHom.bordism (SlideData.bordismFrom h.cylinder_eq
      (h.applies (exists_bordism h.time_lt).choose)),
    SlideData.isPositiveBordism (h.applies _) (exists_bordism h.time_lt).choose_spec.2⟩⟩ :
    A' ⟶ x.obj 1)

/-- The graph of a slid chain. -/
theorem chainGraph_slideChain (h : CanSlide D A' x) :
    chainGraph (slideChain h) = some (slideGraph D A'.obj.obj.time (chainObj x 1).time
      (longGraph x.hom.hom.hom)) := by
  change some (slideGraph D A'.obj.obj.time (chainObj x 1).time
    (longGraph (CobHom.bordism (exists_bordism h.time_lt).choose :
      chainObj x 0 ⟶ chainObj x 1))) = _
  rw [← (exists_bordism h.time_lt).choose_spec.1]

/-- Slides of equal chains are equal. -/
theorem slideChain_congr {x' : BoundedChain F E d 1 l} {D' : SlideData l}
    {A'' : BoundedObj F E d l} (hD : D = D') (hA : A' = A'') (hx : x = x')
    (h : CanSlide D A' x) (h' : CanSlide D' A'' x') : slideChain h = slideChain h' := by
  subst hD hA hx
  rfl

/-- Sliding commutes with pullback. -/
theorem slideChain_map (g : ⦋m⦌ ⟶ ⦋l⦌) (h : CanSlide D A' x) {x' : BoundedChain F E d 1 m}
    (hx : x' = ((boundedNerve F E d).obj (op ⦋1⦌)).map g.op x)
    (h' : CanSlide (D.pullback g.toOrderHom) ((boundedPullback g.toOrderHom).obj A') x') :
    ((boundedNerve F E d).obj (op ⦋1⦌)).map g.op (slideChain h) = slideChain h' := by
  subst hx
  refine chain_ext (F := F) (E := E) (d := d) (l := m) rfl rfl ?_
  refine (chainGraph_map g (slideChain h)).trans ?_
  obtain ⟨W, hW, -⟩ := exists_bordism h.time_lt
  have hW' : (ComposableArrows.hom (C := BoundedObj F E d m)
      (((boundedNerve F E d).obj (op ⦋1⦌)).map g.op x)).hom.hom =
      CobHom.bordism (W.pullback g.toOrderHom) :=
    (congrArg (CobHom.pullback g.toOrderHom) hW :)
  refine ((congrArg (Option.map _) ((chainGraph_slideChain h).trans
    (congrArg (fun f => some (slideGraph D _ _ (longGraph f))) hW))).trans ?_).trans
    ((chainGraph_slideChain h').trans
        (congrArg (fun f => some (slideGraph _ _ _ (longGraph f))) hW')).symm
  exact congrArg some (congrArg Bordism.graph
    (SlideData.bordism_pullback (h.applies W) g.toOrderHom) :)

/-- Sliding the long edge of a chain of length two slides its first edge. -/
theorem slideChain_long (y : BoundedChain F E d 2 l)
    (h : CanSlide D A' (act (boundedNerve F E d) (SimplexCategory.δ 2) (l := op ⦋l⦌) y))
    (h' : CanSlide D A' (act (boundedNerve F E d) (SimplexCategory.δ 1) (l := op ⦋l⦌) y))
    (hlt : ∀ s, (chainObj y 1).time s < (chainObj y 2).time s) :
    chainGraph (slideChain h') = Option.merge (· ∪ ·) (chainGraph (slideChain h))
      (chainGraph (act (boundedNerve F E d) (SimplexCategory.δ 0) (l := op ⦋l⦌) y :
        BoundedChain F E d 1 l)) := by
  obtain ⟨W, hW, -⟩ := exists_bordism h.time_lt
  obtain ⟨W', hW', -⟩ := exists_bordism
    (x := act (boundedNerve F E d) (SimplexCategory.δ 0) (l := op ⦋l⦌) y) hlt
  have hlong : (ComposableArrows.hom (C := BoundedObj F E d l)
      (act (boundedNerve F E d) (SimplexCategory.δ 1) (l := op ⦋l⦌) y)).hom.hom =
      CobHom.bordism (W.comp W') := by
    refine (congrArg (fun g => g.hom.hom) (ComposableArrows.map'_comp y 0 1 2) :).trans ?_
    exact (congrArg₂ CobHom.comp hW hW' :)
  refine ((chainGraph_slideChain h').trans
    (congrArg (fun f => some (slideGraph D _ _ (longGraph f))) hlong)).trans (Eq.trans ?_
    (congrArg₂ (Option.merge _) ((chainGraph_slideChain h).trans
      (congrArg (fun f => some (slideGraph D _ _ (longGraph f))) hW))
      (congrArg CobHom.graph? hW')).symm)
  exact congrArg some (congrArg Bordism.graph
    (SlideData.bordism_comp (h.applies W) (h'.applies (W.comp W'))) :)

section Family

variable {K : SSet.{0}}

/-- A natural family of slides from the objects of one family over a base to those of another. -/
structure SlideFamily (a a' : K ⟶ (boundedNerve F E d).obj (op ⦋0⦌)) (R : ℝ) where
  /-- The slide at a simplex of the base. -/
  data : ∀ L, K.obj L → SlideData L.unop.len
  /-- The slides are natural. -/
  data_map : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (κ : K.obj L),
    data L' (K.map f κ) = (data L κ).pullback f.unop.toOrderHom
  /-- The manifolds are the same. -/
  cylinder_eq : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L), (objAt a κ).cylinder =
      (objAt a' κ).cylinder
  /-- The new start is not after the pivot. -/
  le_pivot : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L) s, (objAt a' κ).time s ≤ (data L κ).pivot s
  /-- The translated new start is not after the old one. -/
  sub_le : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L) s,
      (objAt a' κ).time s - (data L κ).amount s ≤ (objAt a κ).time s
  /-- The transition is over by `R`. -/
  pivot_add_le : ∀ L κ s, (data L κ).pivot s + (data L κ).length ≤ R
  /-- The old start is before `R`. -/
  time_lt : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L) s, (objAt a κ).time s < R

variable (T : Tower (boundedNerve F E d))

/-- The `i`th family of objects of a tower. -/
abbrev towerObj (i : ℕ) (L : SimplexCategoryᵒᵖ) : CobObj F E d L.unop.len :=
  objAt (T.vertex i) (point L)

/-- The edges of the tower increase the times. -/
def IsIncreasing : Prop :=
  ∀ i (L : SimplexCategoryᵒᵖ) s, (towerObj T i L).time s < (towerObj T (i + 1) L).time s

/-- The times of the tower are at least `R` from the stage `N` on. -/
def IsAbove (R : ℝ) (N : ℕ) : Prop :=
  ∀ j (L : SimplexCategoryᵒᵖ) s, R ≤ (towerObj T (N + j) L).time s

variable {T} (hZ : HasExtensions (boundedNerve F E d))
  {a a' : K ⟶ (boundedNerve F E d).obj (op ⦋0⦌)} {R : ℝ} {N : ℕ}

/-- The end of a chain of a stage. -/
theorem chainObj_one_stage {i : ℕ} {L : SimplexCategoryᵒᵖ}
    (z : ((T.fibreSequence hZ (op ⦋0⦌) a).obj i).obj L) :
    chainObj (z.1.1.1 : BoundedChain F E d 1 L.unop.len) 1 = towerObj T i L :=
  congrArg (fun x : BoundedChain F E d 0 L.unop.len => chainObj x 0) z.1.1.2

/-- The beginning of a chain of a stage. -/
theorem chainObj_zero_stage {i : ℕ} {L : SimplexCategoryᵒᵖ}
    (z : ((T.fibreSequence hZ (op ⦋0⦌) a).obj i).obj L) :
    chainObj (z.1.1.1 : BoundedChain F E d 1 L.unop.len) 0 = objAt a z.1.2 :=
  congrArg (fun x : BoundedChain F E d 0 L.unop.len => chainObj x 0) z.2

namespace SlideFamily

variable (S : SlideFamily a a' R) (hN : IsAbove T R N)

include hN in
/-- The slide applies to the chains of a late stage. -/
theorem canSlide (j : ℕ) {L : SimplexCategoryᵒᵖ}
    (z : ((T.fibreSequence hZ (op ⦋0⦌) a).obj (N + j)).obj L) :
    CanSlide (S.data L z.1.2) ((a'.app L z.1.2 : BoundedChain F E d 0 L.unop.len).obj 0)
      (z.1.1.1 : BoundedChain F E d 1 L.unop.len) where
  cylinder_eq := by rw [chainObj_zero_stage hZ z]; exact S.cylinder_eq L z.1.2
  le_pivot := S.le_pivot L z.1.2
  sub_le := by rw [chainObj_zero_stage hZ z]; exact S.sub_le L z.1.2
  pivot_add_le s := by
    rw [chainObj_one_stage hZ z]
    exact (S.pivot_add_le L z.1.2 s).trans (hN j L s)
  time_lt s := by
    rw [chainObj_zero_stage hZ z, chainObj_one_stage hZ z]
    exact (S.time_lt L z.1.2 s).trans_le (hN j L s)

/-- The slide on a late stage. -/
def onStage (j : ℕ) : (T.fibreSequence hZ (op ⦋0⦌) a).obj (N + j) ⟶
    (T.fibreSequence hZ (op ⦋0⦌) a').obj (N + j) where
  app L := ↾fun z => ⟨(⟨slideChain (S.canSlide hZ hN j z),
    ComposableArrows.ext₀ (boundedObj_ext (chainObj_one_stage hZ z))⟩, z.1.2),
    ComposableArrows.ext₀ rfl⟩
  naturality L L' f := by
    ext z
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    let z' := ((T.fibreSequence hZ (op ⦋0⦌) a).obj (N + j)).map f z
    have hA : (a'.app L' z'.1.2 : BoundedChain F E d 0 L'.unop.len).obj 0 =
        (boundedPullback f.unop.toOrderHom).obj
          ((a'.app L z.1.2 : BoundedChain F E d 0 L.unop.len).obj 0) :=
      congrArg (fun x : BoundedChain F E d 0 L'.unop.len => x.obj 0)
        (NatTrans.naturality_apply a' f z.1.2)
    have h' : CanSlide ((S.data L z.1.2).pullback f.unop.toOrderHom)
        ((boundedPullback f.unop.toOrderHom).obj
          ((a'.app L z.1.2 : BoundedChain F E d 0 L.unop.len).obj 0))
        (z'.1.1.1 : BoundedChain F E d 1 L'.unop.len) := by
      rw [← hA, ← S.data_map f z.1.2]
      exact S.canSlide hZ hN j z'
    exact (slideChain_congr (S.data_map f z.1.2) hA rfl (S.canSlide hZ hN j z') h').trans
      (slideChain_map f.unop (S.canSlide hZ hN j z) rfl h').symm

/-- The slide commutes with prolonging along the tower. -/
theorem onStage_link (hT : IsIncreasing T) (j : ℕ) :
    (T.fibreSequence hZ (op ⦋0⦌) a).map
        (homOfLE (Nat.le_add_right (N + j) 1) : N + j ⟶ N + (j + 1)) ≫ S.onStage hZ hN (j + 1) =
      S.onStage hZ hN j ≫ (T.fibreSequence hZ (op ⦋0⦌) a').map
        (homOfLE (Nat.le_add_right (N + j) 1) : N + j ⟶ N + (j + 1)) := by
  have e := T.fibreSequence_map_succ hZ (op ⦋0⦌) a (N + j)
  have e' := T.fibreSequence_map_succ hZ (op ⦋0⦌) a' (N + j)
  refine (congrArg (· ≫ S.onStage hZ hN (j + 1)) e).trans
    (Eq.trans ?_ (congrArg (S.onStage hZ hN j ≫ ·) e').symm)
  ext L z
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
  obtain ⟨y, ⟨hy₁, hy₂⟩, -⟩ := T.exists_extension hZ z.1.1
  obtain ⟨y', ⟨hy₁', hy₂'⟩, -⟩ := T.exists_extension hZ (((S.onStage hZ hN j).app L z).1.1)
  let z₁ : ((T.fibreSequence hZ (op ⦋0⦌) a).obj (N + (j + 1))).obj L :=
    (SSet.baseChange.map a ((T.link hZ (N + j)).app (op ⦋0⦌))
      (NatTrans.congr_app (Tower.link_stageForget hZ (N + j)) (op ⦋0⦌))).app L z
  have hlink : (z₁.1.1.1 : BoundedChain F E d 1 L.unop.len) =
      act (boundedNerve F E d) (SimplexCategory.δ 1) (l := L) y := by
    rw [← extendLast_front_zero]
    exact Tower.linkFun_eq hZ z.1.1 hy₁ hy₂
  have hlink' : (Tower.linkFun hZ (((S.onStage hZ hN j).app L z).1.1)).1 =
      act (boundedNerve F E d) (SimplexCategory.δ 1) (l := L) y' := by
    rw [← extendLast_front_zero]
    exact Tower.linkFun_eq hZ _ hy₁' hy₂'
  have hy1 : chainObj (y : BoundedChain F E d 2 L.unop.len) 1 = towerObj T (N + j) L :=
    (congrArg (fun x : BoundedChain F E d 1 L.unop.len => chainObj x 1) hy₁).trans
      (chainObj_one_stage hZ z)
  have hy2 : chainObj (y : BoundedChain F E d 2 L.unop.len) 2 = towerObj T (N + j + 1) L :=
    (congrArg (fun x : BoundedChain F E d 1 L.unop.len => chainObj x 1) hy₂).trans
      (congrArg (fun x : BoundedChain F E d 0 L.unop.len => chainObj x 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (T.edge_tgt (N + j)) L) _))
  have hy1' : chainObj (y' : BoundedChain F E d 2 L.unop.len) 2 =
      chainObj (y : BoundedChain F E d 2 L.unop.len) 2 :=
    (congrArg (fun x : BoundedChain F E d 1 L.unop.len => chainObj x 1) (hy₂'.trans hy₂.symm))
  have hsl₀ : CanSlide (S.data L z.1.2) ((a'.app L z.1.2 : BoundedChain F E d 0 L.unop.len).obj 0)
      (act (boundedNerve F E d) (SimplexCategory.δ 2) (l := L) y) := by
    rw [← front_one, hy₁]
    exact S.canSlide hZ hN j z
  have hsl₁ : CanSlide (S.data L z.1.2) ((a'.app L z.1.2 : BoundedChain F E d 0 L.unop.len).obj 0)
      (act (boundedNerve F E d) (SimplexCategory.δ 1) (l := L) y) :=
    hlink ▸ S.canSlide hZ hN (j + 1) z₁
  have hfirst : slideChain hsl₀ = act (boundedNerve F E d) (SimplexCategory.δ 2) (l := L) y' :=
    (slideChain_congr rfl rfl hy₁ hsl₀ (S.canSlide hZ hN j z)).trans hy₁'.symm
  refine Eq.trans (slideChain_congr rfl rfl hlink (S.canSlide hZ hN (j + 1) z₁) hsl₁)
    (Eq.trans ?_ hlink'.symm)
  refine chain_ext (F := F) (E := E) (d := d) (l := L.unop.len) ?_ hy1'.symm ?_
  · exact (congrArg (fun x : BoundedChain F E d 1 L.unop.len => chainObj x 0) hfirst :)
  · refine (slideChain_long _ hsl₀ hsl₁ fun s => ?_).trans
      (Eq.trans ?_ (chainGraph_long _ rfl rfl rfl).symm)
    · exact (congrArg (fun A : CobObj F E d L.unop.len => A.time s) hy1).trans_lt
        ((hT (N + j) L s).trans_eq
          (congrArg (fun A : CobObj F E d L.unop.len => A.time s) hy2).symm)
    · exact congrArg₂ (Option.merge (· ∪ ·)) (congrArg chainGraph hfirst)
        (congrArg chainGraph ((lastEdge_one ▸ hy₂.trans hy₂'.symm :)))

/-- The map of the parts of the colimit given by a family of slides. -/
def map (hT : IsIncreasing T) :
    (baseChange.complex a ((T.forget hZ).app (op ⦋0⦌)) : SSet.{0}) ⟶
      baseChange.complex a' ((T.forget hZ).app (op ⦋0⦌)) :=
  T.lateStageMap hZ (op ⦋0⦌) N (S.onStage hZ hN) (S.onStage_link hZ hN hT)

/-- On a late stage the map slides the chains. -/
theorem map_stage (hT : IsIncreasing T) (j : ℕ) :
    (T.fibreCocone hZ (op ⦋0⦌) a).ι.app (N + j) ≫ S.map hZ hN hT =
      S.onStage hZ hN j ≫ (T.fibreCocone hZ (op ⦋0⦌) a').ι.app (N + j) :=
  T.ι_lateStageMap hZ (op ⦋0⦌) N (S.onStage hZ hN) (S.onStage_link hZ hN hT) j

end SlideFamily

/-- Precomposition by a family of edges on a stage takes the long edge of any filling. -/
theorem precompose_stage (η : K ⟶ (boundedNerve F E d).obj (op ⦋1⦌))
    (h₀ : η ≫ (boundedNerve F E d).map (SimplexCategory.δ 0).op = a)
    (h₁ : η ≫ (boundedNerve F E d).map (SimplexCategory.δ 1).op = a') {i : ℕ}
    {L : SimplexCategoryᵒᵖ} (z : ((T.fibreSequence hZ (op ⦋0⦌) a).obj i).obj L)
    {y : ((boundedNerve F E d).obj (op ⦋2⦌)).obj L}
    (hy₁ : act (boundedNerve F E d) (SimplexCategory.δ 2) y = η.app L z.1.2)
    (hy₂ : act (boundedNerve F E d) (SimplexCategory.δ 0) y = z.1.1.1)
    (hy : act (boundedNerve F E d) (SimplexCategory.δ 1) y ∈ (T.stageObj i 0).obj L) :
    ((precompose (T.liftsUniquely_forget hZ) η h₀ h₁).app L
        (((T.fibreCocone hZ (op ⦋0⦌) a).ι.app i).app L z)).1 =
      (((T.toTotal hZ i).app (op ⦋0⦌)).app L ⟨_, hy⟩, z.1.2) := by
  have hlast : act (boundedNerve F E d) (lastVertex 2) y =
      (T.vertex i).app L (point L) := by
    rw [← δ_lastEdge, act_comp, lastEdge_one, hy₂, δ_zero_eq_lastVertex]
    exact z.1.1.2
  refine (precompose_app (T.liftsUniquely_forget hZ) η h₀ h₁ _
    (Y := ((T.toTotal hZ i).app (op ⦋1⦌)).app L ⟨y, hlast⟩) ?_ ?_).trans
      (Prod.ext ?_ rfl)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (T.toTotal_forget hZ i) (op ⦋1⦌)) L) _).trans hy₁
  · refine (app_act (T.toTotal hZ i) (lastVertex 1) _).symm.trans
      (congrArg (((T.toTotal hZ i).app (op ⦋0⦌)).app L) (Subtype.ext ?_))
    refine Eq.trans ?_ hy₂
    change act (boundedNerve F E d) (extendLast (lastVertex 1)) y = _
    congr 1
    ext i
    fin_cases i <;> rfl
  · refine (app_act (T.toTotal hZ i) (SimplexCategory.δ 1) _).symm.trans
      (congrArg (((T.toTotal hZ i).app (op ⦋0⦌)).app L) (Subtype.ext ?_))
    change act (boundedNerve F E d) (extendLast (SimplexCategory.δ 1)) y = _
    rw [extendLast_δ_one]

end Family

end StableMappingClass.Trace
