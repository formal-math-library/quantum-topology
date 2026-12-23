import Canon.Lemmas.StableMappingClass.Trace.Proofs.StageSlide

/-!
# Straight cylinders act invertibly up to homotopy

Two bases whose families have the same manifolds, the second at earlier times, are joined by a
family of straight cylinders. Precomposition by it has a homotopy inverse on the parts of a tower
whose times tend to infinity: slide the incoming ends up.

## Main definitions

* `StableMappingClass.Trace.IsDiverging`: the times of a tower tend to infinity.
* `StableMappingClass.Trace.straightEdge`: the edges of straight cylinders.

## Main results

* `StableMappingClass.Trace.isHomologyIso_straight`
-/

open Bundle CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherBord CobordismProgram Set HigherCat
open CobordismProgram.Bisimplicial CobordismProgram.LongManifold
open StableMappingClass.TimeBounded StableMappingClass.GroupCompletion
open CobordismProgram.Descent
open SSet (baseChange.complex)

open scoped ContDiff Topology

noncomputable section

namespace StableMappingClass.Trace

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l m : ℕ}

/-- Slides with the same data are equal. -/
theorem SlideData.ext' {D D' : SlideData l} (hp : D.pivot = D'.pivot) (ha : D.amount = D'.amount)
    (hl : D.length = D'.length) : D = D' := by
  cases D
  cases D'
  subst hp ha hl
  rfl

/-- The weight one gives paths pinned to the simplicial map at every time. -/
theorem isPinned_conePath_one (v : Fin (l + 1)) (f : Fin (m + 1) → Fin (l + 1))
    (a : ExtSimplex m → ℝ) :
    IsPinnedBelow (conePath v f fun _ _ => 1) f a ∧ IsPinnedAbove (conePath v f fun _ _ => 1) f a :=
  ⟨isPinnedBelow_conePath_one one_pos fun _ _ _ => rfl,
    isPinnedAbove_conePath_one one_pos fun _ _ _ => rfl⟩

/-- The cylinder over the identity. -/
theorem cylinder_pullback_id (A : CobObj F E d l) : (A.pullback id).cylinder = A.cylinder := by
  ext z
  have e : GraphInf.map (id : Fin (l + 1) → Fin (l + 1)) z = z :=
    Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_id _))) rfl) rfl
  exact Iff.of_eq (congrArg (· ∈ A.cylinder) e)

/-- The straight bordism between two families with the same manifolds. -/
def straightBetween {A B : CobObj F E d l} (e : A.cylinder = B.cylinder)
    (h : ∀ s, A.time s < B.time s) : Bordism A B :=
  coneBordism B 0 id (w := fun _ _ => 1) contDiff_const ((cylinder_pullback_id B).trans e.symm)
    (cylinder_pullback_id B) h (isPinned_conePath_one 0 id _).1 (isPinned_conePath_one 0 id _).2

/-- The straight bordism is the cylinder between the two times. -/
theorem graph_straightBetween {A B : CobObj F E d l} (e : A.cylinder = B.cylinder)
    (h : ∀ s, A.time s < B.time s) :
    (straightBetween e h).graph = B.cylinder ∩
      {z | A.time (graphParam z) ≤ graphTime z ∧ graphTime z ≤ B.time (graphParam z)} := by
  rw [straightBetween, coneBordism_one (hone := fun _ _ => rfl), cylinder_pullback_id]

/-- A composite that starts with a straight bordism has the long manifold of the rest. -/
theorem longGraph_straight_comp' {A B C : CobObj F E d l} (f : A ⟶ B) (g : B ⟶ C)
    (hf : CobHom.graph? f = some (B.cylinder ∩
      {z | A.time (graphParam z) ≤ graphTime z ∧ graphTime z ≤ B.time (graphParam z)}))
    (e : A.cylinder = B.cylinder) :
    longGraph (f ≫ g) = longGraph g := by
  ext z
  rcases le_total (graphTime z) (B.time (graphParam z)) with h | h
  · rw [mem_longGraph_comp_of_le _ _ h]
    obtain ⟨ε, -, hpos, hε⟩ := exists_collar_longGraph_left g
    rw [hε z (lt_of_le_of_lt h (lt_add_of_pos_right _ (hpos _)))]
    change _ ∈ _ ∪ (CobHom.graph? f).getD ∅ ∪ _ ↔ _
    rw [hf, e]
    refine ⟨?_, fun hz => ?_⟩
    · rintro ((⟨hz, -⟩ | ⟨hz, -⟩) | ⟨hz, -⟩) <;> exact hz
    rcases le_total (graphTime z) (A.time (graphParam z)) with h' | h'
    · exact Or.inl (Or.inl ⟨hz, h'⟩)
    · exact Or.inl (Or.inr ⟨hz, h', h⟩)
  · exact mem_longGraph_comp_of_ge _ _ h

variable {T : Tower (boundedNerve F E d)}

/-- The times of a tower tend to infinity. -/
def IsDiverging (T : Tower (boundedNerve F E d)) : Prop :=
  ∀ R : ℝ, ∃ N, IsAbove T R N

variable (hZ : HasExtensions (boundedNerve F E d)) {K : SSet.{0}}
  (a a' : K ⟶ (boundedNerve F E d).obj (op ⦋0⦌))

/-- Two bases with the same manifolds, the second before the first. -/
structure IsStraightPair : Prop where
  /-- The manifolds are the same. -/
  cylinder_eq : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L),
    (objAt a' κ).cylinder = (objAt a κ).cylinder
  /-- The second is earlier. -/
  time_lt : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L) s, (objAt a' κ).time s < (objAt a κ).time s

variable {a a'} (h : IsStraightPair a a')

/-- The edges of straight cylinders. -/
def straightEdge : K ⟶ (boundedNerve F E d).obj (op ⦋1⦌) :=
  edgeOfFamily a' a (fun L κ => straightBetween (h.cylinder_eq L κ) (h.time_lt L κ))
    (fun _ _ => isPositiveBordism_coneBordism _ _ _ _ _) fun {L L'} f κ => by
      have eb : objAt a (K.map f κ) = (objAt a κ).pullback f.unop.toOrderHom :=
        congrArg (fun x : BoundedChain F E d 0 L'.unop.len => chainObj x 0)
          (NatTrans.naturality_apply a f κ)
      have ea : objAt a' (K.map f κ) = (objAt a' κ).pullback f.unop.toOrderHom :=
        congrArg (fun x : BoundedChain F E d 0 L'.unop.len => chainObj x 0)
          (NatTrans.naturality_apply a' f κ)
      rw [graph_straightBetween, graph_straightBetween, eb, ea]
      rfl

/-- The straight edges end at the first base. -/
theorem straightEdge_tgt :
    straightEdge h ≫ (boundedNerve F E d).map (SimplexCategory.δ 0).op = a := by
  refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun κ => ?_)
  exact ComposableArrows.ext₀ rfl

/-- The straight edges begin at the second base. -/
theorem straightEdge_src :
    straightEdge h ≫ (boundedNerve F E d).map (SimplexCategory.δ 1).op = a' := by
  refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun κ => ?_)
  exact ComposableArrows.ext₀ rfl

/-- The graph of a straight edge. -/
theorem chainGraph_straightEdge {L : SimplexCategoryᵒᵖ} (κ : K.obj L) :
    chainGraph ((straightEdge h).app L κ : BoundedChain F E d 1 L.unop.len) =
      some ((objAt a κ).cylinder ∩ {z | (objAt a' κ).time (graphParam z) ≤ graphTime z ∧
        graphTime z ≤ (objAt a κ).time (graphParam z)}) :=
  congrArg some (graph_straightBetween (h.cylinder_eq L κ) (h.time_lt L κ))

/-- The weight of a homotopy at a simplex of the prism: one at the beginning, zero at the end. -/
def homotopyWeight {L : SimplexCategoryᵒᵖ} (c : (Δ[1] : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) : ℝ :=
  1 - TimeBounded.weight (vertexValues c) s

/-- The weight is natural. -/
theorem homotopyWeight_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (c : (Δ[1] : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len) :
    homotopyWeight ((Δ[1] : SSet.{0}).map f c) s =
      homotopyWeight c (ExtSimplex.map f.unop.toOrderHom s) := by
  rw [homotopyWeight, homotopyWeight, TimeBounded.weight_map]
  rfl

/-- The weight is one at the beginning. -/
theorem homotopyWeight_zero {K : SSet.{0}} {L : SimplexCategoryᵒᵖ} (κ : K.obj L)
    (s : ExtSimplex L.unop.len) :
    homotopyWeight ((SSet.ι₀.app L κ : (K ⊗ Δ[1]).obj L)).2 s = 1 := by
  rw [homotopyWeight, show vertexValues ((SSet.ι₀.app L κ : (K ⊗ Δ[1]).obj L)).2 = fun _ => 0 from
    funext fun _ => Nat.cast_zero, TimeBounded.weight_zero, sub_zero]

/-- The weight is zero at the end. -/
theorem homotopyWeight_one {K : SSet.{0}} {L : SimplexCategoryᵒᵖ} (κ : K.obj L)
    (s : ExtSimplex L.unop.len) :
    homotopyWeight ((SSet.ι₁.app L κ : (K ⊗ Δ[1]).obj L)).2 s = 0 := by
  rw [homotopyWeight, show vertexValues ((SSet.ι₁.app L κ : (K ⊗ Δ[1]).obj L)).2 = fun _ => 1 from
    funext fun _ => Nat.cast_one, TimeBounded.weight_one, sub_self]

/-- The weight is between zero and one. -/
theorem homotopyWeight_mem {L : SimplexCategoryᵒᵖ} (c : (Δ[1] : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) : 0 ≤ homotopyWeight c s ∧ homotopyWeight c s ≤ 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (TimeBounded.weight_nonneg _ s)⟩

variable {R : ℝ} (hR : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L) s, (objAt a κ).time s < R)

/-- The slide that takes the second base to the first. -/
def upData (L : SimplexCategoryᵒᵖ) (κ : K.obj L) : SlideData L.unop.len where
  pivot := (objAt a κ).time
  isSmooth_pivot := (objAt a κ).isSmooth_time
  amount s := (objAt a κ).time s - (objAt a' κ).time s
  isSmooth_amount :=
    ⟨fun e => (objAt a κ).time (simplexRetraction _ e) - (objAt a' κ).time (simplexRetraction _ e),
      (contDiff_comp_retraction (objAt a κ).isSmooth_time).sub
        (contDiff_comp_retraction (objAt a' κ).isSmooth_time),
      fun s => by
        dsimp only
        rw [simplexRetraction_self]⟩
  amount_nonneg s := sub_nonneg.2 (h.time_lt L κ s).le
  length := 1
  length_pos := one_pos

/-- The slides of the homotopies, with the amount weighted by the parameter of the interval. -/
def prismData (L : SimplexCategoryᵒᵖ) (κ : (K ⊗ Δ[1]).obj L) : SlideData L.unop.len where
  pivot := (objAt a κ.1).time
  isSmooth_pivot := (objAt a κ.1).isSmooth_time
  amount s := (upData h L κ.1).amount s * homotopyWeight κ.2 s
  isSmooth_amount := by
    obtain ⟨G, hG, hGs⟩ := (upData h L κ.1).isSmooth_amount
    exact ⟨fun e => G e * (1 - LongCuts.time (vertexValues κ.2) e),
      hG.mul (contDiff_const.sub (TimeBounded.contDiff_time _)), fun s => by
        change _ * homotopyWeight κ.2 s = _
        rw [hGs]⟩
  amount_nonneg s :=
    mul_nonneg ((upData h L κ.1).amount_nonneg s) (homotopyWeight_mem κ.2 s).1
  length := 1
  length_pos := one_pos

/-- The times are natural. -/
theorem time_objAt_map (b : K ⟶ (boundedNerve F E d).obj (op ⦋0⦌)) {L L' : SimplexCategoryᵒᵖ}
    (f : L ⟶ L') (κ : K.obj L) (s : ExtSimplex L'.unop.len) :
    (objAt b (K.map f κ)).time s = (objAt b κ).time (ExtSimplex.map f.unop.toOrderHom s) :=
  congrArg (fun x : BoundedChain F E d 0 L'.unop.len => (chainObj x 0).time s)
    (NatTrans.naturality_apply b f κ)

include h in
/-- The slides are natural. -/
theorem upData_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (κ : K.obj L) :
    upData h L' (K.map f κ) = (upData h L κ).pullback f.unop.toOrderHom :=
  SlideData.ext' (funext (time_objAt_map a f κ))
    (funext fun s => congrArg₂ (· - ·) (time_objAt_map a f κ s) (time_objAt_map a' f κ s)) rfl

include h in
/-- The slides of the homotopies are natural. -/
theorem prismData_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (κ : (K ⊗ Δ[1]).obj L) :
    prismData h L' ((K ⊗ Δ[1]).map f κ) = (prismData h L κ).pullback f.unop.toOrderHom :=
  SlideData.ext' (funext (time_objAt_map a f κ.1))
    (funext fun s => congrArg₂ (· * ·)
      (congrArg₂ (· - ·) (time_objAt_map a f κ.1 s) (time_objAt_map a' f κ.1 s))
      (homotopyWeight_map f κ.2 s)) rfl

/-- Sliding the second base up to the first. -/
def upFamily : SlideFamily a' a (R + 1) where
  data := upData h
  data_map := upData_map h
  cylinder_eq := h.cylinder_eq
  le_pivot _ _ _ := le_rfl
  sub_le L κ s := by
    change (objAt a κ).time s - ((objAt a κ).time s - (objAt a' κ).time s) ≤ _
    linarith
  pivot_add_le L κ s := by
    change (objAt a κ).time s + 1 ≤ R + 1
    linarith [hR L κ s]
  time_lt L κ s := by linarith [hR L κ s, h.time_lt L κ s]

/-- The slides of the homotopy on the first base. -/
def sourcePrism :
    SlideFamily (fst K Δ[1] ≫ a) (fst K Δ[1] ≫ a) (R + 1) where
  data := prismData h
  data_map := prismData_map h
  cylinder_eq _ _ := rfl
  le_pivot _ _ _ := le_rfl
  sub_le L κ s := by
    change (objAt a κ.1).time s - _ ≤ (objAt a κ.1).time s
    linarith [(prismData h L κ).amount_nonneg s]
  pivot_add_le L κ s := by
    change (objAt a κ.1).time s + 1 ≤ R + 1
    linarith [hR L κ.1 s]
  time_lt L κ s := by
    change (objAt a κ.1).time s < R + 1
    linarith [hR L κ.1 s]

/-- The slides of the homotopy on the second base. -/
def targetPrism :
    SlideFamily (fst K Δ[1] ≫ a') (fst K Δ[1] ≫ a') (R + 1) where
  data := prismData h
  data_map := prismData_map h
  cylinder_eq _ _ := rfl
  le_pivot L κ s := (h.time_lt L κ.1 s).le
  sub_le L κ s := by
    change (objAt a' κ.1).time s - _ ≤ (objAt a' κ.1).time s
    linarith [(prismData h L κ).amount_nonneg s]
  pivot_add_le L κ s := by
    change (objAt a κ.1).time s + 1 ≤ R + 1
    linarith [hR L κ.1 s]
  time_lt L κ s := by
    change (objAt a' κ.1).time s < R + 1
    linarith [hR L κ.1 s, h.time_lt L κ.1 s]

variable {N : ℕ} (hN : IsAbove T (R + 1) N) (hT : IsIncreasing T)

/-- Precomposition by the straight cylinders. -/
abbrev straightMap : (baseChange.complex a ((T.forget hZ).app (op ⦋0⦌)) : SSet.{0}) ⟶
    baseChange.complex a' ((T.forget hZ).app (op ⦋0⦌)) :=
  precompose (T.liftsUniquely_forget hZ) (straightEdge h) (straightEdge_tgt h) (straightEdge_src h)

/-- Maps out of a part of the colimit agree when they do on the simplices from late stages. -/
theorem hom_ext_stage {Y : SSet.{0}} (N : ℕ)
    {g g' : (baseChange.complex a ((T.forget hZ).app (op ⦋0⦌)) : SSet.{0}) ⟶ Y}
    (hg : ∀ j L (z : ((T.fibreSequence hZ (op ⦋0⦌) a).obj (N + j)).obj L),
      g.app L (((T.fibreCocone hZ (op ⦋0⦌) a).ι.app (N + j)).app L z) =
        g'.app L (((T.fibreCocone hZ (op ⦋0⦌) a).ι.app (N + j)).app L z)) : g = g' :=
  T.fibre_hom_ext hZ (op ⦋0⦌) N fun j =>
    NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun z => hg j L z)

variable {b : K ⟶ (boundedNerve F E d).obj (op ⦋0⦌)}

/-- A filling by a straight edge of a chain of a late stage. -/
theorem exists_straight_filling {j : ℕ} {L : SimplexCategoryᵒᵖ}
    (z : ((T.fibreSequence hZ (op ⦋0⦌) a).obj (N + j)).obj L) :
    ∃ (y : ((boundedNerve F E d).obj (op ⦋2⦌)).obj L)
      (hy : act (boundedNerve F E d) (SimplexCategory.δ 1) y ∈ (T.stageObj (N + j) 0).obj L),
      act (boundedNerve F E d) (SimplexCategory.δ 2) y = (straightEdge h).app L z.1.2 ∧
      act (boundedNerve F E d) (SimplexCategory.δ 0) y = z.1.1.1 ∧
      longGraph (ComposableArrows.hom (C := BoundedObj F E d L.unop.len)
          (act (boundedNerve F E d) (SimplexCategory.δ 1) y)).hom.hom =
        longGraph (ComposableArrows.hom (C := BoundedObj F E d L.unop.len) z.1.1.1).hom.hom ∧
      ((straightMap hZ h).app L
        (((T.fibreCocone hZ (op ⦋0⦌) a).ι.app (N + j)).app L z)).1 =
        (((T.toTotal hZ (N + j)).app (op ⦋0⦌)).app L ⟨_, hy⟩, z.1.2) := by
  obtain ⟨y, ⟨hy₁, hy₂⟩, -⟩ := hZ 1 L ((straightEdge h).app L z.1.2) z.1.1.1 (by
    refine z.2.trans (Eq.trans ?_ (congrArg (fun g => act (boundedNerve F E d) g
      ((straightEdge h).app L z.1.2)) δ_zero_eq_lastVertex))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (straightEdge_tgt h) L) z.1.2).symm)
  rw [front_one] at hy₁
  rw [lastEdge_one] at hy₂
  have hy : act (boundedNerve F E d) (SimplexCategory.δ 1) y ∈ (T.stageObj (N + j) 0).obj L := by
    change act (boundedNerve F E d) (lastVertex 1) _ = _
    refine Eq.trans ?_ z.1.1.2
    rw [← hy₂, ← act_comp, ← act_comp]
    congr 1
  refine ⟨y, hy, hy₁, hy₂, ?_, precompose_stage hZ _ _ _ z hy₁ hy₂ hy⟩
  let y' : BoundedChain F E d 2 L.unop.len := y
  have hf : CobHom.graph? (y'.map' 0 1).hom.hom = some ((chainObj y' 1).cylinder ∩
      {w | (chainObj y' 0).time (graphParam w) ≤ graphTime w ∧
        graphTime w ≤ (chainObj y' 1).time (graphParam w)}) := by
    have h0 : chainObj y' 0 = objAt a' z.1.2 :=
      congrArg (fun x : BoundedChain F E d 1 L.unop.len => chainObj x 0) hy₁
    have h1 : chainObj y' 1 = objAt a z.1.2 :=
      congrArg (fun x : BoundedChain F E d 1 L.unop.len => chainObj x 1) hy₁
    rw [h0, h1]
    exact (congrArg chainGraph hy₁ :).trans (chainGraph_straightEdge h z.1.2)
  have he : (chainObj y' 0).cylinder = (chainObj y' 1).cylinder := by
    rw [show chainObj y' 0 = objAt a' z.1.2 from
        congrArg (fun x : BoundedChain F E d 1 L.unop.len => chainObj x 0) hy₁,
      show chainObj y' 1 = objAt a z.1.2 from
        congrArg (fun x : BoundedChain F E d 1 L.unop.len => chainObj x 1) hy₁]
    exact h.cylinder_eq L z.1.2
  refine ((congrArg (fun g => longGraph g.hom.hom) (ComposableArrows.map'_comp y' 0 1 2) :).trans
    (longGraph_straight_comp' _ _ hf he)).trans ?_
  exact (congrArg (fun x : BoundedChain F E d 1 L.unop.len =>
    longGraph (ComposableArrows.hom x).hom.hom) hy₂ :)

/-- A slide by zero changes no chain. -/
theorem slideChain_zero {D : SlideData l} {A' : BoundedObj F E d l} {x : BoundedChain F E d 1 l}
    (hx : CanSlide D A' x) (h0 : ∀ s, D.amount s = 0) (hA : A'.obj.obj = chainObj x 0) :
    slideChain hx = x := by
  refine chain_ext hA rfl ?_
  obtain ⟨W, hW, -⟩ := exists_bordism hx.time_lt
  refine ((chainGraph_slideChain hx).trans ?_).trans (congrArg CobHom.graph? hW).symm
  rw [hW, hA]
  have hz : D.Applies W (chainObj x 0).time :=
    (congrArg (fun B => D.Applies W (CobObj.time B)) hA).mp (hx.applies W)
  exact congrArg some (congrArg Bordism.graph (SlideData.bordism_zero hz h0) :)

/-- A slide family maps a simplex from a late stage to the slid simplex. -/
theorem map_stage_apply {b b' : K ⟶ (boundedNerve F E d).obj (op ⦋0⦌)} (S : SlideFamily b b' R)
    (hN' : IsAbove T R N) (hT : IsIncreasing T) (j : ℕ) {L : SimplexCategoryᵒᵖ}
    (z : ((T.fibreSequence hZ (op ⦋0⦌) b).obj (N + j)).obj L) :
    (S.map hZ hN' hT).app L (((T.fibreCocone hZ (op ⦋0⦌) b).ι.app (N + j)).app L z) =
      ((T.fibreCocone hZ (op ⦋0⦌) b').ι.app (N + j)).app L
        ((S.onStage hZ hN' j).app L z) := by
  have e := S.map_stage hZ hN' hT j
  generalize S.map hZ hN' hT = g at e ⊢
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e L) z

/-- An end of a homotopy given by slides, on a simplex from a late stage. -/
theorem prismEnd_apply {b : K ⟶ (boundedNerve F E d).obj (op ⦋0⦌)}
    (S : SlideFamily (fst K Δ[1] ≫ b) (fst K Δ[1] ≫ b) R) (hN' : IsAbove T R N)
    (hT : IsIncreasing T) {c : K ⟶ K ⊗ Δ[1]} (hc : c ≫ fst K Δ[1] ≫ b = b)
    (hcfst : ∀ L κ, (c.app L κ).1 = κ) (j : ℕ) {L : SimplexCategoryᵒᵖ}
    (z : ((T.fibreSequence hZ (op ⦋0⦌) b).obj (N + j)).obj L)
    (z₀ : ((T.fibreSequence hZ (op ⦋0⦌) (fst K Δ[1] ≫ b)).obj (N + j)).obj L)
    (hz₀ : z₀.1 = (z.1.1, c.app L z.1.2)) :
    ((reindex (a := fst K Δ[1] ≫ b) c hc ((T.forget hZ).app (op ⦋0⦌)) ≫ S.map hZ hN' hT ≫
        reindex (fst K Δ[1]) rfl ((T.forget hZ).app (op ⦋0⦌))).app L
      (((T.fibreCocone hZ (op ⦋0⦌) b).ι.app (N + j)).app L z)).1 =
    (((T.toTotal hZ (N + j)).app (op ⦋0⦌)).app L ((S.onStage hZ hN' j).app L z₀).1.1, z.1.2) := by
  have e : (reindex (a := fst K Δ[1] ≫ b) c hc ((T.forget hZ).app (op ⦋0⦌))).app L
      (((T.fibreCocone hZ (op ⦋0⦌) b).ι.app (N + j)).app L z) =
      ((T.fibreCocone hZ (op ⦋0⦌) (fst K Δ[1] ≫ b)).ι.app (N + j)).app L z₀ := by
    refine Subtype.ext (Prod.ext (congrArg (((T.toTotal hZ (N + j)).app (op ⦋0⦌)).app L)
      (congrArg Prod.fst hz₀ :).symm) (congrArg Prod.snd hz₀ :).symm)
  refine (congrArg (fun w => ((reindex (fst K Δ[1]) rfl ((T.forget hZ).app (op ⦋0⦌))).app L
    ((S.map hZ hN' hT).app L w)).1) e).trans ?_
  refine (congrArg (fun w => ((reindex (fst K Δ[1]) rfl ((T.forget hZ).app (op ⦋0⦌))).app L w).1)
    (map_stage_apply hZ S hN' hT j z₀)).trans ?_
  exact Prod.ext rfl ((congrArg Prod.fst (congrArg Prod.snd hz₀) :).trans (hcfst L z.1.2))

include hN in
/-- At the beginning the homotopy on the first base is the composite of the straight cylinders
and the slide. -/
theorem sourcePrism_zero :
    reindex (a := fst K Δ[1] ≫ a) SSet.ι₀ (by simp) ((T.forget hZ).app (op ⦋0⦌)) ≫
        (sourcePrism h hR).map hZ hN hT ≫
        reindex (fst K Δ[1]) rfl ((T.forget hZ).app (op ⦋0⦌)) =
      straightMap hZ h ≫ (upFamily h hR).map hZ hN hT := by
  refine hom_ext_stage hZ N fun j L z => Subtype.ext ?_
  obtain ⟨y, hy, hy₁, -, hlong, hP⟩ := exists_straight_filling hZ h z
  have hfront : act (boundedNerve F E d) (front 0) (act (boundedNerve F E d)
      (SimplexCategory.δ 1) y) = a'.app L z.1.2 := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app (straightEdge_src h) L) z.1.2)
    refine Eq.trans ?_ (congrArg (act (boundedNerve F E d) (SimplexCategory.δ 1)) hy₁)
    rw [← act_comp, ← act_comp]
    congr 1
    ext i
    fin_cases i
    rfl
  let z₁ : ((T.fibreSequence hZ (op ⦋0⦌) a').obj (N + j)).obj L := ⟨(⟨_, hy⟩, z.1.2), hfront⟩
  have hP' : (straightMap hZ h).app L
      (((T.fibreCocone hZ (op ⦋0⦌) a).ι.app (N + j)).app L z) =
      ((T.fibreCocone hZ (op ⦋0⦌) a').ι.app (N + j)).app L z₁ := Subtype.ext hP
  let z₀ : ((T.fibreSequence hZ (op ⦋0⦌) (fst K Δ[1] ≫ a)).obj (N + j)).obj L :=
    ⟨(z.1.1, SSet.ι₀.app L z.1.2), z.2⟩
  refine (prismEnd_apply hZ (sourcePrism h hR) hN hT _ (fun _ _ => rfl) j z z₀ rfl).trans
    (Eq.trans ?_ (congrArg Subtype.val ((congrArg (((upFamily h hR).map hZ hN hT).app L) hP').trans
      (map_stage_apply hZ (upFamily h hR) hN hT j z₁))).symm)
  refine Prod.ext (congrArg (((T.toTotal hZ (N + j)).app (op ⦋0⦌)).app L) (Subtype.ext ?_)) rfl
  have hend : chainObj (z.1.1.1 : BoundedChain F E d 1 L.unop.len) 1 =
      chainObj (z₁.1.1.1 : BoundedChain F E d 1 L.unop.len) 1 :=
    (chainObj_one_stage hZ z).trans (chainObj_one_stage hZ z₁).symm
  refine chain_ext (F := F) (E := E) (d := d) rfl hend ?_
  refine (chainGraph_slideChain ((sourcePrism h hR).canSlide hZ hN j z₀)).trans (Eq.trans ?_
    (chainGraph_slideChain ((upFamily h hR).canSlide hZ hN j z₁)).symm)
  have hD : prismData h L (SSet.ι₀.app L z.1.2) = upData h L z.1.2 :=
    SlideData.ext' rfl (funext fun s => by
      change _ * homotopyWeight _ s = _
      rw [homotopyWeight_zero, mul_one]
      rfl) rfl
  exact congrArg some ((congrArg₂ (fun D B => slideGraph D _ (CobObj.time B) _) hD hend).trans
    (congrArg (slideGraph _ _ _) hlong.symm))

include hN in
/-- At the end the homotopy on the first base is the identity. -/
theorem sourcePrism_one :
    reindex (a := fst K Δ[1] ≫ a) SSet.ι₁ (by simp) ((T.forget hZ).app (op ⦋0⦌)) ≫
        (sourcePrism h hR).map hZ hN hT ≫
        reindex (fst K Δ[1]) rfl ((T.forget hZ).app (op ⦋0⦌)) = 𝟙 _ := by
  refine hom_ext_stage hZ N fun j L z => Subtype.ext ?_
  let z₀ : ((T.fibreSequence hZ (op ⦋0⦌) (fst K Δ[1] ≫ a)).obj (N + j)).obj L :=
    ⟨(z.1.1, SSet.ι₁.app L z.1.2), z.2⟩
  refine (prismEnd_apply hZ (sourcePrism h hR) hN hT _ (fun _ _ => rfl) j z z₀ rfl).trans ?_
  refine Prod.ext (congrArg (((T.toTotal hZ (N + j)).app (op ⦋0⦌)).app L) (Subtype.ext ?_)) rfl
  refine slideChain_zero ((sourcePrism h hR).canSlide hZ hN j z₀) (fun s => ?_)
    (chainObj_zero_stage hZ z).symm
  change _ * homotopyWeight _ s = 0
  rw [homotopyWeight_one, mul_zero]

include hN in
/-- At the beginning the homotopy on the second base is the composite of the slide and the straight
cylinders. -/
theorem targetPrism_zero :
    reindex (a := fst K Δ[1] ≫ a') SSet.ι₀ (by simp) ((T.forget hZ).app (op ⦋0⦌)) ≫
        (targetPrism h hR).map hZ hN hT ≫
        reindex (fst K Δ[1]) rfl ((T.forget hZ).app (op ⦋0⦌)) =
      (upFamily h hR).map hZ hN hT ≫ straightMap hZ h := by
  refine hom_ext_stage hZ N fun j L z => Subtype.ext ?_
  let z₀ : ((T.fibreSequence hZ (op ⦋0⦌) (fst K Δ[1] ≫ a')).obj (N + j)).obj L :=
    ⟨(z.1.1, SSet.ι₀.app L z.1.2), z.2⟩
  let u := ((upFamily h hR).onStage hZ hN j).app L z
  obtain ⟨y, hy, hy₁, hy₂, -, hP⟩ := exists_straight_filling hZ h u
  refine (prismEnd_apply hZ (targetPrism h hR) hN hT _ (fun _ _ => rfl) j z z₀ rfl).trans
    (Eq.trans ?_ ((congrArg (fun w => ((straightMap hZ h).app L w).1)
      (map_stage_apply hZ (upFamily h hR) hN hT j z) :).trans hP).symm)
  refine Prod.ext (congrArg (((T.toTotal hZ (N + j)).app (op ⦋0⦌)).app L) (Subtype.ext ?_)) rfl
  refine chain_ext (F := F) (E := E) (d := d)
    (congrArg (fun x : BoundedChain F E d 1 L.unop.len => chainObj x 0) hy₁.symm :)
    (congrArg (fun x : BoundedChain F E d 1 L.unop.len => chainObj x 1) hy₂.symm :) ?_
  have hc := (upFamily h hR).canSlide hZ hN j z
  obtain ⟨W, hW, -⟩ := exists_bordism hc.time_lt
  have hD : prismData h L (SSet.ι₀.app L z.1.2) = upData h L z.1.2 :=
    SlideData.ext' rfl (funext fun s => by
      change _ * homotopyWeight _ s = _
      rw [homotopyWeight_zero, mul_one]
      rfl) rfl
  have h'' : (upData h L z.1.2).Applies W (objAt a' z.1.2).time :=
    hD ▸ ((targetPrism h hR).canSlide hZ hN j z₀).applies W
  refine (chainGraph_slideChain ((targetPrism h hR).canSlide hZ hN j z₀)).trans
    (Eq.trans ?_ (chainGraph_long _ rfl rfl rfl).symm)
  refine Eq.trans ?_ (congrArg₂ (Option.merge _)
    ((congrArg chainGraph hy₁).trans (chainGraph_straightEdge h z.1.2))
    ((congrArg chainGraph hy₂).trans ((chainGraph_slideChain hc).trans
      (congrArg (fun f => some (slideGraph _ _ _ (longGraph f))) hW)))).symm
  have hcyl : (chainObj (z.1.1.1 : BoundedChain F E d 1 L.unop.len) 0).cylinder =
      (objAt a z.1.2).cylinder := by
    rw [chainObj_zero_stage hZ z]
    exact h.cylinder_eq L z.1.2
  refine ((congrArg (fun f => some (slideGraph _ _ _ (longGraph f))) hW).trans
    (congrArg (fun D => some (slideGraph D _ _ _)) hD)).trans ?_
  rw [← hcyl]
  exact congrArg some (congrArg Bordism.graph
    (SlideData.straight_comp_bordism (hc.applies W) h'' (h.time_lt L z.1.2)) :).symm

include hN in
/-- At the end the homotopy on the second base is the identity. -/
theorem targetPrism_one :
    reindex (a := fst K Δ[1] ≫ a') SSet.ι₁ (by simp) ((T.forget hZ).app (op ⦋0⦌)) ≫
        (targetPrism h hR).map hZ hN hT ≫
        reindex (fst K Δ[1]) rfl ((T.forget hZ).app (op ⦋0⦌)) = 𝟙 _ := by
  refine hom_ext_stage hZ N fun j L z => Subtype.ext ?_
  let z₀ : ((T.fibreSequence hZ (op ⦋0⦌) (fst K Δ[1] ≫ a')).obj (N + j)).obj L :=
    ⟨(z.1.1, SSet.ι₁.app L z.1.2), z.2⟩
  refine (prismEnd_apply hZ (targetPrism h hR) hN hT _ (fun _ _ => rfl) j z z₀ rfl).trans ?_
  refine Prod.ext (congrArg (((T.toTotal hZ (N + j)).app (op ⦋0⦌)).app L) (Subtype.ext ?_)) rfl
  refine slideChain_zero ((targetPrism h hR).canSlide hZ hN j z₀) (fun s => ?_)
    (chainObj_zero_stage hZ z).symm
  change _ * homotopyWeight _ s = 0
  rw [homotopyWeight_one, mul_zero]

include h hR hN hT in
/-- **Straight cylinders act by isomorphisms in homology.** -/
theorem isHomologyIso_straight (k : Type) [CommRing k] :
    IsHomologyIso k (straightMap (T := T) hZ h) :=
  IsHomologyIso.of_homotopyInverse ((upFamily h hR).map hZ hN hT)
    (prismHomotopy a a ((sourcePrism h hR).map hZ hN hT) (sourcePrism_zero hZ h hR hN hT)
      (sourcePrism_one hZ h hR hN hT))
    (prismHomotopy a' a' ((targetPrism h hR).map hZ hN hT) (targetPrism_zero hZ h hR hN hT)
      (targetPrism_one hZ h hR hN hT))

end StableMappingClass.Trace
