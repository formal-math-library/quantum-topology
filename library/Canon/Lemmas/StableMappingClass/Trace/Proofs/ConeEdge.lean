import Canon.Lemmas.StableMappingClass.Trace.Proofs.Straight

/-!
# Edges traced along cones

Over a base that maps to a simplex the traces of one family of objects along cones with natural
weights form a family of edges. Spliced weights give composites of the precompositions; a constant
weight one or a constant simplicial map gives straight cylinders.

## Main definitions

* `StableMappingClass.Trace.ConeFamily`, `StableMappingClass.Trace.ConeFamily.edge`.
* `StableMappingClass.Trace.familyOf`: the base given by a bounded family over a simplex.

## Main results

* `StableMappingClass.Trace.precompose_comp_of_graph`,
  `StableMappingClass.Trace.isHomologyIso_of_straightGraph`.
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
  [TopologicalSpace (TotalSpace F E)] {d l m k n : ℕ}

/-- Pullback of manifolds is functorial. -/
theorem cylinder_pullback_pullback (A : CobObj F E d l) (f : Fin (m + 1) → Fin (l + 1))
    (g : Fin (k + 1) → Fin (m + 1)) :
    ((A.pullback f).pullback g).cylinder = (A.pullback (f ∘ g)).cylinder := by
  ext z
  exact (Iff.of_eq (congrArg (· ∈ A.cylinder) (GraphInf.map_comp g f z))).symm

/-- The simplicial map of a simplex of a simplex. -/
abbrev simplexMap {L : SimplexCategoryᵒᵖ} (t : (Δ[n] : SSet.{0}).obj L) :
    Fin (L.unop.len + 1) → Fin (n + 1) :=
  (SSet.stdSimplex.objEquiv t).toOrderHom

/-- The base over a simplex given by a bounded family of objects. -/
def familyOf (B : BoundedObj F E d n) : Δ[n] ⟶ (boundedNerve F E d).obj (op ⦋0⦌) :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₀ B : ((boundedNerve F E d).obj (op ⦋0⦌)).obj (op ⦋n⦌))

/-- The objects of the base of a family are its pullbacks. -/
theorem objAt_familyOf (B : BoundedObj F E d n) {L : SimplexCategoryᵒᵖ}
    (t : (Δ[n] : SSet.{0}).obj L) :
    objAt (familyOf B) t = B.obj.obj.pullback (simplexMap t) := by
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
  have h := SSet.yonedaEquiv_symm_app_objEquiv_symm (X := (boundedNerve F E d).obj (op ⦋0⦌))
    (ComposableArrows.mk₀ B : ((boundedNerve F E d).obj (op ⦋0⦌)).obj (op ⦋n⦌)) g
  refine (congrArg (fun x : BoundedChain F E d 0 L.unop.len => chainObj x 0) h).trans ?_
  rw [simplexMap, Equiv.apply_symm_apply]
  rfl

/-- Every base over a simplex is that of a family. -/
theorem exists_familyOf_eq (σ : Δ[n] ⟶ (boundedNerve F E d).obj (op ⦋0⦌)) :
    ∃ B : BoundedObj F E d n, familyOf B = σ := by
  refine ⟨(SSet.yonedaEquiv σ : BoundedChain F E d 0 n).obj 0, ?_⟩
  refine SSet.yonedaEquiv.injective ?_
  exact (Equiv.apply_symm_apply _ _).trans (ComposableArrows.ext₀ rfl)

variable {K : SSet.{0}} {a a' : K ⟶ (boundedNerve F E d).obj (op ⦋0⦌)}

/-- The data of traces of one family along cones over a base: the map to the simplex of the
family, the ends, and natural weights pinned at their times. -/
structure ConeFamily (A : CobObj F E d n) (v : Fin (n + 1)) (p : K ⟶ Δ[n])
    (a a' : K ⟶ (boundedNerve F E d).obj (op ⦋0⦌)) where
  /-- The weights. -/
  weight : ∀ L, K.obj L → ℝ → (Fin (L.unop.len + 1) → ℝ) → ℝ
  /-- The weights are smooth. -/
  contDiff_weight : ∀ L κ, ContDiff ℝ ∞ fun q : ℝ × (Fin (L.unop.len + 1) → ℝ) =>
    weight L κ q.1 q.2
  /-- The weights are natural. -/
  weight_map : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (κ : K.obj L) u
    (s : ExtSimplex L'.unop.len),
    weight L κ u (ExtSimplex.map f.unop.toOrderHom s).1 = weight L' (K.map f κ) u s.1
  /-- The simplicial map at the beginning. -/
  startMap : ∀ L, K.obj L → Fin (L.unop.len + 1) → Fin (n + 1)
  /-- The simplicial map at the end. -/
  stopMap : ∀ L, K.obj L → Fin (L.unop.len + 1) → Fin (n + 1)
  /-- The manifolds at the beginning. -/
  cylinder_start : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L),
    (A.pullback (startMap L κ)).cylinder = (objAt a' κ).cylinder
  /-- The manifolds at the end. -/
  cylinder_stop : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L),
    (A.pullback (stopMap L κ)).cylinder = (objAt a κ).cylinder
  /-- The end is later. -/
  time_lt : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L) s, (objAt a' κ).time s < (objAt a κ).time s
  /-- The path is pinned at the beginning. -/
  pinnedBelow : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L),
    IsPinnedBelow (conePath v (simplexMap (p.app L κ)) (weight L κ)) (startMap L κ)
      (objAt a' κ).time
  /-- The path is pinned at the end. -/
  pinnedAbove : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L),
    IsPinnedAbove (conePath v (simplexMap (p.app L κ)) (weight L κ)) (stopMap L κ)
      (objAt a κ).time

namespace ConeFamily

variable {A : CobObj F E d n} {v : Fin (n + 1)} {p : K ⟶ Δ[n]} (D : ConeFamily A v p a a')

/-- The trace at a simplex. -/
def bordism (L : SimplexCategoryᵒᵖ) (κ : K.obj L) : Bordism (objAt a' κ) (objAt a κ) :=
  coneBordism A v (simplexMap (p.app L κ)) (D.contDiff_weight L κ) (D.cylinder_start L κ)
    (D.cylinder_stop L κ) (D.time_lt L κ) (D.pinnedBelow L κ) (D.pinnedAbove L κ)

/-- The traces are natural. -/
theorem bordism_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (κ : K.obj L) :
    (D.bordism L' (K.map f κ)).graph =
      GraphInf.map f.unop.toOrderHom ⁻¹' (D.bordism L κ).graph := by
  have hp : simplexMap (p.app L' (K.map f κ)) = simplexMap (p.app L κ) ∘ f.unop.toOrderHom := by
    rw [NatTrans.naturality_apply p f κ]
    rfl
  have e₀ : objAt a' (K.map f κ) = (objAt a' κ).pullback f.unop.toOrderHom :=
    congrArg (fun x : BoundedChain F E d 0 L'.unop.len => chainObj x 0)
      (NatTrans.naturality_apply a' f κ)
  have e₁ : objAt a (K.map f κ) = (objAt a κ).pullback f.unop.toOrderHom :=
    congrArg (fun x : BoundedChain F E d 0 L'.unop.len => chainObj x 0)
      (NatTrans.naturality_apply a f κ)
  have h₀ := D.pinnedBelow L' (K.map f κ)
  have h₁ := D.pinnedAbove L' (K.map f κ)
  rw [hp, e₀] at h₀
  rw [hp, e₁] at h₁
  refine Eq.trans ?_ (congrArg Bordism.graph (coneBordism_pullback (D.cylinder_start L κ)
    (D.cylinder_stop L κ) (D.time_lt L κ) (D.pinnedBelow L κ) (D.pinnedAbove L κ)
    (hw := D.contDiff_weight L κ) f.unop.toOrderHom
    (hw' := D.contDiff_weight L' (K.map f κ)) (D.weight_map f κ)
    ((D.cylinder_start L' (K.map f κ)).trans (congrArg CobObj.cylinder e₀))
    ((D.cylinder_stop L' (K.map f κ)).trans (congrArg CobObj.cylinder e₁)) h₀ h₁)).symm
  ext z
  simp only [bordism, coneBordism, mem_inter_iff, e₀, e₁]
  refine and_congr_left' (mem_traceGraph_congr _ _ A rfl rfl rfl rfl ?_ ?_) <;> rw [hp]

/-- The traces as a family of edges. -/
def edge : K ⟶ (boundedNerve F E d).obj (op ⦋1⦌) :=
  edgeOfFamily a' a D.bordism
    (fun L κ => isPositiveBordism_coneBordism (D.cylinder_start L κ) (D.cylinder_stop L κ)
      (D.time_lt L κ) (D.pinnedBelow L κ) (D.pinnedAbove L κ)) D.bordism_map

/-- The traces end at the first base. -/
theorem edge_tgt : D.edge ≫ (boundedNerve F E d).map (SimplexCategory.δ 0).op = a := by
  refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun κ => ?_)
  exact ComposableArrows.ext₀ rfl

/-- The traces begin at the second base. -/
theorem edge_src : D.edge ≫ (boundedNerve F E d).map (SimplexCategory.δ 1).op = a' := by
  refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun κ => ?_)
  exact ComposableArrows.ext₀ rfl

variable {A' : CobObj F E d n} {v' : Fin (n + 1)} {p' : K ⟶ Δ[n]}

/-- Where the path stands still at a simplicial map the trace is straight. -/
theorem graph_bordism_eq {L : SimplexCategoryᵒᵖ} (κ : K.obj L)
    {f : Fin (L.unop.len + 1) → Fin (n + 1)}
    (hf : ∀ u (s : ExtSimplex L.unop.len),
      conePath v (simplexMap (p.app L κ)) (D.weight L κ) u s.1 = ExtSimplex.pushforward f s.1)
    (hcyl : (A.pullback f).cylinder = (objAt a κ).cylinder) :
    (D.bordism L κ).graph = (objAt a κ).cylinder ∩
      {z | (objAt a' κ).time (graphParam z) ≤ graphTime z ∧
        graphTime z ≤ (objAt a κ).time (graphParam z)} := by
  ext z
  refine and_congr_left' ?_
  rw [mem_traceGraph_iff_pullback (isPath_conePath v _ (D.contDiff_weight L κ)) A f
    (Filter.Eventually.of_forall fun u => hf u _), hcyl]

end ConeFamily

variable {T : Tower (boundedNerve F E d)} (hZ : HasExtensions (boundedNerve F E d))
  {a'' : K ⟶ (boundedNerve F E d).obj (op ⦋0⦌)}

include hZ in
/-- Edges whose graphs add up compose. -/
theorem precompose_comp_of_graph (η η' η'' : K ⟶ (boundedNerve F E d).obj (op ⦋1⦌))
    (h₀ : η ≫ (boundedNerve F E d).map (SimplexCategory.δ 0).op = a)
    (h₁ : η ≫ (boundedNerve F E d).map (SimplexCategory.δ 1).op = a')
    (k₀ : η' ≫ (boundedNerve F E d).map (SimplexCategory.δ 0).op = a')
    (k₁ : η' ≫ (boundedNerve F E d).map (SimplexCategory.δ 1).op = a'')
    (n₀ : η'' ≫ (boundedNerve F E d).map (SimplexCategory.δ 0).op = a)
    (n₁ : η'' ≫ (boundedNerve F E d).map (SimplexCategory.δ 1).op = a'')
    (hg : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L),
      chainGraph (η''.app L κ : BoundedChain F E d 1 L.unop.len) = Option.merge (· ∪ ·)
        (chainGraph (η'.app L κ : BoundedChain F E d 1 L.unop.len))
        (chainGraph (η.app L κ : BoundedChain F E d 1 L.unop.len))) :
    precompose (T.liftsUniquely_forget hZ) η h₀ h₁ ≫
        precompose (T.liftsUniquely_forget hZ) η' k₀ k₁ =
      precompose (T.liftsUniquely_forget hZ) η'' n₀ n₁ := by
  have hlast : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L),
      act (boundedNerve F E d) (SimplexCategory.δ 1) (η.app L κ) =
        act (boundedNerve F E d) (lastVertex 1) (η'.app L κ) := fun L κ => by
    rw [← δ_zero_eq_lastVertex]
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ L) κ).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app k₀ L) κ).symm :)
  let ζ : K ⟶ (boundedNerve F E d).obj (op ⦋2⦌) :=
    { app := fun L => ↾fun κ => (hZ 1 L (η'.app L κ) (η.app L κ) (hlast L κ)).choose
      naturality := fun L L' f => by
        refine ConcreteCategory.hom_ext _ _ fun κ => ?_
        obtain ⟨y₁, y₂⟩ := (hZ 1 L (η'.app L κ) (η.app L κ) (hlast L κ)).choose_spec.1
        refine ((hZ 1 L' (η'.app L' (K.map f κ)) (η.app L' (K.map f κ))
          (hlast L' (K.map f κ))).choose_spec.2 _ ⟨?_, ?_⟩).symm
        · refine Eq.trans ?_ (NatTrans.naturality_apply η' f κ).symm
          rw [← y₁]
          exact (map_act _ _ _ _).symm
        · refine Eq.trans ?_ (NatTrans.naturality_apply η f κ).symm
          rw [← y₂]
          exact (map_act _ _ _ _).symm }
  have hζ : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L),
      act (boundedNerve F E d) (front 1) (ζ.app L κ) = η'.app L κ ∧
        act (boundedNerve F E d) (lastEdge 1) (ζ.app L κ) = η.app L κ := fun L κ =>
    (hZ 1 L (η'.app L κ) (η.app L κ) (hlast L κ)).choose_spec.1
  refine precompose_comp (T.liftsUniquely_forget hZ) η h₀ h₁ ζ ?_ ?_ ?_ k₀ k₁ n₀ n₁ <;>
    refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun κ => ?_)
  · exact ((congrArg (act (boundedNerve F E d) · (ζ.app L κ)) lastEdge_one).symm.trans
      (hζ L κ).2 :)
  · exact ((hζ L κ).1 :)
  · refine chain_ext (F := F) (E := E) (d := d) (l := L.unop.len) ?_ ?_ ?_
    · refine Eq.trans ?_ (congrArg (fun x : BoundedChain F E d 0 L.unop.len => chainObj x 0)
        ((ConcreteCategory.congr_hom (NatTrans.congr_app k₁ L) κ).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app n₁ L) κ).symm) :)
      exact (congrArg (fun x : BoundedChain F E d 1 L.unop.len => chainObj x 0) (hζ L κ).1 :)
    · refine Eq.trans ?_ (congrArg (fun x : BoundedChain F E d 0 L.unop.len => chainObj x 0)
        ((ConcreteCategory.congr_hom (NatTrans.congr_app h₀ L) κ).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app n₀ L) κ).symm) :)
      exact (congrArg (fun x : BoundedChain F E d 1 L.unop.len => chainObj x 1) (hζ L κ).2 :)
    · refine (chainGraph_long _ rfl rfl rfl).trans (Eq.trans ?_ (hg L κ).symm)
      exact congrArg₂ (Option.merge (· ∪ ·)) (congrArg chainGraph (hζ L κ).1)
        (congrArg chainGraph
          ((congrArg (act (boundedNerve F E d) · (ζ.app L κ)) lastEdge_one).symm.trans
            (hζ L κ).2))

include hZ in
/-- A family of edges with the graphs of straight cylinders acts by an isomorphism in homology. -/
theorem isHomologyIso_of_straightGraph (η : K ⟶ (boundedNerve F E d).obj (op ⦋1⦌))
    (h₀ : η ≫ (boundedNerve F E d).map (SimplexCategory.δ 0).op = a)
    (h₁ : η ≫ (boundedNerve F E d).map (SimplexCategory.δ 1).op = a')
    (h : IsStraightPair a a') {R : ℝ}
    (hR : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L) s, (objAt a κ).time s < R)
    (hT : IsIncreasing T) (hT' : IsDiverging T) (k : Type) [CommRing k]
    (hg : ∀ (L : SimplexCategoryᵒᵖ) (κ : K.obj L),
      chainGraph (η.app L κ : BoundedChain F E d 1 L.unop.len) =
        some ((objAt a κ).cylinder ∩ {z | (objAt a' κ).time (graphParam z) ≤ graphTime z ∧
          graphTime z ≤ (objAt a κ).time (graphParam z)})) :
    IsHomologyIso k (precompose (T.liftsUniquely_forget hZ) η h₀ h₁) := by
  obtain ⟨N, hN⟩ := hT' (R + 1)
  have e : η = straightEdge h := by
    refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun κ => ?_)
    refine chain_ext (F := F) (E := E) (d := d) (l := L.unop.len) ?_ ?_
      ((hg L κ).trans (chainGraph_straightEdge h κ).symm)
    · exact (congrArg (fun x : BoundedChain F E d 0 L.unop.len => chainObj x 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ L) κ) :)
    · exact (congrArg (fun x : BoundedChain F E d 0 L.unop.len => chainObj x 0)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ L) κ) :)
  subst e
  exact isHomologyIso_straight hZ h hR hN hT k

end StableMappingClass.Trace
