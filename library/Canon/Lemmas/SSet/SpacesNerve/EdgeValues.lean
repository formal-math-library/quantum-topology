import Canon.Lemmas.SSet.SpacesNerve.Components

/-!
# Values of edges of the coherent nerve of simplicial sets

An edge of the coherent nerve of simplicial sets has two simplicial sets and a map between
them as its value; on connected components the three faces of a 2-simplex compose.

## Main definitions and results

* `NerveComponents.edgeValue`: the value of an edge.
* `NerveComponents.image_map_app`: on components, the value of a simplicial functor on any
  chain of paths is that of the path without intermediate vertex.
* `NerveComponents.image_eq_of_triangle`: the faces of a 2-simplex compose on components.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve

noncomputable section

namespace NerveComponents

/-- The value of an edge: its ends and the vertex of the mapping object between them. -/
def edgeValue (ε : (SimplicialNerve SSet.{u}) _⦋1⦌) :
    Σ A B : SSet.{u}, (sHom A B).obj (op ⦋0⦌) :=
  ⟨ε.obj ⟨⟨0⟩⟩, ε.obj ⟨⟨1⟩⟩,
    (ε.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
      (Chains.edge (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (ULift.up_le.2 (Fin.zero_le _)) (op ⦋0⦌))⟩

/-- The value of the edge from `i` to `j` of a simplex. -/
theorem edgeValue_map {n : ℕ} (σ : (SimplicialNerve SSet.{u}) _⦋n⦌) (θ : ⦋1⦌ ⟶ ⦋n⦌)
    (i j : ULift.{u} (Fin (n + 1))) (hij : i ≤ j) (hi : θ.toOrderHom 0 = i.down)
    (hj : θ.toOrderHom 1 = j.down) :
    edgeValue ((SimplicialNerve SSet.{u}).map θ.op σ) =
      ⟨σ.obj ⟨i⟩, σ.obj ⟨j⟩, (σ.map ⟨i⟩ ⟨j⟩).app _ (Chains.edge i j hij _)⟩ := by
  refine map_app_sigma_congr σ (Chains.edge i j hij (op ⦋0⦌))
    (Chains.push θ.toOrderHom.uliftMap
      (Chains.edge (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (ULift.up_le.2 (Fin.zero_le _)) (op ⦋0⦌)))
    (ULift.ext _ _ hi) (ULift.ext _ _ hj) fun k => ?_
  rw [Chains.push_obj, Chains.edge_obj, Chains.edge_obj, Set.image_pair]
  exact congrArg₂ (fun a b => ({a, b} : Set _)) (ULift.ext _ _ hi) (ULift.ext _ _ hj)

/-- On components, the value of a simplicial functor on a chain of paths is its value on the
path without intermediate vertex. -/
theorem image_map_app {J : Type u} [LinearOrder J]
    (σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) SSet.{u}) (a b : J) (hab : a ≤ b)
    {d : SimplexCategoryᵒᵖ} (v : (Chains a b).obj d) (x : (σ.obj ⟨a⟩) _⦋0⦌) :
    image ((σ.map ⟨a⟩ ⟨b⟩).app d v) x =
      image ((σ.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) (Chains.edge a b hab _)) x := by
  let θ : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  let v₀ : (Chains a b).obj (op ⦋0⦌) := (Chains a b).map θ v
  have h0 : image ((σ.map ⟨a⟩ ⟨b⟩).app d v) x = image ((σ.map ⟨a⟩ ⟨b⟩).app _ v₀) x := by
    rw [show (σ.map ⟨a⟩ ⟨b⟩).app _ v₀ = _ from NatTrans.naturality_apply (σ.map ⟨a⟩ ⟨b⟩) θ v,
      image_map]
  let e : (Chains a b).obj (op ⦋1⦌) := ComposableArrows.mk₁ (edgePathHom (v₀.obj 0))
  have e1 : (Chains a b).map (SimplexCategory.δ 1).op e = Chains.edge a b hab _ :=
    Chains.ext fun i => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      rfl
  have e0 : (Chains a b).map (SimplexCategory.δ 0).op e = v₀ :=
    Chains.ext fun i => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      rfl
  rw [h0, ← e0, NatTrans.naturality_apply, ← e1, NatTrans.naturality_apply, image_map, image_map]

/-- A relation on components between three vertices of mapping objects only depends on them
with their ends. -/
theorem image_sComp_congr {A' B' D' A B D : SSet.{u}} {f' : (sHom A' B').obj (op ⦋0⦌)}
    {g' : (sHom B' D').obj (op ⦋0⦌)} {h' : (sHom A' D').obj (op ⦋0⦌)}
    {f : (sHom A B).obj (op ⦋0⦌)} {g : (sHom B D).obj (op ⦋0⦌)}
    {h : (sHom A D).obj (op ⦋0⦌)} (key : ∀ x, image h' x = image (sComp f' g') x)
    (hf : (⟨A', B', f'⟩ : Σ A B : SSet.{u}, (sHom A B).obj (op ⦋0⦌)) = ⟨A, B, f⟩)
    (hg : (⟨B', D', g'⟩ : Σ A B : SSet.{u}, (sHom A B).obj (op ⦋0⦌)) = ⟨B, D, g⟩)
    (hh : (⟨A', D', h'⟩ : Σ A B : SSet.{u}, (sHom A B).obj (op ⦋0⦌)) = ⟨A, D, h⟩)
    (x : A _⦋0⦌) : image h x = image (sComp f g) x := by
  obtain rfl : A' = A := congrArg Sigma.fst hf
  obtain rfl : B' = B := congrArg Sigma.fst hg
  obtain rfl : D' = D := congrArg (fun s => s.2.1) hh
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hf hg hh
  subst hf hg hh
  exact key x

/-- The faces of a 2-simplex compose on components. -/
theorem image_eq_of_triangle (S : (SimplicialNerve SSet.{u}) _⦋2⦌) {A B D : SSet.{u}}
    {f : (sHom A B).obj (op ⦋0⦌)} {g : (sHom B D).obj (op ⦋0⦌)} {h : (sHom A D).obj (op ⦋0⦌)}
    (hf : edgeValue ((SimplicialNerve SSet.{u}).δ 2 S) = ⟨A, B, f⟩)
    (hg : edgeValue ((SimplicialNerve SSet.{u}).δ 0 S) = ⟨B, D, g⟩)
    (hh : edgeValue ((SimplicialNerve SSet.{u}).δ 1 S) = ⟨A, D, h⟩) (x : A _⦋0⦌) :
    image h x = image (sComp f g) x := by
  let i : Fin 3 → ULift.{u} (Fin 3) := ULift.up
  have h01 : i 0 ≤ i 1 := ULift.up_le.2 (by decide)
  have h12 : i 1 ≤ i 2 := ULift.up_le.2 (by decide)
  have f' := (edgeValue_map S (SimplexCategory.δ 2) (i 0) (i 1) h01 rfl rfl).symm.trans hf
  have g' := (edgeValue_map S (SimplexCategory.δ 0) (i 1) (i 2) h12 rfl rfl).symm.trans hg
  have h' := (edgeValue_map S (SimplexCategory.δ 1) (i 0) (i 2) (h01.trans h12) rfl rfl).symm.trans
    hh
  have key : ∀ x' : (S.obj ⟨i 0⟩) _⦋0⦌,
      image ((S.map ⟨i 0⟩ ⟨i 2⟩).app (op ⦋0⦌) (Chains.edge (i 0) (i 2) (h01.trans h12) _)) x' =
        image (sComp ((S.map ⟨i 0⟩ ⟨i 1⟩).app (op ⦋0⦌) (Chains.edge (i 0) (i 1) h01 _))
          ((S.map ⟨i 1⟩ ⟨i 2⟩).app (op ⦋0⦌) (Chains.edge (i 1) (i 2) h12 _))) x' := fun x' => by
    exact (image_map_app S (i 0) (i 2) (h01.trans h12)
      (Chains.comp (Chains.edge (i 0) (i 1) h01 _) (Chains.edge (i 1) (i 2) h12 _)) x').symm.trans
      (congrArg (fun w => image w x') (map_app_comp S _ _))
  exact image_sComp_congr key f' g' h' x

end NerveComponents

end
