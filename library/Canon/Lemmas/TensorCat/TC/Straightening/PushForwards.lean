import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.TensorCat.TC.Straightening.PushData

/-!
# Push-forwards in a bisimplicial set over another one

Let `W` be a bisimplicial set over `Z`.  If simplices of `Z` with a lift of their first vertex have
a lift to `W`, unique up to contractible choice, then the homotopy categories of the fibres of `W`
over the vertices of `Z` have push-forwards along the edges of `Z`.

## Main definitions

* `TensorCat.HasPushForwards π`: simplices are lifted along `π : W ⟶ Z`.
* `TensorCat.HasPushForwards.pushData`: the push-forwards in the fibres.
-/

universe u

noncomputable section

open CategoryTheory Simplicial SSet Opposite Truncated.HomotopyCategory InfinityCat

namespace TensorCat

variable {Z W : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

/-- The map from the simplices of length `n` to their vertices at a place. -/
abbrev vertexMap (Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (n : ℕ) (i : Fin (n + 1)) :
    Z.obj (op ⦋n⦌) ⟶ Z.obj (op ⦋0⦌) :=
  Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op

/-- Two operators in the first direction act as their composite. -/
theorem app_app_of_eq {a b c : SimplexCategory} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
    (e : f ≫ g = h) {l : SimplexCategoryᵒᵖ} (s : (Z.obj (op c)).obj l) :
    (Z.map f.op).app l ((Z.map g.op).app l s) = (Z.map h.op).app l s := by
  rw [← e, op_comp, Functor.map_comp, NatTrans.comp_app]
  rfl

/-- Maps of bisimplicial sets commute with the operators in the first direction. -/
theorem app_map_app (π : W ⟶ Z) {a b : SimplexCategory} (f : a ⟶ b) {l : SimplexCategoryᵒᵖ}
    (v : (W.obj (op b)).obj l) : (π.app _).app l ((W.map f.op).app l v) =
      (Z.map f.op).app l ((π.app _).app l v) :=
  congrArg (fun t => t.app l v) (π.naturality f.op)

/-- In the bisimplicial set `W` over `Z` there are push-forwards: the vertices of `Z` are discrete
in the second direction, those of `W` form a quasicategory, and simplices of `W` of any length in
the first direction are determined by their first vertices and their images in `Z`, up to
contractible choice. -/
structure HasPushForwards (π : W ⟶ Z) : Prop where
  /-- The vertices of `W` form a quasicategory. -/
  quasicategory : Quasicategory (W.obj (op ⦋0⦌))
  /-- The vertices of `Z` are discrete in the second direction. -/
  hasDiscreteObjects : HasDiscreteObjects Z
  /-- Simplices of `W` are determined by their first vertices and their images in `Z`. -/
  exists_lift (n k : ℕ) (b : (∂Δ[k] : SSet.{u}) ⟶ W.obj (op ⦋n⦌)) (v : Δ[k] ⟶ W.obj (op ⦋0⦌))
    (z : Δ[k] ⟶ Z.obj (op ⦋n⦌)) (_ : b ≫ vertexMap W n 0 = ∂Δ[k].ι ≫ v)
    (_ : b ≫ π.app _ = ∂Δ[k].ι ≫ z) (_ : v ≫ π.app _ = z ≫ vertexMap Z n 0) :
    ∃ w : Δ[k] ⟶ W.obj (op ⦋n⦌), ∂Δ[k].ι ≫ w = b ∧ w ≫ vertexMap W n 0 = v ∧ w ≫ π.app _ = z

namespace HasPushForwards

variable {π : W ⟶ Z} (hπ : HasPushForwards π) {n : ℕ}
include hπ

/-- Vertices are lifted. -/
theorem exists_vertex (v : (W.obj (op ⦋0⦌)) _⦋0⦌) (z : (Z.obj (op ⦋n⦌)) _⦋0⦌)
    (h : (π.app _).app _ v = (vertexMap Z n 0).app _ z) :
    ∃ w : (W.obj (op ⦋n⦌)) _⦋0⦌, (vertexMap W n 0).app _ w = v ∧ (π.app _).app _ w = z := by
  obtain ⟨w, -, h₁, h₂⟩ := hπ.exists_lift n 0
    (∂Δ[0].ι ≫ SSet.yonedaEquiv.symm ((W.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).app _ v))
    (SSet.yonedaEquiv.symm v) (SSet.yonedaEquiv.symm z) boundary.hom_ext₀ boundary.hom_ext₀
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h])
  refine ⟨SSet.yonedaEquiv w, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, h₁, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]

/-- Simplices with given faces are lifted. -/
theorem exists_simplex {k : ℕ} (b : (∂Δ[k + 1] : SSet.{u}) ⟶ W.obj (op ⦋n⦌))
    (v : (W.obj (op ⦋0⦌)) _⦋k + 1⦌) (z : (Z.obj (op ⦋n⦌)) _⦋k + 1⦌)
    (hv : ∀ i, (vertexMap W n 0).app _ (SSet.yonedaEquiv (boundary.ι i ≫ b)) =
      (W.obj (op ⦋0⦌)).δ i v)
    (hz : ∀ i, (π.app _).app _ (SSet.yonedaEquiv (boundary.ι i ≫ b)) = (Z.obj (op ⦋n⦌)).δ i z) :
    ∃ w : (W.obj (op ⦋n⦌)) _⦋k + 1⦌,
      (∀ i, (W.obj (op ⦋n⦌)).δ i w = SSet.yonedaEquiv (boundary.ι i ≫ b)) ∧
        (vertexMap W n 0).app _ w = v ∧ (π.app _).app _ w = z := by
  obtain ⟨w, h₀, h₁, h₂⟩ := hπ.exists_lift n (k + 1) b (SSet.yonedaEquiv.symm v)
    (SSet.yonedaEquiv.symm z)
    ((boundary_ι_comp_eq_iff _ _).2 fun i => by
      rw [Equiv.apply_symm_apply, ← hv, ← SSet.yonedaEquiv_comp, Category.assoc]).symm
    ((boundary_ι_comp_eq_iff _ _).2 fun i => by
      rw [Equiv.apply_symm_apply, ← hz, ← SSet.yonedaEquiv_comp, Category.assoc]).symm
    (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      refine congrArg SSet.yonedaEquiv.symm (hπ.hasDiscreteObjects.eq_of_δ_eq ?_)
      rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, ← hv, ← hz]
      exact app_map_app π _ _)
  refine ⟨SSet.yonedaEquiv w, (boundary_ι_comp_eq_iff _ _).1 h₀, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, h₁, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]

/-- Edges are lifted. -/
theorem exists_edge {w w' : (W.obj (op ⦋n⦌)) _⦋0⦌}
    (e : Edge ((vertexMap W n 0).app _ w) ((vertexMap W n 0).app _ w'))
    (f : Edge ((π.app _).app _ w) ((π.app _).app _ w')) :
    ∃ g : Edge w w', g.map (vertexMap W n 0) = e ∧ g.map (π.app _) = f := by
  obtain ⟨b, hb⟩ := boundary.exists_desc₁ ![SSet.yonedaEquiv.symm w', SSet.yonedaEquiv.symm w]
  obtain ⟨g, h₀, h₁, h₂⟩ := hπ.exists_simplex b e.edge f.edge
    (fun i => by
      rw [hb]
      fin_cases i
      · exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans e.tgt_eq.symm
      · exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans e.src_eq.symm)
    (fun i => by
      rw [hb]
      fin_cases i
      · exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans f.tgt_eq.symm
      · exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans f.src_eq.symm)
  exact ⟨.mk g ((h₀ 1).trans ((congrArg _ (hb 1)).trans (Equiv.apply_symm_apply _ _)))
    ((h₀ 0).trans ((congrArg _ (hb 0)).trans (Equiv.apply_symm_apply _ _))), Edge.ext h₁,
      Edge.ext h₂⟩

/-- Triangles are lifted. -/
theorem nonempty_compStruct {w w' w'' : (W.obj (op ⦋n⦌)) _⦋0⦌} {a : Edge w w'} {b : Edge w' w''}
    {c : Edge w w''}
    (t : Edge.CompStruct (a.map (vertexMap W n 0)) (b.map (vertexMap W n 0))
      (c.map (vertexMap W n 0)))
    (s : Edge.CompStruct (a.map (π.app _)) (b.map (π.app _)) (c.map (π.app _))) :
    Nonempty (Edge.CompStruct a b c) := by
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (n := 0)
    ![SSet.yonedaEquiv.symm b.edge, SSet.yonedaEquiv.symm c.edge, SSet.yonedaEquiv.symm a.edge] (by
      intro j k hjk
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
      fin_cases j <;> fin_cases k <;> first | exact absurd hjk (by decide) | simp)
  have h₀ : SSet.yonedaEquiv (boundary.ι 0 ≫ σ) = b.edge :=
    (congrArg _ (hσ 0)).trans (Equiv.apply_symm_apply _ _)
  have h₁ : SSet.yonedaEquiv (boundary.ι 1 ≫ σ) = c.edge :=
    (congrArg _ (hσ 1)).trans (Equiv.apply_symm_apply _ _)
  have h₂ : SSet.yonedaEquiv (boundary.ι 2 ≫ σ) = a.edge :=
    (congrArg _ (hσ 2)).trans (Equiv.apply_symm_apply _ _)
  obtain ⟨τ, hτ, -, -⟩ := hπ.exists_simplex σ t.simplex s.simplex
    (fun i => by
      fin_cases i
      exacts [(congrArg _ h₀).trans t.d₀.symm, (congrArg _ h₁).trans t.d₁.symm,
        (congrArg _ h₂).trans t.d₂.symm])
    (fun i => by
      fin_cases i
      exacts [(congrArg _ h₀).trans s.d₀.symm, (congrArg _ h₁).trans s.d₁.symm,
        (congrArg _ h₂).trans s.d₂.symm])
  exact ⟨.mk τ ((hτ 2).trans h₂) ((hτ 0).trans h₀) ((hτ 1).trans h₁)⟩

end HasPushForwards

variable (π : W ⟶ Z)

/-- The vertices of `W` over a vertex of `Z`. -/
structure Fibre (x : (base Z) _⦋0⦌) where
  /-- The vertex. -/
  pt : (W.obj (op ⦋0⦌)) _⦋0⦌
  /-- It lies over the given one. -/
  map_pt : (π.app _).app _ pt = x

/-- The vertices of `W` of length one that lie over an edge of `Z` and have the given ends. -/
structure Push {x y : (base Z) _⦋0⦌} (e : Edge x y) (X : Fibre π x) (Y : Fibre π y) where
  /-- The vertex of length one. -/
  pt : (W.obj (op ⦋1⦌)) _⦋0⦌
  /-- It lies over the edge. -/
  map_pt : (π.app _).app _ pt = e.edge
  /-- It starts at the first end. -/
  first : (vertexMap W 1 0).app _ pt = X.pt
  /-- It stops at the second end. -/
  last : (vertexMap W 1 1).app _ pt = Y.pt

variable {π} {x y z : (base Z) _⦋0⦌}

section

variable {e : Edge x y} {f : Edge y z} {g : Edge x z} {X : Fibre π x} {Y : Fibre π y}
  {U : Fibre π z}

/-- An object is a push-forward of itself along a degenerate edge. -/
def pushId (X : Fibre π x) : Push π (.id x) X X where
  pt := (W.map (SimplexCategory.σ 0).op).app _ X.pt
  map_pt := by
    rw [app_map_app, X.map_pt]
    rfl
  first := (app_app_of_eq (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)) X.pt).trans (by simp)
  last := (app_app_of_eq (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)) X.pt).trans (by simp)

/-- The vertex of length one over an edge between two places of a simplex. -/
def pushOfSimplex {n : ℕ} (V : (W.obj (op ⦋n⦌)) _⦋0⦌) {i j : Fin (n + 1)} (h : i ≤ j)
    (he : (Z.map (SimplexCategory.mkOfLe i j h).op).app _ ((π.app _).app _ V) = e.edge)
    (hX : (vertexMap W n i).app _ V = X.pt) (hY : (vertexMap W n j).app _ V = Y.pt) :
    Push π e X Y where
  pt := (W.map (SimplexCategory.mkOfLe i j h).op).app _ V
  map_pt := (app_map_app π _ V).trans he
  first := (app_app_of_eq (SimplexCategory.Hom.ext_zero_left _ _) V).trans hX
  last := (app_app_of_eq (SimplexCategory.Hom.ext_zero_left _ _) V).trans hY

/-- Simplices of `W` of length one are the edges of one of length two over a triangle. -/
def IsPushTriangle (t : Edge.CompStruct e f g) (α : Push π e X Y) (β : Push π f Y U)
    (γ : Push π g X U) : Prop :=
  ∃ V : (W.obj (op ⦋2⦌)) _⦋0⦌, (π.app _).app _ V = t.simplex ∧
    (W.map (SimplexCategory.δ 2).op).app _ V = α.pt ∧
      (W.map (SimplexCategory.δ 0).op).app _ V = β.pt ∧
        (W.map (SimplexCategory.δ 1).op).app _ V = γ.pt

/-- Along a triangle that is degenerate at its first edge an object has one push-forward. -/
theorem isPushTriangle_idComp (α : Push π e X Y) : IsPushTriangle (.idComp e) (pushId X) α α := by
  refine ⟨(W.map (SimplexCategory.σ 0).op).app _ α.pt, ?_, ?_,
    (app_app_of_eq (SimplexCategory.δ_comp_σ_self (i := 0)) _).trans (by simp),
    (app_app_of_eq (SimplexCategory.δ_comp_σ_succ (i := 0)) _).trans (by simp)⟩
  · rw [app_map_app, α.map_pt]
    rfl
  · change _ = (W.map (SimplexCategory.σ 0).op).app _ X.pt
    rw [← α.first]
    exact (app_app_of_eq rfl _).trans (app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) _).symm

/-- Along a triangle that is degenerate at its second edge an object has one push-forward. -/
theorem isPushTriangle_compId (α : Push π e X Y) : IsPushTriangle (.compId e) α (pushId Y) α := by
  refine ⟨(W.map (SimplexCategory.σ 1).op).app _ α.pt, ?_,
    (app_app_of_eq (SimplexCategory.δ_comp_σ_succ (i := 1)) _).trans (by simp), ?_,
    (app_app_of_eq (SimplexCategory.δ_comp_σ_self (i := 1)) _).trans (by simp)⟩
  · rw [app_map_app, α.map_pt]
    rfl
  · change _ = (W.map (SimplexCategory.σ 0).op).app _ Y.pt
    rw [← α.last]
    exact (app_app_of_eq rfl _).trans (app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) _).symm

end

/-- Over the faces of a tetrahedron there are push-forwards of every object that fit together. -/
theorem HasPushForwards.exists_tetrahedron (hπ : HasPushForwards π) {a b c d : (base Z) _⦋0⦌}
    {ab : Edge a b} {bc : Edge b c} {cd : Edge c d} {ac : Edge a c} {bd : Edge b d} {ad : Edge a d}
    (t₀ : Edge.CompStruct bc cd bd) (t₁ : Edge.CompStruct ac cd ad) (t₂ : Edge.CompStruct ab bd ad)
    (t₃ : Edge.CompStruct ab bc ac) (s : (base Z) _⦋3⦌) (h₀ : (base Z).δ 0 s = t₀.simplex)
    (h₁ : (base Z).δ 1 s = t₁.simplex) (h₂ : (base Z).δ 2 s = t₂.simplex)
    (h₃ : (base Z).δ 3 s = t₃.simplex) (X : Fibre π a) :
    ∃ (B : Fibre π b) (C : Fibre π c) (D : Fibre π d) (α : Push π ab X B) (β : Push π bc B C)
      (γ : Push π cd C D) (α' : Push π ac X C) (β' : Push π bd B D) (δ : Push π ad X D),
      IsPushTriangle t₃ α β α' ∧ IsPushTriangle t₀ β γ β' ∧ IsPushTriangle t₂ α β' δ ∧
        IsPushTriangle t₁ α' γ δ := by
  have hab : (Z.map (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)).op).app _ s = ab.edge :=
    (app_app_of_eq (f := SimplexCategory.δ 2) (g := SimplexCategory.δ 3)
      (SimplexCategory.Hom.ext_one_left _ _) s).symm.trans
      ((congrArg ((base Z).δ 2) h₃).trans t₃.d₂)
  have hbc : (Z.map (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)).op).app _ s = bc.edge :=
    (app_app_of_eq (f := SimplexCategory.δ 0) (g := SimplexCategory.δ 3)
      (SimplexCategory.Hom.ext_one_left _ _) s).symm.trans
      ((congrArg ((base Z).δ 0) h₃).trans t₃.d₀)
  have hac : (Z.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op).app _ s = ac.edge :=
    (app_app_of_eq (f := SimplexCategory.δ 1) (g := SimplexCategory.δ 3)
      (SimplexCategory.Hom.ext_one_left _ _) s).symm.trans
      ((congrArg ((base Z).δ 1) h₃).trans t₃.d₁)
  have hcd : (Z.map (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)).op).app _ s = cd.edge :=
    (app_app_of_eq (f := SimplexCategory.δ 0) (g := SimplexCategory.δ 0)
      (SimplexCategory.Hom.ext_one_left _ _) s).symm.trans
      ((congrArg ((base Z).δ 0) h₀).trans t₀.d₀)
  have hbd : (Z.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op).app _ s = bd.edge :=
    (app_app_of_eq (f := SimplexCategory.δ 1) (g := SimplexCategory.δ 0)
      (SimplexCategory.Hom.ext_one_left _ _) s).symm.trans
      ((congrArg ((base Z).δ 1) h₀).trans t₀.d₁)
  have had : (Z.map (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)).op).app _ s = ad.edge :=
    (app_app_of_eq (f := SimplexCategory.δ 1) (g := SimplexCategory.δ 1)
      (SimplexCategory.Hom.ext_one_left _ _) s).symm.trans
      ((congrArg ((base Z).δ 1) h₁).trans t₁.d₁)
  have ha : (vertexMap Z 3 0).app _ s = a :=
    (app_app_of_eq (f := SimplexCategory.δ 1) (SimplexCategory.Hom.ext_zero_left _ _) s).symm.trans
      ((congrArg ((base Z).δ 1) hab).trans ab.src_eq)
  have hb : (vertexMap Z 3 1).app _ s = b :=
    (app_app_of_eq (f := SimplexCategory.δ 0) (SimplexCategory.Hom.ext_zero_left _ _) s).symm.trans
      ((congrArg ((base Z).δ 0) hab).trans ab.tgt_eq)
  have hc : (vertexMap Z 3 2).app _ s = c :=
    (app_app_of_eq (f := SimplexCategory.δ 0) (SimplexCategory.Hom.ext_zero_left _ _) s).symm.trans
      ((congrArg ((base Z).δ 0) hbc).trans bc.tgt_eq)
  have hd : (vertexMap Z 3 3).app _ s = d :=
    (app_app_of_eq (f := SimplexCategory.δ 0) (SimplexCategory.Hom.ext_zero_left _ _) s).symm.trans
      ((congrArg ((base Z).δ 0) hcd).trans cd.tgt_eq)
  obtain ⟨V, hX, rfl⟩ := hπ.exists_vertex X.pt s (X.map_pt.trans ha.symm)
  let B : Fibre π b := ⟨(vertexMap W 3 1).app _ V, (app_map_app π _ V).trans hb⟩
  let C : Fibre π c := ⟨(vertexMap W 3 2).app _ V, (app_map_app π _ V).trans hc⟩
  let D : Fibre π d := ⟨(vertexMap W 3 3).app _ V, (app_map_app π _ V).trans hd⟩
  refine ⟨B, C, D, pushOfSimplex V _ hab hX rfl, pushOfSimplex V _ hbc rfl rfl,
    pushOfSimplex V _ hcd rfl rfl, pushOfSimplex V _ hac hX rfl, pushOfSimplex V _ hbd rfl rfl,
    pushOfSimplex V _ had hX rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨(W.map (SimplexCategory.δ 3).op).app _ V, (app_map_app π _ V).trans h₃,
      app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) V,
      app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) V,
      app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) V⟩
  · exact ⟨(W.map (SimplexCategory.δ 0).op).app _ V, (app_map_app π _ V).trans h₀,
      app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) V,
      app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) V,
      app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) V⟩
  · exact ⟨(W.map (SimplexCategory.δ 2).op).app _ V, (app_map_app π _ V).trans h₂,
      app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) V,
      app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) V,
      app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) V⟩
  · exact ⟨(W.map (SimplexCategory.δ 1).op).app _ V, (app_map_app π _ V).trans h₁,
      app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) V,
      app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) V,
      app_app_of_eq (SimplexCategory.Hom.ext_one_left _ _) V⟩

/-! ### Induced morphisms -/

instance (x : (base Z) _⦋0⦌) : Category.{u} (Fibre π x) where
  Hom X Y := mk (V := (truncation 2).obj (W.obj (op ⦋0⦌))) X.pt ⟶ mk Y.pt
  id X := 𝟙 (mk (V := (truncation 2).obj (W.obj (op ⦋0⦌))) X.pt)
  comp f g := CategoryStruct.comp (obj := Truncated.HomotopyCategory _) f g
  id_comp f := Category.id_comp (obj := Truncated.HomotopyCategory _) f
  comp_id f := Category.comp_id (obj := Truncated.HomotopyCategory _) f
  assoc f g h := Category.assoc (obj := Truncated.HomotopyCategory _) f g h

/-- The morphism of an edge. -/
def fibreHom {x : (base Z) _⦋0⦌} {X Y : Fibre π x} (e : Edge X.pt Y.pt) : X ⟶ Y :=
  homMk e.toTruncated

variable {e e' e'' : Edge x y} {X X' X'' : Fibre π x} {Y Y' Y'' : Fibre π y}

/-- The morphism of a degenerate edge is the identity. -/
theorem fibreHom_id (X : Fibre π x) : fibreHom (.id X.pt) = 𝟙 X :=
  homMk_id _

/-- An edge of `W` between vertices of length one, over an edge of `Z` in the second direction, with
the given ends. -/
def Induces (s : Cell e e') (α : Push π e X Y) (β : Push π e' X' Y') (f : X ⟶ X') (g : Y ⟶ Y') :
    Prop :=
  ∃ ψ : Edge α.pt β.pt, (π.app _).app _ ψ.edge = s.edge ∧
    fibreHom ((ψ.map (vertexMap W 1 0)).ofEq α.first β.first) = f ∧
      fibreHom ((ψ.map (vertexMap W 1 1)).ofEq α.last β.last) = g

/-- Identities induce identities. -/
theorem induces_id (α : Push π e X Y) : Induces (.id _) α α (𝟙 X) (𝟙 Y) := by
  refine ⟨.id _, ?_, (congrArg fibreHom (Edge.ext ?_)).trans (fibreHom_id X),
    (congrArg fibreHom (Edge.ext ?_)).trans (fibreHom_id Y)⟩
  · refine ((π.app (op ⦋1⦌)).naturality_apply (SimplexCategory.σ 0).op α.pt).trans ?_
    rw [α.map_pt]
    rfl
  · refine ((vertexMap W 1 0).naturality_apply (SimplexCategory.σ 0).op α.pt).trans ?_
    rw [α.first]
    rfl
  · refine ((vertexMap W 1 1).naturality_apply (SimplexCategory.σ 0).op α.pt).trans ?_
    rw [α.last]
    rfl

/-- An edge between simplices of `W` of any length induces morphisms between their vertices. -/
theorem induces_of_edge {n : ℕ} {V V' : (W.obj (op ⦋n⦌)) _⦋0⦌} (ψ : Edge V V') (θ : ⦋1⦌ ⟶ ⦋n⦌)
    {s : Cell e e'} (hs : (Z.map θ.op).app _ ((π.app _).app _ ψ.edge) = s.edge) {α : Push π e X Y}
    {β : Push π e' X' Y'} (hα : (W.map θ.op).app _ V = α.pt) (hβ : (W.map θ.op).app _ V' = β.pt)
    {p q : Fin (n + 1)} (hp : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ θ = SimplexCategory.const ⦋0⦌ ⦋n⦌ p)
    (hq : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ θ = SimplexCategory.const ⦋0⦌ ⦋n⦌ q)
    (hX : (vertexMap W n p).app _ V = X.pt) (hX' : (vertexMap W n p).app _ V' = X'.pt)
    (hY : (vertexMap W n q).app _ V = Y.pt) (hY' : (vertexMap W n q).app _ V' = Y'.pt) :
    Induces s α β (fibreHom ((ψ.map (vertexMap W n p)).ofEq hX hX'))
      (fibreHom ((ψ.map (vertexMap W n q)).ofEq hY hY')) :=
  ⟨(ψ.map (W.map θ.op)).ofEq hα hβ, (app_map_app π θ ψ.edge).trans hs,
    congrArg fibreHom (Edge.ext (app_app_of_eq hp ψ.edge)),
    congrArg fibreHom (Edge.ext (app_app_of_eq hq ψ.edge))⟩

variable [Quasicategory (W.obj (op ⦋0⦌))]

/-- Every morphism is that of an edge. -/
theorem exists_fibreHom (f : X ⟶ X') : ∃ e : Edge X.pt X'.pt, fibreHom e = f :=
  TwoCells.exists_homMk_eq f

/-- The morphisms of three edges compose exactly when the edges are those of a triangle. -/
theorem fibreHom_comp_iff {a : Edge X.pt X'.pt} {b : Edge X'.pt X''.pt} {c : Edge X.pt X''.pt} :
    fibreHom a ≫ fibreHom b = fibreHom c ↔ Nonempty (Edge.CompStruct a b c) :=
  (TwoCells.nonempty_compStruct_iff a b c).symm

/-- Every morphism induces one. -/
theorem exists_induces (hπ : HasPushForwards π) (s : Cell e e') (α : Push π e X Y)
    (β : Push π e' X' Y') (f : X ⟶ X') : ∃ g, Induces s α β f g := by
  obtain ⟨a, rfl⟩ := exists_fibreHom f
  obtain ⟨ψ, h₁, h₂⟩ := hπ.exists_edge (a.ofEq α.first.symm β.first.symm)
    (s.ofEq α.map_pt.symm β.map_pt.symm)
  exact ⟨_, ψ, congrArg Edge.edge h₂,
    congrArg fibreHom (Edge.ext (congrArg (fun a => a.edge) h₁)), rfl⟩

/-- The induced morphisms of composable morphisms compose. -/
theorem Induces.comp (hπ : HasPushForwards π) {s : Cell e e'} {s' : Cell e' e''} {s'' : Cell e e''}
    (T : Edge.CompStruct s s' s'') {α : Push π e X Y} {β : Push π e' X' Y'} {γ : Push π e'' X'' Y''}
    {f : X ⟶ X'} {f' : X' ⟶ X''} {f'' : X ⟶ X''} {g : Y ⟶ Y'} {g' : Y' ⟶ Y''} {g'' : Y ⟶ Y''}
    (I : Induces s α β f g) (I' : Induces s' β γ f' g') (I'' : Induces s'' α γ f'' g'')
    (hf : f ≫ f' = f'') : g ≫ g' = g'' := by
  obtain ⟨ψ, h₁, rfl, rfl⟩ := I
  obtain ⟨ψ', h₁', rfl, rfl⟩ := I'
  obtain ⟨ψ'', h₁'', rfl, rfl⟩ := I''
  obtain ⟨t⟩ := fibreHom_comp_iff.mp hf
  obtain ⟨T'⟩ := hπ.nonempty_compStruct (a := ψ) (b := ψ') (c := ψ'') (t.ofEq rfl rfl rfl)
    (T.ofEq h₁.symm h₁'.symm h₁''.symm)
  exact fibreHom_comp_iff.mpr ⟨(T'.map (vertexMap W 1 1)).ofEq rfl rfl rfl⟩

/-- A morphism induces one morphism. -/
theorem Induces.eq (hπ : HasPushForwards π) {s : Cell e e'} {α : Push π e X Y}
    {β : Push π e' X' Y'} {f : X ⟶ X'} {g g' : Y ⟶ Y'} (I : Induces s α β f g)
    (I' : Induces s α β f g') : g = g' :=
  (Category.comp_id g).symm.trans
    (I.comp hπ (.compId s) (induces_id β) I' (Category.comp_id f))

/-- Along a degenerate edge a morphism induces itself. -/
theorem induces_pushId (hπ : HasPushForwards π) (f : X ⟶ X') :
    Induces (.id _) (pushId X) (pushId X') f f := by
  obtain ⟨a, rfl⟩ := exists_fibreHom f
  refine ⟨a.map (W.map (SimplexCategory.σ 0).op), ?_, congrArg fibreHom (Edge.ext ?_),
    congrArg fibreHom (Edge.ext ?_)⟩
  · change (π.app _).app _ ((W.map (SimplexCategory.σ 0).op).app _ a.edge) = _
    have h := hπ.hasDiscreteObjects.edge_eq (a.map (π.app _))
    rw [Edge.map_edge, X.map_pt] at h
    rw [app_map_app, h]
    exact (Z.map (SimplexCategory.σ 0).op).naturality_apply (SimplexCategory.σ 0).op x
  · exact (app_app_of_eq (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)) a.edge).trans (by simp)
  · exact (app_app_of_eq (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)) a.edge).trans (by simp)

/-- Over a triangle, a morphism induces the same morphism in one step and in two steps. -/
theorem IsPushTriangle.exists_induces (hπ : HasPushForwards π) {f f' : Edge y z} {g g' : Edge x z}
    {U U' : Fibre π z} {t : Edge.CompStruct e f g} {t' : Edge.CompStruct e' f' g'} (T : Prism t t')
    {α : Push π e X Y} {β : Push π f Y U} {γ : Push π g X U} {α' : Push π e' X' Y'}
    {β' : Push π f' Y' U'} {γ' : Push π g' X' U'} (h : IsPushTriangle t α β γ)
    (h' : IsPushTriangle t' α' β' γ') (φ : X ⟶ X') :
    ∃ a b, Induces T.first α α' φ a ∧ Induces T.second β β' a b ∧ Induces T.third γ γ' φ b := by
  obtain ⟨V, hV, h₂, h₀, h₁⟩ := h
  obtain ⟨V', hV', h₂', h₀', h₁'⟩ := h'
  obtain ⟨a, rfl⟩ := exists_fibreHom φ
  have e₀ {A : Fibre π x} {B : Fibre π y} {k : Edge x y} {δ : Push π k A B}
      {V : (W.obj (op ⦋2⦌)) _⦋0⦌} (h : (W.map (SimplexCategory.δ 2).op).app _ V = δ.pt) :
      (vertexMap W 2 0).app _ V = A.pt := by
    rw [← δ.first, ← h]
    exact (app_app_of_eq (SimplexCategory.Hom.ext_zero_left _ _) V).symm
  have e₁ {A : Fibre π x} {B : Fibre π y} {k : Edge x y} {δ : Push π k A B}
      {V : (W.obj (op ⦋2⦌)) _⦋0⦌} (h : (W.map (SimplexCategory.δ 2).op).app _ V = δ.pt) :
      (vertexMap W 2 1).app _ V = B.pt := by
    rw [← δ.last, ← h]
    exact (app_app_of_eq (SimplexCategory.Hom.ext_zero_left _ _) V).symm
  have e₂ {A : Fibre π y} {B : Fibre π z} {k : Edge y z} {δ : Push π k A B}
      {V : (W.obj (op ⦋2⦌)) _⦋0⦌} (h : (W.map (SimplexCategory.δ 0).op).app _ V = δ.pt) :
      (vertexMap W 2 2).app _ V = B.pt := by
    rw [← δ.last, ← h]
    exact (app_app_of_eq (SimplexCategory.Hom.ext_zero_left _ _) V).symm
  obtain ⟨ψ, k₁, k₂⟩ := hπ.exists_edge (a.ofEq (e₀ h₂).symm (e₀ h₂').symm)
    (T.ofEq hV.symm hV'.symm)
  have k₃ : fibreHom ((ψ.map (vertexMap W 2 0)).ofEq (e₀ h₂) (e₀ h₂')) = fibreHom a :=
    congrArg fibreHom (Edge.ext (congrArg (fun a => a.edge) k₁))
  have k₄ : (π.app _).app _ ψ.edge = T.edge := congrArg (fun a => a.edge) k₂
  refine ⟨fibreHom ((ψ.map (vertexMap W 2 1)).ofEq (e₁ h₂) (e₁ h₂')),
    fibreHom ((ψ.map (vertexMap W 2 2)).ofEq (e₂ h₀) (e₂ h₀')), ?_, ?_, ?_⟩
  · rw [← k₃]
    exact induces_of_edge ψ (SimplexCategory.δ 2) (congrArg _ k₄) h₂ h₂'
      (SimplexCategory.Hom.ext_zero_left _ _) (SimplexCategory.Hom.ext_zero_left _ _) _ _ _ _
  · exact induces_of_edge ψ (SimplexCategory.δ 0) (congrArg _ k₄) h₀ h₀'
      (SimplexCategory.Hom.ext_zero_left _ _) (SimplexCategory.Hom.ext_zero_left _ _) _ _ _ _
  · rw [← k₃]
    exact induces_of_edge ψ (SimplexCategory.δ 1) (congrArg _ k₄) h₁ h₁'
      (SimplexCategory.Hom.ext_zero_left _ _) (SimplexCategory.Hom.ext_zero_left _ _) _ _ _ _

/-- The push-forwards in the homotopy categories of the fibres. -/
def HasPushForwards.pushData (hπ : HasPushForwards π) : PushData.{u, u, u, u} Z where
  obj := Fibre π
  push := Push π
  map s α β f := (exists_induces hπ s α β f).choose
  map_id α := (exists_induces hπ _ α α _).choose_spec.eq hπ (induces_id α)
  map_comp T α β γ f f' := (exists_induces hπ _ α β f).choose_spec.comp hπ T
    (exists_induces hπ _ β γ f').choose_spec (exists_induces hπ _ α γ _).choose_spec rfl
  pushId _ := pushId
  map_pushId f := (exists_induces hπ _ _ _ f).choose_spec.eq hπ (induces_pushId hπ f)
  triangle := IsPushTriangle
  triangle_map T h h' φ := by
    obtain ⟨a, b, h₁, h₂, h₃⟩ := h.exists_induces hπ T h' φ
    have e₁ := (exists_induces hπ _ _ _ _).choose_spec.eq hπ h₁
    rw [e₁]
    exact ((exists_induces hπ _ _ _ _).choose_spec.eq hπ h₂).trans
      ((exists_induces hπ _ _ _ _).choose_spec.eq hπ h₃).symm
  triangle_idComp := isPushTriangle_idComp
  triangle_compId := isPushTriangle_compId
  exists_tetrahedron := hπ.exists_tetrahedron

end TensorCat
