import Canon.Lemmas.StringNet.LoopRelations
import Canon.Lemmas.StringNet.EdgeGraph
import Canon.Lemmas.StringNet.EdgePairing
import Canon.Lemmas.StringNet.MergeDress
import Canon.StringNet.Plaquette

/-!
# Loops around the vertices and the erasure of an edge

Erasing an edge with two different faces on its two sides does not change the vertices of a
cell decomposition. This file proves that adding loops around the vertices commutes with the
passage from the coloured graphs dual to the decomposition to those dual to the new one.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous CombinatorialMapB Function

section Lists

variable {α β : Type*}

/-- Two orbits of which one is the image of the other, as lists, have the same length and
correspond point by point. -/
theorem apply_iterate_eq_of_map_iterate {f : α → α} {g : β → β} {ι : α → β} {x : α} {y : β}
    {n n' : ℕ} (hl : (List.iterate f x n).map ι = List.iterate g y n') :
    n = n' ∧ ∀ m < n, ι (f^[m] x) = g^[m] y := by
  have hn : n = n' := by
    have := congrArg List.length hl
    simpa [List.length_iterate] using this
  subst hn
  refine ⟨rfl, fun m hm => ?_⟩
  have h1 : ((List.iterate f x n).map ι)[m]'(by simpa [List.length_iterate] using hm) =
      (List.iterate g y n)[m]'(by simpa [List.length_iterate] using hm) := by
    simp only [hl]
  rwa [List.getElem_map, List.getElem_iterate, List.getElem_iterate] at h1

/-- An orbit whose image, as a list, is the list of an orbit followed by the list of another
orbit: its length is the sum of the two lengths, and it corresponds to the two orbits point by
point. -/
theorem apply_iterate_eq_of_map_iterate_append {f : α → α} {g : β → β} {ι : α → β} {x : α}
    {y z : β} {N k₁ k₂ : ℕ}
    (hl : (List.iterate f x N).map ι = List.iterate g y k₁ ++ List.iterate g z k₂) :
    N = k₁ + k₂ ∧ (∀ m < k₁, ι (f^[m] x) = g^[m] y) ∧
      ∀ m < k₂, ι (f^[m] (f^[k₁] x)) = g^[m] z := by
  have hN : N = k₁ + k₂ := by
    have := congrArg List.length hl
    simpa [List.length_iterate] using this
  subst hN
  refine ⟨rfl, fun m hm => ?_, fun m hm => ?_⟩
  · have h1 : ((List.iterate f x (k₁ + k₂)).map ι)[m]'(by
        simp only [List.length_map, List.length_iterate]; omega) =
        (List.iterate g y k₁ ++ List.iterate g z k₂)[m]'(by
          simp only [List.length_append, List.length_iterate]; omega) := by
      simp only [hl]
    rwa [List.getElem_map, List.getElem_iterate,
      List.getElem_append_left (by simpa [List.length_iterate] using hm),
      List.getElem_iterate] at h1
  · have h1 : ((List.iterate f x (k₁ + k₂)).map ι)[k₁ + m]'(by
        simp only [List.length_map, List.length_iterate]; omega) =
        (List.iterate g y k₁ ++ List.iterate g z k₂)[k₁ + m]'(by
          simp only [List.length_append, List.length_iterate]; omega) := by
      simp only [hl]
    rw [List.getElem_map, List.getElem_iterate,
      List.getElem_append_right (by simp [List.length_iterate]), List.getElem_iterate] at h1
    rw [← Function.iterate_add_apply, add_comm m k₁, h1]
    simp [List.length_iterate]

/-- The image of the list of an orbit that corresponds to a second orbit point by point is the
list of the second orbit. -/
theorem map_iterate_eq_iterate {f : α → α} {g : β → β} {ι : α → β} {x : α} {y : β} {n : ℕ}
    (h : ∀ m < n, ι (f^[m] x) = g^[m] y) : (List.iterate f x n).map ι = List.iterate g y n := by
  refine List.ext_getElem (by simp) fun m h1 h2 => ?_
  rw [List.getElem_map, List.getElem_iterate, List.getElem_iterate]
  exact h m (by simpa using h2)

end Lists

section Cast

private theorem comp_eqToHom_of_eq {C : Type u} [Category.{v} C] {X Y Z W : C} {φ : X ⟶ Z}
    {φ' : X ⟶ Y} {q : Y = Z} (hφ : φ = φ' ≫ eqToHom q) (r : Z = W) (p : Y = W) :
    φ ≫ eqToHom r = φ' ≫ eqToHom p := by
  subst q r hφ
  simp

private theorem comp_eqToHom_eqToHom_eq {C : Type u} [Category.{v} C] {X Y Z W T U : C}
    (x : X ⟶ Y) (y : Y ⟶ Z) (i : Z ⟶ W) (p : W = T) (q : T = U) (j : Z ⟶ U)
    (hj : ∀ s, i ≫ eqToHom s = j) : (x ≫ y ≫ i) ≫ eqToHom p ≫ eqToHom q = (x ≫ y) ≫ j := by
  subst p q
  rw [← hj rfl]
  simp

private theorem comp_eqToHom_eqToHom_eqToHom_eq {C : Type u} [Category.{v} C]
    {X Y Z W T U V : C} (x : X ⟶ Y) (y : Y ⟶ Z) (i : Z ⟶ W) (p : W = T) (q : T = U) (r : U = V)
    (j : Z ⟶ V) (hj : ∀ s, i ≫ eqToHom s = j) :
    ((x ≫ y ≫ i) ≫ eqToHom p ≫ eqToHom q) ≫ eqToHom r = (x ≫ y) ≫ j := by
  subst p q r
  rw [← hj rfl]
  simp

private theorem comp_eqToHom_comp_eqToHom_eq {C : Type u} [Category.{v} C] {X Y Z W T : C}
    (x : X ⟶ Y) (p : Y = Z) (q : Z = W) (r : W = T) (s : Y = T) :
    ((x ≫ eqToHom p) ≫ eqToHom q) ≫ eqToHom r = x ≫ eqToHom s := by
  subst p q r
  simp

private theorem comp_eqToHom_eq {C : Type u} [Category.{v} C] {X Y Z W : C} (φ : X ⟶ Y)
    (p : Y = W) (q : Y = Z) (r : Z = W) : φ ≫ eqToHom p = (φ ≫ eqToHom q) ≫ eqToHom r := by
  subst q r
  simp

private theorem eqToHom_eq_comp₃ {C : Type u} [Category.{v} C] {X Y Z W : C} (p : X = W)
    (q : X = Y) (r : Y = Z) (t : Z = W) : eqToHom p = eqToHom q ≫ eqToHom r ≫ eqToHom t := by
  subst q r t
  simp


variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {V : Type t}

/-- The coevaluation of the colour of a loop, for two names of the vertex. -/
theorem coevaluation_comp_eqToHom_vert (a : V → C) {v w : V} (hv : v = w)
    (e : a v ⊗ ((a v)ᘁ : C) = a w ⊗ ((a w)ᘁ : C)) :
    η_ (a v) ((a v)ᘁ : C) ≫ eqToHom e = η_ (a w) ((a w)ᘁ : C) := by
  subst hv
  simp

private theorem loopColour_congr (a : V → C) {v v' w w' : V} (hv : v = v') (hw : w = w') (Z : C) :
    (((a v)ᘁ : C) ⊗ Z) ⊗ a w = (((a v')ᘁ : C) ⊗ Z) ⊗ a w' := by
  subst hv hw
  rfl

/-- The mate of the coevaluation of the colour of a loop under its evaluation, for two names
of the vertex, is the identification of the two duals. -/
theorem contractLeg_evaluation_coevaluation_eqToHom (a : V → C) {v w : V} (hv : v = w)
    (e : ((a v)ᘁ : C) ⊗ a w = ((a w)ᘁ : C) ⊗ a w) (e' : ((a v)ᘁ : C) = ((a w)ᘁ : C)) :
    contractLeg (eqToHom e ≫ ε_ (a w) ((a w)ᘁ : C)) (η_ (a w) ((a w)ᘁ : C)) = eqToHom e' := by
  subst hv
  simp [contractLeg_evaluation_coevaluation]

/-- The evaluation of the colour of a loop after a transport of the dual, for two names of the
vertex. -/
theorem eqToHom_whiskerRight_comp_evaluation (a : V → C) {v w : V} (hv : v = w) {T T' T'' : C}
    (hT : T' = T) (p : T ⊗ a v = ((a v)ᘁ : C) ⊗ a v) (h' : T' ⊗ a v = T'' ⊗ a w)
    (q : T'' ⊗ a w = ((a w)ᘁ : C) ⊗ a w) :
    eqToHom hT ▷ a v ≫ eqToHom p ≫ ε_ (a v) ((a v)ᘁ : C) =
      eqToHom h' ≫ eqToHom q ≫ ε_ (a w) ((a w)ᘁ : C) := by
  subst hv hT
  simp

/-- The evaluation of the colour of a loop after two transports, for two names of the
vertex. -/
theorem eqToHom_comp_eqToHom_comp_evaluation (a : V → C) {v w : V} (hv : v = w) {T T'' : C}
    (p : T ⊗ a v = ((a v)ᘁ : C) ⊗ a v) (h' : T ⊗ a v = T'' ⊗ a w)
    (q : T'' ⊗ a w = ((a w)ᘁ : C) ⊗ a w) :
    eqToHom p ≫ ε_ (a v) ((a v)ᘁ : C) = eqToHom h' ≫ eqToHom q ≫ ε_ (a w) ((a w)ᘁ : C) := by
  subst hv
  simp

variable [PivotalCategoryB C]

/-- The pivotal coevaluation of the colour of a loop, for two names of the vertex. -/
theorem pivotalCoevaluation_comp_eqToHom_vert (a : V → C) {v w : V} (hv : v = w)
    (e : ((a v)ᘁ : C) ⊗ a v = ((a w)ᘁ : C) ⊗ a w) :
    pivotalCoevaluation (a v) ≫ eqToHom e = pivotalCoevaluation (a w) := by
  subst hv
  simp

/-- The identification `negConv` for equal objects. -/
theorem negConv_comp_eqToHom {T T' Z Z' H H' W W' : C} (hT : T = T') (hZ : Z = Z') (hH : H = H')
    (e₁ : ((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H = ((T'ᘁ : C) ⊗ (Z'ᘁ : C)) ⊗ H')
    (f₁ : ((((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ : C) = W) (f₂ : ((((H'ᘁ : C) ⊗ Z') ⊗ T')ᘁ : C) = W')
    (f₃ : W' = W) :
    negConv T Z H ≫ eqToHom f₁ = eqToHom e₁ ≫ (negConv T' Z' H' ≫ eqToHom f₂) ≫ eqToHom f₃ := by
  subst hT hZ hH f₃
  simp

/-- The pivotal coevaluation of the colour of a loop, for two names of the vertex and a name
of the dual. -/
theorem pivotalCoevaluation_comp_eqToHom_vert_whiskerRight (a : V → C) {v w : V} (hv : v = w)
    {T : C}
    (hT : ((a w)ᘁ : C) = T) (e : ((a v)ᘁ : C) ⊗ a v = T ⊗ a w) :
    pivotalCoevaluation (a v) ≫ eqToHom e = pivotalCoevaluation (a w) ≫ eqToHom hT ▷ a w := by
  subst hv hT
  simp

/-- The strand of a loop that leaves a face through a side and comes back through the other
side of the same edge is joined by the identification of its two ends. -/
theorem contractLeg_evaluation_pivotalEvaluation_eqToHom (a : V → C) {v w : V} (hv : v = w)
    {T : C} (hT : T = ((a w)ᘁ : C)) (e₁ : T ⊗ a w = ((a w)ᘁ : C) ⊗ a w)
    (e₂ : a v ⊗ ((a w)ᘁ : C) = a w ⊗ ((a w)ᘁ : C)) (e : T = ((a v)ᘁ : C)) :
    contractLeg (eqToHom e₁ ≫ ε_ (a w) ((a w)ᘁ : C))
        (η_ (a v) ((a v)ᘁ : C) ≫
          contractLeg (eqToHom e₂ ≫ pivotalEvaluation (a w)) (pivotalCoevaluation (a w)) ▷
            ((a v)ᘁ : C)) = eqToHom e := by
  subst hv hT
  simp [contractLeg_evaluation_coevaluation, contractLeg_pivotalEvaluation_pivotalCoevaluation]

end Cast

section Erase

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}

omit [PivotalCategoryB C] in
/-- The vertex at which the next side of a face of the new map starts is the vertex at which
the next side of the face of the old map starts. -/
theorem vertEquiv_vert_next (h : M.IsEdgeErasure M' ι d) (x : D') :
    h.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) x)) = M.vert ((M.rot⁻¹ * M.flip) (ι x)) := by
  rw [← vert_flip_eq_vert_next M' x, h.vertEquiv_vert, h.flip_apply,
    vert_flip_eq_vert_next M (ι x)]

omit [PivotalCategoryB C] in
/-- The positive dart of an edge of the new map is the positive dart of that edge in the old
map. -/
theorem posDart_eraseEdge (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (e : E') : ι (posDart M' o' e) = posDart M o (h.edgeMap e) := by
  obtain ⟨x₀, rfl⟩ := M'.edge_surjective e
  obtain ⟨x, hx, hxe⟩ : ∃ x, o'.1 x = true ∧ M'.edge x = M'.edge x₀ := by
    by_cases h0 : o'.1 x₀ = true
    · exact ⟨x₀, h0, rfl⟩
    · have h0' : o'.1 x₀ = false := by simpa using h0
      refine ⟨M'.flip x₀, ?_, M'.edge_flip_eq x₀⟩
      rw [o'.2, h0']
      rfl
  rw [← hxe, posDart_edge_of_pos M' o' hx, h.edgeMap_edge,
    posDart_edge_of_pos M o (by rw [← ho, hx])]

omit [PivotalCategoryB C] in
/-- The colour of a strand of the new graph after loops have been added is the colour of the
strand of the old graph after loops have been added. -/
theorem loopColour_eraseEdge (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (a : V → C) (X : E → C) (e : E') :
    loopColour o' (fun v => a (h.vertEquiv v)) (fun e => X (h.edgeMap e)) e =
      loopColour o a X (h.edgeMap e) := by
  have h3 := posDart_eraseEdge h ho e
  exact loopColour_congr a (by rw [h.vertEquiv_vert, h3]) (by rw [vertEquiv_vert_next h, h3]) _

omit [PivotalCategoryB C] in
/-- A leg of a vertex of the new graph after loops have been added is the leg across the same
dart of the old graph after loops have been added. -/
theorem leg_loopColour_eraseEdge (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (a : V → C) (X : E → C) (x : D') {y : D} (hy : ι x = y) :
    leg M' o' (loopColour o' (fun v => a (h.vertEquiv v)) (fun e => X (h.edgeMap e))) x =
      leg M o (loopColour o a X) y := by
  subst hy
  rw [show loopColour o' (fun v => a (h.vertEquiv v)) (fun e => X (h.edgeMap e)) =
    fun e => loopColour o a X (h.edgeMap e) from funext (loopColour_eraseEdge h ho a X)]
  exact leg_eraseEdge h ho _ x

private theorem loopConvAux_eraseEdge (h : M.IsEdgeErasure M' ι d) (a : V → C) (X : E → C)
    (x : D') :
    ∀ (b' b : Bool) (hb' : o'.1 x = b') (hb : o.1 (ι x) = b) (_ : b' = b)
      (e : (((a (h.vertEquiv (M'.vert x)))ᘁ : C) ⊗ signed b' (X (h.edgeMap (M'.edge x)))) ⊗
          a (h.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) x))) =
        (((a (M.vert (ι x)))ᘁ : C) ⊗ signed b (X (M.edge (ι x)))) ⊗
          a (M.vert ((M.rot⁻¹ * M.flip) (ι x))))
      (e' : signed b (loopColour o a X (M.edge (ι x))) =
        signed b' (loopColour o' (fun v => a (h.vertEquiv v)) (fun e => X (h.edgeMap e))
          (M'.edge x))),
      loopConvAux o' (fun v => a (h.vertEquiv v)) (fun e => X (h.edgeMap e)) x b' hb' =
        eqToHom e ≫ loopConvAux o a X (ι x) b hb ≫ eqToHom e' := by
  intro b' b hb' hb hbb
  subst hbb
  cases b' with
  | true =>
    intro e e'
    dsimp only [loopConvAux]
    exact eqToHom_eq_comp₃ _ _ _ _
  | false =>
    intro e e'
    dsimp only [loopConvAux]
    exact negConv_comp_eqToHom (congrArg a (h.vertEquiv_vert x)) (congrArg X (h.edgeMap_edge x))
      (congrArg a (vertEquiv_vert_next h x)) _ _ _ _

/-- The identification of a dressed leg of the new graph with the leg of the new graph with
loops is that of the old graph. -/
theorem loopConv_eraseEdge (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (a : V → C) (X : E → C) (x : D') {y : D} (hy : ι x = y) :
    ∃ (e : (((a (h.vertEquiv (M'.vert x)))ᘁ : C) ⊗ leg M' o' (fun e => X (h.edgeMap e)) x) ⊗
          a (h.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) x))) =
        (((a (M.vert y))ᘁ : C) ⊗ leg M o X y) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) y)))
      (e' : leg M o (loopColour o a X) y =
        leg M' o' (loopColour o' (fun v => a (h.vertEquiv v)) (fun e => X (h.edgeMap e))) x),
      loopConv o' (fun v => a (h.vertEquiv v)) (fun e => X (h.edgeMap e)) x =
        eqToHom e ≫ loopConv o a X y ≫ eqToHom e' := by
  subst hy
  have e : (((a (h.vertEquiv (M'.vert x)))ᘁ : C) ⊗ leg M' o' (fun e => X (h.edgeMap e)) x) ⊗
        a (h.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) x))) =
      (((a (M.vert (ι x)))ᘁ : C) ⊗ leg M o X (ι x)) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) (ι x))) := by
    rw [leg_eraseEdge h ho]
    exact loopColour_congr a (h.vertEquiv_vert x) (vertEquiv_vert_next h x) _
  exact ⟨e, (leg_loopColour_eraseEdge h ho a X x rfl).symm,
    loopConvAux_eraseEdge h a X x (o'.1 x) (o.1 (ι x)) rfl rfl (ho x) e _⟩

end Erase

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

/-- The vertex of a graph with loops in a face, for a name of the first side of the face and a
name of its number of sides. -/
theorem cornerVertex_eq (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      ((a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ : C))
    (X : E → C) (f : F) (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) {b : D} (hb : base f = b) {n : ℕ}
    (hn : minimalPeriod (⇑(M.rot⁻¹ * M.flip)) b = n)
    (e₁ : boundaryWord M o base X f = listObj (leg M o X) (List.iterate (⇑(M.rot⁻¹ * M.flip)) b n))
    (e₂ : ((a (M.vert ((⇑(M.rot⁻¹ * M.flip))^[n] b)))ᘁ : C) ⊗ a (M.vert b) =
      ((a (M.vert b))ᘁ : C) ⊗ a (M.vert b))
    (e₃ : listObj (leg M o (loopColour o a X)) (List.iterate (⇑(M.rot⁻¹ * M.flip)) b n) =
      boundaryWord M o base (loopColour o a X) f) :
    cornerVertex o base a κ X f ψ =
      (dressWord (A := leg M o X) (P := fun d => ((a (M.vert d))ᘁ : C))
          (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ n b
          (pivotalCoevaluation (a (M.vert b)))
          (eqToHom e₂ ≫ ε_ (a (M.vert b)) ((a (M.vert b))ᘁ : C)) (ψ ≫ eqToHom e₁) ≫
        listMap (loopConv o a X) (List.iterate (⇑(M.rot⁻¹ * M.flip)) b n)) ≫ eqToHom e₃ := by
  subst hb hn
  rw [eqToHom_refl _ e₁, Category.comp_id, eqToHom_refl _ e₃, Category.comp_id]
  rfl

end Vertex

section Merged

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- Adding loops around the vertices commutes with the erasure of an edge, at the vertex of the
graph in the new face: the contraction of the two vertices with loops is the contracted vertex
with loops. -/
theorem eraseEdgeVertex_cornerVertex_of_eq (h : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (a : V → C) (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) (f : F')
    (hx : ι (base' f) = (M.rot⁻¹ * M.flip) d)
    (e : boundaryWord M' o' base' (fun e => loopColour o a X (h.edgeMap e)) f =
      boundaryWord M' o' base'
        (loopColour o' (fun v => a (h.vertEquiv v)) (fun e => X (h.edgeMap e))) f) :
    eraseEdgeVertex h ho hd hd' hbase (loopColour o a X)
          (fun f => cornerVertex o base a
            (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f (ψ f)) f ≫ eqToHom e =
      cornerVertex o' base' (fun v => a (h.vertEquiv v))
        (fun d => η_ (a (h.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) d)))) _)
        (fun e => X (h.edgeMap e)) f (eraseEdgeVertex h ho hd hd' hbase X ψ f) := by
  classical
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d = k₁ + 1 :=
    Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts d)).ne'
  obtain ⟨k₂, hk₂⟩ : ∃ k₂, minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip d) = k₂ + 1 :=
    Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts (M.flip d))).ne'
  have hmap := h.map_iterate_faceStep (base' f) hx
  rw [hk₁, hk₂] at hmap
  obtain ⟨hN, hseg₁, hseg₂⟩ := apply_iterate_eq_of_map_iterate_append
    (y := (M.rot⁻¹ * M.flip) d) (z := (M.rot⁻¹ * M.flip) (M.flip d)) (k₁ := k₁) (k₂ := k₂) hmap
  have hl : List.iterate (⇑(M'.rot⁻¹ * M'.flip)) (base' f)
        (minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f)) =
      List.iterate (⇑(M'.rot⁻¹ * M'.flip)) (base' f) k₁ ++
        List.iterate (⇑(M'.rot⁻¹ * M'.flip)) ((⇑(M'.rot⁻¹ * M'.flip))^[k₁] (base' f)) k₂ := by
    rw [hN, List.iterate_add]
  have hper₁ : (⇑(M.rot⁻¹ * M.flip))^[k₁ + 1] d = d := by
    have := iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := d)
    rwa [hk₁] at this
  have hper₂ : (⇑(M.rot⁻¹ * M.flip))^[k₂ + 1] (M.flip d) = M.flip d := by
    have := iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := M.flip d)
    rwa [hk₂] at this
  have hper' : (⇑(M'.rot⁻¹ * M'.flip))^[k₂] ((⇑(M'.rot⁻¹ * M'.flip))^[k₁] (base' f)) =
      base' f := by
    have := iterate_minimalPeriod (f := ⇑(M'.rot⁻¹ * M'.flip)) (x := base' f)
    rwa [hN, add_comm, Function.iterate_add_apply] at this
  have hv₁ : ∀ m ≤ k₁, h.vertEquiv (M'.vert ((⇑(M'.rot⁻¹ * M'.flip))^[m] (base' f))) =
      M.vert ((⇑(M.rot⁻¹ * M.flip))^[m] ((M.rot⁻¹ * M.flip) d)) := by
    intro m hm
    cases m with
    | zero => rw [Function.iterate_zero, id, Function.iterate_zero, id, h.vertEquiv_vert, hx]
    | succ m =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', vertEquiv_vert_next h,
        hseg₁ m (by omega)]
  have hv₂ : ∀ m ≤ k₂, h.vertEquiv (M'.vert ((⇑(M'.rot⁻¹ * M'.flip))^[m]
        ((⇑(M'.rot⁻¹ * M'.flip))^[k₁] (base' f)))) =
      M.vert ((⇑(M.rot⁻¹ * M.flip))^[m] ((M.rot⁻¹ * M.flip) (M.flip d))) := by
    intro m hm
    cases m with
    | zero =>
      rw [Function.iterate_zero, id, Function.iterate_zero, id, hv₁ k₁ le_rfl,
        ← Function.iterate_succ_apply, hper₁, vert_next_flip]
    | succ m =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', vertEquiv_vert_next h,
        hseg₂ m (by omega)]
  -- the lists of sides
  have hl₁ := map_iterate_eq_iterate hseg₁
  have hl₂ := map_iterate_eq_iterate hseg₂
  have ht₁ : List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) d) k₁ = (walk M d).tail := by
    change _ = (List.iterate _ d (minimalPeriod _ d)).tail
    rw [hk₁]
    rfl
  have ht₂ : List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip d)) k₂ =
      (walk M (M.flip d)).tail := by
    change _ = (List.iterate _ (M.flip d) (minimalPeriod _ (M.flip d))).tail
    rw [hk₂]
    rfl
  have he₁ : ∀ Z : E → C, boundaryWord M o base Z (M.face d) =
      listObj (leg M o Z) (List.iterate (⇑(M.rot⁻¹ * M.flip)) d (k₁ + 1)) := by
    intro Z
    change listObj (leg M o Z) (List.iterate _ (base (M.face d))
      (minimalPeriod _ (base (M.face d)))) = _
    rw [hd, hk₁]
  have he₂ : ∀ Z : E → C, boundaryWord M o base Z (M.face (M.flip d)) =
      listObj (leg M o Z) (List.iterate (⇑(M.rot⁻¹ * M.flip)) (M.flip d) (k₂ + 1)) := by
    intro Z
    change listObj (leg M o Z) (List.iterate _ (base (M.face (M.flip d)))
      (minimalPeriod _ (base (M.face (M.flip d))))) = _
    rw [hd', hk₂]
  -- the two vertices with loops
  have hΨ₁ := cornerVertex_eq (o := o) (base := base) a
    (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X (M.face d) (ψ (M.face d)) hd hk₁
    (he₁ X) (by rw [hper₁]) (he₁ (loopColour o a X)).symm
  have hΨ₂ := cornerVertex_eq (o := o) (base := base) a
    (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X (M.face (M.flip d))
    (ψ (M.face (M.flip d))) hd' hk₂ (he₂ X) (by rw [hper₂]) (he₂ (loopColour o a X)).symm
  -- the contracted vertices through the lists of the orbits
  have hX : eraseEdgeVertex h ho hd hd' hbase X ψ f =
      ((ψ (M.face (M.flip d)) ≫ eqToHom (he₂ X)) ≫
          contractLeg (legPairing o X d) (ψ (M.face d) ≫ eqToHom (he₁ X)) ▷
            listObj (leg M o X)
              (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip d)) k₂) ≫
          (appIso (leg M o X) (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) d) k₁)
            (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip d)) k₂)).inv) ≫
        eqToHom (by rw [ht₁, ht₂]) ≫ eqToHom (boundaryWord_eraseEdge_merged h ho X hx) := by
    rw [eraseEdgeVertex, dif_pos hx]
    exact contractLeg_whiskerRight_comp_appIso_inv_eqToHom (legPairing o X d) ht₁ ht₂ _ _
      (by rw [ht₁]) (by rw [ht₂]) (comp_eqToHom_eq _ _ _ _) (comp_eqToHom_eq _ _ _ _) _
  have hφ₁ := comp_eqToHom_of_eq hΨ₁ (boundaryWord_eq_tensor (loopColour o a X) hd)
    (by rw [← ht₁]; rfl)
  have hφ₂ := comp_eqToHom_of_eq hΨ₂ (boundaryWord_eq_tensor (loopColour o a X) hd')
    (by rw [← ht₂]; rfl)
  have hL := contractLeg_whiskerRight_comp_appIso_inv_eqToHom (B := leg M o (loopColour o a X))
    (legPairing o (loopColour o a X) d) ht₁ ht₂ _ _ (by rw [ht₁]) (by rw [ht₂]) hφ₂ hφ₁
    (eqToHom (boundaryWord_eraseEdge_merged h ho (loopColour o a X) hx))
  -- the vertex of the new face
  have hvb : h.vertEquiv (M'.vert (base' f)) = M.vert (M.flip d) := by
    rw [h.vertEquiv_vert, hx]
    exact (vert_flip_eq_vert_next M d).symm
  have hB : ∀ x, leg M' o' (loopColour o' (fun v => a (h.vertEquiv v))
      (fun e => X (h.edgeMap e))) x = leg M o (loopColour o a X) (ι x) :=
    fun x => leg_loopColour_eraseEdge h ho a X x rfl
  have e₀ : listObj (leg M o (loopColour o a X))
        (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) d) k₁) ⊗
      listObj (leg M o (loopColour o a X))
        (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip d)) k₂) =
      listObj (leg M' o' (loopColour o' (fun v => a (h.vertEquiv v))
          (fun e => X (h.edgeMap e)))) (List.iterate (⇑(M'.rot⁻¹ * M'.flip)) (base' f) k₁) ⊗
        listObj (leg M' o' (loopColour o' (fun v => a (h.vertEquiv v))
          (fun e => X (h.edgeMap e))))
          (List.iterate (⇑(M'.rot⁻¹ * M'.flip)) ((⇑(M'.rot⁻¹ * M'.flip))^[k₁] (base' f)) k₂) := by
    rw [listObj_eq_listObj_map ι hB, listObj_eq_listObj_map ι hB, hl₁, hl₂]
  refine Eq.trans ?_ (dressWord_comp_listMap_eq_contractLeg
    (A₁ := leg M' o' (fun e => X (h.edgeMap e)))
    (P₁ := fun x => ((a (h.vertEquiv (M'.vert x)))ᘁ : C))
    (S₁ := fun x => a (h.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) x))))
    (B₁ := leg M' o' (loopColour o' (fun v => a (h.vertEquiv v)) (fun e => X (h.edgeMap e))))
    (A₂ := leg M o X) (P₂ := fun x => ((a (M.vert x))ᘁ : C))
    (S₂ := fun x => a (M.vert ((M.rot⁻¹ * M.flip) x))) (B₂ := leg M o (loopColour o a X))
    (⇑(M'.rot⁻¹ * M'.flip)) (⇑(M.rot⁻¹ * M.flip))
    (fun x => η_ (a (h.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) x)))) _)
    (fun x => η_ (a (M.vert ((M.rot⁻¹ * M.flip) x))) _)
    (loopConv o' (fun v => a (h.vertEquiv v)) (fun e => X (h.edgeMap e))) (loopConv o a X)
    k₁ k₂ (minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f)) (base' f) d (M.flip d) hl
    (by rw [hN, add_comm, Function.iterate_add_apply])
    (fun m hm => by rw [leg_eraseEdge h ho, hseg₁ m hm])
    (fun m hm => congrArg (fun v => ((a v)ᘁ : C)) (hv₁ m hm))
    (fun m hm => by rw [vertEquiv_vert_next h, hseg₁ m hm])
    (fun m hm h' => coevaluation_comp_eqToHom_vert a (by rw [vertEquiv_vert_next h, hseg₁ m hm]) h')
    (fun m hm => loopConv_eraseEdge h ho a X _ (hseg₁ m hm))
    (fun m hm => by rw [leg_eraseEdge h ho, hseg₂ m hm])
    (fun m hm => congrArg (fun v => ((a v)ᘁ : C)) (hv₂ m hm))
    (fun m hm => by rw [vertEquiv_vert_next h, hseg₂ m hm])
    (fun m hm h' => coevaluation_comp_eqToHom_vert a (by rw [vertEquiv_vert_next h, hseg₂ m hm]) h')
    (fun m hm => loopConv_eraseEdge h ho a X _ (hseg₂ m hm))
    (congrArg a hvb)
    (pivotalCoevaluation (a (h.vertEquiv (M'.vert (base' f)))))
    (eqToHom (congrArg (fun x => ((a (h.vertEquiv (M'.vert x)))ᘁ : C) ⊗
        a (h.vertEquiv (M'.vert (base' f))))
        (Function.iterate_minimalPeriod (f := ⇑(M'.rot⁻¹ * M'.flip)) (x := base' f))) ≫
      ε_ (a (h.vertEquiv (M'.vert (base' f)))) _)
    (eraseEdgeVertex h ho hd hd' hbase X ψ f)
    (pivotalCoevaluation (a (M.vert d)))
    (eqToHom (by rw [hper₁]) ≫ ε_ (a (M.vert d)) ((a (M.vert d))ᘁ : C))
    (ψ (M.face d) ≫ eqToHom (he₁ X))
    (pivotalCoevaluation (a (M.vert (M.flip d))))
    (eqToHom (by rw [hper₂]) ≫ ε_ (a (M.vert (M.flip d))) ((a (M.vert (M.flip d)))ᘁ : C))
    (ψ (M.face (M.flip d)) ≫ eqToHom (he₂ X))
    (legPairing o (loopColour o a X) d) _ (legPairing o X d) _
    (loopConv_tensorHom_loopConv_comp_legPairing o a X d) ?_ ?_ ?_ ?_ e₀).symm
  · rw [eraseEdgeVertex, dif_pos hx]
    refine (congrArg (· ≫ eqToHom e) hL).trans ?_
    exact comp_eqToHom_eqToHom_eqToHom_eq _ _ _ _ _ _ _
      fun s => appIso_inv_comp_eqToHom ι hB hl₁ hl₂ hl s e₀
  · intro h'
    rw [contractLeg_evaluation_coevaluation_eqToHom a (vert_flip_eq_vert_next M d) _
      (congrArg (fun v => ((a v)ᘁ : C)) (vert_flip_eq_vert_next M d))]
    exact pivotalCoevaluation_comp_eqToHom_vert_whiskerRight a hvb _ h'
  · intro h'
    exact eqToHom_whiskerRight_comp_evaluation a hvb _ _ h' _
  · intro h'
    exact contractLeg_evaluation_pivotalEvaluation_eqToHom a (vert_next_flip M d)
      (by rw [hper₁]) _ _ h'
  · intro h'
    exact hX.trans (comp_eqToHom_eqToHom_eq _ _ _ _ _ _
      fun s => appIso_inv_comp_eqToHom ι (leg_eraseEdge h ho X) hl₁ hl₂ hl s h')

/-- Adding loops around the vertices commutes with the erasure of an edge, at the vertex of the
graph in a face that does not meet the erased edge. -/
theorem eraseEdgeVertex_cornerVertex_of_ne (h : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (a : V → C) (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) (f : F')
    (hx : ι (base' f) ≠ (M.rot⁻¹ * M.flip) d)
    (e : boundaryWord M' o' base' (fun e => loopColour o a X (h.edgeMap e)) f =
      boundaryWord M' o' base'
        (loopColour o' (fun v => a (h.vertEquiv v)) (fun e => X (h.edgeMap e))) f) :
    eraseEdgeVertex h ho hd hd' hbase (loopColour o a X)
          (fun f => cornerVertex o base a
            (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f (ψ f)) f ≫ eqToHom e =
      cornerVertex o' base' (fun v => a (h.vertEquiv v))
        (fun d => η_ (a (h.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) d)))) _)
        (fun e => X (h.edgeMap e)) f (eraseEdgeVertex h ho hd hd' hbase X ψ f) := by
  classical
  have hf := (hbase f).resolve_left hx
  have hne₁ : M.face (ι (base' f)) ≠ M.face d := by
    intro h1
    rw [h1, hd] at hf
    exact h.ne_left _ hf.symm
  have hne₂ : M.face (ι (base' f)) ≠ M.face (M.flip d) := by
    intro h1
    rw [h1, hd'] at hf
    exact h.ne_right _ hf.symm
  obtain ⟨hN, hseg⟩ := apply_iterate_eq_of_map_iterate
    (h.map_iterate_faceStep_of_ne (base' f) hne₁ hne₂)
  have hper : (⇑(M.rot⁻¹ * M.flip))^[minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f)]
      (ι (base' f)) = ι (base' f) := by
    rw [hN]
    exact iterate_minimalPeriod
  have hv : ∀ m ≤ minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f),
      h.vertEquiv (M'.vert ((⇑(M'.rot⁻¹ * M'.flip))^[m] (base' f))) =
        M.vert ((⇑(M.rot⁻¹ * M.flip))^[m] (ι (base' f))) := by
    intro m hm
    cases m with
    | zero => rw [Function.iterate_zero, id, Function.iterate_zero, id, h.vertEquiv_vert]
    | succ m =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', vertEquiv_vert_next h,
        hseg m (by omega)]
  have he : ∀ Z : E → C, boundaryWord M o base Z (M.face (ι (base' f))) =
      listObj (leg M o Z) (List.iterate (⇑(M.rot⁻¹ * M.flip)) (ι (base' f))
        (minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f))) := by
    intro Z
    change listObj (leg M o Z) (List.iterate _ (base (M.face (ι (base' f))))
      (minimalPeriod _ (base (M.face (ι (base' f)))))) = _
    rw [hf, hN]
  have hΨ := cornerVertex_eq (o := o) (base := base) a
    (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X (M.face (ι (base' f)))
    (ψ (M.face (ι (base' f)))) hf hN.symm (he X) (by rw [hper]) (he (loopColour o a X)).symm
  have hB : ∀ x, leg M' o' (loopColour o' (fun v => a (h.vertEquiv v))
      (fun e => X (h.edgeMap e))) x = leg M o (loopColour o a X) (ι x) :=
    fun x => leg_loopColour_eraseEdge h ho a X x rfl
  have e₀ : listObj (leg M o (loopColour o a X))
        (List.iterate (⇑(M.rot⁻¹ * M.flip)) (ι (base' f))
          (minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f))) =
      listObj (leg M' o' (loopColour o' (fun v => a (h.vertEquiv v))
          (fun e => X (h.edgeMap e))))
        (List.iterate (⇑(M'.rot⁻¹ * M'.flip)) (base' f)
          (minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f))) := by
    rw [listObj_eq_listObj_map ι hB, map_iterate_eq_iterate hseg]
  refine Eq.trans ?_ (dressWord_comp_listMap_eq_of_orbit
    (A₁ := leg M' o' (fun e => X (h.edgeMap e)))
    (P₁ := fun x => ((a (h.vertEquiv (M'.vert x)))ᘁ : C))
    (S₁ := fun x => a (h.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) x))))
    (B₁ := leg M' o' (loopColour o' (fun v => a (h.vertEquiv v)) (fun e => X (h.edgeMap e))))
    (A₂ := leg M o X) (P₂ := fun x => ((a (M.vert x))ᘁ : C))
    (S₂ := fun x => a (M.vert ((M.rot⁻¹ * M.flip) x))) (B₂ := leg M o (loopColour o a X))
    (⇑(M'.rot⁻¹ * M'.flip)) (⇑(M.rot⁻¹ * M.flip))
    (fun x => η_ (a (h.vertEquiv (M'.vert ((M'.rot⁻¹ * M'.flip) x)))) _)
    (fun x => η_ (a (M.vert ((M.rot⁻¹ * M.flip) x))) _)
    (loopConv o' (fun v => a (h.vertEquiv v)) (fun e => X (h.edgeMap e))) (loopConv o a X)
    (minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) (base' f)) (base' f) (ι (base' f))
    (fun m hm => by rw [leg_eraseEdge h ho, hseg m hm])
    (fun m hm => congrArg (fun v => ((a v)ᘁ : C)) (hv m hm))
    (fun m hm => by rw [vertEquiv_vert_next h, hseg m hm])
    (fun m hm h' => coevaluation_comp_eqToHom_vert a (by rw [vertEquiv_vert_next h, hseg m hm]) h')
    (fun m hm => loopConv_eraseEdge h ho a X _ (hseg m hm))
    (congrArg a (h.vertEquiv_vert (base' f)))
    (pivotalCoevaluation (a (h.vertEquiv (M'.vert (base' f)))))
    (pivotalCoevaluation (a (M.vert (ι (base' f)))))
    (eqToHom (congrArg (fun x => ((a (h.vertEquiv (M'.vert x)))ᘁ : C) ⊗
        a (h.vertEquiv (M'.vert (base' f))))
        (Function.iterate_minimalPeriod (f := ⇑(M'.rot⁻¹ * M'.flip)) (x := base' f))) ≫
      ε_ (a (h.vertEquiv (M'.vert (base' f)))) _)
    (eqToHom (by rw [hper]) ≫ ε_ (a (M.vert (ι (base' f)))) ((a (M.vert (ι (base' f))))ᘁ : C))
    (eraseEdgeVertex h ho hd hd' hbase X ψ f)
    (ψ (M.face (ι (base' f))) ≫ eqToHom (he X))
    ?_ ?_ ?_ e₀).symm
  · rw [eraseEdgeVertex, dif_neg hx, hΨ]
    exact comp_eqToHom_comp_eqToHom_eq _ _ _ _ _
  · intro h'
    exact pivotalCoevaluation_comp_eqToHom_vert a (h.vertEquiv_vert (base' f)) h'
  · intro h'
    exact eqToHom_comp_eqToHom_comp_evaluation a (h.vertEquiv_vert (base' f)) _ h' _
  · intro h'
    rw [eraseEdgeVertex, dif_neg hx]
    exact (comp_eqToHom_eq _ _ _ _).symm

end Merged

section Net

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

omit [Finite D'] in
/-- Two coloured graphs with equal colours of the strands and equal vertices have the same
class. -/
theorem mk_eq_mk_of_eqToHom {X₁ X₂ : E → C} (hX : X₁ = X₂)
    (ψ₁ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X₁ f) (ψ₂ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X₂ f)
    (hψ : ∀ (f : F) (e : boundaryWord M o base X₁ f = boundaryWord M o base X₂ f),
      ψ₁ f ≫ eqToHom e = ψ₂ f) :
    mk k M o base X₁ ψ₁ = mk k M o base X₂ ψ₂ := by
  subst hX
  congr 1
  funext f
  simpa using hψ f rfl

/-- Adding loops around the vertices commutes with the erasure of an edge: the graph with loops
after the edge is erased and the graph after the edge is erased with loops have the same class
in the string-net space. -/
theorem mk_eraseEdgeGraph_graphWithLoops (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (a : V → C) (G : Graph C M o base) :
    mk k M' o' base' (eraseEdgeGraph C h ho hd hd' hbase (graphWithLoops C o base a G)).1
        (eraseEdgeGraph C h ho hd hd' hbase (graphWithLoops C o base a G)).2 =
      mk k M' o' base'
        (graphWithLoops C o' base' (fun v => a (h.vertEquiv v))
          (eraseEdgeGraph C h ho hd hd' hbase G)).1
        (graphWithLoops C o' base' (fun v => a (h.vertEquiv v))
          (eraseEdgeGraph C h ho hd hd' hbase G)).2 := by
  refine mk_eq_mk_of_eqToHom k (funext fun e => (loopColour_eraseEdge h ho a G.1 e).symm) _ _
    fun f e => ?_
  by_cases hx : ι (base' f) = (M.rot⁻¹ * M.flip) d
  · exact eraseEdgeVertex_cornerVertex_of_eq h ho hd hd' hbase a G.1 G.2 f hx e
  · exact eraseEdgeVertex_cornerVertex_of_ne h ho hd hd' hbase a G.1 G.2 f hx e

/-- A linear map of string-net spaces with the values of the erasure of an edge on the classes
of coloured graphs carries the loops around the vertices of the old map to the loops around the
vertices of the new map. -/
theorem comp_loops_of_forall_mk_eraseEdgeGraph (h : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (τ : space k C M o base →ₗ[k] space k C M' o' base')
    (hτ : ∀ X ψ, τ (mk k M o base X ψ) =
      mk k M' o' base' (eraseEdgeGraph C h ho hd hd' hbase ⟨X, ψ⟩).1
        (eraseEdgeGraph C h ho hd hd' hbase ⟨X, ψ⟩).2)
    (a : V → C) :
    τ ∘ₗ loops k M o base a = loops k M' o' base' (fun v => a (h.vertEquiv v)) ∘ₗ τ := by
  refine hom_ext fun X ψ => ?_
  have h1 : ∀ (a : V → C) (G : Graph C M o base), loops k M o base a (mk k M o base G.1 G.2) =
      mk k M o base (graphWithLoops C o base a G).1 (graphWithLoops C o base a G).2 := by
    intro a G
    unfold loops cornerLoops
    rw [lift_mk]
    rfl
  have h2 : ∀ (a : V' → C) (G : Graph C M' o' base'),
      loops k M' o' base' a (mk k M' o' base' G.1 G.2) =
        mk k M' o' base' (graphWithLoops C o' base' a G).1 (graphWithLoops C o' base' a G).2 := by
    intro a G
    unfold loops cornerLoops
    rw [lift_mk]
    rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hτ, h1 a ⟨X, ψ⟩, hτ,
    h2 _ (eraseEdgeGraph C h ho hd hd' hbase ⟨X, ψ⟩)]
  exact mk_eraseEdgeGraph_graphWithLoops k h ho hd hd' hbase a ⟨X, ψ⟩

/-- A linear map of string-net spaces with the values of the erasure of an edge on the classes
of coloured graphs carries a loop around a vertex of the old map to the loop around that vertex
of the new map. -/
theorem comp_loops_loopAt_of_forall_mk_eraseEdgeGraph (h : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
    (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (τ : space k C M o base →ₗ[k] space k C M' o' base')
    (hτ : ∀ X ψ, τ (mk k M o base X ψ) =
      mk k M' o' base' (eraseEdgeGraph C h ho hd hd' hbase ⟨X, ψ⟩).1
        (eraseEdgeGraph C h ho hd hd' hbase ⟨X, ψ⟩).2)
    (p' : V') (X : C) :
    τ ∘ₗ loops k M o base (loopAt (h.vertEquiv p') X) = loops k M' o' base' (loopAt p' X) ∘ₗ τ := by
  rw [comp_loops_of_forall_mk_eraseEdgeGraph k h ho hd hd' hbase τ hτ]
  congr 2
  funext v
  dsimp only [loopAt]
  by_cases hv : v = p'
  · rw [if_pos (congrArg h.vertEquiv hv), if_pos hv]
  · rw [if_neg fun hh => hv (h.vertEquiv.injective hh), if_neg hv]

end Net

end StringNet
