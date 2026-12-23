import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-! # Levelwise discrete simplicial presheaves

A simplicial presheaf `Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ` whose values are discrete simplicial
sets is injectively fibrant, its strict mapping spaces are discrete, and `Map(s, Z)` is a weak
equivalence exactly when `s` induces a bijection on maps into `Z`. This gives fibrant local
objects with more than one point for the localisations of the injective structure. -/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

universe u

namespace CategoryTheory.DiscretePresheaf

/-- The discrete simplicial set on a type: the constant simplicial object. -/
abbrev disc (T : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj T

/-- A map into a discrete simplicial set takes the same value on a simplex and on its faces and
degeneracies. -/
theorem app_map {Y : SSet.{u}} {T : Type u} (φ : Y ⟶ disc T) {m n : SimplexCategoryᵒᵖ}
    (θ : m ⟶ n) (y : Y.obj m) : φ.app n (Y.map θ y) = φ.app m y :=
  NatTrans.naturality_apply φ θ y

/-- A map into a discrete simplicial set is determined by its values on vertices. -/
theorem hom_ext_vertices {Y : SSet.{u}} {T : Type u} {φ ψ : Y ⟶ disc T}
    (h : ∀ y : Y _⦋0⦌, φ.app _ y = ψ.app _ y) : φ = ψ := by
  ext n y
  exact (app_map φ (SimplexCategory.const ⦋0⦌ n.unop 0).op y).symm.trans
    ((h _).trans (app_map ψ _ y))

/-- A map from a standard simplex to a discrete simplicial set is constant. -/
theorem app_stdSimplex {m : ℕ} {T : Type u} (φ : Δ[m] ⟶ disc T) {k : SimplexCategoryᵒᵖ}
    (y : Δ[m].obj k) : φ.app k y = SSet.yonedaEquiv φ := by
  have hy : y = Δ[m].map (SSet.stdSimplex.objEquiv y).op (SSet.yonedaEquiv (𝟙 Δ[m])) := by
    rw [SSet.stdSimplex.map_objEquiv_op_apply, Equiv.symm_apply_apply]; rfl
  rw [hy, app_map, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- The value of a map `Δ[m] ⟶ disc T` does not change when it is restricted to a face. -/
theorem yonedaEquiv_δ_comp {m : ℕ} {T : Type u} (a : Fin (m + 2)) (g : Δ[m + 1] ⟶ disc T) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ a ≫ g) = SSet.yonedaEquiv g := by
  rw [SSet.yonedaEquiv_comp, app_stdSimplex]

/-- Discrete simplicial sets are Kan complexes: the faces of a horn all carry one value, and the
simplex with that value fills it. -/
theorem kanComplex_disc (T : Type u) : SSet.KanComplex (disc T) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨j, hj⟩ := exists_ne i
  have key : ∀ k (hk : k ≠ i), SSet.yonedaEquiv (f k hk) = SSet.yonedaEquiv (f j hj) := by
    intro k hk
    obtain _ | n := n
    · obtain rfl : k = j := by omega
      rfl
    · rcases lt_trichotomy k j with h | rfl | h
      · rw [← yonedaEquiv_δ_comp (j.pred (Fin.ne_zero_of_lt h)) (f k hk),
          ← yonedaEquiv_δ_comp (k.castPred (Fin.ne_last_of_lt h)) (f j hj), hf k j hk hj h]
      · rfl
      · rw [← yonedaEquiv_δ_comp (j.castPred (Fin.ne_last_of_lt h)) (f k hk),
          ← yonedaEquiv_δ_comp (k.pred (Fin.ne_zero_of_lt h)) (f j hj), hf j k hj hk h]
  refine ⟨SSet.yonedaEquiv.symm (show T from SSet.yonedaEquiv (f j hj)), fun k hk => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, key k hk]

/-- A map `A ⊗ Δ[1] ⟶ disc T` takes the same value at the two ends of the cylinder over a
vertex. -/
theorem app_ι₀_eq_app_ι₁ {A : SSet.{u}} {T : Type u} (h : A ⊗ Δ[1] ⟶ disc T) (a : A _⦋0⦌) :
    h.app _ (SSet.ι₀.app _ a) = h.app _ (SSet.ι₁.app _ a) := by
  let z : (A ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
    (A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, SSet.yonedaEquiv (𝟙 Δ[1]))
  have hid : ∀ θ : ⦋0⦌ ⟶ ⦋0⦌, θ = 𝟙 _ := fun θ => by
    ext x
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  have e0 : SSet.ι₀.app _ a = (A ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.δ 1).op z := by
    refine Prod.ext ?_ ?_
    · change a = A.map _ (A.map _ a)
      rw [← Functor.map_comp_apply, ← op_comp, hid (_ ≫ _), op_id, Functor.map_id_apply]
    · ext j; fin_cases j; rfl
  have e1 : SSet.ι₁.app _ a = (A ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.δ 0).op z := by
    refine Prod.ext ?_ ?_
    · change a = A.map _ (A.map _ a)
      rw [← Functor.map_comp_apply, ← op_comp, hid (_ ≫ _), op_id, Functor.map_id_apply]
    · ext j; fin_cases j; rfl
  rw [e0, e1, app_map, app_map]

/-- Homotopic maps into a discrete simplicial set are equal. -/
theorem eq_of_homotopy {A : SSet.{u}} {T : Type u} {f g : A ⟶ disc T} (H : SSet.Homotopy f g) :
    f = g := by
  refine hom_ext_vertices fun a => ?_
  have hf := congrArg (fun φ : A ⟶ disc T => φ.app (op ⦋0⦌) a) H.h₀
  have hg := congrArg (fun φ : A ⟶ disc T => φ.app (op ⦋0⦌) a) H.h₁
  exact hf.symm.trans ((app_ι₀_eq_app_ι₁ H.h a).trans hg)

/-- A weak equivalence can be cancelled on the left of maps into a discrete simplicial set. -/
theorem eq_of_comp_eq {A B : SSet.{u}} {f : A ⟶ B} (hf : SSet.weakEquivalences f) {T : Type u}
    {h h' : B ⟶ disc T} (e : f ≫ h = f ≫ h') : h = h' := by
  obtain ⟨H⟩ := (hf _ (kanComplex_disc T)).2 h h'
    (e ▸ (⟨SSet.RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy (f ≫ h) (f ≫ h))))
  exact eq_of_homotopy H

/-- A map into a discrete simplicial set extends along a weak equivalence. -/
theorem exists_comp_eq {A B : SSet.{u}} {f : A ⟶ B} (hf : SSet.weakEquivalences f) {T : Type u}
    (g : A ⟶ disc T) : ∃ h : B ⟶ disc T, f ≫ h = g := by
  obtain ⟨h, ⟨H⟩⟩ := (hf _ (kanComplex_disc T)).1 g
  exact ⟨h, eq_of_homotopy H⟩

section Fibrant

universe v w

variable {J : Type u} [Category.{v} J]

/-- A levelwise discrete simplicial presheaf is injectively fibrant: against a levelwise trivial
cofibration a lift exists at each object, because a map into a discrete simplicial set extends
along a weak equivalence, and the lifts are natural because the extension is unique. -/
theorem injectiveFibrations_disc (Z₀ : J ⥤ Type w) :
    SimplicialPresheaf.injectiveFibrations J
      (terminal.from (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ)) := by
  intro A B i hi
  refine ⟨fun {f g} sq => ?_⟩
  have hw : ∀ j, SSet.weakEquivalences (i.app j) := hi.2
  choose l hl using fun j => exists_comp_eq (hw j) (T := Z₀.obj j) (f.app j)
  let L : B ⟶ Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ :=
    { app := l
      naturality j j' θ := by
        refine eq_of_comp_eq (hw j) (T := Z₀.obj j') ?_
        rw [← Category.assoc, ← i.naturality, Category.assoc, hl j', f.naturality,
          ← Category.assoc, hl j] }
  exact ⟨⟨{ l := L, fac_left := NatTrans.ext (funext hl), fac_right := terminal.hom_ext _ _ }⟩⟩

end Fibrant

section SimplicialHom

variable {X : SSet.{u}} {T : Type u}

/-- A simplex `g` of the simplicial hom `Hom(X, disc T)`, read at an operator `a : n ⟶ k` and a
`k`-simplex of `X`, is its reading at a vertex of that simplex. -/
theorem homObj_app_vertex {n k : SimplexCategoryᵒᵖ}
    (g : (EnrichedCategory.Hom (V := SSet.{u}) X (disc T)).obj n) (a : n ⟶ k) (ξ : X.obj k) :
    g.app k a ξ = g.app (op ⦋0⦌) (a ≫ (SimplexCategory.const ⦋0⦌ k.unop 0).op)
      (X.map (SimplexCategory.const ⦋0⦌ k.unop 0).op ξ) :=
  (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ k.unop 0).op a) ξ).symm

/-- At the vertices of `X`, a simplex of `Hom(X, disc T)` does not see which vertex of `Δ[n]` it
is read at: the edge from the vertex `0` to any other vertex joins the two readings. -/
theorem homObj_app_zero {m : ℕ}
    (g : (EnrichedCategory.Hom (V := SSet.{u}) X (disc T)).obj (op ⦋m⦌))
    (a : op ⦋m⦌ ⟶ op ⦋0⦌) (η : X.obj (op ⦋0⦌)) :
    g.app (op ⦋0⦌) a η = g.app (op ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op η := by
  let i : Fin (m + 1) := a.unop.toOrderHom 0
  let e : op ⦋m⦌ ⟶ op ⦋1⦌ := (SimplexCategory.mkOfLe 0 i (Fin.zero_le i)).op
  let ζ : X.obj (op ⦋1⦌) := X.map (SimplexCategory.σ (0 : Fin 1)).op η
  have hζ : ∀ j : Fin 2, X.map (SimplexCategory.δ j).op ζ = η := fun j => by
    change X.map _ (X.map _ η) = η
    rw [← Functor.map_comp_apply, ← op_comp]
    have : SimplexCategory.δ j ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 _ := by
      ext x
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    rw [this, op_id, Functor.map_id_apply]
  have h1 : e ≫ (SimplexCategory.δ (1 : Fin 2)).op = (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op :=
    congrArg Quiver.Hom.op (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  have h0 : e ≫ (SimplexCategory.δ (0 : Fin 2)).op = a :=
    Quiver.Hom.unop_inj (SimplexCategory.Hom.ext_zero_left _ _ rfl)
  have n1 := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ (1 : Fin 2)).op e) ζ
  have n0 := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ (0 : Fin 2)).op e) ζ
  have n1' : g.app (op ⦋0⦌) (e ≫ (SimplexCategory.δ (1 : Fin 2)).op)
      (X.map (SimplexCategory.δ (1 : Fin 2)).op ζ) = g.app (op ⦋1⦌) e ζ := n1
  have n0' : g.app (op ⦋0⦌) (e ≫ (SimplexCategory.δ (0 : Fin 2)).op)
      (X.map (SimplexCategory.δ (0 : Fin 2)).op ζ) = g.app (op ⦋1⦌) e ζ := n0
  rw [h1, hζ] at n1'
  rw [h0, hζ] at n0'
  exact n0'.trans n1'.symm

/-- A simplex of the simplicial hom `Hom(X, disc T)` gives one and the same map `X_k → T` at
all operators `n ⟶ k`. -/
theorem homObj_app_eq {n k : SimplexCategoryᵒᵖ}
    (g : (EnrichedCategory.Hom (V := SSet.{u}) X (disc T)).obj n) (a b : n ⟶ k) :
    g.app k a = g.app k b := by
  induction n using Opposite.rec with | _ n => ?_
  induction n using SimplexCategory.rec with | _ m => ?_
  ext ξ
  exact (homObj_app_vertex g a ξ).trans (((homObj_app_zero g _ _).trans
    (homObj_app_zero g _ _).symm).trans (homObj_app_vertex g b ξ).symm)

/-- In the simplicial hom `Hom(X, disc T)` any two operators `n ⟶ k` act in the same way. -/
theorem homObj_map_eq {n k : SimplexCategoryᵒᵖ}
    (g : (EnrichedCategory.Hom (V := SSet.{u}) X (disc T)).obj n) (φ ψ : n ⟶ k) :
    (EnrichedCategory.Hom (V := SSet.{u}) X (disc T)).map φ g =
      (EnrichedCategory.Hom (V := SSet.{u}) X (disc T)).map ψ g :=
  Functor.functorHom_ext fun _ f => homObj_app_eq g (φ ≫ f) (ψ ≫ f)

end SimplicialHom

section Constant

/-- A simplicial set in which any two operators `n ⟶ k` act in the same way, so that every
simplex is the degeneracy of each of its vertices (a simplicial set isomorphic to a discrete
one). -/
def IsLevelwiseConstant (E : SSet.{u}) : Prop :=
  ∀ ⦃n k : SimplexCategoryᵒᵖ⦄ (x : E.obj n) (φ ψ : n ⟶ k), E.map φ x = E.map ψ x

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem weakEquivalences_of_isIso {E E' : SSet.{u}} (f : E ⟶ E') [IsIso f] :
    SSet.weakEquivalences f := by
  intro Z _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' ⟨H⟩ => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  · have H' : SSet.Homotopy (inv f ≫ f ≫ h) (inv f ≫ f ≫ h') :=
      { h := inv f ▷ Δ[1] ≫ H.h
        h₀ := by rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]; rfl
        h₁ := by rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]; rfl
        rel := by
          ext n ⟨⟨x, hx⟩, _⟩
          simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx }
    rw [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc] at H'
    exact ⟨H'⟩

/-- In a levelwise constant simplicial set a simplex is recovered from its vertex `0`. -/
theorem IsLevelwiseConstant.map_vertex {E : SSet.{u}} (hE : IsLevelwiseConstant E)
    {n : SimplexCategoryᵒᵖ} (x : E.obj n) :
    E.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (E.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x) = x := by
  rw [← Functor.map_comp_apply, hE x _ (𝟙 n), Functor.map_id_apply]

/-- A map of levelwise constant simplicial sets that is bijective on vertices is bijective on
simplices of every dimension. -/
theorem IsLevelwiseConstant.bijective_app {E E' : SSet.{u}} (hE : IsLevelwiseConstant E)
    (hE' : IsLevelwiseConstant E') (f : E ⟶ E')
    (h0 : Function.Bijective (f.app (op ⦋0⦌))) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective (f.app n) := by
  constructor
  · intro x y hxy
    have h : f.app (op ⦋0⦌) (E.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x) =
        f.app (op ⦋0⦌) (E.map (SimplexCategory.const ⦋0⦌ n.unop 0).op y) := by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxy]
    rw [← hE.map_vertex x, ← hE.map_vertex y, h0.1 h]
  · intro y
    obtain ⟨x, hx⟩ := h0.2 (E'.map (SimplexCategory.const ⦋0⦌ n.unop 0).op y)
    refine ⟨E.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x, ?_⟩
    rw [NatTrans.naturality_apply, hx, hE'.map_vertex]

/-- A map of levelwise constant simplicial sets that is bijective on vertices is an
isomorphism. -/
theorem IsLevelwiseConstant.isIso {E E' : SSet.{u}} (hE : IsLevelwiseConstant E)
    (hE' : IsLevelwiseConstant E') (f : E ⟶ E')
    (h0 : Function.Bijective (f.app (op ⦋0⦌))) : IsIso f := by
  have : ∀ n, IsIso (f.app n) := fun n =>
    (isIso_iff_bijective _).2 (hE.bijective_app hE' f h0 n)
  exact NatIso.isIso_of_isIso_app f

/-- The map from a levelwise constant simplicial set to the discrete simplicial set on its
vertices, sending a simplex to its vertex `0`. -/
def IsLevelwiseConstant.toDisc {E : SSet.{u}} (hE : IsLevelwiseConstant E) :
    E ⟶ disc (E _⦋0⦌) where
  app n := TypeCat.ofHom fun x => E.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x
  naturality n k θ := by
    ext x
    change E.map _ (E.map θ x) = E.map _ x
    rw [← Functor.map_comp_apply]
    exact hE x _ _

/-- On vertices, `toDisc` is the identity. -/
theorem IsLevelwiseConstant.toDisc_app_zero {E : SSet.{u}} (hE : IsLevelwiseConstant E)
    (x : E _⦋0⦌) : hE.toDisc.app (op ⦋0⦌) x = x := by
  change E.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- A weak equivalence of levelwise constant simplicial sets is bijective on vertices: the map
to the discrete set of vertices of the source extends along it, and the set of vertices in the
image cannot be told from the whole target by a map into a discrete simplicial set. -/
theorem IsLevelwiseConstant.bijective_of_weakEquivalences {E E' : SSet.{u}}
    (hE : IsLevelwiseConstant E) (hE' : IsLevelwiseConstant E') (f : E ⟶ E')
    (hf : SSet.weakEquivalences f) : Function.Bijective (f.app (op ⦋0⦌)) := by
  constructor
  · intro x y hxy
    obtain ⟨h, hh⟩ := exists_comp_eq hf hE.toDisc
    have hx := congrArg (fun φ : E ⟶ disc (E _⦋0⦌) => φ.app (op ⦋0⦌) x) hh
    have hy := congrArg (fun φ : E ⟶ disc (E _⦋0⦌) => φ.app (op ⦋0⦌) y) hh
    have hx' : h.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = hE.toDisc.app (op ⦋0⦌) x := hx
    have hy' : h.app (op ⦋0⦌) (f.app (op ⦋0⦌) y) = hE.toDisc.app (op ⦋0⦌) y := hy
    rw [hE.toDisc_app_zero] at hx' hy'
    rw [← hx', ← hy', hxy]
  · intro y
    let t : E' _⦋0⦌ → ULift.{u} Prop := fun z => ⟨z ∈ Set.range (f.app (op ⦋0⦌))⟩
    let χ₁ : E' ⟶ disc (ULift.{u} Prop) :=
      hE'.toDisc ≫ (Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom t)
    let χ₂ : E' ⟶ disc (ULift.{u} Prop) :=
      hE'.toDisc ≫ (Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom fun _ => ⟨True⟩)
    have e : f ≫ χ₁ = f ≫ χ₂ := by
      refine hom_ext_vertices fun x => ?_
      change t (hE'.toDisc.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) = ⟨True⟩
      rw [hE'.toDisc_app_zero]
      exact congrArg ULift.up (propext ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩)
    have hy := congrArg (fun φ : E' ⟶ disc (ULift.{u} Prop) => (φ.app (op ⦋0⦌) y).down)
      (eq_of_comp_eq hf e)
    have hy' : (t (hE'.toDisc.app (op ⦋0⦌) y)).down = True := hy
    rw [hE'.toDisc_app_zero] at hy'
    exact hy'.mpr trivial

end Constant

section Pushout

variable {C : Type*} [Category* C]

/-- Precomposition with a map `t` out of a pushout is a bijection on maps into `Z` as soon as
maps into `Z` are determined by, and can be glued from, their restrictions along the two legs. -/
theorem bijective_comp_of_pushout {Ya Yb Ye Yn Z : C} (iu : Ye ⟶ Ya) (iv : Ye ⟶ Yb)
    [HasPushout iu iv] (t : pushout iu iv ⟶ Yn)
    (hinj : ∀ φ φ' : Yn ⟶ Z, pushout.inl iu iv ≫ t ≫ φ = pushout.inl iu iv ≫ t ≫ φ' →
      pushout.inr iu iv ≫ t ≫ φ = pushout.inr iu iv ≫ t ≫ φ' → φ = φ')
    (hsurj : ∀ (α : Ya ⟶ Z) (β : Yb ⟶ Z), iu ≫ α = iv ≫ β →
      ∃ φ : Yn ⟶ Z, pushout.inl iu iv ≫ t ≫ φ = α ∧ pushout.inr iu iv ≫ t ≫ φ = β) :
    Function.Bijective fun φ : Yn ⟶ Z => t ≫ φ := by
  constructor
  · intro φ φ' h
    exact hinj φ φ' (congrArg (pushout.inl iu iv ≫ ·) h) (congrArg (pushout.inr iu iv ≫ ·) h)
  · intro θ
    obtain ⟨φ, h1, h2⟩ := hsurj (pushout.inl iu iv ≫ θ) (pushout.inr iu iv ≫ θ)
      (by rw [← Category.assoc, pushout.condition, Category.assoc])
    exact ⟨φ, pushout.hom_ext h1 h2⟩

/-- Precomposition with a map `t` out of a pushout is a bijection on maps into `Z` when
precomposition with its first leg is, and precomposition with the second map of the span is
injective. -/
theorem bijective_comp_of_pushout_of_bijective {Ya Yb Ye Yn Z : C} (iu : Ye ⟶ Ya)
    (iv : Ye ⟶ Yb) [HasPushout iu iv] (t : pushout iu iv ⟶ Yn)
    (hL : Function.Bijective fun φ : Yn ⟶ Z => (pushout.inl iu iv ≫ t) ≫ φ)
    (hv : Function.Injective fun β : Yb ⟶ Z => iv ≫ β) :
    Function.Bijective fun φ : Yn ⟶ Z => t ≫ φ := by
  refine bijective_comp_of_pushout iu iv t (fun φ φ' h _ => hL.1 ?_) fun α β hαβ => ?_
  · simpa only [Category.assoc] using h
  · obtain ⟨φ, hφ⟩ := hL.2 α
    have hφ' : pushout.inl iu iv ≫ t ≫ φ = α := by simpa only [Category.assoc] using hφ
    refine ⟨φ, hφ', hv ?_⟩
    change iv ≫ pushout.inr iu iv ≫ t ≫ φ = iv ≫ β
    rw [← pushout.condition_assoc, hφ', hαβ]

end Pushout

section Connected

/-- Every map from the simplicial set to a discrete one takes a single value on vertices (the
simplicial set is connected or empty). -/
def HasConstantMaps (X : SSet.{u}) : Prop :=
  ∀ ⦃T : Type u⦄ (g : X ⟶ disc T) (x y : X _⦋0⦌), g.app _ x = g.app _ y

/-- Standard simplices are connected. -/
theorem hasConstantMaps_stdSimplex (m : ℕ) : HasConstantMaps (Δ[m] : SSet.{u}) :=
  fun _ g x y => (app_stdSimplex g x).trans (app_stdSimplex g y).symm

/-- The nerve of the walking isomorphism is connected: it has two vertices, joined by an edge. -/
theorem hasConstantMaps_coherentIso : HasConstantMaps SSet.coherentIso.{u} := by
  have key : ∀ ⦃T : Type u⦄ (g : SSet.coherentIso.{u} ⟶ disc T) (x : SSet.coherentIso.{u} _⦋0⦌),
      g.app _ x = g.app _ SSet.coherentIso.x₀ := by
    intro T g x
    have h1 : g.app _ SSet.coherentIso.x₁ = g.app _ SSet.coherentIso.hom.edge :=
      (congrArg (fun z => g.app _ z) SSet.coherentIso.hom.tgt_eq.symm).trans
        (app_map g (SimplexCategory.δ 0).op _)
    have h0 : g.app _ SSet.coherentIso.x₀ = g.app _ SSet.coherentIso.hom.edge :=
      (congrArg (fun z => g.app _ z) SSet.coherentIso.hom.src_eq.symm).trans
        (app_map g (SimplexCategory.δ 1).op _)
    have hw : ∀ w : WalkingIso.{u}, w = WalkingIso.zero ∨ w = WalkingIso.one := by
      intro w
      induction w
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hw ((show ComposableArrows WalkingIso.{u} 0 from x).obj 0) with h | h
    · exact congrArg (fun z => g.app _ z)
        (show x = SSet.coherentIso.x₀ from ComposableArrows.ext₀ h)
    · exact (congrArg (fun z => g.app _ z)
        (show x = SSet.coherentIso.x₁ from ComposableArrows.ext₀ h)).trans (h1.trans h0.symm)
  exact fun T g x y => (key g x).trans (key g y).symm

/-- A map between connected simplicial sets, the first with a vertex, induces a bijection on
maps into a discrete simplicial set. -/
theorem bijective_comp_of_hasConstantMaps {X X' : SSet.{u}} (i : X ⟶ X') (x : X _⦋0⦌)
    (hX : HasConstantMaps X) (hX' : HasConstantMaps X') (T : Type u) :
    Function.Bijective fun α : X' ⟶ disc T => i ≫ α := by
  constructor
  · intro α α' h
    refine hom_ext_vertices fun y => ?_
    have hx : α.app _ (i.app _ x) = α'.app _ (i.app _ x) :=
      congrArg (fun β : X ⟶ disc T => β.app _ x) h
    exact (hX' α y (i.app _ x)).trans (hx.trans (hX' α' (i.app _ x) y))
  · intro β
    refine ⟨SSet.const (Y := disc T) (β.app _ x), hom_ext_vertices fun y => ?_⟩
    exact hX β x y

end Connected

section MappingSpace

variable {J : Type u} [SmallCategory J]

/-- Two simplices of a strict mapping space `Map(A, Z)` with the same components are equal. -/
theorem mappingSpace_ext {A Z : J ⥤ SSet.{u}} {n : SimplexCategoryᵒᵖ}
    {p q : (SimplicialPresheaf.mappingSpace A Z).obj n}
    (h : ∀ j, (end_.π (Enriched.FunctorCategory.diagram SSet.{u} A Z) j).app n p =
      (end_.π (Enriched.FunctorCategory.diagram SSet.{u} A Z) j).app n q) : p = q := by
  induction n using Opposite.rec with | _ n => ?_
  apply SSet.yonedaEquiv.symm.injective
  refine end_.hom_ext fun j => ?_
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h j]

/-- The strict mapping space into a levelwise discrete simplicial presheaf is levelwise
constant. -/
theorem isLevelwiseConstant_mappingSpace (A : J ⥤ SSet.{u}) (Z₀ : J ⥤ Type u) :
    IsLevelwiseConstant
      (SimplicialPresheaf.mappingSpace A (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ)) := by
  intro n k x φ ψ
  refine mappingSpace_ext fun j => ?_
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact homObj_map_eq _ φ ψ

/-- Vertices of the strict mapping space `Map(A, Z)` are the maps `A ⟶ Z`. -/
def vertexEquiv (A Z : J ⥤ SSet.{u}) :
    (A ⟶ Z) ≃ (SimplicialPresheaf.mappingSpace A Z) _⦋0⦌ :=
  (Enriched.FunctorCategory.homEquiv SSet.{u}).trans (SSet.unitHomEquiv _)

/-- On vertices, `Map(s, Z)` is precomposition with `s`. -/
theorem mappingSpacePrecomp_vertexEquiv {A B : J ⥤ SSet.{u}} (s : A ⟶ B) (Z : J ⥤ SSet.{u})
    (φ : B ⟶ Z) :
    (SimplicialPresheaf.mappingSpacePrecomp s Z).app _ (vertexEquiv B Z φ) =
      vertexEquiv A Z (s ≫ φ) := by
  have key : Enriched.FunctorCategory.homEquiv SSet.{u} (s ≫ φ) =
      Enriched.FunctorCategory.homEquiv SSet.{u} φ ≫
        SimplicialPresheaf.mappingSpacePrecomp s Z := by
    rw [Enriched.FunctorCategory.homEquiv_comp, SimplicialPresheaf.mappingSpacePrecomp,
      tensorHom_def', Category.assoc, leftUnitor_inv_naturality_assoc]
  change _ = (Enriched.FunctorCategory.homEquiv SSet.{u} (s ≫ φ)).app _ PUnit.unit
  rw [key]
  rfl

/-- `Map(s, Z)` is bijective on vertices exactly when precomposition with `s` is a bijection on
maps into `Z`. -/
theorem bijective_mappingSpacePrecomp_app_zero_iff {A B : J ⥤ SSet.{u}} (s : A ⟶ B)
    (Z : J ⥤ SSet.{u}) :
    Function.Bijective ((SimplicialPresheaf.mappingSpacePrecomp s Z).app (op ⦋0⦌)) ↔
      Function.Bijective fun φ : B ⟶ Z => s ≫ φ := by
  have h : (fun φ : B ⟶ Z => s ≫ φ) = (vertexEquiv A Z).symm ∘
      (fun x => (SimplicialPresheaf.mappingSpacePrecomp s Z).app (op ⦋0⦌) x) ∘
        vertexEquiv B Z := by
    funext φ
    simp only [Function.comp_apply, mappingSpacePrecomp_vertexEquiv, Equiv.symm_apply_apply]
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]

/-- For a levelwise discrete `Z`, the map `Map(s, Z)` is an isomorphism as soon as precomposition
with `s` is a bijection on maps into `Z`. -/
theorem isIso_mappingSpacePrecomp {A B : J ⥤ SSet.{u}} (s : A ⟶ B) (Z₀ : J ⥤ Type u)
    (h : Function.Bijective fun φ : B ⟶ Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ φ) :
    IsIso (SimplicialPresheaf.mappingSpacePrecomp s (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ)) :=
  (isLevelwiseConstant_mappingSpace B Z₀).isIso (isLevelwiseConstant_mappingSpace A Z₀) _
    ((bijective_mappingSpacePrecomp_app_zero_iff s _).2 h)

/-- For a levelwise discrete `Z`, the map `Map(s, Z)` is a weak equivalence exactly when
precomposition with `s` is a bijection on maps into `Z`. -/
theorem weakEquivalences_mappingSpacePrecomp_iff {A B : J ⥤ SSet.{u}} (s : A ⟶ B)
    (Z₀ : J ⥤ Type u) :
    SSet.weakEquivalences
        (SimplicialPresheaf.mappingSpacePrecomp s (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ)) ↔
      Function.Bijective fun φ : B ⟶ Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ φ := by
  constructor
  · intro hw
    exact (bijective_mappingSpacePrecomp_app_zero_iff s _).1
      ((isLevelwiseConstant_mappingSpace B Z₀).bijective_of_weakEquivalences
        (isLevelwiseConstant_mappingSpace A Z₀) _ hw)
  · intro h
    have := isIso_mappingSpacePrecomp s Z₀ h
    exact weakEquivalences_of_isIso _

/-- Maps between levelwise discrete simplicial presheaves are the maps between the presheaves of
sets: the constant functor `Type ⥤ SSet` is fully faithful. -/
def discHomEquiv (A₀ Z₀ : J ⥤ Type u) :
    (A₀ ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ) ≃
      (A₀ ⟶ Z₀) where
  toFun φ :=
    { app j := (φ.app j).app (op ⦋0⦌)
      naturality j j' f := congrArg (fun ψ : disc (A₀.obj j) ⟶ disc (Z₀.obj j') =>
        ψ.app (op ⦋0⦌)) (φ.naturality f) }
  invFun α := Functor.whiskerRight α (Functor.const SimplexCategoryᵒᵖ)
  left_inv φ := by
    ext j n a
    exact app_map (φ.app j) (SimplexCategory.const ⦋0⦌ n.unop 0).op a
  right_inv α := rfl

/-- `discHomEquiv` turns precomposition with a levelwise discrete map into precomposition. -/
theorem discHomEquiv_comp {A₀ B₀ Z₀ : J ⥤ Type u} (σ : A₀ ⟶ B₀)
    (φ : B₀ ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ) :
    discHomEquiv A₀ Z₀ (Functor.whiskerRight σ (Functor.const SimplexCategoryᵒᵖ) ≫ φ) =
      σ ≫ discHomEquiv B₀ Z₀ φ :=
  rfl

/-- For a map `σ` of presheaves of sets made levelwise discrete, precomposition is a bijection on
maps into a levelwise discrete `Z` exactly when precomposition with `σ` is a bijection on maps of
presheaves of sets into `Z₀`. -/
theorem bijective_whiskerRight_comp_iff {A₀ B₀ : J ⥤ Type u} (σ : A₀ ⟶ B₀) (Z₀ : J ⥤ Type u) :
    Function.Bijective (fun φ : B₀ ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
        Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ =>
        Functor.whiskerRight σ (Functor.const SimplexCategoryᵒᵖ) ≫ φ) ↔
      Function.Bijective fun α : B₀ ⟶ Z₀ => σ ≫ α := by
  have h : (fun α : B₀ ⟶ Z₀ => σ ≫ α) = discHomEquiv A₀ Z₀ ∘
      (fun φ : B₀ ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ =>
        Functor.whiskerRight σ (Functor.const SimplexCategoryᵒᵖ) ≫ φ) ∘
          (discHomEquiv B₀ Z₀).symm := by
    funext α
    simp only [Function.comp_apply, discHomEquiv_comp, Equiv.apply_symm_apply]
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]

/-- For a map `σ` of presheaves of sets made levelwise discrete and a levelwise discrete `Z`, the
map `Map(σ, Z)` is a weak equivalence exactly when precomposition with `σ` is a bijection on
maps of presheaves of sets into `Z₀`. -/
theorem weakEquivalences_mappingSpacePrecomp_whiskerRight_iff {A₀ B₀ : J ⥤ Type u} (σ : A₀ ⟶ B₀)
    (Z₀ : J ⥤ Type u) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp
        (Functor.whiskerRight σ (Functor.const SimplexCategoryᵒᵖ))
        (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ)) ↔
      Function.Bijective fun α : B₀ ⟶ Z₀ => σ ≫ α := by
  rw [weakEquivalences_mappingSpacePrecomp_iff, bijective_whiskerRight_comp_iff]

/-- The Yoneda lemma for levelwise discrete presheaves: maps from the levelwise discrete
representable at `x` to a levelwise discrete `Z` are the elements of `Z₀(x)`. -/
def reprHomEquiv (x : J) (Z₀ : J ⥤ Type u) :
    (coyoneda.obj (op x) ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ) ≃ Z₀.obj x :=
  (discHomEquiv _ _).trans coyonedaEquiv

/-- Under the Yoneda lemma, precomposition with the map of representables of `f` is `Z₀(f)`. -/
theorem reprHomEquiv_comp {x' x : J} (f : x' ⟶ x) (Z₀ : J ⥤ Type u)
    (φ : coyoneda.obj (op x') ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ) :
    reprHomEquiv x Z₀
        (Functor.whiskerRight (coyoneda.map f.op) (Functor.const SimplexCategoryᵒᵖ) ≫ φ) =
      Z₀.map f (reprHomEquiv x' Z₀ φ) := by
  have h := NatTrans.naturality_apply (discHomEquiv _ _ φ) f (𝟙 x')
  simpa [reprHomEquiv, discHomEquiv_comp, coyonedaEquiv] using h

/-- Precomposition with the map of levelwise discrete representables of `f : x' ⟶ x` is a
bijection on maps into a levelwise discrete `Z` exactly when `Z₀(f)` is a bijection. -/
theorem bijective_whiskerRight_coyoneda_comp_iff {x' x : J} (f : x' ⟶ x) (Z₀ : J ⥤ Type u) :
    Function.Bijective (fun φ : coyoneda.obj (op x') ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
        Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ =>
        Functor.whiskerRight (coyoneda.map f.op) (Functor.const SimplexCategoryᵒᵖ) ≫ φ) ↔
      Function.Bijective (Z₀.map f) := by
  have h : (fun φ : coyoneda.obj (op x') ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
        Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ =>
        Functor.whiskerRight (coyoneda.map f.op) (Functor.const SimplexCategoryᵒᵖ) ≫ φ) =
      (reprHomEquiv x Z₀).symm ∘ (fun z => Z₀.map f z) ∘ reprHomEquiv x' Z₀ := by
    funext φ
    simp only [Function.comp_apply, ← reprHomEquiv_comp, Equiv.symm_apply_apply]
  rw [h, Equiv.comp_bijective, Equiv.bijective_comp]

/-- For a morphism `f : x' ⟶ x` of the index category and a levelwise discrete `Z`, the map
`Map(Y_f, Z)` out of the map of levelwise discrete representables is a weak equivalence exactly
when `Z₀(f)` is a bijection. -/
theorem weakEquivalences_mappingSpacePrecomp_coyoneda_iff {x' x : J} (f : x' ⟶ x)
    (Z₀ : J ⥤ Type u) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp
        (Functor.whiskerRight (coyoneda.map f.op) (Functor.const SimplexCategoryᵒᵖ))
        (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ)) ↔
      Function.Bijective (Z₀.map f) := by
  rw [weakEquivalences_mappingSpacePrecomp_iff, bijective_whiskerRight_coyoneda_comp_iff]

/-- The initial simplicial presheaf has no simplices. -/
theorem isEmpty_initial_obj (j : J) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (((⊥_ (J ⥤ SSet.{u})).obj j).obj n) :=
  ⟨fun e => PEmpty.elim (show PEmpty.{u + 1} from
    ((initial.to ((Functor.const J).obj (disc PEmpty.{u + 1}))).app j).app n e)⟩

/-- The map of simplicial presheaves into the constant levelwise discrete presheaf at `T` with
the single value `t`. -/
def constHom (B : J ⥤ SSet.{u}) {T : Type u} (t : T) :
    B ⟶ (Functor.const J).obj T ⋙ Functor.const SimplexCategoryᵒᵖ where
  app _ := SSet.const (Y := disc T) t
  naturality _ _ _ := rfl

/-- If the source of `s : A ⟶ B` has no simplices and `B` has a vertex somewhere, then `Map(s, Z)`
is not a weak equivalence for `Z` constant at a type with two distinct elements: the two constant
maps `B ⟶ Z` agree on `A`. -/
theorem not_weakEquivalences_mappingSpacePrecomp_of_isEmpty {A B : J ⥤ SSet.{u}} (s : A ⟶ B)
    (hA : ∀ j n, IsEmpty ((A.obj j).obj n)) {j₀ : J} (b : (B.obj j₀) _⦋0⦌) {T : Type u}
    {t₁ t₂ : T} (ht : t₁ ≠ t₂) :
    ¬ SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp s
      ((Functor.const J).obj T ⋙ Functor.const SimplexCategoryᵒᵖ)) := by
  intro hw
  have hinj := ((weakEquivalences_mappingSpacePrecomp_iff s ((Functor.const J).obj T)).1 hw).1
  have e : s ≫ constHom B t₁ = s ≫ constHom B t₂ := by
    ext j n a
    exact (hA j n).elim a
  have h := congrArg (fun φ : B ⟶ (Functor.const J).obj T ⋙ Functor.const SimplexCategoryᵒᵖ =>
    (φ.app j₀).app (op ⦋0⦌) b) (hinj e)
  exact ht h

/-- Every levelwise discrete constant presheaf sees a map of levelwise discrete representables
as a weak equivalence. -/
theorem weakEquivalences_mappingSpacePrecomp_coyoneda_const {x' x : J} (f : x' ⟶ x)
    (T : Type u) :
    SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp
      (Functor.whiskerRight (coyoneda.map f.op) (Functor.const SimplexCategoryᵒᵖ))
      ((Functor.const J).obj T ⋙ Functor.const SimplexCategoryᵒᵖ)) :=
  (weakEquivalences_mappingSpacePrecomp_coyoneda_iff f ((Functor.const J).obj T)).2
    Function.bijective_id

/-- A map `t : Y_a ⊔_{Y_e} Y_b ⟶ Y_n` from a pushout of levelwise discrete representables, with
legs the maps of `cL : n ⟶ a` and `cR : n ⟶ b`, induces a bijection on maps into a levelwise
discrete `Z` as soon as `Z₀(n) → Z₀(a) ×_{Z₀(e)} Z₀(b)` is a bijection. -/
theorem bijective_comp_of_pushout_repr {a b e n : J} (u : a ⟶ e) (v : b ⟶ e) (cL : n ⟶ a)
    (cR : n ⟶ b)
    (t : pushout (Functor.whiskerRight (coyoneda.map u.op) (Functor.const SimplexCategoryᵒᵖ))
        (Functor.whiskerRight (coyoneda.map v.op) (Functor.const SimplexCategoryᵒᵖ)) ⟶
      coyoneda.obj (op n) ⋙ Functor.const SimplexCategoryᵒᵖ)
    (hL : pushout.inl _ _ ≫ t =
      Functor.whiskerRight (coyoneda.map cL.op) (Functor.const SimplexCategoryᵒᵖ))
    (hR : pushout.inr _ _ ≫ t =
      Functor.whiskerRight (coyoneda.map cR.op) (Functor.const SimplexCategoryᵒᵖ))
    (Z₀ : J ⥤ Type u)
    (hinj : ∀ g g' : Z₀.obj n, Z₀.map cL g = Z₀.map cL g' → Z₀.map cR g = Z₀.map cR g' → g = g')
    (hsurj : ∀ (p : Z₀.obj a) (q : Z₀.obj b), Z₀.map u p = Z₀.map v q →
      ∃ g : Z₀.obj n, Z₀.map cL g = p ∧ Z₀.map cR g = q) :
    Function.Bijective fun φ : coyoneda.obj (op n) ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ => t ≫ φ := by
  refine bijective_comp_of_pushout _ _ t (fun φ φ' h1 h2 => ?_) fun α β hαβ => ?_
  · rw [← Category.assoc, ← Category.assoc, hL] at h1
    rw [← Category.assoc, ← Category.assoc, hR] at h2
    have e1 := congrArg (reprHomEquiv a Z₀) h1
    have e2 := congrArg (reprHomEquiv b Z₀) h2
    rw [reprHomEquiv_comp, reprHomEquiv_comp] at e1 e2
    exact (reprHomEquiv n Z₀).injective (hinj _ _ e1 e2)
  · have e := congrArg (reprHomEquiv e Z₀) hαβ
    rw [reprHomEquiv_comp, reprHomEquiv_comp] at e
    obtain ⟨g, hg1, hg2⟩ := hsurj _ _ e
    refine ⟨(reprHomEquiv n Z₀).symm g, ?_, ?_⟩
    · rw [← Category.assoc, hL]
      apply (reprHomEquiv a Z₀).injective
      rw [reprHomEquiv_comp, Equiv.apply_symm_apply, hg1]
    · rw [← Category.assoc, hR]
      apply (reprHomEquiv b Z₀).injective
      rw [reprHomEquiv_comp, Equiv.apply_symm_apply, hg2]

/-- The map from the initial presheaf to the levelwise discrete representable at `e` induces a
bijection on maps into a levelwise discrete `Z` as soon as `Z₀(e)` is a point. -/
theorem bijective_initial_to_comp_repr (e : J) (Z₀ : J ⥤ Type u)
    (he : Nonempty (Unique (Z₀.obj e))) :
    Function.Bijective fun φ : coyoneda.obj (op e) ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ => initial.to _ ≫ φ := by
  obtain ⟨he⟩ := he
  constructor
  · intro φ φ' _
    exact (reprHomEquiv e Z₀).injective (Subsingleton.elim _ _)
  · intro θ
    exact ⟨(reprHomEquiv e Z₀).symm default, initial.hom_ext _ _⟩

/-- The map from the initial presheaf to the levelwise discrete representable at `e` does not
induce an injection on maps into a levelwise discrete `Z` when `Z₀(e)` has two distinct
elements. -/
theorem not_injective_initial_to_comp_repr (e : J) (Z₀ : J ⥤ Type u) {z z' : Z₀.obj e}
    (hz : z ≠ z') :
    ¬ Function.Injective fun φ : coyoneda.obj (op e) ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ => initial.to _ ≫ φ := fun h =>
  hz ((reprHomEquiv e Z₀).symm.injective (h (initial.hom_ext _ _)))

end MappingSpace

end CategoryTheory.DiscretePresheaf
