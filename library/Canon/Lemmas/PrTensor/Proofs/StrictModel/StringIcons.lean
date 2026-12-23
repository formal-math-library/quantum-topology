import Canon.Lemmas.PrTensor.Proofs.NormalGrids.Morita

/-!
# Isomorphisms of normal strings of grids

An isomorphism out of a normal string of grids is an arbitrary choice of an isomorphism out of each
edge between different vertices.

## Main definitions and results

* `BraidedDualizability.BrTensModel.stringIcon`: the icon of a morphism at an edge.
* `BraidedDualizability.BrTensModel.IsNormalString`: normal strings.
* `BraidedDualizability.BrTensModel.IsNormalString.exists_iso_of_edges`,
  `IsNormalString.sigma_eq_of_edges`: isomorphisms of normal strings are given at edges.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open TensModel GridCondition

variable {k : Type u} [Field k] {C : GridCondition k} {m : ℕ} {P Q : Type} [Preorder P]
  [Preorder Q]

section

variable {R R' : Type} [Preorder R] [Preorder R']

/-- The icon of a morphism of strings at an edge, with its ends. -/
def stringIcon {x y : C.StringCat m P Q R} (u : x ⟶ y) {β γ : R} (h : β ≤ γ) :
    Σ (L M : GridData k m P Q) (F G : GridHom L M), F ⟶ G :=
  match x, y, u with
  | _, _, .mk η => ⟨_, _, _, _, η.app h⟩

/-- The icons of a restricted morphism are icons of the morphism. -/
theorem stringIcon_restrictVertices {x y : C.StringCat m P Q R} (u : x ⟶ y) (r : R' →o R) {β γ : R'}
    (h : β ≤ γ) : stringIcon ((restrictVertices r).map u) h = stringIcon u (r.monotone h) := by
  cases u
  rfl

/-- An isomorphism of strings with given vertices is one of strings over them. -/
theorem exists_mapIso_stringIncl {V : R → C.Obj m P Q} {s t : C.StringsWith V}
    (e : (C.stringIncl V).obj s ≅ (C.stringIncl V).obj t) :
    ∃ η : s ≅ t, (C.stringIncl V).mapIso η = e :=
  ⟨(C.stringIncl V).preimageIso e, Iso.ext ((C.stringIncl V).map_preimage e.hom)⟩

/-- Isomorphisms of strings with the same source and the same icons are equal. -/
theorem sigma_eq_of_stringIcon {x y y' : C.StringCat m P Q R} (e : x ≅ y) (e' : x ≅ y')
    (h : ∀ (β γ : R) (h : β ≤ γ), stringIcon e.hom h = stringIcon e'.hom h) :
    (⟨y, e⟩ : Σ z, x ≅ z) = ⟨y', e'⟩ := by
  obtain ⟨V, s⟩ := x
  obtain ⟨W, t⟩ := y
  obtain ⟨W', t'⟩ := y'
  obtain rfl : V = W := fst_eq e.hom
  obtain rfl : V = W' := fst_eq e'.hom
  obtain ⟨η, rfl⟩ := exists_mapIso_stringIncl e
  obtain ⟨η', rfl⟩ := exists_mapIso_stringIncl e'
  have key : ∀ {L M : GridData k m P Q} {F G G' : GridHom L M} (u : F ⟶ G) (v : F ⟶ G'),
      (⟨L, M, F, G, u⟩ : Σ (L M : GridData k m P Q) (F G : GridHom L M), F ⟶ G) =
        ⟨L, M, F, G', v⟩ → ∃ w : G = G', v = u ≫ eqToHom w := by
    intro L M F G G' u v w
    cases w
    exact ⟨rfl, by simp⟩
  have h' : ∀ {β γ : R} (h : β ≤ γ), ∃ w : t.map h = t'.map h,
      η'.hom.app h = η.hom.app h ≫ eqToHom w := fun {β γ} hβγ ↦ key _ _ (h β γ hβγ)
  obtain rfl : t = t' := GridString.eq_of_app (fun h ↦ (h' h).1) (η.inv ≫ η'.hom) fun h ↦ by
    have h₁ : η.inv.app h ≫ η.hom.app h = 𝟙 _ :=
      congrArg (fun θ : GridString.Icon t t ↦ θ.app h) η.inv_hom_id
    refine (congrArg (η.inv.app h ≫ ·) (h' h).2).trans ?_
    rw [← Category.assoc, h₁, Category.id_comp]
  obtain rfl : η = η' := Iso.ext (GridString.hom_ext fun h ↦ by simpa using (h' h).2.symm)
  rfl

/-- The icons of an isomorphism of strings are isomorphisms of edges. -/
theorem exists_stringIcon_eq {V : R → C.Obj m P Q} {s : C.StringsWith V} {x y : C.StringCat m P Q R}
    (hx : x = ⟨V, s⟩) (e : x ≅ y) {β γ : R} (h : β ≤ γ) :
    ∃ (F : GridHom (V β).1 (V γ).1) (q : s.map h ≅ F),
      stringIcon e.hom h = ⟨_, _, _, F, q.hom⟩ := by
  subst hx
  obtain ⟨W, t⟩ := y
  obtain rfl : V = W := fst_eq e.hom
  obtain ⟨η, rfl⟩ := exists_mapIso_stringIncl e
  exact ⟨t.map h,
    { hom := η.hom.app h
      inv := η.inv.app h
      hom_inv_id := congrArg (fun θ : GridString.Icon s s ↦ θ.app h) η.hom_inv_id
      inv_hom_id := congrArg (fun θ : GridString.Icon t t ↦ θ.app h) η.inv_hom_id }, rfl⟩

/-- A string is normal if its edges from each vertex to itself are identities. -/
def IsNormalString (x : C.StringCat m P Q R) : Prop :=
  ∀ β : R, ∃ L, (restrictVertices (OrderHom.const (Fin 1) β)).obj x = constString L

/-- The comparison of a normal string with the identity is the identity. -/
theorem IsNormalString.idIso_eq {V : R → C.Obj m P Q} {s : C.StringsWith V}
    (h : IsNormalString (C := C) ⟨V, s⟩) (β : R) :
    (⟨s.map (le_refl β), s.idIso β⟩ : Σ F, GridHom.id (V β).1 ≅ F) = ⟨_, Iso.refl _⟩ := by
  obtain ⟨L, hL⟩ := h β
  obtain rfl : V β = L := congrFun (Sigma.mk.inj hL).1 0
  obtain ⟨h₁, h₂⟩ := GridString.idIso_heq_of_eq (eq_of_heq (Sigma.mk.inj hL).2) (0 : Fin 1)
  exact Sigma.ext h₁ h₂

/-- A string whose comparisons with identities are identities is normal. -/
theorem isNormalString_of_idIso_eq {V : R → C.Obj m P Q} {s : C.StringsWith V}
    (h : ∀ β, (⟨s.map (le_refl β), s.idIso β⟩ : Σ F, GridHom.id (V β).1 ≅ F) = ⟨_, Iso.refl _⟩) :
    IsNormalString (C := C) ⟨V, s⟩ := fun β ↦ by
  refine ⟨V β, congrArg (Sigma.mk _) (GridString.eq_of_idIso (fun _ ↦ ?_) fun _ ↦ ?_)⟩
  exacts [(Sigma.mk.inj (h β)).1, (Sigma.mk.inj (h β)).2]

/-- A morphism of normal strings is the identity at the edges from a vertex to itself. -/
theorem IsNormalString.stringIcon_refl {x y : C.StringCat m P Q R} (hx : IsNormalString x)
    (hy : IsNormalString y) (u : x ⟶ y) (β : R) :
    stringIcon u (le_refl β) = ⟨(x.1 β).1, (x.1 β).1, GridHom.id _, GridHom.id _, 𝟙 _⟩ := by
  have key : ∀ {L : GridData k m P Q} {F G : GridHom L L} (i : GridHom.id L ≅ F)
      (j : GridHom.id L ≅ G), (⟨F, i⟩ : Σ F, GridHom.id L ≅ F) = ⟨_, Iso.refl _⟩ →
      (⟨G, j⟩ : Σ F, GridHom.id L ≅ F) = ⟨_, Iso.refl _⟩ →
      (⟨L, L, F, G, i.inv ≫ j.hom⟩ : Σ (L M : GridData k m P Q) (F G : GridHom L M), F ⟶ G) =
        ⟨L, L, GridHom.id L, GridHom.id L, 𝟙 _⟩ := by
    intro L F G i j hi hj
    cases hi
    cases hj
    simp
  cases u with
  | mk η =>
    refine Eq.trans ?_ (key _ _ (hx.idIso_eq β) (hy.idIso_eq β))
    exact congrArg (fun θ ↦ (⟨_, _, _, _, θ⟩ : Σ (L M : GridData k m P Q) (F G : GridHom L M),
      F ⟶ G)) (GridString.app_refl η β)

end

section

variable {R : Type} [PartialOrder R]

/-- Isomorphisms of normal strings with the same source are equal if they have the same icons at
edges between different vertices. -/
theorem IsNormalString.sigma_eq_of_edges {x y y' : C.StringCat m P Q R} (hx : IsNormalString x)
    (hy : IsNormalString y) (hy' : IsNormalString y') (e : x ≅ y) (e' : x ≅ y')
    (h : ∀ (β γ : R) (h : β < γ), stringIcon e.hom h.le = stringIcon e'.hom h.le) :
    (⟨y, e⟩ : Σ z, x ≅ z) = ⟨y', e'⟩ := by
  refine sigma_eq_of_stringIcon e e' fun β γ hβγ ↦ ?_
  rcases hβγ.eq_or_lt with rfl | hlt
  · exact (hx.stringIcon_refl hy e.hom β).trans (hx.stringIcon_refl hy' e'.hom β).symm
  · exact h β γ hlt

/-- Isomorphisms out of the edges of a normal string between different vertices are an isomorphism
to a normal string. -/
theorem IsNormalString.exists_iso_of_edges {V : R → C.Obj m P Q} {s : C.StringsWith V}
    (hs : IsNormalString (C := C) ⟨V, s⟩)
    (F : ∀ β γ : R, β < γ → GridHom (V β).1 (V γ).1) (q : ∀ β γ h, s.map h.le ≅ F β γ h) :
    ∃ (t : C.StringsWith V) (η : s ≅ t), IsNormalString (C := C) ⟨V, t⟩ ∧
      ∀ β γ (h : β < γ), (⟨t.map h.le, η.hom.app h.le⟩ : Σ G, s.map h.le ⟶ G) =
        ⟨F β γ h, (q β γ h).hom⟩ := by
  have M : ∀ {β γ : R} (h : β ≤ γ), ∃ (G : GridHom (V β).1 (V γ).1) (u : s.map h ≅ G),
      (β = γ → (⟨G, u⟩ : Σ G, s.map h ≅ G) = ⟨_, Iso.refl _⟩) ∧
        ∀ h' : β < γ, (⟨G, u⟩ : Σ G, s.map h ≅ G) = ⟨_, q β γ h'⟩ := by
    intro β γ h
    rcases h.eq_or_lt with e | hlt
    · exact ⟨_, Iso.refl _, fun _ ↦ rfl, fun h' ↦ absurd e h'.ne⟩
    · exact ⟨_, q β γ hlt, fun e ↦ absurd e hlt.ne, fun _ ↦ rfl⟩
  choose M u hu hu' using @M
  refine ⟨s.transport (fun h ↦ M h) fun h ↦ u h, s.transportIso _ _,
    isNormalString_of_idIso_eq fun β ↦ ?_, fun β γ h ↦ ?_⟩
  · have key : ∀ {L A B : GridHom (V β).1 (V β).1} (i : L ≅ A) (v : A ≅ B),
        (⟨B, v⟩ : Σ G, A ≅ G) = ⟨_, Iso.refl _⟩ → (⟨B, i ≪≫ v⟩ : Σ G, L ≅ G) = ⟨A, i⟩ := by
      intro L A B i v hv
      cases hv
      simp
    exact (key _ _ (hu (le_refl β) rfl)).trans (hs.idIso_eq β)
  · exact congrArg (fun a : Σ G, s.map h.le ≅ G ↦ (⟨a.1, a.2.hom⟩ : Σ G, s.map h.le ⟶ G))
      (hu' h.le h)

end

end BraidedDualizability.BrTensModel

end
