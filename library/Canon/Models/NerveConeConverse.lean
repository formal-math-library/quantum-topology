import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic
import Canon.Lemmas.SSet.HomSpaceEdgeHomotopy

/-!
# Limit cones of a diagram in a nerve are limits of the category

A vertex of the cone space of the nerve of a functor `P : J ⥤ C` presents a cone of `P`, and it
is a limit cone of the nerve (a terminal vertex of the cone space) as soon as the cone is a limit
(`isLimitCone_of_isLimit`).  This file proves the converse: a limit cone of the nerve presents a
limit of `C`.  An edge of the cone space into the cone gives the comparison morphism; two such
edges have the same apex morphism, because the mapping space between the two cones is
contractible.

For a square `F` of `C`, the nerve of `F` is a cartesian square of the nerve exactly when `F` is
a pullback square.

## Main results

* `NerveConeConverse.isLimit_coneOf_of_isLimitCone`: the cone presented by a limit cone `d` of
  the nerve is a limit.
* `NerveConeConverse.isCartesianCube_nerveMap_iff`: the nerve of a square `F` is cartesian
  exactly when the cone of `F` at `∅` over the nonempty subsets is a limit.
-/

universe u

noncomputable section

namespace NerveConeConverse

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SimplicialCategory SSet HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic

variable {C : Type u} [SmallCategory C]

/-- Equal edges of a nerve come from equal morphisms. -/
theorem mk₁_injective {a b : C} {f g : a ⟶ b}
    (h : (ComposableArrows.mk₁ f : ComposableArrows C 1) = ComposableArrows.mk₁ g) : f = g := by
  have h' : edgeOf f = edgeOf g := Edge.ext h
  rw [← nerve.homEquiv_edgeMk f, ← nerve.homEquiv_edgeMk g]
  exact congrArg _ h'

section General

variable {K : SSet.{u}} {p : K ⟶ nerve C}

/-- Two edges between two cones have the same apex morphism when the mapping space between the
cones is contractible. -/
theorem homEquiv_apexEdge_eq {w d : (coneSpace p) _⦋0⦌}
    (h : trivialFibrations (toUnit (homSpace (coneSpace p) w d)))
    (E E' : (coneSpace p).Edge w d) :
    nerve.homEquiv (apexEdge E) = nerve.homEquiv (apexEdge E') := by
  have key := map_edge_eq_of_trivialFibrations_toUnit_homSpace h (pullback.snd _ _) E E'
  have h2 : (E.map (pullback.snd _ _)).edge = (E'.map (pullback.snd _ _)).edge :=
    congrArg Edge.edge (nerve.homEquiv.injective key)
  exact congrArg nerve.homEquiv (Edge.ext h2)

end General

variable {J : Type u} [SmallCategory J] {P : J ⥤ C}

/-- A morphism `m` between the apexes of two cones `w`, `d` that carries the legs of `d` to the
legs of `w` is the apex morphism of an edge from `w` to `d`. -/
def edgeOfHom (w d : (coneSpace (nerveMap P)) _⦋0⦌) (m : (coneOf w).pt ⟶ (coneOf d).pt)
    (hm : ∀ j, m ≫ (coneOf d).π.app j = (coneOf w).π.app j) :
    (coneSpace (nerveMap P)).Edge w d :=
  Edge.mk (cylEdge (coneOf d) m)
    (by
      apply vertex_ext
      · rw [apex_δ_cylEdge, coneApex_eq w]
        exact ComposableArrows.ext₀ rfl
      · intro v
        obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective v
        refine (congrArg (fun G => G.app _ ((ι₁, ((nerve J).σ 0 (nerveEquiv.symm j), t₁)) :
          ((Δ[1] : SSet.{u}) ⊗ (nerve J ⊗ Δ[0])) _⦋1⦌)) (legs_δ_cylEdge (coneOf d) m 1)).trans ?_
        change (cylMap (coneOf d) m).app _ (ι₁, ((nerve J).σ 0 (nerveEquiv.symm j),
          (SSet.stdSimplex.map (SimplexCategory.δ 1)).app _ t₁)) = _
        rw [map_δ₁_t₁, cylMap_leg₀, edge_eq_mk₁ (legEdgeAt w (nerveEquiv.symm j)), hm]
        rfl)
    (by
      apply vertex_ext
      · rw [apex_δ_cylEdge, coneApex_eq d]
        exact ComposableArrows.ext₀ rfl
      · intro v
        obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective v
        refine (congrArg (fun G => G.app _ ((ι₁, ((nerve J).σ 0 (nerveEquiv.symm j), t₁)) :
          ((Δ[1] : SSet.{u}) ⊗ (nerve J ⊗ Δ[0])) _⦋1⦌)) (legs_δ_cylEdge (coneOf d) m 0)).trans ?_
        change (cylMap (coneOf d) m).app _ (ι₁, ((nerve J).σ 0 (nerveEquiv.symm j),
          (SSet.stdSimplex.map (SimplexCategory.δ 0)).app _ t₁)) = _
        rw [map_δ₀_t₁, cylMap_leg₁, edge_eq_mk₁ (legEdgeAt d (nerveEquiv.symm j))]
        rfl)

/-- The apex morphism of `edgeOfHom w d m` is `m`. -/
theorem homEquiv_apexEdge_edgeOfHom (w d : (coneSpace (nerveMap P)) _⦋0⦌)
    (m : (coneOf w).pt ⟶ (coneOf d).pt)
    (hm : ∀ j, m ≫ (coneOf d).π.app j = (coneOf w).π.app j) :
    nerve.homEquiv (apexEdge (edgeOfHom w d m hm)) = m := by
  have h : (apexEdge (edgeOfHom w d m hm)).edge = ComposableArrows.mk₁ m :=
    apex_mkSimplex (cylMap (coneOf d) m) (ComposableArrows.mk₁ m) (cylMap_zero (coneOf d) m)
      (cylMap_one (coneOf d) m)
  exact mk₁_injective ((edge_eq_mk₁ _).symm.trans h)

/-- Into a limit cone `d` of the nerve there is exactly one morphism of cones from the cone of
any vertex `w` of the cone space. -/
theorem existsUnique_hom_of_isLimitCone (d : (coneSpace (nerveMap P)) _⦋0⦌) (hd : IsLimitCone d)
    (w : (coneSpace (nerveMap P)) _⦋0⦌) :
    ∃! m : (coneOf w).pt ⟶ (coneOf d).pt, ∀ j, m ≫ (coneOf d).π.app j = (coneOf w).π.app j := by
  obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit (hd w)
  obtain ⟨E⟩ := nonempty_edge_of_homSpace _ _ _ v
  refine ⟨nerve.homEquiv (apexEdge E), fun j => apex_comm E (nerveEquiv.symm j), fun m hm => ?_⟩
  exact (homEquiv_apexEdge_edgeOfHom w d m hm).symm.trans (homEquiv_apexEdge_eq (hd w) _ _)

/-- The vertex of the cone space presenting a cone `s` of `P`. -/
def vertexOf (s : Cone P) : (coneSpace (nerveMap P)) _⦋0⦌ :=
  (coneSpace (nerveMap P)).δ 0 (cylEdge s (𝟙 s.pt))

/-- The apex of `vertexOf s` is the apex of `s`. -/
theorem coneApex_vertexOf (s : Cone P) : coneApex (vertexOf s) = nerveEquiv.symm s.pt := by
  rw [vertexOf, apex_δ_cylEdge]
  exact ComposableArrows.ext₀ rfl

/-- The legs of `vertexOf s` are the legs of `s`. -/
theorem legEdgeAt_vertexOf (s : Cone P) (j : J) :
    (legEdgeAt (vertexOf s) (nerveEquiv.symm j)).edge = ComposableArrows.mk₁ (s.π.app j) := by
  refine (congrArg (fun G => G.app _ ((ι₁, ((nerve J).σ 0 (nerveEquiv.symm j), t₁)) :
    ((Δ[1] : SSet.{u}) ⊗ (nerve J ⊗ Δ[0])) _⦋1⦌)) (legs_δ_cylEdge s (𝟙 s.pt) 0)).trans ?_
  change (cylMap s (𝟙 s.pt)).app _ (ι₁, ((nerve J).σ 0 (nerveEquiv.symm j),
    (SSet.stdSimplex.map (SimplexCategory.δ 0)).app _ t₁)) = _
  rw [map_δ₀_t₁, cylMap_leg₁]

/-- The universal property passes to a cone with the same apex and the same legs. -/
theorem existsUnique_hom_of_arrow_eq {c c' t : Cone P} (hpt : c'.pt = c.pt)
    (hπ : ∀ j, Arrow.mk (c'.π.app j) = Arrow.mk (c.π.app j))
    (h : ∃! m : c.pt ⟶ t.pt, ∀ j, m ≫ t.π.app j = c.π.app j) :
    ∃! m : c'.pt ⟶ t.pt, ∀ j, m ≫ t.π.app j = c'.π.app j := by
  obtain ⟨pt, π⟩ := c'
  subst hpt
  obtain rfl : π = c.π := NatTrans.ext (funext fun j => (Arrow.mk_inj _ _).1 (hπ j))
  exact h

/-- A limit cone of the nerve of `P` presents a limit of `P`: the converse of
`isLimitCone_of_isLimit`. -/
theorem isLimit_coneOf_of_isLimitCone (d : (coneSpace (nerveMap P)) _⦋0⦌) (hd : IsLimitCone d) :
    Nonempty (IsLimit (coneOf d)) :=
  ⟨IsLimit.ofExistsUnique fun s =>
    existsUnique_hom_of_arrow_eq (c := coneOf (vertexOf s))
      (((congrArg nerveEquiv (coneApex_vertexOf s)).trans (Equiv.apply_symm_apply _ _)).symm)
      (fun j => (congrArg (fun A : ComposableArrows C 1 => Arrow.mk (A.map' 0 1))
        ((edge_eq_mk₁ _).symm.trans (legEdgeAt_vertexOf s j))).symm)
      (existsUnique_hom_of_isLimitCone d hd (vertexOf s))⟩

/-- If the nerve of a square `F` of `C` is a cartesian square of the nerve, `F` is a pullback
square: its cone at `∅` over the nonempty subsets is a limit. -/
theorem isLimit_sqCone_of_isCartesianCube (F : ULift.{u} (Finset (Fin 2)) ⥤ C)
    (h : IsCartesianCube (nerveMap F)) : Nonempty (IsLimit (sqCone F)) := by
  obtain ⟨c, hc, hl, hlim⟩ := h
  obtain ⟨hL⟩ := isLimit_coneOf_of_isLimitCone (P := inclSq.{u} ⋙ F) c hlim
  let G : (Δ[1] : SSet.{u}) ⊗ (nerve nonemptySq.{u} ⊗ Δ[0]) ⟶ nerve C :=
    ((Δ[1] : SSet.{u}) ◁ fst _ _) ≫ prodNerveMap (coneShape _ _ empty_le_sq.{u}) ≫ nerveMap F
  have hl' : ((Δ[1] : SSet.{u}) ◁ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)) ≫
      simplexLegs (p := nerveMap.{u, u} (inclSq.{u} ⋙ F)) c =
        prodNerveMap (coneShape _ _ empty_le_sq.{u}) ≫ nerveMap F := hl
  have h1 : fst (nerve nonemptySq.{u}) Δ[0] ≫
      lift (𝟙 (nerve nonemptySq.{u})) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hG : simplexLegs (p := nerveMap.{u, u} (inclSq.{u} ⋙ F)) c = G := by
    have h2 : simplexLegs (p := nerveMap.{u, u} (inclSq.{u} ⋙ F)) c =
        ((Δ[1] : SSet.{u}) ◁ (fst (nerve nonemptySq.{u}) Δ[0] ≫
          lift (𝟙 (nerve nonemptySq.{u})) (stdSimplex.isTerminalObj₀.from _))) ≫
            simplexLegs (p := nerveMap.{u, u} (inclSq.{u} ⋙ F)) c := by
      rw [h1, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [h2, MonoidalCategory.whiskerLeft_comp, Category.assoc, hl']
  refine ⟨isLimit_of_arrow_eq hL ?_ fun j => ?_⟩
  · show F.obj emptySq = nerveEquiv (coneApex c)
    rw [hc]
    rfl
  · have e2 : ComposableArrows.mk₁ (nerve.homEquiv (legEdgeAt (p := nerveMap.{u, u} (inclSq.{u} ⋙ F)) c
          (nerveEquiv.symm j))) =
        G.app _ ((ι₁, ((nerve _).σ 0 (nerveEquiv.symm j), t₁)) :
          ((Δ[1] : SSet.{u}) ⊗ (nerve nonemptySq.{u} ⊗ Δ[0])) _⦋1⦌) :=
      (edge_eq_mk₁ _).symm.trans (congrArg (fun H => H.app _ ((ι₁, ((nerve _).σ 0
        (nerveEquiv.symm j), t₁)) : ((Δ[1] : SSet.{u}) ⊗ (nerve nonemptySq.{u} ⊗ Δ[0])) _⦋1⦌))
        hG)
    have e3 : G.app _ ((ι₁, ((nerve _).σ 0 (nerveEquiv.symm j), t₁)) :
          ((Δ[1] : SSet.{u}) ⊗ (nerve nonemptySq.{u} ⊗ Δ[0])) _⦋1⦌) =
        ComposableArrows.mk₁ ((sqCone F).π.app j) := by
      exact ComposableArrows.ext₁ rfl rfl (eq_eqToHom _ _ rfl)
    exact (congrArg (fun A : ComposableArrows C 1 => Arrow.mk (A.map' 0 1)) (e2.trans e3)).symm

/-- The nerve of a square `F` of `C` is a cartesian square of the nerve exactly when `F` is a
pullback square. -/
theorem isCartesianCube_nerveMap_iff (F : ULift.{u} (Finset (Fin 2)) ⥤ C) :
    IsCartesianCube (nerveMap F) ↔ Nonempty (IsLimit (sqCone F)) :=
  ⟨isLimit_sqCone_of_isCartesianCube F, fun ⟨h⟩ => isCartesianCube_nerveMap F h⟩

end NerveConeConverse
