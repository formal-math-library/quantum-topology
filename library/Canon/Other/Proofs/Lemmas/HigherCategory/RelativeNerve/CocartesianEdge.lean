import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# CoCartesian edges of relative nerves

With a coCartesian first edge, the other two edges of a triangle are coCartesian together; with a
coCartesian second edge over an isomorphism, so are the other two. The edges over identities
which are coCartesian are the equivalences.

## Main results

* `Canon.RelativeNerve.isCocartesianEdge_triangle_left`
* `Canon.RelativeNerve.isCocartesianEdge_triangle_right`
* `Canon.RelativeNerve.isEquivalenceEdge_iff_isCocartesianEdge`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.RelativeNerve

variable {I : Type} [SmallCategory I] {G : I ⥤ SSet.{u}}

theorem isEquivalenceEdge_map_iff {X : SSet.{u}} (u : X.obj (op ⦋2⦌)) {f g : ⦋1⦌ ⟶ ⦋2⦌}
    (h : f = g) : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (X.map f.op u)) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (X.map g.op u)) := by
  subst h
  rfl

variable (s : (relativeNerve G) _⦋2⦌)

/-- The component of a triangle in the last value. -/
abbrev triangle : (G.obj (s.base.obj 2)) _⦋2⦌ :=
  s.fibre 2

theorem isCocartesianEdge_δ_zero_iff :
    IsCocartesianEdge ((relativeNerve G).δ 0 s) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((G.obj (s.base.obj 2)).δ 0 (triangle s))) :=
  isEquivalenceEdge_map_iff (triangle s) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i ↦ by fin_cases i <;> rfl)))

theorem isCocartesianEdge_δ_one_iff :
    IsCocartesianEdge ((relativeNerve G).δ 1 s) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((G.obj (s.base.obj 2)).δ 1 (triangle s))) :=
  isEquivalenceEdge_map_iff (triangle s) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i ↦ by fin_cases i <;> rfl)))

theorem isCocartesianEdge_δ_two_iff :
    IsCocartesianEdge ((relativeNerve G).δ 2 s) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (show (G.obj (s.base.obj 1)) _⦋1⦌ from s.fibre 1)) := by
  have e : (G.obj (s.base.obj 1)).map (initialRestrict (SimplexCategory.δ (2 : Fin 3)) 1).op
      (s.fibre 1) = s.fibre 1 := by
    refine Eq.trans (congrArg (fun f ↦ (G.obj (s.base.obj 1)).map f (s.fibre 1))
      (congrArg Quiver.Hom.op (show initialRestrict (SimplexCategory.δ (2 : Fin 3)) 1 = 𝟙 _ from
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))))) ?_
    exact (G.obj (s.base.obj 1)).map_id_apply _ _
  exact ⟨SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) e,
    SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) e.symm⟩

theorem δ_two_triangle :
    (G.obj (s.base.obj 2)).δ 2 (triangle s) =
      (G.map (s.base.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))).app _ (s.fibre 1) := by
  refine Eq.trans ?_ (s.compat 1 2 (by decide)).symm
  exact congrArg (fun f ↦ (G.obj (s.base.obj 2)).map f (triangle s)) (congrArg Quiver.Hom.op
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))))

variable [∀ c, SSet.Quasicategory (G.obj c)]

/-- With a coCartesian first edge, the other two edges of a triangle are coCartesian together. -/
theorem isCocartesianEdge_triangle_left (h : IsCocartesianEdge ((relativeNerve G).δ 2 s)) :
    IsCocartesianEdge ((relativeNerve G).δ 0 s) ↔ IsCocartesianEdge ((relativeNerve G).δ 1 s) := by
  rw [isCocartesianEdge_δ_zero_iff, isCocartesianEdge_δ_one_iff]
  refine isEquivalenceEdge_triangle_left _ ?_
  exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) (δ_two_triangle s).symm
    (SSet.isEquivalenceEdge_mk'_app ((isCocartesianEdge_δ_two_iff s).1 h) _)

/-- With a coCartesian second edge over an isomorphism, the other two edges of a triangle are
coCartesian together. -/
theorem isCocartesianEdge_triangle_right (h : IsCocartesianEdge ((relativeNerve G).δ 0 s))
    [IsIso (s.base.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))] :
    IsCocartesianEdge ((relativeNerve G).δ 2 s) ↔ IsCocartesianEdge ((relativeNerve G).δ 1 s) := by
  rw [isCocartesianEdge_δ_two_iff, isCocartesianEdge_δ_one_iff,
    ← isEquivalenceEdge_triangle _ ((isCocartesianEdge_δ_zero_iff s).1 h)]
  let φ := G.map (s.base.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))
  refine ⟨fun h' ↦ SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
    (δ_two_triangle s).symm (SSet.isEquivalenceEdge_mk'_app h' φ), fun h' ↦ ?_⟩
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
    (SSet.isEquivalenceEdge_mk'_app h' (inv φ))
  exact (congrArg ((inv φ).app _) (δ_two_triangle s)).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id φ) _) _)

omit [∀ c, SSet.Quasicategory (G.obj c)]

variable {m : SimplexCategoryᵒᵖ}

variable (G) in
/-- The simplices over one object. -/
def overObject (c : I) : (relativeNerve G).Subcomplex where
  obj _ := {t | t.base = (Functor.const _).obj c}
  map g t ht := by
    show t.base.whiskerLeft g.unop.toOrderHom.monotone.functor = _
    rw [show t.base = _ from ht]
    rfl

variable (G) in
/-- The component of the simplices over one object. -/
def ofOverObject (c : I) : (overObject G c : SSet.{u}) ⟶ G.obj c where
  app m := ↾fun t ↦ toFibre t.1 t.2
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun t ↦
    toFibre_pull g.unop t.1 t.2 ((overObject G c).map g t.2)

/-- A simplex over one object is the inclusion of its component. -/
theorem fibreIncl_toFibre (c : I) (t : (relativeNerve G).obj m)
    (ht : t.base = (Functor.const _).obj c) : (fibreIncl G c).app m (toFibre t ht) = t := by
  refine simplex_eq_of_transport t ht _ (fun j ↦ ?_) _
  obtain ⟨base, fibre, compat⟩ := t
  dsimp at ht
  subst ht
  show (G.obj c).map (initialSegment j).op ((G.map (𝟙 c)).app _ (fibre (Fin.last _))) =
    (G.map (𝟙 c)).app _ (fibre j)
  rw [CategoryTheory.Functor.map_id]
  have h := compat j (Fin.last _) (Fin.le_last j)
  change (G.map (𝟙 c)).app _ (fibre j) = _ at h
  rw [CategoryTheory.Functor.map_id] at h
  exact h.symm

/-- A triangle two of whose edges are over one identity lies over it. -/
theorem mem_overObject_of_δ {c : I} (t : (relativeNerve G) _⦋2⦌)
    (h₂ : (relativeNerve G).δ 2 t ∈ (overObject G c).obj _)
    (h₁ : (relativeNerve G).δ 1 t ∈ (overObject G c).obj _) :
    t ∈ (overObject G c).obj _ := by
  obtain ⟨base, fibre, compat⟩ := t
  have e₂ : base.whiskerLeft (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor =
      (Functor.const _).obj c := h₂
  have e₁ : base.whiskerLeft (SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor =
      (Functor.const _).obj c := h₁
  obtain ⟨a, b, d, f, g, rfl⟩ := ComposableArrows.mk₂_surjective base
  obtain rfl : a = c := Functor.congr_obj e₂ 0
  obtain rfl : b = a := Functor.congr_obj e₂ 1
  obtain rfl : d = b := Functor.congr_obj e₁ 1
  have hf : f = 𝟙 d := eq_of_heq (Functor.hcongr_hom e₂ (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  have hg : f ≫ g = 𝟙 d :=
    eq_of_heq (Functor.hcongr_hom e₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  subst hf
  rw [Category.id_comp] at hg
  subst hg
  exact ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Over an identity the coCartesian edges are the equivalences. -/
theorem isEquivalenceEdge_iff_isCocartesianEdge {c : I} (t : (relativeNerve G) _⦋1⦌)
    (ht : t.base = (Functor.const _).obj c) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' t) ↔ IsCocartesianEdge t := by
  have key : IsCocartesianEdge t ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (show (G.obj c) _⦋1⦌ from toFibre t ht)) := by
    obtain ⟨base, fibre, compat⟩ := t
    dsimp at ht
    subst ht
    have e : (G.map (𝟙 c)).app (op ⦋1⦌) (fibre 1) = fibre 1 := by
      rw [CategoryTheory.Functor.map_id]
      rfl
    exact ⟨SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) e.symm,
      SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) e⟩
  rw [key]
  refine ⟨fun ⟨I⟩ ↦ ?_, fun h ↦ SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
    (fibreIncl_toFibre c t ht) (SSet.isEquivalenceEdge_mk'_app h (fibreIncl G c))⟩
  let S : SSet.{u} := overObject G c
  have hv : ∀ (i : Fin 2), (relativeNerve G).δ i t ∈ (overObject G c).obj _ :=
    fun i ↦ (overObject G c).map (SimplexCategory.δ i).op ht
  have hdeg : ∀ x, x ∈ (overObject G c).obj (op ⦋0⦌) →
      (relativeNerve G).σ 0 x ∈ (overObject G c).obj _ :=
    fun x hx ↦ (overObject G c).map _ hx
  have hs : I.homInvId.simplex ∈ (overObject G c).obj _ := mem_overObject_of_δ _
    (by rw [I.homInvId.d₂]; exact ht)
    (by rw [I.homInvId.d₁, SSet.Edge.id_edge]; exact hdeg _ (hv 1))
  have hi : I.inv.edge ∈ (overObject G c).obj _ :=
    I.homInvId.d₀ ▸ (overObject G c).map (SimplexCategory.δ 0).op hs
  have hs' : I.invHomId.simplex ∈ (overObject G c).obj _ := mem_overObject_of_δ _
    (by rw [I.invHomId.d₂]; exact hi)
    (by rw [I.invHomId.d₁, SSet.Edge.id_edge]; exact hdeg _ (hv 0))
  let a : SSet.Edge (X := S) ⟨_, hv 1⟩ ⟨_, hv 0⟩ :=
    SSet.Edge.mk ⟨t, ht⟩ (Subtype.ext rfl) (Subtype.ext rfl)
  let b : SSet.Edge (X := S) ⟨_, hv 0⟩ ⟨_, hv 1⟩ :=
    SSet.Edge.mk ⟨_, hi⟩ (Subtype.ext I.inv.src_eq) (Subtype.ext I.inv.tgt_eq)
  have ha : SSet.IsEquivalenceEdge_o a := ⟨{
    inv := b
    homInvId := SSet.Edge.CompStruct.mk ⟨_, hs⟩ (Subtype.ext I.homInvId.d₂)
      (Subtype.ext I.homInvId.d₀) (Subtype.ext I.homInvId.d₁)
    invHomId := SSet.Edge.CompStruct.mk ⟨_, hs'⟩ (Subtype.ext I.invHomId.d₂)
      (Subtype.ext I.invHomId.d₀) (Subtype.ext I.invHomId.d₁) }⟩
  exact SSet.isEquivalenceEdge_mk'_app (SSet.isEquivalenceEdge_of_edge_eq
    (e := a) (e' := SSet.Edge.mk' (⟨t, ht⟩ : S _⦋1⦌)) rfl ha) (ofOverObject G c)

/-- With a degenerate second edge, the other two edges of a triangle are coCartesian together. -/
theorem isCocartesianEdge_triangle_of_degenerate [∀ c, SSet.Quasicategory (G.obj c)]
    (s : (relativeNerve G) _⦋2⦌) (x : (relativeNerve G) _⦋0⦌)
    (h : (relativeNerve G).δ 0 s = (relativeNerve G).σ 0 x) :
    IsCocartesianEdge ((relativeNerve G).δ 1 s) ↔ IsCocartesianEdge ((relativeNerve G).δ 2 s) := by
  have hx : x.base = (Functor.const _).obj (x.base.obj 0) := ComposableArrows.ext₀ rfl
  have hb : ((relativeNerve G).σ 0 x).base = (Functor.const _).obj (x.base.obj 0) := by
    show x.base.whiskerLeft _ = _
    rw [hx]
    rfl
  have hiso : IsIso (s.base.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) := by
    have : IsIso (((relativeNerve G).δ 0 s).base.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
      rw [h]
      exact inferInstanceAs (IsIso (x.base.map (𝟙 _)))
    exact this
  refine (isCocartesianEdge_triangle_right s ?_).symm
  rw [h]
  exact (isEquivalenceEdge_iff_isCocartesianEdge _ hb).1
    (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.id x) rfl
      ⟨SSet.Edge.InvStruct.invStructId _⟩)

end Canon.RelativeNerve
