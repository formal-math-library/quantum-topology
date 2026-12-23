import Canon.Skein.ChekhovFock.HiattFlip
import Canon.Lemmas.Skein.HiattFlip
import Canon.Lemmas.QuantumTorus.FractionFieldRestrict
import Canon.Lemmas.QuantumTorus.DilogRatioProduct
import Canon.Lemmas.Surface.EdgeForm

/-!
# The square root fraction algebra of a part of a side labelling

Let `side : F → Fin 3 → E` label the sides of finitely many triangles by edges, and let
`side₀ : F₀ → Fin 3 → E₀` label the sides of some of these triangles, through injections `a` of
triangles and `b` of edges, in such a way that no other triangle has a side on an edge of
`side₀`: the triangles of `side₀` are glued to no other triangle.  This is how the faces of an
ideal triangulation that lie in an open and closed part of the surface sit among all the faces.

The weights on the edges of `side₀`, extended by zero, are weights on the edges of `side`; the
edge form and the balanced weights correspond.  So the square root fraction algebra of `side₀`
embeds in that of `side`, the monomial of a balanced weight going to the monomial of its
extension by zero.  The coordinate change of a diagonal exchange of `side` in a square of
`side₀` restricts to the coordinate change of the diagonal exchange of `side₀`, and the
coordinate change of a diagonal exchange in a square outside `side₀` fixes the monomials of
`side₀`.

## Main definitions

* `Surface.IsSubLabelling side side₀ a b`: the relation between the two labellings.
* `Surface.extendExponent b`: the extension of weights by zero.
* `Skein.ChekhovFock.subLabellingHom`: the embedding of the square root fraction algebras.

## Main statements

* `Surface.IsSubLabelling.edgeForm_extendExponent`,
  `Surface.IsSubLabelling.extendExponent_mem_balancedExponents_iff`: the extension by zero keeps
  the edge form and the balanced weights.
* `Skein.ChekhovFock.coe_subLabellingHom_monomial`: the embedding on the balanced monomials.
* `Surface.IsSubLabelling.flipSide`: the diagonal exchange of a part is a part of the diagonal
  exchange.
* `Skein.ChekhovFock.IsHiattFlip.comp_subLabellingHom`: the coordinate change of a diagonal
  exchange in a square of the part restricts to the coordinate change of the part.
* `Skein.ChekhovFock.IsHiattFlip.coe_apply_subLabellingHom_of_notMem`: the coordinate change of
  a diagonal exchange in a square outside the part fixes the monomials of the part.
-/

namespace Surface

variable {F E F₀ E₀ : Type*}

/-- The labelling `side₀` of the sides of triangles indexed by `F₀` is a *part* of the labelling
`side`, along the maps `a` of triangles and `b` of edges: the maps are injective, the side `k`
of the triangle `a f` carries the label `b e` when the side `k` of `f` carries the label `e`,
and no side of a triangle outside the image of `a` carries a label in the image of `b`. -/
structure IsSubLabelling (side : F → Fin 3 → E) (side₀ : F₀ → Fin 3 → E₀) (a : F₀ → F)
    (b : E₀ → E) : Prop where
  /-- Different triangles of the part are different triangles. -/
  face_injective : Function.Injective a
  /-- Different edges of the part are different edges. -/
  edge_injective : Function.Injective b
  /-- The sides carry corresponding labels. -/
  side_eq : ∀ f k, side (a f) k = b (side₀ f k)
  /-- The triangles outside the part have no side on an edge of the part. -/
  side_ne : ∀ f, f ∉ Set.range a → ∀ k e₀, side f k ≠ b e₀

/-- The extension by zero of the integer weights on a set of edges to a larger set of edges,
along a map `b` of edges: the weight of an edge outside the image of `b` is zero. -/
noncomputable def extendExponent (b : E₀ → E) : (E₀ → ℤ) →+ (E → ℤ) where
  toFun k := Function.extend b k 0
  map_zero' := Function.extend_zero b
  map_add' k l := by
    have h := Function.extend_add b k l 0 0
    rw [add_zero] at h
    exact h

/-- The extension by zero of a weight, at an edge of the part. -/
theorem extendExponent_apply {b : E₀ → E} (hb : Function.Injective b) (k : E₀ → ℤ) (e₀ : E₀) :
    extendExponent b k (b e₀) = k e₀ :=
  hb.extend_apply k (0 : E → ℤ) e₀

/-- The extension by zero of a weight vanishes at the edges outside the part. -/
theorem extendExponent_apply_of_notMem {b : E₀ → E} (k : E₀ → ℤ) {e : E}
    (he : e ∉ Set.range b) : extendExponent b k e = 0 :=
  Function.extend_apply' k (0 : E → ℤ) e fun ⟨e₀, h⟩ => he ⟨e₀, h⟩

/-- The extension of weights by zero along an injective map of edges is injective. -/
theorem extendExponent_injective {b : E₀ → E} (hb : Function.Injective b) :
    Function.Injective (extendExponent b) := fun k l h => by
  funext e₀
  rw [← extendExponent_apply hb k e₀, ← extendExponent_apply hb l e₀, h]

namespace IsSubLabelling

variable {side : F → Fin 3 → E} {side₀ : F₀ → Fin 3 → E₀} {a : F₀ → F} {b : E₀ → E}

/-- The extension by zero of a weight, at a side of a triangle of the part. -/
theorem extendExponent_side (h : IsSubLabelling side side₀ a b) (x : E₀ → ℤ) (f : F₀)
    (k : Fin 3) : extendExponent b x (side (a f) k) = x (side₀ f k) := by
  rw [h.side_eq, extendExponent_apply h.edge_injective]

/-- The extension by zero of a weight vanishes at the sides of the triangles outside the
part. -/
theorem extendExponent_side_of_notMem (h : IsSubLabelling side side₀ a b) (x : E₀ → ℤ) {f : F}
    (hf : f ∉ Set.range a) (k : Fin 3) : extendExponent b x (side f k) = 0 :=
  extendExponent_apply_of_notMem x fun ⟨e₀, he⟩ => h.side_ne f hf k e₀ he.symm

/-- The extension by zero carries the edge form of a part to the edge form of the whole
labelling. -/
theorem edgeForm_extendExponent [Fintype F] [Fintype F₀] (h : IsSubLabelling side side₀ a b)
    (x y : E₀ → ℤ) :
    edgeForm side (extendExponent b x) (extendExponent b y) = edgeForm side₀ x y := by
  rw [edgeForm_apply, edgeForm_apply]
  symm
  refine Fintype.sum_of_injective a h.face_injective _ _ (fun f hf => ?_) fun f => ?_
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [h.extendExponent_side_of_notMem x hf, h.extendExponent_side_of_notMem x hf]
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [h.extendExponent_side, h.extendExponent_side, h.extendExponent_side,
      h.extendExponent_side]

/-- A weight on the edges of a part is balanced exactly when its extension by zero is. -/
theorem extendExponent_mem_balancedExponents_iff (h : IsSubLabelling side side₀ a b)
    (x : E₀ → ℤ) :
    extendExponent b x ∈ balancedExponents side ↔ x ∈ balancedExponents side₀ := by
  constructor
  · intro hx f
    have h1 := hx (a f)
    rw [h.extendExponent_side, h.extendExponent_side, h.extendExponent_side] at h1
    exact h1
  · intro hx f
    by_cases hf : f ∈ Set.range a
    · obtain ⟨f₀, rfl⟩ := hf
      change Even (extendExponent b x (side (a f₀) 0) + extendExponent b x (side (a f₀) 1) +
        extendExponent b x (side (a f₀) 2))
      rw [h.extendExponent_side, h.extendExponent_side, h.extendExponent_side]
      exact hx f₀
    · change Even (extendExponent b x (side f 0) + extendExponent b x (side f 1) +
        extendExponent b x (side f 2))
      rw [h.extendExponent_side_of_notMem x hf, h.extendExponent_side_of_notMem x hf,
        h.extendExponent_side_of_notMem x hf]
      exact ⟨0, by ring⟩

/-- The extension by zero, from the balanced weights of a part to the balanced weights of the
whole labelling. -/
noncomputable def balancedExtend (h : IsSubLabelling side side₀ a b) :
    balancedExponents side₀ →+ balancedExponents side where
  toFun k := ⟨extendExponent b k, (h.extendExponent_mem_balancedExponents_iff k).2 k.2⟩
  map_zero' := Subtype.ext
    (show extendExponent b ((0 : balancedExponents side₀) : E₀ → ℤ) = 0 from map_zero _)
  map_add' k l := Subtype.ext
    (show extendExponent b ((k + l : balancedExponents side₀) : E₀ → ℤ) =
      extendExponent b k + extendExponent b l from map_add _ _ _)

/-- The extension by zero of the balanced weights is injective. -/
theorem balancedExtend_injective (h : IsSubLabelling side side₀ a b) :
    Function.Injective h.balancedExtend := fun _ _ hkl =>
  Subtype.ext (extendExponent_injective h.edge_injective (congrArg Subtype.val hkl))

/-- The diagonal exchange of a part, in a square of the part, is a part of the diagonal
exchange. -/
theorem flipSide [DecidableEq F] [DecidableEq F₀] (h : IsSubLabelling side side₀ a b)
    (g₁ : F₀) (k₁ : Fin 3) (g₂ : F₀) (k₂ : Fin 3) :
    IsSubLabelling (Surface.flipSide side (a g₁) k₁ (a g₂) k₂)
      (Surface.flipSide side₀ g₁ k₁ g₂ k₂) a b where
  face_injective := h.face_injective
  edge_injective := h.edge_injective
  side_eq f k := by
    unfold Surface.flipSide
    simp only [h.face_injective.eq_iff]
    split_ifs <;> exact h.side_eq _ _
  side_ne f hf k e₀ := by
    have h1 : f ≠ a g₁ := fun e => hf ⟨g₁, e.symm⟩
    have h2 : f ≠ a g₂ := fun e => hf ⟨g₂, e.symm⟩
    rw [flipSide_of_ne side (a g₁) k₁ (a g₂) k₂ h1 h2 k]
    exact h.side_ne f hf k e₀

end IsSubLabelling

/-- The extension by zero of the weight of one edge is the weight of its image. -/
theorem extendExponent_single [DecidableEq E] [DecidableEq E₀] {b : E₀ → E}
    (hb : Function.Injective b) (e₀ : E₀) (n : ℤ) :
    extendExponent b (Pi.single e₀ n) = Pi.single (b e₀) n := by
  funext e
  by_cases he : e ∈ Set.range b
  · obtain ⟨e₁, rfl⟩ := he
    rw [extendExponent_apply hb, Pi.single_apply, Pi.single_apply]
    simp only [hb.eq_iff]
  · rw [extendExponent_apply_of_notMem _ he, Pi.single_apply, if_neg]
    rintro rfl
    exact he ⟨e₀, rfl⟩

/-- The extension by zero commutes with changing the weight of one edge. -/
theorem extendExponent_update [DecidableEq E] [DecidableEq E₀] {b : E₀ → E}
    (hb : Function.Injective b) (k : E₀ → ℤ) (e₀ : E₀) (n : ℤ) :
    extendExponent b (Function.update k e₀ n) =
      Function.update (extendExponent b k) (b e₀) n := by
  funext e
  by_cases he : e ∈ Set.range b
  · obtain ⟨e₁, rfl⟩ := he
    rw [extendExponent_apply hb, Function.update_apply, Function.update_apply,
      extendExponent_apply hb]
    simp only [hb.eq_iff]
  · rw [extendExponent_apply_of_notMem _ he, Function.update_apply, if_neg,
      extendExponent_apply_of_notMem _ he]
    rintro rfl
    exact he ⟨e₀, rfl⟩

end Surface

namespace Skein

namespace ChekhovFock

open QuantumTorus Surface

section Hom

variable {F E F₀ E₀ : Type*} [Fintype F] [Fintype F₀] {side : F → Fin 3 → E}
  {side₀ : F₀ → Fin 3 → E₀} {a : F₀ → F} {b : E₀ → E}

/-- The extension by zero carries the form of the balanced weights of a part to the form of the
balanced weights of the whole labelling. -/
theorem balancedForm_balancedExtend (h : IsSubLabelling side side₀ a b)
    (k l : balancedExponents side₀) :
    balancedForm side (h.balancedExtend k) (h.balancedExtend l) = balancedForm side₀ k l :=
  h.edgeForm_extendExponent k l

variable [Finite E] [Finite E₀] {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)

/-- The embedding of the square root fraction algebra of a part of a labelling of the sides of
triangles into the square root fraction algebra of the labelling: it sends the monomial of a
balanced weight to the monomial of its extension by zero. -/
noncomputable def subLabellingHom (h : IsSubLabelling side side₀ a b) :
    balancedFraction ω side₀ →ₐ[R] balancedFraction ω side :=
  ((balancedFractionEquiv ω side).toAlgHom.comp
    (FractionField.mapLattice h.balancedExtend (balancedForm_balancedExtend h)
      h.balancedExtend_injective)).comp (balancedFractionEquiv ω side₀).symm.toAlgHom

/-- The embedding of the square root fraction algebra of a part sends the monomial of a balanced
weight to the monomial of its extension by zero. -/
theorem coe_subLabellingHom_monomial (h : IsSubLabelling side side₀ a b) (k : E₀ → ℤ)
    (hk : k ∈ balancedExponents side₀) (x : balancedFraction ω side₀)
    (hx : (x : FractionField R ω (edgeForm side₀)) =
      toFractionField ω (edgeForm side₀) (monomial ω side₀ k)) :
    (subLabellingHom ω h x : FractionField R ω (edgeForm side)) =
      toFractionField ω (edgeForm side) (monomial ω side (extendExponent b k)) := by
  have hx' := balancedFractionEquiv_symm_apply ω side₀ x ⟨k, hk⟩ hx
  have h1 : subLabellingHom ω h x = balancedFractionEquiv ω side
      (FractionField.mapLattice h.balancedExtend (balancedForm_balancedExtend h)
        h.balancedExtend_injective ((balancedFractionEquiv ω side₀).symm x)) := rfl
  rw [h1, hx', FractionField.mapLattice_toFractionField_e, coe_balancedFractionEquiv_e]
  rfl

/-- The embedding of the skew field of fractions of the Chekhov–Fock algebra of a part of a
labelling into that of the labelling: it sends the monomial of a weight to the monomial of its
extension by zero. -/
noncomputable def subLabellingFieldHom (h : IsSubLabelling side side₀ a b) :
    FractionField R ω (edgeForm side₀) →ₐ[R] FractionField R ω (edgeForm side) :=
  FractionField.mapLattice (extendExponent b) h.edgeForm_extendExponent
    (extendExponent_injective h.edge_injective)

omit [Finite E] [Finite E₀] in
/-- The embedding of the skew fields of fractions sends the monomial of a weight to the monomial
of its extension by zero. -/
theorem subLabellingFieldHom_monomial (h : IsSubLabelling side side₀ a b) (k : E₀ → ℤ) :
    subLabellingFieldHom ω h (toFractionField ω (edgeForm side₀) (monomial ω side₀ k)) =
      toFractionField (R := R) ω (edgeForm side) (monomial ω side (extendExponent b k)) := by
  rw [monomial_eq_e, monomial_eq_e]
  exact FractionField.mapLattice_toFractionField_e _ _ _ k

/-- The embedding of the square root fraction algebra of a part is the restriction of the
embedding of the skew fields of fractions. -/
theorem coe_subLabellingHom (h : IsSubLabelling side side₀ a b)
    (x : balancedFraction ω side₀) :
    (subLabellingHom ω h x : FractionField R ω (edgeForm side)) =
      subLabellingFieldHom ω h (x : FractionField R ω (edgeForm side₀)) := by
  have key : (balancedFraction ω side).val.comp (subLabellingHom ω h) =
      (subLabellingFieldHom ω h).comp (balancedFraction ω side₀).val :=
    algHom_ext_balancedFraction ω side₀ fun k hk y hy => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.coe_val, Subalgebra.coe_val,
        coe_subLabellingHom_monomial ω h k hk y hy, hy, subLabellingFieldHom_monomial]
  exact DFunLike.congr_fun key x

end Hom

section Flip

variable {F E F₀ E₀ : Type*} [Fintype F] [Fintype F₀] [Finite E] [Finite E₀] [DecidableEq F]
  [DecidableEq E] [DecidableEq F₀] [DecidableEq E₀] {R : Type*} [CommRing R] [IsDomain R]
  (ω : Rˣ) {side side' : F → Fin 3 → E} {side₀ side₀' : F₀ → Fin 3 → E₀} {a : F₀ → F}
  {b : E₀ → E}

/-- The coordinate change of a diagonal exchange in a square of a part of the labelling
restricts to the coordinate change of the diagonal exchange of the part. -/
theorem IsHiattFlip.comp_subLabellingHom (h : IsSubLabelling side side₀ a b)
    (h' : IsSubLabelling side' side₀' a b) {g₁ g₂ : F₀} {k₁ k₂ : Fin 3}
    {θ : balancedFraction ω side' ≃ₐ[R] balancedFraction ω side}
    {θ₀ : balancedFraction ω side₀' ≃ₐ[R] balancedFraction ω side₀}
    (hθ : IsHiattFlip ω side side' (a g₁) k₁ (a g₂) k₂ θ)
    (hθ₀ : IsHiattFlip ω side₀ side₀' g₁ k₁ g₂ k₂ θ₀) :
    θ.toAlgHom.comp (subLabellingHom ω h') = (subLabellingHom ω h).comp θ₀.toAlgHom := by
  refine algHom_ext_balancedFraction ω side₀' fun k hk x hx => Subtype.ext ?_
  have h1 := hθ.2.2.2 (extendExponent b k)
    ((h'.extendExponent_mem_balancedExponents_iff k).2 hk) (subLabellingHom ω h' x)
    (coe_subLabellingHom_monomial ω h' k hk x hx)
  have h2 := hθ₀.2.2.2 k hk x hx
  change (θ (subLabellingHom ω h' x) : FractionField R ω (edgeForm side)) =
    (subLabellingHom ω h (θ₀ x) : FractionField R ω (edgeForm side))
  rw [h1, coe_subLabellingHom, h2, map_mul, flipFactor, flipFactor,
    ← dilogRatio_eq_prod, ← dilogRatio_eq_prod, DilogTwist.map_ratio,
    subLabellingFieldHom_monomial, subLabellingFieldHom_monomial,
    extendExponent_update h.edge_injective, map_nsmul,
    extendExponent_single h.edge_injective, ← h.side_eq g₁ k₁]
  simp only [h.extendExponent_side]

omit [DecidableEq F₀] [DecidableEq E₀] in
/-- The coordinate change of a diagonal exchange in a square of two triangles outside a part
of the labelling fixes the monomials of the part: it sends the monomial of the extension by zero
of a balanced weight of the part, for the labelling after the exchange, to the monomial of the
same weight for the labelling before the exchange. -/
theorem IsHiattFlip.coe_apply_subLabellingHom_of_notMem (h : IsSubLabelling side side₀ a b)
    (h' : IsSubLabelling side' side₀' a b) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (h₁ : f₁ ∉ Set.range a) (h₂ : f₂ ∉ Set.range a)
    {θ : balancedFraction ω side' ≃ₐ[R] balancedFraction ω side}
    (hθ : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ) (k : E₀ → ℤ)
    (hk : k ∈ balancedExponents side₀') (x : balancedFraction ω side₀')
    (hx : (x : FractionField R ω (edgeForm side₀')) =
      toFractionField ω (edgeForm side₀') (monomial ω side₀' k)) :
    (θ (subLabellingHom ω h' x) : FractionField R ω (edgeForm side)) =
      toFractionField ω (edgeForm side) (monomial ω side (extendExponent b k)) := by
  have h1 := hθ.2.2.2 (extendExponent b k)
    ((h'.extendExponent_mem_balancedExponents_iff k).2 hk) (subLabellingHom ω h' x)
    (coe_subLabellingHom_monomial ω h' k hk x hx)
  rw [h1, h.extendExponent_side_of_notMem k h₁, h.extendExponent_side_of_notMem k h₁,
    h.extendExponent_side_of_notMem k h₁, h.extendExponent_side_of_notMem k h₂,
    h.extendExponent_side_of_notMem k h₂]
  have h0 : extendExponent b k (side f₁ k₁) = 0 := h.extendExponent_side_of_notMem k h₁ k₁
  have h3 : Function.update (extendExponent b k) (side f₁ k₁) (0 + 0 - 0) =
      extendExponent b k := by
    rw [add_zero, sub_zero, ← h0]
    exact Function.update_eq_self _ _
  rw [h3, flipFactor, ← dilogRatio_eq_prod]
  norm_num [dilogRatio_zero]

end Flip

end ChekhovFock

end Skein
