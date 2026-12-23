import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Calculus
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.InvertibleCells

/-!
# Adjoint pairs in the calculus of triangles

In an injectively fibrant `n`-fold Segal space prisms are cells over chains of two morphisms, and
two morphisms are adjoint exactly when some unit and counit satisfy both triangle identities in
the calculus of triangles. The triangle composites of an adjoint pair are only known to be
identities among cells with free ends, so are isomorphisms, and the counit is corrected.

## Main results

* `Canon.MultiSimplicialSpace.exists_isZigzag_of_isAdjointPair`,
  `Canon.MultiSimplicialSpace.isAdjointPair_of_isZigzag`.
-/

open CategoryTheory Simplicial Opposite

namespace Canon.MultiSimplicialSpace

open TriangleCalculus

section Component

variable {m : ℕ} {Y : MultiSimplicialSpace.{0} (m + 1)}

/-- A morphism which is an invertible edge has an inverse component. -/
theorem isIso_componentCategory_of_isInvertibleEdge (hY : IsInjectivelyFibrant Y)
    (hS : ∀ l, (Y.direction 0 l).IsSegalSpace) {x y : Y.Object} (f : (Hom x y).Object)
    (hf : (firstLine Y).IsInvertibleEdge f.1) :
    @IsIso Y.Object (componentCategory hY hS) x y (SSet.π₀.mk f) := by
  let hl := isSegalSpace_firstLine hY hS
  have := hl.isKan
  open SimplicialSpace in
  let a : HomotopyCategory (firstLine Y) hl := ⟨lineObject x⟩
  let b : SimplicialSpace.HomotopyCategory (firstLine Y) hl := ⟨lineObject y⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := SimplicialSpace.HomotopyCategory.exists_conj hl
    (a := a) (b := b) (SimplicialSpace.vertexFibre.ofSimplex (b := ⦋1⦌) f.1 (vertexMap_hom f))
  have he := (SimplicialSpace.HomotopyCategory.isInvertibleEdge_iff_isIso hl f.1).1 hf
  have hiso : IsIso (show a ⟶ b from morphismClass f) := by
    rw [show (show a ⟶ b from morphismClass f) = _ from hpq]
    exact @IsIso.comp_isIso _ _ _ _ _ p _ hp (@IsIso.comp_isIso _ _ _ _ _ _ q he hq)
  obtain ⟨d, hd, hd'⟩ := hiso.out
  let _ : Category.{0} Y.Object := componentCategory hY hS
  obtain ⟨g, hg⟩ := morphismClass_surjective hY d
  obtain ⟨h, e, hc⟩ := exists_morphismClass_comp hY hS f g
  obtain ⟨h', e', hc'⟩ := exists_morphismClass_comp hY hS g f
  exact ⟨⟨SSet.π₀.mk g,
    e.trans (π₀_mk_eq_of_morphismClass_eq hY (by rw [hc, hg, morphismClass_identity]; exact hd)),
    e'.trans (π₀_mk_eq_of_morphismClass_eq hY
      (by rw [hc', hg, morphismClass_identity]; exact hd'))⟩⟩

end Component

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 2)} {x y z : X.Object}

section Prisms

variable {p p' : (Hom x y).Object} {q q' : (Hom y z).Object} {r r' : (Hom x z).Object}
  {σ σ' : X.Simplices 2}

/-- The cell of an identity 2-morphism. -/
theorem homι_identity_val (p : (Hom x y).Object) :
    ((homι x y).app _).app _ (identity p).1 = identityCell p :=
  map_degenerate (homι x y) p _

/-- A prism between 2-morphisms is a cell over the chains of two morphisms. -/
theorem IsPrism.exists_isHComp {W : Simplices (X.slice.obj (op ⦋2⦌)) 1} {f : (Hom p p').Object}
    {g : (Hom q q').Object} (hW : IsPrism W (((homι x y).app _).app _ f.1)
      (((homι y z).app _).app _ g.1) σ σ') (hσ : IsComposite p q r σ)
    (hσ' : IsComposite p' q' r' σ') :
    ∃ h : (Hom r r').Object, IsHComp hσ hσ' f g h ∧
      horizontalFace 1 W = ((homι x z).app _).app _ h.1 := by
  obtain ⟨h₂, h₀, h₁, h₀'⟩ := hW
  let k : MultiSimplex (n + 1) := (MultiSimplex.cons n).obj (⦋1⦌, MultiSimplex.zero n)
  have vert : ∀ i : Fin 3,
      Object.map (sliceMap (X.slice.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op) _) W =
        objectSimplex (![x, y, z] i) k := fun i ↦ by
    have part : ∀ {κ : (⦋0⦌ : SimplexCategory) ⟶ ⦋2⦌} (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌)
        (η : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌), η ≫ θ = κ →
        Object.map (sliceMap (X.slice.map η.op) _)
          (Object.map (sliceMap (X.slice.map θ.op) _) W) =
            Object.map (sliceMap (X.slice.map κ.op) _) W :=
      fun θ η h ↦ h ▸ cellPart_cellPart θ η W
    fin_cases i
    · exact ((part (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ (1 : Fin 2))
        (by decide)).symm.trans
          (congrArg (Object.map (sliceMap (X.slice.map _) _)) h₂)).trans (cellPart_end f).1
    · exact ((part (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ (0 : Fin 2))
        (by decide)).symm.trans
          (congrArg (Object.map (sliceMap (X.slice.map _) _)) h₂)).trans (cellPart_end f).2
    · exact ((part (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.δ (0 : Fin 2))
        (by decide)).symm.trans
          (congrArg (Object.map (sliceMap (X.slice.map _) _)) h₀)).trans (cellPart_end g).2
  have mem : W ∈ (chainSubcomplex (a := ⦋2⦌) ![x, y, z] k).obj (op ⦋0⦌) := by
    refine (mem_chainSubcomplex_iff _ _ _).2 fun i ↦ (vert i).trans ?_
    exact (Functor.map_id_apply _ _ _).symm.trans
      (congrArg (fun θ ↦ ((X.slice.obj (op ⦋0⦌)).obj _).map θ _) (Subsingleton.elim _ _))
  let W' : Simplices (chainSpace (a := ⦋2⦌) ![x, y, z]) 1 := ⟨W, mem⟩
  have v₀ : simplexVertex 0 W' = objectSimplex (triangleObject hσ) (MultiSimplex.zero n) :=
    Subtype.ext ((congrArg (subsimplex · W) (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 =
      SimplexCategory.δ (1 : Fin 2) by decide)).trans h₁)
  have v₁ : simplexVertex 1 W' = objectSimplex (triangleObject hσ') (MultiSimplex.zero n) :=
    Subtype.ext ((congrArg (subsimplex · W) (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 =
      SimplexCategory.δ (0 : Fin 2) by decide)).trans h₀')
  obtain ⟨h, hh⟩ := exists_hom_of_vertices (x := r) (y := r')
    (Object.map (sliceMap (longEdge x y z) _) W')
    ((simplexVertex_map_eq _ v₀).trans
      (congrArg (objectSimplex · _) (triangleObject_longEdge hσ)))
    ((simplexVertex_map_eq _ v₁).trans
      (congrArg (objectSimplex · _) (triangleObject_longEdge hσ')))
  exact ⟨h, ⟨W', v₀, v₁, Subtype.ext h₂, Subtype.ext h₀, hh.symm⟩,
    (congrArg Subtype.val hh).symm⟩

/-- A cell over the chains of two morphisms is a prism between 2-morphisms. -/
theorem IsHComp.exists_isPrism {hσ : IsComposite p q r σ} {hσ' : IsComposite p' q' r' σ'}
    {f : (Hom p p').Object} {g : (Hom q q').Object} {h : (Hom r r').Object}
    (H : IsHComp hσ hσ' f g h) :
    ∃ W, IsPrism W (((homι x y).app _).app _ f.1) (((homι y z).app _).app _ g.1) σ σ' ∧
      horizontalFace 1 W = ((homι x z).app _).app _ h.1 := by
  obtain ⟨W, v₀, v₁, hf, hg, hh⟩ := H
  refine ⟨W.1, ⟨congrArg Subtype.val hf, congrArg Subtype.val hg, ?_, ?_⟩,
    congrArg Subtype.val hh⟩
  · exact (congrArg (fun θ ↦ subsimplex (X := X.slice.obj (op ⦋2⦌)) θ W.1)
        (show SimplexCategory.δ (1 : Fin 2) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)).trans (congrArg Subtype.val v₀)
  · exact (congrArg (fun θ ↦ subsimplex (X := X.slice.obj (op ⦋2⦌)) θ W.1)
        (show SimplexCategory.δ (0 : Fin 2) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide)).trans (congrArg Subtype.val v₁)

end Prisms

variable (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)

include hX hN in
/-- Two 2-morphisms composing to an identity among cells with free ends compose to an
isomorphism. -/
theorem isIso_of_composesToIdentity {f k : (Hom x y).Object} (a : (Hom f k).Object)
    (b : (Hom k f).Object)
    (h : ComposesToIdentity f (((homι x y).app _).app _ a.1) (((homι x y).app _).app _ b.1)) :
    @IsIso (Hom x y).Object (homCategory hX hN x y) f f
      (componentComp (isInjectivelyFibrant_hom x y hX) (fun l ↦ (hN.hom hX x y).isSegal 0 l)
        (SSet.π₀.mk a) (SSet.π₀.mk b)) := by
  have hH := isInjectivelyFibrant_hom x y hX
  have hS : ∀ l, ((Hom x y).direction 0 l).IsSegalSpace := fun l ↦ (hN.hom hX x y).isSegal 0 l
  obtain ⟨c, σ, hσ⟩ := exists_isComposite_of_isSegalSpace hH hS a b
  rw [componentComp_eq hH hS hσ]
  obtain ⟨P, w, hP₂, hP₀, hP₁, hw⟩ := h
  have hY := isInjectivelyFibrant_slice_obj hX ⦋1⦌
  have hS₂ : ∀ l, ((X.slice.obj (op ⦋1⦌)).direction 0 l).IsSegalSpace := fun l ↦
    (hN.isSegal 1 ((MultiSimplex.cons (n + 1)).obj (⦋1⦌, l))).of_levelwise_target
      (F := ((directionSecondIso X ⦋1⦌).app (op l)).hom)
      (fun a ↦ IsWeakEquivalence.of_isIso (((directionSecondIso X ⦋1⦌).app (op l)).hom.app a))
      fun _ ↦ IsInjectivelyFibrant.kanComplex_obj hY _
  have H : SSet.π₀.mk (Object.map (mapHom (homι x y) f f) c) =
      SSet.π₀.mk (Object.map (mapHom (homι x y) f f) (identity f)) :=
    (IsComposite.π₀_mk_eq hY (isSegalSpace_firstLine hY hS₂) (hσ.map (homι x y))
      (σ' := P) (f' := Object.map (mapHom (homι x y) f k) a)
      (g' := Object.map (mapHom (homι x y) k f) b) (h' := Object.map (mapHom (homι x y) f f) w)
      ⟨hP₂, hP₀, hP₁⟩ rfl rfl).trans (π₀_mk_map _ hw)
  refine isIso_componentCategory_of_isInvertibleEdge hH hS c ?_
  have e := π₀_mk_edge_eq_of_homι hX hN H
  have hid : (firstLine (Hom x y)).IsInvertibleEdge (identity f).1 := by
    have e : ((firstLine (Hom x y)).σ 0).app _ (lineObject f) = (identity f).1 :=
      map_degenerate_self f _
    exact e ▸ (firstLine (Hom x y)).isInvertibleEdge_σ (lineObject f)
  obtain ⟨⟨s, z, h₁, h₂⟩, t, z', h₃, h₄⟩ := hid
  exact ⟨⟨s, z, h₁.trans e.symm, h₂⟩, t, z', h₃.trans e.symm, h₄⟩

/-- An adjoint pair gives a unit and a counit satisfying both triangle identities in the calculus
of triangles. -/
theorem exists_isZigzag_of_isAdjointPair {f : (Hom x y).Object} {g : (Hom y x).Object}
    (h : IsAdjointPair f g) :
    ∃ (b : (Hom x x).Object) (a : (Hom y y).Object) (β : Triangle f g b) (α : Triangle g f a)
      (u : SSet.π₀ ((Hom (identity x) b).obj (op (MultiSimplex.zero n))))
      (v : SSet.π₀ ((Hom a (identity y)).obj (op (MultiSimplex.zero n)))),
      IsZigzag (A := triangleCalculus hX hN) f g β α u v ∧
        IsZigzag (A := (triangleCalculus hX hN).op) g f β α u v := by
  obtain ⟨b, a, β, α, u, v, hβ, hα, ⟨T, W, V, hT₃, hT₀, hW, hV, hc⟩,
    ⟨T', W', V', hT'₃, hT'₀, hW', hV', hc'⟩⟩ := h
  rw [← homι_identity_val] at hW hV hW' hV'
  have vert : ∀ {x y : X.Object} {p : (Hom x y).Object} {q : (Hom y x).Object}
      {pq : (Hom x x).Object} {qp : (Hom y y).Object} {τ₀ τ₃ : X.Simplices 2}
      {U : X.Simplices 3}, IsComposite p q pq τ₃ → IsComposite q p qp τ₀ → face 3 U = τ₃ →
      face 0 U = τ₀ →
      ∀ i, simplexVertex i U = objectSimplex (![x, y, x, y] i) (MultiSimplex.zero (n + 1)) := by
    intro x y p q pq qp τ₀ τ₃ U h₃ h₀ e₃ e₀ i
    fin_cases i
    · exact simplexVertex_of_part e₃ 0 (h₃.simplexVertex_eq 0)
    · exact simplexVertex_of_part e₃ 1 (h₃.simplexVertex_eq 1)
    · exact simplexVertex_of_part e₃ 2 (h₃.simplexVertex_eq 2)
    · exact simplexVertex_of_part e₀ 2 (h₀.simplexVertex_eq 2)
  let e := polygonEdge (vert hβ hα hT₃ hT₀) 0 3 (by decide)
  let e' := polygonEdge (vert hα hβ hT'₃ hT'₀) 0 3 (by decide)
  have c₁ : IsComposite b f e (face 1 T) := isComposite_subsimplex T _
    ((subsimplex_of_part hT₃ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans hβ.2.2)
    ((subsimplex_of_part hT₀ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans hα.2.1)
    (congrArg (subsimplex · T) (show _ = SimplexCategory.mkOfLe (0 : Fin 4) 3 _ by decide))
  have c₂ : IsComposite f a e (face 2 T) := isComposite_subsimplex T _
    ((subsimplex_of_part hT₃ (η := SimplexCategory.δ (2 : Fin 3)) (by decide)).trans hβ.1)
    ((subsimplex_of_part hT₀ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans hα.2.2)
    (congrArg (subsimplex · T) (show _ = SimplexCategory.mkOfLe (0 : Fin 4) 3 _ by decide))
  have c₁' : IsComposite a g e' (face 1 T') := isComposite_subsimplex T' _
    ((subsimplex_of_part hT'₃ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans hα.2.2)
    ((subsimplex_of_part hT'₀ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans hβ.2.1)
    (congrArg (subsimplex · T') (show _ = SimplexCategory.mkOfLe (0 : Fin 4) 3 _ by decide))
  have c₂' : IsComposite g b e' (face 2 T') := isComposite_subsimplex T' _
    ((subsimplex_of_part hT'₃ (η := SimplexCategory.δ (2 : Fin 3)) (by decide)).trans hα.1)
    ((subsimplex_of_part hT'₀ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans hβ.2.2)
    (congrArg (subsimplex · T') (show _ = SimplexCategory.mkOfLe (0 : Fin 4) 3 _ by decide))
  obtain ⟨W₀, HW, eW⟩ := hW.exists_isHComp (leftTriangle f).2 c₁
  obtain ⟨V₀, HV, eV⟩ := hV.exists_isHComp c₂ (rightTriangle f).2
  obtain ⟨W₀', HW', eW'⟩ := hW'.exists_isHComp (rightTriangle g).2 c₂'
  obtain ⟨V₀', HV', eV'⟩ := hV'.exists_isHComp c₁' (leftTriangle g).2
  rw [eW, eV] at hc
  rw [eW', eV'] at hc'
  have i₁ := isIso_of_composesToIdentity hX hN W₀ V₀ hc
  have i₂ := isIso_of_composesToIdentity hX hN W₀' V₀' hc'
  rw [← hcompClass_eq hX hN HW, ← hcompClass_eq hX hN HV] at i₁
  rw [← hcompClass_eq hX hN HW', ← hcompClass_eq hX hN HV'] at i₂
  obtain ⟨v', h₁, h₂⟩ := exists_isZigzag_of_isIso (A := triangleCalculus hX hN) (f := f) (g := g)
    (β := ⟨β, hβ⟩) (α := ⟨α, hα⟩) (u := SSet.π₀.mk u) (v := SSet.π₀.mk v)
    (t₁ := ⟨face 1 T, c₁⟩) (t₂ := ⟨face 2 T, c₂⟩) ⟨T, hT₀, rfl, rfl, hT₃⟩ i₁
    (t₁' := ⟨face 1 T', c₁'⟩) (t₂' := ⟨face 2 T', c₂'⟩) ⟨T', hT'₀, rfl, rfl, hT'₃⟩ i₂
  exact ⟨b, a, ⟨β, hβ⟩, ⟨α, hα⟩, SSet.π₀.mk u, v', h₁, h₂⟩

/-- A unit and a counit satisfying both triangle identities in the calculus of triangles give an
adjoint pair. -/
theorem isAdjointPair_of_isZigzag {f : (Hom x y).Object} {g : (Hom y x).Object}
    {b : (Hom x x).Object} {a : (Hom y y).Object} {β : Triangle f g b} {α : Triangle g f a}
    {u : SSet.π₀ ((Hom (identity x) b).obj (op (MultiSimplex.zero n)))}
    {v : SSet.π₀ ((Hom a (identity y)).obj (op (MultiSimplex.zero n)))}
    (h₁ : IsZigzag (A := triangleCalculus hX hN) f g β α u v)
    (h₂ : IsZigzag (A := (triangleCalculus hX hN).op) g f β α u v) : IsAdjointPair f g := by
  obtain ⟨u, rfl⟩ := u.mk_surjective
  obtain ⟨v, rfl⟩ := v.mk_surjective
  obtain ⟨e, t₁, t₂, ⟨T, hT₀, hT₁, hT₂, hT₃⟩, hz⟩ := h₁
  obtain ⟨e', t₁', t₂', ⟨T', hT'₀, hT'₁, hT'₂, hT'₃⟩, hz'⟩ := h₂
  have hS := hN.isSegalSpace_direction_zero
  obtain ⟨W₀, HW⟩ := exists_isHComp hX hS (leftTriangle f).2 t₁.2 u (identity f)
  obtain ⟨V₀, HV⟩ := exists_isHComp hX hS t₂.2 (rightTriangle f).2 (identity f) v
  obtain ⟨W₀', HW'⟩ := exists_isHComp hX hS (rightTriangle g).2 t₁'.2 (identity g) u
  obtain ⟨V₀', HV'⟩ := exists_isHComp hX hS t₂'.2 (leftTriangle g).2 v (identity g)
  have composes : ∀ {x y : X.Object} {f k : (Hom x y).Object} (a : (Hom f k).Object)
      (b : (Hom k f).Object),
      componentComp (isInjectivelyFibrant_hom x y hX) (fun l ↦ (hN.hom hX x y).isSegal 0 l)
          (SSet.π₀.mk a) (SSet.π₀.mk b) = SSet.π₀.mk (identity f) →
        ComposesToIdentity f (((homι x y).app _).app _ a.1) (((homι x y).app _).app _ b.1) := by
    intro x y f k a b h
    obtain ⟨c, σ, hσ⟩ := exists_isComposite_of_isSegalSpace (isInjectivelyFibrant_hom x y hX)
      (fun l ↦ (hN.hom hX x y).isSegal 0 l) a b
    exact ⟨σ.1, c, congrArg Subtype.val hσ.1, congrArg Subtype.val hσ.2.1,
      congrArg Subtype.val hσ.2.2, (componentComp_eq _ _ hσ).symm.trans h⟩
  have hc := composes W₀ V₀ (by
    rw [← hcompClass_eq hX hN HW, ← hcompClass_eq hX hN HV]; exact hz)
  have hc' := composes W₀' V₀' (by
    rw [← hcompClass_eq hX hN HW', ← hcompClass_eq hX hN HV']; exact hz')
  obtain ⟨W, hW, eW⟩ := HW.exists_isPrism
  obtain ⟨V, hV, eV⟩ := HV.exists_isPrism
  obtain ⟨W', hW', eW'⟩ := HW'.exists_isPrism
  obtain ⟨V', hV', eV'⟩ := HV'.exists_isPrism
  rw [← eW, ← eV] at hc
  rw [← eW', ← eV'] at hc'
  rw [homι_identity_val, ← hT₁] at hW
  rw [homι_identity_val, ← hT₂] at hV
  rw [homι_identity_val, ← hT'₂] at hW'
  rw [homι_identity_val, ← hT'₁] at hV'
  exact ⟨b, a, β.1, α.1, u, v, β.2, α.2, ⟨T, W, V, hT₃, hT₀, hW, hV, hc⟩,
    ⟨T', W', V', hT'₃, hT'₀, hW', hV', hc'⟩⟩

end Canon.MultiSimplicialSpace
