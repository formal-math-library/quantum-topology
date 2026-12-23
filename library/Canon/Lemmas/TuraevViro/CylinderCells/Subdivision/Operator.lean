import Canon.Lemmas.StringNet.GroundStates
import Canon.Lemmas.TuraevViro.CylinderCells.ChoiceFree
import Canon.Lemmas.TuraevViro.CylinderCells.ExtendChoices
import Canon.Lemmas.TuraevViro.CylinderCells.InteriorEdge
import Canon.Lemmas.TuraevViro.CylinderCells.OperatorCongr
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.CutEdge
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Edges

/-!
# The operator of a cobordism with one cut edge

A new vertex in an edge in the interior of a combinatorial cobordism does not change the operator of
the cobordism.

## Main results

* `TuraevViro.CombinatorialCobordism.isOperator_iff_of_isSubdivision`: the cobordisms with and
  without the new vertex have the same operators.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct

namespace CombinatorialThreeManifold.IsSubdivision

variable {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
  {ι : ∀ p, M'.Dart p → M.Dart (σ p)} (h : M.IsSubdivision M' σ ι) {D V E F : Type} [Finite D]
  {N : CombinatorialMapB D V E F} {P : BoundaryPiece M N} {P' : BoundaryPiece M' N}
  (hP : ∀ d, (P.side d).1 = Sigma.map σ ι (P'.side d).1)
include h hP

/-- The free 2-cell of a face of a surface on the boundary. -/
theorem faceEquiv_face (b' : M'.FirstSides) (f : F) :
    h.faceEquiv b' (P'.face f).1 = (P.face f).1 := by
  obtain ⟨d, rfl⟩ := N.face_surjective f
  rw [P'.face_apply, P.face_apply, h.faceEquiv_faceOf, hP]

/-- The first sides of the faces of a surface on the boundary. -/
theorem base_eq {b : M.FirstSides} {b' : M'.FirstSides}
    (hb : ∀ i, M.firstSide b (M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' i))) =
      Sigma.map σ ι (M'.firstSide b' i)) : P.base b = P'.base b' := by
  refine Subtype.ext (funext fun f => P.injective (Subtype.ext ?_))
  refine (P.exists_base b f).choose_spec.2.trans (Eq.trans ?_ (hP _).symm)
  rw [← h.faceEquiv_face hP b']
  exact (hb _).trans (congrArg _ (P'.exists_base b' f).choose_spec.2.symm)

omit h in
/-- The orientation of the edges of a surface on the boundary. -/
theorem orientation_eq {o : M.EdgeOrientation} {o' : M'.EdgeOrientation}
    (ho : ∀ x, o.1 (Sigma.map σ ι x) = o'.1 x) : P.orientation o = P'.orientation o' :=
  Subtype.ext (funext fun d => (congrArg o.1 (hP d)).trans (ho _))

omit h in
/-- The boundary edge of an edge of a surface on the boundary. -/
theorem edge_eq {e₀ : M'.toCellGluing.MEdge} {ε : {e // e ≠ e₀} → M.toCellGluing.MEdge}
    (hε : ∀ x hx, ε ⟨M'.toCellGluing.edgeOf x, hx⟩ = M.toCellGluing.edgeOf (Sigma.map σ ι x))
    {a : E} (ha : (P'.edge a).1 ≠ e₀) : ε ⟨(P'.edge a).1, ha⟩ = (P.edge a).1 := by
  obtain ⟨d, rfl⟩ := N.edge_surjective a
  have h₁ : (P'.edge (N.edge d)).1 = M'.toCellGluing.edgeOf (P'.side d).1 :=
    congrArg Subtype.val (P'.edge_apply d)
  have h₂ : (P.edge (N.edge d)).1 = M.toCellGluing.edgeOf (P.side d).1 :=
    congrArg Subtype.val (P.edge_apply d)
  rw [h₂, hP, ← hε _ (h₁ ▸ ha)]
  exact congrArg ε (Subtype.ext h₁)

end CombinatorialThreeManifold.IsSubdivision

namespace CombinatorialThreeManifold

/-- Pairings with equal labels and equal colours are equal. -/
theorem dualDistrib_labelledInvariant_congr (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] {M : CombinatorialThreeManifold} {o : M.EdgeOrientation}
    {b : M.FirstSides} {X Y : M.toCellGluing.MEdge → C} (h : X = Y)
    {ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1}
    {ψ' : ∀ t : M.BoundaryFace, M.outerColours o b Y t.1} (hψ : ∀ t, HEq (ψ t) (ψ' t)) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b Y t.1.1 t.1.2 (ψ' t))
        (M.labelledInvariant k o b Y) := by
  subst h
  obtain rfl : ψ = ψ' := funext fun t => eq_of_heq (hψ t)
  rfl

end CombinatorialThreeManifold

namespace CombinatorialCobordism

open CombinatorialThreeManifold

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {W W' : CombinatorialCobordism N₁ N₂} {σ : W'.manifold.Cell ≃ W.manifold.Cell}
  {ι : ∀ p, W'.manifold.Dart p → W.manifold.Dart (σ p)}
  (h : W.manifold.IsSubdivision W'.manifold σ ι)
  (hs : ∀ x, (W.side x).1 = Sigma.map σ ι (W'.side x).1)
  {o : W.manifold.EdgeOrientation} {o' : W'.manifold.EdgeOrientation}
  {b : W.manifold.FirstSides} {b' : W'.manifold.FirstSides} {o₁ : Orientation N₁}
  {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
  (ho : ∀ x, o.1 (Sigma.map σ ι x) = o'.1 x)
  (hb : ∀ i, W.manifold.firstSide b (W.manifold.toCellGluing.faceOf
    (Sigma.map σ ι (W'.manifold.firstSide b' i))) = Sigma.map σ ι (W'.manifold.firstSide b' i))
include h hs ho hb

/-- Corresponding choices on the two manifolds give the same choices on the surfaces. -/
theorem Restricts.of_isSubdivision (hr : W'.Restricts o' b' o₁ b₁ o₂ b₂) :
    W.Restricts o b o₁ b₁ o₂ b₂ where
  sourceOrientation_eq := Eq.trans (Subtype.ext (congrArg Subtype.val
    (IsSubdivision.orientation_eq (P := W.source) (P' := W'.source) (fun d => hs (.inl d)) ho)))
    hr.sourceOrientation_eq
  sourceBase_eq := Eq.trans (Subtype.ext (congrArg (fun s f => N₁.rot⁻¹ (s.1 f))
    (h.base_eq (P := W.source) (P' := W'.source) (fun d => hs (.inl d)) hb))) hr.sourceBase_eq
  targetOrientation_eq := (IsSubdivision.orientation_eq (P := W.target) (P' := W'.target)
    (fun d => hs (.inr d)) ho).trans hr.targetOrientation_eq
  targetBase_eq := (h.base_eq (P := W.target) (P' := W'.target) (fun d => hs (.inr d)) hb).trans
    hr.targetBase_eq

variable {e₀ : W'.manifold.toCellGluing.MEdge}
  (hc : ∀ x, W.manifold.toCellGluing.flip (Sigma.map σ ι x) ∉ Set.range (Sigma.map σ ι) ↔
    W'.manifold.toCellGluing.edgeOf x = e₀)
  (he₀ : ¬ W'.manifold.toCellGluing.IsBoundaryEdge e₀)
  (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
include hc he₀

/-- The operators of the two cobordisms, written with corresponding choices. -/
theorem operatorOf_eq_of_isSubdivision (hr : W.Restricts o b o₁ b₁ o₂ b₂)
    (hr' : W'.Restricts o' b' o₁ b₁ o₂ b₂) : operatorOf hr k r Dg = operatorOf hr' k r Dg := by
  classical
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h.exists_edgeEquiv o' hc
  have hb₀ : ∀ e : W'.manifold.BoundaryEdge, e.1 ≠ e₀ := fun e he => he₀ (he ▸ e.2)
  refine operatorOf_congr k (M := W) (M' := W') (S := {e // e ≠ e₀})
    (ε₁ := fun a => ⟨_, hb₀ (W'.source.edge a)⟩) (ε₂ := fun a => ⟨_, hb₀ (W'.target.edge a)⟩)
    (ε := fun e => ψ (.inl e)) (ε' := Subtype.val) (ψ.injective.comp Sum.inl_injective)
    (fun a => IsSubdivision.edge_eq (P := W.source) (P' := W'.source) (fun d => hs (.inl d))
      (ε := fun e => ψ (.inl e)) hψ₁ _)
    (fun a => IsSubdivision.edge_eq (P := W.target) (P' := W'.target) (fun d => hs (.inr d))
      (ε := fun e => ψ (.inl e)) hψ₁ _)
    hr r Dg Subtype.val_injective (fun _ => rfl) (fun _ => rfl) hr'
    fun s u φ χ χ' hχ₁ hχ₂ hχ₁' hχ₂' => ?_
  let X : C → W'.manifold.toCellGluing.MEdge → C := fun A e =>
    if he : e = e₀ then A else (s ⟨e, he⟩).out
  have hX : ∀ A, X A e₀ = A := fun A => dif_pos rfl
  have hX' : ∀ A e he, X A e = (s ⟨e, he⟩).out := fun A e he => dif_neg he
  have hξ := fun A => exists_outerColours (X := X A) hr' (funext fun a => hX' A _ (hb₀ _))
    (funext fun a => hX' A _ (hb₀ _)) u φ
  choose ξ hξ₁ hξ₂ using hξ
  let Q : C → k := fun A => PiTensorProduct.dualDistrib (⨂ₜ[k] t : W'.manifold.BoundaryFace,
    W'.manifold.coFaceColours k o' b' (X A) t.1.1 t.1.2 (ξ A t))
      (W'.manifold.labelledInvariant k o' b' (X A))
  have hQ := finsum_pairing_tensor k o' b' he₀ hX
    (fun A B e he => (hX' A e he).trans (hX' B e he).symm) (ψ := ξ) (fun A B t => ?_) Dg.2
    (Q := Q) fun _ => rfl
  · refine (congrArg _ (finsum_eq_of_bijective (g := fun p : Bool → SimpleClass C =>
      (∏ᶠ t, PivotalCategoryB.scalarDim k (p t).out) * Q ((p true).out ⊗ (p false).out))
      (fun l t => l.1 (ψ (.inr t))) ?_ fun l => congrArg₂ (· * ·) ?_ ?_)).trans
        (Eq.trans ?_ (congrArg _ (finsum_eq_of_bijective (g := fun a : SimpleClass C =>
          PivotalCategoryB.scalarDim k a.out * Q a.out) (fun l => l.1 e₀) ?_
            fun l => congrArg₂ (· * ·) ?_ ?_)).symm)
    · refine ⟨fun l l' hl => Subtype.ext (funext fun e => ?_), fun p => ?_⟩
      · obtain ⟨e | t, rfl⟩ := ψ.surjective e
        · exact congrFun (l.2.trans l'.2.symm) e
        · exact congrFun hl t
      · refine ⟨⟨Sum.elim s p ∘ ψ.symm, funext fun e => ?_⟩, funext fun t => ?_⟩ <;> simp
    · have hε : ∀ t, ψ (.inr t) ∉ Set.range fun e => ψ (.inl e) := fun t ⟨e, he⟩ =>
        Sum.inl_ne_inr (ψ.injective he)
      refine (finprod_eq_of_bijective (g := fun e : {e // e ∉ Set.range fun e => ψ (.inl e)} =>
        PivotalCategoryB.scalarDim k (l.1 e.1).out) (fun t => ⟨ψ (.inr t), hε t⟩)
          ⟨fun t t' ht => ?_, fun ⟨e, he⟩ => ?_⟩ fun _ => rfl).symm
      · exact Sum.inr_injective (ψ.injective (congrArg Subtype.val ht))
      · obtain ⟨e | t, rfl⟩ := ψ.surjective e
        · exact absurd ⟨e, rfl⟩ he
        · exact ⟨t, rfl⟩
    · refine (h.dualDistrib_labelledInvariant_cut ho hb hc he₀ k
        (fun t => (l.1 (ψ (.inr t))).out) (fun x hx => ?_) (fun x hx => ?_) (hX _)
          fun t t' ht => ?_).symm
      · rw [hX' _ _ hx, ← hψ₁ x hx]
        exact congrArg (·.out) (congrFun l.2 ⟨_, hx⟩)
      · rw [hψ₂ x hx]
      · obtain ⟨f | f, rfl⟩ := W'.bijective_face.2 t'
        · obtain rfl : W.source.face f = t := Subtype.ext
            ((h.faceEquiv_face (P := W.source) (P' := W'.source) (fun d => hs (.inl d))
              b' f).symm.trans ht)
          exact (hξ₁ _ f).trans (hχ₁ l f).symm
        · obtain rfl : W.target.face f = t := Subtype.ext
            ((h.faceEquiv_face (P := W.target) (P' := W'.target) (fun d => hs (.inr d))
              b' f).symm.trans ht)
          exact (hξ₂ _ f).trans (hχ₂ l f).symm
    · have hD : Dg.1 ≠ 0 := ne_zero_of_sq_smul_id_eq_finsum_dim k Dg.2
      rw [hQ, h.twiceVertexNumber_eq hc he₀, pow_add, mul_assoc, ← mul_assoc (Dg.1⁻¹ ^ 2),
        ← mul_pow, inv_mul_cancel₀ hD, one_pow, one_mul]
    · refine ⟨fun l l' hl => Subtype.ext (funext fun e => ?_), fun a => ?_⟩
      · by_cases he : e = e₀
        · exact he ▸ hl
        · exact congrFun (l.2.trans l'.2.symm) ⟨e, he⟩
      · exact ⟨⟨fun e => if he : e = e₀ then a else s ⟨e, he⟩, funext fun e => dif_neg e.2⟩,
          dif_pos rfl⟩
    · have he₀' : e₀ ∉ Set.range (Subtype.val : {e // e ≠ e₀} → _) := fun ⟨e, he⟩ => e.2 he
      exact finprod_eq_single (fun e : {e // e ∉ Set.range (Subtype.val : {e // e ≠ e₀} → _)} =>
        PivotalCategoryB.scalarDim k (l.1 e.1).out) ⟨e₀, he₀'⟩ fun e he =>
          absurd (Subtype.ext (not_not.1 fun h => e.2 ⟨⟨e.1, h⟩, rfl⟩)) he
    · refine dualDistrib_labelledInvariant_congr k (funext fun e => ?_) fun t => ?_
      · by_cases he : e = e₀
        · rw [he, hX]
        · exact (congrArg (·.out) (congrFun l.2 ⟨e, he⟩)).trans (hX' _ e he).symm
      · obtain ⟨f | f, rfl⟩ := W'.bijective_face.2 t
        · exact (hχ₁' l f).trans (hξ₁ _ f).symm
        · exact (hχ₂' l f).trans (hξ₂ _ f).symm
  · obtain ⟨f | f, rfl⟩ := W'.bijective_face.2 t
    · exact (hξ₁ A f).trans (hξ₁ B f).symm
    · exact (hξ₂ A f).trans (hξ₂ B f).symm

omit ho hb

/-- **A new vertex in an edge in the interior does not change the operator of a cobordism.**  The
cobordism `W` is `W'` with the edge `e₀`, which is not on the boundary, cut in two. -/
theorem isOperator_iff_of_isSubdivision
    {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂} :
    W.IsOperator k r Dg f ↔ W'.IsOperator k r Dg f := by
  have key : ∀ {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂},
      W'.IsOperator k r Dg f → W.IsOperator k r Dg f := by
    rintro _ ⟨o', b', hr', rfl⟩
    obtain ⟨o, ho⟩ := h.exists_edgeOrientation o'
    obtain ⟨b, hb⟩ := h.exists_firstSides b'
    have hr := Restricts.of_isSubdivision h hs ho hb hr'
    exact ⟨o, b, hr, (operatorOf_eq_of_isSubdivision h hs ho hb hc he₀ k r Dg hr hr').symm⟩
  refine ⟨fun hf => ?_, key⟩
  obtain ⟨g, hg⟩ := W'.exists_isOperator k r Dg o₁ b₁ o₂ b₂
  rwa [hf.unique (key hg)]

end CombinatorialCobordism

end TuraevViro
