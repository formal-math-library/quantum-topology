/-
Pairings of a labelled combinatorial 3-manifold after a free 2-cell is cut.
-/
import Canon.Lemmas.StringNet.SphereJoinMirror
import Canon.Lemmas.TuraevViro.CylinderCells.CutSides
import Canon.Lemmas.TuraevViro.CylinderCells.InteriorTransfer

/-!
# Pairings after a free 2-cell is cut

When a free 2-cell of a labelled combinatorial 3-manifold is cut in two, the pairings with colours
of the free 2-cells stay the same, where the colour of the cut 2-cell joins those of its two parts
along the strand across the cut.

## Main results

* `TuraevViro.CombinatorialThreeManifold.dualDistrib_cutFace_joinFirst`,
  `dualDistrib_cutFace_joinLast`: the strand is the first or the last leg of the two colours.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet CombinatorialMapB
open scoped TensorProduct

section Letters

variable {C : Type u} (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)
  (X : M.toCellGluing.MEdge → C)

/-- The letters of a 2-cell are those of its sides. -/
theorem faceLetters_eq_sides (i : Σ p, M.Face p) :
    faceLetters (M.sphere i.1) (o.onCell _) (M.cellLabel X _) (b.1 _).1 i.2 =
      (M.sides b i).map fun d => (o.1 d, X (M.toCellGluing.edgeOf d)) := by
  rw [M.sides_eq_map_walk, List.map_map]
  rfl

end Letters

section Value

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The value of a graph on a sphere depends on its vertices up to equalities of their words. -/
theorem graphEvaluation_congr {D V E F : Type} [Finite D] {N : CombinatorialMapB D V E F}
    (hN : N.HasGenus 0) {o o' : Orientation N} (ho : o' = o)
    {b b' : {b : F → D // ∀ f, N.face (b f) = f}} (hb : b' = b) {X X' : E → C} (hX : X' = X)
    {φ : ∀ f, 𝟙_ C ⟶ boundaryWord N o b.1 X f} {φ' : ∀ f, 𝟙_ C ⟶ boundaryWord N o' b'.1 X' f}
    (h : ∀ f, HEq (φ' f) (φ f)) :
    graphEvaluation k N hN o' b' X' φ' = graphEvaluation k N hN o b X φ := by
  subst ho hb hX
  exact congrArg _ (funext fun f => eq_of_heq (h f))

variable (M : CombinatorialThreeManifold) (p : M.Cell) {x y : M.Dart p}
  (hx : ¬ M.toCellGluing.IsInterior ⟨p, x⟩) (hf : (M.sphere p).face x = (M.sphere p).face y)
  (hv : (M.sphere p).vert x ≠ (M.sphere p).vert y) {o : M.EdgeOrientation} {b : M.FirstSides}
  {o' : (M.cutFace p hx hf hv).EdgeOrientation} {b' : (M.cutFace p hx hf hv).FirstSides}
  {X : M.toCellGluing.MEdge → C} {X' : (M.cutFace p hx hf hv).toCellGluing.MEdge → C}

/-- **Pairings after a free 2-cell is cut.** They stay the same when the value on the sphere of the
cut cell does. -/
theorem dualDistrib_labelledInvariant_cutFace
    (H : M.CutChoices p hx hf hv o b o' b')
    (hX : ∀ d, X' ((M.cutFace p hx hf hv).toCellGluing.edgeOf (M.oldSide p hx hf hv d)) =
      X (M.toCellGluing.edgeOf d))
    {ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1}
    {ψ' : ∀ t : (M.cutFace p hx hf hv).BoundaryFace,
      (M.cutFace p hx hf hv).outerColours o' b' X' t.1}
    (hψ : ∀ t t', t.1 ≠ M.toCellGluing.faceOf ⟨p, x⟩ → M.cutFaceMap p hx hf hv t'.1 = t.1 →
      HEq (ψ' t') (ψ t))
    (hcell : ∀ (χ : ∀ f, M.outerColours o b X ⟨p, f⟩)
      (χ' : ∀ f, (M.cutFace p hx hf hv).outerColours o' b' X' ⟨M.newCell p hx hf hv, f⟩),
      (∀ t f, t.1 = ⟨p, f⟩ → HEq (χ f) (ψ t)) → (∀ t f, t.1 = ⟨M.newCell p hx hf hv, f⟩ →
        HEq (χ' f) (ψ' t)) →
      (∀ g, (M.isEdgeErasure_cutSphere p hf hv).faceMap g ≠ (M.sphere p).face x →
        HEq (χ' g) (χ ((M.isEdgeErasure_cutSphere p hf hv).faceMap g))) →
      graphEvaluation k ((M.cutFace p hx hf hv).sphere (M.newCell p hx hf hv)).mirror
          ((M.cutFace p hx hf hv).hasGenus_sphere _).mirror (mirrorOrientation _ (o'.onCell _))
          (mirrorBase _ (b'.1 _)) ((M.cutFace p hx hf hv).cellLabel X' _) χ' =
        graphEvaluation k (M.sphere p).mirror (M.hasGenus_sphere p).mirror
          (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p))
          (M.cellLabel X p) χ) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t, (M.cutFace p hx hf hv).coFaceColours k o' b' X' t.1.1 t.1.2 (ψ' t))
        ((M.cutFace p hx hf hv).labelledInvariant k o' b' X') =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) := by
  have := Fintype.ofFinite M.Cell
  have := Fintype.ofFinite (M.cutFace p hx hf hv).Cell
  have hold (q : {q // q ≠ p}) (d : M.Dart q.1) :
      M.oldSide p hx hf hv ⟨q.1, d⟩ = ⟨Sum.inl q, d⟩ := M.cutDart_of_ne p q d
  refine dualDistrib_labelledInvariant_eq_of_interior k (M.cutFaceMap p hx hf hv)
    (M.cutFaceMap_partner p hx hf hv b' b) (M.partner_eq_of_cutFaceMap p hx hf hv b' b)
    (M.cutFaceMap_injective p hx hf hv b') (fun i => ?_) (fun i hi => ?_)
    fun χ χ' h₁ h₂ h₃ => ?_
  · obtain ⟨d, rfl⟩ : ∃ d, M.toCellGluing.faceOf d = i := ⟨_, M.faceOf_firstSide b i⟩
    exact ⟨_, M.cutFaceMap_faceOf p hx hf hv d⟩
  · rw [faceLetters_eq_sides, faceLetters_eq_sides,
      M.sides_cutFace p hx hf hv b' hi (H.firstSide_eq i (M.cutFaceMap_ne p hx hf hv b' hi)),
      List.map_map]
    exact List.map_congr_left fun d _ => Prod.ext (H.orientation_eq d) (hX d)
  · have key : ∀ i, M.cutFaceMap p hx hf hv i ≠ M.toCellGluing.faceOf ⟨p, x⟩ →
        HEq (χ' i) (χ (M.cutFaceMap p hx hf hv i)) := by
      intro i hi
      by_cases h : (M.cutFace p hx hf hv).partner b' i = i
      · have h' : M.partner b (M.cutFaceMap p hx hf hv i) = M.cutFaceMap p hx hf hv i := by
          rw [← M.cutFaceMap_partner p hx hf hv b' b, h]
        refine (heq_of_eq (h₂ ⟨i, ((M.cutFace p hx hf hv).partner_eq_self_iff b' i).1 h⟩)).trans
          ((hψ ⟨_, (M.partner_eq_self_iff b _).1 h'⟩ _ hi rfl).trans (heq_of_eq (h₁ _).symm))
      · exact h₃ i h
    let e : (M.cutFace p hx hf hv).Cell → M.Cell := Sum.elim Subtype.val fun _ => p
    have he : Function.Bijective e := by
      constructor
      · rintro (q | _) (q' | _) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · exact absurd h q.2
        · exact absurd h.symm q'.2
        · rfl
      · intro q
        by_cases hq : q = p
        · exact ⟨Sum.inr (), hq.symm⟩
        · exact ⟨Sum.inl ⟨q, hq⟩, rfl⟩
    refine Fintype.prod_bijective e he _ _ ?_
    rintro (q | _)
    · have hq (f : M.Face q.1) : (⟨q.1, f⟩ : Σ q, M.Face q) ≠ M.toCellGluing.faceOf ⟨p, x⟩ :=
        fun h => q.2 (congrArg Sigma.fst h)
      refine graphEvaluation_congr k (N := (M.sphere q.1).mirror) (M.hasGenus_sphere q.1).mirror
        (congrArg (mirrorOrientation (M.sphere q.1)) (Subtype.ext (funext fun d => ?_)))
        (congrArg (mirrorBase (M.sphere q.1)) (Subtype.ext (funext fun f => ?_)))
        (funext fun e => ?_) fun f => key ⟨Sum.inl q, f⟩ (hq f)
      · exact (congrArg o'.1 (hold q d)).symm.trans (H.orientation_eq _)
      · exact eq_of_heq (Sigma.mk.inj ((H.firstSide_eq ⟨Sum.inl q, f⟩ (hq f)).trans (hold q _))).2
      · obtain ⟨d, rfl⟩ := (M.sphere q.1).edge_surjective e
        exact (congrArg (fun d => X' ((M.cutFace p hx hf hv).toCellGluing.edgeOf d))
          (hold q d)).symm.trans (hX _)
    · refine hcell (fun f => χ ⟨p, f⟩) (fun f => χ' ⟨M.newCell p hx hf hv, f⟩) ?_ ?_
        fun g hg => key ⟨M.newCell p hx hf hv, g⟩ ?_
      · exact fun t f h => (congr_arg_heq χ h.symm).trans (heq_of_eq (h₁ t))
      · exact fun t f h => (congr_arg_heq χ' h.symm).trans (heq_of_eq (h₂ t))
      · exact fun h => hg (eq_of_heq (Sigma.mk.inj h).2)

omit [Category.{v} C] [MonoidalCategory C] in
/-- The old edges of the new cell have their old labels. -/
theorem cellLabel_newCell (hX : ∀ d, X' ((M.cutFace p hx hf hv).toCellGluing.edgeOf
      (M.oldSide p hx hf hv d)) = X (M.toCellGluing.edgeOf d)) (z : M.Dart p) :
    M.cellLabel X p ((M.sphere p).edge z) = (M.cutFace p hx hf hv).cellLabel X' _
      (((M.cutFace p hx hf hv).sphere (M.newCell p hx hf hv)).edge (Sum.inl z)) :=
  ((congrArg (fun d => X' ((M.cutFace p hx hf hv).toCellGluing.edgeOf d))
    (M.cutDart_inl p z)).symm.trans (hX ⟨p, z⟩)).symm

/-- **Pairings after a free 2-cell is cut**, the strand across the cut being the first leg of the
two new colours. -/
theorem dualDistrib_cutFace_joinFirst
    (H : M.CutChoices p hx hf hv o b o' b')
    (hX : ∀ d, X' ((M.cutFace p hx hf hv).toCellGluing.edgeOf (M.oldSide p hx hf hv d)) =
      X (M.toCellGluing.edgeOf d))
    (hnew : ∀ i, (M.cutFace p hx hf hv).firstSide b'
      ((M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv i)) =
        (M.cutFace p hx hf hv).toCellGluing.step (M.newSide p hx hf hv i))
    {t₀ : M.BoundaryFace} (ht₀ : t₀.1 = M.toCellGluing.faceOf ⟨p, x⟩)
    {t₁ t₂ : (M.cutFace p hx hf hv).BoundaryFace}
    (ht₁ : t₁.1 = (M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv true))
    (ht₂ : t₂.1 = (M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv false))
    {s : Bool} (hs : s = o'.1 (M.newSide p hx hf hv false)) {Z : C}
    (hZ : Z = X' ((M.cutFace p hx hf hv).toCellGluing.edgeOf (M.newSide p hx hf hv false)))
    {A B : List (Bool × C)}
    (hA : (faceLetters ((M.cutFace p hx hf hv).sphere t₁.1.1) (o'.onCell _)
      ((M.cutFace p hx hf hv).cellLabel X' _) (b'.1 _).1 t₁.1.2).reverse.map
        (fun p => (!p.1, p.2)) = (s, Z) :: A)
    (hB : (faceLetters ((M.cutFace p hx hf hv).sphere t₂.1.1) (o'.onCell _)
      ((M.cutFace p hx hf hv).cellLabel X' _) (b'.1 _).1 t₂.1.2).reverse.map
        (fun p => (!p.1, p.2)) = (!s, Z) :: B)
    {ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1}
    {ψ' : ∀ t : (M.cutFace p hx hf hv).BoundaryFace,
      (M.cutFace p hx hf hv).outerColours o' b' X' t.1}
    (hψ : ∀ t t', t ≠ t₀ → M.cutFaceMap p hx hf hv t'.1 = t.1 → HEq (ψ' t') (ψ t))
    {φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) ((s, Z) :: A)}
    {φ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) ((!s, Z) :: B)}
    (h₁ : HEq φ₁ (ψ' t₁)) (h₂ : HEq φ₂ (ψ' t₂)) (h₀ : HEq (ψ t₀) (joinFirstWords s Z A B φ₁ φ₂)) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t, (M.cutFace p hx hf hv).coFaceColours k o' b' X' t.1.1 t.1.2 (ψ' t))
        ((M.cutFace p hx hf hv).labelledInvariant k o' b' X') =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) := by
  obtain ⟨_, h₃⟩ := t₁
  obtain ⟨_, h₄⟩ := t₂
  subst hs hZ ht₁ ht₂
  refine M.dualDistrib_labelledInvariant_cutFace k p hx hf hv H hX
    (fun t t' ht => hψ t t' fun e => ht (e ▸ ht₀)) fun χ χ' a a' a'' => Eq.symm ?_
  refine graphEvaluation_mirror_joinFirst k ((M.cutFace p hx hf hv).hasGenus_sphere _)
    (M.hasGenus_sphere p) (M.isEdgeErasure_newCell p hx hf hv) H.onCell_inl
    (eq_of_heq (Sigma.mk.inj (hnew false)).2) (eq_of_heq (Sigma.mk.inj (hnew true)).2)
    H.base_corner (fun f => H.base_newCell) (M.cellLabel_newCell p hx hf hv hX)
    ((faceLetters_mirror ..).trans hA) ((faceLetters_mirror ..).trans hB)
    (h₁.trans (a' _ _ rfl).symm) (h₂.trans (a' _ _ rfl).symm) ((a t₀ _ (ht₀.trans ?_)).trans h₀)
    fun f hf₁ hf₂ => (a'' f (M.faceMap_newCell_ne p hx hf hv hf₁ hf₂)).symm
  exact congrArg (Sigma.mk p) (hf.trans (congrArg _ (M.flip_corner_cutSphere p hf hv)).symm)

/-- **Pairings after a free 2-cell is cut**, the strand across the cut being the last leg of the two
new colours. -/
theorem dualDistrib_cutFace_joinLast
    (H : M.CutChoices p hx hf hv o b o' b')
    (hX : ∀ d, X' ((M.cutFace p hx hf hv).toCellGluing.edgeOf (M.oldSide p hx hf hv d)) =
      X (M.toCellGluing.edgeOf d))
    (hnew : ∀ i, (M.cutFace p hx hf hv).firstSide b'
      ((M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv i)) =
        M.newSide p hx hf hv i)
    {t₀ : M.BoundaryFace} (ht₀ : t₀.1 = M.toCellGluing.faceOf ⟨p, x⟩)
    {t₁ t₂ : (M.cutFace p hx hf hv).BoundaryFace}
    (ht₁ : t₁.1 = (M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv false))
    (ht₂ : t₂.1 = (M.cutFace p hx hf hv).toCellGluing.faceOf (M.newSide p hx hf hv true))
    {s : Bool} (hs : s = o'.1 (M.newSide p hx hf hv false)) {Z : C}
    (hZ : Z = X' ((M.cutFace p hx hf hv).toCellGluing.edgeOf (M.newSide p hx hf hv false)))
    {A B : List (Bool × C)}
    (hA : (faceLetters ((M.cutFace p hx hf hv).sphere t₁.1.1) (o'.onCell _)
      ((M.cutFace p hx hf hv).cellLabel X' _) (b'.1 _).1 t₁.1.2).reverse.map
        (fun p => (!p.1, p.2)) = A ++ [(!s, Z)])
    (hB : (faceLetters ((M.cutFace p hx hf hv).sphere t₂.1.1) (o'.onCell _)
      ((M.cutFace p hx hf hv).cellLabel X' _) (b'.1 _).1 t₂.1.2).reverse.map
        (fun p => (!p.1, p.2)) = B ++ [(s, Z)])
    {ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1}
    {ψ' : ∀ t : (M.cutFace p hx hf hv).BoundaryFace,
      (M.cutFace p hx hf hv).outerColours o' b' X' t.1}
    (hψ : ∀ t t', t ≠ t₀ → M.cutFaceMap p hx hf hv t'.1 = t.1 → HEq (ψ' t') (ψ t))
    {φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A ++ [(!s, Z)])}
    {φ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (B ++ [(s, Z)])}
    (h₁ : HEq φ₁ (ψ' t₁)) (h₂ : HEq φ₂ (ψ' t₂)) (h₀ : HEq (ψ t₀) (joinLastWords s Z A B φ₁ φ₂)) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t, (M.cutFace p hx hf hv).coFaceColours k o' b' X' t.1.1 t.1.2 (ψ' t))
        ((M.cutFace p hx hf hv).labelledInvariant k o' b' X') =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) := by
  obtain ⟨_, h₃⟩ := t₁
  obtain ⟨_, h₄⟩ := t₂
  subst hs hZ ht₁ ht₂
  refine M.dualDistrib_labelledInvariant_cutFace k p hx hf hv H hX
    (fun t t' ht => hψ t t' fun e => ht (e ▸ ht₀)) fun χ χ' a a' a'' => Eq.symm ?_
  refine graphEvaluation_mirror_joinLast k ((M.cutFace p hx hf hv).hasGenus_sphere _)
    (M.hasGenus_sphere p) (M.isEdgeErasure_newCell p hx hf hv) H.onCell_inl
    (eq_of_heq (Sigma.mk.inj (hnew false)).2) (eq_of_heq (Sigma.mk.inj (hnew true)).2)
    H.base_corner (fun f => H.base_newCell) (M.cellLabel_newCell p hx hf hv hX)
    ((faceLetters_mirror ..).trans hA) ((faceLetters_mirror ..).trans hB)
    (h₁.trans (a' _ _ rfl).symm) (h₂.trans (a' _ _ rfl).symm) ((a t₀ _ (ht₀.trans ?_)).trans h₀)
    fun f hf₁ hf₂ => (a'' f (M.faceMap_newCell_ne p hx hf hv hf₁ hf₂)).symm
  exact congrArg (Sigma.mk p) (hf.trans (congrArg _ (M.flip_corner_cutSphere p hf hv)).symm)

end Value

end TuraevViro.CombinatorialThreeManifold
