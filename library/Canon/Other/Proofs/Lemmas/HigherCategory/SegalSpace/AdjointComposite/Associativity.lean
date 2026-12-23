import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Horizontal

/-!
# Degenerate and associated horizontal composites

A degenerate triangle composes a 2-morphism with an identity to itself, and along a tetrahedron
horizontal composition is associative.

## Main results

* `Canon.MultiSimplicialSpace.exists_isHComp_assoc`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (lift fst snd)

namespace Canon.MultiSimplicialSpace

section ChainPart

variable {m : ℕ} {S : MultiSimplicialSpace.{0} (m + 1)}

/-- The part of chains along a map of ordinals, through given objects. -/
def chainPart {a b : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌) (v : Fin (a + 1) → S.Object)
    (v' : Fin (b + 1) → S.Object) (h : ∀ i, v' i = v (θ.toOrderHom i)) :
    chainSpace (a := ⦋a⦌) v ⟶ chainSpace (a := ⦋b⦌) v' where
  app k := SSet.Subcomplex.lift ((chainι v).app k ≫ (S.slice.map θ.op).app k) (by
    rintro l _ ⟨⟨σ, hσ⟩, rfl⟩ i
    rw [h i]
    exact (((chainRestrict θ v).app k).app l ⟨σ, hσ⟩).2 i)
  naturality k k' g := by
    ext l σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((S.slice.map θ.op).naturality g) l) σ.1

/-- The vertices of a degenerate simplex are degenerate. -/
theorem simplexVertex_degenerate (s : S.Object) {a : ℕ} (e : Fin (a + 1)) :
    simplexVertex e (degenerate s ((MultiSimplex.cons m).obj (⦋a⦌, MultiSimplex.zero m))) =
      objectSimplex s (MultiSimplex.zero m) :=
  map_degenerate_self s _

end ChainPart

variable {n : ℕ} {X : MultiSimplicialSpace.{0} (n + 2)} {x y z w : X.Object}

/-- Parts of parts of cells are parts. -/
theorem cellPart_cellPart {a b c : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (θ' : (⦋c⦌ : SimplexCategory) ⟶ ⦋b⦌) {d : ℕ} (U : Simplices (X.slice.obj (op ⦋a⦌)) d) :
    Object.map (sliceMap (X.slice.map θ'.op) _) (Object.map (sliceMap (X.slice.map θ.op) _) U) =
      Object.map (sliceMap (X.slice.map (θ' ≫ θ).op) _) U :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (X.slice.map_comp θ.op θ'.op) _) _) U).symm

/-- A triangle composes identities to an identity. -/
theorem isHComp_identity {p : (Hom x y).Object} {q : (Hom y z).Object} {r : (Hom x z).Object}
    {σ : X.Simplices 2} (hσ : IsComposite p q r σ) :
    IsHComp hσ hσ (identity p) (identity q) (identity r) :=
  ⟨degenerate (triangleObject hσ) _, simplexVertex_degenerate _ 0, simplexVertex_degenerate _ 1,
    (map_degenerate (firstEdge x y z) _ _).trans
      (congrArg (degenerate · _) (triangleObject_firstEdge hσ)),
    (map_degenerate (secondEdge x y z) _ _).trans
      (congrArg (degenerate · _) (triangleObject_secondEdge hσ)),
    (map_degenerate (longEdge x y z) _ _).trans
      (congrArg (degenerate · _) (triangleObject_longEdge hσ))⟩

/-- The part of a 2-morphism at an end is the degenerate object. -/
theorem cellPart_end {p p' : (Hom x y).Object} (g : (Hom p p').Object) :
    Object.map (sliceMap (X.slice.map (SimplexCategory.δ (1 : Fin 2)).op) _) g.1.1 =
        objectSimplex x ((MultiSimplex.cons n).obj (⦋1⦌, MultiSimplex.zero n)) ∧
      Object.map (sliceMap (X.slice.map (SimplexCategory.δ (0 : Fin 2)).op) _) g.1.1 =
        objectSimplex y ((MultiSimplex.cons n).obj (⦋1⦌, MultiSimplex.zero n)) := by
  constructor
  · obtain ⟨θ, hθ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 g.1.2.1
    refine hθ.symm.trans ?_
    rw [Subsingleton.elim θ (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  · obtain ⟨θ, hθ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 g.1.2.2
    refine hθ.symm.trans ?_
    rw [Subsingleton.elim θ (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl

/-- The left degenerate triangle composes an identity and `g` to `g`. -/
theorem isHComp_degeneracy_zero {q q' : (Hom x y).Object} (g : (Hom q q').Object)
    (hl : IsComposite (identity x) q q (degeneracy 0 q.1))
    (hl' : IsComposite (identity x) q' q' (degeneracy 0 q'.1)) :
    IsHComp hl hl' (identity (identity x)) g g := by
  let D : Hom x y ⟶ chainSpace (a := ⦋2⦌) ![x, x, y] :=
    homToChain ![x, y] ≫ chainPart (SimplexCategory.σ (0 : Fin 2)) ![x, y] ![x, x, y]
      (fun i ↦ by fin_cases i <;> rfl)
  refine ⟨Object.map (sliceMap D _) g.1,
    (simplexVertex_map_eq D (simplexVertex_hom g 0)).trans
      (congrArg (objectSimplex · _) (Subtype.ext rfl)),
    (simplexVertex_map_eq D (simplexVertex_hom g 1)).trans
      (congrArg (objectSimplex · _) (Subtype.ext rfl)), Subtype.ext ?_, Subtype.ext ?_,
    Subtype.ext ?_⟩
  · refine (cellPart_cellPart (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.δ (2 : Fin 3))
      g.1.1).trans ?_
    rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) by decide]
    refine (cellPart_cellPart _ _ g.1.1).symm.trans ?_
    rw [(cellPart_end g).1]
    exact (map_degenerate_self x _).trans (map_degenerate_self x _).symm
  · refine (cellPart_cellPart (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.δ (0 : Fin 3))
      g.1.1).trans ?_
    rw [show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by decide,
      op_id, X.slice.map_id]
    rfl
  · refine (cellPart_cellPart (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.δ (1 : Fin 3))
      g.1.1).trans ?_
    rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ by decide,
      op_id, X.slice.map_id]
    rfl

/-- The right degenerate triangle composes `g` and an identity to `g`. -/
theorem isHComp_degeneracy_one {p p' : (Hom x y).Object} (g : (Hom p p').Object)
    (hr : IsComposite p (identity y) p (degeneracy 1 p.1))
    (hr' : IsComposite p' (identity y) p' (degeneracy 1 p'.1)) :
    IsHComp hr hr' g (identity (identity y)) g := by
  let D : Hom x y ⟶ chainSpace (a := ⦋2⦌) ![x, y, y] :=
    homToChain ![x, y] ≫ chainPart (SimplexCategory.σ (1 : Fin 2)) ![x, y] ![x, y, y]
      (fun i ↦ by fin_cases i <;> rfl)
  refine ⟨Object.map (sliceMap D _) g.1,
    (simplexVertex_map_eq D (simplexVertex_hom g 0)).trans
      (congrArg (objectSimplex · _) (Subtype.ext rfl)),
    (simplexVertex_map_eq D (simplexVertex_hom g 1)).trans
      (congrArg (objectSimplex · _) (Subtype.ext rfl)), Subtype.ext ?_, Subtype.ext ?_,
    Subtype.ext ?_⟩
  · refine (cellPart_cellPart (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.δ (2 : Fin 3))
      g.1.1).trans ?_
    rw [show SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by decide,
      op_id, X.slice.map_id]
    rfl
  · refine (cellPart_cellPart (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.δ (0 : Fin 3))
      g.1.1).trans ?_
    rw [show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) by decide]
    refine (cellPart_cellPart _ _ g.1.1).symm.trans ?_
    rw [(cellPart_end g).2]
    exact (map_degenerate_self y _).trans (map_degenerate_self y _).symm
  · refine (cellPart_cellPart (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.δ (1 : Fin 3))
      g.1.1).trans ?_
    rw [show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by decide,
      op_id, X.slice.map_id]
    rfl

/-- Along two tetrahedra horizontal composition is associative. -/
theorem exists_isHComp_assoc (hX : IsInjectivelyFibrant X)
    (hS : ∀ l, (X.direction 0 l).IsSegalSpace) {p p' : (Hom x y).Object}
    {q q' : (Hom y z).Object} {s s' : (Hom z w).Object} {pq pq' : (Hom x z).Object}
    {qs qs' : (Hom y w).Object} {r r' : (Hom x w).Object} {τ₀ τ₁ τ₂ τ₃ τ₀' τ₁' τ₂' τ₃' : _}
    (h₀ : IsComposite q s qs τ₀) (h₁ : IsComposite pq s r τ₁) (h₂ : IsComposite p qs r τ₂)
    (h₃ : IsComposite p q pq τ₃) (h₀' : IsComposite q' s' qs' τ₀')
    (h₁' : IsComposite pq' s' r' τ₁') (h₂' : IsComposite p' qs' r' τ₂')
    (h₃' : IsComposite p' q' pq' τ₃') {T T' : X.Simplices 3}
    (hT : face 0 T = τ₀ ∧ face 1 T = τ₁ ∧ face 2 T = τ₂ ∧ face 3 T = τ₃)
    (hT' : face 0 T' = τ₀' ∧ face 1 T' = τ₁' ∧ face 2 T' = τ₂' ∧ face 3 T' = τ₃')
    (f : (Hom p p').Object) (g : (Hom q q').Object) (k : (Hom s s').Object) :
    ∃ (a : (Hom pq pq').Object) (b : (Hom qs qs').Object) (c : (Hom r r').Object),
      IsHComp h₃ h₃' f g a ∧ IsHComp h₁ h₁' a k c ∧ IsHComp h₀ h₀' g k b ∧
        IsHComp h₂ h₂' f b c := by
  let v : Fin 4 → X.Object := ![x, y, z, w]
  have vert : ∀ {τ₀ τ₃ : X.Simplices 2} {U : X.Simplices 3} {p : (Hom x y).Object}
      {q : (Hom y z).Object} {s : (Hom z w).Object} {pq : (Hom x z).Object}
      {qs : (Hom y w).Object}, IsComposite q s qs τ₀ → IsComposite p q pq τ₃ → face 0 U = τ₀ →
      face 3 U = τ₃ → ∀ i, simplexVertex i U = objectSimplex (v i) (MultiSimplex.zero (n + 1)) := by
    intro τ₀ τ₃ U p q s pq qs h₀ h₃ e₀ e₃ i
    by_cases hi : (i : ℕ) < 3
    · refine Eq.trans ?_ ((h₃.simplexVertex_eq ⟨i, hi⟩).trans ?_)
      · rw [← e₃]
        exact ((simplexVertex_subsimplex _ _ U).trans (congrArg (simplexVertex · U) (by
          fin_cases i <;> first | rfl | exact absurd hi (by decide)))).symm
      · fin_cases i <;> first | rfl | exact absurd hi (by decide)
    · obtain rfl : i = Fin.last 3 := Fin.ext (by
        change (i : ℕ) = 3; omega)
      refine Eq.trans ?_ (h₀.simplexVertex_eq 2)
      rw [← e₀]
      exact ((simplexVertex_subsimplex _ _ U).trans (congrArg (simplexVertex · U) (by decide))).symm
  let S : (chainSpace (a := ⦋3⦌) v).Object :=
    ⟨T, mem_chainSubcomplex_of_simplexVertex (vert h₀ h₃ hT.1 hT.2.2.2)⟩
  let S' : (chainSpace (a := ⦋3⦌) v).Object :=
    ⟨T', mem_chainSubcomplex_of_simplexVertex (vert h₀' h₃' hT'.1 hT'.2.2.2)⟩
  let π₃ : chainSpace (a := ⦋3⦌) v ⟶ chainSpace (a := ⦋2⦌) ![x, y, z] :=
    chainPart (SimplexCategory.δ (3 : Fin 4)) v _ (fun i ↦ by fin_cases i <;> rfl)
  let π₀ : chainSpace (a := ⦋3⦌) v ⟶ chainSpace (a := ⦋2⦌) ![y, z, w] :=
    chainPart (SimplexCategory.δ (0 : Fin 4)) v _ (fun i ↦ by fin_cases i <;> rfl)
  let π₁ : chainSpace (a := ⦋3⦌) v ⟶ chainSpace (a := ⦋2⦌) ![x, z, w] :=
    chainPart (SimplexCategory.δ (1 : Fin 4)) v _ (fun i ↦ by fin_cases i <;> rfl)
  let π₂ : chainSpace (a := ⦋3⦌) v ⟶ chainSpace (a := ⦋2⦌) ![x, y, w] :=
    chainPart (SimplexCategory.δ (2 : Fin 4)) v _ (fun i ↦ by fin_cases i <;> rfl)
  let last : chainSpace (a := ⦋3⦌) v ⟶ Hom z w :=
    π₀ ≫ secondEdge y z w
  have hlift : ∀ ⦃A B : MultiSimplicialSpace.{0} (n + 1)⦄ (i : A ⟶ B) [Mono i],
      HasLiftingProperty i (lift π₃ last) := by
    refine fun A B i _ ↦ ⟨fun {u e} sq ↦ ?_⟩
    let v₁ : B ⟶ chainSpace (a := ⦋2⦌) (v ∘ (frontPart 2 0 1).toOrderHom) :=
      (e ≫ fst _ _) ≫ chainPart (𝟙 ⦋2⦌) ![x, y, z] _ (fun i ↦ by fin_cases i <;> rfl)
    let v₂ : B ⟶ chainSpace (a := ⦋1⦌) (v ∘ (backPart 2 0 1).toOrderHom) :=
      (e ≫ snd _ _) ≫ homToChain (v ∘ (backPart 2 0 1).toOrderHom)
    have hov : v₁ ≫ chainι _ ≫ X.slice.map (frontOverlap 2 0).op =
        v₂ ≫ chainι _ ≫ X.slice.map (backOverlap 0 1).op := by
      rw [show frontOverlap 2 0 = SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 by decide,
        show backOverlap 0 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide]
      ext k l t
      exact ((mem_chainSubcomplex_iff _ _ _).1 ((v₁.app k).app l t).2 2).trans
        ((mem_chainSubcomplex_iff _ _ _).1 ((v₂.app k).app l t).2 0).symm
    have hf : frontPart 2 0 1 = 𝟙 _ ≫ SimplexCategory.δ (3 : Fin 4) := by decide
    have hb : backPart 2 0 1 = SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4) := by
      decide
    have two : ∀ {a b c : ℕ} (θ : (⦋b⦌ : SimplexCategory) ⟶ ⦋a⦌)
        (θ' : (⦋c⦌ : SimplexCategory) ⟶ ⦋b⦌) (k : (MultiSimplex (n + 1))ᵒᵖ)
        (l : SimplexCategoryᵒᵖ) (t : ((X.slice.obj (op ⦋a⦌)).obj k).obj l),
        ((X.slice.map θ'.op).app k).app l (((X.slice.map θ.op).app k).app l t) =
          ((X.slice.map (θ' ≫ θ).op).app k).app l t := fun θ θ' k l t ↦
      (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (X.slice.map_comp θ.op θ'.op) k) l) t).symm
    obtain ⟨r, hr, hr₁, hr₂⟩ := exists_chain_extension hX hS 2 0 1 v i u v₁ v₂ hov (by
      ext k l t; apply Subtype.ext
      have e' := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app sq.w k) l) t
      refine (congrArg (fun q ↦ ((X.slice.map (𝟙 (⦋2⦌ : SimplexCategory)).op).app k).app l
        (Subtype.val (Prod.fst q))) e'.symm).trans ?_
      refine (two _ _ k l _).trans ?_
      rw [hf]
      rfl) (by
      ext k l t; apply Subtype.ext
      have e' := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app sq.w k) l) t
      refine (congrArg (fun q ↦ Subtype.val (Prod.snd q)) e'.symm).trans ?_
      refine (two _ _ k l _).trans ?_
      rw [hb]
      rfl)
    refine CommSq.HasLift.mk' ⟨r, hr, ?_⟩
    ext k l t
    all_goals apply Subtype.ext
    · refine Eq.trans ?_ ((congrArg (fun q ↦ ((q.app k).app l t).1) hr₁).trans ?_)
      · change _ = ((X.slice.map (frontPart 2 0 1).op).app k).app l ((r.app k).app l t).1
        rw [hf, Category.id_comp]
        rfl
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
          (X.slice.map_id (op ⦋2⦌)) k) l) _
    · refine Eq.trans ?_ (congrArg (fun q ↦ ((q.app k).app l t).1) hr₂)
      refine (two _ _ k l _).trans ?_
      change _ = ((X.slice.map (backPart 2 0 1).op).app k).app l ((r.app k).app l t).1
      rw [hb]
      rfl
  obtain ⟨a, W₃, hW₃, hW₃', hWf, hWg, hWa⟩ := exists_isHComp hX hS h₃ h₃' f g
  obtain ⟨W, hW, hWimage⟩ := exists_lift_vertices hlift ![S, S'] (a := 1)
    (show Simplices (chainSpace (a := ⦋2⦌) ![x, y, z] ⊗ Hom z w) 1 from (W₃, k.1)) fun e ↦ by
      apply Prod.ext
      · fin_cases e
        · exact hW₃.trans (congrArg (objectSimplex · _) (Subtype.ext hT.2.2.2).symm)
        · exact hW₃'.trans (congrArg (objectSimplex · _) (Subtype.ext hT'.2.2.2).symm)
      · refine (simplexVertex_hom k e).trans ?_
        fin_cases e
        · exact congrArg (objectSimplex · _) (Subtype.ext
            ((congrArg (face 0) hT.1).trans h₀.2.1)).symm
        · exact congrArg (objectSimplex · _) (Subtype.ext
            ((congrArg (face 0) hT'.1).trans h₀'.2.1)).symm
  have e₃ : Object.map (sliceMap π₃ _) W = W₃ := congrArg Prod.fst hWimage
  have ek : Object.map (sliceMap last _) W = k.1 := congrArg Prod.snd hWimage
  have t₀ : S.map π₀ = triangleObject h₀ := Subtype.ext hT.1
  have t₁ : S.map π₁ = triangleObject h₁ := Subtype.ext hT.2.1
  have t₂ : S.map π₂ = triangleObject h₂ := Subtype.ext hT.2.2.1
  have t₀' : S'.map π₀ = triangleObject h₀' := Subtype.ext hT'.1
  have t₁' : S'.map π₁ = triangleObject h₁' := Subtype.ext hT'.2.1
  have t₂' : S'.map π₂ = triangleObject h₂' := Subtype.ext hT'.2.2.1
  obtain ⟨b, hb⟩ := exists_hom_of_vertices (x := qs) (y := qs')
    (Object.map (sliceMap (π₀ ≫ longEdge y z w) _) W)
    ((simplexVertex_map_eq _ (hW 0)).trans (congrArg (objectSimplex · _)
      ((congrArg (Object.map (longEdge y z w)) t₀).trans (triangleObject_longEdge h₀))))
    ((simplexVertex_map_eq _ (hW 1)).trans (congrArg (objectSimplex · _)
      ((congrArg (Object.map (longEdge y z w)) t₀').trans (triangleObject_longEdge h₀'))))
  obtain ⟨c, hc⟩ := exists_hom_of_vertices (x := r) (y := r')
    (Object.map (sliceMap (π₁ ≫ longEdge x z w) _) W)
    ((simplexVertex_map_eq _ (hW 0)).trans (congrArg (objectSimplex · _)
      ((congrArg (Object.map (longEdge x z w)) t₁).trans (triangleObject_longEdge h₁))))
    ((simplexVertex_map_eq _ (hW 1)).trans (congrArg (objectSimplex · _)
      ((congrArg (Object.map (longEdge x z w)) t₁').trans (triangleObject_longEdge h₁'))))
  have same : ∀ {a₁ a₂ : ℕ} (θ : (⦋a₁⦌ : SimplexCategory) ⟶ ⦋3⦌)
      (e : (⦋1⦌ : SimplexCategory) ⟶ ⦋a₁⦌) (θ' : (⦋a₂⦌ : SimplexCategory) ⟶ ⦋3⦌)
      (e' : (⦋1⦌ : SimplexCategory) ⟶ ⦋a₂⦌), e ≫ θ = e' ≫ θ' →
      Object.map (sliceMap (X.slice.map e.op) _) (Object.map (sliceMap (X.slice.map θ.op) _) W.1) =
        Object.map (sliceMap (X.slice.map e'.op) _)
          (Object.map (sliceMap (X.slice.map θ'.op) _) W.1) := fun θ e θ' e' h ↦
    (cellPart_cellPart θ e W.1).trans ((congrArg
      (fun q ↦ Object.map (sliceMap (X.slice.map (Quiver.Hom.op q)) _) W.1) h).trans
        (cellPart_cellPart θ' e' W.1).symm)
  refine ⟨a, b, c, ⟨W₃, hW₃, hW₃', hWf, hWg, hWa⟩,
    ⟨Object.map (sliceMap π₁ _) W,
      (simplexVertex_map_eq π₁ (hW 0)).trans (congrArg (objectSimplex · _) t₁),
      (simplexVertex_map_eq π₁ (hW 1)).trans (congrArg (objectSimplex · _) t₁'),
      Subtype.ext ?_, Subtype.ext ?_, hc.symm⟩,
    ⟨Object.map (sliceMap π₀ _) W,
      (simplexVertex_map_eq π₀ (hW 0)).trans (congrArg (objectSimplex · _) t₀),
      (simplexVertex_map_eq π₀ (hW 1)).trans (congrArg (objectSimplex · _) t₀'),
      Subtype.ext ?_, ek, hb.symm⟩,
    ⟨Object.map (sliceMap π₂ _) W,
      (simplexVertex_map_eq π₂ (hW 0)).trans (congrArg (objectSimplex · _) t₂),
      (simplexVertex_map_eq π₂ (hW 1)).trans (congrArg (objectSimplex · _) t₂'),
      Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · refine (same (SimplexCategory.δ (1 : Fin 4)) (SimplexCategory.δ (2 : Fin 3))
      (SimplexCategory.δ (3 : Fin 4)) (SimplexCategory.δ (1 : Fin 3)) (by decide)).trans ?_
    exact congrArg Subtype.val ((congrArg (Object.map (sliceMap (longEdge x y z) _)) e₃).trans hWa)
  · refine (same (SimplexCategory.δ (1 : Fin 4)) (SimplexCategory.δ (0 : Fin 3))
      (SimplexCategory.δ (0 : Fin 4)) (SimplexCategory.δ (0 : Fin 3)) (by decide)).trans ?_
    exact congrArg Subtype.val ek
  · refine (same (SimplexCategory.δ (0 : Fin 4)) (SimplexCategory.δ (2 : Fin 3))
      (SimplexCategory.δ (3 : Fin 4)) (SimplexCategory.δ (0 : Fin 3)) (by decide)).trans ?_
    exact congrArg Subtype.val
      ((congrArg (Object.map (sliceMap (secondEdge x y z) _)) e₃).trans hWg)
  · refine (same (SimplexCategory.δ (2 : Fin 4)) (SimplexCategory.δ (2 : Fin 3))
      (SimplexCategory.δ (3 : Fin 4)) (SimplexCategory.δ (2 : Fin 3)) (by decide)).trans ?_
    exact congrArg Subtype.val
      ((congrArg (Object.map (sliceMap (firstEdge x y z) _)) e₃).trans hWf)
  · refine (same (SimplexCategory.δ (2 : Fin 4)) (SimplexCategory.δ (0 : Fin 3))
      (SimplexCategory.δ (0 : Fin 4)) (SimplexCategory.δ (1 : Fin 3)) (by decide)).trans ?_
    exact congrArg Subtype.val hb.symm
  · refine (same (SimplexCategory.δ (2 : Fin 4)) (SimplexCategory.δ (1 : Fin 3))
      (SimplexCategory.δ (1 : Fin 4)) (SimplexCategory.δ (1 : Fin 3)) (by decide)).trans ?_
    exact congrArg Subtype.val hc.symm

end Canon.MultiSimplicialSpace
