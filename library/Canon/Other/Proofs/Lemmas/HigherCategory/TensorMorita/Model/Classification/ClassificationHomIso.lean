import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassificationHomSecond

/-!
# The morphisms of a classification in the second direction

When equivalences between vertices of morphisms are detected among all vertices along the second
direction, the objects along it between two objects are the objects of the morphisms. So the
morphisms of the classification in the second direction are the classification of the morphisms.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

universe u

namespace Canon.MultiSimplicialSpace

open MultiSimplex

variable {n : ℕ}

/-- The collapse above a direction has a section. -/
theorem exists_section_toZeroAbove (i : Fin n) (k : MultiSimplex n) :
    ∃ σ : zeroAbove i k ⟶ k, σ ≫ toZeroAbove i k = 𝟙 _ := by
  refine ⟨fun j ↦ if h : i < j then eqToHom (if_pos h) ≫ SimplexCategory.const ⦋0⦌ (k j) 0
    else eqToHom (if_neg h), funext fun j ↦ ?_⟩
  change dite _ _ _ ≫ toZeroAbove i k j = 𝟙 (zeroAbove i k j)
  by_cases h : i < j
  · have : Subsingleton (zeroAbove i k j ⟶ zeroAbove i k j) := by
      rw [show zeroAbove i k j = ⦋0⦌ from if_pos h]
      infer_instance
    exact Subsingleton.elim _ _
  · simp only [toZeroAbove, dif_neg h]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

variable {X : MultiSimplicialSpace.{u} (n + 2)} (x y : X.Object)
  (href : ∀ k : (MultiSimplex (n + 1))ᵒᵖ,
    (SSet.core ((directionVertices 1 X).obj (op ((cons (n + 1)).obj (⦋1⦌, k.unop))))).preimage
      ((secondVertices X x y).app k) ≤ SSet.core _)

include href

/-- Objects along the second direction between two objects are objects of the morphisms. -/
theorem preimage_directionObjects_le (k : (MultiSimplex (n + 1))ᵒᵖ) :
    (directionObjects 1 X (op ((cons (n + 1)).obj (⦋1⦌, k.unop)))).preimage
      ((secondVertices X x y).app k) ≤ directionObjects 0 (Hom x y) k := by
  intro l s hs
  obtain ⟨t, ht, hts⟩ := hs
  let k₀ : (MultiSimplex (n + 1))ᵒᵖ := op (zeroAbove 0 k.unop)
  let K := (Functor.curry.obj (cons (n + 1))).obj ⦋1⦌
  let w : op (zeroAbove 1 (K.obj k.unop)) ⟶ op (K.obj k₀.unop) :=
    (eqToHom (zeroAbove_cons ⦋1⦌ k.unop).symm).op
  let t₀ := ((directionVertices 1 X).map w).app l t
  have ht₀ : t₀ ∈ (SSet.core _).obj l := SSet.core_le_preimage ((directionVertices 1 X).map w) l ht
  let D : k₀ ⟶ k := (toZeroAbove 0 k.unop).op
  have e : w ≫ (K.map (toZeroAbove 0 k.unop)).op = (toZeroAbove 1 (K.obj k.unop)).op := by
    refine Quiver.Hom.unop_inj (Eq.trans ?_ (Category.comp_id _))
    change K.map (toZeroAbove 0 k.unop) ≫ eqToHom (zeroAbove_cons ⦋1⦌ k.unop).symm = _
    rw [← toZeroAbove_cons, Category.assoc, eqToHom_trans, eqToHom_refl]
    rfl
  have hD : ((directionVertices 1 X).map (K.map (toZeroAbove 0 k.unop)).op).app l t₀ =
      ((secondVertices X x y).app k).app l s :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((directionVertices 1 X).map_comp w (K.map (toZeroAbove 0 k.unop)).op).symm l) t).trans
        ((congrArg (fun f ↦ ((directionVertices 1 X).map f).app l t) e).trans hts)
  have hend : ∀ (i : Fin 2) (z : X.Object),
      (endVertices X i k).app l (((secondVertices X x y).app k).app l s) =
        degenerate z ((directionFunctor 1 ((cons (n + 1)).obj (⦋0⦌, k.unop))).obj l.unop) →
      (endVertices X i k₀).app l t₀ =
        degenerate z ((directionFunctor 1 ((cons (n + 1)).obj (⦋0⦌, k₀.unop))).obj l.unop) := by
    intro i z h
    obtain ⟨σ, hσ⟩ := exists_section_toZeroAbove 0 k.unop
    let q : op ((cons (n + 1)).obj (⦋0⦌, k₀.unop)) ⟶ op ((cons (n + 1)).obj (⦋0⦌, k.unop)) :=
      ((cons (n + 1)).map (X := (⦋0⦌, k.unop)) (Y := (⦋0⦌, k₀.unop))
        (Prod.mkHom (𝟙 ⦋0⦌) (toZeroAbove 0 k.unop))).op
    let r : op ((cons (n + 1)).obj (⦋0⦌, k.unop)) ⟶ op ((cons (n + 1)).obj (⦋0⦌, k₀.unop)) :=
      ((cons (n + 1)).map (X := (⦋0⦌, k₀.unop)) (Y := (⦋0⦌, k.unop))
        (Prod.mkHom (𝟙 ⦋0⦌) σ)).op
    have hqr : q ≫ r = 𝟙 _ := by
      refine Quiver.Hom.unop_inj (((cons (n + 1)).map_comp _ _).symm.trans ?_)
      refine (congrArg (cons (n + 1)).map ?_).trans ((cons (n + 1)).map_id _)
      exact Prod.ext (Category.id_comp _) hσ
    have hsq : (endVertices X i k₀) ≫ (directionVertices 1 X).map q =
        (directionVertices 1 X).map (K.map (toZeroAbove 0 k.unop)).op ≫ endVertices X i k := by
      refine ((directionVertices 1 X).map_comp _ _).symm.trans
        ((congrArg _ (Quiver.Hom.unop_inj ?_)).trans ((directionVertices 1 X).map_comp _ _))
      refine ((cons (n + 1)).map_comp _ _).symm.trans (Eq.trans ?_ ((cons (n + 1)).map_comp _ _))
      exact congrArg (cons (n + 1)).map (Prod.ext
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
    have h' : ((directionVertices 1 X).map q).app l ((endVertices X i k₀).app l t₀) =
        degenerate z ((directionFunctor 1 ((cons (n + 1)).obj (⦋0⦌, k.unop))).obj l.unop) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hsq l) t₀).trans
        ((congrArg ((endVertices X i k).app l) hD).trans h)
    have := congrArg (((directionVertices 1 X).map r).app l) h'
    refine Eq.trans ?_ (this.trans (map_degenerate_self z _))
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((directionVertices 1 X).map_comp q r) l) _)
    rw [hqr, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨h₁, h₀⟩ := (range_secondVertices x y k _).1 ⟨s, rfl⟩
  obtain ⟨s₀, hs₀⟩ := (range_secondVertices x y k₀ t₀).2 ⟨hend 1 x h₁, hend 0 y h₀⟩
  refine ⟨s₀, href k₀ l (show ((secondVertices X x y).app k₀).app l s₀ ∈
    (SSet.core ((directionVertices 1 X).obj (op (K.obj k₀.unop)))).obj l from hs₀ ▸ ht₀), ?_⟩
  refine secondVertices_app_injective x y k l (Eq.trans ?_ hD)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((secondVertices X x y).naturality D) l) s₀).trans
      (congrArg (((directionVertices 1 X).map (K.map (toZeroAbove 0 k.unop)).op).app l) hs₀)

variable [∀ k, SSet.Quasicategory ((directionVertices 1 X).obj k)]

/-- The morphisms of the classification in the second direction are the classification of the
morphisms. -/
theorem isIso_classifyHomSecond : IsIso (classifyHomSecond x y) := by
  have : ∀ k, IsIso ((classifyHomSecond x y).app k) := fun k ↦ by
    have : ∀ l, IsIso (((classifyHomSecond x y).app k).app l) := fun l ↦ by
      refine (isIso_iff_bijective _).2 ⟨classifyHomSecond_app_injective x y k l, fun σ ↦ ?_⟩
      let A : SSet.{u} := SSet.stdSimplex.{u}.obj (k.unop 0)
      obtain ⟨v, hv⟩ := exists_secondVertices_lift x y k (prismOfSimplex σ.1.1)
        (prism_endVertices_of_mem x y k σ.1 σ.2)
      obtain ⟨τ, hτ⟩ := prismOfSimplex_surjective (A := A) (p := l) v
      have hτs : ((ihom A).map ((secondVertices X x y).app k)).app l τ = σ.1.1 :=
        prismOfSimplex_injective
          ((prismOfSimplex_map _ τ).trans ((congrArg (· ≫ _) hτ).trans hv))
      refine ⟨⟨τ, (mem_pinnedMaps_iff _ _ _).2 fun p ↦
        preimage_directionObjects_le x y href k l ?_⟩, Subtype.ext (Subtype.ext hτs)⟩
      let T := (directionVertices 1 X).obj (op ((cons (n + 1)).obj (⦋1⦌, k.unop)))
      let O : T.Subcomplex := directionObjects 1 X (op ((cons (n + 1)).obj (⦋1⦌, k.unop)))
      have hp : (evalVertex p T).app l (((ihom A).map ((secondVertices X x y).app k)).app l τ) ∈
          O.obj l := by
        rw [hτs]
        exact (mem_pinnedMaps_iff O A _).1 σ.1.2 p
      change ((secondVertices X x y).app k).app l
        ((evalVertex p ((directionVertices 0 (Hom x y)).obj k)).app l τ) ∈ O.obj l
      exact Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app
        (ihom_map_evalVertex ((secondVertices X x y).app k) p) l) τ).symm hp
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end Canon.MultiSimplicialSpace
