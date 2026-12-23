import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.JoinCocone
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.JoinCylinderParts

/-!
# Filling the boundary of a join over a colimit cocone

A map on the boundary of the join of `J` with a simplex of positive dimension whose cone at the
first vertex is a colimit cocone extends over the join. The simplex of cocones that the colimit
gives is carried to the join through the cylinder, by two extensions over inserted chains.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace Canon.JoinFill

open JoinCylinder

variable {J : Type} [SmallCategory J] {n : ℕ}

theorem join_hom_heq {A : Type} [SmallCategory A] {m : ℕ} {a b : Join A (Fin (m + 1))}
    {a' b' : Join A (Fin (m + 1))} (ha : a = a') (hb : b = b') (hr : ∀ x, a ≠ Join.left x)
    (f : a ⟶ b) (g : a' ⟶ b') : HEq f g := by
  subst ha hb
  rcases a with a | a
  · exact absurd rfl (hr a)
  rcases b with b | b
  · exact (Join.false_of_right_to_left f).elim
  · exact heq_of_eq (ULift.down_injective (Subsingleton.elim _ _))

theorem topFunctor_topIncl :
    topFunctor ⋙ topIncl = (isTop J n).ι := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨a | i, h⟩
    · rfl
    · simp [isTop] at h
  · rintro ⟨a | i, h⟩ ⟨b | j, h'⟩ f
    · exact heq_of_eq (InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext rfl (hom₂_eq _ _)))
    all_goals simp [isTop] at h h'

theorem ofJoin_foldBoth : ofJoin ⋙ foldBoth = 𝟭 (Join J (Fin (n + 1))) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro (a | i) <;> rfl
  · rintro (a | i) (b | j) f
    · rfl
    · exact HEq.rfl
    · exact (Join.false_of_right_to_left f).elim
    · exact join_hom_heq rfl rfl (fun _ h ↦ left_ne_right _ _ h.symm) _ _

theorem lift₀_foldFirst : lift₀ ⋙ foldFirst = (foldBoth : Cyl J n ⥤ _) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro (⟨a, e⟩ | i)
    · fin_cases e <;> rfl
    · rfl
  · rintro (⟨a, e⟩ | i) (⟨b, e'⟩ | j) f
    · fin_cases e <;> fin_cases e' <;> rfl
    · fin_cases e <;> rfl
    · exact (Join.false_of_right_to_left f.hom.1).elim
    · exact join_hom_heq rfl rfl (fun _ h ↦ left_ne_right _ _ h.symm) _ _

variable {k : SimplexCategoryᵒᵖ}

/-- The part in `J` and in the product of an upper chain. -/
def topPart (x : (nerve (Cyl J n)).obj k) (h : ∀ l, isTop J n ((chainOf x).obj l)) :
    ComposableArrows ((J × Fin (n + 1)) × Fin 2) k.unop.len :=
  (isTop J n).lift (chainOf x) h ⋙ topFunctor

theorem topPart_topIncl (x : (nerve (Cyl J n)).obj k) (h : ∀ l, isTop J n ((chainOf x).obj l)) :
    topPart x h ⋙ topIncl = chainOf x := by
  rw [topPart, Functor.assoc, topFunctor_topIncl]
  rfl

theorem topPart_obj (x : (nerve (Cyl J n)).obj k) (h : ∀ l, isTop J n ((chainOf x).obj l))
    (l : Fin (k.unop.len + 1)) : (chainOf x).obj l = Sum.inl ((topPart x h).obj l) :=
  (Functor.congr_obj (topPart_topIncl x h) l).symm

theorem topPart_eq {x : (nerve (Cyl J n)).obj k} (h : ∀ l, isTop J n ((chainOf x).obj l))
    {P : ComposableArrows ((J × Fin (n + 1)) × Fin 2) k.unop.len}
    (e : chainOf x = P ⋙ topIncl) : topPart x h = P := by
  obtain rfl : x = P ⋙ topIncl := e
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- The part in `J` of an upper chain. -/
abbrev jPart (x : (nerve (Cyl J n)).obj k) (h : ∀ l, isTop J n ((chainOf x).obj l)) :
    (nerve J).obj k :=
  topPart x h ⋙ CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _

/-- The values of a chain, as a simplex. -/
def coordSimplex (x : (nerve (Cyl J n)).obj k) : (Δ[n] : SSet.{u}).obj k :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun l ↦ coord.obj ((chainOf x).obj l),
      fun _ _ h ↦ leOfHom (coord.map ((chainOf x).map (homOfLE h)))⟩)

/-- A chain in the product with an arrow as a simplex of the cylinder on the product. -/
def pairSimplex (P : ComposableArrows ((J × Fin (n + 1)) × Fin 2) k.unop.len) :
    ((SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[n]) ⊗ Δ[1]).obj k :=
  ((⟨P ⋙ CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _⟩,
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun l ↦ (P.obj l).1.2, fun _ _ hl ↦ leOfHom (P.map (homOfLE hl)).1.2⟩)),
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun l ↦ (P.obj l).2, fun _ _ hl ↦ leOfHom (P.map (homOfLE hl)).2⟩))

/-- An upper chain as a simplex of the cylinder on a product. -/
def topSimplex (x : (nerve (Cyl J n)).obj k) (h : ∀ l, isTop J n ((chainOf x).obj l)) :
    ((SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[n]) ⊗ Δ[1]).obj k :=
  pairSimplex (topPart x h)

theorem topSimplex_snd (x : (nerve (Cyl J n)).obj k) (h : ∀ l, isTop J n ((chainOf x).obj l)) :
    (topSimplex.{u} x h).1.2 = coordSimplex x := by
  refine SSet.stdSimplex.objEquiv.injective ?_
  simp only [topSimplex, pairSimplex, coordSimplex, Equiv.apply_symm_apply]
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l ↦ ?_))
  exact (congrArg coord.obj (topPart_obj x h l)).symm

/-- An upper chain avoiding level `0` sits at the end `1`. -/
theorem topSimplex_eq_ι₁ (x : (nerve (Cyl J n)).obj k) (h : ∀ l, isTop J n ((chainOf x).obj l))
    (h' : x ∈ (lowChains J n).obj k) :
    topSimplex.{u} x h = SSet.ι₁.app k (⟨jPart x h⟩, coordSimplex x) := by
  refine Prod.ext (Prod.ext rfl (topSimplex_snd x h)) ?_
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun l ↦ ?_)))
  change ((topPart x h).obj l).2 = 1
  obtain h0 | h1 := Fin.exists_fin_two.1 ⟨((topPart x h).obj l).2, rfl⟩
  · exact absurd ((topPart_obj x h l).trans
      (congrArg Sum.inl (Prod.ext (y := (((topPart x h).obj l).1, 0)) rfl h0))) (h' l _)
  · exact h1

theorem coordSimplex_mem {x : (nerve (Cyl J n)).obj k} (h : x ∈ (missChains J n).obj k) :
    coordSimplex.{u} x ∈ (∂Δ[n] : SSet.Subcomplex.{u} _).obj k := by
  obtain ⟨i, hi⟩ := h
  exact fun hs ↦ (hs i).elim fun l hl ↦ hi l hl

theorem foldFirst_mem {x : (nerve (Cyl J n)).obj k} (h : x ∈ (missChains J n).obj k) :
    (chainOf x ⋙ foldFirst : ComposableArrows _ k.unop.len) ∈ (joinBoundary J n).obj k := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun l e ↦ hi l ?_⟩
  change foldFirst.obj ((chainOf x).obj l) = Join.right i at e
  generalize (chainOf x).obj l = z at e ⊢
  rcases z with ⟨a, c⟩ | j
  · fin_cases c
    · exact (left_ne_right _ _ e).elim
    · exact Join.right.inj e
  · exact Join.right.inj e

theorem foldBoth_mem {x : (nerve (Cyl J n)).obj k} (h : x ∈ (missLowChains J n).obj k) :
    (chainOf x ⋙ foldBoth : ComposableArrows _ k.unop.len) ∈ (joinBoundary J n).obj k := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun l e ↦ ?_⟩
  change foldBoth.obj ((chainOf x).obj l) = Join.right i at e
  have := hi l
  generalize (chainOf x).obj l = z at e this
  rcases z with a | j
  · exact left_ne_right _ _ ((foldBoth_top a).symm.trans e)
  · exact this (fun _ ↦ nofun) (Join.right.inj e)

theorem lift₀_mem_missChains {x : (nerve (Cyl J n)).obj k} (h : x ∈ (lowChains J n).obj k)
    (h' : x ∈ (missLowChains J n).obj k) :
    (chainOf x ⋙ lift₀ : ComposableArrows _ k.unop.len) ∈ (missChains J n).obj k := by
  obtain ⟨i, hi⟩ := h'
  refine ⟨i, fun l e ↦ hi l (h l) ?_⟩
  change coord.obj (lift₀.obj ((chainOf x).obj l)) = i at e
  generalize (chainOf x).obj l = z at e ⊢
  rcases z with a | j <;> exact e

variable {X : SSet.{u}} (f : SSet.uliftFunctor.{u, 0}.obj (joinBoundary J (n + 1) : SSet.{0}) ⟶ X)

/-- A chain in the boundary, evaluated. -/
abbrev value (y : (nerve (Join J (Fin (n + 1 + 1)))).obj k)
    (hy : y ∈ (joinBoundary J (n + 1)).obj k) : X.obj k :=
  f.app k ⟨⟨y, hy⟩⟩

theorem value_congr {y y' : (nerve (Join J (Fin (n + 1 + 1)))).obj k} (e : y = y') (hy) (hy') :
    value f y hy = value f y' hy' := by
  subst e; rfl

theorem value_map {k' : SimplexCategoryᵒᵖ} (g : k ⟶ k')
    (y : (nerve (Join J (Fin (n + 1 + 1)))).obj k) (hy) :
    value f ((nerve _).map g y) ((joinBoundary J (n + 1)).map g hy) = X.map g (value f y hy) :=
  NatTrans.naturality_apply f g ⟨⟨y, hy⟩⟩

/-- The map on the first stage. -/
theorem exists_first [SSet.Quasicategory X] (σ : Δ[n + 1] ⟶ SSet.coconeSpace_o (diagram f))
    (hσ : ∂Δ[n + 1].ι ≫ σ = family f) :
    ∃ g : SSet.uliftFunctor.{u, 0}.obj (nerve (Cyl J (n + 1))) ⟶ X,
      (∀ k x (h : ∀ l, isTop J (n + 1) ((chainOf x).obj l)),
        g.app k ⟨x⟩ = (SSet.yonedaEquiv σ).hom.app k (topSimplex x h)) ∧
      ∀ k x (h : x ∈ (missChains J (n + 1)).obj k),
        g.app k ⟨x⟩ = value f (chainOf x ⋙ foldFirst) (foldFirst_mem h) := by
  have hb : ∀ {m} (b : (∂Δ[n + 1] : SSet.{u}).obj m),
      (SSet.coconeSpace_o (diagram f)).map (SSet.stdSimplex.objEquiv b.1).op
        (SSet.yonedaEquiv σ) = (family f).app m b := by
    intro m b
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congrArg (fun t ↦ NatTrans.app t m) hσ) b)
    refine (NatTrans.naturality_apply σ _ _).symm.trans
      (congrArg (σ.app m) (SSet.stdSimplex.objEquiv.injective ?_))
    exact Category.comp_id (SSet.stdSimplex.objEquiv b.1)
  have hom_eq : ∀ {m} (b : (∂Δ[n + 1] : SSet.{u}).obj m) (a : (nerve J).obj m)
      (e : (Δ[1] : SSet.{u}).obj m),
      (SSet.yonedaEquiv σ).hom.app m ((⟨a⟩, b.1), e) = f.app m (cylMap.app m ((⟨a⟩, b), e)) := by
    intro m b a e
    let q : ((SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ SSet.stdSimplex.obj m.unop) ⊗ Δ[1]).obj m :=
      ((⟨a⟩, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)), e)
    have := ConcreteCategory.congr_hom (congrArg (fun t ↦ NatTrans.app t m)
      (congrArg SSet.CoconeSimplex.hom (hb b))) q
    refine Eq.trans ?_ (this.trans ?_)
    · refine congrArg ((SSet.yonedaEquiv σ).hom.app m) (Prod.ext (Prod.ext rfl ?_) rfl)
      exact SSet.stdSimplex.objEquiv.injective (Category.id_comp _).symm
    · refine congrArg (fun z ↦ f.app m (cylMap.app m z)) (Prod.ext (Prod.ext rfl ?_) rfl)
      exact (∂Δ[n + 1] : SSet.{u}).map_id_apply m b
  have apex_eq : ∀ {m} (b : (∂Δ[n + 1] : SSet.{u}).obj m),
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv σ).apex).app m b.1 = f.app m (rightIncl.app m b) :=
    fun b ↦ congrArg SSet.CoconeSimplex.apex (hb b)
  let v : ∀ (i : Fin 3) (k : SimplexCategoryᵒᵖ) (x : (nerve (Cyl J (n + 1))).obj k),
      x ∈ (firstParts J (n + 1) i).obj k → X.obj k
    | 0, k, x, h => (SSet.yonedaEquiv σ).hom.app k (topSimplex x h)
    | 1, k, x, _ => (SSet.yonedaEquiv.symm (SSet.yonedaEquiv σ).apex).app k (coordSimplex x)
    | 2, k, x, h => value f (chainOf x ⋙ foldFirst) (foldFirst_mem h)
  have h01 : ∀ k x h h', v 0 k x h = v 1 k x h' := fun k x h h' ↦ by
    refine (congrArg ((SSet.yonedaEquiv σ).hom.app k) (topSimplex_eq_ι₁ x h h')).trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun t ↦ NatTrans.app t k)
      (SSet.yonedaEquiv σ).hom_one) _
  have h02 : ∀ k x h h', v 0 k x h = v 2 k x h' := fun k x h h' ↦ by
    have hs := (topSimplex_snd.{u} x h).symm ▸ coordSimplex_mem.{u} h'
    refine (hom_eq ⟨_, hs⟩ (jPart x h) (topSimplex x h).2).trans (value_congr f ?_ _ _)
    rw [← topPart_topIncl x h]
    rfl
  have h12 : ∀ k x h h', v 1 k x h = v 2 k x h' := fun k x h h' ↦ by
    refine (apex_eq ⟨_, coordSimplex_mem h'⟩).trans (value_congr f ?_ _ _)
    have hobj : ∀ l, foldFirst.obj ((chainOf x).obj l) =
        Join.right (coord.obj ((chainOf x).obj l)) := by
      intro l
      have := h l
      generalize (chainOf x).obj l = z at this ⊢
      rcases z with ⟨a, c⟩ | j
      · fin_cases c
        · exact absurd rfl (this a)
        · rfl
      · rfl
    exact CategoryTheory.Functor.hext (fun l ↦ (hobj l).symm) fun a b g ↦
      join_hom_heq (hobj a).symm (hobj b).symm (fun _ h ↦ left_ne_right _ _ h.symm) _ _
  obtain ⟨g₀, hg₀⟩ := NerveExtension.exists_glue (firstParts J (n + 1)) v (fun i m m' g x hx ↦ by
      match i with
      | 0 => exact NatTrans.naturality_apply (SSet.yonedaEquiv σ).hom g (topSimplex x hx)
      | 1 => exact NatTrans.naturality_apply
              (SSet.yonedaEquiv.symm (SSet.yonedaEquiv σ).apex) g (coordSimplex x)
      | 2 => exact value_map f g (chainOf x ⋙ foldFirst) (foldFirst_mem hx)) (fun i j m x hi hj ↦ by
      match i, j with
      | 0, 0 => rfl
      | 1, 1 => rfl
      | 2, 2 => rfl
      | 0, 1 => exact h01 m x hi hj
      | 1, 0 => exact (h01 m x hj hi).symm
      | 0, 2 => exact h02 m x hi hj
      | 2, 0 => exact (h02 m x hj hi).symm
      | 1, 2 => exact h12 m x hi hj
      | 2, 1 => exact (h12 m x hj hi).symm)
  obtain ⟨g, rfl⟩ := NerveExtension.exists_extension firstParts_data g₀
  exact ⟨g, fun k x h ↦ hg₀ 0 k x h, fun k x h ↦ hg₀ 2 k x h⟩

/-- A map on the boundary of the join of `J` with a simplex of positive dimension extends over
the join into a quasicategory if its cone at the first vertex is a colimit cocone. -/
theorem exists_extension_joinBoundary [SSet.Quasicategory X] (H : SSet.Homotopy
      (SSet.ι₀ ≫ nerveCylinder.{u} J ≫ SSet.uliftFunctor.{u, 0}.map coneIncl ≫ f)
      (SSet.const (f.app _ (firstVertex (J := J) (n := n)))))
    (hH : H.h = nerveCylinder.{u} J ≫ SSet.uliftFunctor.{u, 0}.map coneIncl ≫ f)
    (hcol : SSet.IsColimitCocone_o (SSet.coconeSpace_o.ofHomotopy H)) :
    ∃ g : SSet.uliftFunctor.{u, 0}.obj (nerve (Join J (Fin (n + 1 + 1)))) ⟶ X,
      SSet.uliftFunctor.{u, 0}.map (joinBoundary J (n + 1)).ι ≫ g = f := by
  obtain ⟨σ, hσ⟩ := exists_simplex f H hH hcol
  obtain ⟨g₁, hg₁, hg₁'⟩ := exists_first f σ hσ
  let v : ∀ (i : Fin 3) (k : SimplexCategoryᵒᵖ) (x : (nerve (Cyl J (n + 1))).obj k),
      x ∈ (secondParts J (n + 1) i).obj k → X.obj k
    | 0, k, x, h => f.app k ⟨leftIncl.app k (jPart x h)⟩
    | 1, k, x, _ => g₁.app k ⟨chainOf x ⋙ lift₀⟩
    | 2, k, x, h => value f (chainOf x ⋙ foldBoth) (foldBoth_mem h)
  have h01 : ∀ k x h h', v 0 k x h = v 1 k x h' := fun k x h h' ↦ by
    have ht : ∀ l, isTop J (n + 1) ((chainOf (chainOf x ⋙ lift₀ :
        ComposableArrows _ k.unop.len)).obj l) := fun l ↦ by
      show isTop J (n + 1) (lift₀.obj ((chainOf x).obj l))
      rw [topPart_obj x h l]
      rfl
    refine Eq.trans ?_ (hg₁ k _ ht).symm
    have hp := topPart_eq ht (P := topPart x h ⋙
      (CategoryTheory.Prod.fst _ _).prod' ((Functor.const _).obj (0 : Fin 2))) (by
        show chainOf x ⋙ lift₀ = _
        rw [← topPart_topIncl x h, Functor.assoc, Functor.assoc]
        refine congrArg (topPart x h ⋙ ·) (CategoryTheory.Functor.hext (fun _ ↦ rfl) ?_)
        exact fun a b g ↦ heq_of_eq (InducedCategory.hom_ext rfl))
    refine Eq.trans ?_
      (congrArg (fun P ↦ (SSet.yonedaEquiv σ).hom.app k (pairSimplex.{u} P)) hp).symm
    exact (ConcreteCategory.congr_hom (congrArg (fun t ↦ NatTrans.app t k)
      (SSet.yonedaEquiv σ).hom_zero) (topSimplex.{u} x h).1).symm
  have h02 : ∀ k x h h', v 0 k x h = v 2 k x h' := fun k x h h' ↦ by
    refine value_congr f ?_ _ _
    rw [← topPart_topIncl x h]
    show _ = (topPart x h ⋙ topIncl) ⋙ foldBoth
    rw [Functor.assoc]
    suffices hfun : (CategoryTheory.Prod.fst (J × Fin (n + 1 + 1)) (Fin 2) ⋙
        CategoryTheory.Prod.fst J (Fin (n + 1 + 1))) ⋙ Join.inclLeft J (Fin (n + 1 + 1)) =
        topIncl ⋙ foldBoth from congrArg (Functor.comp (topPart x h)) hfun
    refine CategoryTheory.Functor.hext (fun a ↦ (foldBoth_top a).symm) ?_
    rintro ⟨a, e⟩ ⟨b, e'⟩ g
    fin_cases e <;> fin_cases e' <;> rfl
  have h12 : ∀ k x h h', v 1 k x h = v 2 k x h' := fun k x h h' ↦ by
    refine (hg₁' k _ (lift₀_mem_missChains h h')).trans (value_congr f ?_ _ _)
    exact (Functor.assoc _ _ _).trans (congrArg (chainOf x ⋙ ·) lift₀_foldFirst)
  obtain ⟨g₂, hg₂⟩ := NerveExtension.exists_glue (secondParts J (n + 1)) v (fun i m m' g x hx ↦ by
      match i with
      | 0 => exact NatTrans.naturality_apply f g ⟨leftIncl.app m (jPart x hx)⟩
      | 1 => exact NatTrans.naturality_apply g₁ g ⟨chainOf x ⋙ lift₀⟩
      | 2 => exact value_map f g (chainOf x ⋙ foldBoth) (foldBoth_mem hx)) (fun i j m x hi hj ↦ by
      match i, j with
      | 0, 0 => rfl
      | 1, 1 => rfl
      | 2, 2 => rfl
      | 0, 1 => exact h01 m x hi hj
      | 1, 0 => exact (h01 m x hj hi).symm
      | 0, 2 => exact h02 m x hi hj
      | 2, 0 => exact (h02 m x hj hi).symm
      | 1, 2 => exact h12 m x hi hj
      | 2, 1 => exact (h12 m x hj hi).symm)
  obtain ⟨g, rfl⟩ := NerveExtension.exists_extension secondParts_data g₂
  refine ⟨SSet.uliftFunctor.{u, 0}.map (nerveMap ofJoin) ≫ g, ?_⟩
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨y, hy⟩⟩ ↦ ?_)
  have hm : (chainOf y ⋙ ofJoin : ComposableArrows _ k.unop.len) ∈
      (missLowChains J (n + 1)).obj k := by
    obtain ⟨i, hi⟩ := hy
    refine ⟨i, fun l h₀ e ↦ hi l ?_⟩
    change ∀ a, ofJoin.obj ((chainOf y).obj l) ≠ _ at h₀
    change coord.obj (ofJoin.obj ((chainOf y).obj l)) = i at e
    show (chainOf y).obj l = _
    generalize (chainOf y).obj l = z at h₀ e ⊢
    rcases z with a | j
    · exact absurd rfl (h₀ (a, 0))
    · exact congrArg Join.right e
  refine (hg₂ 2 k _ hm).trans (value_congr f ?_ _ _)
  exact (Functor.assoc _ _ _).trans ((congrArg (chainOf y ⋙ ·) ofJoin_foldBoth).trans
    (Functor.comp_id _))

end Canon.JoinFill
