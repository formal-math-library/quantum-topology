import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Cylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.JoinFill

/-!
# Cones on joins with a point

A cocone on a diagram on the nerve of `J` in a quasicategory gives a map out of the nerve of the
join of `J` with a point, whose cone is a colimit cocone after exactly those maps after which the
given cocone is one.

## Main results

* `Canon.JoinFill.exists_cone`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace Canon.JoinFill

open JoinCylinder

variable {J : Type} [SmallCategory J]

variable (J) in
/-- The cone with the first vertex of the chain as its point. -/
def joinCone (n : ℕ) : Fin 2 × J ⥤ Join J (Fin (n + 1)) :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    ({ app := fun x ↦ Join.edge x 0
       naturality := fun x _ _ ↦
        Subsingleton.elim (α := Join.left x ⟶ Join.right (0 : Fin (n + 1))) _ _ } :
      Join.inclLeft J (Fin (n + 1)) ⟶ (Functor.const J).obj (Join.right 0)))

/-- The cone at the first vertex is the cone on the join. -/
theorem coneFunctor_eq (n : ℕ) : coneFunctor (J := J) (n := n) = joinCone J (n + 1) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨e, x⟩
    match e with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨e, x⟩ ⟨e', y⟩ ⟨h, f⟩
    match e, e' with
    | 0, 0 => exact heq_of_eq (congrArg ULift.up (Category.id_comp f).symm)
    | 0, 1 => exact heq_of_eq (Subsingleton.elim
        (α := Join.left x ⟶ Join.right (0 : Fin (n + 1 + 1))) _ _)
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact join_hom_heq rfl rfl (fun _ h ↦ left_ne_right _ _ h.symm) _ _

/-- The upper levels over the single value. -/
abbrev upperLevels : Fin 2 × J ⥤ Cyl J 0 :=
  ((CategoryTheory.Prod.snd (Fin 2) J).prod' ((Functor.const _).obj 0)).prod'
    (CategoryTheory.Prod.fst (Fin 2) J) ⋙ topIncl

/-- The upper levels go to the bottom at their top. -/
def upperToBottom : upperLevels (J := J) ⟶ joinCone J 0 ⋙ ofJoin where
  app z := match z with
    | (0, _) => 𝟙 _
    | (1, x) => InducedCategory.homMk (Join.edge x 0, 𝟙 _, homOfLE (Fin.le_last _))
  naturality := by
    rintro ⟨e, x⟩ ⟨e', y⟩ ⟨h, f⟩
    match e, e' with
    | 0, 0 =>
      refine InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext ?_ (hom₂_eq _ _))
      exact congrArg ULift.up (((Category.comp_id f).trans (Category.id_comp f).symm).trans
        (Category.id_comp _).symm)
    | 0, 1 => exact InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext
        (Subsingleton.elim (α := Join.left x ⟶ Join.right (0 : Fin 1)) _ _) (hom₂_eq _ _))
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext
        (Subsingleton.elim (α := Join.left x ⟶ Join.right (0 : Fin 1)) _ _) (hom₂_eq _ _))

variable {X : SSet.{u}} [SSet.Quasicategory X]

/-- A map on the cylinder from a cocone: the cocone on the upper levels, its point below. -/
theorem exists_cylinder_extension (k : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[1] ⟶ X)
    (z : X _⦋0⦌) (hk : SSet.ι₁ ≫ k = SSet.const z) :
    ∃ g : SSet.uliftFunctor.{u, 0}.obj (nerve (Cyl J 0)) ⟶ X,
      (∀ l x (h : ∀ i, isTop J 0 ((chainOf x).obj i)),
        g.app l ⟨x⟩ = k.app l ((topSimplex.{u} x h).1.1, (topSimplex x h).2)) ∧
      ∀ l x (_ : x ∈ (lowChains J 0).obj l),
        g.app l ⟨x⟩ = X.map (SimplexCategory.const l.unop ⦋0⦌ 0).op z := by
  let v : ∀ (i : Fin 3) (l : SimplexCategoryᵒᵖ) (x : (nerve (Cyl J 0)).obj l),
      x ∈ (firstParts J 0 i).obj l → X.obj l
    | 0, l, x, h => k.app l ((topSimplex.{u} x h).1.1, (topSimplex x h).2)
    | 1, l, _, _ => X.map (SimplexCategory.const l.unop ⦋0⦌ 0).op z
    | 2, _, _, h => absurd h fun ⟨i, hi⟩ ↦ hi 0 (Subsingleton.elim (α := Fin 1) _ _)
  have h01 : ∀ l x h h', v 0 l x h = v 1 l x h' := fun l x h h' ↦ by
    refine (congrArg (fun p ↦ k.app l (p.1.1, p.2)) (topSimplex_eq_ι₁ x h h')).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hk l) _
  have h2 : ∀ (l : SimplexCategoryᵒᵖ) (x : (nerve (Cyl J 0)).obj l),
      x ∉ (firstParts J 0 2).obj l := fun l x ⟨i, hi⟩ ↦
    hi 0 (Subsingleton.elim (α := Fin 1) _ _)
  obtain ⟨g₀, hg₀⟩ := NerveExtension.exists_glue (firstParts J 0) v (fun i l l' g x hx ↦ by
      match i with
      | 0 =>
        let q : (SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[1]).obj l :=
          ((topSimplex.{u} x hx).1.1, (topSimplex x hx).2)
        exact NatTrans.naturality_apply k g q
      | 1 =>
        show X.map _ z = X.map g (X.map _ z)
        rw [← X.map_comp_apply]
        exact congrArg (fun θ ↦ X.map θ z) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
      | 2 => exact absurd hx (h2 l x)) (fun i j l x hi hj ↦ by
      match i, j with
      | 0, 0 => rfl
      | 1, 1 => rfl
      | 0, 1 => exact h01 l x hi hj
      | 1, 0 => exact (h01 l x hj hi).symm
      | 0, 2 => exact absurd hj (h2 l x)
      | 1, 2 => exact absurd hj (h2 l x)
      | 2, 0 => exact absurd hi (h2 l x)
      | 2, 1 => exact absurd hi (h2 l x)
      | 2, 2 => exact absurd hi (h2 l x))
  obtain ⟨g, rfl⟩ := NerveExtension.exists_extension firstParts_data g₀
  exact ⟨g, fun l x h ↦ hg₀ 0 l x h, fun l x h ↦ hg₀ 1 l x h⟩

/-- A cocone gives a map out of the join with a point that restricts to its diagram and is a
colimit cocone at the point after every map after which the cocone is. -/
theorem exists_cone (k : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[1] ⟶ X)
    (z : X _⦋0⦌) (hk : SSet.ι₁ ≫ k = SSet.const z) :
    ∃ G : SSet.uliftFunctor.{u, 0}.obj (nerve (Join J (Fin 1))) ⟶ X,
      SSet.uliftFunctor.{u, 0}.map (nerveMap (Join.inclLeft J (Fin 1))) ≫ G = SSet.ι₀ ≫ k ∧
      G.app (op ⦋0⦌) ⟨show (nerve (Join J (Fin 1))).obj (op ⦋0⦌) from
        ComposableArrows.mk₀ (Join.right 0)⟩ = z ∧
      ∀ {Y : SSet.{u}} [SSet.Quasicategory Y] (f : X ⟶ Y),
        SSet.IsColimitCylinder (k ≫ f) (f.app _ z) → SSet.IsColimitCylinder (nerveCylinder J ≫
          SSet.uliftFunctor.{u, 0}.map (nerveMap (joinCone J 0)) ≫ G ≫ f) (f.app _ z) := by
  obtain ⟨g, hg₀, hg₁⟩ := exists_cylinder_extension k z hk
  let U := SSet.uliftFunctor.{u, 0}
  have hC₁ : nerveCylinder.{u} J ≫ U.map (nerveMap upperLevels) ≫ g = k := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨y⟩, e⟩ ↦ ?_
    let P : ComposableArrows ((J × Fin (0 + 1)) × Fin 2) l.unop.len :=
      Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor y ⋙
        ((CategoryTheory.Prod.snd (Fin 2) J).prod' ((Functor.const _).obj 0)).prod'
          (CategoryTheory.Prod.fst (Fin 2) J)
    have ht : ∀ i, isTop J 0 ((chainOf (P ⋙ topIncl : ComposableArrows _ _)).obj i) :=
      fun i ↦ rfl
    refine (hg₀ l _ ht).trans ?_
    refine (congrArg (fun Q ↦ k.app l ((pairSimplex.{u} Q).1.1, (pairSimplex Q).2))
      (topPart_eq ht (P := P) rfl)).trans ?_
    refine congrArg (k.app l) (Prod.ext (ULift.ext _ _ ?_) ?_)
    · exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
    · exact SSet.stdSimplex.objEquiv.symm_apply_eq.2
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl)))
  let R : Fin 2 × (Fin 2 × J) ⥤ Cyl J 0 :=
    Functor.uncurry.obj (ComposableArrows.mk₁ (upperToBottom (J := J)))
  let S := nerveCylinder.{u} J ▷ Δ[1] ≫ nerveCylinder (Fin 2 × J) ≫ U.map (nerveMap R) ≫ g
  let k' := nerveCylinder.{u} J ≫ U.map (nerveMap (joinCone J 0)) ≫ U.map (nerveMap ofJoin) ≫ g
  have hS₀ : SSet.ι₀ ≫ S = k := by
    show SSet.ι₀ ≫ nerveCylinder.{u} J ▷ Δ[1] ≫ _ = _
    rw [SSet.ι₀_comp_assoc, reassoc_of% ι₀_nerveCylinder_mk₁ (upperToBottom (J := J)), hC₁]
  have hS₁ : SSet.ι₁ ≫ S = k' := by
    show SSet.ι₁ ≫ nerveCylinder.{u} J ▷ Δ[1] ≫ _ = _
    rw [SSet.ι₁_comp_assoc, reassoc_of% ι₁_nerveCylinder_mk₁ (upperToBottom (J := J))]
    refine congrArg (nerveCylinder.{u} J ≫ ·) ?_
    rw [← Category.assoc, ← U.map_comp]
    rfl
  have hend : SSet.ι₁ ▷ Δ[1] ≫ S = SSet.const z := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨y⟩, e⟩ ↦ ?_
    refine hg₁ l _ fun i a h ↦ ?_
    change R.obj ((SSet.stdSimplex.objEquiv e).toOrderHom i, ((1 : Fin 2), y.obj i)) = _ at h
    generalize (SSet.stdSimplex.objEquiv e).toOrderHom i = s at h
    match s with
    | 0 => exact absurd (congrArg Prod.snd (Sum.inl.inj h)) (show (1 : Fin 2) ≠ 0 by decide)
    | 1 => cases h
  have hstart : SSet.ι₀ ▷ Δ[1] ≫ S = fst _ _ ≫ SSet.ι₀ ≫ k := by
    conv_rhs => rw [← hC₁]
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨y⟩, e⟩ ↦ ?_
    have hR : ((𝟭 (Fin 2)).prod (Prod.sectR (0 : Fin 2) J)) ⋙ R =
        CategoryTheory.Prod.snd (Fin 2) J ⋙ Prod.sectR (0 : Fin 2) J ⋙ upperLevels := by
      refine CategoryTheory.Functor.hext ?_ ?_
      · rintro ⟨s, x⟩
        match s with
        | 0 => rfl
        | 1 => rfl
      · rintro ⟨s, x⟩ ⟨s', x'⟩ ⟨h, f⟩
        match s, s' with
        | 0, 0 => exact heq_of_eq (InducedCategory.hom_ext
            (CategoryTheory.Prod.hom_ext (congrArg ULift.up (Category.id_comp _)) (hom₂_eq _ _)))
        | 0, 1 => exact heq_of_eq (InducedCategory.hom_ext
            (CategoryTheory.Prod.hom_ext (congrArg ULift.up ((Category.id_comp _).trans
              (Category.id_comp f))) (hom₂_eq _ _)))
        | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
        | 1, 1 => exact heq_of_eq (InducedCategory.hom_ext
            (CategoryTheory.Prod.hom_ext (congrArg ULift.up ((Category.id_comp _).trans
              (Category.id_comp f))) (hom₂_eq _ _)))
    exact congrArg (fun F : Fin 2 × J ⥤ Cyl J 0 ↦ g.app l
      ⟨Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv e)).toFunctor y ⋙ F⟩) hR
  refine ⟨U.map (nerveMap ofJoin) ≫ g, ?_, ?_, fun {Y} _ f hf ↦ ?_⟩
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨y⟩ ↦ ?_
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (SSet.ι₀ ≫ ·) hC₁) l) ⟨y⟩
    refine Eq.trans (congrArg (fun c : ComposableArrows (Cyl J 0) l.unop.len ↦ g.app l ⟨c⟩) ?_) this
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  · refine (hg₁ (op ⦋0⦌) _ fun i a h ↦ ?_).trans ?_
    · cases h
    · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ ↦ X.map θ.op z) (Subsingleton.elim _ _)).trans
        (X.map_id_apply _ z)
  · let L : SSet.Homotopy (k ≫ f) (k' ≫ f) := SSet.Homotopy.ofCylinder (S ≫ f)
      (by rw [reassoc_of% hS₀]) (by rw [reassoc_of% hS₁])
    have hdeg : ∀ (g' : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⟶ Y)
        (p : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⟶
          SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[1]),
        p ▷ Δ[1] ≫ L.h = fst _ _ ≫ g' →
          ∀ v, SSet.IsEquivalenceEdge_o (L.track (p.app _ v)) := fun g' p h v ↦ by
      refine SSet.isEquivalenceEdge_of_edge_eq (e := (SSet.Edge.id v).map g') ?_
        (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.id (g'.app _ v))
          (congrArg SSet.Edge.edge (SSet.Edge.map_id v g').symm)
          ⟨SSet.Edge.InvStruct.invStructId _⟩)
      let q : (SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[1]).obj (op ⦋1⦌) :=
        ((SSet.Edge.id v).edge, SSet.stdSimplex.objMk₁ 1)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) q).symm.trans ?_
      exact congrArg (fun q ↦ L.h.app (op ⦋1⦌) q)
        (Prod.ext (congrArg SSet.Edge.edge (SSet.Edge.map_id v p)) rfl)
    have hL : L.IsInvertible := by
      rintro ⟨v, e⟩
      obtain he | he : SSet.stdSimplex.objEquiv e = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ∨
          SSet.stdSimplex.objEquiv e = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
        rcases Fin.exists_fin_two.1 ⟨(SSet.stdSimplex.objEquiv e).toOrderHom 0, rfl⟩ with h | h
        · exact Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
            rw [Subsingleton.elim (α := Fin 1) i 0, h]; rfl)))
        · exact Or.inr (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
            rw [Subsingleton.elim (α := Fin 1) i 0, h]; rfl)))
      · have : (v, e) = (SSet.ι₀ : _ ⟶ _ ⊗ Δ[1]).app _ v := Prod.ext rfl
          (SSet.stdSimplex.objEquiv.injective (he.trans (SimplexCategory.Hom.ext _ _ rfl)))
        rw [this]
        exact hdeg (SSet.ι₀ ≫ k ≫ f) SSet.ι₀
          (show SSet.ι₀ ▷ Δ[1] ≫ S ≫ f = _ by rw [reassoc_of% hstart]) v
      · have : (v, e) = (SSet.ι₁ : _ ⟶ _ ⊗ Δ[1]).app _ v := Prod.ext rfl
          (SSet.stdSimplex.objEquiv.injective (he.trans (SimplexCategory.Hom.ext _ _ rfl)))
        rw [this]
        exact hdeg (SSet.const (f.app _ z)) SSet.ι₁
          (show SSet.ι₁ ▷ Δ[1] ≫ S ≫ f = _ by
            rw [reassoc_of% hend, SSet.const_comp, SSet.comp_const]) v
    have h := (SSet.IsColimitCylinder.iff_of_homotopy L hL (SSet.Edge.id (f.app _ z))
      ⟨SSet.Edge.InvStruct.invStructId _⟩ (by
        show SSet.ι₁ ▷ Δ[1] ≫ S ≫ f = _
        rw [reassoc_of% hend, SSet.const_comp]
        refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
        show Y.map _ (f.app _ z) = Y.map _ (Y.map _ (f.app _ z))
        rw [← Y.map_comp_apply]
        exact congrArg (fun θ ↦ Y.map θ (f.app _ z))
          (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))).1 hf
    simpa only [k', Category.assoc] using h

end Canon.JoinFill
