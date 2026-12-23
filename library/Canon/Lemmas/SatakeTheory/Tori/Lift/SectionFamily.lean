import Canon.InfinityCat.CommutativeModules

/-!
# The family of sections along a map

For maps `p : E ⟶ T` and `t : T ⟶ S` of simplicial sets the sections of `p` over the fibres of
`t` form a family over `S`, the dependent product: maps into it from `σ : K ⟶ S` are the maps over
`T` from the fibre product of `σ` and `t` to `E`.

## Main definitions and results

* `SatakeTheory.sectionFamily t p`: the family, with its projection `SectionFamily.proj`.
* `SatakeTheory.SectionFamily.eval`: the value of a simplex of the family at a simplex of `T`.
* `SatakeTheory.SectionFamily.lift`, `SatakeTheory.SectionFamily.valueMap`: maps into the family and
  the maps they give.
* `SatakeTheory.SectionFamily.ι_comp_lift`: the restriction of a map to a simplicial subset.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SatakeTheory

variable {S T E : SSet.{u}} (t : T ⟶ S) (p : E ⟶ T)

/-- A simplex of the family of sections of `p` over the fibres of `t`: a simplex of `S` with
values at the simplices of `T` over its images. -/
structure SectionFamily.Simplex (n : SimplexCategoryᵒᵖ) where
  /-- The simplex of the base. -/
  base : S.obj n
  /-- The values. -/
  value : ∀ {k : SimplexCategoryᵒᵖ} (α : n ⟶ k) (y : T.obj k), t.app k y = S.map α base → E.obj k
  /-- The values lie over their arguments. -/
  app_value : ∀ {k} (α : n ⟶ k) (y) (h), p.app k (value α y h) = y
  /-- The values are compatible. -/
  map_value : ∀ {k l} (α : n ⟶ k) (β : k ⟶ l) (y) (h), E.map β (value α y h) =
    value (α ≫ β) (T.map β y)
      ((NatTrans.naturality_apply t β y).trans
        ((congrArg (S.map β) h).trans (Functor.map_comp_apply S α β base).symm))

namespace SectionFamily

variable {t p} {n m : SimplexCategoryᵒᵖ}

/-- Values at equal arguments. -/
theorem Simplex.value_congr (x : Simplex t p n) {k : SimplexCategoryᵒᵖ} {α α' : n ⟶ k}
    {y y' : T.obj k} (hα : α = α') (hy : y = y') (h h') : x.value α y h = x.value α' y' h' := by
  subst hα hy
  rfl

/-- Simplices with the same base and the same values are equal. -/
theorem Simplex.ext {x x' : Simplex t p n} (h : x.base = x'.base)
    (h' : ∀ {k} (α : n ⟶ k) (y) (hy) (hy'), x.value α y hy = x'.value α y hy') : x = x' := by
  obtain ⟨b, v, _, _⟩ := x
  obtain ⟨b', v', _, _⟩ := x'
  obtain rfl : b = b' := h
  obtain rfl : @v = @v' := by
    funext k α y hy
    exact h' α y hy hy
  rfl

/-- The image of a simplex under an operator. -/
def Simplex.restrict (γ : n ⟶ m) (x : Simplex t p n) : Simplex t p m where
  base := S.map γ x.base
  value α y h := x.value (γ ≫ α) y (h.trans (Functor.map_comp_apply S γ α x.base).symm)
  app_value _ _ _ := x.app_value _ _ _
  map_value _ _ _ _ := (x.map_value _ _ _ _).trans
    (x.value_congr (Category.assoc _ _ _) rfl _ _)

end SectionFamily

/-- The family over `S` of the sections of `p : E ⟶ T` over the fibres of `t : T ⟶ S`. -/
def sectionFamily : SSet.{u} where
  obj n := SectionFamily.Simplex t p n
  map γ := TypeCat.ofHom fun x => x.restrict γ
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => SectionFamily.Simplex.ext
    (Functor.map_id_apply S _ x.base) fun _ _ _ _ => x.value_congr (Category.id_comp _) rfl _ _
  map_comp γ δ := ConcreteCategory.hom_ext _ _ fun x => SectionFamily.Simplex.ext
    (Functor.map_comp_apply S γ δ x.base) fun _ _ _ _ =>
      x.value_congr (Category.assoc _ _ _) rfl _ _

namespace SectionFamily

/-- The projection of the family of sections to the base. -/
def proj : sectionFamily t p ⟶ S where
  app _ := TypeCat.ofHom fun x => Simplex.base x
  naturality _ _ _ := rfl

variable {t p} {n m : SimplexCategoryᵒᵖ}

/-- The value of a simplex of the family at a simplex of `T` over the same simplex of the base. -/
def eval (x : (sectionFamily t p).obj n) (y : T.obj n) (h : t.app n y = (proj t p).app n x) :
    E.obj n :=
  Simplex.value x (𝟙 n) y (h.trans (Functor.map_id_apply S _ _).symm)

/-- The value lies over its argument. -/
theorem app_eval (x : (sectionFamily t p).obj n) (y : T.obj n) (h) :
    p.app n (eval x y h) = y :=
  Simplex.app_value x _ _ _

/-- The value at equal arguments. -/
theorem eval_congr {x x' : (sectionFamily t p).obj n} {y y' : T.obj n} (hx : x = x') (hy : y = y')
    (h h') : eval x y h = eval x' y' h' := by
  subst hx hy
  rfl

/-- Values of the image of a simplex under an operator. -/
theorem eval_map (x : (sectionFamily t p).obj n) (γ : n ⟶ m) (y : T.obj m) (h) (h') :
    eval ((sectionFamily t p).map γ x) y h = Simplex.value x γ y h' :=
  Simplex.value_congr x (Category.comp_id _) rfl _ _

/-- The values are compatible with operators. -/
theorem map_eval (x : (sectionFamily t p).obj n) (γ : n ⟶ m) (y : T.obj n) (h) (h') :
    E.map γ (eval x y h) = eval ((sectionFamily t p).map γ x) (T.map γ y) h' :=
  (Simplex.map_value x _ _ _ _).trans
    (Simplex.value_congr x ((Category.id_comp _).trans (Category.comp_id _).symm) rfl _ _)

/-- Simplices with the same base whose images have the same values are equal. -/
theorem ext_eval {x x' : (sectionFamily t p).obj n} (h : (proj t p).app n x = (proj t p).app n x')
    (h' : ∀ {k} (γ : n ⟶ k) (y : T.obj k) (hy) (hy'),
      eval ((sectionFamily t p).map γ x) y hy = eval ((sectionFamily t p).map γ x') y hy') :
    x = x' :=
  Simplex.ext h fun γ y hy hy' => (eval_map x γ y hy _).symm.trans ((h' γ y hy hy').trans
    (eval_map x' γ y hy' _))

section Maps

variable {K : SSet.{u}}

/-- Naturality of values. -/
theorem eval_naturality (f : K ⟶ sectionFamily t p) (y : K ⟶ T) (γ : n ⟶ m) (z : K.obj n) (h h') :
    eval (f.app m (K.map γ z)) (y.app m (K.map γ z)) h =
      E.map γ (eval (f.app n z) (y.app n z) h') :=
  have e₁ := NatTrans.naturality_apply f γ z
  have e₂ := NatTrans.naturality_apply y γ z
  (eval_congr e₁ e₂ h (by rw [← e₁, ← e₂]; exact h)).trans (map_eval _ γ _ _ _).symm

/-- Maps to the family of sections and to `T` over the same map to the base, on simplices. -/
theorem app_eq_of_comp_eq {f : K ⟶ sectionFamily t p} {y : K ⟶ T} (h : f ≫ proj t p = y ≫ t)
    (z : K.obj n) : t.app n (y.app n z) = (proj t p).app n (f.app n z) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app h n) z).symm

/-- The map to `E` given by a map to the family of sections and a map to `T` over the same map to
the base. -/
def valueMap (f : K ⟶ sectionFamily t p) (y : K ⟶ T) (h : f ≫ proj t p = y ≫ t) : K ⟶ E where
  app n := TypeCat.ofHom fun z => eval (f.app n z) (y.app n z) (app_eq_of_comp_eq h z)
  naturality _ _ γ := ConcreteCategory.hom_ext _ _ fun z =>
    eval_naturality f y γ z (app_eq_of_comp_eq h _) (app_eq_of_comp_eq h z)

/-- The value lies over its argument. -/
theorem valueMap_comp (f : K ⟶ sectionFamily t p) (y : K ⟶ T) (h) : valueMap f y h ≫ p = y :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => app_eval _ _ (app_eq_of_comp_eq h z)

/-- Membership in the fibre product. -/
theorem mem_matchedPairs {σ : K ⟶ S} {z : K.obj n} {y : T.obj n} :
    (z, y) ∈ (matchedPairs σ t).obj n ↔ σ.app n z = t.app n y :=
  Iff.rfl

variable {σ : K ⟶ S} (g : (matchedPairs σ t : SSet.{u}) ⟶ E)
  (hg : g ≫ p = (matchedPairs σ t).ι ≫ snd _ _)

omit hg in
/-- The values of a map on the fibre product at equal arguments. -/
theorem app_matchedPairs_congr {z z' : K.obj n} {y y' : T.obj n} (hz : z = z') (hy : y = y')
    (h h') : g.app n ⟨(z, y), h⟩ = g.app n ⟨(z', y'), h'⟩ := by
  subst hz hy
  rfl

/-- The simplices of the map to the family of sections. -/
def liftSimplex (z : K.obj n) : Simplex t p n where
  base := σ.app n z
  value := fun {k} α y h => g.app k ⟨(K.map α z, y),
    mem_matchedPairs.2 ((NatTrans.naturality_apply σ α z).trans h.symm)⟩
  app_value := fun {k} _ _ _ => ConcreteCategory.congr_hom (NatTrans.congr_app hg k) _
  map_value := fun α β y _ => (NatTrans.naturality_apply g β _).symm.trans
    (app_matchedPairs_congr g (z := K.map β (K.map α z)) (y := T.map β y)
      (Functor.map_comp_apply K α β z).symm rfl _ _)

/-- The map to the family of sections over `σ` given by a map over `T` on the fibre product. -/
def lift : K ⟶ sectionFamily t p where
  app _ := TypeCat.ofHom fun z => liftSimplex g hg z
  naturality _ _ γ := ConcreteCategory.hom_ext _ _ fun z => Simplex.ext
    (NatTrans.naturality_apply σ γ z) fun α _ _ _ => app_matchedPairs_congr g
      (Functor.map_comp_apply K γ α z).symm rfl _ _

/-- The map lies over `σ`. -/
theorem lift_proj : lift g hg ≫ proj t p = σ :=
  rfl

/-- The values of the map. -/
theorem eval_lift {n : SimplexCategoryᵒᵖ} (z : K.obj n) (y : T.obj n) (h) (h') :
    eval ((lift g hg).app n z) y h = g.app n ⟨(z, y), h'⟩ :=
  app_matchedPairs_congr g (z := K.map (𝟙 n) z) (y := y) (Functor.map_id_apply K _ z) rfl _ _

variable {g hg}

/-- A map from a simplicial subset is the restriction of the map given by a map over `T` with the
same values. -/
theorem ι_comp_lift (A : K.Subcomplex) (f : (A : SSet.{u}) ⟶ sectionFamily t p)
    (hf : f ≫ proj t p = A.ι ≫ σ)
    (hv : ∀ {k} (z : K.obj k) (hz : z ∈ A.obj k) (y : T.obj k) (h) (h'),
      g.app k ⟨(z, y), h⟩ = eval (f.app k ⟨z, hz⟩) y h') : A.ι ≫ lift g hg = f := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine ext_eval (ConcreteCategory.congr_hom (NatTrans.congr_app hf n) z).symm
    fun {k} γ y hy hy' => ?_
  have e : (sectionFamily t p).map γ (f.app n z) = f.app k ((A : SSet.{u}).map γ z) :=
    (NatTrans.naturality_apply f γ z).symm
  have e' : (sectionFamily t p).map γ ((A.ι ≫ lift g hg).app n z) =
      (lift g hg).app k (K.map γ z.1) :=
    (NatTrans.naturality_apply (lift g hg) γ z.1).symm
  have h₁ := hy
  have h₂ := hy'
  rw [e'] at h₁
  rw [e] at h₂
  exact (eval_congr e' rfl _ h₁).trans ((eval_lift g hg _ y _ h₁.symm).trans
    ((hv _ ((A : SSet.{u}).map γ z).2 y _ h₂).trans (eval_congr e.symm rfl _ _)))

end Maps

end SectionFamily

end SatakeTheory
