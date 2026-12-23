import Canon.Models.CofiberSpectra.Claims

namespace SimplicialSmashCurry

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

variable {X K Z : PointedSSet.{u}}

/-- The map `K × Δ[n] → X × K`, `(k, θ) ↦ (x·θ, k)`, of an `n`-simplex `x` of `X`. -/
noncomputable def shift {n : SimplexCategory} (x : X.right.obj (op n)) :
    K.right ⊗ SSet.stdSimplex.obj n ⟶ X.right ⊗ K.right :=
  lift (snd _ _ ≫ SSet.yonedaEquiv.symm x) (fst _ _)

/-- The map `K × Δ[n] → Z`, `(k, θ) ↦ f[x·θ, k]`, of a based map `f : X ∧ K → Z` and an
`n`-simplex `x` of `X`. -/
noncomputable def curryMap (f : PointedSSet.smash.obj (X, K) ⟶ Z) {n : SimplexCategory}
    (x : X.right.obj (op n)) : K.right ⊗ SSet.stdSimplex.obj n ⟶ Z.right :=
  shift x ≫ pushout.inl (PointedSSet.wedgeInclusion X K) (toUnit _) ≫ f.right

/-- On `∗ × Δ[n]` the map `(k, θ) ↦ (x·θ, k)` lands in the wedge, as `x·θ ∨ ∗`. -/
theorem whiskerRight_shift {n : SimplexCategory} (x : X.right.obj (op n)) :
    K.hom ▷ SSet.stdSimplex.obj n ≫ shift (K := K) x =
      snd _ _ ≫ SSet.yonedaEquiv.symm x ≫ coprod.inl ≫ PointedSSet.wedgeInclusion X K := by
  rw [PointedSSet.wedgeInclusion, coprod.inl_desc]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [shift, Category.assoc, lift_fst, whiskerRight_snd_assoc, Category.comp_id]
  · simp only [shift, Category.assoc, lift_snd, whiskerRight_fst, comp_toUnit_assoc]
    rw [toUnit_unique (fst _ _) (toUnit _)]

/-- `a(f)(x)` sends `∗ × Δ[n]` to the basepoint of `Z`. -/
theorem curryMap_base (f : PointedSSet.smash.obj (X, K) ⟶ Z) {n : SimplexCategory}
    (x : X.right.obj (op n)) :
    K.hom ▷ SSet.stdSimplex.obj n ≫ curryMap f x = toUnit _ ≫ Z.hom := by
  have hf : pushout.inr (PointedSSet.wedgeInclusion X K) (toUnit _) ≫ f.right = Z.hom :=
    Under.w f
  have hw : PointedSSet.wedgeInclusion X K ≫
      pushout.inl (PointedSSet.wedgeInclusion X K) (toUnit _) ≫ f.right = toUnit _ ≫ Z.hom :=
    (pushout.condition_assoc (f.right : pushout _ _ ⟶ Z.right)).trans
      (congrArg (toUnit _ ≫ ·) hf)
  rw [curryMap, ← Category.assoc, whiskerRight_shift]
  simp only [Category.assoc, hw, comp_toUnit_assoc]

/-- The map `(k, θ) ↦ (x·θ, k)` is natural in the simplex `x`. -/
theorem shift_map {n n' : SimplexCategory} (θ : n' ⟶ n) (x : X.right.obj (op n)) :
    shift (K := K) (X.right.map θ.op x) = K.right ◁ SSet.stdSimplex.map θ ≫ shift x := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [shift, Category.assoc, lift_fst, whiskerLeft_snd_assoc,
      SSet.yonedaEquiv_symm_naturality_left]
  · simp only [shift, Category.assoc, lift_snd, whiskerLeft_fst]

/-- `a(f)(x)` is natural in the simplex `x`. -/
theorem curryMap_map (f : PointedSSet.smash.obj (X, K) ⟶ Z) {n n' : SimplexCategory}
    (θ : n' ⟶ n) (x : X.right.obj (op n)) :
    curryMap f (X.right.map θ.op x) = K.right ◁ SSet.stdSimplex.map θ ≫ curryMap f x := by
  rw [curryMap, shift_map, Category.assoc, curryMap]

end SimplicialSmashCurry

namespace SimplicialSmashCurry

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

variable {X K Z : PointedSSet.{u}}

/-- The `n`-simplex `a(f)(x)` of `Map_{S∗}(K, Z)`: the based map `(k, θ) ↦ f[x·θ, k]`. -/
noncomputable def currySimplex (f : PointedSSet.smash.obj (X, K) ⟶ Z) {n : SimplexCategory}
    (x : X.right.obj (op n)) : (PointedSSet.mappingSpace K Z).right.obj (op n) :=
  ⟨curryMap f x, curryMap_base f x⟩

/-- The simplicial map `X → Map_{S∗}(K, Z)`, `x ↦ a(f)(x)`. -/
noncomputable def curryHom (f : PointedSSet.smash.obj (X, K) ⟶ Z) :
    X.right ⟶ (PointedSSet.mappingSpace K Z).right where
  app n := ↾fun x => currySimplex f (n := n.unop) x
  naturality n n' θ := by
    ext x
    exact Subtype.ext (curryMap_map f θ.unop x)

/-- At the basepoint simplex, `(k, θ) ↦ (∗, k)` lands in the wedge. -/
theorem shift_base {n : SimplexCategory} (u : (𝟙_ SSet.{u}).obj (op n)) :
    shift (K := K) (X.hom.app (op n) u) =
      fst _ _ ≫ coprod.inr ≫ PointedSSet.wedgeInclusion X K := by
  have e : SSet.yonedaEquiv.symm (X.hom.app (op n) u) = toUnit _ ≫ X.hom :=
    (SSet.yonedaEquiv_symm_comp u X.hom).symm.trans
      (congrArg (· ≫ X.hom) (toUnit_unique _ _))
  rw [PointedSSet.wedgeInclusion, coprod.inr_desc]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [shift, Category.assoc, lift_fst, e, comp_toUnit_assoc]
  · simp only [shift, Category.assoc, lift_snd, Category.comp_id]

/-- `a(f)` sends the basepoint simplex to the constant map. -/
theorem curryMap_base_simplex (f : PointedSSet.smash.obj (X, K) ⟶ Z) {n : SimplexCategory}
    (u : (𝟙_ SSet.{u}).obj (op n)) : curryMap f (X.hom.app (op n) u) = toUnit _ ≫ Z.hom := by
  have hf : pushout.inr (PointedSSet.wedgeInclusion X K) (toUnit _) ≫ f.right = Z.hom :=
    Under.w f
  have hw : PointedSSet.wedgeInclusion X K ≫
      pushout.inl (PointedSSet.wedgeInclusion X K) (toUnit _) ≫ f.right = toUnit _ ≫ Z.hom :=
    (pushout.condition_assoc (f.right : pushout _ _ ⟶ Z.right)).trans
      (congrArg (toUnit _ ≫ ·) hf)
  rw [curryMap, shift_base]
  simp only [Category.assoc, hw, comp_toUnit_assoc]

/-- The direction `a : S∗(X ∧ K, Z) → S∗(X, Map_{S∗}(K, Z))`. -/
noncomputable def curry (f : PointedSSet.smash.obj (X, K) ⟶ Z) :
    X ⟶ PointedSSet.mappingSpace K Z :=
  Under.homMk (curryHom f) (by
    ext n u
    exact Subtype.ext (curryMap_base_simplex f (n := n.unop) u))

/-- The map `X × K → Z`, `(x, k) ↦ g(x)(k, id)`, of a based map `g : X → Map_{S∗}(K, Z)`. -/
noncomputable def evalMap (g : X ⟶ PointedSSet.mappingSpace K Z) :
    X.right ⊗ K.right ⟶ Z.right where
  app m := ↾fun p => (g.right.app m p.1).1.app m (p.2, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))
  naturality m m' φ := by
    ext ⟨x, k⟩
    have h := congrArg (fun s : (PointedSSet.mappingSpace K Z).right.obj m' =>
      s.1.app m' (K.right.map φ k, SSet.stdSimplex.objEquiv.symm (𝟙 m'.unop)))
      (NatTrans.naturality_apply g.right φ x)
    refine h.trans ?_
    have h' := NatTrans.naturality_apply (g.right.app m x).1 φ
      ((k, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)) :
        (K.right ⊗ SSet.stdSimplex.obj m.unop).obj m)
    refine Eq.trans ?_ h'
    show (g.right.app m x).1.app m'
        (K.right.map φ k, SSet.stdSimplex.objEquiv.symm (𝟙 m'.unop ≫ φ.unop)) =
      (g.right.app m x).1.app m'
        (K.right.map φ k, SSet.stdSimplex.objEquiv.symm (φ.unop ≫ 𝟙 m.unop))
    rw [Category.id_comp, Category.comp_id]

/-- `(x, k) ↦ g(x)(k, id)` sends the wedge `X ∨ K` to the basepoint of `Z`. -/
theorem wedge_evalMap (g : X ⟶ PointedSSet.mappingSpace K Z) :
    PointedSSet.wedgeInclusion X K ≫ evalMap g = toUnit _ ≫ Z.hom := by
  rw [PointedSSet.wedgeInclusion]
  apply coprod.hom_ext
  · simp only [coprod.inl_desc_assoc, comp_toUnit_assoc]
    ext m x
    have hx : K.hom ▷ SSet.stdSimplex.obj m.unop ≫ (g.right.app m x).1 = toUnit _ ≫ Z.hom :=
      (g.right.app m x).2
    exact congrArg (fun φ : 𝟙_ SSet ⊗ SSet.stdSimplex.obj m.unop ⟶ Z.right =>
      φ.app m (((toUnit X.right).app m x, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)) :
        (𝟙_ SSet ⊗ SSet.stdSimplex.obj m.unop).obj m)) hx
  · simp only [coprod.inr_desc_assoc, comp_toUnit_assoc]
    ext m k
    have hg : X.hom ≫ g.right = (PointedSSet.mappingSpace K Z).hom := Under.w g
    exact congrArg (fun φ : 𝟙_ SSet ⟶ (PointedSSet.mappingSpace K Z).right =>
      (φ.app m ((toUnit K.right).app m k)).1.app m
        ((k, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)) :
          (K.right ⊗ SSet.stdSimplex.obj m.unop).obj m)) hg

/-- The direction `a⁻¹ : S∗(X, Map_{S∗}(K, Z)) → S∗(X ∧ K, Z)`, `[x, k] ↦ g(x)(k, id)`, out of
the pushout `X ∧ K` of `X × K ← X ∨ K → ∗`. -/
noncomputable def uncurry (g : X ⟶ PointedSSet.mappingSpace K Z) :
    PointedSSet.smash.obj (X, K) ⟶ Z :=
  Under.homMk (pushout.desc (evalMap g) Z.hom (wedge_evalMap g)) (pushout.inr_desc _ _ _)

/-- On `X × K`, `a⁻¹(g)` is `(x, k) ↦ g(x)(k, id)`. -/
theorem inl_uncurry (g : X ⟶ PointedSSet.mappingSpace K Z) :
    pushout.inl (PointedSSet.wedgeInclusion X K) (toUnit _) ≫ (uncurry g).right = evalMap g :=
  pushout.inl_desc _ _ _

end SimplicialSmashCurry

namespace SimplicialSmashCurry

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

variable {X K Z : PointedSSet.{u}}

/-- `a⁻¹(a(f)) = f`: both agree on `X × K` (at `θ = id`) and at the basepoint. -/
theorem uncurry_curry (f : PointedSSet.smash.obj (X, K) ⟶ Z) : uncurry (curry f) = f := by
  apply Under.UnderMorphism.ext
  apply pushout.hom_ext
  · refine (inl_uncurry _).trans ?_
    ext m ⟨x, k⟩
    show (pushout.inl (PointedSSet.wedgeInclusion X K) (toUnit _) ≫ f.right).app m
        (X.right.map (𝟙 m.unop).op x, k) = _
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  · exact (pushout.inr_desc _ _ _).trans (Under.w f).symm

/-- `a(a⁻¹(g)) = g`: at `(k, θ)`, `g(x·θ)(k, id) = g(x)(k, θ)` by the naturality of `g`. -/
theorem curry_uncurry (g : X ⟶ PointedSSet.mappingSpace K Z) : curry (uncurry g) = g := by
  apply Under.UnderMorphism.ext
  ext n x
  apply Subtype.ext
  show curryMap (uncurry g) (n := n.unop) x = (g.right.app n x).1
  rw [show curryMap (uncurry g) (n := n.unop) x = shift x ≫ evalMap g from
    congrArg (shift x ≫ ·) (inl_uncurry g)]
  ext m ⟨k, α⟩
  have h := congrArg (fun s : (PointedSSet.mappingSpace K Z).right.obj m =>
      s.1.app m ((k, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)) :
        (K.right ⊗ SSet.stdSimplex.obj m.unop).obj m))
      (NatTrans.naturality_apply g.right (SSet.stdSimplex.objEquiv α).op x)
  refine h.trans ?_
  show (g.right.app n x).1.app m
      (k, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop ≫ SSet.stdSimplex.objEquiv α)) =
    (g.right.app n x).1.app m (k, α)
  rw [Category.id_comp, Equiv.symm_apply_apply]

/-- The simplicial exponential law (0.2): `S∗(X ∧ K, Z) ≃ S∗(X, Map_{S∗}(K, Z))`,
`f ↦ (x ↦ ((k, θ) ↦ f[x·θ, k]))`, with inverse `g ↦ ([x, k] ↦ g(x)(k, id))`. -/
noncomputable def smashCurryEquiv (X K Z : PointedSSet.{u}) :
    (PointedSSet.smash.obj (X, K) ⟶ Z) ≃ (X ⟶ PointedSSet.mappingSpace K Z) where
  toFun := curry
  invFun := uncurry
  left_inv := uncurry_curry
  right_inv := curry_uncurry

/-- The formula of (0.2): `a(f)(x)(k, θ) = f[x·θ, k]`. -/
theorem smashCurryEquiv_apply (f : PointedSSet.smash.obj (X, K) ⟶ Z) (n m : SimplexCategory)
    (x : X.right.obj (.op n)) (k : K.right.obj (.op m)) (θ : m ⟶ n) :
    ((smashCurryEquiv X K Z f).right.app (.op n) x).1.app (.op m)
        (k, SSet.stdSimplex.objEquiv.symm θ) =
      (pushout.inl _ _ ≫ f.right).app (.op m) (X.right.map θ.op x, k) :=
  rfl

/-- The statement of (0.2), proved by `smashCurryEquiv`. -/
theorem simplicialSmashCurry : CofiberSpectra.SimplicialSmashCurryStatement.{u} :=
  fun X K Z => ⟨smashCurryEquiv X K Z, smashCurryEquiv_apply⟩

end SimplicialSmashCurry

namespace SimplicialSmashCurry

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

variable {X X' K Z Z' : PointedSSet.{u}}

/-- Naturality in `Z`: the simplex `a(f ≫ h)(x)` is `a(f)(x)` followed by `h`. -/
theorem curry_comp_right (f : PointedSSet.smash.obj (X, K) ⟶ Z) (h : Z ⟶ Z')
    (n : SimplexCategoryᵒᵖ) (x : X.right.obj n) :
    ((curry (f ≫ h)).right.app n x).1 = ((curry f).right.app n x).1 ≫ h.right := by
  show shift (K := K) (n := n.unop) x ≫ pushout.inl _ _ ≫ f.right ≫ h.right =
    (shift (K := K) (n := n.unop) x ≫ pushout.inl _ _ ≫ f.right) ≫ h.right
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- Naturality in `Z`, with the bijection: `a(f ≫ h)(x) = a(f)(x) ≫ h`. -/
theorem smashCurryEquiv_comp_right (f : PointedSSet.smash.obj (X, K) ⟶ Z) (h : Z ⟶ Z')
    (n : SimplexCategoryᵒᵖ) (x : X.right.obj n) :
    ((smashCurryEquiv X K Z' (f ≫ h)).right.app n x).1 =
      ((smashCurryEquiv X K Z f).right.app n x).1 ≫ h.right :=
  curry_comp_right f h n x

/-- The map `(k, θ) ↦ (x·θ, k)` followed by `v × K` is the same map for the simplex `v(x)`. -/
theorem shift_tensorHom (v : X' ⟶ X) {n : SimplexCategory} (x : X'.right.obj (op n)) :
    shift (K := K) x ≫ (v.right ⊗ₘ 𝟙 K.right) = shift (v.right.app _ x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [shift, Category.assoc, tensorHom_fst, lift_fst_assoc, SSet.yonedaEquiv_symm_comp,
      lift_fst]
  · simp only [shift, Category.assoc, tensorHom_snd, Category.comp_id, lift_snd]

/-- On `X' × K`, the map `v ∧ K` is `v × K`. -/
theorem inl_smashMap (v : X' ⟶ X) :
    pushout.inl (PointedSSet.wedgeInclusion X' K) (toUnit _) ≫
        (PointedSSet.smash.map ((v, 𝟙 K) : (X', K) ⟶ (X, K))).right =
      (v.right ⊗ₘ 𝟙 K.right) ≫ pushout.inl (PointedSSet.wedgeInclusion X K) (toUnit _) :=
  pushout.inl_desc _ _ _

/-- Naturality in `X`: `a((v ∧ K) ≫ f) = v ≫ a(f)`. -/
theorem curry_smashMap_comp (v : X' ⟶ X) (f : PointedSSet.smash.obj (X, K) ⟶ Z) :
    curry (PointedSSet.smash.map ((v, 𝟙 K) : (X', K) ⟶ (X, K)) ≫ f) = v ≫ curry f := by
  apply Under.UnderMorphism.ext
  ext n x
  apply Subtype.ext
  show shift (K := K) (n := n.unop) x ≫ pushout.inl _ _ ≫
      (PointedSSet.smash.map ((v, 𝟙 K) : (X', K) ⟶ (X, K))).right ≫ f.right =
    shift (K := K) (n := n.unop) (v.right.app n x) ≫ pushout.inl _ _ ≫ f.right
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (fun φ => _ ≫ φ ≫ f.right) (inl_smashMap v)).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (· ≫ _) (shift_tensorHom v x)

/-- Naturality in `X`, with the bijection. -/
theorem smashCurryEquiv_smashMap_comp (v : X' ⟶ X) (f : PointedSSet.smash.obj (X, K) ⟶ Z) :
    smashCurryEquiv X' K Z (PointedSSet.smash.map ((v, 𝟙 K) : (X', K) ⟶ (X, K)) ≫ f) =
      v ≫ smashCurryEquiv X K Z f :=
  curry_smashMap_comp v f

end SimplicialSmashCurry
