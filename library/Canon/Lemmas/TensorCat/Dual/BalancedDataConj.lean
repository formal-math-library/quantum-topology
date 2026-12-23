/-
Balanced functors of plain categories: the action on pairs of morphisms and the balancing
between objects given up to isomorphism.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData

/-!
# Moves of a balanced functor

Let `Γ` be a functor of two variables `M × N → L` with a balancing over a monoidal category
`X` (`TensorCat.BalancedData`).

* `TensorCat.BalancedData.map₂`: the action of `Γ` on a pair of morphisms.
* `TensorCat.BalancedData.conj`: the balancing between objects given up to isomorphism: for
  `p : m₁ ≅ m ⊙ᵣ x` and `q : x ⊙ₗ n ≅ n₁`, the isomorphism `Γ (m₁, n) ≅ Γ (m, n₁)` that moves
  `x` from the first variable to the second.
* `TensorCat.BalancedData.conj_refl`: the move between the objects themselves is the
  balancing; `TensorCat.BalancedData.conj_naturality`: the moves are natural.
* `TensorCat.BalancedData.conj_comp`: two successive moves, of `x'` and then of `x`, compose
  to the move of `x ⊗ x'`; this is the pentagon, with the identifications absorbed.
* `TensorCat.BalancedData.Iso.symm`, `TensorCat.BalancedData.Iso.trans`,
  `TensorCat.BalancedData.Iso.postcomp`: the inverse and the composite of isomorphisms of
  balanced functors, and an isomorphism followed by a functor.
* `TensorCat.BalancedFunctor.restrictDataPostcompIso`: restriction to generators commutes
  with composition with a right exact linear functor.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace BalancedData

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction X M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction X N]
  {L : Type u₄} [Category.{v₄} L] (Γ : BalancedData X M N L)

/-- The action of a functor of two variables on a pair of morphisms. -/
def map₂ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    (Γ.functor.obj m).obj n ⟶ (Γ.functor.obj m').obj n' :=
  (Γ.functor.map f).app n ≫ (Γ.functor.obj m').map g

/-- A functor of two variables carries a pair of identities to the identity. -/
@[simp]
theorem map₂_id (m : M) (n : N) : Γ.map₂ (𝟙 m) (𝟙 n) = 𝟙 _ := by
  simp [map₂]

/-- A functor of two variables carries a composite of pairs of morphisms to the composite of their
images. -/
@[reassoc]
theorem map₂_comp {m m' m'' : M} {n n' n'' : N} (f : m ⟶ m') (f' : m' ⟶ m'') (g : n ⟶ n')
    (g' : n' ⟶ n'') : Γ.map₂ (f ≫ f') (g ≫ g') = Γ.map₂ f g ≫ Γ.map₂ f' g' := by
  simp only [map₂, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [NatTrans.naturality_assoc]

/-- On a pair whose first morphism is an identity, `map₂` is the functor of the second variable. -/
theorem map₂_id_left (m : M) {n n' : N} (g : n ⟶ n') :
    Γ.map₂ (𝟙 m) g = (Γ.functor.obj m).map g := by
  simp [map₂]

/-- On a pair whose second morphism is an identity, `map₂` is the component of the functor of the
first variable. -/
theorem map₂_id_right {m m' : M} (f : m ⟶ m') (n : N) :
    Γ.map₂ f (𝟙 n) = (Γ.functor.map f).app n := by
  simp [map₂]

/-- A composite in the first variable is split off from `map₂`, the first factor being applied
first. -/
@[reassoc]
theorem map₂_comp_left {m m' m'' : M} {n n' : N} (f : m ⟶ m') (f' : m' ⟶ m'') (g : n ⟶ n') :
    Γ.map₂ (f ≫ f') g = Γ.map₂ f (𝟙 n) ≫ Γ.map₂ f' g := by
  rw [← map₂_comp, Category.id_comp]

/-- A composite in the second variable is split off from `map₂`, the second factor being applied
last. -/
theorem map₂_comp_right {m m' : M} {n n' n'' : N} (f : m ⟶ m') (g : n ⟶ n') (g' : n' ⟶ n'') :
    Γ.map₂ f (g ≫ g') = Γ.map₂ f g ≫ Γ.map₂ (𝟙 m') g' := by
  rw [← map₂_comp, Category.comp_id]

/-- A composite in the second variable is split off from `map₂`, the first factor being applied
first. -/
theorem map₂_comp_right' {m m' : M} {n n' n'' : N} (f : m ⟶ m') (g : n ⟶ n') (g' : n' ⟶ n'') :
    Γ.map₂ f (g ≫ g') = Γ.map₂ (𝟙 m) g ≫ Γ.map₂ f g' := by
  rw [← map₂_comp, Category.id_comp]

/-- The action of a functor of two variables on a pair of isomorphisms. -/
@[simps]
def mapIso₂ {m m' : M} {n n' : N} (f : m ≅ m') (g : n ≅ n') :
    (Γ.functor.obj m).obj n ≅ (Γ.functor.obj m').obj n' where
  hom := Γ.map₂ f.hom g.hom
  inv := Γ.map₂ f.inv g.inv
  hom_inv_id := by rw [← map₂_comp, Iso.hom_inv_id, Iso.hom_inv_id, map₂_id]
  inv_hom_id := by rw [← map₂_comp, Iso.inv_hom_id, Iso.inv_hom_id, map₂_id]

/-- The naturality of the balancing, in terms of the action on pairs of morphisms. -/
@[reassoc]
theorem map₂_balancing {m m' : M} {x x' : X} {n n' : N} (f : m ⟶ m') (g : x ⟶ x')
    (h : n ⟶ n') :
    Γ.map₂ (f ⊙ᵣₘ g) h ≫ (Γ.balancing m' x' n').hom =
      (Γ.balancing m x n).hom ≫ Γ.map₂ f (g ⊙ₗₘ h) := by
  simpa [map₂] using Γ.balancing_naturality f g h

/-- The balancing between objects given up to isomorphism: for `p : m₁ ≅ m ⊙ᵣ x` and
`q : x ⊙ₗ n ≅ n₁`, the isomorphism `Γ (m₁, n) ≅ Γ (m, n₁)` that moves `x` across. -/
def conj {m m₁ : M} {x : X} {n n₁ : N} (p : m₁ ≅ m ⊙ᵣ x) (q : x ⊙ₗ n ≅ n₁) :
    (Γ.functor.obj m₁).obj n ≅ (Γ.functor.obj m).obj n₁ :=
  Γ.mapIso₂ p (Iso.refl n) ≪≫ Γ.balancing m x n ≪≫ Γ.mapIso₂ (Iso.refl m) q

/-- The morphism of the move `Γ.conj p q`: the image of `p`, the balancing, and the image of `q`. -/
theorem conj_hom {m m₁ : M} {x : X} {n n₁ : N} (p : m₁ ≅ m ⊙ᵣ x) (q : x ⊙ₗ n ≅ n₁) :
    (Γ.conj p q).hom =
      Γ.map₂ p.hom (𝟙 n) ≫ (Γ.balancing m x n).hom ≫ Γ.map₂ (𝟙 m) q.hom :=
  rfl

/-- The move between the objects themselves is the balancing. -/
theorem conj_refl (m : M) (x : X) (n : N) :
    Γ.conj (Iso.refl (m ⊙ᵣ x)) (Iso.refl (x ⊙ₗ n)) = Γ.balancing m x n := by
  ext
  simp [conj_hom]

/-- A move followed by a morphism in the second variable is the move to the new object. -/
theorem conj_hom_comp_map₂ {m m₁ : M} {x : X} {n n₁ n₂ : N} (p : m₁ ≅ m ⊙ᵣ x)
    (q : x ⊙ₗ n ≅ n₁) (q' : x ⊙ₗ n ≅ n₂) (g : n₁ ⟶ n₂) (h : q.hom ≫ g = q'.hom) :
    (Γ.conj p q).hom ≫ Γ.map₂ (𝟙 m) g = (Γ.conj p q').hom := by
  rw [conj_hom, conj_hom, Category.assoc, Category.assoc, ← map₂_comp, Category.id_comp, h]

/-- The moves of a balanced functor are natural: a morphism between the data of two moves
gives a commutative square. -/
theorem conj_naturality {m m₁ m' m₁' : M} {x x' : X} {n n₁ n' n₁' : N} (p : m₁ ≅ m ⊙ᵣ x)
    (q : x ⊙ₗ n ≅ n₁) (p' : m₁' ≅ m' ⊙ᵣ x') (q' : x' ⊙ₗ n' ≅ n₁') (φ : m ⟶ m') (χ : x ⟶ x')
    (ψ : n ⟶ n') (φ₁ : m₁ ⟶ m₁') (ψ₁ : n₁ ⟶ n₁') (h₁ : p.hom ≫ (φ ⊙ᵣₘ χ) = φ₁ ≫ p'.hom)
    (h₂ : q.hom ≫ ψ₁ = (χ ⊙ₗₘ ψ) ≫ q'.hom) :
    (Γ.conj p q).hom ≫ Γ.map₂ φ ψ₁ = Γ.map₂ φ₁ ψ ≫ (Γ.conj p' q').hom := by
  calc (Γ.conj p q).hom ≫ Γ.map₂ φ ψ₁
      = Γ.map₂ p.hom (𝟙 n) ≫ (Γ.balancing m x n).hom ≫ Γ.map₂ φ (q.hom ≫ ψ₁) := by
        rw [conj_hom, Category.assoc, Category.assoc, ← map₂_comp, Category.id_comp]
    _ = Γ.map₂ p.hom (𝟙 n) ≫ (Γ.balancing m x n).hom ≫ Γ.map₂ φ (χ ⊙ₗₘ ψ) ≫
          Γ.map₂ (𝟙 m') q'.hom := by
        rw [h₂, map₂_comp_right]
    _ = Γ.map₂ (p.hom ≫ (φ ⊙ᵣₘ χ)) ψ ≫ (Γ.balancing m' x' n').hom ≫
          Γ.map₂ (𝟙 m') q'.hom := by
        rw [← map₂_balancing_assoc, map₂_comp_left_assoc]
    _ = Γ.map₂ φ₁ ψ ≫ (Γ.conj p' q').hom := by
        rw [h₁, conj_hom, ← map₂_comp_assoc, Category.comp_id]

/-- Two successive moves of a balanced functor, of `x'` and then of `x`, compose to the move
of `x'' ≅ x ⊗ x'`, provided the identifications of the objects agree. This is the pentagon
of the balancing. -/
theorem conj_comp {m m₁ m₂ : M} {x x' x'' : X} {n n₁ n₂ : N} (e : x'' ≅ x ⊗ x')
    (p : m₁ ≅ m ⊙ᵣ x) (p' : m₂ ≅ m₁ ⊙ᵣ x') (q' : x' ⊙ₗ n ≅ n₁) (q : x ⊙ₗ n₁ ≅ n₂)
    (p'' : m₂ ≅ m ⊙ᵣ x'') (q'' : x'' ⊙ₗ n ≅ n₂)
    (hp : p''.hom ≫ m ⊴ᵣ e.hom ≫ (αᵣ m x x').hom = p'.hom ≫ p.hom ⊵ᵣ x')
    (hq : q''.hom = e.hom ⊵ₗ n ≫ (αₗ x x' n).hom ≫ x ⊴ₗ q'.hom ≫ q.hom) :
    (Γ.conj p' q').hom ≫ (Γ.conj p q).hom = (Γ.conj p'' q'').hom := by
  have h1 : Γ.map₂ (𝟙 m₁) q'.hom ≫ Γ.map₂ p.hom (𝟙 n₁) =
      Γ.map₂ p.hom (𝟙 (x' ⊙ₗ n)) ≫ Γ.map₂ (𝟙 (m ⊙ᵣ x)) q'.hom := by
    rw [← map₂_comp, ← map₂_comp, Category.id_comp, Category.comp_id, Category.id_comp,
      Category.comp_id]
  have h2 : (Γ.balancing m₁ x' n).hom ≫ Γ.map₂ p.hom (𝟙 (x' ⊙ₗ n)) =
      Γ.map₂ (p.hom ⊵ᵣ x') (𝟙 n) ≫ (Γ.balancing (m ⊙ᵣ x) x' n).hom := by
    have := Γ.map₂_balancing p.hom (𝟙 x') (𝟙 n)
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalRightAction.actionHomRight_id, MonoidalLeftAction.actionHomRight_id,
      MonoidalLeftAction.id_actionHomLeft, Category.comp_id, Category.comp_id] at this
    exact this.symm
  have h3 : Γ.map₂ (𝟙 (m ⊙ᵣ x)) q'.hom ≫ (Γ.balancing m x n₁).hom =
      (Γ.balancing m x (x' ⊙ₗ n)).hom ≫ Γ.map₂ (𝟙 m) (x ⊴ₗ q'.hom) := by
    have := Γ.map₂_balancing (𝟙 m) (𝟙 x) q'.hom
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalRightAction.actionHomRight_id, MonoidalRightAction.id_actionHomLeft,
      MonoidalLeftAction.id_actionHomLeft, Category.comp_id, Category.id_comp] at this
    exact this
  have h4 : Γ.map₂ (m ⊴ᵣ e.hom) (𝟙 n) ≫ (Γ.balancing m (x ⊗ x') n).hom =
      (Γ.balancing m x'' n).hom ≫ Γ.map₂ (𝟙 m) (e.hom ⊵ₗ n) := by
    have := Γ.map₂_balancing (𝟙 m) e.hom (𝟙 n)
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalRightAction.id_actionHomLeft, MonoidalLeftAction.actionHomRight_id,
      Category.id_comp, Category.comp_id] at this
    exact this
  have h5 : Γ.map₂ (αᵣ m x x').hom (𝟙 n) ≫ (Γ.balancing (m ⊙ᵣ x) x' n).hom ≫
      (Γ.balancing m x (x' ⊙ₗ n)).hom =
      (Γ.balancing m (x ⊗ x') n).hom ≫ Γ.map₂ (𝟙 m) (αₗ x x' n).hom := by
    rw [map₂_id_right, map₂_id_left]
    exact Γ.pentagon m x x' n
  calc (Γ.conj p' q').hom ≫ (Γ.conj p q).hom
      = Γ.map₂ p'.hom (𝟙 n) ≫ (Γ.balancing m₁ x' n).hom ≫
          (Γ.map₂ (𝟙 m₁) q'.hom ≫ Γ.map₂ p.hom (𝟙 n₁)) ≫ (Γ.balancing m x n₁).hom ≫
            Γ.map₂ (𝟙 m) q.hom := by
        simp only [conj_hom, Category.assoc]
    _ = Γ.map₂ p'.hom (𝟙 n) ≫ ((Γ.balancing m₁ x' n).hom ≫ Γ.map₂ p.hom (𝟙 (x' ⊙ₗ n))) ≫
          (Γ.map₂ (𝟙 (m ⊙ᵣ x)) q'.hom ≫ (Γ.balancing m x n₁).hom) ≫ Γ.map₂ (𝟙 m) q.hom := by
        rw [h1]
        simp only [Category.assoc]
    _ = Γ.map₂ (p'.hom ≫ p.hom ⊵ᵣ x') (𝟙 n) ≫ (Γ.balancing (m ⊙ᵣ x) x' n).hom ≫
          (Γ.balancing m x (x' ⊙ₗ n)).hom ≫ Γ.map₂ (𝟙 m) (x ⊴ₗ q'.hom ≫ q.hom) := by
        rw [h2, h3, map₂_comp_left, map₂_comp_right' _ (𝟙 m)]
        simp only [Category.assoc]
    _ = Γ.map₂ (p''.hom ≫ m ⊴ᵣ e.hom) (𝟙 n) ≫ (Γ.balancing m (x ⊗ x') n).hom ≫
          Γ.map₂ (𝟙 m) ((αₗ x x' n).hom ≫ x ⊴ₗ q'.hom ≫ q.hom) := by
        rw [← hp, ← Category.assoc p''.hom, map₂_comp_left _ _ (αᵣ m x x').hom,
          map₂_comp_right' _ (𝟙 m) (αₗ x x' n).hom, Category.assoc, reassoc_of% h5]
    _ = (Γ.conj p'' q'').hom := by
        rw [map₂_comp_left, Category.assoc, reassoc_of% h4, ← map₂_comp_right' _ (𝟙 m),
          conj_hom, hq]

/-- The inverse of an isomorphism of functors of two variables with balancings. -/
def Iso.symm {Φ Ψ : BalancedData X M N L} (e : Φ.Iso Ψ) : Ψ.Iso Φ where
  iso m n := (e.iso m n).symm
  naturality_left f n := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
      e.naturality_left]
  naturality_right m _ _ g := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
      e.naturality_right]
  comm m x n := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, e.comm]

/-- The composite of two isomorphisms of functors of two variables with balancings. -/
def Iso.trans {Φ Ψ Ξ : BalancedData X M N L} (e : Φ.Iso Ψ) (e' : Ψ.Iso Ξ) : Φ.Iso Ξ where
  iso m n := e.iso m n ≪≫ e'.iso m n
  naturality_left f n := by
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ← e'.naturality_left,
      ← Category.assoc, e.naturality_left, Category.assoc]
  naturality_right m _ _ g := by
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ← e'.naturality_right,
      ← Category.assoc, e.naturality_right, Category.assoc]
  comm m x n := by
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, ← e'.comm, ← Category.assoc, e.comm,
      Category.assoc]

/-- An isomorphism of functors of two variables with balancings, followed by a functor. -/
def Iso.postcomp {L' : Type u} [Category.{v} L'] {Φ Ψ : BalancedData X M N L} (e : Φ.Iso Ψ)
    (H : L ⥤ L') : (Φ.postcomp H).Iso (Ψ.postcomp H) where
  iso m n := H.mapIso (e.iso m n)
  naturality_left f n := by
    have h := congrArg H.map (e.naturality_left f n)
    rw [H.map_comp, H.map_comp] at h
    exact h
  naturality_right m _ _ g := by
    have h := congrArg H.map (e.naturality_right m g)
    rw [H.map_comp, H.map_comp] at h
    exact h
  comm m x n := by
    have h := congrArg H.map (e.comm m x n)
    rw [H.map_comp, H.map_comp] at h
    exact h

end BalancedData

section Restrict

variable {k : Type w} [Field k]
  {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {W : Type u} [Category.{v} W] [MonoidalCategory W]
  {Y : Type u} [Category.{v} Y] [MonoidalRightAction X Y]
  {Y' : Type u} [Category.{v} Y'] [MonoidalLeftAction X Y']
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {L' : Type u} [Category.{v} L'] [Preadditive L'] [Linear k L']
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

/-- Restriction to generators commutes with composition with a right exact linear functor:
the restriction of `G ∘ B` is the restriction of `B` followed by `G`. -/
noncomputable def BalancedFunctor.restrictDataPostcompIso (B : BalancedFunctor k W M N L)
    (r : RightLinearOver U V) (l : LeftLinearOver U V') (G : L ⥤ L')
    (hG : IsRightExactLinear k G) :
    ((B.postcomp G hG).restrictData r l).Iso ((B.restrictData r l).postcomp G) where
  iso y y' := Iso.refl _
  naturality_left f y' := (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_right y _ _ g := (Category.comp_id _).trans (Category.id_comp _).symm
  comm y x y' := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact ((G.map_comp _ _).trans (congrArg _ (G.map_comp _ _))).symm

end Restrict

end TensorCat
