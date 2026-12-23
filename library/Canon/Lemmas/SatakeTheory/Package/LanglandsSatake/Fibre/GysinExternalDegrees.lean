import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GysinDegrees

/-!
# The degrees of the Gysin family of a product

When a family `γ` has degree `-m` on the part numbered `m`, so has the family `γ ⊠ 1` of the
product with a second factor, compared with the direct image by a map natural in both factors, for
bifunctors carrying products of parts into parts, as external products do.

## Main results

* `LanglandsSatake.HasDegree.external`
* `LanglandsSatake.hasDegree_gradedPost_external`
-/

noncomputable section

universe w w₁ w₂ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Parts

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w₁} C] {q : ℤ → ℕ → (𝟭 C ⟶ 𝟭 C)}
  {e : ℤ} {A M : C}

/-- Sums of families of one degree are of this degree. -/
theorem HasDegree.sum {ι : Type*} {s : Finset ι} {x : ι → ∀ n, Ext A M n}
    (h : ∀ i ∈ s, HasDegree q e (x i)) : HasDegree q e (∑ i ∈ s, x i) :=
  (map_sum (AddMonoidHom.mk' (degreeComponent q e (A := A) (M := M)) fun x y =>
    funext fun n => Ext.add_comp (x n) (y n) _ (add_zero n)) x s).trans (Finset.sum_congr rfl h)

/-- The zero family is of every degree. -/
theorem HasDegree.zero : HasDegree q e (0 : ∀ n, Ext A M n) :=
  funext fun n => by simp [degreeComponent]

/-- The projection to the part numbered `m` as a family has degree `-m`. -/
theorem hasDegree_gradedOf (hq : IsDegreeParts q) (M : C) (m : ℕ) :
    HasDegree q (-(m : ℤ)) (gradedOf ((q (-(m : ℤ)) 0).app M)) := by
  funext n
  match n with
  | 0 =>
    have h : (q (-(m : ℤ)) 0).app M ≫ (q (-(m : ℤ)) 0).app M = (q (-(m : ℤ)) 0).app M :=
      (NatTrans.comp_app _ _ _).symm.trans (congrArg (fun θ : 𝟭 C ⟶ 𝟭 C => θ.app M)
        ((hq (-(m : ℤ)) (-(m : ℤ)) 0 0).1 rfl))
    change (Ext.mk₀ ((q (-(m : ℤ)) 0).app M)).comp (Ext.mk₀ ((q (-(m : ℤ)) 0).app M))
      (add_zero 0) = Ext.mk₀ ((q (-(m : ℤ)) 0).app M)
    rw [Ext.mk₀_comp_mk₀, h]
  | n + 1 => exact Ext.zero_comp _ _ _ _ _

end Parts

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasExt.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasExt.{w₂} C₂] [EnoughInjectives C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w} D]

section Product

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] {D : Type u₃}
  [Category.{v₃} D] (B : C₁ ⥤ C₂ ⥤ D)

/-- Products of the parts lie in the parts of the product. -/
def IsProductParts (q₁ : ℤ → ℕ → (𝟭 C₁ ⟶ 𝟭 C₁)) (q₂ : ℤ → ℕ → (𝟭 C₂ ⟶ 𝟭 C₂))
    (q : ℤ → ℕ → (𝟭 D ⟶ 𝟭 D)) : Prop :=
  ∀ (e e' : ℤ) (i j : ℕ) (M : C₁) (N : C₂) (f : M ⟶ M) (g : N ⟶ N), f = (q₁ e i).app M →
    g = (q₂ e' j).app N →
      ((B.map f).app N ≫ (B.obj M).map g) ≫ (q (e + e') (i + j)).app ((B.obj M).obj N) =
        (B.map f).app N ≫ (B.obj M).map g

variable {B}

/-- A product of projections absorbs what the projections of the product absorb. -/
theorem comp_comp_app_eq {M : C₁} {N : C₂} {p : 𝟭 C₁ ⟶ 𝟭 C₁} {p' : 𝟭 C₂ ⟶ 𝟭 C₂}
    {θ₁ θ₂ θ : 𝟭 D ⟶ 𝟭 D} (h₁ : (B.map (p.app M)).app N = θ₁.app ((B.obj M).obj N))
    (h₂ : (B.obj M).map (p'.app N) = θ₂.app ((B.obj M).obj N)) (h : (θ₁ ≫ θ₂) ≫ θ = θ₁ ≫ θ₂)
    {f : M ⟶ M} {g : N ⟶ N} (hf : f = p.app M) (hg : g = p'.app N) :
    ((B.map f).app N ≫ (B.obj M).map g) ≫ θ.app ((B.obj M).obj N) =
      (B.map f).app N ≫ (B.obj M).map g := by
  subst hf hg
  refine (congrArg (· ≫ θ.app ((B.obj M).obj N)) (congrArg₂ (· ≫ ·) h₁ h₂)).trans
    (Eq.trans ?_ (congrArg₂ (· ≫ ·) h₁ h₂).symm)
  exact congrArg (fun θ => NatTrans.app θ ((B.obj M).obj N)) h

end Product

variable {B : C₁ ⥤ C₂ ⥤ D}
  [∀ X, (B.obj X).Additive] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  {q₁ : ℤ → ℕ → (𝟭 C₁ ⟶ 𝟭 C₁)} {q₂ : ℤ → ℕ → (𝟭 C₂ ⟶ 𝟭 C₂)} {q : ℤ → ℕ → (𝟭 D ⟶ 𝟭 D)}

/-- A product of classes fixed by endomorphisms is fixed by each endomorphism that the product of
these absorbs. -/
private theorem comp_comp_eq_self {X M : C₁} {N N' : C₂} {i j n : ℕ} {x : Ext X M i}
    {y : Ext N N' j} {f : M ⟶ M} (hx : x.comp (Ext.mk₀ f) (add_zero i) = x) {g : N' ⟶ N'}
    (hy : y.comp (Ext.mk₀ g) (add_zero j) = y) {p : (B.obj M).obj N' ⟶ (B.obj M).obj N'}
    (hp : ((B.map f).app N' ≫ (B.obj M).map g) ≫ p = (B.map f).app N' ≫ (B.obj M).map g)
    (hn : i + j = n) :
    ((x.mapExactFunctor (B.flip.obj N)).comp (y.mapExactFunctor (B.obj M)) hn).comp (Ext.mk₀ p)
        (add_zero n) = (x.mapExactFunctor (B.flip.obj N)).comp (y.mapExactFunctor (B.obj M))
            hn := by
  have hx' : (x.mapExactFunctor (B.flip.obj N)).comp (Ext.mk₀ ((B.map f).app N)) (add_zero i) =
      x.mapExactFunctor (B.flip.obj N) := by
    conv_rhs => rw [← hx, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    rfl
  have hy' : (y.mapExactFunctor (B.obj M)).comp (Ext.mk₀ ((B.obj M).map g)) (add_zero j) =
      y.mapExactFunctor (B.obj M) := by
    conv_rhs => rw [← hy, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  have hf := ExtExternal.mapExactFunctor_naturality (B.map f) y
  generalize x.mapExactFunctor (B.flip.obj N) = x' at hx' ⊢
  generalize y.mapExactFunctor (B.obj M) = y' at hy' hf ⊢
  have h₁ : (x'.comp y' hn).comp (Ext.mk₀ ((B.map f).app N')) (add_zero n) = x'.comp y' hn := by
    rw [Ext.comp_assoc_of_third_deg_zero, hf]
    conv_rhs => rw [← hx']
    rw [Ext.comp_assoc_of_second_deg_zero]
  have h₂ : (x'.comp y' hn).comp (Ext.mk₀ ((B.obj M).map g)) (add_zero n) = x'.comp y' hn := by
    rw [Ext.comp_assoc_of_third_deg_zero, hy']
  have h₃ : (x'.comp y' hn).comp (Ext.mk₀ ((B.map f).app N' ≫ (B.obj M).map g)) (add_zero n) =
      x'.comp y' hn := by
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, h₁, h₂]
  rw [← h₃, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hp]

/-- **External products add degrees.** -/
theorem HasDegree.external (hB : IsProductParts B q₁ q₂ q) {X M : C₁} {N N' : C₂} {e e' : ℤ}
    {x : ∀ n, Ext X M n} (hx : HasDegree q₁ e x) {y : ∀ n, Ext N N' n} (hy : HasDegree q₂ e' y) :
    HasDegree q (e + e') (gradedComp (gradedMap (B.flip.obj N) x) (gradedMap (B.obj M) y)) := by
  funext n
  rw [degreeComponent, gradedComp_eq, finset_sum_comp]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
  simp only [compIn, dif_pos, gradedMap]
  exact comp_comp_eq_self (congrFun hx i) (congrFun hy j) (hB e e' i j M N' _ _ rfl rfl) rfl

section Comparison

variable {C₁₀ : Type u₄} [Category.{v₄} C₁₀] [Abelian C₁₀] {D₀ : Type*} [Category D₀]
  [Abelian D₀] {F : C₁₀ ⥤ C₁} {F' : D₀ ⥤ D} {B₀ : C₁₀ ⥤ C₂ ⥤ D₀} {X : C₁} {O₀ : C₁₀} {N : C₂}
  {ε : (B.obj (F.obj O₀)).obj N ⟶ F'.obj ((B₀.obj O₀).obj N)}
  (hε₁ : ∀ g : O₀ ⟶ O₀, (B.map (F.map g)).app N ≫ ε = ε ≫ F'.map ((B₀.map g).app N))
  (hε₂ : ∀ g : N ⟶ N, (B.obj (F.obj O₀)).map g ≫ ε = ε ≫ F'.map ((B₀.obj O₀).map g))
  {γ : ∀ c, Ext X (F.obj O₀) c}

omit [EnoughInjectives C₂] [Abelian C₁₀] [Abelian D₀] in
include hε₁ hε₂ in
/-- The family of a product after a product of maps is the product of the family after them. -/
theorem gradedPost_external_map_eq (g : O₀ ⟶ O₀) (g' : N ⟶ N) :
    gradedPost (gradedPost (gradedMap (B.flip.obj N) γ) ε)
        (F'.map ((B₀.map g).app N ≫ (B₀.obj O₀).map g')) =
      gradedPost (gradedComp (gradedMap (B.flip.obj N) (gradedPost γ (F.map g)))
        (gradedMap (B.obj (F.obj O₀)) (gradedOf g'))) ε := by
  simp only [gradedMap_gradedOf, gradedComp_gradedOf, gradedMap_gradedPost, gradedPost_gradedPost,
    Functor.map_comp]
  refine congrArg (gradedPost _) ?_
  dsimp
  simp only [Category.assoc]
  rw [hε₂, reassoc_of% (hε₁ g)]

variable [F'.Additive] [∀ X, (B₀.obj X).Additive] [∀ Y, (B₀.flip.obj Y).Additive]
  {q₀ : ℤ → ℕ → (𝟭 C₁₀ ⟶ 𝟭 C₁₀)} {r : ℤ → ℕ → (𝟭 D₀ ⟶ 𝟭 D₀)}

include hε₁ hε₂ in
/-- **The family of a product has degree `-m` on its part numbered `m`.** -/
theorem hasDegree_gradedPost_external (hB : IsProductParts B q₁ q₂ q)
    (hB₀ : IsProductParts B₀ q₀ q₂ r) (hq₂ : IsDegreeParts q₂) (hr : IsDegreeParts r)
    (hS : HasFiniteParts q₀ O₀) (hS₂ : HasFiniteParts q₂ N)
    {P : ℕ → (O₀ ⟶ O₀)} (hP : ∀ m : ℕ, (q₀ (-(m : ℤ)) 0).app O₀ = P m)
    (hγ : ∀ m : ℕ, HasDegree q₁ (-(m : ℤ)) (gradedPost γ (F.map (P m)))) (m : ℕ) :
    HasDegree q (-(m : ℤ)) (gradedPost (gradedPost (gradedMap (B.flip.obj N) γ) ε)
      (F'.map ((r (-(m : ℤ)) 0).app ((B₀.obj O₀).obj N)))) := by
  obtain ⟨S, hS⟩ := hS
  obtain ⟨S', hS'⟩ := hS₂
  simp only [hP] at hS
  let P' : ℕ → (N ⟶ N) := fun m => (q₂ (-(m : ℤ)) 0).app N
  let Q : ℕ × ℕ → ((B₀.obj O₀).obj N ⟶ (B₀.obj O₀).obj N) := fun a =>
    (B₀.map (P a.1)).app N ≫ (B₀.obj O₀).map (P' a.2)
  have hQ : ∑ a ∈ S ×ˢ S', Q a = 𝟙 _ := by
    rw [Finset.sum_product]
    simp only [Q, ← Preadditive.comp_sum, ← Functor.map_sum]
    rw [show ∑ m' ∈ S', P' m' = 𝟙 N from hS', CategoryTheory.Functor.map_id]
    simp only [Category.comp_id]
    change ∑ m ∈ S, (B₀.flip.obj N).map (P m) = _
    rw [← Functor.map_sum, hS, CategoryTheory.Functor.map_id]
    rfl
  have hQr : ∀ a : ℕ × ℕ, Q a ≫ (r (-(a.1 : ℤ) + -(a.2 : ℤ)) 0).app _ = Q a := fun a =>
    hB₀ (-(a.1 : ℤ)) (-(a.2 : ℤ)) 0 0 O₀ N _ _ (hP a.1).symm rfl
  let L : ((B₀.obj O₀).obj N ⟶ (B₀.obj O₀).obj N) →+
      ∀ n, Ext ((B.obj X).obj N) (F'.obj ((B₀.obj O₀).obj N)) n :=
    AddMonoidHom.mk' (fun g => gradedPost (gradedPost (gradedMap (B.flip.obj N) γ) ε) (F'.map g))
      fun g g' => funext fun n => by
        simp [gradedPost, Functor.map_add, Ext.mk₀_add, Ext.comp_add]
  let R := (r (-(m : ℤ)) 0).app ((B₀.obj O₀).obj N)
  change HasDegree q (-(m : ℤ)) (L R)
  have hR : R = ∑ a ∈ S ×ˢ S', Q a ≫ R := by
    rw [← Preadditive.sum_comp, hQ]
    exact (Category.id_comp R).symm
  rw [hR, map_sum]
  refine HasDegree.sum fun a _ => ?_
  by_cases ha : a.1 + a.2 = m
  · have hm : -(a.1 : ℤ) + -(a.2 : ℤ) = -(m : ℤ) := by omega
    have h := hQr a
    rw [hm] at h
    rw [h, ← hm]
    exact (congrArg (HasDegree q _) (gradedPost_external_map_eq hε₁ hε₂ (P a.1) (P' a.2))).mpr
      (((hγ a.1).external hB (hasDegree_gradedOf hq₂ N a.2)).gradedPost ε)
  · have hz : (r (-(a.1 : ℤ) + -(a.2 : ℤ)) 0).app ((B₀.obj O₀).obj N) ≫ R = 0 :=
      (NatTrans.comp_app _ _ _).symm.trans
        (congrArg (fun θ : 𝟭 D₀ ⟶ 𝟭 D₀ => θ.app ((B₀.obj O₀).obj N))
          ((hr (-(a.1 : ℤ) + -(a.2 : ℤ)) (-(m : ℤ)) 0 0).2 (by omega)))
    have h : Q a ≫ R = 0 := by
      rw [← hQr a, Category.assoc]
      exact (congrArg (Q a ≫ ·) hz).trans comp_zero
    rw [h, map_zero]
    exact HasDegree.zero

end Comparison

end SatakePackage.LanglandsSatake

end
