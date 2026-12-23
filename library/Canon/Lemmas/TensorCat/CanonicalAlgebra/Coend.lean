import Canon.Lemmas.Center.Coend
import Mathlib.CategoryTheory.Products.Basic

/-!
# The object `⨁ᵢ E (X'ᵢ, Xᵢ)` as a coend

Let `B` be a linear monoidal category, `X : ι → B` a finite split semisimple family of objects
(`CenterInduction.IsSplitSemisimple`) with right duals `X' i`, and let `E : B × B ⥤ P` be a
functor of two variables into a linear category that is linear in each variable
(`TensorCat.CanonicalAlgebra.IsBilinear`).

We consider the object `coendObj E X X' = ⨁ᵢ E (X' i, X i)` of `P`. For every object `Z` of `B`
with a right dual `Z'` there is a canonical morphism `iota : E (Z', Z) ⟶ coendObj E X X'`; these
morphisms are dinatural in `Z` (`iota_dinatural`), restrict to the inclusions of the summands on
the members of the family (`iota_family`), and are universal among dinatural families, also
after applying an additive functor (`map_iota_desc`). In other words `coendObj E X X'` is the
coend of `Z ↦ E (Z', Z)`.

For `P = B` and `E (A, Z) = A ⊗ V ⊗ Z` this is the object `⨁ᵢ X' i ⊗ V ⊗ X i` of
`Canon.Lemmas.Center.Coend`, whose proofs are followed here.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe w v₁ v₂ u₁ u₂ w'

namespace TensorCat

namespace CanonicalAlgebra

variable {B : Type u₁} [Category.{v₁} B] {P : Type u₂} [Category.{v₂} P]

section Emap

variable (E : B × B ⥤ P)

/-- The morphism `E (A', Z) ⟶ E (B', W)` induced by `a : A' ⟶ B'` and `b : Z ⟶ W`. -/
def emap {A' B' Z W : B} (a : A' ⟶ B') (b : Z ⟶ W) : E.obj (A', Z) ⟶ E.obj (B', W) :=
  E.map (Prod.mkHom a b)

/-- The morphism induced by two identities is the identity. -/
@[simp]
theorem emap_id (A' Z : B) : emap E (𝟙 A') (𝟙 Z) = 𝟙 _ :=
  E.map_id (A', Z)

/-- The induced morphisms compose: the composite of the morphisms induced by `(a, b)` and by
`(a', b')` is induced by the composites `a ≫ a'` and `b ≫ b'`. -/
@[reassoc (attr := simp)]
theorem emap_comp {A' B' D' Z W T : B} (a : A' ⟶ B') (a' : B' ⟶ D') (b : Z ⟶ W) (b' : W ⟶ T) :
    emap E a b ≫ emap E a' b' = emap E (a ≫ a') (b ≫ b') :=
  (E.map_comp (Prod.mkHom a b) (Prod.mkHom a' b')).symm

variable [Preadditive B] [Preadditive P] (k : Type w) [Semiring k] [Linear k B] [Linear k P]

/-- A functor of two variables `E : B × B ⥤ P` between linear categories is linear in each
variable. -/
structure IsBilinear : Prop where
  /-- `E` is additive in the first variable. -/
  map_add_left : ∀ {A' B' Z W : B} (a a' : A' ⟶ B') (b : Z ⟶ W),
    E.map (Prod.mkHom (a + a') b) = E.map (Prod.mkHom a b) + E.map (Prod.mkHom a' b)
  /-- `E` is additive in the second variable. -/
  map_add_right : ∀ {A' B' Z W : B} (a : A' ⟶ B') (b b' : Z ⟶ W),
    E.map (Prod.mkHom a (b + b')) = E.map (Prod.mkHom a b) + E.map (Prod.mkHom a b')
  /-- `E` is homogeneous in the first variable. -/
  map_smul_left : ∀ {A' B' Z W : B} (c : k) (a : A' ⟶ B') (b : Z ⟶ W),
    E.map (Prod.mkHom (c • a) b) = c • E.map (Prod.mkHom a b)
  /-- `E` is homogeneous in the second variable. -/
  map_smul_right : ∀ {A' B' Z W : B} (c : k) (a : A' ⟶ B') (b : Z ⟶ W),
    E.map (Prod.mkHom a (c • b)) = c • E.map (Prod.mkHom a b)

variable {E k} (hE : IsBilinear E k)
include hE

/-- The induced morphism is additive in its first morphism. -/
theorem emap_add_left {A' B' Z W : B} (a a' : A' ⟶ B') (b : Z ⟶ W) :
    emap E (a + a') b = emap E a b + emap E a' b :=
  hE.map_add_left a a' b

/-- The induced morphism is additive in its second morphism. -/
theorem emap_add_right {A' B' Z W : B} (a : A' ⟶ B') (b b' : Z ⟶ W) :
    emap E a (b + b') = emap E a b + emap E a b' :=
  hE.map_add_right a b b'

/-- The induced morphism commutes with scalar multiplication of its first morphism. -/
theorem emap_smul_left {A' B' Z W : B} (c : k) (a : A' ⟶ B') (b : Z ⟶ W) :
    emap E (c • a) b = c • emap E a b :=
  hE.map_smul_left c a b

/-- The induced morphism commutes with scalar multiplication of its second morphism. -/
theorem emap_smul_right {A' B' Z W : B} (c : k) (a : A' ⟶ B') (b : Z ⟶ W) :
    emap E a (c • b) = c • emap E a b :=
  hE.map_smul_right c a b

/-- The morphism induced by a zero morphism in the first place is zero. -/
theorem emap_zero_left {A' B' Z W : B} (b : Z ⟶ W) : emap E (0 : A' ⟶ B') b = 0 := by
  have h := emap_add_left hE (0 : A' ⟶ B') 0 b
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- The morphism induced by a zero morphism in the second place is zero. -/
theorem emap_zero_right {A' B' Z W : B} (a : A' ⟶ B') : emap E a (0 : Z ⟶ W) = 0 := by
  have h := emap_add_right hE a (0 : Z ⟶ W) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- The induced morphism of a finite sum in the first place is the sum of the induced morphisms. -/
theorem emap_sum_left {A' B' Z W : B} {J : Type*} (s : Finset J) (a : J → (A' ⟶ B'))
    (b : Z ⟶ W) : emap E (∑ j ∈ s, a j) b = ∑ j ∈ s, emap E (a j) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [emap_zero_left hE]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, emap_add_left hE, ih]

/-- The induced morphism of a finite sum in the second place is the sum of the induced morphisms. -/
theorem emap_sum_right {A' B' Z W : B} {J : Type*} (s : Finset J) (a : A' ⟶ B')
    (b : J → (Z ⟶ W)) : emap E a (∑ j ∈ s, b j) = ∑ j ∈ s, emap E a (b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [emap_zero_right hE]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, emap_add_right hE, ih]

end Emap

section Family

variable [MonoidalCategory B] [Preadditive B] [MonoidalPreadditive B] [Preadditive P]
variable {k : Type w} [Semiring k] [Linear k B] [MonoidalLinear k B] [Linear k P]
variable (E : B × B ⥤ P) {ι : Type w'} (X X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]

/-- The `i`-th summand `E (X' i, X i)` of the coend. -/
abbrev summand (i : ι) : P := E.obj (X' i, X i)

variable [HasBiproduct (summand E X X')]

/-- The object `⨁ᵢ E (X' i, X i)`. -/
noncomputable abbrev coendObj : P := ⨁ summand E X X'

/-- The inclusion of the `i`-th summand of `coendObj`. -/
noncomputable abbrev inj (i : ι) : E.obj (X' i, X i) ⟶ coendObj E X X' :=
  biproduct.ι (summand E X X') i

/-- The projection to the `i`-th summand of `coendObj`. -/
noncomputable abbrev prj (i : ι) : coendObj E X X' ⟶ E.obj (X' i, X i) :=
  biproduct.π (summand E X X') i

variable {E X}

/-- The inclusions of the summands are dinatural with respect to morphisms between members of
the family. -/
theorem inj_dinatural (hE : IsBilinear E k) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {i i' : ι} (g : X i ⟶ X i') :
    emap E (rightMate (X i) (X' i) (X i') (X' i') g) (𝟙 (X i)) ≫ inj E X X' i =
      emap E (𝟙 (X' i')) g ≫ inj E X X' i' := by
  by_cases h : i = i'
  · subst h
    obtain ⟨c, rfl⟩ := hs i g
    rw [CenterInduction.rightMate_smul, CenterInduction.rightMate_id, emap_smul_left hE,
      emap_smul_right hE]
  · have : g = 0 := o.eq_zero h g
    subst this
    rw [CenterInduction.rightMate_zero, emap_zero_left hE, emap_zero_right hE, zero_comp,
      zero_comp]

/-- The morphism `E (Z', Z) ⟶ ⨁ᵢ E (X' i, X i)` attached to a decomposition of `Z` and a
right dual `Z'` of `Z`. -/
noncomputable def iotaOf {Z : B} (D : Decomposition X Z) (Z' : B) [ExactPairing Z Z'] :
    E.obj (Z', Z) ⟶ coendObj E X X' :=
  ∑ j, emap E (rightMate (X (D.idx j)) (X' (D.idx j)) Z Z' (D.ι j)) (D.π j) ≫
    inj E X X' (D.idx j)

/-- The morphisms `iotaOf` are dinatural; in particular they do not depend on the
decomposition. -/
theorem iotaOf_dinatural (hE : IsBilinear E k) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {Z W : B}
    (D : Decomposition X Z) (F : Decomposition X W) (Z' W' : B) [ExactPairing Z Z']
    [ExactPairing W W'] (f : Z ⟶ W) :
    emap E (rightMate Z Z' W W' f) (𝟙 Z) ≫ iotaOf (E := E) X' D Z' =
      emap E (𝟙 W') f ≫ iotaOf (E := E) X' F W' := by
  have key : ∀ j l,
      emap E (rightMate (X (D.idx j)) (X' (D.idx j)) W W' (D.ι j ≫ f ≫ F.π l ≫ F.ι l))
        (D.π j) ≫ inj E X X' (D.idx j) =
      emap E (rightMate (X (F.idx l)) (X' (F.idx l)) W W' (F.ι l))
        (D.π j ≫ D.ι j ≫ f ≫ F.π l) ≫ inj E X X' (F.idx l) := by
    intro j l
    have h1 : D.ι j ≫ f ≫ F.π l ≫ F.ι l = (D.ι j ≫ f ≫ F.π l) ≫ F.ι l := by
      simp only [Category.assoc]
    rw [h1, CenterInduction.rightMate_comp (Y' := X' (F.idx l))]
    calc _ = emap E (rightMate (X (F.idx l)) (X' (F.idx l)) W W' (F.ι l)) (D.π j) ≫
          emap E (rightMate (X (D.idx j)) (X' (D.idx j)) (X (F.idx l)) (X' (F.idx l))
            (D.ι j ≫ f ≫ F.π l)) (𝟙 _) ≫ inj E X X' (D.idx j) := by
          rw [emap_comp_assoc, Category.comp_id]
      _ = emap E (rightMate (X (F.idx l)) (X' (F.idx l)) W W' (F.ι l)) (D.π j) ≫
          emap E (𝟙 _) (D.ι j ≫ f ≫ F.π l) ≫ inj E X X' (F.idx l) := by
          rw [inj_dinatural X' hE o hs]
      _ = _ := by
          rw [emap_comp_assoc, Category.comp_id]
  calc emap E (rightMate Z Z' W W' f) (𝟙 Z) ≫ iotaOf (E := E) X' D Z'
      = ∑ j, emap E (rightMate (X (D.idx j)) (X' (D.idx j)) W W' (D.ι j ≫ f)) (D.π j) ≫
          inj E X X' (D.idx j) := by
        rw [iotaOf, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [emap_comp_assoc, Category.id_comp, ← CenterInduction.rightMate_comp]
    _ = ∑ j, ∑ l, emap E (rightMate (X (D.idx j)) (X' (D.idx j)) W W'
          (D.ι j ≫ f ≫ F.π l ≫ F.ι l)) (D.π j) ≫ inj E X X' (D.idx j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Preadditive.sum_comp, ← emap_sum_left hE, ← CenterInduction.rightMate_sum]
        congr 3
        rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, F.total, Category.comp_id]
    _ = ∑ j, ∑ l, emap E (rightMate (X (F.idx l)) (X' (F.idx l)) W W' (F.ι l))
          (D.π j ≫ D.ι j ≫ f ≫ F.π l) ≫ inj E X X' (F.idx l) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => key j l
    _ = ∑ l, ∑ j, emap E (rightMate (X (F.idx l)) (X' (F.idx l)) W W' (F.ι l))
          (D.π j ≫ D.ι j ≫ f ≫ F.π l) ≫ inj E X X' (F.idx l) := Finset.sum_comm
    _ = ∑ l, emap E (rightMate (X (F.idx l)) (X' (F.idx l)) W W' (F.ι l)) (f ≫ F.π l) ≫
          inj E X X' (F.idx l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Preadditive.sum_comp, ← emap_sum_right hE]
        congr 2
        simp only [← Category.assoc]
        rw [← Preadditive.sum_comp, ← Preadditive.sum_comp, D.total, Category.id_comp]
    _ = emap E (𝟙 W') f ≫ iotaOf (E := E) X' F W' := by
        rw [iotaOf, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [emap_comp_assoc, Category.id_comp]

variable (E) in
/-- The canonical morphism `E (Z', Z) ⟶ ⨁ᵢ E (X' i, X i)`, for an object `Z` with a right
dual `Z'`. -/
noncomputable def iota (h : CenterInduction.IsSplitSemisimple k X) (Z Z' : B)
    [ExactPairing Z Z'] : E.obj (Z', Z) ⟶ coendObj E X X' :=
  iotaOf X' (h.decomp Z).some Z'

/-- The canonical morphism can be computed from any decomposition. -/
theorem iota_eq_iotaOf (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)
    {Z : B} (D : Decomposition X Z) (Z' : B) [ExactPairing Z Z'] :
    iota E X' h Z Z' = iotaOf X' D Z' := by
  have := iotaOf_dinatural (E := E) X' hE h.orth h.scalar (h.decomp Z).some D Z' Z' (𝟙 Z)
  rwa [CenterInduction.rightMate_id, emap_id, Category.id_comp, Category.id_comp] at this

/-- The canonical morphisms `iota` are dinatural in the object `Z`. -/
theorem iota_dinatural (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)
    (Z Z' W W' : B) [ExactPairing Z Z'] [ExactPairing W W'] (f : Z ⟶ W) :
    emap E (rightMate Z Z' W W' f) (𝟙 Z) ≫ iota E X' h Z Z' =
      emap E (𝟙 W') f ≫ iota E X' h W W' :=
  iotaOf_dinatural X' hE h.orth h.scalar _ _ Z' W' f

/-- On a member of the family, the canonical morphism is the inclusion of its summand. -/
theorem iota_family (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X) (i : ι) :
    iota E X' h (X i) (X' i) = inj E X X' i := by
  rw [iota_eq_iotaOf X' hE h (CenterInduction.Decomposition.ofMember X i), iotaOf]
  change ∑ _j : Fin 1, emap E (rightMate (X i) (X' i) (X i) (X' i) (𝟙 (X i))) (𝟙 (X i)) ≫
    inj E X X' i = _
  rw [Fin.sum_univ_one, CenterInduction.rightMate_id, emap_id, Category.id_comp]

section Universal

variable [Fintype ι] {Q : Type*} [Category Q] [Preadditive Q] (G : P ⥤ Q) [G.Additive] {T : Q}

variable (E X) in
omit [MonoidalCategory B] [Preadditive B] [MonoidalPreadditive B]
  [∀ i, ExactPairing (X i) (X' i)] in
/-- The identity of `coendObj` is the sum of the projections followed by the inclusions. -/
theorem prj_inj_total : ∑ i, prj E X X' i ≫ inj E X X' i = 𝟙 (coendObj E X X') :=
  IsBilimit.total (biproduct.isBilimit _)

omit [MonoidalCategory B] [Preadditive B] [MonoidalPreadditive B]
  [∀ i, ExactPairing (X i) (X' i)] in
/-- A morphism out of the image of `coendObj` under an additive functor is determined by its
restrictions to the summands. -/
theorem map_coendObj_hom_ext {f g : G.obj (coendObj E X X') ⟶ T}
    (hfg : ∀ i, G.map (inj E X X' i) ≫ f = G.map (inj E X X' i) ≫ g) : f = g := by
  have key : ∀ u : G.obj (coendObj E X X') ⟶ T,
      u = ∑ i, G.map (prj E X X' i) ≫ G.map (inj E X X' i) ≫ u := by
    intro u
    simp only [← Category.assoc, ← G.map_comp]
    rw [← Preadditive.sum_comp, ← G.map_sum, prj_inj_total, G.map_id, Category.id_comp]
  rw [key f, key g]
  exact Finset.sum_congr rfl fun i _ => by rw [hfg]

omit [MonoidalCategory B] [Preadditive B] [MonoidalPreadditive B]
  [∀ i, ExactPairing (X i) (X' i)] in
/-- The morphism out of the image of `coendObj` with prescribed restrictions to the
summands. -/
theorem map_inj_desc (ψ : ∀ i, G.obj (E.obj (X' i, X i)) ⟶ T) (a : ι) :
    G.map (inj E X X' a) ≫ ∑ i, G.map (prj E X X' i) ≫ ψ i = ψ a := by
  classical
  rw [Preadditive.comp_sum, Finset.sum_eq_single a]
  · rw [← Category.assoc, ← G.map_comp, biproduct.ι_π_self, G.map_id, Category.id_comp]
  · intro i _ hi
    rw [← Category.assoc, ← G.map_comp, biproduct.ι_π_ne _ (Ne.symm hi), G.map_zero, zero_comp]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- **Universal property.** Let `φ` be a family of morphisms `G (E (Z', Z)) ⟶ T`, one for each
object `Z` with a right dual `Z'`, that is dinatural in `Z`. Then the morphism
`G (⨁ᵢ E (X' i, X i)) ⟶ T` assembled from its members on the family `X` restricts to `φ` along
every canonical morphism `iota`. -/
theorem map_iota_desc (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)
    (φ : ∀ (Z Z' : B) [ExactPairing Z Z'], G.obj (E.obj (Z', Z)) ⟶ T)
    (hφ : ∀ (Z Z' W W' : B) [ExactPairing Z Z'] [ExactPairing W W'] (f : Z ⟶ W),
      G.map (emap E (rightMate Z Z' W W' f) (𝟙 Z)) ≫ φ Z Z' =
        G.map (emap E (𝟙 W') f) ≫ φ W W')
    (Z Z' : B) [ExactPairing Z Z'] :
    G.map (iota E X' h Z Z') ≫ ∑ i, G.map (prj E X X' i) ≫ φ (X i) (X' i) = φ Z Z' := by
  obtain ⟨D⟩ := h.decomp Z
  rw [iota_eq_iotaOf X' hE h D, iotaOf, G.map_sum, Preadditive.sum_comp]
  have step : ∀ j,
      G.map (emap E (rightMate (X (D.idx j)) (X' (D.idx j)) Z Z' (D.ι j)) (D.π j) ≫
        inj E X X' (D.idx j)) ≫ ∑ i, G.map (prj E X X' i) ≫ φ (X i) (X' i) =
      G.map (emap E (rightMate Z Z' Z Z' (D.π j ≫ D.ι j)) (𝟙 Z)) ≫ φ Z Z' := by
    intro j
    rw [G.map_comp, Category.assoc, map_inj_desc X' G (fun i => φ (X i) (X' i))]
    have h2 : emap E (rightMate (X (D.idx j)) (X' (D.idx j)) Z Z' (D.ι j)) (D.π j) =
        emap E (rightMate (X (D.idx j)) (X' (D.idx j)) Z Z' (D.ι j)) (𝟙 Z) ≫
          emap E (𝟙 _) (D.π j) := by
      rw [emap_comp, Category.comp_id, Category.id_comp]
    rw [h2, G.map_comp, Category.assoc, ← hφ Z Z' (X (D.idx j)) (X' (D.idx j)) (D.π j),
      ← Category.assoc, ← G.map_comp, emap_comp, Category.comp_id,
      ← CenterInduction.rightMate_comp (Y' := X' (D.idx j))]
  rw [Finset.sum_congr rfl fun j _ => step j, ← Preadditive.sum_comp, ← G.map_sum,
    ← emap_sum_left hE, ← CenterInduction.rightMate_sum, D.total, CenterInduction.rightMate_id,
    emap_id, G.map_id, Category.id_comp]

end Universal

end Family

end CanonicalAlgebra

end TensorCat
