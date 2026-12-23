/-
Linear values on glued pieces from their values on the parts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.Bending
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.TreeCommutes

/-!
# Linear values on glued pieces

The space of a composite is the sum over the colours in the middle of the tensor products of the
spaces of its parts, and that of a tensor product is the tensor product, so linear values on
glued vectors may be prescribed by bilinear values on the parts.  For the tree of two pants with
the right pair glued first and for the exchanged pants this gives the values in morphisms out of
the unit, which are determined by them.

## Main results

* `PieceSystem.exists_apply_glue`, `PieceSystem.exists_apply_union`: values on glued vectors and
  on unions.
* `PieceSystem.exists_apply_glue_sym`, `PieceSystem.exists_apply_glue_id_tensor`: after a structure
  symbol and after an identity beside a sentence.
* `exists_rightTreeValues`: **the values of the two pants glued along the right leg**, and
  `rightTreeValues_unique`.
* `exists_exchangedValues`: the values of the exchanged pants.
-/

open CategoryTheory Bicategory MonoidalCategory BordismPresentation
open scoped CategoryTheory.Prod

universe w v v' u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

namespace PieceSystem

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {I : Type u} {k : Type w} [Field k]
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
  (S : PieceSystem.{v} I k G₂) {a b b' c a' : FreeMonoidalCategory G₀}
  {M : Type*} [AddCommGroup M] [Module k M]

/-- Bilinear values on the parts give a linear value on a composite. -/
theorem exists_apply_glue {t : BinarySentence G₁ b c} {s : BinarySentence G₁ a b}
    {X : WordColour I a} {Y : WordColour I c}
    (F : ∀ z, S.space s X z →ₗ[k] S.space t z Y →ₗ[k] M) :
    ∃ L : S.space (t.comp s) X Y →ₗ[k] M, ∀ z v w, L (S.glue t s X z Y v w) = F z v w := by
  classical
  let e := LinearEquiv.ofBijective _ (S.bijective_glue t s X Y)
  refine ⟨DirectSum.toModule k (WordColour I b) M (fun z => TensorProduct.lift (F z)) ∘ₗ
    e.symm.toLinearMap, fun z v w => ?_⟩
  have he : e (DirectSum.lof k _ (fun z => TensorProduct k (S.space s X z) (S.space t z Y)) z
      (v ⊗ₜ w)) = S.glue t s X z Y v w := by
    simp [e]
  rw [← he]
  simp

/-- Bilinear values on the parts give a linear value on a union. -/
theorem exists_apply_union {s : BinarySentence G₁ a b} {t : BinarySentence G₁ a' b'}
    {X : WordColour I a} {Y : WordColour I b} {X' : WordColour I a'} {Y' : WordColour I b'}
    (F : S.space s X Y →ₗ[k] S.space t X' Y' →ₗ[k] M) :
    ∃ L : S.space (s.tensor t) (X, X') (Y, Y') →ₗ[k] M,
      ∀ v w, L (S.union s t X Y X' Y' v w) = F v w := by
  let e := LinearEquiv.ofBijective _ (S.bijective_union s t X Y X' Y')
  refine ⟨TensorProduct.lift F ∘ₗ e.symm.toLinearMap, fun v w => ?_⟩
  have he : e (v ⊗ₜ w) = S.union s t X Y X' Y' v w := TensorProduct.lift.tmul v w
  rw [← he]
  simp

omit [Field k] in
/-- A nonzero vector has a coordinate. -/
theorem exists_functional_eq_one {K : Type*} [DivisionRing K] {N : Type*} [AddCommGroup N]
    [Module K N] {x : N} (hx : x ≠ 0) : ∃ φ : N →ₗ[K] K, φ x = 1 := by
  obtain ⟨φ, hφ⟩ := (LinearMap.toSpanSingleton K N x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (smul_left_injective K hx))
  exact ⟨φ, by simpa using LinearMap.congr_fun hφ 1⟩

/-- Values after a structure symbol. -/
theorem exists_apply_glue_sym (x : BinaryWord₁.Symbol G₀ a b) {t : BinarySentence G₁ b c}
    {X : WordColour I a} {Y : WordColour I c} (hx : S.symVec x X ≠ 0)
    (F : S.space t (symbolPerm x X) Y →ₗ[k] M) :
    ∃ L : S.space (t.comp (.word (.sym x))) X Y →ₗ[k] M,
      ∀ w, L (S.glue t (.word (.sym x)) X (symbolPerm x X) Y (S.symVec x X) w) = F w := by
  classical
  obtain ⟨φ, hφ⟩ := exists_functional_eq_one (K := k) hx
  obtain ⟨L, hL⟩ := S.exists_apply_glue (t := t) (s := .word (.sym x)) (X := X) (Y := Y)
    (Function.update (fun _ => 0) (symbolPerm x X) (φ.smulRight F))
  refine ⟨L, fun w => ?_⟩
  rw [hL, Function.update_self, LinearMap.smulRight_apply, hφ, one_smul]

/-- Values after an identity beside a sentence. -/
theorem exists_apply_glue_id_tensor {g : BinarySentence G₁ b b'}
    {f : BinarySentence G₁ (a.tensor b') c} {X : WordColour I a} {X' : WordColour I b}
    {Y : WordColour I c} (hX : S.symVec (.id a) X ≠ 0)
    (F : ∀ z, S.space g X' z →ₗ[k] S.space f (X, z) Y →ₗ[k] M) :
    ∃ L : S.space (f.comp ((BinarySentence.id a).tensor g)) (X, X') Y →ₗ[k] M,
      ∀ z v w, L (S.glue f ((BinarySentence.id a).tensor g) (X, X') (X, z) Y
        (S.union (BinarySentence.id a) g X X X' z (S.symVec (.id a) X) v) w) = F z v w := by
  classical
  obtain ⟨φ, hφ⟩ := exists_functional_eq_one (K := k) hX
  choose G₀ hG₀ using fun z₂ => S.exists_apply_union (s := BinarySentence.id a) (t := g)
    (X := X) (Y := X) (X' := X') (Y' := z₂) (φ.smulRight (F z₂))
  let G : ∀ z : WordColour I (a.tensor b'),
      S.space ((BinarySentence.id a).tensor g) (X, X') z →ₗ[k] S.space f z Y →ₗ[k] M := fun z =>
    Function.update (β := fun z₁ => S.space ((BinarySentence.id a).tensor g) (X, X') (z₁, z.2) →ₗ[k]
      S.space f (z₁, z.2) Y →ₗ[k] M) (fun _ => 0) X (G₀ z.2) z.1
  obtain ⟨L, hL⟩ := S.exists_apply_glue G
  refine ⟨L, fun z v w => (hL (X, z) _ w).trans ?_⟩
  simp only [G, Function.update_self]
  exact (LinearMap.congr_fun (hG₀ z _ v) w).trans (LinearMap.congr_fun (LinearMap.congr_fun
    ((congrArg (· • F z) hφ).trans (one_smul _ _)) v) w)

end PieceSystem

variable {k : Type w} [Field k] {C : Type u'} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {I : Type u} (z : I → C)
  {S : PieceSystem.{v'} I k CylinderCell.{u}}
  (hS₀ : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (x : BinaryWord₁.Symbol PUnit.{u + 1} a b) (X : WordColour I a), S.symVec x X ≠ 0)
  (Φ : ∀ i j y : I, S.space RibbonGen₁.m (i, j) y →ₗ[k]
    (𝟙_ C ⟶ z y ⊗ ((HasRightDual.rightDual (z i) : C) ⊗ (HasRightDual.rightDual (z j) : C))))

include hS₀ in
/-- **The values of the two pants glued along the right leg**: the value of the upper pants
followed by the bent value of the lower one. -/
theorem exists_rightTreeValues :
    let W : I → C := fun x => (HasRightDual.rightDual (z x) : C)
    ∃ R : ∀ i j l y : I, S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
        RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k]
          (𝟙_ C ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l))),
      ∀ (i j l x y : I) (v : S.space RibbonGen₁.m (j, l) x) (w : S.space RibbonGen₁.m (i, x) y),
        R i j l y (S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
              RibbonGen₁.m)) RibbonGen₁.a ((i, j), l) (i, (j, l)) y
            (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
            (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
              (i, x) y
              (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) x
                (S.symVec (.id RibbonGen₁.A) i) v) w)) =
          Φ i x y w ≫
            z y ◁ (W i ◁ bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v)) := by
  intro W
  have key : ∀ i j l y, ∃ L : S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
        RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k]
          (𝟙_ C ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l))), ∀ x v w,
      L (S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m))
          RibbonGen₁.a ((i, j), l) (i, (j, l)) y
          (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
          (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
            (i, x) y
            (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) x
              (S.symVec (.id RibbonGen₁.A) i) v) w)) =
        Φ i x y w ≫
          z y ◁ (W i ◁ bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v)) := by
    intro i j l y
    obtain ⟨G, hG⟩ := S.exists_apply_glue_id_tensor (g := RibbonGen₁.m) (f := RibbonGen₁.m)
      (X := i) (X' := (j, l)) (Y := y) (hS₀ (.id RibbonGen₁.A) i) fun x =>
        LinearMap.mk₂ k (fun v w => Φ i x y w ≫
            z y ◁ (W i ◁ bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v)))
          (fun v v' w => by simp) (fun c v w => by simp) (fun v w w' => by simp)
          (fun c v w => by simp)
    obtain ⟨L, hL⟩ := S.exists_apply_glue_sym
      (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A)
      (t := RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m))
      (X := ((i, j), l)) (Y := y) (hS₀ _ _) G
    exact ⟨L, fun x v w => (hL _).trans (hG x v w)⟩
  choose R hR using key
  exact ⟨R, fun i j l x y v w => hR i j l y x v w⟩

/-- The values of two pants glued along the right leg are determined by their values on glued
vectors. -/
theorem rightTreeValues_unique (hS : S.IsSpanned) {i j l y : I} {N : Type*} [AddCommGroup N]
    [Module k N]
    {L L' : S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
        RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k] N}
    (h : ∀ (x : I) (v : S.space RibbonGen₁.m (j, l) x) (w : S.space RibbonGen₁.m (i, x) y),
      L (S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m))
          RibbonGen₁.a ((i, j), l) (i, (j, l)) y
          (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
          (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
            (i, x) y
            (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) x
              (S.symVec (.id RibbonGen₁.A) i) v) w)) =
        L' (S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m))
          RibbonGen₁.a ((i, j), l) (i, (j, l)) y
          (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
          (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
            (i, x) y
            (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) x
              (S.symVec (.id RibbonGen₁.A) i) v) w))) : L = L' := by
  refine hS.ext_glue_sym _ fun w => ?_
  exact LinearMap.congr_fun (hS.ext_glue_id_tensor
    (L := L ∘ₗ S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m))
      RibbonGen₁.a ((i, j), l) (i, (j, l)) y
      (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l)))
    (L' := L' ∘ₗ S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m))
      RibbonGen₁.a ((i, j), l) (i, (j, l)) y
      (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))) h) w

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hS₀ in
/-- The values of the exchanged pants: those of the pants with the legs exchanged. -/
theorem exists_exchangedValues :
    ∃ R' : ∀ i j y : I, S.space (RibbonGen₁.m.comp RibbonGen₁.σ) (i, j) y →ₗ[k]
        (𝟙_ C ⟶ z y ⊗ ((HasRightDual.rightDual (z j) : C) ⊗
          (HasRightDual.rightDual (z i) : C))),
      ∀ (i j y : I) (v : S.space RibbonGen₁.m (j, i) y),
        R' i j y (S.glue RibbonGen₁.m RibbonGen₁.σ (i, j) (j, i) y
          (S.symVec (.braid RibbonGen₁.A RibbonGen₁.A) (i, j)) v) = Φ j i y v := by
  choose R' hR' using fun i j y => S.exists_apply_glue_sym
    (.braid RibbonGen₁.A RibbonGen₁.A) (t := RibbonGen₁.m) (X := (i, j)) (Y := y)
    (hS₀ _ _) (Φ j i y)
  exact ⟨R', hR'⟩

end ShortProofs.TuraevViroExtended.Pieces

end
