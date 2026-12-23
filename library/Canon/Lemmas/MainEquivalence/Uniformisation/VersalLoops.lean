import Canon.Lemmas.MainEquivalence.Levels.VersalGlueings

/-!
# Versal families over an affine scheme, changed by loops

Let a family of bundles with sections on the disc over `Spec C` be versal, and let loops over an
algebra `B` carry the changes of sections that versality allows to changes on the disc.  Then the
bundles that the loops make of the family over its product with `Spec B` are versal, relative to the
product of `Spec B` and `Spec C`.

## Main results

* `SatakeTheory.MainEquivalence.hasRelativeLifting_of_isVersal`: the bundles changed by the loops.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands LanglandsStatement Opposite
open DerivedGeometry.ClassicalPrestack (HasRelativeLifting)
open scoped MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- Thickenings of algebras under a given one. -/
abbrev thickenings (C : CommAlgCat.{u} k) : MorphismProperty (Under C) :=
  (squareZeroThickenings k).inverseImage (Under.forget C)

variable {X : Over (Spec (CommRingCat.of k))} {C : CommAlgCat.{u} k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {D : DiscFamily (Under.forget C) X}
  {K : ∀ A : Under C, Set (D.disc.obj (op A) ⟶ hopfGroup k H)} {P : OffPoint (hopfGroup k H) D}
  (hP : P.IsVersal (thickenings C) K)
  {A : Under C} {S : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A.right))}
  {r : D.disc.obj (op A) ⟶ S.tot} {hr : r ≫ S.proj = D.discMap.app (op A)}
  {δ : D.meet.obj (op A) ⟶ hopfGroup k H}
  (e : P ⟶ (OffPoint.ofTorsor (C := D) (A := A) S r hr).move δ)
  {B : CommAlgCat.{u} k} {β : B ⟶ A.right}
  (hβ : (Algebra.TensorProduct.productMap β.hom e.map.right.hom).toRingHom.FormallySmooth)
  (hs : ∀ ⦃T T₀ : Under C⦄ (f : T ⟶ T₀), thickenings C f →
    ∀ (N : SchemeTorsor (hopfGroup k H) (D.disc.obj (op T))) (s₀ : D.disc.obj (op T₀) ⟶ N.tot),
      s₀ ≫ N.proj = D.disc.map f.op → ∃ s : D.disc.obj (op T) ⟶ N.tot, s ≫ N.proj = 𝟙 _ ∧
        D.disc.map f.op ≫ s = s₀)
  (c : ∀ T : Under C, (B ⟶ T.right) → (D.meet.obj (op T) ⟶ hopfGroup k H)) (hc : c A β = δ)
  (hcn : ∀ ⦃T T' : Under C⦄ (f : T ⟶ T') (b : B ⟶ T.right),
    D.meet.map f.op ≫ c T b = c T' (b ≫ f.right))
  (hK : ∀ (T : Under C) (b : B ⟶ T.right), ∀ h ∈ K T, ∃ h' : D.disc.obj (op T) ⟶ hopfGroup k H,
    D.toDisc.app (op T) ≫ h' = c T b * (D.toDisc.app (op T) ≫ h) * (c T b)⁻¹)

include hP hβ hs hc hcn hK in
/-- **Versal families changed by loops**, relative to the parameters of the loops and to `C`. -/
theorem hasRelativeLifting_of_isVersal :
    HasRelativeLifting (W := bunStack X (hopfGroup k H)) (w := ⟨A.right, S⟩)
      (B := .of k (B ⊗[k] C))
      (CommAlgCat.ofHom (Algebra.TensorProduct.productMap β.hom A.hom.hom)) := by
  intro (t : BunPoint X (hopfGroup k H)) (t₀ : BunPoint X (hopfGroup k H)) (p : t ⟶ t₀) hp hz
    (f : (⟨A.right, S⟩ : BunPoint X (hopfGroup k H)) ⟶ t₀) (b : .of k (B ⊗[k] C) ⟶ t.algebra)
    (hb : b ≫ p.map = _ ≫ f.map)
  let b₁ : B ⟶ t.algebra := CommAlgCat.ofHom (b.hom.comp Algebra.TensorProduct.includeLeft)
  let c₁ : C ⟶ t.algebra := CommAlgCat.ofHom (b.hom.comp Algebra.TensorProduct.includeRight)
  have hb' (x : B) (y : C) : p.map.hom (b.hom (x ⊗ₜ y)) = f.map.hom (β.hom x * A.hom.hom y) :=
    congrArg (fun g : CommAlgCat.of k (B ⊗[k] C) ⟶ t₀.algebra => g.hom (x ⊗ₜ y)) hb
  have hb₁ : b₁ ≫ p.map = β ≫ f.map := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    (hb' x 1).trans (by rw [map_one, mul_one]; rfl))
  have hc₁ : c₁ ≫ p.map = A.hom ≫ f.map := CommAlgCat.hom_ext (AlgHom.ext fun y =>
    (hb' 1 y).trans (by rw [map_one, one_mul]; rfl))
  let p' : Under.mk c₁ ⟶ Under.mk (A.hom ≫ f.map) := Under.homMk p.map hc₁
  let f' : A ⟶ Under.mk (A.hom ≫ f.map) := Under.homMk f.map rfl
  let G : Glueing (OffPoint.ofTorsor (C := D) (A := A) S r hr) :=
    ⟨S, .ofPullback _ _, r, hr, OffPoint.framePoint_fst (C := D) (A := A) S r hr⟩
  have hp' : thickenings C p' := ⟨hp, hz⟩
  have hg : D.meet.map p'.op ≫ c (Under.mk c₁) b₁ = D.meet.map f'.op ≫ δ := by
    rw [hcn, ← hc, hcn]
    exact congrArg (c _) hb₁
  obtain ⟨z, hz', h⟩ := Glueing.exists_lift_of_isVersal (Φ := Under.forget C) (C := D)
    (R := .ofTorsor S r hr) G (A₀ := Under.mk (A.hom ≫ f.map)) f' (N₀ := t₀.torsor) f.torsor hP
    (δ := δ) e (A := Under.mk c₁) p' hp' (hs p' hp') (N := t.torsor) p.torsor
    (c (Under.mk c₁) b₁) hg (hK (Under.mk c₁) b₁)
  have hz'' : z.right ≫ p.map = e.map.right ≫ f.map := congrArg (fun g => g.right) hz'
  obtain ⟨w, hw, hw', hwp⟩ := exists_lift_of_productMap hβ ⟨hp, hz⟩ hb₁ hz''
  have hAw : A.hom ≫ w = c₁ := by
    have h₁ : P.algebra.hom ≫ e.map.right = A.hom := Under.w e.map
    have h₂ : P.algebra.hom ≫ z.right = c₁ := Under.w z
    rw [← h₁, Category.assoc, hw', h₂]
  let w' : A ⟶ Under.mk c₁ := Under.homMk w hAw
  obtain ⟨q, hq⟩ := h w' (Under.UnderMorphism.ext hw') (Under.UnderMorphism.ext hwp) (by
    rw [← hc, hcn]
    exact congrArg (c _) hw)
  refine ⟨⟨w, q⟩, BunPoint.Hom.ext hwp hq, CommAlgCat.hom_ext (Algebra.TensorProduct.ext' ?_)⟩
  intro x y
  have hx : w.hom (β.hom x) = b.hom (x ⊗ₜ 1) := congrArg (fun g : B ⟶ t.algebra => g.hom x) hw
  have hy : w.hom (A.hom.hom y) = b.hom (1 ⊗ₜ y) := congrArg (fun g : C ⟶ t.algebra => g.hom y) hAw
  change w.hom (β.hom x * A.hom.hom y) = b.hom (x ⊗ₜ y)
  rw [map_mul, hx, hy]
  refine (map_mul b.hom (x ⊗ₜ 1) (1 ⊗ₜ y)).symm.trans (congrArg b.hom ?_)
  exact (Algebra.TensorProduct.tmul_mul_tmul ..).trans (by rw [mul_one, one_mul])

end SatakeTheory.MainEquivalence

end
