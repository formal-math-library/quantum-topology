import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.Parabolic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ProjectiveBundle

/-!
# The classes on a quotient by the subgroup of a line and a complement

Let the group of a quotient stack map onto the invertible matrices of size `r`. Replace it by the
elements that preserve the line of a basis vector and the span of the other basis vectors. Then the
powers of the Chern class of the line, with exponents less than `r`, are a basis of the classes.

## Main results

* `WebsterWilliamson.QuotientStack.isExtBasis_comp`: a basis stays a basis under maps that do not
  change the classes.
* `WebsterWilliamson.QuotientStack.VectorBundle.IsSplitting.isExtBasis`: the powers are a basis, if
  they are one on the stack of the lines.
-/

universe w

open CategoryTheory Limits Abelian StatementNotions.EtaleCohomology

noncomputable section

/-- The product of a class with a multiple of the identity. -/
theorem StatementNotions.EtaleCohomology.mk₀_map_zsmul_comp {A B : Type*} [Category* A] [Abelian A]
    [Category* B] [Abelian B] [HasExt.{w} B] (V : A ⥤ B) [V.Additive] {X : A} {Y : B} {n : ℕ}
    (m : ℤ) (x : Ext (V.obj X) Y n) :
    (Ext.mk₀ (V.map (m • 𝟙 X))).comp x (zero_add n) = m • x := by
  let φ : (X ⟶ X) →+ Ext (V.obj X) Y n :=
    { toFun f := (Ext.mk₀ (V.map f)).comp x (zero_add n)
      map_zero' := by simp
      map_add' f g := by rw [V.map_add, Ext.mk₀_add, Ext.add_comp] }
  exact (map_zsmul φ m (𝟙 X)).trans (congrArg (m • ·) (by simp [φ]))

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

namespace ChernClasses

variable [IsAlgClosed F] {S T : QuotientStack k} (χ : Character S)

/-- The Chern class of the inverse of a character. -/
theorem chern_inv {b b' : ℤ} (h : b + 1 = b') : c.chern χ⁻¹ h = -c.chern χ h :=
  (AddMonoidHom.mk' (fun χ : Additive (Character S) ↦ c.chern χ.toMul h) fun χ χ' ↦
    c.chern_mul χ.toMul χ'.toMul h).map_neg (.ofMul χ)

theorem pow_inv {i : ℕ} {b b' : ℤ} (h : b + i = b') :
    c.pow χ⁻¹ i h = (-1 : ℤ) ^ i • c.pow χ i h := by
  induction i generalizing b with
  | zero => exact (one_smul ..).symm
  | succ i ih =>
    rw [pow, pow, chern_inv, ih, Ext.neg_comp, pow_succ', neg_one_mul, neg_smul]
    exact congrArg Neg.neg (map_zsmul ((c.chern χ rfl).precomp _ (by omega)) _ _)

variable {ρ : Map S T} (hρ : ρ.IsSmooth)

theorem inverseImagePow_inv (b : ℤ) (i : ℕ) : c.inverseImagePow χ⁻¹ hρ b i =
    (Ext.mk₀ ((inverseImage hρ ℤ_[ℓ]).map ((-1 : ℤ) ^ i • 𝟙 (constantSheaf F ℓ ∅ (b - i))))).comp
      (c.inverseImagePow χ hρ b i) (zero_add _) := by
  rw [mk₀_map_zsmul_comp]
  refine (congrArg (Ext.comp _ · (zero_add _)) (c.pow_inv χ _)).trans ?_
  exact map_zsmul ((Ext.mk₀ (constantIso F hρ ℓ (b - i)).hom).precomp _ (zero_add _)) _ _

end ChernClasses

section Comp

variable {S T U : QuotientStack k} {ρ : Map S T} (hρ : ρ.IsSmooth) {θ : Map U S} (hθ : θ.IsSmooth)
  {π : Map U T} (hπ : π.IsSmooth) (h : ρ.comp θ = π)
  {X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])} {b : ℤ} {n a : ℕ} {χ : Character S}

include h in
/-- If a map does not change the classes, then a basis of the powers of a Chern class stays a basis
for the composite with this map. -/
theorem isExtBasis_comp (hθ' : Function.Bijective ((inverseImage hθ ℤ_[ℓ]).mapExtAddHom
      ((inverseImage hρ ℤ_[ℓ]).obj X) (constantSheaf F ℓ ∅ b) n))
    (hb : IsExtBasis (inverseImage hρ ℤ_[ℓ]) (fun i : Fin a ↦ c.inverseImagePow χ hρ b i) X n) :
    IsExtBasis (inverseImage hπ ℤ_[ℓ])
      (fun i : Fin a ↦ c.inverseImagePow (χ.pullback θ) hπ b i) X n := by
  intro w
  obtain ⟨r, hr, hr', hp⟩ := exists_map_extTerm @hρ @hθ @hπ h X b n c
  have hi : Function.Injective r := (injective_iff_map_eq_zero r).2 fun x hx ↦
    (map_eq_zero_iff _ hθ'.1).1 ((hr' x).1 hx)
  obtain ⟨z, rfl⟩ := hr.2 hθ'.2 w
  refine (existsUnique_congr fun y ↦ ?_).1 (hb z)
  rw [← hi.eq_iff, map_sum]
  exact Eq.congr_left (Finset.sum_congr rfl fun i _ ↦ hp _ i (y i))

end Comp

namespace VectorBundle.IsSplitting

variable {S S' : QuotientStack k} {ι : Type} [Fintype ι] [DecidableEq ι] {V : VectorBundle S ι}
  {p : ι} {φ : Map S' S} {χ : Character S'} (h : V.IsSplitting p φ χ)
  (hV : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Surjective (V.value A))

include h hV

omit [Fintype k] in
theorem isSmooth : φ.IsSmooth :=
  V.isSmooth_projection.comp (h.isLocalEquivalence_toLines hV).isSmooth

variable [IsAlgClosed F] {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {b : ℤ} {n : ℕ}

/-- If the powers of the Chern class of the tautological character are a basis of the classes on the
stack of the lines, then those of the character of the basis vector are a basis. -/
theorem isExtBasis (hφ : φ.IsSmooth) (hb : IsExtBasis (inverseImage V.isSmooth_projection ℤ_[ℓ])
      (fun i : Fin (Fintype.card ι) ↦
        c.inverseImagePow V.lineCharacter V.isSmooth_projection b i) X n) :
    IsExtBasis (inverseImage hφ ℤ_[ℓ])
      (fun i : Fin (Fintype.card ι) ↦ c.inverseImagePow χ hφ b i) X n := by
  have hθ := h.isLocalEquivalence_toLines hV
  have h₁ := isExtBasis_comp c @(@isSmooth_projection _ _ _ _ _ _ V) @hθ.isSmooth @hφ rfl
    (hθ.bijective_mapExtAddHom _ _ n) hb
  have hi (i : ℕ) : (-1 : ℤ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  refine h₁.of_iso (fun i ↦ ⟨(-1 : ℤ) ^ (i : ℕ) • 𝟙 _, (-1 : ℤ) ^ (i : ℕ) • 𝟙 _, ?_, ?_⟩) fun i ↦ ?_
  · simp [smul_smul, hi]
  · simp [smul_smul, hi]
  · exact (congrArg (c.inverseImagePow · hφ b i) (inv_inv χ).symm).trans
      (c.inverseImagePow_inv χ⁻¹ @hφ b i)

end VectorBundle.IsSplitting

end WebsterWilliamson.QuotientStack
