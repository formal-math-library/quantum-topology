import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumPoints
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.AffineSchemes

/-!
# The extension of scalars of schemes over a finite field

Let `F` be an algebraic extension of a finite field `k`. The maps from a chart over `F` to the
extension of scalars of a scheme `q` over `k` are the maps to `q`, together with a power of the
Frobenius automorphism.

## Main definitions

* `WebsterWilliamson.QuotientStack.LisseEtale.extend F m q`: the extension of scalars of `q`, as a
  chart of level `m`.
* `WebsterWilliamson.QuotientStack.LisseEtale.extendHom`: the maps to it.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack.LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k}

instance (p : LisseEtale S k) : Algebra.FiniteType k p.ring := by
  rw [← RingHom.finiteType_algebraMap, ← Algebra.toRingHom_ofId,
    Subsingleton.elim (Algebra.ofId k p.ring) p.structureMap]
  exact p.finiteType

variable [Fintype k] (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

/-- The extension of scalars to `F` of a scheme over `k`, as a chart of level `m`. -/
def extend (m : ℕ) (q : LisseEtale S k) : Chart S F :=
  (q.isSmooth.scheme F).toChart m

variable {F} {m n : ℕ} {q r : LisseEtale S k} {P : Chart S F}

/-- The map from the extension of scalars of a scheme to the scheme. -/
def extendProj (m : ℕ) (q : LisseEtale S k) :
    (Chart.toAffine S F).obj (q.extend F m) ⟶ (toAffine S k).obj q where
  algHom := Algebra.TensorProduct.includeRight (R := k) (A := F) (B := q.ring)
  translation := 1
  translation_smul := one_smul _ _

/-- Two maps to the extension of scalars of a scheme are equal, if they agree as maps to the scheme
and have the same power of the Frobenius automorphism. -/
theorem extend_hom_ext {f g : P ⟶ q.extend F m} (h : f.power = g.power)
    (h' : (Chart.toAffine S F).map f ≫ extendProj m q =
      (Chart.toAffine S F).map g ≫ extendProj m q) : f = g := by
  have h₁ (b : q.ring) : f.algHom (1 ⊗ₜ[k] b : F ⊗[k] q.ring) = g.algHom (1 ⊗ₜ[k] b) :=
    congr(($h').algHom b)
  have h₂ (c : F) : f.algHom (c ⊗ₜ[k] 1 : F ⊗[k] q.ring) = g.algHom (c ⊗ₜ[k] 1) := by
    have e₁ := f.algHom_frobenius ((Chart.frobenius k F ^ f.power).symm c)
    have e₂ := g.algHom_frobenius ((Chart.frobenius k F ^ g.power).symm c)
    rw [AlgEquiv.apply_symm_apply] at e₁ e₂
    exact e₁.trans (h ▸ e₂.symm)
  have h₃ := congr(($h').translation)
  refine Chart.Hom.ext (Algebra.TensorProduct.ext' fun c b ↦ ?_) h ?_
  · have e : (c ⊗ₜ[k] b : F ⊗[k] q.ring) = c ⊗ₜ 1 * 1 ⊗ₜ b := by simp
    rw [e]
    exact (map_mul f.algHom _ _).trans ((congr_arg₂ _ (h₂ c) (h₁ b)).trans
      (map_mul g.algHom _ _).symm)
  · have e (f : P ⟶ q.extend F m) : mapGroup f.algHom 1 * f.translation = f.translation := by
      rw [map_one, one_mul]
    exact (e f).symm.trans (h₃.trans (e g))

section

variable (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q) (i : ℤ)

/-- The map of functions to a chart from the extension of scalars of a scheme. -/
def extendAlgHom : F ⊗[k] q.ring →ₐ[k] P.ring :=
  Algebra.TensorProduct.productMap (B := q.ring)
    ((IsScalarTower.toAlgHom k F P.ring).comp (Chart.frobenius k F ^ i).symm.toAlgHom) a.algHom

theorem extendAlgHom_comp_includeRight :
    (extendAlgHom a i).comp Algebra.TensorProduct.includeRight = a.algHom :=
  Algebra.TensorProduct.productMap_right ..

theorem extendAlgHom_tmul_one (c : F) : extendAlgHom a i (c ⊗ₜ 1) =
    algebraMap F P.ring ((Chart.frobenius k F ^ i).symm c) :=
  let b : q.ring →ₐ[k] P.ring := a.algHom
  congr($(Algebra.TensorProduct.productMap_left
    ((IsScalarTower.toAlgHom k F P.ring).comp (Chart.frobenius k F ^ i).symm.toAlgHom) b) c)

/-- The map to the extension of scalars of a scheme with the given map to the scheme and power of
the Frobenius automorphism. -/
def extendHom (h : P.level ≤ m) : P ⟶ q.extend F m :=
  have h₁ (c : F) :
      extendAlgHom a i ((Chart.frobenius k F ^ i) c ⊗ₜ 1) = algebraMap F P.ring c := by
    rw [extendAlgHom_tmul_one, AlgEquiv.symm_apply_apply]
  let g : S.Group P.ring := a.translation
  have h₂ : g • P.point = mapPoint (extendAlgHom a i)
      (mapPoint (Algebra.TensorProduct.includeRight (R := k) (A := F)) q.point) := by
    rw [← mapPoint_comp, extendAlgHom_comp_includeRight]
    exact a.translation_smul
  .mk (q := q.extend F m) (extendAlgHom a i) i h₁ g h₂ h

@[simp]
theorem power_extendHom (h : P.level ≤ m) : (extendHom a i h).power = i := rfl

@[reassoc (attr := simp)]
theorem extendHom_comp_proj (h : P.level ≤ m) :
    (Chart.toAffine S F).map (extendHom a i h) ≫ extendProj m q = a :=
  AffineScheme.hom_ext (extendAlgHom_comp_includeRight a i)
    ((congrArg (· * a.translation) (map_one _)).trans (one_mul _))

end

end WebsterWilliamson.QuotientStack.LisseEtale
