import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.Lines
import Canon.Lemmas.WebsterWilliamson.Resolution.SpaceMap
import Canon.Lemmas.WebsterWilliamson.Resolution.UniversalFamily

/-!
# The resolutions of a quotient stack

Let a group act on a space `X`, and let `V` be a vector bundle on the quotient stack. The group acts
on the unimodular families of matrices in `V`. The quotient of the product of `X` with the scheme of
these families is smooth and affine over the quotient of `X`. If the group acts faithfully on `V`,
then it acts freely on the families.

## Main definitions

* `WebsterWilliamson.QuotientStack.VectorBundle.resolution V M`: the quotient of the product.
* `WebsterWilliamson.QuotientStack.VectorBundle.ofResolution V M`: the projection.

## Main results

* `WebsterWilliamson.QuotientStack.VectorBundle.isUniversal_ofResolution`: the fibre over a point.
* `WebsterWilliamson.QuotientStack.VectorBundle.isSmooth_ofResolution`
* `WebsterWilliamson.QuotientStack.VectorBundle.eq_one_of_smul_resolution`: the free action.
-/

open AlgebraicGeometry CategoryTheory Limits Matrix Opposite

noncomputable section

namespace WebsterWilliamson

namespace Resolution.Unimodular

variable {n : Type} [Fintype n] [DecidableEq n] {M : ℕ} {A B : Type} [CommRing A] [CommRing B]

open WeightedMatrix

/-- Invertible matrices act on the unimodular families. -/
instance : MulAction (GL n A) (Unimodular n M A) where
  smul g x := ⟨fun j ↦ (g.1 * (x.1 j).1, g⁻¹.1.det * (x.1 j).2), by
    refine .trans (Finset.sum_congr rfl fun j _ ↦ ?_) x.2
    have h : g⁻¹.1.det * g.1.det = 1 := by rw [← det_mul, g.inv_mul, det_one]
    rw [value, value, det_mul]
    linear_combination (x.1 j).2 * (x.1 j).1.det * h⟩
  one_smul x := Subtype.ext (funext fun j ↦ Prod.ext (one_mul _) (by
    change (1 : GL n A)⁻¹.1.det * _ = _
    simp))
  mul_smul g h x := Subtype.ext (funext fun j ↦ Prod.ext (mul_assoc _ _ _) (by
    change (g * h)⁻¹.1.det * _ = g⁻¹.1.det * (h⁻¹.1.det * _)
    rw [_root_.mul_inv_rev, Units.val_mul, det_mul]
    ring))

theorem map_smul (f : A →+* B) (g : GL n A) (x : Unimodular n M A) :
    (g • x).map f = GeneralLinearGroup.map f g • x.map f :=
  Subtype.ext (funext fun _ ↦ Prod.ext (Matrix.map_mul ..) ((map_mul f _ _).trans
    (congrArg (· * _) ((f.map_det _).trans
      congr(det $(map_inv (GeneralLinearGroup.map f) g).1)))))

/-- Invertible matrices act freely on the unimodular families. -/
theorem eq_one_of_smul_eq {g : GL n A} {x : Unimodular n M A} (h : g • x = x) : g = 1 := by
  refine Units.ext (sub_eq_zero.1 ?_)
  have h' (j : Fin M) : (x.1 j).value • (g.1 - 1) = 0 := by
    have h₁ : (g.1 - 1) * (x.1 j).1 = 0 := by
      rw [sub_mul, one_mul]
      exact sub_eq_zero.2 congr((($h).1 j).1)
    rw [value, mul_smul, ← mul_one (g.1 - 1), ← mul_smul_comm, ← mul_adjugate, ← mul_assoc, h₁,
      zero_mul, smul_zero]
  have h₁ : (total x.1) • (g.1 - 1) = 0 := by
    rw [total, Finset.sum_smul]
    exact Finset.sum_eq_zero fun j _ ↦ h' j
  rwa [x.2, one_smul] at h₁

end Resolution.Unimodular

namespace QuotientStack.VectorBundle

open Resolution

section

variable {k : Type} [CommRing k] {S : QuotientStack k} {n : Type} [Fintype n] [DecidableEq n]
  (V : VectorBundle S n) (M : ℕ)

/-- The product of the space of a quotient stack with the unimodular families of `M` matrices in a
vector bundle, as a quotient stack. -/
def resolution : QuotientStack k :=
  QuotientStack.mk S.group
    { obj A := S.space.obj A × Unimodular n M A
      map f := ↾Prod.map (S.space.map f) (Unimodular.map f.hom.toRingHom) }
    (fun A ↦
      letI := S.2.2.2.1 A
      { smul g x := (g • x.1, V.value A g • x.2)
        one_smul x := Prod.ext (one_smul _ _)
          ((congrArg (· • x.2) (map_one (V.value A))).trans (one_smul _ _))
        mul_smul g h x := Prod.ext (mul_smul _ _ _)
          ((congrArg (· • x.2) (map_mul (V.value A) g h)).trans (mul_smul _ _ _)) })
    (fun f g x ↦ Prod.ext (S.space_map_smul f g x.1)
      ((Unimodular.map_smul f.hom.toRingHom _ x.2).trans
        (congrArg (· • _) (V.map_value f.hom g))))

/-- The projection to the quotient stack. -/
def ofResolution : Map (V.resolution M) S where
  onGroup _ _ _ := .id _
  onPoints x := x.1
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

/-- The fibre over a point is the scheme of the unimodular families. -/
theorem isUniversal_ofResolution {A : Type} [CommRing A] [Algebra k A] (y : S.Points A) :
    (V.ofResolution M).IsUniversal y ((mapPoint (IsScalarTower.toAlgHom k A _) y,
      universalFamily n M A) : S.Points (UnimodularRing n M A) × _) 1 where
  smul_onPoints := one_smul _ _
  existsUnique {C} _ _ f x' h' hx' := by
    obtain ⟨x', u⟩ : S.Points C × Unimodular n M C := x'
    let h' : S.Group C := h'
    have hx' : h' • x' = mapPoint f y := hx'
    obtain ⟨ψ, ⟨h₁, h₂⟩, h₃⟩ := existsUnique_map_universalFamily f.toRingHom (V.value C h' • u)
    let l : UnimodularRing n M A →ₐ[k] C := ⟨ψ, fun c ↦ by
      rw [IsScalarTower.algebraMap_apply k A (UnimodularRing n M A)]
      exact congr($h₁ _).trans (f.commutes c)⟩
    have hl : l.comp (IsScalarTower.toAlgHom k A _) = f := AlgHom.ext fun c ↦ congr($h₁ c)
    refine ⟨(l, h'), ⟨hl, Prod.ext ?_ h₂.symm, ?_⟩, ?_⟩
    · exact hx'.trans ((congrArg (mapPoint · y) hl.symm).trans (mapPoint_comp _ _ _))
    · exact (congrArg (· * h') (map_one _)).trans (one_mul _)
    · rintro ⟨σ, g⟩ ⟨e₁, e₂, e₃⟩
      obtain rfl : g = h' := ((congrArg (· * g) (map_one _)).trans (one_mul _)).symm.trans e₃
      have h := h₃ σ.toRingHom ⟨RingHom.ext fun c ↦ congr($e₁ c), congr($e₂.2).symm⟩
      exact Prod.ext (AlgHom.ext fun b ↦ congr($h b)) rfl

/-- The fibre over a point of the space is the same. -/
theorem isUniversal_onSpace_ofResolution {A : Type} [CommRing A] [Algebra k A] (y : S.Points A) :
    (V.ofResolution M).onSpace.IsUniversal (A := A) (B := UnimodularRing n M A) y
      ((mapPoint (IsScalarTower.toAlgHom k A _) y, universalFamily n M A) : S.Points _ × _) 1 :=
  (V.isUniversal_ofResolution M y).onSpace fun _ _ _ ↦ Function.injective_id

/-- The resolution is smooth over the quotient stack. -/
theorem isSmooth_ofResolution : (V.ofResolution M).IsSmooth :=
  Map.IsSmooth.of_isUniversal fun A _ _ y ↦ ⟨UnimodularRing n M A, _, _, _, inferInstance, _, _,
    inferInstance, V.isUniversal_ofResolution M y⟩

/-- The map of the spaces is smooth. -/
theorem isSmooth_onSpace_ofResolution : (V.ofResolution M).onSpace.IsSmooth :=
  Map.IsSmooth.of_isUniversal (φ := (V.ofResolution M).onSpace) fun A _ _ y ↦
    ⟨UnimodularRing n M A, _, _, _, inferInstance, _, _, inferInstance,
      V.isUniversal_onSpace_ofResolution M y⟩

variable {V M} in
/-- If the group acts faithfully on the vector bundle, then it acts freely on the families. -/
theorem eq_one_of_smul_resolution {A : Type} [CommRing A] [Algebra k A]
    (hV : Function.Injective (V.value A)) {g : (V.resolution M).Group A}
    {x : (V.resolution M).Points A} (h : g • x = x) : g = 1 :=
  hV ((Unimodular.eq_one_of_smul_eq congr(($h).2)).trans (map_one _).symm)

end

section

variable {k : Type} [Field k] {S : QuotientStack k} [S.IsAlgebraic] {n : Type} [Fintype n]
  [DecidableEq n] (V : VectorBundle S n) (M : ℕ)

open CartesianMonoidalCategory MonoidalCategory in
/-- The product of a variety with the scheme of the unimodular families is a variety. -/
instance : (V.resolution M).IsAlgebraic where
  exists_group := IsAlgebraic.exists_group (S := S)
  exists_space := by
    obtain ⟨X, _, _, _, ⟨e⟩⟩ := IsAlgebraic.exists_space (S := S)
    let H : CommAlgCat.{0} k := .of k (UnimodularRing n M k)
    have : Algebra.FiniteType k H := inferInstanceAs (Algebra.FiniteType k (UnimodularRing n M k))
    have h : (forget₂ (CommAlgCat k) CommRingCat ⋙ unimodular n M).CorepresentableBy H :=
      corepresentableByOfExistsUnique (universalFamily n M k) fun A x ↦ by
        obtain ⟨ψ, ⟨h₁, h₂⟩, h₃⟩ := existsUnique_map_universalFamily (algebraMap k A) x
        exact ⟨CommAlgCat.ofHom ⟨ψ, fun c ↦ congr($h₁ c)⟩, h₂, fun φ hφ ↦ CommAlgCat.hom_ext
          (AlgHom.ext fun b ↦ congr($(h₃ φ.hom.toRingHom ⟨φ.hom.comp_algebraMap, hφ⟩) b))⟩
    let Y := (algSpec (.of k)).obj (op H)
    have := locallyOfFiniteType_algSpec H
    have := quasiCompact_algSpec H
    have := isSeparated_algSpec H
    refine ⟨X ⊗ Y, inferInstanceAs (LocallyOfFiniteType (pullback.fst X.hom Y.hom ≫ X.hom)),
      inferInstanceAs (QuasiCompact (pullback.fst X.hom Y.hom ≫ X.hom)),
      inferInstanceAs (IsSeparated (pullback.fst X.hom Y.hom ≫ X.hom)), ⟨NatIso.ofComponents
        (fun A ↦ (((e.app A).toEquiv.prodCongr ((isoAlgSpec h).app A).toEquiv).trans
          homEquivToProd.symm).toIso) fun {A B} f ↦ ?_⟩⟩
    ext x
    exact (congrArg₂ lift congr($(e.hom.naturality f) x.1)
      congr($((isoAlgSpec h).hom.naturality f) x.2)).trans (comp_lift _ _ _).symm

end

end QuotientStack.VectorBundle

end WebsterWilliamson
