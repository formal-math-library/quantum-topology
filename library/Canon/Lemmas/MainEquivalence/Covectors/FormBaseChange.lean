import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.MainEquivalence.Covectors.FormCovectors

/-!
# Covectors of the stack of bundles have images under all maps of points

The vertical derivations of a family over another algebra of parameters are combinations of those of
the family, and a linear form on them extends. So covectors of the stack of bundles have images
under all maps of points, also at points to which no smooth chart maps.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm.exists_map`: linear forms over another
  algebra.
* `SatakeTheory.CoarseFunctor.existsUnique_isMap_bunStack`: images of covectors.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct RightComodule
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {R R' A : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] [CommRing A] [Algebra k A] {f : R →ₐ[k] R'} {P : AffineTorsor k H (R ⊗[k] A)}
  {P' : AffineTorsor k H (R' ⊗[k] A)}

attribute [local instance] rowsModule

/-- A linear form on vertical derivations extends to those over another algebra. -/
theorem Hom.exists_verticalForm (g : Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P')
    {l : P.vertical →+ R} (hl : ∀ r κ, l ((r ⊗ₜ[k] (1 : A)) • κ) = r * l κ) :
    ∃ l' : P'.vertical →+ R', (∀ s κ, l' ((s ⊗ₜ[k] (1 : A)) • κ) = s * l' κ) ∧
      ∀ (κ : P.vertical) (κ' : P'.vertical),
        (∀ a, κ'.1 (g.toAlgHom a) = g.toAlgHom (κ.1 a)) → l' κ' = f (l κ) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  let e := Module.finBasis k (adjointComodule k H)
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨E, hE⟩ := Hom.exists_rowsEquiv (R := R) (R' := R') (f := g) hc
  let m : P.rows (adjointCoeff e) →ₗ[R] R' :=
    { toFun := fun v ↦ f (l (rowsEquivVertical e P v))
      map_add' := fun v w ↦ by simp
      map_smul' := fun r v ↦ by
        show f (l (rowsEquivVertical e P ((r ⊗ₜ[k] (1 : A)) • v))) = f r * _
        rw [map_smul, hl, map_mul] }
  refine ⟨((m.liftBaseChange R').toAddMonoidHom.comp E.symm.toLinearMap.toAddMonoidHom).comp
    (rowsEquivVertical e P').symm.toLinearMap.toAddMonoidHom, fun s κ ↦ ?_, fun κ κ' h ↦ ?_⟩
  · show m.liftBaseChange R' (E.symm ((rowsEquivVertical e P').symm ((s ⊗ₜ[k] (1 : A)) • κ))) = _
    rw [map_smul]
    exact (congrArg _ (map_smul E.symm s _)).trans (map_smul (m.liftBaseChange R') s _)
  · show m.liftBaseChange R' (E.symm ((rowsEquivVertical e P').symm κ')) = _
    have h1 : rowsEquivVertical e P' (E (1 ⊗ₜ (rowsEquivVertical e P).symm κ)) = κ' :=
      g.vertical_ext fun a ↦ by
        rw [hE, h, ← Algebra.TensorProduct.one_def, one_smul]
        refine (g.rowsEquivVertical_mapRows e _ a).trans ?_
        rw [LinearEquiv.apply_symm_apply]
    rw [← h1]
    simp [m]

/-- **Vertical derivations over another algebra** are combinations of extensions. -/
theorem Hom.vertical_induction (g : Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P')
    {p : P'.vertical → Prop} (h0 : p 0) (hadd : ∀ κ κ', p κ → p κ' → p (κ + κ'))
    (hsmul : ∀ (s : R') (κ : P.vertical) (κ' : P'.vertical),
      (∀ a, κ'.1 (g.toAlgHom a) = g.toAlgHom (κ.1 a)) → p ((s ⊗ₜ[k] (1 : A)) • κ'))
    (κ : P'.vertical) : p κ := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  let e := Module.finBasis k (adjointComodule k H)
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨E, hE⟩ := Hom.exists_rowsEquiv (R := R) (R' := R') (f := g) hc
  obtain ⟨v, rfl⟩ := (rowsEquivVertical e P').surjective κ
  obtain ⟨z, rfl⟩ := E.surjective v
  induction z with
  | zero => simpa using h0
  | add x y hx hy => simpa using hadd _ _ hx hy
  | tmul s v =>
    rw [hE, map_smul]
    exact hsmul s (rowsEquivVertical e P v) _ (g.rowsEquivVertical_mapRows e v)

/-- The extension of a linear form that kills the derivations from a chart kills them as well. -/
theorem Hom.eq_zero_of_extends {A₀ : Type u} [CommRing A₀] [Algebra k A₀]
    {P₀ : AffineTorsor k H (R ⊗[k] A₀)} {P₀' : AffineTorsor k H (R' ⊗[k] A₀)}
    {ρ : R ⊗[k] A₀ →ₐ[k] R ⊗[k] A} {ρ' : R' ⊗[k] A₀ →ₐ[k] R' ⊗[k] A}
    (hρ : ∀ s : R', ρ' (s ⊗ₜ 1) = s ⊗ₜ 1) {ι : Hom ρ P₀ P} {ι' : Hom ρ' P₀' P'}
    {g₀ : Hom (Algebra.TensorProduct.map f (AlgHom.id k A₀)) P₀ P₀'}
    {g : Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P'}
    (h : ∀ a, g.toAlgHom (ι.toAlgHom a) = ι'.toAlgHom (g₀.toAlgHom a)) {l : P.vertical →+ R}
    (hl : ∀ {κ : P.vertical} {κ₀ : P₀.vertical},
      (∀ a, κ.1 (ι.toAlgHom a) = ι.toAlgHom (κ₀.1 a)) → l κ = 0)
    {l' : P'.vertical →+ R'} (hs : ∀ s κ, l' ((s ⊗ₜ[k] (1 : A)) • κ) = s * l' κ)
    (hl' : ∀ (κ : P.vertical) (κ' : P'.vertical),
      (∀ a, κ'.1 (g.toAlgHom a) = g.toAlgHom (κ.1 a)) → l' κ' = f (l κ))
    {κ : P'.vertical} {κ₀ : P₀'.vertical} (hκ : ∀ a, κ.1 (ι'.toAlgHom a) = ι'.toAlgHom (κ₀.1 a)) :
    l' κ = 0 := by
  induction κ₀ using g₀.vertical_induction generalizing κ with
  | h0 =>
    obtain rfl : κ = 0 := ι'.vertical_ext fun a ↦ (hκ a).trans (map_zero _)
    exact map_zero l'
  | hadd x y hx hy =>
    obtain ⟨x', hx'⟩ := ι'.exists_vertical_extend x
    obtain ⟨y', hy'⟩ := ι'.exists_vertical_extend y
    obtain rfl : κ = x' + y' := ι'.vertical_ext fun a ↦ (hκ a).trans
      ((map_add ι'.toAlgHom _ _).trans (congrArg₂ (· + ·) (hx' a) (hy' a)).symm)
    rw [map_add, hx hx', hy hy', add_zero]
  | hsmul s θ θ' hθ =>
    obtain ⟨x, hx⟩ := ι.exists_vertical_extend θ
    obtain ⟨x', hx'⟩ := g.exists_vertical_extend x
    obtain rfl : κ = (s ⊗ₜ[k] (1 : A)) • x' :=
      (ι'.comp g₀ (χ := ρ'.comp (Algebra.TensorProduct.map f (AlgHom.id k A₀)))
        fun _ ↦ rfl).vertical_ext fun a ↦ by
          show κ.1 (ι'.toAlgHom (g₀.toAlgHom a)) =
            (s ⊗ₜ[k] (1 : A)) • x'.1 (ι'.toAlgHom (g₀.toAlgHom a))
          rw [hκ, ← h, hx', hx, h, ← hθ]
          refine (congrArg ι'.toAlgHom (Algebra.smul_def _ _)).trans ?_
          rw [map_mul, ι'.map_algebraMap, hρ]
          exact (Algebra.smul_def _ _).symm
    rw [hs, hl' x x' hx', hl hx, map_zero, mul_zero]

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- **Linear forms over another algebra**: the extension of a linear form. -/
theorem exists_map (h : Hom f T T') (l : AdjointForm T) : ∃ l' : AdjointForm T',
    ∀ (κ : T.P.vertical) (κ' : T'.P.vertical), (∀ a, κ'.1 (h.map a) = h.map (κ.1 a)) →
      l'.toFun κ' = f (l.toFun κ) := by
  obtain ⟨l', hl', h'⟩ := h.homOverlap.exists_verticalForm l.map_smul
  refine ⟨⟨l', hl', ?_, ?_⟩, h'⟩
  · exact AffineTorsor.Hom.eq_zero_of_extends (g₀ := h.hom₀)
      (fun s ↦ by simp [TwoChartCurve.res₀]) (hom_map_ι₀ h) l.eq_zero₀ hl' h'
  · exact AffineTorsor.Hom.eq_zero_of_extends (g₀ := h.hom₁)
      (fun s ↦ by simp [TwoChartCurve.res₁]) (hom_map_ι₁ h) l.eq_zero₁ hl' h'

/-- Linear forms are determined by their values on extensions of vertical derivations. -/
theorem ext_of_map (h : Hom f T T') {l l' : AdjointForm T'}
    (hl : ∀ (κ : T.P.vertical) (κ' : T'.P.vertical), (∀ a, κ'.1 (h.map a) = h.map (κ.1 a)) →
      l.toFun κ' = l'.toFun κ') : l = l' := by
  refine AdjointForm.ext (AddMonoidHom.ext fun κ ↦ ?_)
  induction κ using h.homOverlap.vertical_induction with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul s κ κ' hκ => rw [l.map_smul, l'.map_smul, hl κ κ' hκ]

end ClassicalLanglands.BunG.TwoChartTorsor.AdjointForm

namespace SatakeTheory.CoarseFunctor

open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {b d : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj}

/-- Each vertical derivation is the class of a tangent vector. -/
theorem Presentation.Restriction.exists_isLiftDifference {C : TwoChartCover X.hom}
    {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (B : Restriction C b)
    (κ : B.family.P.vertical) :
    ∃ (t : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (T : Restriction C t) (p : t ⟶ b)
      (D : tangentVectors p.map.hom), IsLiftDifference (T.hom B p) D.1 κ := by
  obtain ⟨E, q, hq⟩ := exists_deformation κ
  obtain ⟨t, T, rfl⟩ := exists_restriction_family_eq C E
  obtain ⟨p, rfl⟩ := T.exists_hom_eq B (f := CommAlgCat.ofHom (TrivSqZeroExt.fstHom k _ _)) q
  exact ⟨⟨.of k (DualNumber b.algebra), t⟩, T, ⟨CommAlgCat.ofHom (TrivSqZeroExt.fstHom k _ _), p⟩,
    ⟨_, hq.leibniz⟩, hq⟩

/-- The forms of a covector and of its image. -/
theorem toFun_eq_of_isMap {C : TwoChartCover X.hom}
    {b d : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} {B : Restriction C b}
    {D : Restriction C d} {l : AdjointForm B.family} {l' : AdjointForm D.family} {u : b ⟶ d}
    {μ : H →ₗ[k] k} {hμ : IsNormalizedIntegral μ} (h : (l.covector hμ).IsMap u (l'.covector hμ))
    {κ : B.family.P.vertical} {κ' : D.family.P.vertical}
    (hκ : ∀ a, κ'.1 ((B.hom D u).map a) = (B.hom D u).map (κ.1 a)) :
    l'.toFun κ' = u.map.hom (l.toFun κ) := by
  obtain ⟨t, T, p, E, hE⟩ := B.exists_isLiftDifference κ
  have h1 := h p E
  rw [l.covector_apply hμ hE] at h1
  refine Eq.trans ?_ h1
  exact (l'.covector_apply hμ (g := p ≫ u) (hE.postcomp_hom u rfl hκ)).symm

/-- **Covectors of the stack of bundles have images** under all maps of points. -/
theorem existsUnique_isMap_bunStack {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) (ξ : Covector b)
    (u : b ⟶ d) : ∃! ξ' : Covector d, ξ.IsMap u ξ' := by
  obtain ⟨C⟩ := AlgebraicGeometry.DetCohomology.nonempty_twoChartCover X.hom
  let B : Restriction C b := restriction C b
  let D : Restriction C d := restriction C d
  obtain ⟨l, rfl⟩ := AdjointForm.exists_covector_eq (B := B) hμ ξ
  obtain ⟨l', h⟩ := AdjointForm.exists_map (B.hom D u) l
  refine ⟨l'.covector hμ, l.isMap_covector hμ h, fun ξ' hξ' ↦ ?_⟩
  obtain ⟨l'', rfl⟩ := AdjointForm.exists_covector_eq (B := D) hμ ξ'
  exact congrArg (·.covector hμ) (AdjointForm.ext_of_map (B.hom D u) fun κ κ' hκ ↦
    (toFun_eq_of_isMap hξ' hκ).trans (h κ κ' hκ).symm)

/-- The image of a covector under a composite is the image of its image. -/
theorem isMap_of_comp {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    {a : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj} {ξ : Covector a} {ξ' : Covector b}
    {ξ'' : Covector d} {u : a ⟶ b} {v : b ⟶ d} {w : a ⟶ d} (h : ξ.IsMap u ξ') (hw : u ≫ v = w)
    (h' : ξ.IsMap w ξ'') : ξ'.IsMap v ξ'' := by
  subst hw
  obtain ⟨ξ₀, h₀, -⟩ := existsUnique_isMap_bunStack hμ ξ' v
  rwa [(existsUnique_isMap_bunStack hμ ξ (u ≫ v)).unique h' (h.comp h₀)]

end SatakeTheory.CoarseFunctor

end
