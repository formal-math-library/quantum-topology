import Canon.Lemmas.AlgebraicGeometry.Grassmannian.OneParameterCoefficients
import Canon.Lemmas.LanglandsStatement.Satake.AffineFields
import Canon.Lemmas.LanglandsStatement.Satake.AmbientActionCharts
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.LanglandsStatement.WeylEuler
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.InvariantAlong.ChartFields
import Canon.Lemmas.SatakeTheory.Package.DerivedGeometry.SmoothCrystals.GlobalTransport.VectorFields
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.AffineSpaceSupport
import Mathlib.Tactic.Clean

/-!
# Monodromy of modules invariant along a one-parameter family of matrices

Let a family `C` of matrices over a smooth algebra `K'` have a derivation `δ` with `δ C = C Ξ` and
a one-parameter subgroup `γ : K' → k[T,T⁻¹]` along which, in frames `g`, it is diagonal with
exponents `w`. A D-module on the lattice ambient that is invariant along `C` is then monodromic on
the chart of the frames for the Euler field of the weights of the variables.

## Main definitions

* `Grassmannian.variableWeight`: the weight of a variable of a product of charts.

## Main results

* `Semipurity.chartWeylHom_euler`: the Euler element is the diagonal vector field.
* `Semipurity.isMonodromic_weylRestrict`: monodromy over the Weyl algebra of the coordinates.
* `MatrixRealisation.isMonodromic_euler_of_familyAction`: the monodromy.
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry SatakePackage.DerivedGeometry
  ClassicalLanglands Opposite

namespace SatakePackage.Grassmannian

open _root_.Grassmannian

/-- The weight of a variable of a product of charts, for weights on the columns: the column minus
the slot that the row stands for. -/
def variableWeight {α : Type} {ι : α → Type u} {d : α → ℕ} (J : ∀ a, Fin (d a) → ι a)
    (w : ∀ a, ι a → ℤ) (p : ProductVariables J) : ℤ :=
  w p.1 p.2.2.1 - w p.1 (J p.1 p.2.1)

end SatakePackage.Grassmannian

namespace SatakePackage.Semipurity

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The Euler element is the vector field scaling every coordinate by its weight. -/
theorem chartWeylHom_euler {E : differentialOperatorsOn X U} (hE : IsVectorField E)
    (a : Fin n → k) (h : ∀ l, E.1 ⟨U, le_rfl⟩ (c.coord l) = a l • c.coord l) :
    chartWeylHom X hU c (Monodromic.Weyl.euler a) = E := by
  rw [vectorField_eq_sum hU c le_rfl hE, Monodromic.Weyl.euler, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, map_mul, chartWeylHom_X, chartWeylHom_D, restrictSections_self, h]
  refine Subtype.ext (funext fun W => LinearMap.ext fun s => ?_)
  change a l • (restrictSections X W.2 (c.coord l) *
      ((differentialFrameOn X hU c).op l).1 W s) =
    restrictSections X W.2 (a l • c.coord l) * ((differentialFrameOn X hU c).op l).1 W s
  rw [map_smul, smul_mul_assoc]

/-- If the sections are sums of eigenvectors of a diagonal vector field, they are monodromic for the
Euler element. -/
theorem isMonodromic_weylRestrict [Smooth X.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {E : differentialOperatorsOn X U}
    (hE : IsVectorField E) (hM : ∀ x : sectionsModule X M U, x ∈ AddSubmonoid.closure
      {y : sectionsModule X M U | ∃ r : k, E • y = mulOn X U (algebraMap k _ r) • y})
    (a : Fin n → k) (h : ∀ l, E.1 ⟨U, le_rfl⟩ (c.coord l) = a l • c.coord l) :
    Monodromic.IsMonodromic k (Monodromic.Weyl.euler a)
      ((weylRestrict hU c).obj ((LanglandsStatement.sectionsAt U).obj M)) := by
  intro x
  refine AddSubmonoid.closure_mono ?_ (hM x)
  rintro y ⟨r, hr⟩
  refine ⟨r, ?_⟩
  have hl : mulOn X U (algebraMap k Γ(X.left, U) r) = algebraMap k (differentialOperatorsOn X U)
      r :=
    Subtype.ext (funext fun W => LinearMap.ext fun x => by
      change restrictSections X W.2 (algebraMap k Γ(X.left, U) r) * x = r • x
      rw [AlgHom.commutes, ← Algebra.smul_def])
  let y' : sectionsModule X M U := y
  change chartWeylHom X hU c _ • y' = chartWeylHom X hU c _ • y'
  rw [AlgHom.commutes, chartWeylHom_euler hU c hE a h, ← hl]
  exact hr

end SatakePackage.Semipurity

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement _root_.LanglandsStatement.MatrixRealisation

open SatakePackage

open Grassmannian _root_.Grassmannian

attribute [local instance] sectionsAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) {K' : Type u} [CommRing K'] [Algebra k K']
  (C : ∀ j : Fin ρ.count, Matrix (ρ.Slots j N) (ρ.Slots j N) K') (hC : ∀ j, ∃ D, C j * D = 1)

variable [CharZero k] [Algebra.Smooth k K']
  {d : ρ.AmbientDim N} {J : ∀ j, Fin (d j) → ρ.Slots j N} (hJ : ∀ j, Function.Injective (J j))
  (g : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j N) k)

/-- **Invariance along a family diagonal on a one-parameter group gives monodromy.** -/
theorem isMonodromic_euler_of_familyAction
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
    (hinv : IsInvariantAlong (ρ.familyAction N C hC) (ρ.ambientProjection N K') M)
    (δ : Derivation k K' K') {Ξ : ∀ j, Matrix (ρ.Slots j N) (ρ.Slots j N) k}
    (hΞ : ∀ j, (C j).map δ = C j * (Ξ j).map (algebraMap k K'))
    (γ : K' →ₐ[k] LaurentPolynomial k) (hγ : ∀ c, γ (δ c) = LaurentPolynomial.logDeriv k (γ c))
    {w : ∀ j, ρ.Slots j N → ℤ}
    (hw : ∀ j, (g j : Matrix (ρ.Slots j N) (ρ.Slots j N) k) * Ξ j *
      (↑(g j)⁻¹ : Matrix (ρ.Slots j N) (ρ.Slots j N) k) = Matrix.diagonal fun s => (w j s : k))
    (hT : ∀ j, (ρ.conjugate N k g C j).map γ = Matrix.diagonal fun s => LaurentPolynomial.T (w j s))
    {n : ℕ} (e : ProductVariables J ≃ Fin n) :
    Monodromic.IsMonodromic k
      (Monodromic.Weyl.euler fun i => ((variableWeight J w (e.symm i) : ℤ) : k))
      ((Semipurity.weylRestrict (ρ.isAffineOpen_frameChart N k hJ g)
        (ρ.frameCoordinates N k hJ g e)).obj
          ((sectionsAt (ρ.frameChart N k hJ g).opensRange).obj M)) := zeta% clean% by
  classical
  have : Smooth (ρ.latticeAmbient N k).hom := ρ.smooth_latticeAmbient N k
  have := ρ.smooth_latticeAmbient_of_smooth N K'
  let R := MvPolynomial (ProductVariables J) k
  let C' := ρ.conjugate N k g C
  let φ := ρ.frameChartEquiv N k hJ g
  let ψ := ρ.sourceChartEquiv N hJ g C
  have hU := ρ.isAffineOpen_frameChart N k hJ g
  let Z := (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K')))).obj (ρ.latticeAmbient N K')
  let V : Z.left.Opens := (ρ.sourceChart N k hJ g C).opensRange
  have hV : IsAffineOpen V := ρ.isAffineOpen_sourceChart N hJ g C
  have hC' : ∀ j, (C' j).map δ =
      C' j * (Matrix.diagonal fun s => (w j s : k)).map (algebraMap k K') := fun j => by
    rw [ρ.map_derivation_conjugate N k g C δ (hΞ j), hw]
  obtain ⟨ε, hε, θ, hθ, hθs, hθδ⟩ := exists_oneParameterCoefficients C' δ hJ γ hγ hT
  let σ := sourceSection C' hJ ε hε
  let δV : Derivation k Γ(Z.left, V) Γ(Z.left, V) := Derivation.mk'
    (ψ.toLinearMap ∘ₗ (sourceDerivation J C' δ).toLinearMap ∘ₗ ψ.symm.toLinearMap) fun a b => by
      simp [map_mul, smul_eq_mul]
  obtain ⟨v, hv, hvV⟩ : ∃ v : differentialOperatorsOn Z V, IsVectorField v ∧
      ∀ b, v.1 ⟨V, le_rfl⟩ b = δV b :=
    ⟨_, SmoothCrystals.isVectorField_sheafOperator hV δV, fun b =>
      LinearMap.congr_fun (SmoothCrystals.sheafOperator_eval hV _) b⟩
  obtain ⟨E, hE⟩ := exists_vectorField_chart hU φ
    (vectorField J fun j => Matrix.diagonal fun s => (w j s : k))
  let coeffs := AddMonoidHom.mk' (fun b => Finsupp.mapRange φ (map_zero _) (θ (ψ.symm b)))
    fun a b => by ext i; simp
  have hmono := hinv.isMonodromic_sections hM hU (ρ.frameCoordinates N k hJ g e) hV
    (opensRange_le_preimage _ (ρ.sourceChart_ambientMap N hJ g C hC))
    (opensRange_le_preimage _ (ρ.sourceChart_projection N hJ g C))
    ((φ : R →+* _).comp ((σ : _ →+* R).comp (ψ.symm : _ →+* SourceRing J C')))
    (fun r => by
      obtain ⟨f, rfl⟩ := φ.surjective r
      refine (congrArg _ (ρ.appLE_ambientMap_frameChartEquiv N hJ g C hC f)).trans ?_
      change φ (σ (ψ.symm (ψ (actionHom J k C' f)))) = φ f
      rw [ψ.symm_apply_apply]
      exact congrArg φ (DFunLike.congr_fun (sourceSection_comp_actionHom C' hJ _ hε) f))
    (fun r => by
      obtain ⟨f, rfl⟩ := φ.surjective r
      refine (congrArg _ (ρ.appLE_projection_frameChartEquiv N hJ g C f)).trans ?_
      change φ (σ (ψ.symm (ψ (projectionHom J k C' f)))) = φ f
      rw [ψ.symm_apply_apply]
      exact congrArg φ (DFunLike.congr_fun (sourceSection_comp_projectionHom C' hJ _ hε) f))
    hv
    (fun r => by
      obtain ⟨f, rfl⟩ := φ.surjective r
      refine (congrArg _ (ρ.appLE_projection_frameChartEquiv N hJ g C f)).trans ((hvV _).trans ?_)
      change ψ (sourceDerivation J C' δ (ψ.symm (ψ (projectionHom J k C' f)))) = 0
      rw [ψ.symm_apply_apply, sourceDerivation_projectionHom, map_zero])
    E.2
    (fun r => by
      obtain ⟨f, rfl⟩ := φ.surjective r
      refine (congrArg _ (ρ.appLE_ambientMap_frameChartEquiv N hJ g C hC f)).trans
        ((hvV _).trans (Eq.trans ?_ (congrArg _ (hE f)).symm))
      refine Eq.trans ?_ (ρ.appLE_ambientMap_frameChartEquiv N hJ g C hC _).symm
      change ψ (sourceDerivation J C' δ (ψ.symm (ψ (actionHom J k C' f)))) = _
      rw [ψ.symm_apply_apply, sourceDerivation_actionHom C' δ hJ hC'])
    coeffs
    (fun r b i => by
      obtain ⟨f, rfl⟩ := φ.surjective r
      refine (congrArg (fun t => coeffs (t * b) i)
        (ρ.appLE_projection_frameChartEquiv N hJ g C f)).trans ?_
      change φ (θ (ψ.symm (ψ (projectionHom J k C' f) * b)) i) = φ f * φ (θ (ψ.symm b) i)
      rw [map_mul, ψ.symm_apply_apply, hθ, map_mul])
    (fun b => by
      change (Finsupp.mapRange φ (map_zero _) (θ (ψ.symm b))).sum (fun _ r => r) =
        φ (σ (ψ.symm b))
      rw [Finsupp.sum_mapRange_index fun _ => rfl, ← map_finsuppSum φ, hθs])
    (fun b i => by
      change φ (θ (ψ.symm (v.1 ⟨V, le_rfl⟩ b)) i) = _ * φ (θ (ψ.symm b) i)
      rw [hvV, show ψ.symm (δV b) = sourceDerivation J C' δ (ψ.symm b) from
        ψ.symm_apply_apply _, hθδ, map_mul, map_intCast])
  refine Semipurity.isMonodromic_weylRestrict hU _ M E.2 hmono _ fun l => ?_
  obtain ⟨p, rfl⟩ := e.surjective l
  rw [frameCoordinates_coord, e.symm_apply_apply]
  refine (hE _).trans ?_
  obtain ⟨j, p⟩ := p
  rw [vectorField_X_of_diagonal J hJ rfl p, map_smul, variableWeight, Int.cast_sub]

end SatakePackage.LanglandsStatement.MatrixRealisation
