import Canon.Lemmas.MainEquivalence.Chart.TwistedGrading
import Canon.Lemmas.MainEquivalence.Covectors.FormCovectors
import Canon.Lemmas.MainEquivalence.VacuumFibre.CovectorCount

/-!
# Charts of the stack of bundles with as many coordinates as deformations

A chart of the stack of bundles that lifts along thickenings has tangent vectors with all
Kodaira–Spencer classes.  If it has only as many coordinates as there are independent first order
deformations of a bundle, then all functionals on its tangent vectors at this bundle are covectors
of the stack.

## Main results

* `MainEquivalence.exists_tangentVector_of_class`: tangent vectors with a given class.
* `MainEquivalence.exists_covector_of_linearIndependent`: the covectors.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra TensorProduct RightComodule TrivSqZeroExt
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation

universe u

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

omit [CommRing H] [HopfAlgebra k H] in
/-- As many vectors as there are independent ones modulo a subspace have all values under linear
forms on the quotient, if no form on it kills them alone. -/
theorem exists_dual_apply_eq {V : Type*} [AddCommGroup V] [Module k V] {W : Submodule k V} {n : ℕ}
    {η κ : Fin n → V} (hη : LinearIndependent k fun i ↦ W.mkQ (η i))
    (h : ∀ Φ : Module.Dual k V, W ≤ LinearMap.ker Φ → (∀ i, Φ (κ i) = 0) → ∀ j, Φ (η j) = 0)
    (v : Fin n → k) : ∃ Φ : Module.Dual k V, W ≤ LinearMap.ker Φ ∧ ∀ i, Φ (κ i) = v i := by
  classical
  obtain ⟨r, hr⟩ := (Finsupp.linearCombination k fun i ↦
    W.mkQ (η i)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hη)
  let Φ (a : Fin n → k) : Module.Dual k V := ∑ j, a j • (Finsupp.lapply j ∘ₗ r ∘ₗ W.mkQ)
  have hΦ (a) : W ≤ LinearMap.ker (Φ a) := fun x hx ↦ by
    have h : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).2 hx
    simp [Φ, h]
  have hΦη (a i) : Φ a (η i) = a i := by
    have h := LinearMap.congr_fun hr (Finsupp.single i 1)
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply,
      Submodule.mkQ_apply] at h
    simp [Φ, h, Finsupp.single_apply]
  let T : (Fin n → k) →ₗ[k] Fin n → k :=
    { toFun := fun a i ↦ Φ a (κ i)
      map_add' := fun a b ↦ funext fun i ↦ by simp [Φ, add_mul, Finset.sum_add_distrib]
      map_smul' := fun s a ↦ funext fun i ↦ by simp [Φ, Finset.mul_sum, mul_assoc] }
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha ↦ funext fun j ↦
    (hΦη a j).symm.trans (h _ (hΦ a) (congrFun ha) j)
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 hT v
  exact ⟨Φ a, hΦ a, congrFun ha⟩

/-- A vertical derivation as a linear map over the ground field. -/
def verticalEnd {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B} (κ : P.vertical) :
    Module.End k P :=
  (κ.1 : P.A →ₗ[B] P.A).restrictScalars k

theorem verticalEnd_mem {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
    (κ : P.vertical) : verticalEnd κ ∈ verticalDerivations P :=
  ⟨κ.1.leibniz, κ.2, fun b ↦ (κ.1.map_algebraMap b).trans (map_zero _).symm⟩

/-- The form on vertical derivations given by a linear form that kills those which extend to a
chart. -/
def formOfDual {C : TwoChartCurve k} {T : TwoChartTorsor H C k}
    {Φ : Module.Dual k (Module.End k T.P)}
    (hΦ : extensions T.ι₀ ⊔ extensions T.ι₁ ≤ LinearMap.ker Φ) : AdjointForm T where
  toFun :=
    { toFun := fun κ ↦ Φ (verticalEnd κ)
      map_zero' := map_zero Φ
      map_add' := fun κ κ' ↦ map_add Φ (verticalEnd κ) (verticalEnd κ') }
  map_smul r κ := by
    refine Eq.trans ?_ (map_smul Φ r (verticalEnd κ))
    refine congrArg Φ (LinearMap.ext fun a ↦ ?_)
    exact algebraMap_smul (k ⊗[k] C.A) r (κ.1 a)
  eq_zero₀ {κ κ₀} h := hΦ (Submodule.mem_sup_left ⟨verticalEnd_mem κ, _, verticalEnd_mem κ₀, h⟩)
  eq_zero₁ {κ κ₁} h := hΦ (Submodule.mem_sup_right ⟨verticalEnd_mem κ, _, verticalEnd_mem κ₁, h⟩)

variable [IsAlgClosed k] [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {w b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- **All classes are classes of tangent vectors** of a chart that lifts along thickenings. -/
theorem exists_tangentVector_of_class
    (hw : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting w)
    (A : Restriction C w) (B : Restriction C b) (g : w ⟶ b) (κ : B.family.P.vertical) :
    ∃ D : tangentVectors g.map.hom, IsLiftDifference (A.hom B g) D.1 κ := by
  obtain ⟨E, q, hq⟩ := exists_deformation κ
  obtain ⟨t, T, rfl⟩ := exists_restriction_family_eq C E
  obtain ⟨p, rfl⟩ := T.exists_hom_eq B (f := CommAlgCat.ofHom (fstHom k _ _)) q
  let t' : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k (DualNumber b.algebra), t⟩
  let p' : t' ⟶ b := ⟨CommAlgCat.ofHom (fstHom k _ _), p⟩
  have hp' (x y : DualNumber b.algebra) (hx : x.fst = 0) (hy : y.fst = 0) : x * y = 0 := by
    ext <;> simp [hx, hy]
  obtain ⟨m, hm⟩ := hw p' fst_surjective hp' g
  have h := IsLiftDifference.precomp_hom (A := A) (B := T) (D := B) (m := p') hq m hm
  exact ⟨⟨_, h.leibniz⟩, h⟩

/-- **All functionals are covectors** at a bundle with as many independent first order deformations
as the chart has coordinates. -/
theorem exists_covector_of_linearIndependent {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hw : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting w)
    (A : Restriction C w) {n : ℕ} (c : CoordinateSystem k w.algebra (Fin n))
    {τ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) _}
    (B : Restriction C (⟨.of k k, τ⟩ : BunPoint X _)) {η : Fin n → Module.End k B.family.P}
    (hη : ∀ i, η i ∈ verticalDerivations B.family.P)
    (hind : LinearIndependent k fun i ↦
      (extensions B.family.ι₀ ⊔ extensions B.family.ι₁).mkQ (η i))
    (g : w ⟶ (⟨.of k k, τ⟩ : BunPoint X _)) (φ : tangentVectors g.map.hom →ₗ[k] k) :
    ∃ ξ : Covector (X := bunStack X _) (⟨.of k k, τ⟩ : BunPoint X _), ξ.toFun g = φ := by
  choose κ hκ using fun i ↦ exists_isLiftDifference hμ (A.hom B g) (c.tangentVector g.map.hom i).2
  have hext {φ ψ : tangentVectors g.map.hom →ₗ[k] k}
      (h : ∀ i, φ (c.tangentVector g.map.hom i) = ψ (c.tangentVector g.map.hom i)) : φ = ψ :=
    functional_ext (X := bunStack X _) (x := (⟨.of k k, τ⟩ : BunPoint X _)) c g h
  obtain ⟨Φ, hΦ, h⟩ := exists_dual_apply_eq (κ := fun i ↦ verticalEnd (κ i)) hind (fun Φ hΦ h j ↦ by
    have h0 : ((formOfDual hΦ).covector hμ).toFun g = 0 := hext fun i ↦
      ((formOfDual hΦ).covector_apply hμ (hκ i)).trans (h i)
    obtain ⟨θ, hθ⟩ := AffineTorsor.exists_vertical_eq (fun _ ↦ rfl) (hη j)
    obtain ⟨D, hD⟩ := exists_tangentVector_of_class hw A B g θ
    rw [← show verticalEnd θ = η j from LinearMap.ext hθ]
    exact ((formOfDual hΦ).covector_apply hμ hD).symm.trans (LinearMap.congr_fun h0 D))
      fun i ↦ φ (c.tangentVector g.map.hom i)
  exact ⟨(formOfDual hΦ).covector hμ, hext fun i ↦
    ((formOfDual hΦ).covector_apply hμ (hκ i)).trans (h i)⟩

end MainEquivalence
