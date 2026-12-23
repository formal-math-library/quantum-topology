import Canon.Lemmas.LanglandsSatake.Fibre.PairClassesDerivation
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CupWeights
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.UnitLine
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightMonoidal

/-!
# The monoidal structure on cohomology from the windows of convolution

For a convolution structure on the Satake category, read on windows with bottom classes, lifts,
transports of pairs and classes of the determinant lines, cohomology is monoidal, adds degrees
and weights, has the cups as derivations and lifts the exchange of two factors.

## Main results
-/

noncomputable section

universe w v u u₁

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation

open CategoryTheory.FibreFunctor

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake.PairingWindows

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

section Gradings

variable {k : Type u} [CommRing k] {C : Type w} [Category.{v} C] [MonoidalCategory C]
  {ω : C ⥤ ModuleCat.{u} k} [ω.Monoidal]

/-- A grading with the parts of one that adds degrees adds degrees. -/
private theorem isMonoidal_of_part_eq {ι : Type u₁} [AddMonoid ι] {g g' : ω.Grading ι}
    (h : g'.IsMonoidal) (hp : ∀ A l, g.part A l = g'.part A l) : g.IsMonoidal where
  ε_mem := by rw [hp]; exact h.ε_mem
  μ_mem hx hy := by rw [hp] at hx hy ⊢; exact h.μ_mem hx hy

/-- The product of classes of weights `i` and `j`, the first one moved by a map that keeps degrees,
has the degree of `i + j`. -/
private theorem μ_mem_of_weights {X : Type u₁} [AddCommGroup X] {t : X} {g : ω.Grading ℤ}
    (hg : g.IsMonoidal) {W : ∀ A, (X →+ ℤ) → Submodule k (ω.obj A)}
    (hW : ∀ A e, ⨆ (l : X →+ ℤ) (_ : l t = e), W A l = g.part A e) {A D : C}
    {θ : ω.obj A → ω.obj A} (hθ : ∀ e, ∀ x ∈ g.part A e, θ x ∈ g.part A e) {i j : X →+ ℤ}
    {x : ω.obj A} (hx : x ∈ W A i) {y : ω.obj D} (hy : y ∈ W D j)
    {z : (ω.obj A ⊗ ω.obj D : ModuleCat.{u} k)} (hz : z = θ x ⊗ₜ[k] y) :
    (Functor.LaxMonoidal.μ ω A D).hom z ∈ g.part (A ⊗ D) ((i + j) t) := by
  rw [hz, AddMonoidHom.add_apply]
  have h : ∀ {A l} {x : ω.obj A}, x ∈ W A l → x ∈ g.part A (l t) := fun hx =>
    (hW _ _).le (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem rfl hx))
  exact hg.μ_mem (hθ _ x (h hx)) (h hy)

end Gradings

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

variable [MonoidalCategory (ρ.SatakeCategory P)]
  (hdelta : IsDeltaAtBasePoint ρ P (𝟙_ (ρ.SatakeCategory P)))

include hG hγ hdelta

set_option maxHeartbeats 800000 in
-- cohomology is compared with germs by unfolding
/-- Weights add when degrees do and, for any pair of factors and a twist of the first one keeping
the degrees, the restrictions of the products with the second and with the unit to the other
semi-infinite closures vanish. -/
theorem isMonoidal_of_twist_of_restrictions [(ρ.cohomology P γ).Monoidal]
    (hgrading : (ρ.cohomologyGrading P γ).IsMonoidal)
    (h :
      ∀ A B : ρ.SatakeCategory P,
        (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - r)) →
        (∃ r, ∀ e, (ρ.cohomologyGrading P γ).part B e ≠ ⊥ → Even (e - r)) →
        ∃ θ : (ρ.cohomology P γ).obj A ≃ₗ[k] (ρ.cohomology P γ).obj A,
          (∀ e, ∀ x ∈ (ρ.cohomologyGrading P γ).part A e,
            θ x ∈ (ρ.cohomologyGrading P γ).part A e) ∧
          ∀ D, (D = B ∨ D = 𝟙_ (ρ.SatakeCategory P)) → ∀ (i j : X →+ ℤ),
          ∀ x ∈ ρ.closureWeightPart P γ A i, ∀ y ∈ ρ.closureWeightPart P γ D j,
            ∃ n₀, ∀ L, n₀ ≤ L →
              ∀ (hL : StableSystem.start (A ⊗ D).obj ≤ L)
                (v : (pointPushforward (ρ.latticeAmbient L k) ((i + j) P.twoRho)).obj
                  (StableSystem.obj (A ⊗ D).obj L)),
                cohomologyLevel γ (A ⊗ D) hL (DirectSum.lof k ℤ (fun e =>
                  ((pointPushforward (ρ.latticeAmbient L k) e).obj
                    (StableSystem.obj (A ⊗ D).obj L) : Type u))
                    ((i + j) P.twoRho) v) =
                  (Functor.LaxMonoidal.μ (ρ.cohomology P γ) A D).hom (θ x ⊗ₜ[k] y) →
                ∀ m : X →+ ℤ, m ≠ i + j → m P.twoRho = (i + j) P.twoRho →
                  ((deRhamRestriction (ρ.latticeAmbient L k)
                    (ρ.isClosed_semiInfiniteClosure P L m) ((i + j) P.twoRho)).app
                      (StableSystem.obj (A ⊗ D).obj L)).hom v = 0)
    (wt : (ρ.cohomology P γ).Grading (X →+ ℤ))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) : wt.IsMonoidal := by
  exact isMonoidal_of_part_eq (isMonoidal_weightGrading ρ P γ hG hγ
    (isIntersectionCohomologySystem_of_isDeltaAtBasePoint hG P ρ hdelta) fun A B hA hB =>
      (h A B hA hB).elim fun θ hθ => ⟨θ, fun D hD i j x hx y hy =>
        ⟨μ_mem_of_weights hgrading (biSup_closureWeightPart_eq ρ P γ hG hγ) hθ.1 hx hy rfl,
          hθ.2 D hD i j x hx y hy⟩⟩) hwt

/-- The cups with the determinant classes kill the unit of cohomology. -/
theorem cohomologyCupMap_unit_eq_zero [(ρ.cohomology P γ).Monoidal]
    (hgrading : (ρ.cohomologyGrading P γ).IsMonoidal) (i : Fin ρ.count) :
    ((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)).app (𝟙_ _)).hom
      ((Functor.LaxMonoidal.ε (ρ.cohomology P γ)).hom (1 : k)) = 0 := by
  refine app_unit_eq_zero_of_degree hgrading _ (two_ne_zero (α := ℤ)) fun x _ => ?_
  have hb : ∀ (A : ρ.SatakeCategory P) (e : ℤ),
      ⨆ (b : X →+ ℤ) (_ : b P.twoRho = e), (weightGrading ρ P γ hG hγ).part A b =
        (ρ.cohomologyGrading P γ).part A e := biSup_closureWeightPart_eq ρ P γ hG hγ
  rw [← hb]
  have h := determinantCup_mem_biSup_twoRho ρ P (weightGrading ρ P γ hG hγ) hb i (𝟙_ _) 0 x
    ((closureWeightPart_zero_of_isDeltaAtBasePoint hG P ρ γ hγ hdelta).ge Submodule.mem_top)
  simpa only [AddMonoidHom.zero_apply, zero_add] using h

end SatakePackage.LanglandsSatake.PairingWindows

end
