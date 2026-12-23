import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.Cocharacters
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.Layers
import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.LanglandsStatement.Satake.IntersectionCohomology

/-!
# Cocharacters whose lowest class reaches

A cocharacter `μ` reaches when from some level on the classes of lowest degree of `IC_μ` reach
the classes with supports in its Schubert variety, with values in the structure sheaf of the
dimension of the level there: composition with them gives every Borel–Moore class of `Gr^{≤μ}`.
When the minimal cocharacters reach and reaching survives the addition of quasi-minuscule ones,
any finite set in one class modulo the coroots is dominated by a cocharacter that reaches.

## Main definitions

* `SatakeTheory.ReachesSchubert`

## Main results

* `SatakeTheory.exists_reachesSchubert`
* `SatakeTheory.reachesSchubert_of_line`: a cocharacter reaches as soon as its lowest class maps to
  a line of classes spanned by one that reaches.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake HopfAlgebra

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : BorelTorus k H X)

/-- From some level on the classes of lowest degree of `IC_μ` reach the classes with supports in
the Schubert variety. -/
def ReachesSchubert (μ : X →+ ℤ) : Prop :=
  ∃ N₀, ∀ N, N₀ ≤ N →
    ∀ (n : ℕ) (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))),
      ρ.IsIntersectionCohomology P N μ A →
      ρ.schubertVariety P N μ ⊆ dimensionLocus (ρ.latticeAmbient N k) n →
      ∀ (s : ℕ) (v : Ext (structureModuleOfDim (ρ.latticeAmbient N k) n) A s),
        (s : ℤ) + μ P.twoRho = n → v ≠ 0 →
        Reaches (isClosed_closure (s := ρ.schubertPoints P N μ)).isLocallyClosed v
          (structureModuleOfDim (ρ.latticeAmbient N k) n)

variable {ρ P}

/-- **A cocharacter reaches as soon as its lowest class maps to a line spanned by one that
reaches.** -/
theorem reachesSchubert_of_line {μ : X →+ ℤ} (N₀ : ℕ)
    (h : ∀ N, N₀ ≤ N →
      ∀ (n : ℕ) (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))),
        ρ.IsIntersectionCohomology P N μ A →
        ρ.schubertVariety P N μ ⊆ dimensionLocus (ρ.latticeAmbient N k) n →
        ∀ s : ℕ, (s : ℤ) + μ P.twoRho = n →
          ∃ (C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) (f : A ⟶ C)
            (w : Ext (structureModuleOfDim (ρ.latticeAmbient N k) n) C s),
            Reaches (isClosed_closure (s := ρ.schubertPoints P N μ)).isLocallyClosed w
              (structureModuleOfDim (ρ.latticeAmbient N k) n) ∧
            Module.finrank k (Ext (structureModuleOfDim (ρ.latticeAmbient N k) n) C s) = 1 ∧
            ∀ v : Ext (structureModuleOfDim (ρ.latticeAmbient N k) n) A s, v ≠ 0 →
              v.comp (Ext.mk₀ f) (add_zero s) ≠ 0) :
    ReachesSchubert ρ P μ :=
  ⟨N₀, fun N hN n A hA hn s v hs hv => (h N hN n A hA hn s hs).elim fun _ h₁ =>
    h₁.elim fun f h₂ => h₂.elim fun _ h₃ =>
      Reaches.of_line (k := k) (f := f) h₃.1 (h₃.2.2 v hv) h₃.2.1⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)

include hG in
/-- **Reaching cocharacters are cofinal.** -/
theorem exists_reachesSchubert
    (hbase : ∀ μ₀, P.IsDominant μ₀ →
      (∀ l, P.IsDominant l → P.DominanceLE l μ₀ → l = μ₀) → ReachesSchubert ρ P μ₀)
    (hstep : ∀ θ μ, θ ≠ 0 → P.IsDominant θ → P.DominanceLE 0 θ →
      (∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) →
      P.IsDominant μ → ReachesSchubert ρ P μ → ReachesSchubert ρ P (θ + μ))
    {m : X →+ ℤ} (hm : P.IsDominant m) (F : Finset (X →+ ℤ))
    (hF : ∀ y ∈ F, y - m ∈ AddSubgroup.closure P.positiveCoroots) :
    ∃ μ, P.IsDominant μ ∧ ReachesSchubert ρ P μ ∧ P.DominanceLE m μ ∧
      ∀ y ∈ F, P.DominanceLE y μ :=
  exists_dominanceLE_of_induction P hG (ReachesSchubert ρ P) hbase hstep hm F hF

end SatakeTheory

end
