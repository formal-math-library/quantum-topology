import Canon.LanglandsStatement.Satake.PinnedEquivalence
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.SystemWeights
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.IwahoriDimensions

/-!
# The count of the weights of an irreducible object

Let a pinned equivalence take a representation to an intersection cohomology object `IC_μ`. Then
its weights are among the cocharacters `l` with `t^l` in the closure of the orbit of `t^μ`. These
are finitely many, and the classes of the Schubert variety of `μ` number as many, so the
representation has no more weights than that variety has classes.

## Main results

* `SatakeTheory.grassmannianPoint_mem_closure_of_weightSpace_ne_bot`
* `SatakeTheory.finite_setOf_grassmannianPoint_mem_closure`
* `SatakeTheory.natCard_weightSpace_ne_bot_le`
* `SatakeTheory.exists_natCard_weightSpace_ne_bot_le_sum`: the bound by the classes.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsSatake SatakePackage.LanglandsSatake HopfAlgebra

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : Pinning k H X} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

omit [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
include hG in
/-- **The translations in the closure of an orbit are finitely many.** -/
theorem finite_setOf_grassmannianPoint_mem_closure {N : ℕ} {μ : X →+ ℤ}
    (hne : (ρ.schubertPoints P.toBorelTorus N μ).Nonempty) :
    {l : X →+ ℤ | P.toBorelTorus.grassmannianPoint l ∈
      closure (P.toBorelTorus.arcOrbit μ)}.Finite := by
  refine (ρ.finite_setOf_isBounded_loopPoint hG P.toBorelTorus (N := N)).subset fun l hl => ?_
  obtain ⟨g, hg, he⟩ := ρ.exists_isBounded_of_mem_closure hG P.toBorelTorus hne hl
  exact ρ.isBounded_of_class_eq hG P.toBorelTorus he hg

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {φ : Hd →ₐc[k] AddMonoidAlgebra k (Module.Dual ℤ X)} {e₀ : PointDerivation k Hd}
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [BraidedCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Monoidal]
  {wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ)}
  (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
  {c : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
    (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c φ e₀ S β)
  {V : FDComod k Hd} {μ : X →+ ℤ} (hμ : P.toBorelTorus.IsDominant μ)
  (hV : ρ.IsIntersectionCohomologySystem P.toBorelTorus μ (S.obj V))

include hG hγ hwt hS hμ hV

/-- **The weights of an irreducible object are translations in the closure of its orbit.** -/
theorem grassmannianPoint_mem_closure_of_weightSpace_ne_bot {l : Module.Dual ℤ X}
    (hl : FDComod.weightSpace φ V l ≠ ⊥) :
    P.toBorelTorus.grassmannianPoint l.toAddMonoidHom ∈
      closure (P.toBorelTorus.arcOrbit μ) := by
  refine mem_closure_of_closureWeightPart_ne_bot hG P.toBorelTorus ρ γ hγ hμ hV fun h0 => hl ?_
  rw [← hS.map_weight V l]
  exact (congrArg (Submodule.map (β.hom.app V).hom) ((hwt _ _).trans h0)).trans
    (Submodule.map_bot _)

/-- **An irreducible object has no more weights than its orbit closure has translations.** -/
theorem natCard_weightSpace_ne_bot_le :
    Nat.card {l : Module.Dual ℤ X // FDComod.weightSpace φ V l ≠ ⊥} ≤
      Nat.card {l : X →+ ℤ //
        P.toBorelTorus.grassmannianPoint l ∈ closure (P.toBorelTorus.arcOrbit μ)} := by
  obtain ⟨N, hN⟩ := hV
  have : Finite {l : X →+ ℤ //
      P.toBorelTorus.grassmannianPoint l ∈ closure (P.toBorelTorus.arcOrbit μ)} :=
    (finite_setOf_grassmannianPoint_mem_closure hG
      ((ρ.schubertPoints_nonempty_iff P.toBorelTorus).2 (hN N le_rfl).1)).to_subtype
  exact Nat.card_le_card_of_injective
    (fun l => (⟨l.1.toAddMonoidHom,
      grassmannianPoint_mem_closure_of_weightSpace_ne_bot hG hγ hwt hS hμ
        ⟨N, hN⟩ l.2⟩ : {l : X →+ ℤ //
          P.toBorelTorus.grassmannianPoint l ∈ closure (P.toBorelTorus.arcOrbit μ)}))
    fun _ _ h => Subtype.ext (LinearMap.toAddMonoidHom_injective (congrArg Subtype.val h))

/-- **An irreducible object has no more weights than its Schubert variety has classes**, at any
level where that variety has a point. -/
theorem exists_natCard_weightSpace_ne_bot_le_sum {N : ℕ}
    (hne : (ρ.schubertPoints P.toBorelTorus N μ).Nonempty)
    (hZ : IsClosed (ρ.schubertVariety P.toBorelTorus N μ)) :
    ∃ s : Finset ℕ, Nat.card {l : Module.Dual ℤ X // FDComod.weightSpace φ V l ≠ ⊥} ≤
      ∑ a ∈ s, Module.finrank k (Paired.closedCohomology (ρ.latticeAmbient N k) hZ a) := by
  obtain ⟨-, s, -, hs⟩ :=
    exists_sum_finrank_closedCohomology_schubertVariety hG P.toBorelTorus ρ hμ hne hZ
  exact ⟨s, (natCard_weightSpace_ne_bot_le hG hγ hwt hS hμ hV).trans hs.ge⟩

end SatakePackage.SatakeTheory

end
