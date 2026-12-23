import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateInstance
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.ProductMembers
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.ProductSupport

/-!
# Classes of a product reach when those of its twisted product do

For large levels the member of `A ⊗ B` is the direct image of the twisted product of the members of
`A` and `B` along the second projection, whose classes are classes of the twisted product. So when
the non-zero classes of lowest degree of twisted products of `IC_θ` and `IC_μ` reach the classes
with supports in the closure of the twisted pairs, those of the members of `A ⊗ B` reach the
classes with supports in the Schubert variety of `θ + μ`.

## Main results

* `SatakeTheory.TwistedProductReaches`: the classes upstairs reach.
* `SatakeTheory.exists_reaches_member_tensor`
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.Abelian
  AlgebraicGeometry DerivedCategory DerivedGeometry HopfAlgebra ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt smooth_ambientPair

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : BorelTorus k H X)

/-- In large levels the non-zero classes of lowest degree of the twisted products of `IC_θ` and
`IC_μ` reach the classes with supports in the closure of the twisted pairs. -/
structure TwistedProductReaches (θ μ : X →+ ℤ) : Prop where
  exists_reaches : ∃ n₀, ∀ a N, n₀ ≤ a → n₀ ≤ N →
    ∀ (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
      (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))),
      ρ.IsIntersectionCohomology P (a + N) θ A → ρ.IsIntersectionCohomology P a μ B →
      ∀ e n : ℕ, ρ.schubertVariety P (a + N) θ ⊆ dimensionLocus (ρ.latticeAmbient (a + N) k) e →
        ρ.schubertVariety P (a + N) (θ + μ) ⊆ dimensionLocus (ρ.latticeAmbient (a + N) k) n →
        ∀ s : ℕ, (s : ℤ) + (θ + μ) P.twoRho = n →
          ∀ v : Ext (structureModuleOfDim
              (ρ.latticeAmbient (a + N) k ⨯ ρ.latticeAmbient (a + N) k) (e + n))
              (((twistedProduct ρ a (a + N)).obj A).obj B) (s + e), v ≠ 0 →
            Reaches (isClosed_closure
                (s := pairPoints ρ P (a + N) (a + N) θ μ)).isLocallyClosed v
              (structureModuleOfDim
                (ρ.latticeAmbient (a + N) k ⨯ ρ.latticeAmbient (a + N) k) (e + n))

variable {ρ P} [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)

include hG in
/-- The closure of the twisted pairs lies in the part of the sum of the dimensions. -/
theorem closure_pairPoints_subset_dimensionLocus {θ μ : X →+ ℤ} (hθ : P.IsDominant θ)
    (hμ : P.IsDominant μ) {b e n : ℕ} (hb : ρ.IsBounded b (P.loopPoint (θ + μ)))
    (he : ρ.schubertVariety P b θ ⊆ dimensionLocus (ρ.latticeAmbient b k) e)
    (hn : ρ.schubertVariety P b (θ + μ) ⊆ dimensionLocus (ρ.latticeAmbient b k) n) :
    closure (pairPoints ρ P b b θ μ) ⊆
      dimensionLocus (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k) (e + n) := by
  refine closure_minimal ?_ (Semipurity.isClosed_dimensionLocus _)
  rintro x hx
  have hfst := he (fst_mem_schubertVariety_of_mem_closure_pairPoints P ρ (subset_closure hx))
  obtain ⟨⟨g, h⟩, ⟨-, hgh, hg, hh⟩, rfl⟩ := hx
  refine mem_dimensionLocus_prod hfst ?_
  have hne : (ρ.schubertPoints P b (θ + μ)).Nonempty :=
    ⟨_, P.loopPoint (θ + μ), ⟨hb, 1, by simp⟩, rfl⟩
  refine hn ?_
  rw [show (prod.snd : ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k ⟶ _).left
      ((prod.lift (ρ.loopPoint b g) (ρ.loopPoint b (g * h))).left.base
        (IsLocalRing.closedPoint k)) = ρ.loopClosedPoint b (g * h) from
    congrArg (fun f => f.left.base (IsLocalRing.closedPoint k))
      (prod.lift_snd (ρ.loopPoint b g) (ρ.loopPoint b (g * h)))]
  rw [schubertVariety_eq_closure_levelPoints hG P ρ hne]
  exact subset_closure ⟨g * h, ⟨hgh, mul_mem_closure_arcOrbit_add hG P hθ hμ hg hh⟩, rfl⟩

variable [MonoidalCategory (ρ.SatakeCategory P)]

include hG in
/-- **The members of a product reach when twisted products do.** -/
theorem exists_reaches_member_tensor (hM : ρ.HasConvolutionMembers P) {θ μ : X →+ ℤ}
    (hθ : P.IsDominant θ) (hμ : P.IsDominant μ) (h : TwistedProductReaches ρ P θ μ)
    {A B : ρ.SatakeCategory P} (hA : ρ.IsIntersectionCohomologySystem P θ A)
    (hB : ρ.IsIntersectionCohomologySystem P μ B) :
    ∃ N₂, ∀ b, N₂ ≤ b → ∀ n : ℕ,
      ρ.schubertVariety P b (θ + μ) ⊆ dimensionLocus (ρ.latticeAmbient b k) n →
      ∀ s : ℕ, (s : ℤ) + (θ + μ) P.twoRho = n →
        ∀ w : Ext (structureModuleOfDim (ρ.latticeAmbient b k) n)
            (StableSystem.obj (A ⊗ B).obj b) s, w ≠ 0 →
          Reaches (isClosed_closure (s := ρ.schubertPoints P b (θ + μ))).isLocallyClosed w
            (structureModuleOfDim (ρ.latticeAmbient b k) n) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨mA, hA⟩ := hA
  obtain ⟨mB, hB⟩ := hB
  obtain ⟨n₁, h₁⟩ := exists_push_twistedProduct_iso_member hG hM A B
  obtain ⟨n₂, h₂⟩ := h
  refine ⟨2 * (mA + mB + n₁ + n₂), fun b hb n hn s hs w hw => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = mA + mB + n₁ + n₂ := ⟨_, rfl⟩
  obtain ⟨N, rfl⟩ : ∃ N, b = a + N := Nat.exists_eq_add_of_le (by omega)
  have hA' := hA (a + N) (by omega)
  have hB' := hB a (by omega)
  have hbθ : ρ.IsBounded N (P.loopPoint θ) := (hA N (by omega)).1
  obtain ⟨e, he⟩ := exists_schubertVariety_subset_dimensionLocus hG P ρ hθ hA'.1
  have hbsum : ρ.IsBounded (a + N) (P.loopPoint (θ + μ)) := by
    rw [P.loopPoint_add, add_comm a N]
    exact isBounded_mul ρ hbθ hB'.1
  obtain ⟨hT, hC⟩ := h₁ a N (by omega) (by omega)
  exact (exists_addEquiv_reaches_pairSnd hG P ρ hθ hμ hbθ hB'.1 hT hC
    (isZero_stalkAb_twistedProduct hG P ρ hθ hμ hbθ hB'.1 hA' hB')
    (closure_pairPoints_subset_dimensionLocus hG hθ hμ hbsum he hn) hn s).reaches
      (h₂ a N (by omega) (by omega) _ _ hA' hB' e n he hn s hs) w hw

end SatakePackage.SatakeTheory

end
