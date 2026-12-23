import Canon.Lemmas.MainEquivalence.Contraction.Proofs.CarriedBelow
import Canon.Lemmas.MainEquivalence.DeepBundles.TypeParts
import Canon.Lemmas.MainEquivalence.DeepCoweights.DeepTypes
import Canon.Lemmas.MainEquivalence.Reducible.EdgeTypes
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.DeepReflections

/-!
# Half-twisted crystals at deep strata

A sequence of deep types cuts the stack of bundles along strata whose degrees `q - m μ` grow into
the centre of a Levi subgroup.  All but finitely many of these cuts have the properties that reduce
crystals on the stack of bundles to crystals on that of the Levi subgroup.

## Main results

* `HopfAlgebra.CellDatum.DeepTypes.eventually_exists_triangle`: the crystals that vanish below a
  stratum are reflective.
* `HopfAlgebra.CellDatum.DeepTypes.eventually_hasNoConstantTerm`: crystals carried by the bundles
  below a stratum.
* `HopfAlgebra.CellDatum.DeepTypes.eventually_nonempty_iso`: bundles that do not lie below a
  stratum.
* `HopfAlgebra.CellDatum.DeepTypes.eventually_exists_pullHalfTwisted_iso`: crystals extend from the
  bundles for the Levi subgroup.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands CurveField DerivedGeometry Filter LanglandsTheory.BunPicard
open LanglandsStatement MainEquivalence Pretriangulated SatakeTheory.MainEquivalence
open SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open SatakeTheory (StableHomotopy)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace HopfAlgebra.CellDatum.DeepTypes

/-- The values of `q - m μ` at the simple roots are bounded below for all `m`. -/
theorem exists_forall_le_apply_root {k H Λ : Type u} {ι Y : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι Λ Y}
    {b : D.P.Base} {μ : Λ →+ ℤ} {j₀ : b.support} (h₀ : μ (D.P.root j₀) < 0)
    (h : ∀ j : b.support, j ≠ j₀ → μ (D.P.root j) = 0) (q : Λ →+ ℤ) :
    ∃ c : ℤ, 0 ≤ c ∧ ∀ m : ℕ, ∀ i ∈ b.support, -c ≤ (q - m • μ) (D.P.root i) := by
  refine ⟨∑ i : b.support, |q (D.P.root i)|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun m i hi ↦ ?_⟩
  have h₁ : |q (D.P.root i)| ≤ _ := Finset.single_le_sum (f := fun i : b.support ↦
    |q (D.P.root i)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ⟨i, hi⟩)
  have h₂ : m • μ (D.P.root i) ≤ 0 := nsmul_nonpos (by
    obtain hj | hj := eq_or_ne (⟨i, hi⟩ : b.support) j₀
    · rw [show i = j₀ from congrArg Subtype.val hj]
      exact h₀.le
    · exact (h _ hj).le) m
  have h₃ := neg_abs_le (q (D.P.root i))
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply]
  linarith

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {q μ : Λ →+ ℤ} {j₀ : b.support}
  (θ : DeepTypes V q μ j₀) [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))

include hψ hδ

/-- **The half-twisted crystals that vanish below a deep stratum** are reflective. -/
theorem eventually_exists_triangle (R : RootDecomposition D.torus D.P)
    (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))) :
    ∀ᶠ m in atTop, ∀ F' : StableHomotopy (isStableCategory_halfTwisted L),
      let 𝒪 := vanishingHalfTwisted L (θ.below C δ (genus k F) m)
      ∃ (A T : StableHomotopy (isStableCategory_halfTwisted L)) (a : A ⟶ F') (r : F' ⟶ T)
        (d : T ⟶ A⟦(1 : ℤ)⟧), Triangle.mk a r d ∈ distTriang _ ∧ 𝒪 T ∧ 𝒪.leftOrthogonal A := by
  obtain ⟨N, hN⟩ := exists_forall_reflection R V hψ hδ (C := C)
  exact (θ.eventually_le_sum_bound N).mono fun m hm ↦ hN _ hm L

variable (h₀ : μ (D.P.root j₀) < 0) (h : ∀ j : b.support, j ≠ j₀ → μ (D.P.root j) = 0)

include h₀ h

/-- **Crystals carried by the bundles below a deep stratum** have no constant term at the bundles
for the Levi subgroup that have the degree of the stratum. -/
theorem eventually_hasNoConstantTerm [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hH : IsReductive k H) {P : BorelTorus k H Λ} (hD : D.torus = P.torus) (hμ : P.IsDominant μ)
    {R : RootDecomposition P.torus D.P}
    (hR : leviBorelTorus hH (R.toBorelTorus P.isMaximalTorus b) μ = leviBorelTorus hH P μ)
    (L : StackLine (bunStack X P.ambientGroup)) :
    ∀ᶠ m : ℕ in atTop, ∀ A : StableHomotopy (isStableCategory_halfTwisted L),
      (vanishingHalfTwisted L (θ.below C δ (genus k F) m)).leftOrthogonal A →
        ∀ (M : BunPoint X (leviGroup (innerAction P.torus) μ)) [Algebra.Smooth k M.algebra],
          HasBorelDegree (leviBorelTorus hH P μ) M (q - m • μ) →
            HasNoConstantTerm P.torus μ A M := by
  obtain ⟨c, hc, hc'⟩ := exists_forall_le_apply_root h₀ h q
  obtain ⟨N, hN⟩ := exists_forall_hasNoConstantTerm V hψ hδ (J := {j₀}) (l := μ) (by simpa)
    (fun j hj ↦ h j hj) hH hD hμ hR hc (C := C)
  refine (θ.eventually_le_sum N).mono fun m hm A hA M _ hM ↦ hN (θ.type m) hm (hc' m)
    (fun i ↦ ?_) (fun i hi ↦ ?_) j₀ rfl (fun B f hB ↦ hA f fun y hy ↦ hB y ?_) M hM
  · simpa using θ.le_type m i
  · rw [Set.mem_singleton_iff.1 hi, θ.type_self]
    simp
  · exact θ.bound_self m ▸ hy j₀

/-- **Bundles of the type of a deep stratum** that do not lie below it come from the Borel subgroup
of the Levi subgroup. -/
theorem eventually_nonempty_iso (hH : IsReductive k H) {P : BorelTorus k H Λ}
    (hD : D.torus = P.torus) (hμ : P.IsDominant μ) {R : RootDecomposition P.torus D.P}
    (hR : leviBorelTorus hH (R.toBorelTorus P.isMaximalTorus b) μ = leviBorelTorus hH P μ) :
    ∀ᶠ m : ℕ in atTop, ∀ {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel},
      (∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) → ∀ {T : BunPoint X P.torusGroup},
      (∀ χ, HasFibreDegree (T.torsor.associatedBundle (FDComod.character k χ)) ((q - m • μ) χ)) →
      ∀ E : BundlesOfType X (groupMap r) T, Function.Bijective (algebraMap k E.right.algebra) →
        ¬ θ.below C δ (genus k F) m ((inducedFunctor X P.borelInclusion).obj E.right) →
          ∃ W : BunPoint X (leviBorelTorus hH P μ).borelGroup, Nonempty
            (E.right ≅ (inducedFunctor X (groupMap (leviBorelInclusion P hH μ))).obj W) := by
  classical
  obtain ⟨c, hc, hc'⟩ := exists_forall_le_apply_root h₀ h q
  obtain ⟨_, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨N, hN⟩ := exists_forall_nonempty_iso_of_isDominant V hψ hδ (J := {j₀}) (l := μ) (by simpa)
    (fun j hj ↦ h j hj) (κ := Fin.elim0) (χ := Fin.elim0) (fun a ↦ a.elim0) (fun a ↦ a.elim0) hH hD
      hμ hR hρ (s := leviBorelInclusion P hH μ) (fun _ ↦ rfl) hc (C := C)
  refine (θ.eventually_le_sum N).mono fun m hm r hr T hT E hE hE' ↦ ?_
  obtain rfl : r = ρ := BialgHom.coe_toAlgHom_injective <|
    AlgHom.ext fun f ↦ hinj ((hr f).trans (hρ f).symm)
  refine hN (θ.type m) hm hT (hc' m) (fun i ↦ ?_) (fun i hi ↦ ?_) (U := θ.below C δ (genus k F) m)
    (fun e he hdeg hU j hj hj' ↦ hU fun i ↦ ?_) E hE hE'
  · simpa using θ.le_type m i
  · rw [Set.mem_singleton_iff.1 hi, θ.type_self]
    simp
  · obtain rfl | hi := eq_or_ne i j₀
    · rw [θ.bound_self]
      exact Set.mem_singleton_iff.1 hj ▸ hj'
    · exact θ.bound_of_ne m hi ▸ hdeg.weight_le i

variable {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

include hκ hκχ

/-- **Half-twisted crystals extend from the bundles for the Levi subgroup** that have the type of a
deep stratum to crystals that vanish below the stratum. -/
theorem eventually_exists_pullHalfTwisted_iso (R : RootDecomposition D.torus D.P)
    {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
    {L' : StackLine (bunStack X (leviGroup (innerAction D.torus) (-μ)))}
    (e : (L'.pullback (bunStackMap X (parabolicToLevi (innerAction D.torus) (-μ)))).Iso
      (L.pullback (bunStackMap X (parabolicInclusion (innerAction D.torus) (-μ))))) :
    ∀ᶠ m in atTop, ∀ (hT : ∀ {a b : (bunStack X (leviGroup (innerAction D.torus) μ)).obj},
        (a ⟶ b) → θ.levi C δ (genus k F) m κ χ a → θ.levi C δ (genus k F) m κ χ b),
      let j := (restrictPointsι _ (θ.levi C δ (genus k F) m κ χ) hT).comp
        (bunStackMap X (leviInclusion (innerAction D.torus) μ))
      ∀ K : StableHomotopy (isStableCategory_halfTwisted (L.pullback j)),
        ∃ A, vanishingHalfTwisted L (θ.below C δ (genus k F) m) A ∧
          Nonempty ((pullHalfTwisted j (.refl _)).obj A ≅ K) ∧
          ∀ A', vanishingHalfTwisted L (θ.below C δ (genus k F) m) A' →
            Function.Bijective ((pullHalfTwisted j (.refl (L.pullback _))).map : (A' ⟶ A) → _) := by
  obtain ⟨N, hN⟩ := exists_pullHalfTwisted_iso_of_hasLeviType R V hψ hδ (J := {j₀}) (l := μ)
    (by simpa) (fun j hj ↦ h j hj) hκ hκχ (C := C)
  refine (θ.eventually_le_sum N).mono fun m hm hT K ↦ hN (θ.type m) _ hm e
    (θ.isOpenPart_below C δ _ m) (fun x hx hdeg ↦ ⟨fun hU j hj hj' ↦ hU fun i ↦ ?_,
      fun hU hx ↦ hU j₀ rfl ?_⟩) hT (fun W ↦ .rfl) K
  · obtain rfl | hi := eq_or_ne i j₀
    · rw [θ.bound_self]
      exact Set.mem_singleton_iff.1 hj ▸ hj'
    · exact θ.bound_of_ne m hi ▸ hdeg.weight_le i
  · exact θ.bound_self m ▸ hx j₀

end HopfAlgebra.CellDatum.DeepTypes

end
