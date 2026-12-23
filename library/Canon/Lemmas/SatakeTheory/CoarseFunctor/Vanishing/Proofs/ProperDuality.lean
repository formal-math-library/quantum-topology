import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalDual
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualisingSetup
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.ProperScheme
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.TwistedDetection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ProjectionDuality
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Traces

/-!
# Duality along smooth proper schemes

The stack of a smooth proper scheme has an inverse dualising sheaf: the restriction of the direct
image of the structure sheaf along the diagonal to the diagonal contains the dualising sheaf and has
a dual, so that the dualising sheaf has a dual.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.4, 5.1.

## Main results

* `SatakeTheory.CoarseFunctor.Vanishing.exists_isInverseDualising_schemeStack`: the sheaf.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat InfinityCat.Operators
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor.Vanishing

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y B : Prestack k}

/-- The dual of the dualising sheaf over a prestack equivalent to the point is inverse dualising. -/
theorem isInverseDualising_of_isEquivalence_proj (hY : IsPerfectArtinStack Y)
    (hB : InfinityCat.IsEquivalence B.proj) {f : Y ⟶ B}
    {Γ : ColoursQCoh hm Y ⥤ ColoursQCoh hm B} (adjΓ : pullbackColourMap hm f ⊣ Γ)
    (hΓ : ∀ n n' : ColoursQCoh hm Y, Nonempty (ExactPairing n n') →
      ∃ d, Nonempty (ExactPairing (Γ.obj n) d))
    {E : ColoursQCoh hm Y} {ε : Γ.obj E ⟶ 𝟙_ _}
    (hε : ∀ c, Function.Bijective fun h : c ⟶ E => Γ.map h ≫ ε) {Q : ColoursQCoh hm Y}
    [ExactPairing Q E] : IsInverseDualising Q := by
  let V := pullbackColourMap hm (toPoint B)
  have : V.IsEquivalence := isEquivalence_pullbackColourMap hm (toPoint B) hB
  have h : f ≫ toPoint B = toPoint Y := toPoint_ext _ _
  let a : pullbackColourMap hm (toPoint Y) ⊣ Γ ⋙ V.inv :=
    h ▸ (V.asEquivalence.toAdjunction.comp adjΓ).ofNatIsoLeft
      (pullbackColourMapComp hm f (toPoint B))
  obtain ⟨ε', hε'⟩ := exists_trace_inv V hε
  refine isInverseDualising_of_isPerfectArtinStack a hY (fun n n' hn => ?_) hε'
  obtain ⟨d, ⟨_⟩⟩ := hΓ n n' hn
  exact exists_exactPairing_inv V (Γ.obj n) d

/-- **A smooth scheme with a proper map to the point** has an inverse dualising sheaf with a
dual. -/
theorem exists_isInverseDualising_of_isProperMap {f : Y ⟶ B} (hf : IsProperMap f.hom)
    (hB : InfinityCat.IsEquivalence B.proj) (hBf : IsSchemeAlmostFiniteType B)
    (hYf : IsSchemeAlmostFiniteType Y) (hcl : IsClassical Y)
    (hsm : ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
      (e : (classicalPoints Y.obj).left ⟶ schemePointsNerve X₀),
        IsUnderlyingScheme Y.obj X₀ e ∧ AlgebraicGeometry.Smooth X₀.hom) :
    ∃ Q E : ColoursQCoh hm Y, Nonempty (ExactPairing Q E) ∧ IsInverseDualising Q := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hY := hYf.isPerfectArtinStack
  have hdiag := isDualisable_selfDiagonal_unit hm (forall_mem_coherentObjects_pushforward (k := k))
    f hf hYf hBf hB hcl hsm
  have hcoh (G) (hG) := forall_mem_coherentObjects_pushforward Y B f hYf hBf hf hY.2.1.1
    hBf.isPerfectArtinStack.2.1.1 G hG
  obtain ⟨Γ, adjΓ, Δ, adjΔ, E, ε, hε, τ, hτ⟩ := exists_dualising_setup.{u, u + 1, u + 1} hm f hYf
    hcl hB hY hBf.isPerfectArtinStack hcoh hdiag
  -- the dualising sheaf is a retract of the restriction of the diagonal to itself
  have hE : ∃ Q, Nonempty (ExactPairing E Q) := by
    let d := colourPullback hm (selfDiagonal f)
    obtain ⟨Φ, hΦ, -⟩ := hτ d
    obtain ⟨j⟩ := nonempty_colourPullback_section hm (fibreProduct.lift_snd (𝟙 Y) (𝟙 Y) rfl :
      selfDiagonal f ≫ fibreProduct.snd f f = 𝟙 Y)
    obtain ⟨G, adj, -, -⟩ := exists_pushforward_perfect hm (selfDiagonal f) hY
      (fibreProduct.isPerfectArtinStack hm f f hY hY hBf.isPerfectArtinStack)
    obtain ⟨z, hz⟩ := exists_unitObject (qcohMonoidal hm Y)
    obtain ⟨K', ⟨_⟩⟩ := exists_exactPairing_pushforward_unit hm (selfDiagonal f) adj hz
      (hdiag G ⟨adj⟩ z hz) adjΔ
    let _ := Functor.Monoidal.mapExactPairing d (Δ.obj (𝟙_ _)) K'
    have := isIdempotentComplete_colours hm Y
    let r : Retract (𝟙_ _) (d.obj (Δ.obj (𝟙_ _))) :=
      { i := Functor.LaxMonoidal.ε d ≫ d.map (adjΔ.homEquiv _ _ (Functor.OplaxMonoidal.η d))
        r := adjΔ.counit.app _
        retract := by
          rw [Category.assoc, ← adjΔ.homEquiv_counit, Equiv.symm_apply_apply]
          exact Functor.Monoidal.ε_η d }
    obtain ⟨Q, ⟨a⟩⟩ := exists_exactPairing_of_trace (K' := d.obj K') r Φ hΦ
    exact ⟨Q, ⟨@exactPairingCongrLeft _ _ _ _ _ _ a (j.app E).symm⟩⟩
  obtain ⟨Q, ⟨_⟩⟩ := hE
  let _ := BraidedCategory.exactPairing_swap E Q
  refine ⟨Q, E, ⟨inferInstance⟩, isInverseDualising_of_isEquivalence_proj hY hB (f := f) adjΓ
    (fun n n' hn => ?_) hε⟩
  obtain ⟨G, adj, -, -⟩ := exists_pushforward_perfect hm f hY hBf.isPerfectArtinStack
  obtain ⟨_⟩ := hn
  obtain ⟨V, ⟨_⟩⟩ := exists_exactPairing_pushforward_of_coherent hm f hYf hcl hB adj
    (hcoh G ⟨adj⟩) adjΓ n' n ⟨BraidedCategory.exactPairing_swap n n'⟩
  exact ⟨V, ⟨BraidedCategory.exactPairing_swap V (Γ.obj n)⟩⟩

/-- **The stack of a smooth proper scheme** has an inverse dualising sheaf with a dual. -/
theorem exists_isInverseDualising_schemeStack
    {F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k}
    {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
    (hθ : ∀ Y, IsUniversalMapTo IsDerivedStack (θ.app Y))
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) [AlgebraicGeometry.Smooth X.hom]
    [IsProper X.hom] :
    ∃ Q E : ColoursQCoh hm (F.obj X), Nonempty (ExactPairing Q E) ∧ IsInverseDualising Q := by
  have hcl := isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hθ X)
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨e, he, -⟩ := exists_isUnderlyingScheme_of_schemeOnClassicalPoints _ hcl
  obtain ⟨B, f, hf, hB, hBf⟩ := exists_isProperMap_schemeStack hθ X
  exact exists_isInverseDualising_of_isProperMap hf hB hBf
    (isSchemeAlmostFiniteType_schemeStack (hθ X) hcl) (isClassical_schemeStack (hθ X) hcl)
    ⟨X, e, he, inferInstance⟩

end SatakeTheory.CoarseFunctor.Vanishing
