import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairDegreeZero
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyFibreDual
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyPushDegree
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyPushMinimal

/-!
# The family of convolutions is minimal at the origin

Let a family `K` on pairs of lattices over a one dimensional base be near its fibre over a rational
point zero or a product with the base, and let `K₀`, its inverse image to the fibre shifted by one,
have as its dual the costalks of twisted products: non-zero only at pairs `(g, g h)` of finitely
many pairs of orbits, there in degrees `≥ ⟨2ρ, l + m⟩`.  As convolution is semismall the direct
image `M` by the second projection has no non-zero quasi-coherent submodule and no non-zero
quasi-coherent quotient vanishing off the fibre.

## Main results

* `LanglandsSatake.minimal_of_pairCostalks`
* `LanglandsSatake.exists_minimal_module_of_pairCostalks`: the direct image is a minimal module
  whose fibre, shifted by one, is the convolution.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite DerivedGeometry DerivedCategory

open ClassicalLanglands ClassicalLanglands.ProperComparison

open LanglandsStatement (MatrixRealisation)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (B : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {M M' : ℕ}
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {P : HolonomicPreservation.{w} k} {S : Finset ((X →+ ℤ) × (X →+ ℤ))}

/-- The bound on costalks depends on the costalks alone. -/
theorem hasPairCostalks_of_costalk_iso {K L : Hol.{w} (ambientPair ρ M M')}
    (h : HasPairCostalks ρ B P S K)
    (e : ∀ x : point ⟶ ambientPair ρ M M', Nonempty ((P.holPull x).obj L ≅ (P.holPull x).obj K)) :
    HasPairCostalks ρ B P S L := fun x => by
  obtain ⟨a⟩ := e x
  rcases h x with h | ⟨p, hp, hx, hp'⟩
  · exact Or.inl (h.of_iso a)
  · exact Or.inr ⟨p, hp, hx, @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
      ((holonomicComplexes _).ι.mapIso a.symm) _ hp'⟩

attribute [local instance] smooth_ambientPair

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (hS : ∀ p ∈ S, B.IsDominant p.1 ∧ B.IsDominant p.2)

include hG hS

/-- Costalks of twisted products bound the direct image of the shifted-back complex by `1`. -/
theorem isGE_push_pairSnd_of_shift {L : Hol.{w} (ambientPair ρ M M')}
    (h : HasPairCostalks ρ B P S (L⟦(1 : ℤ)⟧)) :
    ((P.holPush (pairSnd ρ M M')).obj L).obj.IsGE 1 := by
  have h₀ := isGE_push_pairSnd B hG ρ hS h
  have h₁ := @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
    ((holonomicComplexes _).ι.mapIso (((P.holPush (pairSnd ρ M M')).commShiftIso (1 : ℤ)).app L) ≪≫
      ((holonomicComplexes _).ι.commShiftIso (1 : ℤ)).app _) _ h₀
  exact @Triangulated.TStructure.isGE_of_shift _ _ _ _ _ _ _ TStructure.t _ 1 1 0 (by omega) h₁

/-- **Minimality of a family of convolutions at the origin.** -/
theorem minimal_of_pairCostalks {T' T C : SmoothVariety k} (π : T' ⟶ T)
    [IsProper (toSchemeHom π)] (base : T' ⟶ C)
        [SmoothOfRelativeDimension 1 (toSchemeHom (toPoint C))]
    (i : ambientVariety ρ M' ⟶ T) [IsClosedImmersion (toSchemeHom i)] {U : T.obj.left.Opens}
    (hU : ∀ p, p ∈ U ∨ p ∈ Set.range (toSchemeHom i)) (i' : ambientPair ρ M M' ⟶ T')
    (hsq : IsPullback (toSchemeHom i') (toSchemeHom (pairSnd ρ M M')) (toSchemeHom π)
      (toSchemeHom i))
    (z : ambientPair ρ M M' ⟶ point) (s : point ⟶ C)
    (hfib : IsPullback (toSchemeHom i') (toSchemeHom z) (toSchemeHom base) (toSchemeHom s))
    (K : Hol.{w} T')
    (hloc : ∀ x : point ⟶ ambientPair ρ M M', ∃ W : T'.obj.left.Opens,
      pointImage (x ≫ i') ∈ W ∧ (IsZero ((P.holPull (openInclusion T' W)).obj K) ∨
        ∃ (T₁ V : SmoothVariety k) (ι : T₁ ⟶ restrictOpen T' W) (f : T₁ ⟶ V) (K₁ : Hol.{w} V),
          IsClosedImmersion (toSchemeHom ι) ∧
          IsPullback (toSchemeHom f) (toSchemeHom (ι ≫ openInclusion T' W ≫ base))
            (toSchemeHom (toPoint V)) (toSchemeHom (toPoint C)) ∧
          Nonempty ((P.holPull (openInclusion T' W)).obj K ≅
            (P.holPush ι).obj ((P.holPull f).obj K₁))))
    {N : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hN : IsHolonomicDModule N)
    (e : ((P.holPush π).obj K).obj ≅ (singleFunctor _ 0).obj N)
    (hK : HasPairCostalks ρ B P S (((P.holPull i').obj K)⟦(1 : ℤ)⟧))
    (hDK : HasPairCostalks ρ B P S
      ((P.holDual _).obj (op (((P.holPull i').obj K)⟦(1 : ℤ)⟧)))) :
    (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (f : Q ⟶ N), Mono f →
      isQuasicoherentDModule T.obj Q → IsZero (Q.over U) → IsZero Q) ∧
    ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (p : N ⟶ Q), Epi p →
      isQuasicoherentDModule T.obj Q → IsZero (Q.over U) → IsZero Q := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  exact minimal_of_push_fibre_bounds I π i hU i' (pairSnd ρ M M') hsq K hN e
    (isGE_push_pairSnd_of_shift B ρ hG hS hK)
    (isGE_push_pairSnd_of_shift B ρ hG hS (hasPairCostalks_of_costalk_iso B ρ hDK fun x =>
      nonempty_costalk_pull_dual_iso I base i' z s hfib 1 hloc x))

omit [ConnectedSpace (PrimeSpectrum H)] hG hS in
/-- The fibre of the direct image, shifted by one, is the direct image of the fibre. -/
theorem nonempty_pull_push_shift_iso {T' T : SmoothVariety k} (π : T' ⟶ T)
    (i : ambientVariety ρ M' ⟶ T) (i' : ambientPair ρ M M' ⟶ T')
    (hsq : IsPullback (toSchemeHom i') (toSchemeHom (pairSnd ρ M M')) (toSchemeHom π)
      (toSchemeHom i)) (K : Hol.{w} T') :
    Nonempty (((P.holPull i).obj ((P.holPush π).obj K))⟦(1 : ℤ)⟧ ≅
      (P.holPush (pairSnd ρ M M')).obj (((P.holPull i').obj K)⟦(1 : ℤ)⟧)) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨b⟩ := I.operations.baseChange i' (pairSnd ρ M M') π i hsq
  exact ⟨(shiftFunctor _ (1 : ℤ)).mapIso (b.app K) ≪≫
    (((P.holPush (pairSnd ρ M M')).commShiftIso (1 : ℤ)).app _).symm⟩

/-- **The direct image is a minimal module, the convolution at the origin.** If it is in degree
zero off the fibre, it is a module without quasi-coherent submodules and quotients vanishing
there, and the inverse image of it to the fibre, shifted by one, is the module that the direct
image of the shifted fibre is. -/
theorem exists_minimal_module_of_pairCostalks {T' T C : SmoothVariety k} (π : T' ⟶ T)
    [IsProper (toSchemeHom π)] (base : T' ⟶ C)
        [SmoothOfRelativeDimension 1 (toSchemeHom (toPoint C))]
    (i : ambientVariety ρ M' ⟶ T) [IsClosedImmersion (toSchemeHom i)] {U : T.obj.left.Opens}
    [IsAffineHom U.ι] (hU : ∀ p, p ∈ U ∨ p ∈ Set.range (toSchemeHom i))
    (hi : ∀ y, toSchemeHom i y ∉ U) (i' : ambientPair ρ M M' ⟶ T')
    (hsq : IsPullback (toSchemeHom i') (toSchemeHom (pairSnd ρ M M')) (toSchemeHom π)
      (toSchemeHom i))
    (z : ambientPair ρ M M' ⟶ point) (s : point ⟶ C)
    (hfib : IsPullback (toSchemeHom i') (toSchemeHom z) (toSchemeHom base) (toSchemeHom s))
    (K : Hol.{w} T')
    (hloc : ∀ x : point ⟶ ambientPair ρ M M', ∃ W : T'.obj.left.Opens,
      pointImage (x ≫ i') ∈ W ∧ (IsZero ((P.holPull (openInclusion T' W)).obj K) ∨
        ∃ (T₁ V : SmoothVariety k) (ι : T₁ ⟶ restrictOpen T' W) (f : T₁ ⟶ V) (K₁ : Hol.{w} V),
          IsClosedImmersion (toSchemeHom ι) ∧
          IsPullback (toSchemeHom f) (toSchemeHom (ι ≫ openInclusion T' W ≫ base))
            (toSchemeHom (toPoint V)) (toSchemeHom (toPoint C)) ∧
          Nonempty ((P.holPull (openInclusion T' W)).obj K ≅
            (P.holPush ι).obj ((P.holPull f).obj K₁))))
    (hge : ((P.holPull (openInclusion T U)).obj ((P.holPush π).obj K)).obj.IsGE 0)
    (hle : ((P.holPull (openInclusion T U)).obj ((P.holPush π).obj K)).obj.IsLE 0)
    (hK : HasPairCostalks ρ B P S (((P.holPull i').obj K)⟦(1 : ℤ)⟧))
    (hDK : HasPairCostalks ρ B P S
      ((P.holDual _).obj (op (((P.holPull i').obj K)⟦(1 : ℤ)⟧)))) :
    ∃ (N : SheafOfModules.{u} (differentialOperatorSheaf T.obj))
      (N₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient M' k))),
      IsHolonomicDModule N ∧ IsHolonomicDModule N₀ ∧
      Nonempty (((P.holPush π).obj K).obj ≅ (singleFunctor _ 0).obj N) ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (f : Q ⟶ N), Mono f →
        isQuasicoherentDModule T.obj Q → IsZero (Q.over U) → IsZero Q) ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf T.obj)) (p : N ⟶ Q), Epi p →
        isQuasicoherentDModule T.obj Q → IsZero (Q.over U) → IsZero Q) ∧
      Nonempty (((P.holPush (pairSnd ρ M M')).obj (((P.holPull i').obj K)⟦(1 : ℤ)⟧)).obj ≅
        (singleFunctor _ 0).obj N₀) ∧
      Nonempty ((((P.holPull i).obj ((P.holPush π).obj K))⟦(1 : ℤ)⟧).obj ≅
        (singleFunctor _ 0).obj N₀) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_iso_single_push_of_fibre_bounds I π i U hU hi i' (pairSnd ρ M M')
    hsq K hge hle (isGE_push_pairSnd_of_shift B ρ hG hS hK)
    (isGE_push_pairSnd_of_shift B ρ hG hS (hasPairCostalks_of_costalk_iso B ρ hDK fun x =>
      nonempty_costalk_pull_dual_iso I base i' z s hfib 1 hloc x))
  obtain ⟨hsub, hquot⟩ :=
    minimal_of_pairCostalks B ρ hG hS π base i hU i' hsq z s hfib K hloc hN e hK hDK
  obtain ⟨N₀, hN₀, ⟨e₀⟩⟩ := exists_iso_single_push_pairSnd B hG ρ hS hK hDK
  obtain ⟨b⟩ := nonempty_pull_push_shift_iso (P := P) ρ π i i' hsq K
  exact ⟨N, N₀, hN, hN₀, ⟨e⟩, hsub, hquot, ⟨e₀⟩,
    ⟨(holonomicComplexes _).ι.mapIso b ≪≫ e₀⟩⟩

end SatakePackage.LanglandsSatake

end
