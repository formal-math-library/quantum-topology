import Canon.Lemmas.MainEquivalence.HighestParts.CoefficientAlgebra
import Canon.Lemmas.MainEquivalence.HighestParts.Exactness
import Canon.Lemmas.MainEquivalence.HighestParts.Extension
import Canon.Lemmas.MainEquivalence.HighestParts.Twists

/-!
# The coefficients of the highest parts

Let `M` be the Levi subgroup of a dominant one-parameter group of a reductive group. The highest
parts of representations of the group are the representations of a monoid with group `M`, and each
map between them comes from a map of representations of the group.

## Main results

* `MainEquivalence.HighestPart.exists_coefficients_of_character`: the monoid, for a given character.
* `MainEquivalence.HighestPart.exists_coefficients`: the monoid.
-/

open CategoryTheory MonoidalCategory HopfAlgebra FDComod SatakeTheory.Parabolic

noncomputable section

universe u

namespace MainEquivalence.HighestPart

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {A L : Type u} [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L]
  {l : X →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] L}
  {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}
  [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Module.Finite ℤ X] {T : BorelTorus k H X}
  (hH : IsReductive k H) (hl : T.IsDominant l) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))

include hH hD

/-- **The highest parts are the representations of a monoid**, if each irreducible representation of
the Levi subgroup is a highest part up to a power of a character that is one, too.  The Levi
subgroup is the part of the monoid where this character is invertible. -/
theorem exists_coefficients_of_character (hL : IsReductive k L) {χ : L} (hχ : IsGroupLikeElem k χ)
    (h : (∃ (V : _) (f : characterObj χ hχ ⟶ D.functor.obj V),
      Function.Injective (Hom.toLinearMap f)) ∧ ∀ U : FDComod k L, Simple U →
        ∃ (n : ℕ) (V : _) (f : U ⊗ characterObj (χ ^ n) hχ.pow ⟶ D.functor.obj V),
          Function.Injective (Hom.toLinearMap f)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Bialgebra k S) (i : S →ₐc[k] L) (g : S)
      (F : (levelRepresentations
        ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory ⥤ FDComod k S)
      (_ : F.Braided) (e : F ⋙ corestrict i.toCoalgHom ≅ D.functor),
      Function.Injective i ∧ i g = χ ∧ IsGroupLikeElem k g ∧
      (∀ h : L, ∃ (n : ℕ) (a : S), i a = h * i g ^ n) ∧ F.Full ∧ F.EssSurj ∧
      NatTrans.IsMonoidal e.hom := by
  obtain ⟨⟨V, f, hf⟩, h⟩ := h
  have := hD.finiteType
  have := hD.connectedSpace
  have := full hH hD D
  have hs (M : FDComod k L) : IsActSemisimple M := hL.isActSemisimple M
  obtain ⟨S, _, _, i, F, _, e, hi, he, hr, hF, hF'⟩ :=
    exists_full_essSurj_corestrict D.functor hs (exists_fac D)
  have hg : χ ∈ coeffAlgebra D.functor := Submodule.mem_iSup_of_mem V
    (SatakeCategory.coeffSpan_le_of_injective f hf (mem_coeffSpan_characterObj hχ))
  obtain ⟨g, rfl⟩ := hr.ge hg
  refine ⟨S, _, _, i, g, F, _, e, hi, rfl, isGroupLikeElem_of_injective hi hχ, fun a => ?_, hF, hF',
    he⟩
  obtain ⟨n, hn⟩ := exists_mul_pow_mem_coeffAlgebra D.functor hs hχ hg h a
  obtain ⟨b, hb⟩ := hr.ge hn
  exact ⟨n, b, hb⟩

include hl

/-- **The highest parts are the representations of a monoid**, of which the Levi subgroup is the
part where a character is invertible. -/
theorem exists_coefficients (hL : IsReductive k L) [ConnectedSpace (PrimeSpectrum L)] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Bialgebra k S) (i : S →ₐc[k] L) (g : S)
      (F : (levelRepresentations
        ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory ⥤ FDComod k S)
      (_ : F.Braided) (e : F ⋙ corestrict i.toCoalgHom ≅ D.functor),
      Function.Injective i ∧ IsGroupLikeElem k g ∧
      (∀ h : L, ∃ (n : ℕ) (a : S), i a = h * i g ^ n) ∧ F.Full ∧ F.EssSurj ∧
      NatTrans.IsMonoidal e.hom := by
  obtain ⟨_, hχ, h⟩ := exists_character hH hl hD D
  obtain ⟨S, _, _, i, g, F, _, e, hi, -, h⟩ := exists_coefficients_of_character hH hD D hL hχ h
  exact ⟨S, _, _, i, g, F, _, e, hi, h⟩

end MainEquivalence.HighestPart

end
