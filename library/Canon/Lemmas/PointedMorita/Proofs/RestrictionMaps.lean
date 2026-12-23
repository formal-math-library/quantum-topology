import Canon.Lemmas.InfinityCat.MapsOver
import Canon.Lemmas.PointedMorita.Proofs.PointwiseFamilies

/-!
# Restriction as an equivalence of infinity-categories of maps

## Main results

* `InfinityCat.Operators.isEquivalence_mapsOverMap`: if maps to symmetric monoidal
  infinity-categories extend along `f`, uniquely up to equivalence, then restriction along `f` is an
  equivalence of the infinity-categories of maps.
-/

universe u

open CategoryTheory SSet

noncomputable section

namespace InfinityCat.Operators

/-- **Restriction is an equivalence if maps extend uniquely.**  Let `𝒞` be a class of symmetric
monoidal infinity-categories that contains the pointwise structures of its members, and let `P` and
`Q` be sets of maps out of `X` and out of `W` over pointed finite sets that are tested pointwise.
If for every member of `𝒞` the maps in `Q` extend along `f : W ⟶ X` to maps in `P`, uniquely up to
equivalence over pointed finite sets, then restriction along `f` is an equivalence. -/
theorem isEquivalence_mapsOverMap {W X : SSet.{u}} {f : W ⟶ X} {p : X ⟶ NFin.{u}}
    {p' : W ⟶ NFin.{u}} (hp : f ≫ p = p') (𝒞 : Set SymmetricMonoidalInfinityCategory.{u})
    (h𝒞 : ∀ C ∈ 𝒞, ∀ K, pointwise C K ∈ 𝒞)
    (P : ∀ C : SymmetricMonoidalInfinityCategory.{u}, Set (X ⟶ C.total))
    (Q : ∀ C : SymmetricMonoidalInfinityCategory.{u}, Set (W ⟶ C.total))
    (hP : ∀ C ∈ 𝒞, ∀ (K : SSet.{u}) (φ : X ⟶ (pointwise C K).total), φ ≫ (pointwise C K).proj = p →
      (φ ∈ P _ ↔ ∀ k, φ ≫ pointwiseEvalMap C K k ∈ P C))
    (hQ : ∀ C ∈ 𝒞, ∀ (K : SSet.{u}) (φ : W ⟶ (pointwise C K).total),
      φ ≫ (pointwise C K).proj = p' → (∀ k, φ ≫ pointwiseEvalMap C K k ∈ Q C) → φ ∈ Q _)
    (hPQ : ∀ C ∈ 𝒞, ∀ φ ∈ P C, f ≫ φ ∈ Q C)
    (ex : ∀ C ∈ 𝒞, ∀ ψ ∈ Q C, ψ ≫ C.proj = p' →
      ∃ φ ∈ P C, φ ≫ C.proj = p ∧ AreNaturallyEquivalentOver C.proj (f ≫ φ) ψ)
    (uniq : ∀ C ∈ 𝒞, ∀ φ ∈ P C, ∀ φ' ∈ P C, φ ≫ C.proj = p → φ' ≫ C.proj = p →
      AreNaturallyEquivalentOver C.proj (f ≫ φ) (f ≫ φ') → AreNaturallyEquivalentOver C.proj φ φ')
    (C : SymmetricMonoidalInfinityCategory.{u}) (hC : C ∈ 𝒞) :
    IsEquivalence (mapsOverMap f (𝟙 C.total) hp (Category.id_comp C.proj) (A := P C) (A' := Q C)
      (hPQ C hC)) := by
  subst hp
  obtain ⟨R, hR, hRe⟩ := exists_isEquivalence_restriction f p 𝒞 h𝒞 (fun C φ => φ ∈ P C)
    (fun C φ => φ ∈ Q C) hP hQ (fun C hC φ _ => hPQ C hC φ) (fun C hC ψ hψ hψQ => by
      obtain ⟨φ, hφP, hφ, h⟩ := ex C hC ψ hψQ hψ
      exact ⟨φ, hφ, hφP, h⟩) (fun C hC φ φ' hφ hφ' hφP hφP' => uniq C hC φ hφP φ' hφP' hφ hφ') C hC
  have h : ihomMap f (𝟙 C.total) = (MonoidalClosed.pre f).app C.total := by
    rw [ihomMap, CategoryTheory.Functor.map_id, Category.comp_id]
  exact (congrArg IsEquivalence ((cancel_mono (mapsOver (f ≫ p) C.proj (Q C)).ι).1
    ((congrArg ((mapsOver p C.proj (P C)).ι ≫ ·) h).trans hR.symm))).mpr hRe

end InfinityCat.Operators
