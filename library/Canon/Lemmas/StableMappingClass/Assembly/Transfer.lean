/-
From bijections on the homology of stabilisers to isomorphisms for induced homomorphisms.
-/
import Canon.Lemmas.StableMappingClass.Boundaries.Comparison

/-!
# Transferring homology isomorphisms along markings

A homomorphism of groups which markings turn into a homomorphism inducing bijections on integral
homology induces isomorphisms on integral homology.

## Main results

* `StableMappingClass.Assembly.isIso_map_of_bijective`: bijections are isomorphisms.
* `StableMappingClass.Assembly.isIso_map_of_intertwine`: the transfer.
-/

open CategoryTheory

namespace StableMappingClass.Assembly

open GroupStability groupHomology Boundaries

noncomputable section

variable {L G L' G' : Type} [Group L] [Group G] [Group L'] [Group G']

/-- A homomorphism that induces a bijection on integral homology induces an isomorphism. -/
theorem isIso_map_of_bijective (φ : L →* G) (i : ℕ)
    (h : Function.Bijective (trivialMap φ i)) :
    IsIso (groupHomology.map (A := Rep.trivial ℤ L ℤ) (B := Rep.trivial ℤ G ℤ) φ (𝟙 _) i) := by
  rw [show groupHomology.map (A := Rep.trivial ℤ L ℤ) (B := Rep.trivial ℤ G ℤ) φ (𝟙 _) i =
    trivialMap φ i from map_congr rfl rfl i]
  exact (ConcreteCategory.isIso_iff_bijective _).2 h

/-- **Transfer along markings.**  If isomorphisms of source and target turn `φ` into `ψ`, and `ψ`
induces a bijection on integral homology, then `φ` induces an isomorphism. -/
theorem isIso_map_of_intertwine (φ : L →* G) (ψ : L' →* G') (E : L ≃* L') (E' : G ≃* G')
    (hcomm : ∀ x, E' (φ x) = ψ (E x)) (i : ℕ) (h : Function.Bijective (trivialMap ψ i)) :
    IsIso (groupHomology.map (A := Rep.trivial ℤ L ℤ) (B := Rep.trivial ℤ G ℤ) φ (𝟙 _) i) := by
  refine isIso_map_of_bijective φ i ?_
  have hsq : trivialMap φ i ≫ trivialMap E'.toMonoidHom i =
      trivialMap E.toMonoidHom i ≫ trivialMap ψ i := by
    rw [← trivialMap_comp, ← trivialMap_comp,
      show E'.toMonoidHom.comp φ = ψ.comp E.toMonoidHom from MonoidHom.ext hcomm]
  have hb := h.comp (bijective_trivialMap_mulEquiv E i)
  rw [show ⇑(trivialMap ψ i).hom ∘ ⇑(trivialMap E.toMonoidHom i).hom =
      ⇑(trivialMap E'.toMonoidHom i).hom ∘ ⇑(trivialMap φ i).hom from
    funext fun x => (congrArg (fun f => f.hom x) hsq).symm] at hb
  exact (Function.Bijective.of_comp_iff' (bijective_trivialMap_mulEquiv E' i) _).1 hb

end

end StableMappingClass.Assembly
