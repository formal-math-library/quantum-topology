import Canon.Lemmas.Supplements.EtaleCohomology.MappingCones
import Canon.Lemmas.StatementNotions.EtaleCohomology.Curve.Excision

/-!
# Gluing along an étale neighbourhood

Let `B` be an étale neighbourhood of the zeros of `f ∈ A`, and let `A → Z` be an equivalence that
factors through `B`. A cocycle over `A_f` that is a coboundary over `B_f` is a coboundary, up to a
cocycle over `B` that is a coboundary over `Z`.
-/

universe u v

open CategoryTheory Limits StatementNotions.EtaleCohomology
open StatementNotions.EtaleCohomology.FunctorComplex

namespace Supplements.EtaleCohomology

variable {k : Type u} [CommRing k] {G : FunctorComplex.{v} (CommAlgCat.{u} k)}
  (hG : ∀ n, IsFlasque (G.X n)) {A B C D Z : Type u} [CommRing A] [CommRing B] [CommRing C]
  [CommRing D] [CommRing Z] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D] [Algebra k Z]
  [Algebra A B] [IsScalarTower k A B] [Algebra A C] [IsScalarTower k A C] [Algebra B D]
  [IsScalarTower k B D] [Algebra A D] [IsScalarTower k A D] [IsScalarTower A B D] {f : A}
  [IsLocalization.Away f C] [IsLocalization.Away (algebraMap A B f) D] [Algebra.Etale A B]
  (hB : ∀ b : B, ∃ a : A, algebraMap A B f ∣ b - algebraMap A B a)
  (s : B →ₐ[A] A ⧸ Ideal.span {f}) (α : C →ₐ[A] D) (p : B →ₐ[k] Z)
  (hp : IsEquiv G (CommAlgCat.ofHom (p.comp (IsScalarTower.toAlgHom k A B))))

include hG hB s hp

/-- A cocycle over the localisation at `f` that is a coboundary over the localisation of an étale
neighbourhood of the zeros of `f`. -/
theorem exists_d_eq_of_away {n : ℤ} {x : G.obj (n + 1 + 1) (.of k C)} {y : G.obj (n + 1) (.of k D)}
    (hx : G.d _ _ x = 0)
    (hy : G.map _ (CommAlgCat.ofHom (α.restrictScalars k)) x = G.d _ _ y) :
    ∃ (c : G.obj (n + 1) (.of k C)) (b : G.obj (n + 1) (.of k B)), G.d _ _ c = x ∧ G.d _ _ b = 0 ∧
      (∃ v, G.d n _ v = G.map _ (CommAlgCat.ofHom p) b) ∧
      G.map _ (CommAlgCat.ofHom (α.restrictScalars k)) c -
        G.map _ (CommAlgCat.ofHom (IsScalarTower.toAlgHom k B D)) b = y := by
  let J (m : ℤ) : FlasqueComplex.{u, v} k :=
    ⟨fun _ ↦ G.X m, fun _ ↦ 0, fun _ ↦ zero_comp, fun _ ↦ hG m⟩
  let i := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)
  let j := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C)
  let a := CommAlgCat.ofHom (α.restrictScalars k)
  let b := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B D)
  have hij : j ≫ a = i ≫ b := CommAlgCat.hom_ext <| AlgHom.ext fun r ↦
    (α.commutes r).trans (IsScalarTower.algebraMap_apply A B D r)
  obtain ⟨c₀, b₀, rfl⟩ : ∃ c₀ b₀, G.map (n + 1) a c₀ - G.map _ b b₀ = y :=
    (J (n + 1)).exists_map_sub_map_eq_of_away 0 hB s α y
  obtain ⟨e, he, he'⟩ : ∃ e, G.map (n + 1 + 1) i e = -G.d _ _ b₀ ∧ G.map _ j e = x - G.d _ _ c₀ :=
    (J (n + 1 + 1)).exists_map_eq_of_away 0 hB s α (by
      change G.map _ b _ = G.map _ a _
      rw [map_sub, map_neg, hy, ← d_map, map_sub, ← d_map, d_map _ _ a]
      abel)
  have hde : G.d _ _ e = 0 := (J (n + 1 + 1 + 1)).eq_of_map_eq_of_away 0 s (C := C) (by
      change G.map _ i _ = G.map _ i _
      rw [← d_map, he, map_neg, d_d, neg_zero, map_zero]) (by
      change G.map _ j _ = G.map _ j _
      rw [← d_map, he', map_sub, hx, d_d, sub_zero, map_zero])
  obtain ⟨w, v, hw, hv⟩ := hp n e (G.map _ (CommAlgCat.ofHom p) (-b₀)) hde (by
    rw [CommAlgCat.ofHom_comp, map_comp, he, map_neg, map_neg, map_neg, d_map])
  refine ⟨c₀ + G.map _ j w, b₀ + G.map _ i w, ?_, ?_, ⟨v, ?_⟩, ?_⟩
  · rw [map_add, d_map, hw, he', add_sub_cancel]
  · rw [map_add, d_map, hw, he, add_neg_cancel]
  · rw [CommAlgCat.ofHom_comp, map_comp, map_neg, sub_eq_iff_eq_add] at hv
    rw [map_add]
    exact (eq_neg_add_iff_add_eq.1 hv).symm
  · rw [map_add, map_add, ← map_comp, ← map_comp, hij, add_sub_add_right_eq_sub]

end Supplements.EtaleCohomology
