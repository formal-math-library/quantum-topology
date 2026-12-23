import Canon.Lemmas.MainEquivalence.Covectors.SemilinearMaps
import Canon.Lemmas.MainEquivalence.Crystals.ExteriorModules

/-!
# Covectors of exterior products

An algebra acts on the first factor of an exterior product of modules over the operators. Then the
covectors of the product restrict to covectors of this factor.

## Main result

* `DerivedGeometry.IsExteriorProduct.isCharacteristic`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct ModuleCat

namespace DerivedGeometry

variable {k R S D A : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [CommRing S]
  [Algebra k S] [CommRing D] [Algebra k D] [CommRing A] [Algebra k A] [IsNoetherianRing (A ⊗[k] D)]
  {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] {φ : R →ₐ[k] D} {ψ : S →ₐ[k] D}
  {U : 𝒜 ⥤ ModuleCat.{u} (differentialOperators k R)}
  {V : ℬ ⥤ ModuleCat.{u} (differentialOperators k S)}
  {T : 𝒜 × ℬ ⥤ ModuleCat.{u} (differentialOperators k D)} {X : 𝒜} {Y : ℬ} {n m : ℕ}
  {c : CoordinateSystem k R (Fin n)} {d : CoordinateSystem k D (Fin m)} {σ : Fin n → Fin m}

/-- **Covectors of exterior products** restrict to covectors of the first factor. -/
theorem IsExteriorProduct.isCharacteristic (hT : IsExteriorProduct φ ψ U V T)
    (hd : ∀ l r, d.deriv (σ l) (φ r) = φ (c.deriv l r)) (hd' : ∀ l s, d.deriv (σ l) (ψ s) = 0)
    {f : A → (X ⟶ X)} {β : A →ₐ[k] End (U.obj X)} (hβ : ∀ a, U.map (f a) = β a)
    {γ : A →ₐ[k] End (T.obj (X, Y))} (hγ : ∀ a, T.map ((f a, 𝟙 Y) : (X, Y) ⟶ (X, Y)) = γ a)
    {K : Type*} [CommRing K] [IsDomain K] {q : A ⊗[k] D →+* K} {ζ : Fin m → K}
    (hζ : d.IsCharacteristic γ q ζ) : c.IsCharacteristic β
      (q.comp (Algebra.TensorProduct.map (AlgHom.id k A) φ).toRingHom) (ζ ∘ σ) := by
  obtain ⟨ε, h₁, h₂⟩ := hT
  let t (y : V.obj Y) : U.obj X →+ T.obj (X, Y) :=
    (ε (X, Y)).toAddMonoidHom.comp ((TensorProduct.mk k _ _).flip y).toAddMonoidHom
  have ht (P : differentialOperators k R) (L : differentialOperators k D)
      (hL : ∀ r s, (L : Module.End k D) (φ r * ψ s) = φ ((P : Module.End k R) r) * ψ s)
      (y : V.obj Y) (x : U.obj X) : t y (P • x) = L • t y x := by
    refine ((h₂ (X, Y) P 1 L hL x y).trans ?_).symm
    rw [one_smul]
    rfl
  refine hζ.of_semilinear (t := t) (fun y a x => ?_) (fun y l x => ?_) (fun y a x => ?_) ?_
  · exact ht _ _ (fun r s => by simp [mul_assoc]) y x
  · refine ht _ _ (fun r s => ?_) y x
    change d.deriv (σ l) (φ r * ψ s) = φ (c.deriv l r) * ψ s
    rw [Derivation.leibniz, hd, hd']
    simp [mul_comm]
  · rw [← hβ, ← hγ]
    exact ((h₁ _ _ _).trans (by simp; rfl)).symm
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨y, rfl⟩ := (ε (X, Y)).surjective y
    induction y with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)
    | tmul x y => exact Submodule.subset_span (Set.mem_iUnion_of_mem y ⟨x, rfl⟩)

end DerivedGeometry

end
