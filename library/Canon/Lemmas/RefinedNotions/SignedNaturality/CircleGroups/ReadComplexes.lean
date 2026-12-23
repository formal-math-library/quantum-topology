/-
Maps between complexes of signed discs with other names of the points.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.CarriedComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.PathComplexes

/-!
# The reading of complexes

The generators of a diagram on a surface are points on each marked surface.  Complexes of signed
discs whose bases name the same points are carried to each other.  Linear maps between carried
complexes whose matrices correspond are both maps of complexes if one of them is, and they are
compatible.

## Main results

* `RefinedNotions.SignedNaturality.ClassComplex.IsCarriedBy.isMap_of`,
  `RefinedNotions.SignedNaturality.ClassComplex.IsCarriedBy.hom_comp_hom_of`: maps with corresponding
  matrices.
* `RefinedNotions.SignedNaturality.SignRule.isCarriedBy_discComplex`: bases that name the same points.
-/

open CategoryTheory Finsupp Function HeegaardFloer FloerAnalysis
open FloerAnalysis.Degeneration (Gen)
open scoped Manifold

noncomputable section

namespace RefinedNotions.SignedNaturality

namespace ClassComplex.IsCarriedBy

variable {A A' B B' : ClassComplex} {ι : A.basis → A'.basis} {κ : B.basis → B'.basis}
  {ε : A.basis → ℤˣ} {η : B.basis → ℤˣ} (h : A.IsCarriedBy A' ι ε) (h' : B.IsCarriedBy B' κ η)
  {f : (A.basis →₀ ℤ) →ₗ[ℤ] (B.basis →₀ ℤ)} {f' : (A'.basis →₀ ℤ) →ₗ[ℤ] (B'.basis →₀ ℤ)}
  (hff : ∀ x y, f' (single (ι x) 1) (κ y) = ε x * η y * f (single x 1) y)
  (hκ : ∀ x v, f' (single (ι x) 1) v ≠ 0 → ∃ y, κ y = v)

include h' hff hκ

omit h' in
/-- Chains with signs are taken to such chains. -/
theorem apply_signedChains_of (hκ' : Injective κ) (s : A.basis →₀ ℤ) :
    f' (signedChains ι ε s) = signedChains κ η (f s) := by
  have := apply_signedChains (f := f) (ε := ε) (η := η) (μ := 1) hκ'
    (fun x y => by rw [hff, Pi.one_apply, Units.val_one, one_mul]) hκ s
  rwa [show signChange (1 : A.basis → ℤˣ) s = s from
    Finsupp.ext fun x => by simp [signChange_apply]] at this

include h

/-- **A map with the matrix of a map** between the complexes to which two complexes are carried. -/
theorem isMap_of (hf' : A'.IsMap B' f') : A.IsMap B f := by
  have hs := apply_signedChains_of hff hκ h'.injective
  have hd := h.differential_signedChains
  have hne : ∀ {x v}, f (single x 1) v ≠ 0 → f' (single (ι x) 1) (κ v) ≠ 0 := fun hv => by
    rw [hff]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) hv
  refine ⟨⟨fun _ _ => trivial, fun {s} _ hs0 => ?_, fun {s} _ hs0 hr => ?_⟩,
    fun hx hv hv' => h'.classes_iff.1 (hf'.classes (h.classes_iff.2 hx) (hne hv) (hne hv'))⟩
  · have h0 := hf'.map_eq_zero (s := signedChains ι ε s) trivial (by rw [hd, hs0, map_zero])
    rw [hs, h'.differential_signedChains] at h0
    refine Finsupp.ext fun y => (mul_eq_zero.1 ?_).resolve_right (Units.ne_zero (η y))
    rw [← signedChains_apply h'.injective, h0, Finsupp.zero_apply]
  · obtain ⟨t, rfl⟩ := hr
    refine h'.mem_range ?_
    rw [← hs]
    exact hf'.mem_range trivial (by rw [hd, hs0, map_zero]) ⟨_, hd t⟩

/-- **Maps with corresponding matrices** are compatible. -/
theorem hom_comp_hom_of (hf : A.IsMap B f) (hf' : A'.IsMap B' f') :
    hom f hf ≫ hom _ h'.isMap = hom _ h.isMap ≫ hom f' hf' :=
  h.hom_comp_eq h' hf hf' (μ := 1) (fun _ _ _ => rfl) fun s _ => ⟨0, (map_zero _).trans (by
    rw [apply_signedChains_of hff hκ h'.injective, show signChange (1 : A.basis → ℤˣ) s = s from
      Finsupp.ext fun x => by simp [signChange_apply], sub_self])⟩

end ClassComplex.IsCarriedBy

namespace SignRule

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S} {σ σ' : SignRule S d} {w : S}
  {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {B B' : Type} [Finite B]
  [Finite B'] {p : B → Gen a b} {p' : B' → Gen a b} {e : B → B'}

/-- **Complexes whose bases name the same points**, for rules that give these discs one sign. -/
theorem isCarriedBy_discComplex (he : Bijective e) (h : ∀ x, p' (e x) = p x)
    (hσ : ∀ x y, σ'.discCount w P (p x) (p y) = σ.discCount w P (p x) (p y)) :
    (σ.discComplex w P p).IsCarriedBy (σ'.discComplex w P p') e 1 := by
  have hc : ∀ x y : B, joinedPoints a b (p' (e x)) (p' (e y)) ↔ joinedPoints a b (p x) (p y) :=
    fun x y => by rw [h, h]
  have hd : ∀ x y : B, matrixMap (fun x y => σ'.discCount w P (p' x) (p' y))
      (Finsupp.single (e x) 1) (e y) =
        1 * 1 * matrixMap (fun x y => σ.discCount w P (p x) (p y)) (Finsupp.single x 1) y :=
    fun x y => by
      rw [matrixMap_single_apply, matrixMap_single_apply, h, h, hσ]
      simp
  exact ⟨he.1, hc _ _, fun {_ v} _ => he.2 v, hd⟩

end SignRule

end RefinedNotions.SignedNaturality
