import Canon.Lemmas.ModularExtension.ToricSqExtension
import Canon.Lemmas.ModularExtension.ToricSquare

/-!
# A product of modular extensions over a base other than super vector spaces

The product over `sVec` of modular extensions is an action of the modular extensions of `sVec`
on those of a category `B` with Müger centre `sVec`.  This file exhibits it on a pointed base
that is not `sVec`: the product `B = sVec ⊠ D` of super vector spaces and the toric code `D`.
Its modular extension `T ⊠ D`, for the toric code `T` as an extension of `sVec`, is its own
product with the toric code, the unit of the group of modular extensions of `sVec`.

## Main results

* `TensorCat.VecG.isDiagonalCondensation_of_section_of_fermion`: the criterion
  `TensorCat.VecG.isDiagonalCondensation_of_section` for a pointed base `Vec_{G_B}` with a
  line `b₀` of order two whose braiding with itself is `-1`.
* `TensorCat.VecG.isDiagonalCondensation_sVecToric_toric`: the square of the toric code, as an
  extension of `sVec ⊠ D`, is the diagonal condensation of itself and the toric code.
-/

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TensorCat

namespace VecG

/-! ### The criterion over a pointed base -/

section PointedBase

variable {GB GM GK GZ : Type} [CommGroup GB] [CommGroup GM] [CommGroup GK] [CommGroup GZ]
  [Finite GM] [Finite GK]
  {ζB : mulAbelianCocycles₃ GB ℂˣ} {ζM : mulAbelianCocycles₃ GM ℂˣ}
  {ζK : mulAbelianCocycles₃ GK ℂˣ} {ζZ : mulAbelianCocycles₃ GZ ℂˣ}
  (φM : AbelianCocycleHom ζB ζM) (φK : AbelianCocycleHom (sVecCocycle ℂ) ζK)
  (φZ : AbelianCocycleHom ζB ζZ)
  (ψ : AbelianCocycleHom ζZ (mulAbelianCocycles₃.prod ζM ζK))

open MonObj in
/-- **A diagonal condensation of pointed extensions of a pointed base from a section.** Let
`Vec_{G_B}`, `Vec_{G_M}`, `Vec_{G_K}` and `Vec_{G_Z}` be categories of graded vector spaces
with braidings given by abelian 3-cocycles, those of `G_M` and `G_K` with trivial associators;
let `φ_M` and `φ_Z` embed the base `Vec_{G_B}` in `Vec_{G_M}` and `Vec_{G_Z}`, and `φ_K` the
model of super vector spaces in `Vec_{G_K}`.  Let `b₀` be an element of `G_B` with `b₀² = 1`
whose line has braiding `-1` with itself, and let `x = (φ_M b₀, φ_K f)` be the diagonal
fermion of `G_M × G_K`.  Let `ψ : G_Z → G_M × G_K` be an injective homomorphism compatible
with the cocycles with `ψ (φ_Z b) = (φ_M b, 1)`, and let `s` be a set containing the range of
`ψ` and exactly one element of each coset `{g, g x}`, such that every element of `s` with
trivial double braiding with `x` is in the range of `ψ`, and every element of the range has
trivial double braiding with `x`.  Then `Vec_{G_Z}`, with the base embedded by `φ_Z`, is the
diagonal condensation of `Vec_{G_M}` and `Vec_{G_K}` along the line of `b₀`. -/
theorem isDiagonalCondensation_of_section_of_fermion (b₀ : GB) (hb₀ : b₀ * b₀ = 1)
    (hbb : ζB.1.2 b₀ b₀ = -1)
    (hM : ∀ a b c, ζM.1.1 a b c = 1) (hK : ∀ a b c, ζK.1.1 a b c = 1)
    (hne : φM.toMonoidHom b₀ ≠ 1)
    (hψ : ∀ b, ψ.toMonoidHom (φZ.toMonoidHom b) = (φM.toMonoidHom b, 1))
    (hinj : Function.Injective ψ.toMonoidHom)
    (s : GM × GK → Prop)
    (hs : ∀ g, s (g * (φM.toMonoidHom b₀, φK.toMonoidHom (Multiplicative.ofAdd 1))) ↔ ¬ s g)
    (hsψ : ∀ h, s (ψ.toMonoidHom h))
    (hmem : ∀ g, s g →
      (mulAbelianCocycles₃.prod ζM ζK).1.2 g (φM.toMonoidHom b₀,
          φK.toMonoidHom (Multiplicative.ofAdd 1)) *
        (mulAbelianCocycles₃.prod ζM ζK).1.2 (φM.toMonoidHom b₀,
          φK.toMonoidHom (Multiplicative.ofAdd 1)) g = 1 → g ∈ Set.range ψ.toMonoidHom)
    (hcent : ∀ h,
      (mulAbelianCocycles₃.prod ζM ζK).1.2 (ψ.toMonoidHom h)
          (φM.toMonoidHom b₀, φK.toMonoidHom (Multiplicative.ofAdd 1)) *
        (mulAbelianCocycles₃.prod ζM ζK).1.2 (φM.toMonoidHom b₀,
          φK.toMonoidHom (Multiplicative.ofAdd 1)) (ψ.toMonoidHom h) = 1) :
    IsDiagonalCondensation (pushforward φM.toCocycleHom) (ofSVec φK)
      (pushforward φZ.toCocycleHom) (single ℂ (mulAbelianCocycles₃.toCocycle ζB) b₀) := by
  classical
  obtain ⟨x, hx0⟩ : ∃ x : GM × GK, x = (φM.toMonoidHom b₀,
    φK.toMonoidHom (Multiplicative.ofAdd 1)) := ⟨_, rfl⟩
  rw [← hx0] at hs hmem hcent
  have hω : ∀ a b c, (mulAbelianCocycles₃.prod ζM ζK).1.1 a b c = 1 := fun a b c => by
    rw [mulAbelianCocycles₃.prod_assoc, hM, hK, _root_.one_mul]
  have hone : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
    decide
  have hx : x * x = 1 := by
    rw [hx0]
    exact Prod.ext (by rw [Prod.fst_mul, ← map_mul, hb₀, map_one]; rfl)
      (by rw [Prod.snd_mul, ← map_mul, hone, map_one]; rfl)
  have hc : (mulAbelianCocycles₃.prod ζM ζK).1.2 x x = 1 := by
    rw [hx0, mulAbelianCocycles₃.prod_braid, φM.map_braid, φK.map_braid, sVecCocycle_braid, hbb]
    change -1 * zsign ℂ (1 * 1) = 1
    rw [_root_.mul_one, zsign_one, neg_mul_neg, _root_.one_mul]
  have hx1 : x ≠ 1 := fun h => hne (by rw [hx0] at h; exact congrArg Prod.fst h)
  let P := VecG ℂ (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζM ζK))
  let A : P := lineAlg _ x
  let _ : MonObj A := lineAlgMonObj hω x hx
  have : IsCommMonObj A := isCommMonObj_lineAlg hω x hx hc
  have hA : IsCondensable ℂ A := isCondensable_lineAlg hω x hx hc hx1 two_ne_zero
  have hη : η[A] = lineAlgOne x := rfl
  have hμ : μ[A] = lineAlgMul x hx := rfl
  have : HasCoequalizers P := hasCoequalizers _
  have : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    fun X => preservesColimits_tensorLeft X
  have : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    fun X => preservesColimits_tensorRight X
  have hcen : ∀ d : VecG ℂ (mulAbelianCocycles₃.toCocycle ζZ),
      Centralize ((pushforward ψ.toCocycleHom).obj d) A := by
    intro d
    rw [centralize_iff]
    rintro i (_ | _)
    · exact (mulAbelianCocycles₃.prod ζM ζK).2.pairing_one_right _
    · exact hcent (d.deg i)
  let H : VecG ℂ (mulAbelianCocycles₃.toCocycle ζZ) ⥤ LocalMod A :=
    LocalMod.freeFunctor (pushforward ψ.toCocycleHom) hcen
  have hF := LocalMod.freeFunctor_full_and_faithful (pushforward ψ.toCocycleHom) hcen
    (fun X Y g => existsUnique_pushforward_map_comp_unit ψ.toCocycleHom hω hη hinj
      (fun h ⟨h', hh'⟩ => (hs _).1 (hh' ▸ hsψ h') (hsψ h)) X Y g)
  have hE := LocalMod.freeFunctor_essSurj (pushforward ψ.toCocycleHom) hcen
    (fun N => exists_isIso_pushforward_whiskerRight_comp_act_of_transversal ψ.toCocycleHom hω hx
      hη hμ s hs hmem N)
  have : H.IsEquivalence := { faithful := hF.2, full := hF.1, essSurj := hE }
  let _ := Functor.constUnitMonoidalB (VecG ℂ (mulAbelianCocycles₃.toCocycle ζB))
    (D := VecG ℂ (mulAbelianCocycles₃.toCocycle ζK))
  obtain ⟨e⟩ := nonempty_ofSVec_fermion_iso φK
  have hmon := isMonoidal_extPushUnitNatIso φM φZ ψ hψ
  have e₁ : (pushforward φM.toCocycleHom).obj
      (single ℂ (mulAbelianCocycles₃.toCocycle ζB) b₀) ≅
        single ℂ (mulAbelianCocycles₃.toCocycle ζM) (φM.toMonoidHom b₀) :=
    Iso.refl _
  have e₂ : (external ζM ζK).obj ((pushforward φM.toCocycleHom).obj
      (single ℂ (mulAbelianCocycles₃.toCocycle ζB) b₀), (ofSVec φK).obj SVec.fermion) ≅
        single ℂ (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζM ζK)) x :=
    (external ζM ζK).mapIso (Iso.prod e₁ e) ≪≫ extSingleIso ζM ζK _ _ ≪≫ eqToIso (by rw [hx0])
  obtain ⟨b₁, ⟨hb₁⟩, ⟨e₀⟩⟩ := exists_binaryBicone_lineAlg x e₂
  obtain ⟨t⟩ := nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζM ζK)) x x
  refine ⟨P, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, external ζM ζK, inferInstance, isDeligneProduct_external _ _,
    isProdBraided_external _ _, A, inferInstance, inferInstance, hA,
    (exists_iso_unit_eq_inl_of_isCondensable b₁ hb₁ e₀
      ((e₂ ⊗ᵢ e₂) ≪≫ t ≪≫ eqToIso (by rw [hx]; rfl)) hA).elim
      fun e' he' => ⟨b₁, e', ⟨hb₁⟩, he'⟩,
    H, inferInstance, inferInstance, inferInstance,
    inferInstance,
    (extPushUnitNatIso φM φZ ψ hψ).hom ≫ Functor.whiskerLeft (pushforward φZ.toCocycleHom)
      (LocalMod.freeUnit (pushforward ψ.toCocycleHom) hcen),
    inferInstance, fun c => ?_⟩
  exact isIso_comp_whiskerRight_comp A _ _ _
    (LocalMod.isIso_freeUnit_app_whiskerRight_act (pushforward ψ.toCocycleHom) hcen
      ((pushforward φZ.toCocycleHom).obj c))

end PointedBase

/-! ### The unit law over `sVec ⊠ D` -/

section UnitLaw

/-- The section `p ↦ (p, (p₁ + p₂, 0))` of the product of the square of the toric code with
the toric code, for `p = (p₁, p₂, b, c)`. -/
def toricSqToricSection : AbelianCocycleHom (toricSqCocycle ℂ)
    (mulAbelianCocycles₃.prod (toricSqCocycle ℂ) (toricCocycle ℂ)) where
  toMonoidHom := (MonoidHom.id _).prod (AddMonoidHom.toMultiplicative
    ((AddMonoidHom.fst (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2) +
      (AddMonoidHom.fst (ZMod 2) (ZMod 2 × ZMod 2)).comp
        (AddMonoidHom.snd (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2))).prod 0))
  map_cocycle _ _ _ := mul_one 1
  map_braid a b := by
    have h : ∀ p q : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2,
        p.1 * q.2.1 + p.2.2.1 * q.2.2.2 + (p.1 + p.2.1) * 0 =
          p.1 * q.2.1 + p.2.2.1 * q.2.2.2 := by
      intro p q
      rw [mul_zero, add_zero]
    exact (zsign_add ℂ _ _).symm.trans (congrArg (zsign ℂ) (h a.toAdd b.toAdd))

/-- The double braiding with the diagonal fermion `((1, 1, 0, 0), (1, 1))` in the product of
the square of the toric code with the toric code. -/
theorem prod_toricSq_toric_pairing_diag
    (g : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2)) :
    (mulAbelianCocycles₃.prod (toricSqCocycle ℂ) (toricCocycle ℂ)).1.2 g
          (Multiplicative.ofAdd (1, 1, 0, 0), Multiplicative.ofAdd (1, 1)) *
        (mulAbelianCocycles₃.prod (toricSqCocycle ℂ) (toricCocycle ℂ)).1.2
          (Multiplicative.ofAdd (1, 1, 0, 0), Multiplicative.ofAdd (1, 1)) g =
      zsign ℂ (g.1.toAdd.1 + g.1.toAdd.2.1 + (g.2.toAdd.1 + g.2.toAdd.2)) := by
  have h := toricSqCocycle_pairing (k := ℂ) g.1 (Multiplicative.ofAdd (1, 1, 0, 0))
  have h' := toricCocycle_pairing (k := ℂ) g.2 (Multiplicative.ofAdd (1, 1))
  simp only [toAdd_ofAdd, mul_one, one_mul, mul_zero, zero_mul, add_zero] at h h'
  rw [zsign_add, ← h, ← h', mulAbelianCocycles₃.prod_braid, mulAbelianCocycles₃.prod_braid]
  exact mul_mul_mul_comm _ _ _ _

/-- **The toric code is a unit for the square of the toric code over `sVec ⊠ D`**, in the
model: let `B = sVec ⊠ D` be the product of super vector spaces and the toric code `D`,
embedded in the square `T ⊠ D` of the toric code by `(a, b, c) ↦ (a, a, b, c)`.  Then
`T ⊠ D`, with this embedding, is the diagonal condensation of itself and the toric code along
the transparent fermion `(1, 0, 0)` of `B`: the Deligne product is the category of
`(ℤ/2)^6`-graded vector spaces, the condensed algebra is `𝟙 ⊕ δ_((1,1,0,0),(1,1))`, and its
local modules are free on the image of `p ↦ (p, (p₁ + p₂, 0))`. -/
theorem isDiagonalCondensation_sVecToric_toric :
    IsDiagonalCondensation (pushforward (sVecToricToToricSq ℂ).toCocycleHom)
      (ofSVec (sVecToToric ℂ)) (pushforward (sVecToricToToricSq ℂ).toCocycleHom)
      (single ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ))
        (Multiplicative.ofAdd ((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2))) := by
  refine isDiagonalCondensation_of_section_of_fermion (sVecToricToToricSq ℂ) (sVecToToric ℂ)
    (sVecToricToToricSq ℂ) toricSqToricSection (Multiplicative.ofAdd (1, 0, 0)) (by decide)
    ?_ (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by decide) (by decide)
    (fun p q h => congrArg Prod.fst h) (fun g => g.2.toAdd.2 = 0) ?_ (fun _ => rfl) ?_ ?_
  · rw [sVecToricCocycle_braid]
    change zsign ℂ (1 * 1 + 0 * 0) = -1
    rw [mul_one, mul_zero, add_zero, zsign_one]
  · intro g
    have h : ∀ y : ZMod 2, y + 1 = 0 ↔ ¬ y = 0 := by decide
    exact h g.2.toAdd.2
  · intro g hg hp
    have hp' := (prod_toricSq_toric_pairing_diag g).symm.trans hp
    rw [zsign_eq_one_iff ℂ two_ne_zero] at hp'
    refine ⟨g.1, Prod.ext rfl ?_⟩
    have h : ∀ a b c d : ZMod 2, d = 0 → a + b + (c + d) = 0 → (a + b, (0 : ZMod 2)) = (c, d) := by
      decide
    exact congrArg Multiplicative.ofAdd (h _ _ _ _ hg hp')
  · intro h
    refine (prod_toricSq_toric_pairing_diag _).trans ?_
    have h0 : ∀ a b : ZMod 2, a + b + (a + b + 0) = 0 := by decide
    exact (congrArg (zsign ℂ) (h0 _ _)).trans (zsign_zero ℂ)

/-- The embedding of super vector spaces in the product `sVec ⊠ D` of super vector spaces and
the toric code is additive, linear, full and faithful, and its essential image is the Müger
centre of `sVec ⊠ D`. -/
theorem ofSVec_sVecToSVecToric_embedding :
    (ofSVec (sVecToSVecToric ℂ)).Additive ∧ (ofSVec (sVecToSVecToric ℂ)).Linear ℂ ∧
      (ofSVec (sVecToSVecToric ℂ)).Full ∧ (ofSVec (sVecToSVecToric ℂ)).Faithful ∧
      mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ))) =
        (ofSVec (sVecToSVecToric ℂ)).essImage := by
  have hE := isTensorFunctor_toSVec_inv
  have := hE.additive
  have := hE.linear
  have := pushforward_sVecToSVecToric_full ℂ
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [Functor.essImage_comp_of_essSurj]
  exact (essImage_sVecToSVecToric ℂ two_ne_zero).symm

end UnitLaw

end VecG

end TensorCat
