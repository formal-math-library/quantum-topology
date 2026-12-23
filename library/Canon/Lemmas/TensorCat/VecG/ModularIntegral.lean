import Canon.TensorCat.ThreeModular
import Canon.Lemmas.TensorCat.VecG.CoendHopfMap

/-!
# The integral of graded vector spaces as a modular category

An additive monoidal functor out of graded vector spaces carries two-sided integrals and the
counit of the coend to those of the target.  In a cocompletion, the graded vector
spaces of a nondegenerate bicharacter have `c ∑ e_g` as their integral when the two twisted sums
of the pairing are `λ θ⁻¹` and `λ⁻¹ θ`; a symmetric pairing with trivial twist has a scalar `c`
with `c = λ = λ⁻¹`.

* `TensorCat.VecG.isCoendCounit_map`, `isTwoSidedIntegral_map`: the transported structure.
* `TensorCat.VecG.isModularIntegral_nondegenerate`, `isModularIntegral_symmetric`: the integrals.
-/

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TensorCat

namespace VecG

section Map

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ} {D : Type*} [Category D] [Preadditive D] [MonoidalCategory D]
  (Φ : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ D) [Φ.Additive] [Φ.Monoidal]
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1

/-- The image of the counit is the counit. -/
theorem isCoendCounit_map :
    IsCoendCounit Φ (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L))
      (Φ.map (coendCounit k ζ) ≫ Functor.OplaxMonoidal.η Φ) :=
  ⟨isDualCoend_map Φ, fun X => by
    rw [← Φ.map_comp_assoc, coendι_comp_coendCounit ζ h1]⟩

omit h1 in
omit [Fintype G] [DecidableEq G] [Preadditive D] [Φ.Additive] in
/-- The image of a two-sided integral is a two-sided integral. -/
theorem isTwoSidedIntegral_map {H : VecG k (mulAbelianCocycles₃.toCocycle ζ)} {m : H ⊗ H ⟶ H}
    {ε : H ⟶ 𝟙_ _} {σ : 𝟙_ _ ⟶ H} (h : IsTwoSidedIntegral m ε σ) :
    IsTwoSidedIntegral (Functor.LaxMonoidal.μ Φ H H ≫ Φ.map m)
      (Φ.map ε ≫ Functor.OplaxMonoidal.η Φ) (Functor.LaxMonoidal.ε Φ ≫ Φ.map σ) :=
  absorbs_map Φ h

end Map

section Sums

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  (ζ : mulAbelianCocycles₃ G kˣ)
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1

/-- `c ∑ e_g` is a two-sided integral of the coend. -/
theorem isTwoSidedIntegral_coendUniform (c : k) :
    IsTwoSidedIntegral (coendMul k ζ) (coendCounit k ζ) (coendUniform ζ c) :=
  coendUniform_absorbs ζ h1 c

end Sums

section Integral

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ} {D : Type*} [Category D] [Abelian D] [MonoidalCategory D]
  (Φ : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ D) [Φ.Additive] [Φ.Monoidal]
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1

/-- For a nondegenerate pairing `c ∑ e_g` is the integral, with the constant `l`, when the
twisted sums of the pairing are `l θ⁻¹` and `l⁻¹ θ`. -/
theorem isModularIntegral_nondegenerate [Φ.Full] [Φ.Faithful] (hι : IsCocompletion Φ)
    (hC : IsNoetherianAbelianRibbon k (twist ζ))
    (hnd : ∀ v : G → k, (∀ h, ∑ g : G, v g * (pairingScalar ζ g h : k) = 0) → v = 0)
    (c : k) (l : kˣ)
    (hp : ∀ h, ∑ g, c * (ζ.1.2 g g : k) * (pairingScalar ζ g h : k) =
      l * ((ζ.1.2 h h)⁻¹ : kˣ))
    (hm : ∀ h, ∑ g, c * ((ζ.1.2 g g)⁻¹ : kˣ) * (pairingScalar ζ g h : k) =
      ((l⁻¹ : kˣ) : k) * ζ.1.2 h h) :
    IsModularIntegral k Φ (twist ζ) (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L)) (imagePairing Φ)
      (Φ.map (𝟙 (coendObj k (mulAbelianCocycles₃.toCocycle ζ))))
      (Functor.LaxMonoidal.ε Φ ≫ Φ.map (coendUniform ζ c)) l := by
  refine ⟨isTwoModular_nondegenerate Φ hι hC hnd, isDualCoend_map Φ,
    Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (coendMul k ζ),
    Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (coendMul k ζ),
    Φ.map (coendCounit k ζ) ≫ Functor.OplaxMonoidal.η Φ,
    Φ.map (coendCounit k ζ) ≫ Functor.OplaxMonoidal.η Φ,
    Φ.map (coendTwist ζ), Φ.mapIso (coendTwistIso ζ),
    isDualCoendMul_map Φ h1, by simp, isCoendCounit_map Φ h1, by simp,
    isTwoSidedIntegral_map Φ (isTwoSidedIntegral_coendUniform ζ h1 c), fun L => ?_, ?_,
    fun X => ⟨_, Functor.LaxMonoidal.μ Φ _ X ≫
      Φ.map (coendRightMonodromy ζ X ≫ coendCounit k ζ ▷ X ≫ (λ_ X).hom),
      isRightMonodromy_map Φ h1 X,
      (by rw [Φ.map_id, id_whiskerRight, Category.id_comp]; exact (rightMonodromy_counit_map Φ X).symm),
      ?_, ?_⟩⟩
  · rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg Φ.map (coendι_comp_coendTwist _ L)
  · rw [Φ.mapIso_hom, coendTwistIso_hom, Φ.map_id, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Φ.mapIso_hom, ← Φ.map_comp, loop_map]
    refine congrArg Φ.map (hom_ext fun x y => ?_)
    rw [mat_loop ζ h1, mat_smul_apply, coendTwistIso_hom]
    change (if x = y then _ else 0) = (l : k) *
      (if x = y then (((ζ.1.2 (X.deg x) (X.deg x))⁻¹ : kˣ) : k) else 0)
    by_cases hxy : x = y
    · rw [if_pos hxy, if_pos hxy, ← hp]
      exact Finset.sum_congr rfl fun g _ => by rw [mat_comp_coendTwist, mat_coendUniform]
    · rw [if_neg hxy, if_neg hxy, mul_zero]
  · rw [Category.assoc, Φ.mapIso_inv, ← Φ.map_comp, loop_map]
    refine congrArg Φ.map (hom_ext fun x y => ?_)
    rw [mat_loop ζ h1, mat_smul_apply]
    change (if x = y then _ else 0) = ((l⁻¹ : kˣ) : k) *
      (if x = y then (ζ.1.2 (X.deg x) (X.deg x) : k) else 0)
    by_cases hxy : x = y
    · rw [if_pos hxy, if_pos hxy, ← hm]
      exact Finset.sum_congr rfl fun g _ => by rw [mat_comp_coendTwistIso_inv, mat_coendUniform]
    · rw [if_neg hxy, if_neg hxy, mul_zero]

/-- For a pairing with all values `1` and the identity twist, `c` is the integral, with the
constant `l`, when `c = l = l⁻¹`. -/
theorem isModularIntegral_symmetric [Φ.Full] [Φ.Faithful] (hι : IsCocompletion Φ)
    (hC : IsNoetherianAbelianRibbon k
      (Iso.refl (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))))
    (hβ : ∀ g h, pairingScalar ζ g h = 1) (l : kˣ) (hl : l * l = 1) :
    IsModularIntegral k Φ (Iso.refl (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))))
      (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L)) (imagePairing Φ) (Φ.map (coendSum k ζ))
      (Functor.LaxMonoidal.ε Φ ≫ Φ.map ((l : k) • 𝟙 _)) l := by
  have hinv : l⁻¹ = l := inv_eq_of_mul_eq_one_right hl
  obtain ⟨K, incl, hann, hc, -⟩ := exists_isPairingAnnihilator_map Φ
    (fun _ _ a b h => hι.hom_ext a b h) (isPairingCokernel_coendSum _ hβ)
    (fun q hq => comp_coendSum_eq_zero hβ q hq)
  have hmul : (coendSum k ζ ⊗ₘ coendSum k ζ) ≫ (λ_ _).hom = coendMul k ζ ≫ coendSum k ζ := by
    apply hom_ext
    rintro ⟨g, h⟩ ⟨⟩
    rw [leftUnitor_hom_eq, mat_comp_mono, mat_comp_apply]
    simp only [mat_coendSum, mat_coendMul, h1, inv_one, Units.val_one, mul_one]
    change mat (coendSum k ζ ⊗ₘ coendSum k ζ) (g, h) (PUnit.unit, PUnit.unit) =
      ∑ x : G, if g * h = x then (1 : k) else 0
    rw [mat_tensorHom, mat_coendSum, mat_coendSum]
    simp
  refine ⟨⟨hC, hι, isPairingOfCoend_map Φ, ⟨_, ⟨Iso.refl _⟩⟩, K, incl, hann, hc, 𝟙 _,
      fun L => by simp, ⟨𝟙 K, by simp⟩, 𝟙 _, by simp⟩, isDualCoend_map Φ,
    Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (coendMul k ζ),
    Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (λ_ _).hom,
    Φ.map (coendCounit k ζ) ≫ Functor.OplaxMonoidal.η Φ, Functor.OplaxMonoidal.η Φ, 𝟙 _,
    Iso.refl _, isDualCoendMul_map Φ h1,
    (by rw [Functor.LaxMonoidal.μ_natural_assoc, ← Φ.map_comp, hmul, Φ.map_comp, Category.assoc]),
    isCoendCounit_map Φ h1, rfl, ?_, fun L => by simp, by simp, fun X => ?_⟩
  · have h := isTwoSidedIntegral_map Φ (H := 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (m := (λ_ _).hom) (ε := 𝟙 _) (σ := (l : k) • 𝟙 _)
      ⟨by simp, by simp [unitors_equal]⟩
    simpa using h
  · have he : coendSum k ζ ▷ X ≫ (λ_ X).hom =
        coendRightMonodromy ζ X ≫ coendCounit k ζ ▷ X ≫ (λ_ X).hom := by
      rw [coendRightMonodromy, show (mono (Equiv.refl (G × X.ι)) (Obj.DegPreserving.refl _)
        (fun p : G × X.ι => (pairingScalar ζ p.1 (X.deg p.2) : k)) :
          coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⊗ X ⟶ _) = 𝟙 _ from
        (mono_refl_eq_id_iff _ _).2 fun p => by rw [hβ, Units.val_one], Category.id_comp]
    refine ⟨_, Functor.LaxMonoidal.μ Φ _ X ≫ Φ.map (λ_ X).hom, isRightMonodromy_map Φ h1 X,
      ?_, ?_, ?_⟩
    · rw [rightMonodromy_counit_map, Functor.LaxMonoidal.μ_natural_left_assoc, ← Φ.map_comp, ← he]
    · rw [Iso.refl_hom, Category.comp_id, loop_map]
      refine congrArg Φ.map ?_
      simp
    · rw [Iso.refl_inv, Category.comp_id, loop_map, hinv]
      refine congrArg Φ.map ?_
      simp

end Integral

end VecG

end TensorCat
