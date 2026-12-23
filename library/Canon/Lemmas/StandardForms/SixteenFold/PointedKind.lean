import Canon.Lemmas.ModularExtension.Mext.FermionExtension
import Canon.Lemmas.ModularExtension.Sixteen.CentralChargeOfInvariant
import Canon.Lemmas.ModularExtension.Sixteen.TypeInvariant
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.SimpleGroup

/-!
# Extensions of super vector spaces with a group of four simple objects

A modular category whose simple objects form a group `1`, `u`, `w`, `u * w`, all of dimension
`1` and with twists `1`, `-1`, `κ`, `κ`, is a minimal extension of super vector spaces with
fermion at `u`; its twist is positive and its braiding invariant is `κ`.
-/

universe v u

namespace StandardForms.SixteenFold

open CategoryTheory MonoidalCategory TensorCat TensorCat.Sixteen

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [RightRigidCategory M]

/-- A modular category whose simple objects form a group of elements `1`, `u`, `w`, `u * w`
with `u ^ 2 = 1`, all of dimension `1`, with twist `-1` at `u` and equal twists `κ` at `w` and
`u * w`, is a minimal extension of super vector spaces with fermion at `u` and invariant `κ`,
and its twist is positive. -/
theorem exists_minimalExtension_of_pointed {θ : 𝟭 M ≅ 𝟭 M} (hmod : IsModular ℂ θ) {G : Type}
    [CommGroup G] {x : G → M} {u w : G} (hx : IsGroupOfSimples x)
    (hG : ∀ g, g = 1 ∨ g = u ∨ g = w ∨ g = u * w) (hu : u ^ 2 = 1)
    (hd : ∀ g, ribbonScalarDim ℂ θ (x g) = 1) (htu : twistScalar ℂ θ (x u) = -1) {κ : ℂ}
    (htw : twistScalar ℂ θ (x w) = κ) (htuw : twistScalar ℂ θ (x (u * w)) = κ) :
    IsPositiveTwist (RingHom.id ℂ) θ ∧
      ∃ (ι : SVec.1 ⥤ M) (_ : ι.Braided), IsMinimalExtension ι ∧
        Nonempty (ι.obj SVec.fermion ≅ x u) ∧ IsInvariant ι κ := by
  classical
  have hF : IsFusion ℂ M := hmod.1.1
  have hθ : IsTwist θ := hmod.1.2.1
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have h1s : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  have hs := hx.simple
  obtain ⟨one⟩ := hx.unit_iso h1s
  have hinv : ∀ g, IsInvertible (x g) := fun g => hx.isPointed _ (hs g)
  refine ⟨(isPositiveTwist_iff_forall_simple (RingHom.id ℂ) θ).2 ⟨hmod.1, fun X hX => ?_⟩, ?_⟩
  · obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso X hX
    refine ⟨1, one_pos, ?_⟩
    simp [ribbonScalarDim_eq_of_iso ℂ θ i, hd]
  -- `u` is not the unit
  obtain ⟨e⟩ : Nonempty (x u ⊗ x u ≅ 𝟙_ M) := by
    obtain ⟨t⟩ := hx.tensor_iso u u
    rw [← pow_two, hu] at t
    exact ⟨t ≪≫ one⟩
  have hbij : ∀ g, Function.Bijective (algebraMap ℂ (End (x g))) := fun g =>
    IsLocallyFinite.bijective_algebraMap_end ℂ (x g)
  -- the double braiding of `u` and `w` is `-1`
  have : Simple (x u ⊗ x w) := (hinv u).simple_tensor_left ℂ (x w)
  obtain ⟨m, hm⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ (x u ⊗ x w))
    ((β_ (x u) (x w)).hom ≫ (β_ (x w) (x u)).hom)
  have hκ : κ ≠ 0 := fun h0 => by
    have h2 := twistScalar_smul_id ℂ θ (hbij w)
    rw [htw, h0, zero_smul] at h2
    apply id_nonzero (x w)
    have h3 : θ.hom.app (x w) ≫ θ.inv.app (x w) = 𝟙 (x w) := θ.hom_inv_id_app (x w)
    rw [← h2] at h3
    rw [← h3, Limits.zero_comp]
  have hm1 : m = -1 := by
    have h2 := hθ.twistScalar_tensor_of_doubleBraiding (hbij u) (hbij w)
      (id_nonzero (x u ⊗ x w)) hm.symm
    rw [twistScalar_eq_of_iso ℂ θ (hx.tensor_iso u w).some, htuw, htu, htw] at h2
    have h3 : (m + 1) * κ = 0 := by linear_combination h2
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h3).resolve_right hκ)
  subst hm1
  have ho : Anticentralize (x u) (x w) := hm.symm
  have hβ : (β_ (x u) (x u)).hom = -𝟙 (x u ⊗ x u) := by
    rw [hθ.braiding_self_eq_twistScalar_smul (hinv u) (hd u), htu, neg_one_smul]
  have hbb : (β_ (x u) (x u)).hom ≫ (β_ (x u) (x u)).hom = (1 : ℂ) • 𝟙 (x u ⊗ x u) := by
    rw [hβ, one_smul]
    simp
  have ho' : Anticentralize (x u) (x u ⊗ x w) := by
    have h2 := doubleBraiding_tensor_right_of_smul hbb hm.symm
    rw [one_mul] at h2
    exact h2
  obtain ⟨t⟩ := hx.tensor_iso u w
  have hM : HasTrivialMugerCenter M := by
    rw [hasTrivialMugerCenter_iff_forall_simple ℂ]
    intro X hX hT
    obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso X hX
    rcases hG g with rfl | rfl | rfl | rfl
    · exact ⟨i ≪≫ one⟩
    · exact (ho.not_centralize e ((hT (x w) trivial).of_iso_left i)).elim
    · exact (ho.not_centralize e ((hT (x u) trivial).of_iso_left i).symm).elim
    · exact (ho'.not_centralize e
        ((hT (x u) trivial).of_iso_left (i ≪≫ t.symm)).symm).elim
  obtain ⟨ι, hB, hι, ⟨φ⟩⟩ := exists_isMinimalExtension_of_fermion hM e hβ (fun Y hY hc => by
      obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso Y hY
      rcases hG g with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨i ≪≫ one⟩
      · exact Or.inr ⟨i⟩
      · exact (ho.not_centralize e (hc.of_iso_left i).symm).elim
      · exact (ho'.not_centralize e (hc.of_iso_left (i ≪≫ t.symm)).symm).elim)
  refine ⟨ι, hB, hι, ⟨φ⟩, Or.inl ⟨x w, hs w, isOdd_of_iso φ.symm hm.symm, ?_⟩⟩
  rw [hθ.braiding_self_eq_twistScalar_smul (hinv w) (hd w), htw]

end StandardForms.SixteenFold
