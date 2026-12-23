/-
A sheaf of algebras that is Azumaya on a proper open only.
-/
import Canon.Lemmas.ShortProofs.AlgebraSheafModels
import Canon.ShortProofs.AlgebraSheaf
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# An algebra that is Azumaya on a proper open only

For an open `V` of a scheme whose inclusion is affine, the functions on `V` pushed forward are an
Azumaya algebra on `V`.  On two rational points, taking for `V` one of them, this algebra is not
Azumaya on the whole scheme.

## Main results

* `ShortProofs.AlgebraSheafModels.isAzumayaOn_pushforward_ι`.
* `ShortProofs.AlgebraSheafModels.exists_isAzumayaOn_proper`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace ShortProofs.AlgebraSheafModels

open AlgebraSheaf

variable {X Y : Scheme.{u}}

/-- A pushforward along an affine morphism is quasi-coherent. -/
theorem invertsOn_pushforward (f : Y ⟶ X) [IsAffineHom f] (U : X.affineOpens) (g : Γ(X, U)) :
    InvertsOn (pushforward f) (pushforwardMap f) U g := by
  have hW : IsAffineOpen (f ⁻¹ᵁ (U : X.Opens)) := U.2.preimage f
  have hL := hW.isLocalization_of_eq_basicOpen (f.app U g)
    (homOfLE (f.preimage_mono (X.basicOpen_le g))) (Scheme.preimage_basicOpen f g)
  let := (Y.presheaf.map (homOfLE (f.preimage_mono (X.basicOpen_le g))).op).hom.toAlgebra
  refine ⟨IsLocalization.map_units (M := Submonoid.powers (f.app U g))
    Γ(Y, f ⁻¹ᵁ X.basicOpen g) ⟨_, Submonoid.mem_powers _⟩,
    fun (y : Γ(Y, f ⁻¹ᵁ X.basicOpen g)) => ?_, fun (a : Γ(Y, f ⁻¹ᵁ (U : X.Opens))) ha => ?_⟩
  · obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ :=
      IsLocalization.surj (Submonoid.powers (f.app U g)) y
    exact ⟨a, n, h.symm.trans (mul_comm _ _)⟩
  · obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (f.app U g))
      Γ(Y, f ⁻¹ᵁ X.basicOpen g) a).1 ha
    exact ⟨n, h⟩

/-- The functions on an open `V` with affine inclusion are an Azumaya algebra on `V`. -/
theorem isAzumayaOn_pushforward_ι (V : X.Opens) [IsAffineHom V.ι] :
    IsAzumayaOn (pushforward V.ι) (pushforwardMap V.ι) V := by
  have hc : IsCentral (pushforward V.ι) (pushforwardMap V.ι) :=
    fun U _ _ => mul_comm (G := Γ(V, V.ι ⁻¹ᵁ U)) _ _
  refine ⟨hc, invertsOn_pushforward V.ι, fun U hU => ?_⟩
  let := sectionsAlgebra (pushforward V.ι) (pushforwardMap V.ι) hc (U : X.Opens)
  have : IsIso (V.ι.app U) := V.ι.isIso_app U (by simpa using hU)
  exact IsAzumaya.of_AlgEquiv _ _ _ (AlgEquiv.ofBijective (Algebra.ofId Γ(X, U) _)
    (ConcreteCategory.bijective_of_isIso (V.ι.app U)))

/-- Two rational points. -/
private abbrev points : Scheme.{0} := Spec (CommRingCat.of (ℚ × ℚ))

/-- There is an algebra that is Azumaya on a non-empty proper open and not on the whole. -/
theorem exists_isAzumayaOn_proper :
    ∃ (X : Scheme.{0}) (A : TopCat.Sheaf RingCat.{0} X) (ι : X.ringCatSheaf ⟶ A) (V : X.Opens),
      V ≠ ⊥ ∧ IsAzumayaOn A ι V ∧ ¬ IsAzumayaOn A ι ⊤ := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of (ℚ × ℚ))).commRingCatIsoToRingEquiv
  let a : Γ(points, ⊤) := e.symm (1, 0)
  let b : Γ(points, ⊤) := e.symm (0, 1)
  let V : points.Opens := points.basicOpen a
  have hV : IsAffineOpen V := (isAffineOpen_top points).basicOpen a
  have : IsAffine (V : Scheme) := hV
  refine ⟨points, pushforward V.ι, pushforwardMap V.ι, V, ?_, isAzumayaOn_pushforward_ι V, ?_⟩
  · intro h
    obtain ⟨n, hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot a).2 h
    replace hn := congrArg e hn
    simp [a, Prod.ext_iff] at hn
  · rintro ⟨hc, -, h⟩
    let : Algebra Γ(points, ⊤) Γ(V, V.ι ⁻¹ᵁ ⊤) :=
      sectionsAlgebra (pushforward V.ι) (pushforwardMap V.ι) hc ⊤
    have hA : IsAzumaya Γ(points, ⊤) Γ(V, V.ι ⁻¹ᵁ ⊤) := h ⟨⊤, isAffineOpen_top _⟩ le_rfl
    have hu : IsUnit (V.ι.app ⊤ a) := by
      have hle : V.ι ''ᵁ V.ι ⁻¹ᵁ ⊤ ≤ V := fun _ ⟨y, _, hy⟩ => hy ▸ y.2
      have hr := (RingedSpace.isUnit_res_basicOpen points.toRingedSpace a).map
        (points.presheaf.map (homOfLE hle).op).hom
      have key : points.presheaf.map (homOfLE le_top).op a =
          points.presheaf.map (homOfLE hle).op
            (points.presheaf.map (homOfLE (points.basicOpen_le a)).op a) :=
        (congrArg (fun φ : Γ(points, ⊤) ⟶ Γ(points, V.ι ''ᵁ V.ι ⁻¹ᵁ ⊤) => φ a)
          (points.presheaf.map_comp (homOfLE (points.basicOpen_le a)).op (homOfLE hle).op)).trans
            (CommRingCat.comp_apply _ _ a)
      exact (congrArg IsUnit key).mpr hr
    have hab : a * b = 0 := e.injective (by simp [a, b, Prod.ext_iff])
    have hb : V.ι.app ⊤ b = 0 := hu.mul_right_eq_zero.1 (by rw [← map_mul, hab, map_zero])
    have h0 : (algebraMap Γ(points, ⊤) Γ(V, V.ι ⁻¹ᵁ ⊤)) b = algebraMap Γ(points, ⊤) _ 0 := by
      rw [map_zero]; exact hb
    have := congrArg e (@FaithfulSMul.algebraMap_injective _ _ _ _ _ hA.toFaithfulSMul _ _ h0)
    simp [b, Prod.ext_iff] at this

end ShortProofs.AlgebraSheafModels

end
