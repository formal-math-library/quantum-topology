/-
Torsors given by their rings of functions and torsors of schemes.
-/
import Canon.CharacterStack.Torsor
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Order
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Affine torsors as schemes

Let `G = Spec H` be an affine group scheme of finite presentation over a field `k`.  A torsor under
`G` over `Spec R` may be given by its ring of functions or as a scheme.  The spectrum turns the one
into the other, and every torsor of schemes over `Spec R` comes from a ring of functions.

## Main results

* `SharedLemmasB.AffineTorsorSpectrum.exists_isSpectrum`: every torsor given by its functions has a
  spectrum.
* `SharedLemmasB.AffineTorsorSpectrum.exists_isSpectrum_of_schemeTorsor`: every torsor of schemes
  over an affine base is the spectrum of one.
* `SharedLemmasB.AffineTorsorSpectrum.nonempty_iso_iff`: the isomorphisms agree.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor
open scoped TensorProduct

namespace SharedLemmasB.AffineTorsorSpectrum

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R : Type u} [CommRing R]
  [Algebra k R]

section Kernel

variable {A : Type u} [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]

variable (k R A) in
/-- The kernel of the projection to the tensor product over the base. -/
theorem ker_mapOfCompatibleSMul :
    RingHom.ker (Algebra.TensorProduct.mapOfCompatibleSMul R k k A A) =
      Ideal.span (Set.range fun r : R =>
        algebraMap R A r ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] algebraMap R A r) := by
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.2 ?_)
  · have hx' : x ∈ (TensorProduct.mapOfCompatibleSMul R k R A A).ker := hx
    rw [TensorProduct.AlgebraTensorModule.ker_mapOfCompatibleSMul] at hx'
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x h =>
      obtain ⟨r, a, b, rfl⟩ := h
      have : (r • a) ⊗ₜ[k] b - a ⊗ₜ[k] (r • b) =
          a ⊗ₜ[k] b * (algebraMap R A r ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] algebraMap R A r) := by
        simp [mul_sub, Algebra.smul_def, mul_comm]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩)
    | zero => exact zero_mem _
    | add x y _ _ h h' => exact add_mem h h'
    | smul r x _ h =>
      rw [← algebraMap_smul A, ← one_mul x, ← smul_mul_assoc]
      exact Ideal.mul_mem_left _ _ h
  · rintro _ ⟨r, rfl⟩
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- The shear map is bijective exactly when the canonical map is onto and has the kernel of the
projection to the tensor product over the base. -/
theorem bijective_relShear_iff {ρ : RightComodule k H A} (hρ : ρ.IsAlgebraCoaction)
    (hR : ρ.IsInvariantOver R) :
    Function.Bijective (hρ.relShear hR) ↔
      Function.Surjective (AffineGroup.canonicalMap hρ.algHom) ∧
        RingHom.ker (AffineGroup.canonicalMap hρ.algHom) =
          Ideal.span (Set.range fun r : R =>
            algebraMap R A r ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] algebraMap R A r) := by
  have h : ∀ x, AffineGroup.canonicalMap hρ.algHom x =
      hρ.relShear hR (Algebra.TensorProduct.mapOfCompatibleSMul R k k A A x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [AffineGroup.canonicalMap]
  have hs := Algebra.TensorProduct.mapOfCompatibleSMul_surjective R k k A A
  rw [← ker_mapOfCompatibleSMul]
  constructor
  · rintro ⟨hi, hj⟩
    refine ⟨fun y => ?_, Ideal.ext fun x => ?_⟩
    · obtain ⟨z, rfl⟩ := hj y
      obtain ⟨x, rfl⟩ := hs z
      exact ⟨x, h x⟩
    · rw [RingHom.mem_ker, RingHom.mem_ker, h, map_eq_zero_iff _ hi]
  · rintro ⟨hj, hk⟩
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
    · obtain ⟨x, rfl⟩ := hs z
      have : x ∈ RingHom.ker (AffineGroup.canonicalMap hρ.algHom) := (h x).trans hz
      rwa [hk] at this
    · obtain ⟨x, rfl⟩ := hj y
      exact ⟨_, (h x).symm⟩

end Kernel

/-- The scheme torsor `Q` is the spectrum of the torsor `P`: an isomorphism of its total space with
the spectrum of the functions on `P` carries the projection and the action to the structure map and
the coaction. -/
def IsSpectrum (P : AffineGroup.Torsor k H R)
    (Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of R)).asOver (Spec (.of k)))) : Prop :=
  ∃ e : Q.tot ≅ (Spec (.of P.carrier)).asOver (Spec (.of k)),
    e.inv ≫ Q.proj = algHomEquivSpec P.str ∧
      (specTensorIso P.carrier H).hom ≫ lift (fst _ _ ≫ e.inv) (snd _ _) ≫ Q.act =
        algHomEquivSpec P.coact ≫ e.inv

/-- The functions on a torsor are an algebra over the functions on the base. -/
local instance baseAlgebra (P : AffineGroup.Torsor k H R) : Algebra R P.carrier :=
  P.str.toRingHom.toAlgebra

/-- The structure map is one of `k`-algebras. -/
local instance isScalarTower (P : AffineGroup.Torsor k H R) : IsScalarTower k R P.carrier :=
  .of_algebraMap_eq fun c => (P.str.commutes c).symm

/-- The functions on a torsor as a comodule. -/
def comodule (P : AffineGroup.Torsor k H R) : RightComodule k H P.carrier :=
  .ofAlgHom P.coact (LinearMap.ext P.coassoc) (LinearMap.ext fun b => by
    simp [P.counit b])

/-- The coaction of a torsor is a map of algebras. -/
theorem isAlgebraCoaction_comodule (P : AffineGroup.Torsor k H R) :
    (comodule P).IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

/-- The functions on a torsor have the torsor property. -/
theorem isTorsor_comodule (P : AffineGroup.Torsor k H R) :
    (isAlgebraCoaction_comodule P).IsTorsor R :=
  have hR : (comodule P).IsInvariantOver R := fun r =>
    RightComodule.mem_invariants.2 (P.coact_str r)
  ⟨hR, P.faithfullyFlat, (bijective_relShear_iff (isAlgebraCoaction_comodule P) hR).2
    ⟨P.canonicalMap_surjective, P.ker_canonicalMap⟩⟩

/-- A torsor of schemes with the functions of a torsor as its model is the spectrum of that
torsor, and conversely. -/
theorem isSpectrum_iff {P : AffineGroup.Torsor k H R}
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of R)).asOver (Spec (.of k)))} :
    IsSpectrum P Q ↔ ∃ e, IsModel Q (isAlgebraCoaction_comodule P) e :=
  have ha : (isAlgebraCoaction_comodule P).algHom = P.coact := rfl
  have hs : IsScalarTower.toAlgHom k R P.carrier = P.str := rfl
  ⟨fun ⟨e, h, h'⟩ => ⟨e, isTorsor_comodule P, by rw [hs, h], by rw [ha, h']⟩,
    fun ⟨e, h⟩ => ⟨e, by rw [h.inv_proj, hs], by rw [h.act_eq, ha]⟩⟩

/-- **Every torsor given by its functions has a spectrum**, a torsor of schemes. -/
theorem exists_isSpectrum [Algebra.FinitePresentation k H] (P : AffineGroup.Torsor k H R) :
    ∃ Q, IsSpectrum P Q :=
  have := (isTorsor_comodule P).finitePresentation
  ⟨_, isSpectrum_iff.2 ⟨_, isModel_ofAlgebra _ (isTorsor_comodule P)⟩⟩

/-- **Every torsor of schemes over an affine base is the spectrum of a torsor given by its
functions.** -/
theorem exists_isSpectrum_of_schemeTorsor (Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    ((Spec (.of R)).asOver (Spec (.of k)))) :
    ∃ P : AffineGroup.Torsor k H R, IsSpectrum P Q := by
  obtain ⟨A, _, _, _, _, ρ, hρ, e, h⟩ := exists_isModel Q
  obtain ⟨h1, h2⟩ := (bijective_relShear_iff hρ h.isTorsor.isInvariantOver).1
    h.isTorsor.bijective_relShear
  exact ⟨{
    carrier := A
    str := IsScalarTower.toAlgHom k R A
    coact := hρ.algHom
    coact_str := fun r => RightComodule.mem_invariants.1 (h.isTorsor.isInvariantOver r)
    coassoc := LinearMap.congr_fun ρ.coassoc
    counit := fun b => (TensorProduct.rid k A).injective (by
      simpa using LinearMap.congr_fun ρ.coact_counit b)
    faithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.2 h.isTorsor.faithfullyFlat
    canonicalMap_surjective := h1
    ker_canonicalMap := h2 }, e, h.inv_proj, h.act_eq⟩

/-- **The isomorphisms agree**: spectra of two torsors over one base are isomorphic exactly when
there is a map between the functions that respects structure map and coaction. -/
theorem nonempty_iso_iff {P P' : AffineGroup.Torsor k H R}
    {Q Q' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of R)).asOver (Spec (.of k)))} (h : IsSpectrum P Q) (h' : IsSpectrum P' Q') :
    Nonempty (Q ≅ Q') ↔ ∃ φ, AffineGroup.Torsor.IsHom (AlgHom.id k R) P' P φ := by
  obtain ⟨e, he⟩ := isSpectrum_iff.1 h
  obtain ⟨e', he'⟩ := isSpectrum_iff.1 h'
  have h2 : e.inv ≫ Q.proj = algHomEquivSpec P.str := he.inv_proj
  have h2' : e'.inv ≫ Q'.proj = algHomEquivSpec P'.str := he'.inv_proj
  constructor
  · rintro ⟨i⟩
    obtain ⟨φ, hφ⟩ := algHomEquivSpec.surjective (e.inv ≫ i.hom.hom ≫ e'.hom)
    have hi : i.hom.hom = e.hom ≫ algHomEquivSpec φ ≫ e'.inv := by simp [hφ]
    refine ⟨φ, fun r => ?_, fun b => ?_⟩
    · have : φ.comp P'.str = P.str := algHomEquivSpec.injective (by
        rw [algHomEquivSpec_comp, hφ, ← h2', ← h2, ← i.hom.hom_proj]
        simp)
      exact DFunLike.congr_fun this r
    · have := he.isEquivariant_of_act_comp he' φ _ hi i.hom.act_hom
      exact (LinearMap.congr_fun this b).symm
  · rintro ⟨φ, hφ, hφ'⟩
    have : φ.comp P'.str = P.str := AlgHom.ext hφ
    let m : Q ⟶ Q' :=
      { hom := e.hom ≫ algHomEquivSpec φ ≫ e'.inv
        hom_proj := by
          rw [Category.assoc, Category.assoc, h2', ← algHomEquivSpec_comp, this, ← h2,
            Iso.hom_inv_id_assoc]
        act_hom := he.act_comp_algHomEquivSpec he' φ (LinearMap.ext fun b => (hφ' b).symm) }
    exact ⟨asIso m⟩

end SharedLemmasB.AffineTorsorSpectrum
