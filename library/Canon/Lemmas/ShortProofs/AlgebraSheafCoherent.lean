/-
Coherent sheaves of algebras on schemes that need not be Noetherian.
-/
import Canon.Lemmas.ShortProofs.CoherentRing
import Canon.ShortProofs.AlgebraSheaf
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Coherence is local, and a coherent structure sheaf that is not Noetherian

## Main results

* `ShortProofs.AlgebraSheafCoherent.isCoherent_of_cover`: a quasi-coherent algebra whose sections
  over the members of one affine open cover are coherent modules is coherent.
* `ShortProofs.AlgebraSheafCoherent.isCoherent_structureSheaf_iff`: the structure sheaf of the
  spectrum of a ring is coherent exactly when the ring is.
* `ShortProofs.AlgebraSheafCoherent.isCoherent_mvPolynomial`: so it is for the polynomials over the
  integers in countably many variables, a ring that is not Noetherian.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite CoherentRing

namespace ShortProofs.AlgebraSheafCoherent

variable {X : Scheme.{u}} {A : TopCat.Sheaf RingCat.{u} X} {ι : X.ringCatSheaf ⟶ A}

/-- The sections over the affine open `U` are a coherent module. -/
abbrev CoherentOn (hc : AlgebraSheaf.IsCentral A ι) (U : X.affineOpens) : Prop :=
  letI := AlgebraSheaf.sectionsAlgebra A ι hc U
  Module.Finite Γ(X, U) (A.presheaf.obj (op (U : X.Opens))) ∧
    ∀ (n : ℕ) (φ : (Fin n → Γ(X, U)) →ₗ[Γ(X, U)] A.presheaf.obj (op (U : X.Opens))),
      (LinearMap.ker φ).FG

/-- The sections of `A` over a basic open of `U`, as an algebra over the functions on `U`. -/
abbrev resAlgebra (hc : AlgebraSheaf.IsCentral A ι) (U : X.Opens) (g : Γ(X, U)) :
    Algebra Γ(X, U) (A.presheaf.obj (op (X.basicOpen g))) :=
  letI := AlgebraSheaf.sectionsAlgebra A ι hc (X.basicOpen g)
  RingHom.toAlgebra' ((algebraMap Γ(X, X.basicOpen g) (A.presheaf.obj (op (X.basicOpen g)))).comp
    (algebraMap Γ(X, U) Γ(X, X.basicOpen g))) fun _ a => hc (X.basicOpen g) _ a

/-- Restriction of the sections of `A` to a basic open, as a map of algebras. -/
def resMap (hc : AlgebraSheaf.IsCentral A ι) (U : X.Opens) (g : Γ(X, U)) :
    letI := AlgebraSheaf.sectionsAlgebra A ι hc U
    letI := resAlgebra hc U g
    A.presheaf.obj (op U) →ₐ[Γ(X, U)] A.presheaf.obj (op (X.basicOpen g)) :=
  letI := AlgebraSheaf.sectionsAlgebra A ι hc U
  letI := resAlgebra hc U g
  { (A.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom with
    commutes' := fun c => congrArg (fun k => k.hom c)
      (ι.hom.naturality (homOfLE (X.basicOpen_le g)).op).symm }

/-- Where `A` is quasi-coherent, that restriction is a localisation. -/
theorem isLocalizedModule_resMap (hc : AlgebraSheaf.IsCentral A ι) (U : X.Opens) (g : Γ(X, U))
    (h : AlgebraSheaf.InvertsOn A ι U g) :
    letI := AlgebraSheaf.sectionsAlgebra A ι hc U
    letI := resAlgebra hc U g
    IsLocalizedModule (Submonoid.powers g) (resMap hc U g).toLinearMap := by
  let := AlgebraSheaf.sectionsAlgebra A ι hc U
  let := resAlgebra hc U g
  exact isLocalizedModule_of_inverts g (resMap hc U g) h.1 h.2.1 h.2.2

/-- A quasi-coherent algebra is coherent as soon as its sections over the members of one affine
open cover are coherent modules. -/
theorem isCoherent_of_cover (hc : AlgebraSheaf.IsCentral A ι)
    (hq : ∀ (U : X.affineOpens) (g : Γ(X, U)), AlgebraSheaf.InvertsOn A ι U g) {κ : Type*}
    (W : κ → X.affineOpens) (hW : (⨆ i, W i : X.Opens) = ⊤) (h : ∀ i, CoherentOn hc (W i)) :
    AlgebraSheaf.IsCoherent A ι := by
  refine ⟨hc, hq, fun U => ?_⟩
  change CoherentOn hc U
  refine of_affine_open_cover W hW U (fun U g hU => ?_) (fun U s hs hU => ?_) h
  · let := AlgebraSheaf.sectionsAlgebra A ι hc U
    let := AlgebraSheaf.sectionsAlgebra A ι hc (X.basicOpen g)
    let := resAlgebra hc U g
    have : IsScalarTower Γ(X, U) Γ(X, X.basicOpen g) (A.presheaf.obj (op (X.basicOpen g))) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have := U.2.isLocalization_basicOpen g
    have := isLocalizedModule_resMap hc U g (hq U g)
    have := hU.1
    have hf : Module.Finite Γ(X, X.basicOpen g) (A.presheaf.obj (op (X.basicOpen g))) :=
      Module.Finite.of_isLocalizedModule (Submonoid.powers g) (resMap hc U g).toLinearMap
    have hk := ker_fg_of_isLocalizedModule (S := Γ(X, X.basicOpen g)) (Submonoid.powers g)
      (resMap hc U g).toLinearMap hU.2
    exact ⟨hf, hk⟩
  · let := AlgebraSheaf.sectionsAlgebra A ι hc U
    let (g : s) := AlgebraSheaf.sectionsAlgebra A ι hc (X.basicOpen g.1)
    let (g : s) := resAlgebra hc U g.1
    have (g : s) : IsScalarTower Γ(X, U) Γ(X, X.basicOpen g.1)
        (A.presheaf.obj (op (X.basicOpen g.1))) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have (g : s) := U.2.isLocalization_basicOpen g.1
    have (g : s) := isLocalizedModule_resMap hc U g.1 (hq U g.1)
    exact ⟨Module.Finite.of_localizationSpan_finite' s hs (Rₚ := fun g => Γ(X, X.basicOpen g.1))
      (fun g => (resMap hc U g.1).toLinearMap) fun g => (hU g).1,
      ker_fg_of_span s hs (S := fun g => Γ(X, X.basicOpen g.1))
      (fun g => (resMap hc U g.1).toLinearMap) fun g => (hU g).2⟩

/-- The structure sheaf of the spectrum of `R` is coherent exactly when the ring `R` is coherent:
kernels of maps from finite free modules to `R` are finitely generated. -/
theorem isCoherent_structureSheaf_iff (R : CommRingCat.{u}) :
    AlgebraSheaf.IsCoherent (Spec R).ringCatSheaf (𝟙 (Spec R).ringCatSheaf) ↔
      ∀ (n : ℕ) (φ : (Fin n → R) →ₗ[R] R), (LinearMap.ker φ).FG := by
  let e : Γ(Spec R, ⊤) ≃+* R := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  constructor
  · rintro ⟨hc, -, hf⟩
    exact ker_fg_of_ringEquiv e (hf ⟨⊤, isAffineOpen_top _⟩).2
  · intro h
    refine isCoherent_of_cover (fun U c a => mul_comm (G := Γ(Spec R, U)) c a) (fun U g => ?_)
      (fun _ : Unit => ⟨⊤, isAffineOpen_top _⟩) (by simp) fun _ =>
        ⟨Module.Finite.self Γ(Spec R, ⊤), ker_fg_of_ringEquiv e.symm h⟩
    have := U.2.isLocalization_basicOpen g
    refine ⟨IsLocalization.Away.algebraMap_isUnit (S := Γ(Spec R, (Spec R).basicOpen g)) g,
      fun (y : Γ(Spec R, (Spec R).basicOpen g)) => ?_, fun (a : Γ(Spec R, U)) ha => ?_⟩
    · obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers g) y
      exact ⟨a, n, h.symm.trans (mul_comm _ _)⟩
    · obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g)
        Γ(Spec R, (Spec R).basicOpen g) a).1 ha
      exact ⟨n, h⟩

/-- The structure sheaf of the spectrum of the polynomials over the integers in countably many
variables is coherent, though that scheme is not locally Noetherian. -/
theorem isCoherent_mvPolynomial :
    let X := Spec (CommRingCat.of (MvPolynomial ℕ ℤ))
    AlgebraSheaf.IsCoherent X.ringCatSheaf (𝟙 X.ringCatSheaf) ∧ ¬ IsLocallyNoetherian X :=
  ⟨(isCoherent_structureSheaf_iff _).2 ker_fg_mvPolynomial, fun h =>
    not_isNoetherianRing_mvPolynomial ℤ (isLocallyNoetherian_Spec.1 h)⟩

end ShortProofs.AlgebraSheafCoherent

end
