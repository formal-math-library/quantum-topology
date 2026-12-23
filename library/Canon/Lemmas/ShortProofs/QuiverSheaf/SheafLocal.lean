/-
Coherent and Azumaya sheaves of algebras from an affine cover.
-/
import Canon.Lemmas.ShortProofs.QuiverSheaf.AzumayaLocal
import Canon.ShortProofs.AlgebraSheaf
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Coherent and Azumaya sheaves of algebras from an affine cover

A quasi-coherent sheaf of algebras is coherent, respectively Azumaya on an open set, as soon as
it is so on the members of an affine cover, for coherence one of Noetherian rings of functions.

## Main results

* `ShortProofs.QuiverSheaf.isCoherent_of_cover`: finiteness over Noetherian rings.
* `ShortProofs.QuiverSheaf.isAzumayaOn_of_cover`: the Azumaya property.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace ShortProofs.QuiverSheaf

open AlgebraSheaf

variable {X : Scheme.{u}} {A : TopCat.Sheaf RingCat.{u} X} {ι : X.ringCatSheaf ⟶ A}
  (hc : IsCentral A ι)

/-- The sections over a smaller open set, as an algebra over the functions on a larger one. -/
abbrev resAlgebra {U V : X.Opens} (h : V ≤ U) : Algebra Γ(X, U) (A.presheaf.obj (op V)) :=
  RingHom.toAlgebra' ((ι.hom.app (op V)).hom.comp (X.presheaf.map (homOfLE h).op).hom)
    fun _ => hc V _

/-- Restriction commutes with the structure map. -/
theorem res_app {U V : X.Opens} (h : V ≤ U) (r : Γ(X, U)) :
    (A.presheaf.map (homOfLE h).op).hom (ι.hom.app (op U) r) =
      ι.hom.app (op V) ((X.presheaf.map (homOfLE h).op).hom r) :=
  (ConcreteCategory.congr_hom (ι.hom.naturality (homOfLE h).op) r).symm

/-- Restriction as a map of algebras over the functions on the larger open set. -/
def resAlgHom {U V : X.Opens} (h : V ≤ U) :
    letI := sectionsAlgebra A ι hc U
    letI := resAlgebra hc h
    A.presheaf.obj (op U) →ₐ[Γ(X, U)] A.presheaf.obj (op V) :=
  letI := sectionsAlgebra A ι hc U
  letI := resAlgebra hc h
  { (A.presheaf.map (homOfLE h).op).hom with commutes' := res_app h }

variable (hq : ∀ (U : X.affineOpens) (g : Γ(X, U)), InvertsOn A ι U g)

include hq in
/-- The restriction to a basic open set is a localisation. -/
theorem isLocalizedModule_resAlgHom (U : X.affineOpens) (g : Γ(X, U)) :
    letI := sectionsAlgebra A ι hc U
    letI := resAlgebra hc (X.basicOpen_le g)
    IsLocalizedModule (Submonoid.powers g) (resAlgHom hc (X.basicOpen_le g)).toLinearMap := by
  let := sectionsAlgebra A ι hc U
  let := resAlgebra hc (X.basicOpen_le g)
  obtain ⟨hu, hs, hk⟩ := hq U g
  refine ⟨fun x => ?_, fun y => ?_, fun {a b} e => ?_⟩
  · obtain ⟨_, n, rfl⟩ := x
    simp only [map_pow]
    refine IsUnit.pow n ((Module.End.isUnit_iff _).2 ?_)
    rw [res_app] at hu
    obtain ⟨w, hw⟩ := hu
    refine Function.bijective_iff_has_inverse.2 ⟨fun z => ↑w⁻¹ * z, fun z => ?_, fun z => ?_⟩
    · rw [Module.algebraMap_end_apply, Algebra.smul_def]
      exact (congrArg (fun v => ↑w⁻¹ * (v * z)) hw.symm).trans (w.inv_mul_cancel_left z)
    · rw [Module.algebraMap_end_apply, Algebra.smul_def]
      exact (congrArg (fun v => v * (↑w⁻¹ * z)) hw.symm).trans (w.mul_inv_cancel_left z)
  · obtain ⟨a, n, ha⟩ := hs y
    refine ⟨⟨a, ⟨g ^ n, n, rfl⟩⟩, ?_⟩
    rw [Submonoid.smul_def, Algebra.smul_def]
    refine Eq.trans ?_ ha.symm
    refine congrArg (· * y) ?_
    refine Eq.trans ?_ (congrArg _ (map_pow (ι.hom.app (op U.1)).hom g n))
    exact (res_app (X.basicOpen_le g) (g ^ n)).symm
  · obtain ⟨n, hn⟩ := hk (a - b) ((map_sub _ a b).trans (sub_eq_zero.2 e))
    refine ⟨⟨g ^ n, n, rfl⟩, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, ← sub_eq_zero, ← smul_sub, Algebra.smul_def,
      map_pow]
    exact hn

/-- Functions, sections and sections on a basic open set form a tower. -/
theorem isScalarTower_res (U : X.Opens) (g : Γ(X, U)) :
    letI := resAlgebra hc (X.basicOpen_le g)
    letI := sectionsAlgebra A ι hc (X.basicOpen g)
    IsScalarTower Γ(X, U) Γ(X, X.basicOpen g) (A.presheaf.obj (op (X.basicOpen g))) :=
  let := resAlgebra hc (X.basicOpen_le g)
  let := sectionsAlgebra A ι hc (X.basicOpen g)
  IsScalarTower.of_algebraMap_eq fun _ => rfl

include hq in
/-- **Coherence from an affine cover** by spectra of Noetherian rings. -/
theorem isCoherent_of_cover {κ : Type*} (V : κ → X.affineOpens)
    (hV : ⨆ i, (V i : X.Opens) = ⊤) (hN : ∀ i, IsNoetherianRing Γ(X, V i))
    (H : ∀ i, letI := sectionsAlgebra A ι hc (V i)
      Module.Finite Γ(X, V i) (A.presheaf.obj (op (V i : X.Opens)))) : IsCoherent A ι := by
  have := isLocallyNoetherian_of_affine_cover hV hN
  refine ⟨hc, hq, fun U => ?_⟩
  suffices h : letI := sectionsAlgebra A ι hc U
      Module.Finite Γ(X, U) (A.presheaf.obj (op (U : X.Opens))) by
    have := IsLocallyNoetherian.component_noetherian U
    let := sectionsAlgebra A ι hc U
    exact ⟨h, fun n φ => IsNoetherian.noetherian _⟩
  induction U using of_affine_open_cover V hV with
  | basicOpen U g hU =>
    let := sectionsAlgebra A ι hc U
    let := resAlgebra hc (X.basicOpen_le g)
    let := sectionsAlgebra A ι hc (X.basicOpen g)
    have := U.2.isLocalization_basicOpen g
    have := isScalarTower_res hc U.1 g
    have := isLocalizedModule_resAlgHom hc hq U g
    change Module.Finite Γ(X, X.basicOpen g) (A.presheaf.obj (op (X.basicOpen g)))
    exact Module.Finite.of_isLocalizedModule (Submonoid.powers g) (Rₚ := Γ(X, X.basicOpen g))
      (resAlgHom hc (X.basicOpen_le g)).toLinearMap
  | openCover U s hs hU =>
    let := sectionsAlgebra A ι hc U
    let (g : s) := resAlgebra hc (X.basicOpen_le g.1)
    let (g : s) := sectionsAlgebra A ι hc (X.basicOpen g.1)
    have (g : s) := U.2.isLocalization_basicOpen g.1
    have (g : s) := isScalarTower_res hc U.1 g.1
    have (g : s) := isLocalizedModule_resAlgHom hc hq U g.1
    exact Module.Finite.of_localizationSpan_finite' (Rₚ := fun g : s => Γ(X, X.basicOpen g.1)) s hs
      (fun g => (resAlgHom hc (X.basicOpen_le g.1)).toLinearMap) hU
  | hU i => exact H i

include hq in
/-- **The Azumaya property from an affine cover.** -/
theorem isAzumayaOn_of_cover {κ : Type*} (V : κ → X.affineOpens) (W : X.Opens)
    (hV : W ≤ ⨆ i, (V i : X.Opens))
    (H : ∀ i, letI := sectionsAlgebra A ι hc (V i)
      IsAzumaya Γ(X, V i) (A.presheaf.obj (op (V i : X.Opens)))) : IsAzumayaOn A ι W := by
  refine ⟨hc, hq, fun U hU => ?_⟩
  let P : X.Opens → Prop := fun O =>
    letI := sectionsAlgebra A ι hc O
    IsAzumaya Γ(X, O) (A.presheaf.obj (op O))
  have key : ∀ x : U.1, ∃ f : Γ(X, U), ↑x ∈ X.basicOpen f ∧ P (X.basicOpen f) := fun x => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hV (hU x.2))
    obtain ⟨f, g, e, hf⟩ := exists_basicOpen_le_affine_inter U.2 (V i).2 x.1 ⟨x.2, hi⟩
    refine ⟨f, hf, ?_⟩
    rw [e]
    let := sectionsAlgebra A ι hc (V i)
    let := resAlgebra hc (X.basicOpen_le g)
    let := sectionsAlgebra A ι hc (X.basicOpen g)
    have := (V i).2.isLocalization_basicOpen g
    have := isScalarTower_res hc (V i).1 g
    have := isLocalizedModule_resAlgHom hc hq (V i) g
    have := H i
    exact isAzumaya_of_isLocalizedModule (R' := Γ(X, X.basicOpen g)) (Submonoid.powers g)
      (resAlgHom hc (X.basicOpen_le g))
  choose f hf hP using key
  let := sectionsAlgebra A ι hc U
  let (g : Set.range f) := resAlgebra hc (X.basicOpen_le g.1)
  let (g : Set.range f) := sectionsAlgebra A ι hc (X.basicOpen g.1)
  have (g : Set.range f) := U.2.isLocalization_basicOpen g.1
  have (g : Set.range f) := isScalarTower_res hc U.1 g.1
  have (g : Set.range f) := isLocalizedModule_resAlgHom hc hq U g.1
  refine isAzumaya_of_span (Set.range f) ?_ (fun g => Γ(X, X.basicOpen g.1))
    (fun g => A.presheaf.obj (op (X.basicOpen g.1))) (fun g => resAlgHom hc (X.basicOpen_le g.1))
    fun g => by
      obtain ⟨_, x, rfl⟩ := g
      exact hP x
  rw [← U.2.self_le_iSup_basicOpen_iff]
  exact fun x hx => Opens.mem_iSup.2 ⟨⟨_, ⟨x, hx⟩, rfl⟩, hf ⟨x, hx⟩⟩

end ShortProofs.QuiverSheaf

end
