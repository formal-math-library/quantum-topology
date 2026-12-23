/-
Restriction of associated bundles to a divisor in a chart.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Rows

/-!
# Associated bundles on a divisor

The sections of the bundle of a comatrix over the closed subscheme of a chart cut out by an ideal.
They are functorial for maps of torsors, and equivariant derivations act on them.

* `SatakeTheory.CoarseFunctor.EvalModule`: the sections over a closed subscheme.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ}

section

variable {R R' A : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing A]
  [Algebra k A]

variable (k) in
/-- The functions on a constant closed subscheme of a chart. -/
abbrev constIdeal (R : Type u) [CommRing R] [Algebra k R] (I : Ideal A) : Ideal (R ⊗[k] A) :=
  I.map (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)

/-- The ideal of a constant closed subscheme is preserved by the extension of every linear map of
the parameters. -/
theorem rTensor_mem_constIdeal (I : Ideal A) (d : R →ₗ[k] R') {b : R ⊗[k] A}
    (hb : b ∈ constIdeal k R I) : d.rTensor A b ∈ constIdeal k R' I := by
  obtain ⟨z, rfl⟩ := (Ideal.map_includeRight_eq (R := k) (A := R) I).le hb
  refine (Ideal.map_includeRight_eq (R := k) (A := R') I).ge ⟨d.rTensor _ z, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

/-- The sections over a constant closed subscheme of a chart of the bundle of a comatrix. -/
def EvalModule (P : AffineTorsor k H (R ⊗[k] A)) (c : Fin n → Fin n → H) (I : Ideal A) : Type u :=
  P.rows c ⧸ constIdeal k R I • (⊤ : Submodule (R ⊗[k] A) (P.rows c))

namespace EvalModule

variable (P : AffineTorsor k H (R ⊗[k] A)) (c : Fin n → Fin n → H) (I : Ideal A)

instance : AddCommGroup (EvalModule P c I) :=
  inferInstanceAs (AddCommGroup (P.rows c ⧸ _))

instance : Module (R ⊗[k] A) (EvalModule P c I) :=
  inferInstanceAs (Module (R ⊗[k] A) (P.rows c ⧸ _))

instance {S : Type*} [CommRing S] [Algebra k S] [Algebra S R] : Module S (EvalModule P c I) :=
  Module.compHom _ ((algebraMap R (R ⊗[k] A)).comp (algebraMap S R))

instance : IsScalarTower R (R ⊗[k] A) (EvalModule P c I) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

instance {S : Type*} [CommRing S] [Algebra k S] [Algebra S R] :
    IsScalarTower S R (EvalModule P c I) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Restriction of sections to the closed subscheme. -/
def mk : P.rows c →ₗ[R ⊗[k] A] EvalModule P c I :=
  Submodule.mkQ _

theorem mk_surjective : Function.Surjective (mk P c I) :=
  Submodule.mkQ_surjective _

theorem mk_eq_zero {v : P.rows c} :
    mk P c I v = 0 ↔ v ∈ constIdeal k R I • (⊤ : Submodule (R ⊗[k] A) (P.rows c)) :=
  Submodule.Quotient.mk_eq_zero _

end EvalModule

variable {f : R →ₐ[k] R'} {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R' ⊗[k] A)}
  {c : Fin n → Fin n → H} {I : Ideal A}

/-- A map of torsors over a chart preserves the sections vanishing on a closed subscheme. -/
theorem mapRows_mem_constIdeal
    (g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P') {v : P.rows c}
    (hv : v ∈ constIdeal k R I • (⊤ : Submodule (R ⊗[k] A) (P.rows c))) :
    g.mapRows v ∈ constIdeal k R' I • (⊤ : Submodule (R' ⊗[k] A) (P'.rows c)) := by
  induction hv using Submodule.smul_induction_on' with
  | smul b hb w _ =>
    rw [g.mapRows_smul]
    exact Submodule.smul_mem_smul (rTensor_mem_constIdeal I f.toLinearMap hb) trivial
  | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

/-- An equivariant derivation over a derivation of the parameters preserves the sections vanishing
on a closed subscheme. -/
theorem IsTorsorDerivation.mapRows_mem_constIdeal
    {g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P'} {d : R →ₗ[k] R'}
    {δ : P →ₗ[k] P'} (h : IsTorsorDerivation g (d.rTensor A) δ) {v : P.rows c}
    (hv : v ∈ constIdeal k R I • (⊤ : Submodule (R ⊗[k] A) (P.rows c))) :
    h.mapRows v ∈ constIdeal k R' I • (⊤ : Submodule (R' ⊗[k] A) (P'.rows c)) := by
  induction hv using Submodule.smul_induction_on' with
  | smul b hb w _ =>
    rw [h.mapRows_smul]
    exact add_mem (Submodule.smul_mem_smul (rTensor_mem_constIdeal I f.toLinearMap hb) trivial)
      (Submodule.smul_mem_smul (rTensor_mem_constIdeal I d hb) trivial)
  | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

namespace EvalModule

/-- The map of sections over a closed subscheme induced by a map of torsors. -/
def map (g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P') :
    EvalModule P c I →ₛₗ[f.toRingHom] EvalModule P' c I where
  toFun := QuotientAddGroup.map
    (constIdeal k R I • (⊤ : Submodule (R ⊗[k] A) (P.rows c))).toAddSubgroup
    (constIdeal k R' I • (⊤ : Submodule (R' ⊗[k] A) (P'.rows c))).toAddSubgroup
    g.mapRows.toAddMonoidHom fun _ hv ↦ mapRows_mem_constIdeal g hv
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨v, rfl⟩ := mk_surjective P c I x
    exact congrArg (mk P' c I) ((g.mapRows_smul _ v).trans (by simp))

/-- The action of an equivariant derivation on the sections over a closed subscheme. -/
def derivation {g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P'}
    {d : R →ₗ[k] R'} {δ : P →ₗ[k] P'} (h : IsTorsorDerivation g (d.rTensor A) δ) :
    EvalModule P c I →+ EvalModule P' c I :=
  QuotientAddGroup.map (constIdeal k R I • (⊤ : Submodule (R ⊗[k] A) (P.rows c))).toAddSubgroup
    (constIdeal k R' I • (⊤ : Submodule (R' ⊗[k] A) (P'.rows c))).toAddSubgroup
    h.mapRows.toAddMonoidHom fun _ hv ↦ h.mapRows_mem_constIdeal hv

section Derivation

variable {g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P'}
  {d : R →ₗ[k] R'} {δ : P →ₗ[k] P'} (h : IsTorsorDerivation g (d.rTensor A) δ)

/-- The Leibniz rule over the parameters. -/
theorem derivation_smul (r : R) (e : EvalModule P c I) :
    derivation h (r • e) = f r • derivation h e + d r • map g e := by
  obtain ⟨v, rfl⟩ := mk_surjective P c I e
  exact congrArg (mk P' c I) ((h.mapRows_smul _ v).trans (by simp))

end Derivation

end EvalModule

end

end SatakeTheory.CoarseFunctor
