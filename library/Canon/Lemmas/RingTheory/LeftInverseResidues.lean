import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Left inverses from the residue fields

A linear map from a finite module to a projective module that is injective modulo every maximal
ideal has a left inverse.  Applied to the cokernel of one differential, this turns exactness of a
complex of finite free modules at all closed points into lifting of cocycles.

* `LinearMap.exists_comp_eq_id_of_forall_isMaximal`: the left inverse.
* `LinearMap.exists_comp_eq_of_forall_isMaximal`: lifting of cocycles.
* `Finsupp.exists_eq_comp_of_forall_isMaximal`: the same in coordinates.
-/

open Polynomial

namespace LinearMap

variable {R M L : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup L] [Module R M] [Module R L]

/-- An endomorphism congruent to the identity modulo `I` divides a scalar congruent to one. -/
theorem exists_comp_eq_smul_id_of_range_le [Module.Finite R M] {I : Ideal R} {E : Module.End R M}
    (hE : range (1 - E) ≤ I • ⊤) :
    ∃ a : R, a - 1 ∈ I ∧ ∃ s : Module.End R M, s * E = a • 1 := by
  obtain ⟨p, hp, -, hcoeff, haeval⟩ :=
    exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero R (1 - E) I hE
  let q := p.comp (1 - X)
  have hq : q.eval 0 - 1 ∈ I := by
    rw [eval_comp, eval_sub, eval_one, eval_X, sub_zero, eval_eq_sum_range,
      Finset.sum_range_succ, one_pow, mul_one, hp.coeff_natDegree, add_sub_cancel_right]
    refine sum_mem fun j hj => ?_
    rw [one_pow, mul_one]
    exact Ideal.pow_le_self (by have := Finset.mem_range.1 hj; omega) (hcoeff j)
  have hqE : aeval E q = 0 := by
    rw [aeval_comp, map_sub, map_one, aeval_X, haeval]
  refine ⟨q.eval 0, hq, -aeval E q.divX, ?_⟩
  rw [← divX_mul_X_add q, map_add, map_mul, aeval_X, aeval_C, coeff_zero_eq_eval_zero,
    Algebra.algebraMap_eq_smul_one] at hqE
  rw [neg_mul, neg_eq_iff_add_eq_zero, hqE]

/-- A linear map between modules, injective modulo a maximal ideal, has a left inverse modulo
that ideal. -/
theorem exists_range_sub_comp_le [Module.Projective R L] (g : M →ₗ[R] L) (m : Ideal R)
    [m.IsMaximal]
    (hg : ∀ x, g x ∈ (m • ⊤ : Submodule R L) → x ∈ (m • ⊤ : Submodule R M)) :
    ∃ h : L →ₗ[R] M, range (1 - h ∘ₗ g) ≤ m • ⊤ := by
  let _ := Ideal.Quotient.field m
  have hle : (m • ⊤ : Submodule R M) ≤ (m • ⊤ : Submodule R L).comap g := by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  let f : (M ⧸ (m • ⊤ : Submodule R M)) →ₗ[R] L ⧸ (m • ⊤ : Submodule R L) :=
    Submodule.mapQ _ _ g hle
  let f' : (M ⧸ (m • ⊤ : Submodule R M)) →ₗ[R ⧸ m] L ⧸ (m • ⊤ : Submodule R L) :=
    { f with
      map_smul' := fun c x => by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact f.map_smul c x }
  have hinj : ker f' = ⊥ := by
    refine ker_eq_bot'.2 fun x hx => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 (hg x ((Submodule.Quotient.mk_eq_zero _).1 hx))
  obtain ⟨l, hl⟩ := f'.exists_leftInverse_of_injective hinj
  let l' : (L ⧸ (m • ⊤ : Submodule R L)) →ₗ[R] M ⧸ (m • ⊤ : Submodule R M) :=
    { l with
      map_smul' := fun c x => l.map_smul (Ideal.Quotient.mk m c) x }
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (Submodule.mkQ (m • ⊤ : Submodule R M))
    (l' ∘ₗ Submodule.mkQ _) (Submodule.mkQ_surjective _)
  refine ⟨h, range_le_iff_comap.2 (eq_top_iff.2 fun x _ => ?_)⟩
  change x - h (g x) ∈ (m • ⊤ : Submodule R M)
  refine (Submodule.Quotient.mk_eq_zero _).1 ?_
  change Submodule.mkQ (m • ⊤ : Submodule R M) (x - h (g x)) = 0
  rw [map_sub, sub_eq_zero]
  exact ((LinearMap.congr_fun hh (g x)).trans (LinearMap.congr_fun hl (Submodule.mkQ _ x))).symm

/-- **Left inverses from the residue fields.** A map from a finite module to a projective one that
is injective modulo every maximal ideal has a left inverse. -/
theorem exists_comp_eq_id_of_forall_isMaximal [Module.Finite R M] [Module.Projective R L]
    (g : M →ₗ[R] L)
    (hg : ∀ m : Ideal R, m.IsMaximal →
      ∀ x, g x ∈ (m • ⊤ : Submodule R L) → x ∈ (m • ⊤ : Submodule R M)) :
    ∃ h : L →ₗ[R] M, h ∘ₗ g = LinearMap.id := by
  let J : Ideal R :=
    { carrier := {a | ∃ h : L →ₗ[R] M, h ∘ₗ g = a • LinearMap.id}
      add_mem' := fun ⟨h, hh⟩ ⟨h', hh'⟩ => ⟨h + h', by rw [add_comp, hh, hh', add_smul]⟩
      zero_mem' := ⟨0, by rw [zero_comp, zero_smul]⟩
      smul_mem' := fun c a ⟨h, hh⟩ => ⟨c • h, by rw [smul_comp, hh, smul_smul, smul_eq_mul]⟩ }
  suffices (1 : R) ∈ J by
    obtain ⟨h, hh⟩ := this
    exact ⟨h, hh.trans (one_smul R _)⟩
  by_contra hJ
  obtain ⟨m, hm, hle⟩ := J.exists_le_maximal fun e => hJ (e ▸ Submodule.mem_top)
  obtain ⟨h, hh⟩ := g.exists_range_sub_comp_le m (hg m hm)
  obtain ⟨a, ha, s, hs⟩ := exists_comp_eq_smul_id_of_range_le hh
  have haJ : a ∈ m := hle ⟨s ∘ₗ h, by rw [comp_assoc]; exact hs⟩
  exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using sub_mem haJ ha))

/-- **Lifting of cocycles.** If the kernel of `f` modulo every maximal ideal comes from `B`, a map
that vanishes on `B` factors through `f`. -/
theorem exists_comp_eq_of_forall_isMaximal {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Module.Projective R L] (f : M →ₗ[R] L) (B : Submodule R M)
    (hB : B ≤ ker f)
    (hf : ∀ m : Ideal R, m.IsMaximal → ∀ x, f x ∈ (m • ⊤ : Submodule R L) →
      ∃ w ∈ B, x - w ∈ (m • ⊤ : Submodule R M))
    (Φ : M →ₗ[R] N) (hΦ : B ≤ ker Φ) : ∃ Ψ : L →ₗ[R] N, Ψ ∘ₗ f = Φ := by
  obtain ⟨h, hh⟩ := (B.liftQ f hB).exists_comp_eq_id_of_forall_isMaximal fun m hm y hy => by
    obtain ⟨x, rfl⟩ := B.mkQ_surjective y
    obtain ⟨w, hw, hxw⟩ := hf m hm x hy
    have h := Submodule.mem_map_of_mem (f := B.mkQ) hxw
    rw [map_sub, show B.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero B).2 hw, sub_zero,
      Submodule.map_smul''] at h
    exact Submodule.smul_mono le_rfl le_top h
  refine ⟨B.liftQ Φ hΦ ∘ₗ h, LinearMap.ext fun x => ?_⟩
  exact congrArg (B.liftQ Φ hΦ) (LinearMap.congr_fun hh (B.mkQ x))

end LinearMap

namespace Finsupp

variable {R ι : Type*} [CommRing R]

/-- Combinations with coefficients in an ideal are its multiples of combinations. -/
theorem mem_smul_top_iff {m : Ideal R} (x : ι →₀ R) :
    x ∈ (m • ⊤ : Submodule R (ι →₀ R)) ↔ ∀ i, x i ∈ m := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · induction h using Submodule.smul_induction_on' with
    | smul a ha z _ => exact m.mul_mem_right _ ha
    | add a _ b _ ha hb => exact add_mem ha hb
  · rw [← x.sum_single, Finsupp.sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← smul_single_one]
    exact Submodule.smul_mem_smul (h i) Submodule.mem_top

/-- **Lifting of cocycles, in coordinates.** If modulo every maximal ideal a combination of the
finitely many indices in `S` killed by `D` comes from `B`, a form vanishing on `B` factors through
`D` on those combinations. -/
theorem exists_eq_comp_of_forall_isMaximal {N : Type*} [AddCommGroup N] [Module R N]
    (D : (ι →₀ R) →ₗ[R] ι →₀ R) {S T : Set ι} (hS : S.Finite)
    (hD : ∀ x ∈ supported R R S, D x ∈ supported R R T) (B : Submodule R (ι →₀ R))
    (hBD : B ≤ LinearMap.ker D) (hBS : B ≤ supported R R S)
    (hres : ∀ m : Ideal R, m.IsMaximal → ∀ x ∈ supported R R S, (∀ i, D x i ∈ m) →
      ∃ w ∈ B, ∀ i, (x - w) i ∈ m)
    (Φ : (ι →₀ R) →ₗ[R] N) (hΦ : B ≤ LinearMap.ker Φ) :
    ∃ Ψ : (ι →₀ R) →ₗ[R] N, ∀ x ∈ supported R R S, Φ x = Ψ (D x) := by
  classical
  have : Finite S := hS.to_subtype
  let e : (S →₀ R) →ₗ[R] ι →₀ R := lmapDomain R R Subtype.val
  let p : (ι →₀ R) →ₗ[R] T →₀ R := lcomapDomain Subtype.val Subtype.val_injective
  have he : ∀ x, e x ∈ supported R R S := fun x i hi => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hi)
    exact j.2
  have hes : ∀ x ∈ supported R R S, ∃ y, e y = x := fun x hx =>
    ⟨x.comapDomain Subtype.val Subtype.val_injective.injOn, mapDomain_comapDomain _
      Subtype.val_injective x fun i hi => ⟨⟨i, (mem_supported _ _).1 hx hi⟩, rfl⟩⟩
  obtain ⟨Ψ, hΨ⟩ := (p ∘ₗ D ∘ₗ e).exists_comp_eq_of_forall_isMaximal (B.comap e)
    (fun x hx => by
      change p (D (e x)) = 0
      rw [show D (e x) = 0 from hBD hx, map_zero])
    (fun m hm x hx => by
      rw [mem_smul_top_iff] at hx
      obtain ⟨w, hw, hxw⟩ := hres m hm (e x) (he x) fun i => by
        by_cases hi : i ∈ T
        · exact hx ⟨i, hi⟩
        · rw [notMem_support_iff.1 fun h => hi ((mem_supported _ _).1 (hD _ (he x)) h)]
          exact zero_mem m
      obtain ⟨w, rfl⟩ := hes w (hBS hw)
      refine ⟨w, hw, (mem_smul_top_iff _).2 fun i => ?_⟩
      have h := hxw i.1
      rw [← map_sub] at h
      simpa [e, mapDomain_apply Subtype.val_injective] using h)
    (Φ ∘ₗ e) (fun x hx => hΦ hx)
  refine ⟨Ψ ∘ₗ p, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hes x hx
  exact (LinearMap.congr_fun hΨ y).symm

end Finsupp
