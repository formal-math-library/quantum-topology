/-
Connections over rings without stable ideals, and the coordinate rings of connected groups.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Separation
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Trivial connections extend from a dense open piece

Let `d` be derivations of a ring `R` such that the only non-zero ideal stable under all of them is
`R`, as holds for the invariant derivations of a connected affine algebraic group in characteristic
zero (`SatakeCategory.eq_top_of_invariantDerivation_mem`). For a module with operators satisfying
the Leibniz rules over `d`, a horizontal vector that becomes a member of a stable submodule after
multiplication by a non-zero function is one, finitely generated modules have no torsion, and
horizontal vectors that generate after inverting a non-zero function generate. So a connection on
an orbit that is trivial on a dense open cell is trivial, and neither descent along the orbit map
nor the stabiliser enters.

## Main results

* `SatakeCategory.mem_of_horizontal`: horizontal vectors extend.
* `SatakeCategory.isTorsionFree_of_connection`: no torsion.
* `SatakeCategory.projective_of_connection`: finite modules with connection are projective.
* `SatakeCategory.span_eq_top_of_horizontal`: horizontal generators extend.
* `SatakeCategory.nonempty_horizontalBasis`: horizontal vectors forming a basis on a dense open
  piece form a basis.
* `SatakeCategory.eq_top_of_invariantDerivation_mem`: connected groups have no stable ideals.
-/

noncomputable section

namespace SatakeCategory

section Connection

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {ι : Type*}
  {d : ι → Derivation k R R} {M : Type*} [AddCommGroup M] [Module R M] {conn : ι → M →+ M}
  (hsimple : ∀ I : Ideal R, I ≠ ⊥ → (∀ i, ∀ a ∈ I, d i a ∈ I) → I = ⊤)
  (hconn : ∀ i (a : R) (m : M), conn i (a • m) = d i a • m + a • conn i m)
include hsimple hconn

/-- A horizontal vector that lies in a stable submodule on a dense open piece lies in it. -/
theorem mem_of_horizontal {N : Submodule R M} (hN : ∀ i, ∀ n ∈ N, conn i n ∈ N) {m : M}
    (hm : ∀ i, conn i m = 0) {s : R} (hs : s ≠ 0) (hsm : s • m ∈ N) : m ∈ N := by
  have hI : N.comap (LinearMap.toSpanSingleton R M m) = ⊤ := by
    refine hsimple _ (fun h => hs ?_) fun i a ha => ?_
    · exact (Ideal.mem_bot).1 (h ▸ (hsm : s ∈ N.comap (LinearMap.toSpanSingleton R M m)))
    · have h := hN i _ ha
      rw [LinearMap.toSpanSingleton_apply, hconn, hm, smul_zero, add_zero] at h
      exact h
  simpa using (hI ▸ Submodule.mem_top : (1 : R) ∈ N.comap (LinearMap.toSpanSingleton R M m))

/-- A finitely generated module with a connection has no torsion. -/
theorem isTorsionFree_of_connection [IsDomain R] [IsNoetherianRing R] [Module.Finite R M] :
    Module.IsTorsionFree R M := by
  let T := Submodule.torsion R M
  have hT : ∀ i, ∀ t ∈ T, conn i t ∈ T := by
    intro i t ht
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff t).1 ht
    refine (Submodule.mem_torsion_iff _).2 ⟨a * a, ?_⟩
    have ha' : (a : R) • t = 0 := ha
    have h := congrArg (((a : R)) • ·) (hconn i a t)
    simp only [ha', map_zero, smul_zero, smul_add, smul_comm (a : R) (d i a) t, zero_add] at h
    rw [Submonoid.smul_def, Submonoid.coe_mul, mul_smul]
    exact h.symm
  have htop : T.annihilator = ⊤ := by
    refine hsimple _ ?_ fun i a ha => Submodule.mem_annihilator.2 fun t ht => ?_
    · obtain ⟨a, ha⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
        (Submodule.torsion_isTorsion (R := R) (M := M))
      intro h
      rw [Submodule.annihilator_top, ← Submodule.annihilator] at ha
      exact nonZeroDivisors.ne_zero ha.2 (Ideal.mem_bot.1 (h ▸ ha.1))
    · have h := hconn i a t
      rw [Submodule.mem_annihilator.1 ha t ht, map_zero,
        Submodule.mem_annihilator.1 ha _ (hT i t ht), add_zero] at h
      exact h.symm
  exact Submodule.isTorsionFree_iff_torsion_eq_bot.2 (Submodule.annihilator_eq_top_iff.1 htop)

/-- A finitely generated module with a connection is projective: the functions `a` for which
multiplication by `a` factors through a finite free module form a non-zero stable ideal. -/
theorem projective_of_connection [IsDomain R] [IsNoetherianRing R] [Module.Finite R M] :
    Module.Projective R M := by
  classical
  have := isTorsionFree_of_connection hsimple hconn
  let N : Submodule R (Module.End R M) :=
    Submodule.span R (Set.range fun p : (M →ₗ[R] R) × M => p.1.smulRight p.2)
  let J : Ideal R := N.comap (LinearMap.toSpanSingleton R (Module.End R M) 1)
  have hJst : ∀ i, ∀ a ∈ J, d i a ∈ J := by
    have hstable : ∀ i, ∀ F ∈ N,
        ∃ F' ∈ N, ∀ m, F' m = conn i (F m) - F (conn i m) := by
      intro i F hF
      induction hF using Submodule.span_induction with
      | mem F hF =>
        obtain ⟨⟨φ, m₀⟩, rfl⟩ := hF
        let φ' : M →ₗ[R] R :=
          { toFun := fun m => d i (φ m) - φ (conn i m)
            map_add' := fun m m' => by simp only [map_add]; abel
            map_smul' := fun a m => by
              simp only [map_smul, smul_eq_mul, hconn, map_add, Derivation.leibniz,
                RingHom.id_apply]
              ring }
        refine ⟨φ'.smulRight m₀ + φ.smulRight (conn i m₀), add_mem
          (Submodule.subset_span ⟨(φ', m₀), rfl⟩) (Submodule.subset_span ⟨(φ, conn i m₀), rfl⟩),
          fun m => ?_⟩
        simp only [LinearMap.add_apply, LinearMap.smulRight_apply, hconn, φ', LinearMap.coe_mk,
          AddHom.coe_mk, sub_smul]
        abel
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add F F' _ _ hF hF' =>
        obtain ⟨E, hE, hE'⟩ := hF
        obtain ⟨E₂, hE₂, hE₂'⟩ := hF'
        refine ⟨E + E₂, add_mem hE hE₂, fun m => ?_⟩
        simp only [LinearMap.add_apply, hE', hE₂', map_add]
        abel
      | smul a F hF ih =>
        obtain ⟨E, hE, hE'⟩ := ih
        refine ⟨a • E + d i a • F, add_mem (Submodule.smul_mem _ _ hE) (Submodule.smul_mem _ _ hF),
          fun m => ?_⟩
        simp only [LinearMap.add_apply, LinearMap.smul_apply, hE', hconn, smul_sub]
        abel
    intro i a ha
    obtain ⟨F, hF, hF'⟩ := hstable i _ ha
    change d i a • (1 : Module.End R M) ∈ N
    convert hF using 1
    refine LinearMap.ext fun m => ?_
    rw [hF']
    simp only [LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, Module.End.one_apply, hconn,
      add_sub_cancel_right]
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨t, ht, hmax⟩ := exists_maximal_linearIndepOn R v
  have hden : ∀ j, ∃ a : R, a ≠ 0 ∧ a • v j ∈ Submodule.span R (v '' t) := fun j =>
    if hj : j ∈ t then ⟨1, one_ne_zero, by
      simpa using Submodule.subset_span (R := R) (Set.mem_image_of_mem v hj)⟩
    else hmax j hj
  choose a ha hav using hden
  have hmem : ∀ m, (∏ j, a j) • m ∈ Submodule.span R (Set.range fun j : t => v j) := by
    intro m
    have hm : m ∈ Submodule.span R (Set.range v) := hv ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨j, rfl⟩ := hm
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm, mul_smul, ← Set.image_eq_range]
      exact Submodule.smul_mem _ _ (hav j)
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx
  have hJ : J = ⊤ := by
    refine hsimple J (fun h => ?_) hJst
    refine Finset.prod_ne_zero_iff.2 (fun j _ => ha j) (Ideal.mem_bot.1 (h ▸ ?_ : ∏ j, a j ∈ _))
    let b := Module.Basis.span ht
    let g : M →ₗ[R] Submodule.span R (Set.range fun j : t => v j) :=
      ((∏ j, a j) • LinearMap.id).codRestrict _ hmem
    have hg : (∏ j, a j) • (1 : Module.End R M) =
        ∑ j : t, ((b.coord j).comp g).smulRight (v j) := LinearMap.ext fun m => by
      have := congrArg Subtype.val (b.sum_repr (g m))
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
        Module.Basis.coord_apply]
      rw [show ((g m : Submodule.span R _) : M) = ((∏ j, a j) • (1 : Module.End R M)) m from rfl]
        at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by rw [Module.Basis.span_apply ht]
    change (∏ j, a j) • (1 : Module.End R M) ∈ N
    rw [hg]
    exact sum_mem fun j _ => Submodule.subset_span ⟨((b.coord j).comp g, v j), rfl⟩
  have h1 : (1 : Module.End R M) ∈ N := by
    have h : (1 : R) ∈ J := hJ ▸ Submodule.mem_top
    simpa [J] using h
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  refine Module.Projective.of_split (LinearMap.pi fun p : c.support => c p.1 • p.1.1)
    (∑ p : c.support, (LinearMap.proj p).smulRight p.1.2) (LinearMap.ext fun m => ?_)
  have := congrArg (fun F : Module.End R M => F m) hc
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    Module.End.one_apply] at this
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, mul_smul]
  exact (Finset.sum_coe_sort c.support fun p => c p • p.1 m • p.2).trans this

/-- Horizontal vectors that generate on a dense open piece generate. -/
theorem span_eq_top_of_horizontal {E : Set M} (hE : ∀ e ∈ E, ∀ i, conn i e = 0) {s : R}
    (hs : s ≠ 0) (hgen : ∀ m, s • m ∈ Submodule.span R E) : Submodule.span R E = ⊤ := by
  have hN : ∀ i, ∀ n ∈ Submodule.span R E, conn i n ∈ Submodule.span R E := by
    intro i n hn
    induction hn using Submodule.span_induction with
    | mem x hx => rw [hE x hx i]; exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x hx ih =>
      rw [hconn]
      exact add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ ih)
  have hI : (Submodule.span R E).colon (⊤ : Submodule R M) = ⊤ := by
    refine hsimple _ (fun h => hs ?_) fun i a ha => Submodule.mem_colon.2 fun m hm => ?_
    · exact Ideal.mem_bot.1
        (h ▸ Submodule.mem_colon.2 fun m _ => hgen m)
    · have h1 := hN i _ (Submodule.mem_colon.1 ha m hm)
      rw [hconn] at h1
      exact (Submodule.add_mem_iff_left _ (Submodule.mem_colon.1 ha _ (Set.mem_univ _))).1 h1
  refine eq_top_iff.2 fun m _ => ?_
  simpa using Submodule.mem_colon.1 (hI ▸ Submodule.mem_top : (1 : R) ∈
    (Submodule.span R E).colon (⊤ : Submodule R M)) m (Set.mem_univ m)

/-- Horizontal vectors that form a basis on a dense open piece form a basis. -/
theorem nonempty_horizontalBasis {κ : Type*} {e : κ → M} (he : ∀ l i, conn i (e l) = 0) {s : R}
    (hs : s ≠ 0) (hgen : ∀ m, s • m ∈ Submodule.span R (Set.range e))
    (hli : LinearIndependent R e) : ∃ b : Module.Basis κ R M, ∀ l, b l = e l :=
  ⟨Module.Basis.mk hli (span_eq_top_of_horizontal hsimple hconn
      (by rintro _ ⟨l, rfl⟩ i; exact he l i) hs hgen).ge,
    fun l => Module.Basis.mk_apply _ _ l⟩

end Connection

section Group

open HopfAlgebra WithConv

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {H : Type*} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- The only non-zero ideal of functions on a connected group that is stable under the invariant
derivations is the whole ring. -/
theorem eq_top_of_invariantDerivation_mem (I : Ideal H) (hI : I ≠ ⊥)
    (hst : ∀ ξ, ∀ a ∈ I, invariantDerivation k H ξ a ∈ I) : I = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal I hne
  obtain ⟨g, rfl⟩ := exists_point_ker_eq (k := k) M
  refine hI (eq_bot_iff.2 fun f hf => ?_)
  have hmem : ∀ u, formTranslate k H (distribution k H u) f ∈ I := by
    intro u
    induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction k (PointDerivation k H)
      generalizing f with
    | hr r =>
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Algebra.smul_def]
      exact I.mul_mem_left _ hf
    | hι ξ => rw [distribution_ι, ← invariantDerivation_apply]; exact hst ξ f hf
    | hmul a b ha hb => rw [map_mul, map_mul, Module.End.mul_apply]; exact ha _ (hb f hf)
    | hadd a b ha hb =>
      rw [map_add, map_add, LinearMap.add_apply]
      exact I.add_mem (ha f hf) (hb f hf)
  have hzero : leftShift g f = 0 := eq_zero_of_forall_distribution_eq_zero (k := k) fun u => by
    rw [apply_leftShift_linear, ← apply_formTranslate, ofConv_toConv]
    exact hle (hmem u)
  rw [Ideal.mem_bot, ← AlgHom.id_apply (R := k) f, ← leftShift_one (k := k) (H := H),
    ← mul_inv_cancel (toConv g), ← toConv_pointInv, ← leftShift_comp_leftShift, AlgHom.comp_apply,
    hzero, map_zero]

end Group

end SatakeCategory
