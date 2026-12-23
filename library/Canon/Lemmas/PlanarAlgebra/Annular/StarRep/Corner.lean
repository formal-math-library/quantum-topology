/-
The corner of an irreducible representation by Hilbert spaces: commuting corner operators are
scalars and the corner is a line.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.StarRep.Decomposition
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Corners of irreducible representations by Hilbert spaces

Hilbert spaces `V x` with bounded maps `act x y f`, closed under composition and adjoints, are
irreducible if zero and the whole are the only invariant families of closed subspaces. In
finite-dimensional spaces this is irreducibility for all invariant families.

## Main results

* `StarFamily.orbit_topologicalClosure_eq_top`: the orbit of a nonzero subspace is dense at each
  object.
* `StarFamily.eq_bot_or_eq_top_of_stable`: a closed subspace of one level that is stable under
  the maps at that level is zero or everything.
* `StarFamily.exists_eq_smul_id_of_commute`: if the maps at a level commute, each is a scalar.
* `StarFamily.finrank_eq_one_of_commute`: such a level is a line when it is nonzero.
-/

open scoped InnerProductSpace
open Submodule

namespace StarFamily

variable {ι : Type*} {H : ι → ι → Type*} {V : ι → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)]

/-- Zero and the whole are the only invariant families of closed subspaces. -/
def ClosedIrreducible (act : ∀ x y, H x y → V x →L[ℂ] V y) : Prop :=
  ∀ W : ∀ x, Submodule ℂ (V x), (∀ x, IsClosed (W x : Set (V x))) →
    Invariant (fun x y f => (act x y f : V x →ₗ[ℂ] V y)) W → W = ⊥ ∨ W = ⊤

variable {act : ∀ x y, H x y → V x →L[ℂ] V y}

/-- The closures of an invariant family form an invariant family. -/
theorem Invariant.topologicalClosure {W : ∀ x, Submodule ℂ (V x)}
    (hW : Invariant (fun x y f => (act x y f : V x →ₗ[ℂ] V y)) W) :
    Invariant (fun x y f => (act x y f : V x →ₗ[ℂ] V y)) fun x => (W x).topologicalClosure :=
  fun x y f _ hv => map_mem_closure (act x y f).continuous hv fun _ hu => hW f _ hu

section

variable (comp : ∀ {x y z}, H y z → H x y → H x z)
  (hcomp : ∀ {x y z} (g : H y z) (f : H x y) v,
    act _ _ (comp g f) v = act _ _ g (act _ _ f v))
  (one : ∀ x, H x x) (hone : ∀ x v, act _ _ (one x) v = v)
  (hirr : ClosedIrreducible act)

include hcomp hone hirr in
/-- In an irreducible representation the orbit of a nonzero subspace is dense at every object. -/
theorem orbit_topologicalClosure_eq_top {x : ι} {U : Submodule ℂ (V x)} (hU : U ≠ ⊥) (y : ι) :
    (orbit (fun x y f => (act x y f : V x →ₗ[ℂ] V y)) x U y).topologicalClosure = ⊤ := by
  have hW := (invariant_orbit (act := fun x y f => (act x y f : V x →ₗ[ℂ] V y)) @comp @hcomp x
    U).topologicalClosure
  refine congrFun ((hirr _ (fun x => isClosed_topologicalClosure _) hW).resolve_left fun h => ?_) y
  have hle := (le_orbit (act := fun x y f => (act x y f : V x →ₗ[ℂ] V y)) (one x) (hone x) U).trans
    (Submodule.le_topologicalClosure _)
  rw [show (orbit _ x U x).topologicalClosure = ⊥ from congrFun h x] at hle
  exact hU (le_bot_iff.1 hle)

include hcomp hone hirr in
/-- A closed subspace of one level of an irreducible representation that is stable under the
maps at that level is zero or everything. -/
theorem eq_bot_or_eq_top_of_stable {x : ι} {U : Submodule ℂ (V x)}
    (hc : IsClosed (U : Set (V x))) (hs : ∀ f : H x x, ∀ v ∈ U, act x x f v ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  refine or_iff_not_imp_left.2 fun hU => top_le_iff.1 ?_
  rw [← orbit_topologicalClosure_eq_top @comp @hcomp one hone hirr hU x]
  exact topologicalClosure_minimal _ (iSup_le fun f => map_le_iff_le_comap.2 (hs f)) hc

include hcomp hone hirr in
/-- A self-adjoint operator on one level that commutes with all maps at that level is a real
scalar, when the representation is irreducible. -/
theorem exists_eq_algebraMap_of_isSelfAdjoint [∀ x, CompleteSpace (V x)] {x : ι}
    {B : V x →L[ℂ] V x} (hB : IsSelfAdjoint B) (hcomm : ∀ f : H x x, Commute B (act x x f)) :
    ∃ r : ℝ, B = algebraMap ℝ (V x →L[ℂ] V x) r := by
  by_cases hne : (spectrum ℝ B).Subsingleton
  · rcases hne.eq_empty_or_singleton with h | ⟨r, h⟩
    · exact ⟨0, CFC.eq_algebraMap_of_spectrum_subset_singleton (R := ℝ) B 0 (by simp [h])⟩
    · exact ⟨r, CFC.eq_algebraMap_of_spectrum_subset_singleton (R := ℝ) B r h.le⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.1 hne
  wlog hlt : a < b generalizing a b
  · exact this b hb a ha hab.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  exfalso
  set F : V x →L[ℂ] V x := cfc (fun t : ℝ => max ((a + b) / 2 - t) 0) B with hFdef
  set G : V x →L[ℂ] V x := cfc (fun t : ℝ => max (t - (a + b) / 2) 0) B with hGdef
  have hGF : G * F = 0 := by
    rw [hFdef, hGdef, ← cfc_mul _ _ B]
    convert cfc_const_zero ℝ B using 1
    refine cfc_congr fun t _ => ?_
    rcases le_total t ((a + b) / 2) with h | h <;> simp [h]
  have hF : F ≠ 0 := fun h => by
    have := cfc_map_spectrum (fun t : ℝ => max ((a + b) / 2 - t) 0) B
    rw [← hFdef, h] at this
    have h' := this.ge ⟨a, ha, rfl⟩
    have : 0 < max ((a + b) / 2 - a) (0 : ℝ) := lt_max_of_lt_left (by linarith)
    have hs : spectrum ℝ (0 : V x →L[ℂ] V x) ⊆ {0} := by
      simpa using CFC.spectrum_algebraMap_subset (A := V x →L[ℂ] V x) (p := IsSelfAdjoint) (0 : ℝ)
    exact this.ne' (hs h')
  have hG : G ≠ 0 := fun h => by
    have := cfc_map_spectrum (fun t : ℝ => max (t - (a + b) / 2) 0) B
    rw [← hGdef, h] at this
    have h' := this.ge ⟨b, hb, rfl⟩
    have : 0 < max (b - (a + b) / 2) (0 : ℝ) := lt_max_of_lt_left (by linarith)
    have hs : spectrum ℝ (0 : V x →L[ℂ] V x) ⊆ {0} := by
      simpa using CFC.spectrum_algebraMap_subset (A := V x →L[ℂ] V x) (p := IsSelfAdjoint) (0 : ℝ)
    exact this.ne' (hs h')
  rcases eq_bot_or_eq_top_of_stable @comp @hcomp one hone hirr (U := G.ker) G.isClosed_ker
    (fun f v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      have := congr($(((hcomm f).cfc_real fun t : ℝ => max (t - (a + b) / 2) 0).eq) v)
      change G (act x x f v) = act x x f (G v) at this
      change G (act x x f v) = 0
      change G v = 0 at hv
      rw [this, hv, map_zero]) with h | h
  · refine hF (ContinuousLinearMap.ext fun v => ?_)
    have hv : F v ∈ G.ker := LinearMap.mem_ker.2 congr($hGF v)
    simpa [h] using hv
  · exact hG (ContinuousLinearMap.ext fun v => LinearMap.mem_ker.1 (h ▸ mem_top : v ∈ G.ker))

variable (adj : ∀ {x y}, H x y → H y x)
  (hadj : ∀ {x y} (f : H x y) v w, ⟪act _ _ f v, w⟫_ℂ = ⟪v, act _ _ (adj f) w⟫_ℂ)

include hcomp hone hirr hadj in
/-- If the maps at one level of an irreducible representation commute with each other, each of
them is a scalar there. -/
theorem exists_eq_smul_id_of_commute [∀ x, CompleteSpace (V x)] {x : ι}
    (hcomm : ∀ f g : H x x, Commute (act x x f) (act x x g)) (f : H x x) :
    ∃ c : ℂ, ∀ v, act x x f v = c • v := by
  have hstar : star (act x x f) = act x x (adj f) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_).symm
    have := congrArg (starRingEnd ℂ) (hadj f w v)
    rw [inner_conj_symm, inner_conj_symm] at this
    exact this.symm
  have hre : ∀ g, Commute (act x x f + star (act x x f)) (act x x g) := fun g =>
    (hcomm f g).add_left (hstar ▸ hcomm (adj f) g)
  have him : ∀ g, Commute (Complex.I • (act x x f - star (act x x f))) (act x x g) := fun g =>
    ((hcomm f g).sub_left (hstar ▸ hcomm (adj f) g)).smul_left _
  obtain ⟨r, hr⟩ := exists_eq_algebraMap_of_isSelfAdjoint @comp @hcomp one hone hirr
    (IsSelfAdjoint.add_star_self _) hre
  obtain ⟨s, hs⟩ := exists_eq_algebraMap_of_isSelfAdjoint @comp @hcomp one hone hirr
    (B := Complex.I • (act x x f - star (act x x f)))
    (by rw [isSelfAdjoint_iff, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]) him
  refine ⟨(r - s * Complex.I) / 2, fun v => ?_⟩
  have h₁ := congr($hr v)
  have h₂ := congr($hs v)
  simp only [add_apply, smul_apply,
    sub_apply, Algebra.algebraMap_eq_smul_one, one_apply_eq_self,
    ← Complex.coe_smul] at h₁ h₂
  have h₃ := congrArg (fun u => Complex.I • u) h₂
  simp only [smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_sub] at h₃
  rw [show (((r : ℂ) - s * Complex.I) / 2) • v
    = (2 : ℂ)⁻¹ • ((r : ℂ) • v - (Complex.I * s) • v) by module, ← h₁, ← h₃]
  module

include hcomp hone hirr hadj in
/-- A nonzero level of an irreducible representation at which the maps commute is a line. -/
theorem finrank_eq_one_of_commute [∀ x, CompleteSpace (V x)] {x : ι} [Nontrivial (V x)]
    (hcomm : ∀ f g : H x x, Commute (act x x f) (act x x g)) : Module.finrank ℂ (V x) = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V x)
  refine finrank_eq_one_iff'.2 ⟨v, hv, fun w => mem_span_singleton.1 ?_⟩
  have htop := (eq_bot_or_eq_top_of_stable @comp @hcomp one hone hirr
    (U := ℂ ∙ v) (closed_of_finiteDimensional _) fun f u hu => ?_).resolve_left
      (by simpa using hv)
  · exact htop ▸ mem_top
  · obtain ⟨c, hc⟩ := exists_eq_smul_id_of_commute @comp @hcomp one hone hirr @adj @hadj hcomm f
    exact hc u ▸ smul_mem _ c hu

end

/-- A scalar by which the composite of a map and its adjoint acts is the squared norm of the
image of a unit vector; in particular it is a nonnegative real. -/
theorem eq_norm_sq_of_adjoint_comp {x y : ι} (τ : V x →L[ℂ] V y) (τ' : V y →L[ℂ] V x)
    (hadj : ∀ v w, ⟪τ v, w⟫_ℂ = ⟪v, τ' w⟫_ℂ) {v : V x} (hv : ‖v‖ = 1) {c : ℂ}
    (hc : τ' (τ v) = c • v) : c = ((‖τ v‖ : ℝ) : ℂ) ^ 2 := by
  have := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (τ v)).symm
  rw [hadj, hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hv] at this
  simpa using this.symm

end StarFamily
