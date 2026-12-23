/-
The Witten zeta function as a sum over a complete system of irreducible representations.
-/
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.WittenVolume.SummableDegrees
import Canon.RepresentationTheory.WittenZeta
import Mathlib.Algebra.Lie.Semisimple.Lemmas

/-!
# The Witten zeta function and the centre of a simply connected compact Lie group

The classes of continuous irreducible representations on the spaces `ℂ ^ k` correspond to the
members of a complete system of irreducible matrix representations, so the Witten zeta function is
the sum of the inverse powers of their degrees, finite from the exponent `2` on.  The centre is
finite, as the Lie algebra has trivial centre.

## Main results

* `WittenVolume.IsIrrepSystem.wittenZeta_eq_tsum`: the sum.
* `WittenVolume.wittenZeta_lt_top`: finiteness.
* `WittenVolume.finite_center`: the centre is finite.
-/

open Matrix NormedSpace Filter Topology
open scoped Manifold ContDiff ENNReal Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace WittenVolume

section Dual

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The matrices of a continuous irreducible representation on `ℂ ^ k`. -/
def irrepMatrix (σ : ContinuousIrrep G) : G →* Matrix (Fin σ.n) (Fin σ.n) ℂ :=
  LinearMap.toMatrixAlgEquiv'.toAlgHom.toMonoidHom.comp σ.rep

/-- The matrices of a representation act as it does. -/
theorem irrepMatrix_mulVec (σ : ContinuousIrrep G) (g : G) (v : Fin σ.n → ℂ) :
    irrepMatrix σ g *ᵥ v = σ.rep g v :=
  LinearMap.toMatrix'_mulVec (σ.rep g) v

/-- The matrices of an irreducible representation form an irreducible matrix representation. -/
theorem matrixIrrep_irrepMatrix (σ : ContinuousIrrep G) : MatrixIrrep (irrepMatrix σ) where
  pos := by
    have := σ.isIrreducible
    obtain ⟨a, b, hab⟩ := exists_pair_ne (Subrepresentation σ.rep)
    refine Nat.pos_of_ne_zero fun h0 => hab ?_
    have : Subsingleton (Fin σ.n → ℂ) := by rw [h0]; infer_instance
    exact Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)
  continuous := continuous_matrix fun i j =>
    ((continuous_apply i).comp (σ.continuous_apply (Pi.single j 1))).congr fun g => by
      rw [Function.comp_apply, ← irrepMatrix_mulVec, mulVec_single_one]
      rfl
  irreducible W hW := by
    let S : Subrepresentation σ.rep :=
      ⟨W, fun g v hv => irrepMatrix_mulVec σ g v ▸ hW g v hv⟩
    have := σ.isIrreducible
    exact (eq_bot_or_eq_top S).imp (congrArg Subrepresentation.toSubmodule)
      (congrArg Subrepresentation.toSubmodule)

/-- Representations are equivalent exactly when their matrices are. -/
theorem equiv_iff_areEquivalent_irrepMatrix (σ τ : ContinuousIrrep G) :
    σ ≈ τ ↔ AreEquivalent (irrepMatrix τ) (irrepMatrix σ) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨LinearMap.toMatrix' e.toLinearEquiv.toLinearMap, fun g => ?_, ?_⟩
    · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
      simp only [toLin'_mul, LinearMap.comp_apply, toLin'_apply, irrepMatrix_mulVec,
        LinearMap.toMatrix'_mulVec]
      exact (LinearMap.congr_fun (e.isIntertwining' g) v).symm
    · convert e.toLinearEquiv.bijective using 1
      exact funext fun v => LinearMap.toMatrix'_mulVec _ v
  · rintro ⟨M, hM, hb⟩
    refine ⟨Representation.Equiv.mk (LinearEquiv.ofBijective M.mulVecLin hb) fun g => ?_⟩
    refine LinearMap.ext fun v => ?_
    show M *ᵥ σ.rep g v = τ.rep g (M *ᵥ v)
    rw [← irrepMatrix_mulVec, ← irrepMatrix_mulVec, mulVec_mulVec, mulVec_mulVec, hM]

/-- **Witten's zeta function** is the sum over any complete system of irreducible
representations. -/
theorem IsIrrepSystem.wittenZeta_eq_tsum [CompactSpace G] {J : Type*} {d : J → ℕ}
    {π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ} (h : IsIrrepSystem π) (m : ℕ) :
    Representation.wittenZeta G m = ∑' j, ((d j : ℝ≥0∞))⁻¹ ^ m := by
  let V : UnitaryDual G → ContinuousIrrep G := Quotient.out
  choose f hf using fun v => h.exists_areEquivalent _ _ (matrixIrrep_irrepMatrix (V v))
  have hbij : Function.Bijective f := by
    refine ⟨fun v w hvw => ?_, fun j => ?_⟩
    · have he : ∀ i, i = f w → AreEquivalent (π i) (irrepMatrix (V w)) := by
        rintro i rfl
        exact hf w
      rw [← Quotient.out_eq v, ← Quotient.out_eq w]
      exact Quotient.sound
        ((equiv_iff_areEquivalent_irrepMatrix _ _).2 ((he _ hvw).symm.trans (hf v)))
    · let σ : ContinuousIrrep G :=
        { n := d j
          rep := Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp (π j)
          continuous_apply := fun v =>
            ((h.irrep j).continuous.matrix_mulVec continuous_const).congr fun g => rfl
          isIrreducible :=
            { exists_pair_ne := ⟨⊥, ⊤, fun hbt => by
                have := (h.irrep j).pos
                have h1 : (⊥ : Submodule ℂ (Fin (d j) → ℂ)) = ⊤ :=
                  congrArg Subrepresentation.toSubmodule hbt
                have : Nonempty (Fin (d j)) := ⟨⟨0, this⟩⟩
                exact bot_ne_top h1⟩
              eq_bot_or_eq_top := fun S =>
                ((h.irrep j).irreducible S.toSubmodule fun g w hw =>
                  S.apply_mem_toSubmodule g hw).imp
                    (fun hS => Subrepresentation.toSubmodule_injective hS)
                    fun hS => Subrepresentation.toSubmodule_injective hS } }
      have hσ : irrepMatrix σ = π j := by
        refine MonoidHom.ext fun g => Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
        rw [toLin'_apply, toLin'_apply, irrepMatrix_mulVec]
        rfl
      refine ⟨Quotient.mk _ σ, h.eq_of_areEquivalent _ _ ((hf _).trans ?_)⟩
      exact hσ ▸ ((equiv_iff_areEquivalent_irrepMatrix _ _).1
        (Quotient.mk_out (s := ContinuousIrrep.setoid G) σ)).symm
  rw [Representation.wittenZeta, ← (Equiv.ofBijective f hbij).tsum_eq]
  exact tsum_congr fun v => by
    rw [Equiv.ofBijective_apply, (hf v).degree_eq]

end Dual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [SimplyConnectedSpace G]

include E in
/-- The Witten zeta function of a simply connected compact Lie group is finite from `2` on. -/
theorem wittenZeta_lt_top {m : ℕ} (hm : 2 ≤ m) : Representation.wittenZeta G m < ⊤ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ι, hι, hinj, -⟩ := LieGroup.exists_injective_unitary_representation E G
  obtain ⟨J, d, π, h⟩ := exists_irrepSystem G
  rw [h.wittenZeta_eq_tsum m]
  refine lt_of_le_of_lt (le_of_eq (tsum_congr fun j => ?_))
    (h.summable_inv_pow_degree hι hinj hm).tsum_ofReal_lt_top
  have hd : (0 : ℝ) < d j := by exact_mod_cast (h.irrep j).pos
  rw [ENNReal.ofReal_inv_of_pos (pow_pos hd m), ENNReal.ofReal_pow hd.le, ENNReal.ofReal_natCast,
    ENNReal.inv_pow]

include E in
/-- **The centre** of a simply connected compact Lie group is finite. -/
theorem finite_center : Finite (Subgroup.center G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ι, hι, hinj, hu⟩ := LieGroup.exists_injective_unitary_representation E G
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  obtain ⟨L, hL, hK⟩ := exists_isKilling_span_lieAlgebra hι hinj hu
  let ιz : Subgroup.center G →* Matrix (Fin n) (Fin n) ℂ := ι.comp (Subgroup.center G).subtype
  have hc : IsClosed (Subgroup.center G : Set G) := by
    have : (Subgroup.center G : Set G) = ⋂ g : G, {z | g * z = z * g} := by
      ext z
      simp [Subgroup.mem_center_iff]
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (by fun_prop) (by fun_prop)
  have : CompactSpace (Subgroup.center G) := isCompact_iff_compactSpace.mp hc.isCompact
  have hιz : Continuous ιz := hι.comp continuous_subtype_val
  obtain ⟨𝔷, h𝔷⟩ := Gauge.exists_submodule_lieAlgebra (G := MonoidHom.mrange ιz)
    (isCompact_range hιz).isClosed
  have hzero : ∀ X ∈ 𝔷, X = 0 := by
    intro X hX
    have hXt : ∀ t : ℝ, ∃ z ∈ Subgroup.center G, ι z = exp (t • X) := fun t => by
      obtain ⟨z, hz⟩ := (h𝔷 X).1 hX t
      exact ⟨z, z.2, hz⟩
    have hXg : X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι) := fun t =>
      (hXt t).elim fun z hz => ⟨z, hz.2⟩
    have hcomm : ∀ Y ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), X * Y = Y * X := by
      intro Y hY
      have h : ∀ s t : ℝ, exp (t • X) * exp (s • Y) = exp (s • Y) * exp (t • X) := fun s t => by
        obtain ⟨z, hz, hzX⟩ := hXt t
        obtain ⟨y, hy⟩ := hY s
        rw [← hzX, ← hy, ← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz y]
      have h1 : ∀ s : ℝ, X * exp (s • Y) = exp (s • Y) * X := fun s =>
        ((JonesRep.hasDerivAt_exp_smul_zero X).mul_const (exp (s • Y))).unique
          (((JonesRep.hasDerivAt_exp_smul_zero X).const_mul (exp (s • Y))).congr_of_eventuallyEq
            (Eventually.of_forall (h s)))
      exact ((JonesRep.hasDerivAt_exp_smul_zero Y).const_mul X).unique
        (((JonesRep.hasDerivAt_exp_smul_zero Y).mul_const X).congr_of_eventuallyEq
          (Eventually.of_forall h1))
    have hXL : X ∈ L := show X ∈ L.toSubmodule from hL ▸ Submodule.subset_span hXg
    have hcen : (⟨X, hXL⟩ : L) ∈ LieAlgebra.center ℂ L := by
      rintro ⟨y, hy⟩
      refine Subtype.ext ?_
      show y * X - X * y = 0
      have hy' : y ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι)) := hL ▸ hy
      clear hy
      induction hy' using Submodule.span_induction with
      | mem a ha => rw [hcomm a ha, sub_self]
      | zero => simp
      | add a b _ _ ha hb =>
        rw [add_mul, mul_add, add_sub_add_comm, ha, hb, add_zero]
      | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ha, smul_zero]
    rw [LieAlgebra.center_eq_bot] at hcen
    exact congrArg Subtype.val ((LieSubmodule.mem_bot _).1 hcen)
  have hopen : IsOpen ({1} : Set (Subgroup.center G)) := by
    have h := Gauge.image_mul_exp_mem_nhds (G := MonoidHom.mrange ιz)
      (isCompact_range hιz).isClosed exists_inv_mrange h𝔷 1 univ_mem
    have hf : Continuous fun z => (⟨ιz z, z, rfl⟩ : MonoidHom.mrange ιz) := hιz.subtype_mk _
    have h1 : ({1} : Set (Subgroup.center G)) ∈ 𝓝 1 := by
      filter_upwards [hf.continuousAt.preimage_mem_nhds (x := (1 : Subgroup.center G))
        (by convert h using 2; exact Subtype.ext (map_one ιz))] with z hz
      obtain ⟨X, -, hX⟩ := hz
      refine Subtype.ext (hinj ?_)
      have := congrArg Subtype.val hX
      simp only [hzero X X.2, NormedSpace.exp_zero] at this
      simpa [ιz] using this.symm
    exact isOpen_iff_mem_nhds.2 fun z hz => (Set.mem_singleton_iff.1 hz) ▸ h1
  have : DiscreteTopology (Subgroup.center G) := discreteTopology_of_isOpen_singleton_one hopen
  exact finite_of_compact_of_discrete

end WittenVolume
