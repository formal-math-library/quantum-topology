import Canon.Lemmas.MainEquivalence.Groups.FiniteIndex
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# Root data on lattices of coweights

The roots of a finite root datum are determined by their values on the coroots. So they restrict
to a root datum on every lattice of coweights that contains the coroots.

## Main definitions

* `MainEquivalence.sublatticeDatum`: the restriction, with the base
  `MainEquivalence.sublatticeBase`.
-/

noncomputable section

open Module RootPairing Set

universe u

namespace MainEquivalence

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {R : RootDatum ι X Y}

/-- A sum of roots that vanishes on all coroots is zero. -/
theorem eq_zero_of_mem_span_root {x : X} (hx : x ∈ Submodule.span ℤ (range R.root))
    (h : ∀ i, R.coroot' i x = 0) : x = 0 := by
  have := Fintype.ofFinite ι
  refine R.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero hx ?_
  rw [rootForm_apply_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [h, zero_mul]

/-- Every coweight has a multiple that is a sum of coroots plus a coweight on which all roots
vanish. -/
theorem exists_smul_sub_mem [Free ℤ Y] [Module.Finite ℤ Y] (y : Y) :
    ∃ n ≠ (0 : ℤ), ∃ c ∈ Submodule.span ℤ (range R.coroot), ∀ i, R.root' i (n • y - c) = 0 := by
  have := Fintype.ofFinite ι
  let L := Submodule.span ℤ (range R.coroot)
  let B : Y →ₗ[ℤ] Dual ℤ L := L.subtype.dualMap ∘ₗ R.CorootForm
  let B₀ : L →+ Dual ℤ L := (B.domRestrict L).toAddMonoidHom
  have hB : Function.Injective B₀ := (injective_iff_map_eq_zero _).2 fun c hc => Subtype.ext <|
    R.flip.eq_zero_of_mem_rootSpan_of_rootForm_self_eq_zero c.2 (DFunLike.congr_fun hc c)
  have : Finite (Dual ℤ L ⧸ B₀.range) :=
    (finite_quotient_range_iff hB).2 (by rw [finrank_linearMap, finrank_self, mul_one])
  obtain ⟨c, hc⟩ := B₀.range.nsmul_index_mem (B y)
  refine ⟨B₀.range.index, Nat.cast_ne_zero.2 AddSubgroup.index_ne_zero_of_finite, c, c.2,
    fun i => ?_⟩
  set z := (B₀.range.index : ℤ) • y - c
  have hz : B z = 0 := by
    rw [map_sub, map_smul, natCast_zsmul, ← hc]
    exact sub_self _
  have h : R.CorootForm (R.coroot i) z = 0 := (R.flip.rootForm_symmetric.eq _ _).symm.trans
    (DFunLike.congr_fun hz ⟨R.coroot i, Submodule.subset_span ⟨i, rfl⟩⟩)
  have hi := congrArg (R.toLinearMap · z) (R.corootForm_self_smul_root i)
  simp only [map_smul, map_nsmul, LinearMap.smul_apply, R.toLinearMap_apply_CoPolarization, h,
    smul_zero, smul_eq_mul] at hi
  exact (mul_eq_zero.1 hi).resolve_left (IsAnisotropic.corootForm_coroot_ne_zero i)

section Datum

variable (S : Submodule ℤ Y)

variable (R) in
/-- The restriction of weights to a lattice of coweights. -/
def restrictWeight : X →ₗ[ℤ] Dual ℤ S := S.subtype.dualMap ∘ₗ R.toLinearMap

variable (hS : ∀ i, R.coroot i ∈ S)

include hS in
theorem injOn_restrictWeight :
    InjOn (restrictWeight R S) (Submodule.span ℤ (range R.root)) := fun x hx y hy h =>
  sub_eq_zero.1 <| eq_zero_of_mem_span_root (Submodule.sub_mem _ hx hy) fun i => by
    have h := DFunLike.congr_fun h ⟨R.coroot i, hS i⟩
    rw [map_sub, sub_eq_zero]
    exact h

variable [Free ℤ Y] [Module.Finite ℤ Y]

/-- The restriction of a root datum to a lattice of coweights that contains the coroots. -/
def sublatticeDatum : RootDatum ι (Dual ℤ S) S where
  toLinearMap := .id
  root := ⟨fun i => restrictWeight R S (R.root i), fun i j h => R.root.injective
    (injOn_restrictWeight S hS (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩) h)⟩
  coroot := ⟨fun i => ⟨R.coroot i, hS i⟩, fun i j h => R.coroot.injective (congrArg Subtype.val h)⟩
  root_coroot_two := R.root_coroot_two
  reflectionPerm := R.reflectionPerm
  reflectionPerm_root i j := by
    refine Eq.trans ?_ (congrArg (restrictWeight R S) (R.reflectionPerm_root i j))
    rw [map_sub, map_smul]
    rfl
  reflectionPerm_coroot i j := Subtype.ext (R.reflectionPerm_coroot i j)

theorem isReduced_sublatticeDatum [R.IsReduced] : (sublatticeDatum S hS).IsReduced where
  eq_or_eq_neg i j h := by
    have hij : ![(sublatticeDatum S hS).root i, (sublatticeDatum S hS).root j] =
        restrictWeight R S ∘ ![R.root i, R.root j] := by
      ext l : 1
      fin_cases l <;> rfl
    rw [hij, LinearMap.linearIndependent_iff_of_injOn _ ((injOn_restrictWeight S hS).mono
      (Submodule.span_mono (by simp [insert_subset_iff])))] at h
    refine (IsReduced.eq_or_eq_neg i j h).imp (congrArg (restrictWeight R S)) fun h => ?_
    exact (congrArg (restrictWeight R S) h).trans (map_neg _ _)

/-- The restriction of a base to a lattice of coweights that contains the coroots. -/
def sublatticeBase (b : R.Base) : (sublatticeDatum S hS).Base where
  support := b.support
  linearIndepOn_root := b.linearIndepOn_root.map_injOn (restrictWeight R S)
    ((injOn_restrictWeight S hS).mono (Submodule.span_mono (image_subset_range _ _)))
  linearIndepOn_coroot := .of_comp S.subtype b.linearIndepOn_coroot
  root_mem_or_neg_mem i := by
    have h : (sublatticeDatum S hS).root '' b.support =
        (restrictWeight R S).toAddMonoidHom '' (R.root '' b.support) := by
      rw [image_image]
      rfl
    rw [h, ← AddMonoidHom.map_mclosure]
    exact (b.root_mem_or_neg_mem i).imp (AddSubmonoid.mem_map_of_mem _) fun h =>
      map_neg (restrictWeight R S) (R.root i) ▸ AddSubmonoid.mem_map_of_mem _ h
  coroot_mem_or_neg_mem i := by
    have h : S.subtype.toAddMonoidHom '' ((sublatticeDatum S hS).coroot '' b.support) =
        R.coroot '' b.support := by
      rw [image_image]
      rfl
    have key (y : S) (hy : (y : Y) ∈ AddSubmonoid.closure (R.coroot '' b.support)) :
        y ∈ AddSubmonoid.closure ((sublatticeDatum S hS).coroot '' b.support) := by
      rw [← h, ← AddMonoidHom.map_mclosure] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      exact Subtype.ext hzy ▸ hz
    exact (b.coroot_mem_or_neg_mem i).imp (key _) (key _)

end Datum

section Kernel

variable [Free ℤ Y] [Module.Finite ℤ Y]

variable (R) in
/-- The coweights on which all roots vanish. -/
def rootKernel : Submodule ℤ Y := ⨅ i, LinearMap.ker (R.root' i)

omit [Finite ι] [Free ℤ Y] [Module.Finite ℤ Y] in
theorem mem_rootKernel {y : Y} : y ∈ rootKernel R ↔ ∀ i, R.root' i y = 0 := by
  simp [rootKernel]

variable (S : Submodule ℤ Y) (hS : ∀ i, R.coroot i ∈ S)

variable (R) in
/-- The restrictions of weights to a lattice of coweights and to the coweights on which all roots
vanish. -/
def restrictWeights : X →+ Dual ℤ S × Dual ℤ (rootKernel R) :=
  ((restrictWeight R S).prod (restrictWeight R (rootKernel R))).toAddMonoidHom

include hS in
theorem injective_restrictWeights : Function.Injective (restrictWeights R S) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine (map_eq_zero_iff R.toPerfPair R.toPerfPair.injective).1 (LinearMap.ext fun y => ?_)
  obtain ⟨n, hn, c, hc, h⟩ := exists_smul_sub_mem (R := R) y
  have hcS : c ∈ S := Submodule.span_le.2 (range_subset_iff.2 hS) hc
  have h1 : R.toLinearMap x c = 0 := DFunLike.congr_fun (congrArg Prod.fst hx) ⟨c, hcS⟩
  have h2 : R.toLinearMap x (n • y - c) = 0 :=
    DFunLike.congr_fun (congrArg Prod.snd hx) ⟨_, mem_rootKernel.2 h⟩
  rw [map_sub, h1, sub_zero, map_smul] at h2
  exact (smul_eq_zero.1 h2).resolve_left hn

include hS in
theorem finite_quotient_range_restrictWeights
    (h : ∀ y ∈ S, ∃ n ≠ (0 : ℤ), n • y ∈ Submodule.span ℤ (range R.coroot)) :
    Finite ((Dual ℤ S × Dual ℤ (rootKernel R)) ⧸ (restrictWeights R S).range) := by
  have hf := injective_restrictWeights S hS
  refine (finite_quotient_range_iff hf).2 (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (f := (restrictWeights R S).toIntLinearMap) hf) ?_)
  have hg : Function.Injective (S.subtype.coprod (rootKernel R).subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨s, z⟩ hsz => ?_
    have hs : (s : Y) = -z := eq_neg_of_add_eq_zero_left hsz
    obtain ⟨n, hn, hns⟩ := h s s.2
    have h0 : n • (s : Y) = 0 := eq_zero_of_mem_span_root (R := R.flip) hns fun i => by
      change R.root' i (n • (s : Y)) = 0
      rw [hs, map_smul, map_neg, mem_rootKernel.1 z.2 i, neg_zero, smul_zero]
    have hs0 : (s : Y) = 0 := (smul_eq_zero.1 h0).resolve_left hn
    exact Prod.ext (Subtype.ext hs0) (Subtype.ext (neg_eq_zero.1 (hs.symm.trans hs0)))
  have h1 := LinearMap.finrank_le_finrank_of_injective hg
  rw [finrank_prod] at h1 ⊢
  rwa [R.toPerfPair.finrank_eq, finrank_linearMap, finrank_linearMap, finrank_linearMap,
    finrank_self, mul_one, mul_one, mul_one]

end Kernel

end MainEquivalence

end
