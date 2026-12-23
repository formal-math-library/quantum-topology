/-
The sheets over an open set with amenable image in the fundamental group.
-/
import Canon.Lemmas.SingularHomology.Bounded.TuplePrimitive
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# The sheets over an open set with amenable image

Let `p : P → X` be a universal covering with deck group `Γ` and `U` an open subset of `X` whose
fundamental groups have images with invariant means in those of `X`.  The path components of the
preimage of `U` form a system of amenable sheets: the stabiliser of a component embeds in such an
image, by sending a translation to the loop under a path to the translated point.

## Main definitions

* `SingularSubdivision.coverSheets`: the path components of the preimage.

## Main results

* `SingularSubdivision.isAmenableSheets_coverSheets`: they are amenable sheets.
-/

noncomputable section

open MulAction Set Topology
open scoped Pointwise

namespace SingularSubdivision

/-- An invariant mean pulls back along an injective homomorphism. -/
theorem HasInvariantMean.of_injective {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hφ : Function.Injective φ) (h : HasInvariantMean H) : HasInvariantMean G := by
  obtain ⟨L, hb, hc, hadd, hinv⟩ := h.subgroup φ.range
  let e := MonoidHom.ofInjective hφ
  exact ⟨fun f => L fun a => f (e.symm a), fun f C hC => hb _ C fun a => hC _, hc,
    fun f f' hf hf' => hadd _ _ (hf.comp _) (hf'.comp _),
    fun g f hf => by simpa [map_mul] using hinv (e g) _ (hf.comp e.symm)⟩

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {p : P → X}
  {Γ : Type*} [Group Γ] [MulAction Γ P]

/-- The path components of the preimage of a set. -/
def coverSheets (p : P → X) (U : Set X) : Set (Set P) :=
  (fun y => pathComponentIn (p ⁻¹' U) y) '' (p ⁻¹' U)

omit [TopologicalSpace X] in
/-- The sheets cover the preimage. -/
theorem sUnion_coverSheets (p : P → X) (U : Set X) : ⋃₀ coverSheets p U = p ⁻¹' U := by
  refine subset_antisymm (sUnion_subset ?_) fun y hy =>
    ⟨_, mem_image_of_mem _ hy, mem_pathComponentIn_self hy⟩
  rintro _ ⟨y, -, rfl⟩
  exact pathComponentIn_subset

/-- The sheets over an open set are open. -/
theorem isOpen_of_mem_coverSheets [LocallyPathConnectedSpace P] (hp : Continuous p) {U : Set X}
    (hU : IsOpen U) {s : Set P} (hs : s ∈ coverSheets p U) : IsOpen s := by
  obtain ⟨y, -, rfl⟩ := hs
  exact (hU.preimage hp).pathComponentIn y

/-- The class of the loop under a path from a point to a translate of it. -/
def loopUnder (hp : IsQuotientCoveringMap p Γ) {y : P} (g : Γ) (γ : Path y (g • y)) :
    FundamentalGroup X (p y) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((γ.map hp.isCoveringMap.continuous).cast rfl (hp.map_smul g).symm))

/-- In a simply connected covering the class does not depend on the path. -/
theorem loopUnder_eq [SimplyConnectedSpace P] (hp : IsQuotientCoveringMap p Γ) {y : P} {g : Γ}
    (γ δ : Path y (g • y)) : loopUnder hp g γ = loopUnder hp g δ := by
  have h := Subsingleton.elim (Path.Homotopic.Quotient.mk γ) (Path.Homotopic.Quotient.mk δ)
  exact congrArg (fun q : Path.Homotopic.Quotient y (g • y) => FundamentalGroup.fromPath
    ((q.map ⟨p, hp.isCoveringMap.continuous⟩).cast rfl (hp.map_smul g).symm)) h

/-- The loops under a composition of translations multiply in the opposite order. -/
theorem loopUnder_mul [SimplyConnectedSpace P] (hp : IsQuotientCoveringMap p Γ) {y : P} {g h : Γ}
    (γ : Path y (g • y)) (δ : Path y (h • y)) (η : Path y ((g * h) • y)) :
    loopUnder hp (g * h) η = loopUnder hp h δ * loopUnder hp g γ := by
  have := hp.toContinuousConstSMul
  rw [loopUnder_eq hp η (γ.trans ((δ.map (continuous_const_smul g)).cast rfl (mul_smul g h y))),
    FundamentalGroup.mul_def]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  simp only [Path.cast_coe, Path.map_coe, Path.trans_apply, Function.comp_apply]
  split_ifs
  · rfl
  · exact hp.map_smul g

/-- The loop under a path is trivial only for the identity. -/
theorem eq_one_of_loopUnder_eq_one (hp : IsQuotientCoveringMap p Γ) {y : P} {g : Γ}
    (γ : Path y (g • y)) (h : loopUnder hp g γ = 1) : g = 1 := by
  have hm := hp.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨y, rfl⟩)
    (ey := ⟨g • y, hp.map_smul g⟩) (γ := loopUnder hp g γ) (Path.Homotopic.Quotient.mk γ)
    (Path.Homotopic.Quotient.cast_cast _ _ _ _ _ |>.trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm
  rw [h, FundamentalGroup.one_def, IsCoveringMap.monodromy_refl] at hm
  exact hp.toPermFiber_ext (p y) ⟨y, rfl⟩ (g := g) (g' := 1) (Subtype.ext (by
    simpa using (congrArg Subtype.val hm).symm))

omit [TopologicalSpace X] in
/-- A translation that keeps a sheet moves each of its points within the sheet. -/
theorem joinedIn_smul_of_mem_stabilizer {U : Set X} {y : P} (hy : p y ∈ U) {g : Γ}
    (hg : g ∈ stabilizer Γ (pathComponentIn (p ⁻¹' U) y)) : JoinedIn (p ⁻¹' U) y (g • y) := by
  have hmem := smul_mem_smul_set (a := g) (mem_pathComponentIn_self (F := p ⁻¹' U) (x := y) hy)
  rw [mem_stabilizer_iff.1 hg] at hmem
  exact hmem

/-- **The sheets over an open set with amenable image are amenable.** -/
theorem isAmenableSheets_coverSheets [SimplyConnectedSpace P] (hp : IsQuotientCoveringMap p Γ)
    {U : Set X} (hU : ∀ u : ↥U, HasInvariantMean
      ↥(FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) u).range) :
    IsAmenableSheets Γ (coverSheets p U) := by
  have := hp.toContinuousConstSMul
  have hsmul : ∀ (g : Γ) {y z : P}, JoinedIn (p ⁻¹' U) y z →
      JoinedIn (p ⁻¹' U) (g • y) (g • z) := fun g {y z} h => by
    obtain ⟨γ, hγ⟩ := h
    exact ⟨γ.map (continuous_const_smul g), fun t => by
      rw [Path.map_coe, Function.comp_apply, mem_preimage, hp.map_smul]
      exact hγ t⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro g _ ⟨y, hy, rfl⟩
    refine ⟨g • y, by rwa [mem_preimage, hp.map_smul], Set.ext fun z => ?_⟩
    rw [mem_smul_set_iff_inv_smul_mem]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change JoinedIn (p ⁻¹' U) y (g⁻¹ • z)
      simpa only [inv_smul_smul] using hsmul g⁻¹ h
    · change JoinedIn (p ⁻¹' U) (g • y) z
      simpa only [smul_inv_smul] using hsmul g h
  · rintro _ ⟨y, -, rfl⟩ _ ⟨z, -, rfl⟩ x hxy hxz
    exact (pathComponentIn_congr hxy).symm.trans (pathComponentIn_congr hxz)
  rintro _ ⟨y, hy, rfl⟩ -
  set s := pathComponentIn (p ⁻¹' U) y
  have hj : ∀ g : ↥(stabilizer Γ s), JoinedIn (p ⁻¹' U) y ((g : Γ) • y) := fun g =>
    joinedIn_smul_of_mem_stabilizer hy g.2
  have hrange : ∀ g : ↥(stabilizer Γ s), loopUnder hp (g : Γ) (hj g).somePath ∈
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) ⟨p y, hy⟩).range :=
    fun g => by
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      { toFun := fun t => ⟨p ((hj g).somePath t), (hj g).somePath_mem t⟩
        continuous_toFun :=
          (hp.isCoveringMap.continuous.comp (hj g).somePath.continuous).subtype_mk _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp [hp.map_smul]) }), ?_⟩
    rfl
  let φ : ↥(stabilizer Γ s) →*
      ↥(FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) ⟨p y, hy⟩).range :=
    MonoidHom.mk' (fun g => ⟨_, hrange g⁻¹⟩) fun g h => Subtype.ext (by
      have := loopUnder_mul hp (hj h⁻¹).somePath (hj g⁻¹).somePath
        ((hj (g * h)⁻¹).somePath.cast rfl (by simp [mul_inv_rev]))
      refine Eq.trans ?_ this
      rfl)
  refine (hU ⟨p y, hy⟩).of_injective φ ((injective_iff_map_eq_one φ).2 fun g hg => ?_)
  have h := eq_one_of_loopUnder_eq_one hp (hj g⁻¹).somePath (congrArg Subtype.val hg)
  exact inv_eq_one.1 (Subtype.ext h)

end SingularSubdivision
