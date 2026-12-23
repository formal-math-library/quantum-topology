/-
Maps of hat groups that are bijective on the homology of a block.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Maps
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.HatGroups
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.TurnedStructures

/-!
# Maps of hat groups on a block

A map of Floer groups of the hat flavour is given by a matrix.  If between two blocks of generators
this matrix is bijective on homology, the classes of cycles in the one block are carried bijectively
to those of cycles in the other one.

## Main definition

* `RefinedNotions.ClosedTwist.blockClasses`: the classes of the cycles in a block.

## Main results

* `RefinedNotions.ClosedTwist.eq_zero_of_mem_blockClasses`: the map is injective on the block.
* `RefinedNotions.ClosedTwist.surjOn_blockClasses`: it is surjective onto the block.
-/

open Set Function HeegaardFloer FloerAnalysis RefinedNotions.SignedNaturality
open FurtherProofs.ContactClass
open scoped Polynomial

noncomputable section

namespace RefinedNotions.ClosedTwist

section Matrices

variable {R A B G G' : Type*} [CommRing R] [Finite B] [Finite G'] {i : A → G} {j : B → G'}
  (hi : Injective i) (hj : Injective j) {c : G → G' → R}

omit [Finite B] in
/-- Multiples of a matrix. -/
theorem matrixMap_mul (r : R) (c : G → G' → R) (s : G →₀ R) :
    matrixMap (fun x y => r * c x y) s = r • matrixMap c s := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add, smul_add, hs, ht]
  | single x q =>
    refine Finsupp.ext fun y => ?_
    rw [Finsupp.smul_apply, matrixMap_single_apply, matrixMap_single_apply, smul_eq_mul,
      mul_left_comm]

include hj in
/-- The matrix on a block that is mapped to a block. -/
theorem matrixMap_mapDomain (hc : ∀ x, ∀ y ∉ range j, c (i x) y = 0) (s : A →₀ R) :
    matrixMap c (s.mapDomain i) = (matrixMap (fun x y => c (i x) (j y)) s).mapDomain j := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [Finsupp.mapDomain_add, map_add, hs, ht]
  | single x r =>
    refine Finsupp.ext fun y => ?_
    rw [Finsupp.mapDomain_single, matrixMap_single_apply]
    by_cases hy : y ∈ range j
    · obtain ⟨y, rfl⟩ := hy
      rw [Finsupp.mapDomain_apply hj, matrixMap_single_apply]
    · rw [hc x y hy, mul_zero, Finsupp.mapDomain_of_notMem_range _ _ hy]

/-- The part in a block of the image of a block. -/
theorem comapDomain_matrixMap_mapDomain (s : A →₀ R) :
    (matrixMap c (s.mapDomain i)).comapDomain j hj.injOn =
      matrixMap (fun x y => c (i x) (j y)) s := by
  refine Finsupp.ext fun y => ?_
  rw [Finsupp.comapDomain_apply]
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [Finsupp.mapDomain_add, map_add, Finsupp.add_apply, hs, ht]
  | single x r => rw [Finsupp.mapDomain_single, matrixMap_single_apply, matrixMap_single_apply]

include hi in
/-- The part in a block to which only a block is mapped. -/
theorem comapDomain_matrixMap (hc : ∀ x ∉ range i, ∀ y, c x (j y) = 0) (s : G →₀ R) :
    (matrixMap c s).comapDomain j hj.injOn =
      matrixMap (fun x y => c (i x) (j y)) (s.comapDomain i hi.injOn) := by
  refine Finsupp.ext fun y => ?_
  rw [Finsupp.comapDomain_apply]
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [Finsupp.comapDomain_add_of_injective hi, map_add, Finsupp.add_apply,
      hs, ht]
  | single x r =>
    rw [matrixMap_single_apply]
    by_cases hx : x ∈ range i
    · obtain ⟨x, rfl⟩ := hx
      rw [Finsupp.comapDomain_single, matrixMap_single_apply]
    · have h0 : (Finsupp.single x r).comapDomain i hi.injOn = 0 := Finsupp.ext fun a =>
        Finsupp.single_eq_of_ne fun e => hx ⟨a, e⟩
      rw [h0, map_zero, hc x hx y, mul_zero, Finsupp.zero_apply]

end Matrices

section Classes

variable {A B G G' : Type}

/-- **The matrix** of a map of hat chains. -/
theorem hatChains_levelMap_eq [Finite G'] (f : G → G' → ℤ → ℤ) (v : G × Flavour.hat.levels →₀ ℤ) :
    hatChains G' (levelMap f Flavour.hat.levels v) =
      matrixMap (fun x y => f x y 0) (hatChains G v) := by
  obtain ⟨s, rfl⟩ := (hatChains G).symm.surjective v
  rw [LinearEquiv.apply_symm_apply]
  refine LinearMap.congr_fun (f := (hatChains G').toLinearMap ∘ₗ levelMap f Flavour.hat.levels ∘ₗ
    (hatChains G).symm.toLinearMap) (Finsupp.lhom_ext' fun x => LinearMap.ext_ring
      (Finsupp.ext fun y => ?_)) s
  exact (hatChains_levelMap f x y).trans ((one_mul _).symm.trans
    (matrixMap_single_apply (fun x y => f x y 0) x (1 : ℤ) y).symm)

/-- The matrix of the differential of hat chains. -/
theorem hatChains_levelDifferential [Finite G] (c : G → G → ℤ → ℤ)
    (v : G × Flavour.hat.levels →₀ ℤ) : hatChains G (levelDifferential c Flavour.hat.levels v) =
      matrixMap (fun x y => c x y 0) (hatChains G v) :=
  hatChains_levelMap_eq c v

/-- The chain of hat chains that are mapped to other generators. -/
theorem hatChains_mapDomain (i : A → G) (v : A × Flavour.hat.levels →₀ ℤ) :
    hatChains G (v.mapDomain (Prod.map i id)) = (hatChains A v).mapDomain i := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [Finsupp.mapDomain_add, map_add, hv, hw]
  | single x r =>
    have h {H : Type} (p : H × Flavour.hat.levels) : hatChains H (Finsupp.single p r) =
      Finsupp.single p.1 r := Finsupp.domLCongr_single _ _ _
    rw [Finsupp.mapDomain_single, h, h, Finsupp.mapDomain_single, Prod.map_fst]

/-- The classes of the cycles in a block of generators. -/
def blockClasses (c : G → G → ℤ → ℤ) (i : A → G) : Set (levelHomology c Flavour.hat.levels) :=
  {a | ∃ b : A →₀ ℤ, HasClass ((hatChains G).symm (b.mapDomain i)) a}

variable [Finite B] [Finite G'] {i : A → G} {j : B → G'} (hi : Injective i) (hj : Injective j)
  {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ} {f : G → G' → ℤ → ℤ}
  {m : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
  (hm : InducesOnHomology (levelMap f Flavour.hat.levels) m)

include hj hm in
/-- The image of a cycle in a block that is mapped to a block. -/
theorem hasClass_map (hf : ∀ x, ∀ y ∉ range j, f (i x) y 0 = 0) {b : A →₀ ℤ} {a}
    (ha : HasClass ((hatChains G).symm (b.mapDomain i)) a) :
    HasClass ((hatChains G').symm
      ((matrixMap (fun (x : A) (y : B) => f (i x) (j y) 0) b).mapDomain j)) (m a) := by
  convert hasClass_of_inducesOnHomology hm ha using 1
  refine (hatChains G').injective ?_
  rw [hatChains_levelMap_eq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    matrixMap_mapDomain hj hf]

include hj hm in
/-- **Classes of a block** that is mapped to a block. -/
theorem mapsTo_blockClasses (hf : ∀ x, ∀ y ∉ range j, f (i x) y 0 = 0) :
    MapsTo m (blockClasses c i) (blockClasses c' j) :=
  fun _ ⟨_, ha⟩ => ⟨_, hasClass_map hj hm hf ha⟩

variable [Finite A] [Finite G] (hc : ∀ x, ∀ y ∉ range i, c (i x) y 0 = 0) {δ : A → A → ℤ}
  {δ' : B → B → ℤ} {μ : A → B → ℤ} {u : ℤˣ} (hδ : ∀ x y, c (i x) (i y) 0 = δ x y)
  (hδ' : ∀ x y, c' (j x) (j y) 0 = δ' x y) (hμ : ∀ x y, f (i x) (j y) 0 = u * μ x y)

include hi hj hm hc hδ hδ' hμ

/-- **The map is injective** on the classes of a block if its matrix is injective on the homology of
the block. -/
theorem eq_zero_of_mem_blockClasses (hc' : ∀ x ∉ range j, ∀ y, c' x (j y) 0 = 0)
    (h : ∀ b, matrixMap δ b = 0 → matrixMap μ b ∈ LinearMap.range (matrixMap δ') →
      b ∈ LinearMap.range (matrixMap δ))
    {a} (ha : a ∈ blockClasses c i) (h0 : m a = 0) : a = 0 := by
  obtain rfl : (fun x y => c (i x) (i y) 0) = δ := funext₂ hδ
  obtain rfl : (fun x y => c' (j x) (j y) 0) = δ' := funext₂ hδ'
  obtain ⟨b, ha⟩ := ha
  have h1 := hasClass_of_inducesOnHomology hm ha
  rw [h0] at h1
  obtain ⟨w, hw⟩ := (hasClass_zero.iff_of_cycle h1.cycle).1 h1
  have h2 := congrArg (hatChains G') hw
  rw [sub_zero, hatChains_levelDifferential, hatChains_levelMap_eq,
    LinearEquiv.apply_symm_apply] at h2
  have h3 := congrArg (hatChains G) ha.cycle
  rw [hatChains_levelDifferential, LinearEquiv.apply_symm_apply, map_zero] at h3
  have h4 : matrixMap (fun x y : A => c (i x) (i y) 0) b = 0 := by
    rw [← comapDomain_matrixMap_mapDomain (c := fun x y => c x y 0) hi, h3,
      Finsupp.comapDomain_zero]
  have h5 : (u : ℤ) • matrixMap μ b =
      matrixMap (fun x y : B => c' (j x) (j y) 0) ((hatChains G' w).comapDomain j hj.injOn) := by
    rw [← matrixMap_mul, ← funext₂ hμ,
      ← comapDomain_matrixMap_mapDomain (c := fun x y => f x y 0) hj, ← h2,
      comapDomain_matrixMap (c := fun x y => c' x y 0) hj hj hc']
  obtain ⟨b', rfl⟩ := h b h4 ⟨(u : ℤ) • _, by
    rw [map_smul, ← h5, smul_smul, Int.units_coe_mul_self, one_smul]⟩
  refine ha.unique ((hasClass_zero.iff_of_cycle ha.cycle).2 ⟨(hatChains G).symm (b'.mapDomain i),
    (hatChains G).injective ?_⟩)
  rw [sub_zero, hatChains_levelDifferential, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, matrixMap_mapDomain hi hc]

/-- **The map is surjective** onto the classes of a block if its matrix is surjective on the
homology of the block. -/
theorem surjOn_blockClasses (hf : ∀ x, ∀ y ∉ range j, f (i x) y 0 = 0)
    (h : ∀ d, matrixMap δ' d = 0 → ∃ b, matrixMap δ b = 0 ∧ matrixMap μ b = d) :
    SurjOn m (blockClasses c i) (blockClasses c' j) := fun z ⟨d, hz⟩ => by
  obtain rfl : (fun x y => c (i x) (i y) 0) = δ := funext₂ hδ
  obtain rfl : (fun x y => c' (j x) (j y) 0) = δ' := funext₂ hδ'
  have h1 := congrArg (hatChains G') hz.cycle
  rw [hatChains_levelDifferential, LinearEquiv.apply_symm_apply, map_zero] at h1
  have h2 : matrixMap (fun x y => c' (j x) (j y) 0) d = 0 := by
    rw [← comapDomain_matrixMap_mapDomain (c := fun x y => c' x y 0) hj, h1,
      Finsupp.comapDomain_zero]
  obtain ⟨b, hb, hb'⟩ := h ((u : ℤ) • d) (by rw [map_smul, h2, smul_zero])
  obtain ⟨a, ha⟩ := exists_hasClass (c := c) (v := (hatChains G).symm (b.mapDomain i))
    ((hatChains G).injective (by
      rw [hatChains_levelDifferential, LinearEquiv.apply_symm_apply, matrixMap_mapDomain hi hc, hb,
        Finsupp.mapDomain_zero, map_zero]))
  have h3 := hasClass_map hj hm hf ha
  rw [funext₂ hμ, matrixMap_mul, hb', smul_smul, Int.units_coe_mul_self, one_smul] at h3
  exact ⟨a, ⟨b, ha⟩, h3.unique hz⟩

end Classes

end RefinedNotions.ClosedTwist
