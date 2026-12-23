/-
The reduced space of residual fields of two glued pieces, for given choices.
-/
import Canon.Models.FurtherNotions.BVBFV.Reduced.Seam

/-!
# The reduced space of residual fields

Let `L₁` and `L₂` be the classes on the seam that come from `M₁` and from `M₂`.  Sections of the
restrictions to the seam and complements of `L₁ ∩ L₂^⊥` in `L₁` and of `L₁^⊥ ∩ L₂` in `L₂` define a
subspace of the residual fields `V₁ × V₂` of the pieces, the reduced space.  Its vectors extend to
classes on `M`, each class being reached from one of them.

## Main definitions

* `FurtherNotions.ReducedSpace.Choices`: the sections and complements.
* `FurtherNotions.ReducedSpace.Choices.IsReduced`: the vectors of the reduced space.
* `FurtherNotions.ReducedSpace.Extensions`: the extensions of classes to `M`.
* `FurtherNotions.ReducedSpace.Extensions.glue`: the map from `V₁ × V₂` to the residual fields of `M`.

## Main results

* `FurtherNotions.ReducedSpace.Choices.exists_secondA`, `Choices.exists_firstB`: the components of the
  vector of the reduced space that extends to a given class.
-/

open scoped Manifold ContDiff
open Manifold Module Set Function BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.ReducedSpace

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {p q : ℕ}

/-- The classes on the seam orthogonal to `L₂`, the restrictions of classes on `M₂`. -/
def orthogonalA (p : ℕ) : Submodule ℝ (deRhamCohomology (𝓡 n) G.S p) :=
  ⨅ (q) (y), LinearMap.ker (poincare G q p (seamB G q y))

/-- The classes on the seam orthogonal to `L₁`, the restrictions of classes on `M₁`. -/
def orthogonalB (q : ℕ) : Submodule ℝ (deRhamCohomology (𝓡 n) G.S q) :=
  ⨅ (p) (x), LinearMap.ker ((poincare G q p).flip (seamA G p x))

/-- A class on `M₁` comes from `M` if and only if its restriction to the seam is orthogonal to `L₂`.
-/
theorem exists_restrictA_iff_mem {x : P₁.cohomologyA p} :
    (∃ x', restrictA G p x' = x) ↔ seamA G p x ∈ orthogonalA G p := by
  simp [exists_restrictA_eq_iff, orthogonalA]

/-- A class on `M₂` comes from `M` if and only if its restriction to the seam is orthogonal to `L₁`.
-/
theorem exists_restrictB_iff_mem {y : P₂.cohomologyB q} :
    (∃ y', restrictB G q y' = y) ↔ seamB G q y ∈ orthogonalB G q := by
  simp [exists_restrictB_eq_iff, orthogonalB]

/-- What is chosen to define the reduced space: sections `σ₁`, `σ₂` of the restrictions to the seam
over their images `L₁` and `L₂`, a complement of `L₁ ∩ L₂^⊥` in `L₁` and one of `L₁^⊥ ∩ L₂` in
`L₂`. -/
structure Choices where
  /-- The section `σ₁`. -/
  sectionA : ∀ p, deRhamCohomology (𝓡 n) G.S p →ₗ[ℝ] P₁.cohomologyA p
  seamA_sectionA : ∀ p x, seamA G p (sectionA p (seamA G p x)) = seamA G p x
  /-- The section `σ₂`. -/
  sectionB : ∀ q, deRhamCohomology (𝓡 n) G.S q →ₗ[ℝ] P₂.cohomologyB q
  seamB_sectionB : ∀ q y, seamB G q (sectionB q (seamB G q y)) = seamB G q y
  /-- The complement in `L₁`. -/
  crossA : ∀ p, Submodule ℝ (deRhamCohomology (𝓡 n) G.S p)
  crossA_inf : ∀ p, crossA p ⊓ orthogonalA G p = ⊥
  crossA_sup : ∀ p, crossA p ⊔ LinearMap.range (seamA G p) ⊓ orthogonalA G p =
    LinearMap.range (seamA G p)
  /-- The complement in `L₂`. -/
  crossB : ∀ q, Submodule ℝ (deRhamCohomology (𝓡 n) G.S q)
  crossB_inf : ∀ q, crossB q ⊓ orthogonalB G q = ⊥
  crossB_sup : ∀ q, crossB q ⊔ LinearMap.range (seamB G q) ⊓ orthogonalB G q =
    LinearMap.range (seamB G q)

/-- A linear map has a section over its image. -/
theorem exists_section {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (r : X →ₗ[ℝ] Y) : ∃ s : Y →ₗ[ℝ] X, ∀ x, r (s (r x)) = r x := by
  obtain ⟨t, ht⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨s, hs⟩ := t.exists_extend
  exact ⟨s, fun x => (congrArg r (LinearMap.congr_fun hs (r.rangeRestrict x))).trans
    (congrArg Subtype.val (LinearMap.congr_fun ht (r.rangeRestrict x)))⟩

/-- A subspace `L` has a complement of `L ∩ N` that meets `N` only in zero. -/
theorem exists_complement {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (L N : Submodule ℝ Y) :
    ∃ T : Submodule ℝ Y, T ⊓ N = ⊥ ∧ T ⊔ L ⊓ N = L := by
  obtain ⟨T, hT⟩ := exists_isCompl (L ⊓ N)
  refine ⟨T ⊓ L, by rw [inf_assoc, inf_comm, hT.inf_eq_bot], ?_⟩
  rw [sup_comm, ← sup_inf_assoc_of_le T (inf_le_left : L ⊓ N ≤ L), hT.sup_eq_top, top_inf_eq]

/-- The choices can be made. -/
instance : Nonempty (Choices G) := by
  choose sA hsA using fun p => exists_section (seamA G p)
  choose sB hsB using fun q => exists_section (seamB G q)
  choose cA hcA hcA' using fun p =>
    exists_complement (LinearMap.range (seamA G p)) (orthogonalA G p)
  choose cB hcB hcB' using fun q =>
    exists_complement (LinearMap.range (seamB G q)) (orthogonalB G q)
  exact ⟨⟨sA, hsA, sB, hsB, cA, hcA, hcA', cB, hcB, hcB'⟩⟩

/-- Extensions to `M` of the classes on `M₁` and on `M₂` that can be extended, orthogonal to each
other. -/
structure Extensions where
  /-- The extension of classes relative to `∂₁M₁`. -/
  extA : ∀ p, P₁.cohomologyA p →ₗ[ℝ] P.cohomologyA p
  restrictA_extA : ∀ p x, seamA G p x ∈ orthogonalA G p → restrictA G p (extA p x) = x
  /-- The extension of classes relative to `∂₂M₂`. -/
  extB : ∀ q, P₂.cohomologyB q →ₗ[ℝ] P.cohomologyB q
  restrictB_extB : ∀ q y, seamB G q y ∈ orthogonalB G q → restrictB G q (extB q y) = y
  orthogonal : ∀ p q x y, seamA G p x ∈ orthogonalA G p → seamB G q y ∈ orthogonalB G q →
    classPairing P p q (extB q y) (extA p x) = 0

variable {G}

/-- The vectors of the **reduced space** in `V₁ × V₂`: their `a₁` and `b₂` extend to `M`, their
`a₂` and `b₁` vanish on the images of the complements. -/
def Choices.IsReduced (C : Choices G) {g : ℤ} (v : PairResidual P₁ P₂ g) : Prop :=
  (∀ k, seamA G k.1 (v.1.1 k) ∈ orthogonalA G k.1) ∧
  (∀ k, seamB G k.1 (v.2.2 k) ∈ orthogonalB G k.1) ∧
  (∀ k, ∀ q, ∀ d ∈ C.crossB q, classPairing P₂ k.1 q (C.sectionB q d) (v.2.1 k) = 0) ∧
  ∀ k, ∀ p, ∀ c ∈ C.crossA p, classPairing P₁ p k.1 (v.1.2 k) (C.sectionA p c) = 0

/-- The classes on `M` given by residual fields of the pieces: the sum of their extensions. -/
def Extensions.glue (E : Extensions G) (g : ℤ) : PairResidual P₁ P₂ g →ₗ[ℝ] ResidualFields P g where
  toFun v := (fun k => E.extA k.1 (v.1.1 k) + extendA G k.1 (v.2.1 k),
    fun k => extendB G k.1 (v.1.2 k) + E.extB k.1 (v.2.2 k))
  map_add' _ _ := Prod.ext
    (funext fun k => (congrArg₂ (· + ·) ((E.extA k.1).map_add _ _)
      ((extendA G k.1).map_add _ _)).trans (add_add_add_comm _ _ _ _))
    (funext fun k => (congrArg₂ (· + ·) ((extendB G k.1).map_add _ _)
      ((E.extB k.1).map_add _ _)).trans (add_add_add_comm _ _ _ _))
  map_smul' c _ := Prod.ext
    (funext fun k => (congrArg₂ (· + ·) ((E.extA k.1).map_smul c _)
      ((extendA G k.1).map_smul c _)).trans (smul_add _ _ _).symm)
    (funext fun k => (congrArg₂ (· + ·) ((extendB G k.1).map_smul c _)
      ((E.extB k.1).map_smul c _)).trans (smul_add _ _ _).symm)

/-- Preimages under a linear map, unique in a subspace, can be taken linearly. -/
theorem exists_linear_lift {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z] (f : X →ₗ[ℝ] Z) (κ : Y →ₗ[ℝ] Z)
    (N : Submodule ℝ Y) (h₀ : ∀ y ∈ N, κ y = 0 → y = 0) (h : ∀ x, ∃ y ∈ N, κ y = f x) :
    ∃ τ : X →ₗ[ℝ] Y, ∀ x, τ x ∈ N ∧ κ (τ x) = f x := by
  choose τ h₁ h₂ using h
  refine ⟨⟨⟨τ, fun x y => ?_⟩, fun c x => ?_⟩, fun x => ⟨h₁ x, h₂ x⟩⟩
  · refine sub_eq_zero.1 (h₀ _ (N.sub_mem (h₁ _) (N.add_mem (h₁ _) (h₁ _))) ?_)
    rw [map_sub, map_add, h₂, h₂, h₂, map_add, sub_self]
  · refine sub_eq_zero.1 (h₀ _ (N.sub_mem (h₁ _) (N.smul_mem c (h₁ _))) ?_)
    rw [map_sub, RingHom.id_apply, map_smul, h₂, h₂, map_smul, sub_self]

namespace Choices

variable (C : Choices G)

/-- The section of the complement in `L₁` is a complement of the classes on `M₁` that come from `M`.
-/
theorem isComplA (p : ℕ) : IsCompl ((orthogonalA G p).comap (seamA G p))
    ((C.crossA p).map (C.sectionA p)) := by
  have hc : ∀ c ∈ C.crossA p, seamA G p (C.sectionA p c) = c := fun c hc => by
    obtain ⟨x, rfl⟩ := (C.crossA_sup p).le (Submodule.mem_sup_left hc)
    exact C.seamA_sectionA p x
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · rintro _ h ⟨c, hcc, rfl⟩
    rw [Submodule.mem_comap, hc c hcc] at h
    rw [(Submodule.mem_bot ℝ).1 ((C.crossA_inf p).le ⟨hcc, h⟩), map_zero]
  · obtain ⟨c, hcc, u, hu, e⟩ := Submodule.mem_sup.1
      ((C.crossA_sup p).ge (LinearMap.mem_range_self (seamA G p) x))
    refine Submodule.mem_sup.2 ⟨x - C.sectionA p c, ?_, _, ⟨c, hcc, rfl⟩, sub_add_cancel _ _⟩
    rw [Submodule.mem_comap, map_sub, hc c hcc, ← e, add_sub_cancel_left]
    exact hu.2

/-- The section of the complement in `L₂` is a complement of the classes on `M₂` that come from `M`.
-/
theorem isComplB (q : ℕ) : IsCompl ((orthogonalB G q).comap (seamB G q))
    ((C.crossB q).map (C.sectionB q)) := by
  have hc : ∀ c ∈ C.crossB q, seamB G q (C.sectionB q c) = c := fun c hc => by
    obtain ⟨x, rfl⟩ := (C.crossB_sup q).le (Submodule.mem_sup_left hc)
    exact C.seamB_sectionB q x
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · rintro _ h ⟨c, hcc, rfl⟩
    rw [Submodule.mem_comap, hc c hcc] at h
    rw [(Submodule.mem_bot ℝ).1 ((C.crossB_inf q).le ⟨hcc, h⟩), map_zero]
  · obtain ⟨c, hcc, u, hu, e⟩ := Submodule.mem_sup.1
      ((C.crossB_sup q).ge (LinearMap.mem_range_self (seamB G q) x))
    refine Submodule.mem_sup.2 ⟨x - C.sectionB q c, ?_, _, ⟨c, hcc, rfl⟩, sub_add_cancel _ _⟩
    rw [Submodule.mem_comap, map_sub, hc c hcc, ← e, add_sub_cancel_left]
    exact hu.2

/-- Extension by zero from the second piece is injective on the classes that vanish on the image
of the complement. -/
theorem eq_zero_of_extendA {x : P₂.cohomologyA p}
    (hx : ∀ q, ∀ d ∈ C.crossB q, classPairing P₂ p q (C.sectionB q d) x = 0)
    (h : extendA G p x = 0) : x = 0 := by
  by_cases hp : p ≤ n + 1
  swap
  · exact P₂.cohomologyA_eq_zero (by omega) _
  refine eq_zero_of_classPairing_left P₂ (q := n + 1 - p) (by omega) _ fun y => ?_
  obtain ⟨y', hy', _, ⟨d, hd, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((codisjoint_iff.1 (C.isComplB (n + 1 - p)).2).ge (Submodule.mem_top (x := y)))
  obtain ⟨z, rfl⟩ := (exists_restrictB_iff_mem G).2 hy'
  rw [map_add, LinearMap.add_apply, hx _ d hd, add_zero, ← classPairing_extendA G (by omega), h,
    map_zero]

/-- Extension by zero from the first piece is injective on the classes that vanish on the image of
the complement. -/
theorem eq_zero_of_extendB {y : P₁.cohomologyB q}
    (hy : ∀ p, ∀ c ∈ C.crossA p, classPairing P₁ p q y (C.sectionA p c) = 0)
    (h : extendB G q y = 0) : y = 0 := by
  by_cases hq : q ≤ n + 1
  swap
  · exact P₁.cohomologyB_eq_zero (by omega) _
  refine eq_zero_of_classPairing_right P₁ (p := n + 1 - q) (by omega) _ fun x => ?_
  obtain ⟨x', hx', _, ⟨c, hc, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((codisjoint_iff.1 (C.isComplA (n + 1 - q)).2).ge (Submodule.mem_top (x := x)))
  obtain ⟨z, rfl⟩ := (exists_restrictA_iff_mem G).2 hx'
  rw [map_add, hy _ c hc, add_zero, ← classPairing_extendB G (by omega), h, map_zero,
    LinearMap.zero_apply]

/-- Every class extended by zero from the second piece is the extension of one that vanishes on
the image of the complement. -/
theorem exists_extendA_eq (x : P₂.cohomologyA p) : ∃ x' : P₂.cohomologyA p,
    (∀ q, ∀ d ∈ C.crossB q, classPairing P₂ p q (C.sectionB q d) x' = 0) ∧
      extendA G p x' = extendA G p x := by
  by_cases hp : p ≤ n + 1
  swap
  · exact ⟨0, fun q d _ => map_zero _, congrArg _ (P₂.cohomologyA_eq_zero (by omega) _).symm⟩
  have hc := C.isComplB (n + 1 - p)
  obtain ⟨x', hx'⟩ := surjective_classPairing_flip P₂ (p := p) (q := n + 1 - p) (by omega)
    (((classPairing P₂ p (n + 1 - p)).flip x).comp (Submodule.projection _ _ hc))
  have hx'' : ∀ y, classPairing P₂ p (n + 1 - p) y x' =
      classPairing P₂ p (n + 1 - p) (Submodule.projection _ _ hc y) x := LinearMap.congr_fun hx'
  refine ⟨x', fun q d hd => ?_, ?_⟩
  · by_cases hq : q = n + 1 - p
    · subst hq
      rw [hx'', Submodule.projection_apply_of_mem_right hc ⟨d, hd, rfl⟩, map_zero,
        LinearMap.zero_apply]
    · rw [classPairing_eq_zero P₂ (by omega), LinearMap.zero_apply, LinearMap.zero_apply]
  · refine sub_eq_zero.1 (eq_zero_of_classPairing_left P (q := n + 1 - p) (by omega) _ fun y => ?_)
    rw [map_sub, classPairing_extendA G (by omega), classPairing_extendA G (by omega), hx'',
      Submodule.projection_apply_of_mem_left hc ((exists_restrictB_iff_mem G).1 ⟨y, rfl⟩),
      sub_self]

/-- Every class extended by zero from the first piece is the extension of one that vanishes on the
image of the complement. -/
theorem exists_extendB_eq (y : P₁.cohomologyB q) : ∃ y' : P₁.cohomologyB q,
    (∀ p, ∀ c ∈ C.crossA p, classPairing P₁ p q y' (C.sectionA p c) = 0) ∧
      extendB G q y' = extendB G q y := by
  by_cases hq : q ≤ n + 1
  swap
  · exact ⟨0, fun p c _ => by rw [map_zero, LinearMap.zero_apply],
      congrArg _ (P₁.cohomologyB_eq_zero (by omega) _).symm⟩
  have hc := C.isComplA (n + 1 - q)
  obtain ⟨y', hy'⟩ := surjective_classPairing P₁ (p := n + 1 - q) (q := q) (by omega)
    ((classPairing P₁ (n + 1 - q) q y).comp (Submodule.projection _ _ hc))
  have hy'' : ∀ x, classPairing P₁ (n + 1 - q) q y' x =
      classPairing P₁ (n + 1 - q) q y (Submodule.projection _ _ hc x) := LinearMap.congr_fun hy'
  refine ⟨y', fun p c hcc => ?_, ?_⟩
  · by_cases hp : p = n + 1 - q
    · subst hp
      rw [hy'', Submodule.projection_apply_of_mem_right hc ⟨c, hcc, rfl⟩, map_zero]
    · rw [classPairing_eq_zero P₁ (by omega), LinearMap.zero_apply, LinearMap.zero_apply]
  · refine sub_eq_zero.1 (eq_zero_of_classPairing_right P (p := n + 1 - q) (by omega) _ fun x => ?_)
    rw [map_sub, LinearMap.sub_apply, classPairing_extendB G (by omega),
      classPairing_extendB G (by omega), hy'',
      Submodule.projection_apply_of_mem_left hc ((exists_restrictA_iff_mem G).1 ⟨x, rfl⟩),
      sub_self]

/-- The classes on `M₂` that vanish on the image of the complement. -/
def annihilatorA (p : ℕ) : Submodule ℝ (P₂.cohomologyA p) :=
  ⨅ (q) (d ∈ C.crossB q), LinearMap.ker (classPairing P₂ p q (C.sectionB q d))

/-- The classes on `M₁` that vanish on the image of the complement. -/
def annihilatorB (q : ℕ) : Submodule ℝ (P₁.cohomologyB q) :=
  ⨅ (p) (c ∈ C.crossA p), LinearMap.ker ((classPairing P₁ p q).flip (C.sectionA p c))

/-- A class on `M₂` belongs to the annihilator if it pairs to zero with the section of the
complement. -/
theorem mem_annihilatorA {x : P₂.cohomologyA p} : x ∈ C.annihilatorA p ↔
    ∀ q, ∀ d ∈ C.crossB q, classPairing P₂ p q (C.sectionB q d) x = 0 := by
  simp [annihilatorA]

/-- A class on `M₁` belongs to the annihilator if it pairs to zero with the section of the
complement. -/
theorem mem_annihilatorB {y : P₁.cohomologyB q} : y ∈ C.annihilatorB q ↔
    ∀ p, ∀ c ∈ C.crossA p, classPairing P₁ p q y (C.sectionA p c) = 0 := by
  simp [annihilatorB]

variable (E : Extensions G)

/-- The `a₂` of the vector of the reduced space that is glued to a given class. -/
theorem exists_secondA (p : ℕ) : ∃ τ : P.cohomologyA p →ₗ[ℝ] P₂.cohomologyA p, ∀ x,
    τ x ∈ C.annihilatorA p ∧ extendA G p (τ x) = x - E.extA p (restrictA G p x) := by
  refine exists_linear_lift (LinearMap.id - (E.extA p).comp (restrictA G p)) (extendA G p)
    (C.annihilatorA p) (fun x hx => C.eq_zero_of_extendA (C.mem_annihilatorA.1 hx)) fun x => ?_
  obtain ⟨z, hz⟩ := ReducedSpace.exists_extendA_eq G (x := x - E.extA p (restrictA G p x)) (by
    rw [map_sub, E.restrictA_extA p _ ((exists_restrictA_iff_mem G).1 ⟨x, rfl⟩), sub_self])
  obtain ⟨z', hz', e⟩ := C.exists_extendA_eq z
  exact ⟨z', C.mem_annihilatorA.2 hz', e.trans hz⟩

/-- The `b₁` of the vector of the reduced space that is glued to a given class. -/
theorem exists_firstB (q : ℕ) : ∃ σ : P.cohomologyB q →ₗ[ℝ] P₁.cohomologyB q, ∀ y,
    σ y ∈ C.annihilatorB q ∧ extendB G q (σ y) = y - E.extB q (restrictB G q y) := by
  refine exists_linear_lift (LinearMap.id - (E.extB q).comp (restrictB G q)) (extendB G q)
    (C.annihilatorB q) (fun y hy => C.eq_zero_of_extendB (C.mem_annihilatorB.1 hy)) fun y => ?_
  obtain ⟨z, hz⟩ := ReducedSpace.exists_extendB_eq G (y := y - E.extB q (restrictB G q y)) (by
    rw [map_sub, E.restrictB_extB q _ ((exists_restrictB_iff_mem G).1 ⟨y, rfl⟩), sub_self])
  obtain ⟨z', hz', e⟩ := C.exists_extendB_eq z
  exact ⟨z', C.mem_annihilatorB.2 hz', e.trans hz⟩

end Choices

end FurtherNotions.ReducedSpace
