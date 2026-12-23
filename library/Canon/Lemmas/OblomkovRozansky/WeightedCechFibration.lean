/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechExact
import Canon.Lemmas.OblomkovRozansky.WeightedCechCover

/-!
# Čech complexes over a second cover

Let the indices of a module with weights `M` contain a base part, the image of an ordered
embedding, and a fibre part `B`, such that the sets of indices meeting `B` form an exact
subquotient.  The Čech complex of `B` is a quotient of it, with the complex on the sets meeting
both parts as the kernel.  If the cochains of a module `P` on the base map to that kernel with
exact cone, the homology of `B` is that of the base with values in `P`, with the weight shifted by
that of the differential (`nonempty_homology_equiv_of_cone`).  The cone is exact as soon as it is
so on the column of each set of base indices (`IsDoubleMap.exists_cone_primitive`), and there only
primitives of any weight have to be given, as the weights of the map decompose them.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `LocalizedCech.WeightedModule.doubleSets`, `LocalizedCech.WeightedModule.columnSets`: the sets
  meeting both parts, and those over one set of base indices.
* `LocalizedCech.WeightedModule.IsDoubleMap`: a map from the base to the sets meeting both parts.

## Main results

* `LocalizedCech.WeightedModule.IsDoubleMap.nonempty_homology_equiv`: the two homologies.
-/

noncomputable section

open Finset MatrixFactorization MvPolynomial

namespace LocalizedCech.WeightedModule

variable {ι : Type} [LinearOrder ι]

section Sets

variable {I B : Finset ι}

/-- The sets of indices of `I ∪ B` meeting both parts. -/
def doubleSets (I B : Finset ι) : Set (Finset ι) :=
  {J | J ⊆ I ∪ B ∧ ¬J ⊆ I ∧ ¬J ⊆ B}

/-- The sets meeting both parts whose base part is `A`. -/
def columnSets (I B : Finset ι) (A : Finset ι) : Set (Finset ι) :=
  {J | J ∈ doubleSets I B ∧ J ∩ I = A}

omit [LinearOrder ι] in
theorem nonempty_of_not_subset {J : Finset ι} (h : ¬J ⊆ I) : J.Nonempty :=
  (Finset.not_subset.1 h).imp fun _ ha => ha.1

theorem doubleSets_subset_cover [Fintype ι] : doubleSets I B ⊆ cover univ := fun _ h =>
  ⟨nonempty_of_not_subset h.2.1, subset_univ _⟩

theorem columnSets_subset (A : Finset ι) : columnSets I B A ⊆ doubleSets I B :=
  fun _ h => h.1

theorem ordConnected_doubleSets : (doubleSets I B).OrdConnected :=
  ⟨fun _ hA _ hC _ hK => ⟨hK.2.trans hC.1, fun h => hA.2.1 (hK.1.trans h),
    fun h => hA.2.2 (hK.1.trans h)⟩⟩

theorem ordConnected_not_subset :
    ({J : Finset ι | J ⊆ I ∪ B ∧ ¬J ⊆ I} : Set (Finset ι)).OrdConnected :=
  ⟨fun _ hA _ hC _ hK => ⟨hK.2.trans hC.1, fun h => hA.2 (hK.1.trans h)⟩⟩

omit [LinearOrder ι] in
theorem not_subset_of_mem_cover (hIB : Disjoint I B) {J : Finset ι} (hJ : J ∈ cover B) :
    ¬J ⊆ I := fun h => by
  obtain ⟨a, ha⟩ := hJ.1
  exact Finset.disjoint_left.1 hIB (h ha) (hJ.2 ha)

end Sets

variable {Γ : Type*}

section Monoid

variable [CommMonoid Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ} (M : WeightedModule χ δ)

/-- The cochains of a weight on a family of sets of indices. -/
def supported (W : Set (Finset ι)) (c : Γ →* ℂˣ) : Submodule ℂ M.Cochain where
  carrier := {x | (∀ J ∉ W, x J = 0) ∧ ∀ J, x J ∈ M.localWeight J (c * δ ^ J.card)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => Submodule.zero_mem _⟩
  add_mem' hx hy := ⟨fun J hJ => by simp [hx.1 J hJ, hy.1 J hJ],
    fun J => add_mem (hx.2 J) (hy.2 J)⟩
  smul_mem' a _ hx := ⟨fun J hJ => by simp [hx.1 J hJ], fun J => Submodule.smul_mem _ a (hx.2 J)⟩

variable {M} in
theorem supported_mono {V W : Set (Finset ι)} (h : V ⊆ W) {c : Γ →* ℂˣ} {x : M.Cochain}
    (hx : x ∈ M.supported V c) : x ∈ M.supported W c :=
  ⟨fun J hJ => hx.1 J fun h' => hJ (h h'), hx.2⟩

/-- The projection to a family of sets. -/
abbrev projOn (W : Set (Finset ι)) : Module.End ℂ M.Cochain :=
  (proj (R := MvPolynomial ι ℂ) W).restrictScalars ℂ

theorem projOn_mem_supported {V W : Set (Finset ι)} {c : Γ →* ℂˣ} {x : M.Cochain}
    (hx : x ∈ M.supported V c) : M.projOn W x ∈ M.supported W c := by
  refine ⟨fun J hJ => proj_apply_of_notMem hJ, fun J => ?_⟩
  by_cases hJ : J ∈ W
  · rw [LinearMap.restrictScalars_apply, proj_apply_of_mem hJ]
    exact hx.2 J
  · rw [LinearMap.restrictScalars_apply, proj_apply_of_notMem hJ]
    exact Submodule.zero_mem _

/-- The differential of a family of sets. -/
abbrev differentialOn (W : Set (Finset ι)) : Module.End ℂ M.Cochain :=
  M.projOn W * M.cochainDifferential.restrictScalars ℂ

theorem differentialOn_apply_of_mem {W : Set (Finset ι)} {x : M.Cochain} {J : Finset ι}
    (hJ : J ∈ W) : M.differentialOn W x J = M.cochainDifferential x J :=
  proj_apply_of_mem hJ

theorem differentialOn_apply_of_notMem {W : Set (Finset ι)} {x : M.Cochain} {J : Finset ι}
    (hJ : J ∉ W) : M.differentialOn W x J = 0 :=
  proj_apply_of_notMem hJ

theorem differentialOn_mem_supported [Fintype ι] {W : Set (Finset ι)} (hW : W ⊆ cover univ)
    {c : Γ →* ℂˣ} {x : M.Cochain} (hx : x ∈ M.supported W (c * δ)) :
    M.differentialOn W x ∈ M.supported W c := by
  have h := M.coverDifferential_mem_graded univ (supported_mono hW hx)
  refine ⟨fun J hJ => proj_apply_of_notMem hJ, fun J => ?_⟩
  by_cases hJ : J ∈ W
  · have h' := h.2 J
    rw [coverDifferential_apply, proj_apply_of_mem (hW hJ)] at h'
    rwa [differentialOn_apply_of_mem M hJ]
  · rw [differentialOn_apply_of_notMem M hJ]
    exact Submodule.zero_mem _

/-- On a convex family the differential squares to zero. -/
theorem differentialOn_differentialOn (hsq : M.differential * M.differential = 0)
    {W : Set (Finset ι)} (hW : W.OrdConnected) {x : M.Cochain} (hx : ∀ J ∉ W, x J = 0) :
    M.differentialOn W (M.differentialOn W x) = 0 := by
  funext J
  by_cases hJ : J ∈ W
  · rw [differentialOn_apply_of_mem M hJ]
    exact differential_proj_differential _ _ hsq hW hx hJ
  · exact proj_apply_of_notMem hJ

variable {I B : Finset ι}

/-- The restriction to `B` commutes with the differentials. -/
theorem projOn_differentialOn (hIB : Disjoint I B) {x : M.Cochain}
    (hx : ∀ J ∉ {J : Finset ι | J ⊆ I ∪ B ∧ ¬J ⊆ I}, x J = 0) :
    M.projOn (cover B) (M.differentialOn {J | J ⊆ I ∪ B ∧ ¬J ⊆ I} x) =
      M.coverDifferential B (M.projOn (cover B) x) := by
  funext J
  rw [coverDifferential_apply, LinearMap.restrictScalars_apply]
  by_cases hJ : J ∈ cover B
  swap
  · rw [proj_apply_of_notMem hJ, proj_apply_of_notMem hJ]
  rw [proj_apply_of_mem hJ, proj_apply_of_mem hJ, differentialOn_apply_of_mem M
    (show J ∈ {J : Finset ι | J ⊆ I ∪ B ∧ ¬J ⊆ I} from
      ⟨hJ.2.trans Finset.subset_union_right, not_subset_of_mem_cover hIB hJ⟩)]
  refine differential_congr _ _ _ fun K hK => ?_
  by_cases hK' : K ∈ cover B
  · exact (proj_apply_of_mem hK').symm
  · rw [LinearMap.restrictScalars_apply, proj_apply_of_notMem hK']
    exact hx K fun h => hK' ⟨nonempty_of_not_subset h.2, hK.trans hJ.2⟩

/-- A cochain on the sets meeting `B` that vanishes inside `B` lives on those meeting both
parts. -/
theorem eq_zero_of_notMem_doubleSets {x : M.Cochain}
    (hx : ∀ J ∉ {J : Finset ι | J ⊆ I ∪ B ∧ ¬J ⊆ I}, x J = 0)
    (h0 : M.projOn (cover B) x = 0) {J : Finset ι} (hJ : J ∉ doubleSets I B) : x J = 0 := by
  by_cases h : J ⊆ I ∪ B ∧ ¬J ⊆ I
  · have h' := congrFun h0 J
    rwa [LinearMap.restrictScalars_apply, proj_apply_of_mem (show J ∈ cover B from
      ⟨nonempty_of_not_subset h.2, by_contra fun hB => hJ ⟨h.1, h.2, hB⟩⟩)] at h'
  · exact hx J h

theorem projOn_cover_eq_zero {x : M.Cochain} (hx : ∀ J ∉ doubleSets I B, x J = 0) :
    M.projOn (cover B) x = 0 := by
  funext J
  by_cases hJ : J ∈ cover B
  · rw [LinearMap.restrictScalars_apply, proj_apply_of_mem hJ]
    exact hx J fun h => h.2.2 hJ.2
  · exact proj_apply_of_notMem hJ

/-- On cochains meeting both parts the differential of the sets meeting `B` is that of those
meeting both. -/
theorem differentialOn_eq_of_doubleSets {x : M.Cochain} (hx : ∀ J ∉ doubleSets I B, x J = 0) :
    M.differentialOn {J | J ⊆ I ∪ B ∧ ¬J ⊆ I} x = M.differentialOn (doubleSets I B) x := by
  funext J
  by_cases hJ : J ∈ doubleSets I B
  · rw [differentialOn_apply_of_mem M hJ,
      differentialOn_apply_of_mem M (show J ∈ {J : Finset ι | J ⊆ I ∪ B ∧ ¬J ⊆ I} from
        ⟨hJ.1, hJ.2.1⟩)]
  rw [differentialOn_apply_of_notMem M hJ]
  by_cases h : J ⊆ I ∪ B ∧ ¬J ⊆ I
  swap
  · exact proj_apply_of_notMem h
  rw [differentialOn_apply_of_mem M h]
  have hB : J ⊆ B := by_contra fun hB => hJ ⟨h.1, h.2, hB⟩
  rw [show M.cochainDifferential x J = M.cochainDifferential 0 J from
    differential_congr _ _ _ fun K hK => hx K fun hK' => hK'.2.2 (hK.trans hB), map_zero]
  rfl

end Monoid

/-! ### The connecting map -/

variable {ι₀ : Type} [LinearOrder ι₀] [Fintype ι₀] {Γ₀ : Type*} [CommMonoid Γ₀]
  {χ₀ : ι₀ → Γ₀ →* ℂˣ} {δ₀ : Γ₀ →* ℂˣ} {P : WeightedModule χ₀ δ₀}

section Connecting

variable [CommGroup Γ] [Fintype ι] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ} {M : WeightedModule χ δ}
  {I B : Finset ι}

/-- **The homology over the second cover.**  If the sets meeting `B` form an exact subquotient and
the cochains of `P` map to those of the sets meeting both parts with exact cone, the homology of
`B` is that of `P`, with the weight shifted by that of the differential. -/
theorem nonempty_homology_equiv_of_cone (hM : M.differential * M.differential = 0)
    (hIB : Disjoint I B)
    (hex : ExactOn (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal M.differential
      {J | J ⊆ I ∪ B ∧ ¬J ⊆ I})
    {f : P.Cochain →ₗ[ℂ] M.Cochain} {c : Γ₀ →* ℂˣ} {c' : Γ →* ℂˣ}
    (hf : ∀ j : ℤ, ∀ x ∈ P.graded univ (c * δ₀ ^ j),
      f x ∈ M.supported (doubleSets I B) (c' * δ ^ j))
    (hcomm : ∀ x, (∀ J ∉ cover univ, x J = 0) →
      f (P.coverDifferential univ x) = M.differentialOn (doubleSets I B) (f x))
    (hcone : ∀ j : ℤ, ∀ x ∈ P.graded univ (c * δ₀ ^ j),
      ∀ z ∈ M.supported (doubleSets I B) (c' * δ ^ (j + 1)),
      P.coverDifferential univ x = 0 → f x = M.differentialOn (doubleSets I B) z →
      ∃ x' ∈ P.graded univ (c * δ₀ ^ (j + 1)),
        ∃ z' ∈ M.supported (doubleSets I B) (c' * δ ^ (j + 2)),
          P.coverDifferential univ x' = x ∧
            f x' + M.differentialOn (doubleSets I B) z' = z) :
    Nonempty (P.Homology univ c ≃ₗ[ℂ] M.Homology B (c' * δ)) := by
  set W : Set (Finset ι) := {J | J ⊆ I ∪ B ∧ ¬J ⊆ I}
  set D := doubleSets I B
  have hDW : D ⊆ W := fun J h => ⟨h.1, h.2.1⟩
  have hWU : W ⊆ cover univ := fun J h => ⟨nonempty_of_not_subset h.2, subset_univ _⟩
  have hBW : cover B ⊆ W := fun J h =>
    ⟨h.2.trans Finset.subset_union_right, not_subset_of_mem_cover hIB h⟩
  have hc : c * δ₀ ^ (-1 : ℤ) * δ₀ = c := MonoidHom.ext fun s => by simp
  have e0 : c * δ₀ ^ (0 : ℤ) = c := MonoidHom.ext fun s => by simp
  have e0' : c' * δ ^ (0 : ℤ) = c' := MonoidHom.ext fun s => by simp
  have e1 : c' * δ ^ (1 : ℤ) = c' * δ := MonoidHom.ext fun s => by simp
  have e1₀ : c * δ₀ ^ (1 : ℤ) = c * δ₀ := MonoidHom.ext fun s => by simp
  have primitive : ∀ {a : Γ →* ℂˣ} {u : M.Cochain}, u ∈ M.supported W a →
      M.differentialOn W u = 0 → ∃ w ∈ M.supported W (a * δ), M.differentialOn W w = u := by
    intro a u hu hu0
    obtain ⟨y, hy, hyu⟩ := hex u hu.1 fun J hJ => by
      rw [← differentialOn_apply_of_mem M hJ, hu0]
      rfl
    obtain ⟨w, hw, hwW, hwu⟩ := M.exists_graded_primitive hWU
      (show u ∈ M.graded univ a from supported_mono hWU hu) hu.1 hy hyu
    refine ⟨w, ⟨hwW, hw.2⟩, funext fun J => ?_⟩
    by_cases hJ : J ∈ W
    · rw [differentialOn_apply_of_mem M hJ]
      exact hwu J hJ
    · rw [differentialOn_apply_of_notMem M hJ, hu.1 J hJ]
  let S : Submodule ℂ (P.Cochain × M.Cochain) :=
    (P.cycles univ c).prod (M.supported W (c' * δ)) ⊓ LinearMap.ker
      (M.differentialOn W ∘ₗ LinearMap.snd ℂ _ _ - f ∘ₗ LinearMap.fst ℂ _ _)
  have hS : ∀ {p}, p ∈ S ↔ (p.1 ∈ P.cycles univ c ∧ p.2 ∈ M.supported W (c' * δ)) ∧
      M.differentialOn W p.2 = f p.1 := fun {p} => by simp [S, sub_eq_zero]
  have hfD : ∀ {x}, x ∈ P.graded univ c → f x ∈ M.supported D c' := fun {x} hx => by
    have := hf 0 x (by rwa [e0])
    rwa [e0'] at this
  have hBcyc : ∀ p : S, M.projOn (cover B) p.1.2 ∈ M.cycles B (c' * δ) := fun p => by
    obtain ⟨⟨hx, hy⟩, hT⟩ := hS.1 p.2
    refine ⟨M.projOn_mem_supported hy, ?_⟩
    show M.coverDifferential B _ = 0
    rw [← M.projOn_differentialOn hIB hy.1, hT, M.projOn_cover_eq_zero (hfD hx.1).1]
  let πP : S →ₗ[ℂ] P.Homology univ c := Submodule.mkQ _ ∘ₗ LinearMap.codRestrict _
    (LinearMap.fst ℂ _ _ ∘ₗ S.subtype) fun p => (hS.1 p.2).1.1
  let πB : S →ₗ[ℂ] M.Homology B (c' * δ) := Submodule.mkQ _ ∘ₗ LinearMap.codRestrict _
    (M.projOn (cover B) ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ S.subtype) hBcyc
  have hsurjP : Function.Surjective πP := fun a => by
    induction a using Submodule.Quotient.induction_on with
    | _ x =>
      have hfx := hfD x.2.1
      obtain ⟨y, hy, hyx⟩ := primitive (supported_mono hDW hfx) (by
        rw [M.differentialOn_eq_of_doubleSets hfx.1, ← hcomm _ x.2.1.1,
          show P.coverDifferential univ x.1 = 0 from x.2.2, map_zero])
      exact ⟨⟨(x.1, y), hS.2 ⟨⟨x.2, hy⟩, hyx⟩⟩, rfl⟩
  have hsurjB : Function.Surjective πB := fun a => by
    induction a using Submodule.Quotient.induction_on with
    | _ z =>
      have hzW : z.1 ∈ M.supported W (c' * δ) := supported_mono hBW z.2.1
      have hzB : M.projOn (cover B) z.1 = z.1 := proj_eq_self_iff.2 z.2.1.1
      have hu := M.differentialOn_mem_supported hWU hzW
      have hu0 : M.projOn (cover B) (M.differentialOn W z.1) = 0 := by
        rw [M.projOn_differentialOn hIB hzW.1, hzB]
        exact z.2.2
      have huD : ∀ J ∉ D, M.differentialOn W z.1 J = 0 := fun J hJ =>
        M.eq_zero_of_notMem_doubleSets hu.1 hu0 hJ
      obtain ⟨x, hx, w, hw, hx0, hxw⟩ := hcone (-1) 0 (zero_mem _) (M.differentialOn W z.1)
        (by rw [neg_add_cancel, e0']; exact ⟨huD, hu.2⟩) (map_zero _) (by
          rw [map_zero, ← M.differentialOn_eq_of_doubleSets huD,
            M.differentialOn_differentialOn hM ordConnected_not_subset hzW.1])
      rw [neg_add_cancel, e0] at hx
      rw [show (-1 : ℤ) + 2 = 1 by norm_num, e1] at hw
      refine ⟨⟨(x, z.1 - w), hS.2 ⟨⟨⟨hx, hx0⟩, sub_mem hzW (supported_mono hDW hw)⟩, ?_⟩⟩,
        congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
      · rw [map_sub, M.differentialOn_eq_of_doubleSets hw.1, ← hxw, add_sub_cancel_right]
      · show M.projOn (cover B) (z.1 - w) = z.1
        rw [map_sub, M.projOn_cover_eq_zero hw.1, hzB, sub_zero]
  have hkerP : ∀ p, πP p = 0 ↔ p.1.1 ∈ P.boundaries univ c := fun p =>
    Submodule.Quotient.mk_eq_zero _
  have hkerB : ∀ p, πB p = 0 ↔ M.projOn (cover B) p.1.2 ∈ M.boundaries B (c' * δ) := fun p =>
    Submodule.Quotient.mk_eq_zero _
  have hker : LinearMap.ker πP = LinearMap.ker πB := by
    ext p
    obtain ⟨⟨hx, hy⟩, hT⟩ := hS.1 p.2
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hkerP, hkerB]
    constructor
    · rintro ⟨a, ha, hax⟩
      have hfa := hf 1 a (by rwa [e1₀])
      rw [e1] at hfa
      have hu : p.1.2 - f a ∈ M.supported W (c' * δ) := sub_mem hy (supported_mono hDW hfa)
      obtain ⟨w, hw, hwu⟩ := primitive hu (by
        rw [map_sub, hT, M.differentialOn_eq_of_doubleSets hfa.1, ← hcomm a ha.1, hax, sub_self])
      refine ⟨M.projOn (cover B) w, M.projOn_mem_supported hw, ?_⟩
      show M.coverDifferential B _ = _
      rw [← M.projOn_differentialOn hIB hw.1, hwu, map_sub, M.projOn_cover_eq_zero hfa.1, sub_zero]
    · rintro ⟨u, hu, huy⟩
      have huW : u ∈ M.supported W (c' * δ * δ) := supported_mono hBW hu
      have hy' : p.1.2 - M.differentialOn W u ∈ M.supported W (c' * δ) :=
        sub_mem hy (M.differentialOn_mem_supported hWU huW)
      have h0 : M.projOn (cover B) (p.1.2 - M.differentialOn W u) = 0 := by
        rw [map_sub, M.projOn_differentialOn hIB huW.1,
          show M.projOn (cover B) u = u from proj_eq_self_iff.2 hu.1, huy, sub_self]
      have hyD : ∀ J ∉ D, (p.1.2 - M.differentialOn W u) J = 0 := fun J hJ =>
        M.eq_zero_of_notMem_doubleSets hy'.1 h0 hJ
      obtain ⟨a, ha, -, -, hax, -⟩ := hcone 0 p.1.1 (by rw [e0]; exact hx.1)
        (p.1.2 - M.differentialOn W u) (by rw [zero_add, e1]; exact ⟨hyD, hy'.2⟩) hx.2 (by
          rw [← M.differentialOn_eq_of_doubleSets hyD, map_sub, hT,
            M.differentialOn_differentialOn hM ordConnected_not_subset huW.1, sub_zero])
      exact ⟨a, by rwa [zero_add, e1₀] at ha, hax⟩
  exact ⟨(LinearMap.quotKerEquivOfSurjective πP hsurjP).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective πB hsurjB))⟩

end Connecting

/-! ### The weights of the cochains on a family -/

section Weights

variable [CommGroup Γ] [Fintype ι] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ} {M : WeightedModule χ δ}
  {W : Set (Finset ι)}

theorem iSupIndep_supported (hW : W ⊆ cover univ) : iSupIndep (M.supported W) :=
  (M.iSupIndep_graded univ).mono fun _ _ hx => supported_mono hW hx

theorem eq_zero_of_mem_other (hW : W ⊆ cover univ) {c : Γ →* ℂˣ} {x : M.Cochain}
    (hx : x ∈ M.supported W c) (hx' : x ∈ ⨆ (a) (_ : a ≠ c), M.supported W a) : x = 0 :=
  Submodule.disjoint_def.1 (iSupIndep_supported hW c) x hx hx'

/-- The component of a weight of a cochain on the family. -/
theorem exists_component (hW : W ⊆ cover univ) {y : M.Cochain} (hy : ∀ J ∉ W, y J = 0)
    (c : Γ →* ℂˣ) :
    ∃ y₁ ∈ M.supported W c, y - y₁ ∈ ⨆ (a) (_ : a ≠ c), M.supported W a := by
  have h := M.mem_iSup_graded fun J hJ => hy J fun h => hJ (hW h)
  rw [iSup_split_single (M.graded univ) c] at h
  obtain ⟨y₁, hy₁, y₂, hy₂, e⟩ := Submodule.mem_sup.1 h
  have h₁ : ∀ {a : Γ →* ℂˣ} {z : M.Cochain}, z ∈ M.graded univ a →
      M.projOn W z ∈ M.supported W a := fun hz =>
    M.projOn_mem_supported (V := cover univ) hz
  refine ⟨M.projOn W y₁, h₁ hy₁, ?_⟩
  have hle : ⨆ (a) (_ : a ≠ c), M.graded univ a ≤
      (⨆ (a) (_ : a ≠ c), M.supported W a).comap (M.projOn W) :=
    iSup₂_le fun a ha z hz => le_iSup₂ (f := fun b (_ : b ≠ c) => M.supported W b) a ha (h₁ hz)
  have he := congrArg (M.projOn W) e
  rw [show M.projOn W y = y from proj_eq_self_iff.2 hy, map_add] at he
  rw [← he, add_sub_cancel_left]
  exact hle hy₂

theorem differentialOn_mem_other (hW : W ⊆ cover univ) {c : Γ →* ℂˣ} {x : M.Cochain}
    (hx : x ∈ ⨆ (a) (_ : a ≠ c * δ), M.supported W a) :
    M.differentialOn W x ∈ ⨆ (a) (_ : a ≠ c), M.supported W a := by
  have hle : ⨆ (a) (_ : a ≠ c * δ), M.supported W a ≤
      (⨆ (a) (_ : a ≠ c), M.supported W a).comap (M.differentialOn W) := by
    refine iSup₂_le fun a ha z hz => ?_
    rw [← weight_mul_inv_mul a δ] at hz
    exact le_iSup₂ (f := fun b (_ : b ≠ c) => M.supported W b) (a * δ⁻¹)
      (fun h => ha (by rw [← h, weight_mul_inv_mul]))
      (M.differentialOn_mem_supported hW hz)
  exact hle hx

end Weights

/-! ### The columns -/

section Columns

variable {ι₁ : Type} [LinearOrder ι₁] [Fintype ι₁] {Γ₁ : Type*} [CommGroup Γ₁]
  {χ₁ : ι₁ → Γ₁ →* ℂˣ} {δ₁ : Γ₁ →* ℂˣ} [CommGroup Γ] [Fintype ι] {χ : ι → Γ →* ℂˣ}
  {δ : Γ →* ℂˣ} {M : WeightedModule χ δ} {Q : WeightedModule χ₁ δ₁}

/-- A map from the cochains over base indices to those on the sets meeting both parts: it commutes
with the differentials, shifts the weights injectively, and at a set sees only the component at
the base part. -/
structure IsDoubleMap (f : Q.Cochain →ₗ[ℂ] M.Cochain) (e : ι₁ ↪o ι) (B : Finset ι)
    (θ : (Γ₁ →* ℂˣ) → Γ →* ℂˣ) : Prop where
  injective : Function.Injective θ
  map_mul : ∀ b, θ (b * δ₁) = θ b * δ
  map_mem : ∀ b, ∀ x ∈ Q.graded univ b,
    f x ∈ M.supported (doubleSets (univ.map e.toEmbedding) B) (θ b)
  comm : ∀ x, (∀ J ∉ cover univ, x J = 0) →
    f (Q.coverDifferential univ x) =
      M.differentialOn (doubleSets (univ.map e.toEmbedding) B) (f x)
  local' : ∀ x J A, J ∩ univ.map e.toEmbedding = A.map e.toEmbedding → x A = 0 → f x J = 0

variable {f : Q.Cochain →ₗ[ℂ] M.Cochain} {e : ι₁ ↪o ι} {B : Finset ι}
  {θ : (Γ₁ →* ℂˣ) → Γ →* ℂˣ}

/-- The sets over a set of base indices. -/
abbrev column (e : ι₁ ↪o ι) (B : Finset ι) (A : Finset ι₁) : Set (Finset ι) :=
  columnSets (univ.map e.toEmbedding) B (A.map e.toEmbedding)

omit [Fintype ι] in
theorem exists_column (J : Finset ι) :
    ∃ A : Finset ι₁, J ∩ univ.map e.toEmbedding = A.map e.toEmbedding :=
  (Finset.subset_map_iff.1 (Finset.inter_subset_right (s₁ := J))).imp fun _ h => h.2

omit [LinearOrder ι] [CommGroup Γ] [Fintype ι] [LinearOrder ι₁] [Fintype ι₁] in
theorem weight_zpow_succ {Δ : Type*} [CommMonoid Δ] (a d : Δ →* ℂˣ) (j : ℤ) :
    a * d ^ (j + 1) = a * d ^ j * d :=
  MonoidHom.ext fun s => by simp [zpow_add_one, mul_assoc]

omit [Fintype ι] in
theorem IsDoubleMap.map_mul_zpow (h : IsDoubleMap f e B θ) (b : Γ₁ →* ℂˣ) (j : ℤ) :
    θ (b * δ₁ ^ j) = θ b * δ ^ j := by
  induction j using Int.induction_on with
  | zero =>
    rw [show b * δ₁ ^ (0 : ℤ) = b from MonoidHom.ext fun s => by simp]
    exact (MonoidHom.ext fun s => by simp)
  | succ k hk => rw [weight_zpow_succ, weight_zpow_succ, h.map_mul, hk]
  | pred k hk =>
    refine mul_right_cancel (b := δ) ?_
    rw [← h.map_mul, ← weight_zpow_succ, ← weight_zpow_succ, sub_add_cancel]
    exact hk

omit [Fintype ι] in
theorem IsDoubleMap.apply_eq_of_eq (h : IsDoubleMap f e B θ) {x y : Q.Cochain} {J : Finset ι}
    {A : Finset ι₁} (hA : J ∩ univ.map e.toEmbedding = A.map e.toEmbedding) (hxy : x A = y A) :
    f x J = f y J := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  exact h.local' _ _ A hA (sub_eq_zero.2 hxy)

/-- **Primitives of any weight in a column give ones of the weights.** -/
theorem IsDoubleMap.exists_column_primitive (h : IsDoubleMap f e B θ) {b : Γ₁ →* ℂˣ}
    {A : Finset ι₁} (hA : A ∈ cover univ) {a : Q.Cochain} (ha : a ∈ Q.supported {A} b)
    {z : M.Cochain} (hz : z ∈ M.supported (column e B A) (θ b * δ))
    {a' : Q.Cochain} (ha' : ∀ A' ∉ ({A} : Set (Finset ι₁)), a' A' = 0) {z' : M.Cochain}
    (hz' : ∀ J ∉ column e B A, z' J = 0) (e₁ : Q.differentialOn {A} a' = a)
    (e₂ : M.projOn (column e B A) (f a') + M.differentialOn (column e B A) z' = z) :
    ∃ a₁ ∈ Q.supported {A} (b * δ₁), ∃ z₁ ∈ M.supported (column e B A) (θ b * δ * δ),
      Q.differentialOn {A} a₁ = a ∧
        M.projOn (column e B A) (f a₁) + M.differentialOn (column e B A) z₁ = z := by
  have hAU : ({A} : Set (Finset ι₁)) ⊆ cover univ := Set.singleton_subset_iff.2 hA
  have hCU : column e B A ⊆ cover univ :=
    (columnSets_subset _).trans doubleSets_subset_cover
  obtain ⟨a₁, ha₁, ha₂⟩ := exists_component hAU ha' (b * δ₁)
  obtain ⟨z₁, hz₁, hz₂⟩ := exists_component hCU hz' (θ b * δ * δ)
  have hfa : M.projOn (column e B A) (f a₁) ∈ M.supported (column e B A) (θ b * δ) :=
    M.projOn_mem_supported (h.map_mul b ▸ h.map_mem _ a₁ (supported_mono hAU ha₁))
  refine ⟨a₁, ha₁, z₁, hz₁, ?_, ?_⟩
  · refine (sub_eq_zero.1 (eq_zero_of_mem_other hAU (c := b)
      (sub_mem ha (Q.differentialOn_mem_supported hAU ha₁)) ?_)).symm
    rw [← e₁, ← map_sub]
    exact differentialOn_mem_other hAU ha₂
  · refine (sub_eq_zero.1 (eq_zero_of_mem_other hCU (c := θ b * δ)
      (sub_mem hz (add_mem hfa (M.differentialOn_mem_supported hCU hz₁))) ?_)).symm
    rw [← e₂, add_sub_add_comm, ← map_sub, ← map_sub, ← map_sub]
    refine add_mem ?_ (differentialOn_mem_other hCU hz₂)
    have hle : ⨆ (u) (_ : u ≠ b * δ₁), Q.supported {A} u ≤
        (⨆ (u) (_ : u ≠ θ b * δ), M.supported (column e B A) u).comap
          (M.projOn (column e B A) ∘ₗ f) :=
      iSup₂_le fun u hu x hx => le_iSup₂ (f := fun v (_ : v ≠ θ b * δ) =>
          M.supported (column e B A) v) (θ u)
        (fun he => hu (h.injective (he.trans (h.map_mul b).symm)))
        (M.projOn_mem_supported (h.map_mem u x (supported_mono hAU hx)))
    exact hle ha₂

/-- The columns in the weights of `c` have exact cone, with primitives of any weight. -/
def HasExactColumns (f : Q.Cochain →ₗ[ℂ] M.Cochain) (e : ι₁ ↪o ι) (B : Finset ι)
    (θ : (Γ₁ →* ℂˣ) → Γ →* ℂˣ) (c : Γ₁ →* ℂˣ) : Prop :=
  ∀ A ∈ cover (univ : Finset ι₁), ∀ j : ℤ, ∀ a ∈ Q.supported {A} (c * δ₁ ^ j),
    ∀ z ∈ M.supported (column e B A) (θ c * δ ^ (j + 1)),
    Q.differentialOn {A} a = 0 →
    M.projOn (column e B A) (f a) = M.differentialOn (column e B A) z →
    ∃ a' : Q.Cochain, (∀ A' ∉ ({A} : Set (Finset ι₁)), a' A' = 0) ∧
      ∃ z' : M.Cochain, (∀ J ∉ column e B A, z' J = 0) ∧ Q.differentialOn {A} a' = a ∧
        M.projOn (column e B A) (f a') + M.differentialOn (column e B A) z' = z

/-- **Exact columns give an exact cone**, by induction on the number of base indices. -/
theorem IsDoubleMap.exists_cone_primitive (h : IsDoubleMap f e B θ) {c : Γ₁ →* ℂˣ}
    (hcol : HasExactColumns f e B θ c) (hQ : Q.differential * Q.differential = 0)
    (hM : M.differential * M.differential = 0) (j : ℤ)
    {x : Q.Cochain} (hx : x ∈ Q.graded univ (c * δ₁ ^ j)) {z : M.Cochain}
    (hz : z ∈ M.supported (doubleSets (univ.map e.toEmbedding) B) (θ c * δ ^ (j + 1)))
    (hx0 : Q.coverDifferential univ x = 0)
    (hxz : f x = M.differentialOn (doubleSets (univ.map e.toEmbedding) B) z) :
    ∃ x' ∈ Q.graded univ (c * δ₁ ^ (j + 1)),
      ∃ z' ∈ M.supported (doubleSets (univ.map e.toEmbedding) B) (θ c * δ ^ (j + 2)),
        Q.coverDifferential univ x' = x ∧
          f x' + M.differentialOn (doubleSets (univ.map e.toEmbedding) B) z' = z := by
  classical
  set I := univ.map e.toEmbedding with hI
  set D := doubleSets I B with hD
  have hδ₁ := weight_zpow_succ c δ₁ j
  have hδ := weight_zpow_succ (θ c) δ j
  have hδ₂ : θ c * δ ^ (j + 2) = θ c * δ ^ j * δ * δ := by
    rw [show j + 2 = j + 1 + 1 by ring, weight_zpow_succ, hδ]
  have hθ : θ (c * δ₁ ^ j) = θ c * δ ^ j := h.map_mul_zpow c j
  suffices H : ∀ k, ∃ x' ∈ Q.graded univ (c * δ₁ ^ (j + 1)),
      ∃ z' ∈ M.supported D (θ c * δ ^ (j + 2)),
        (∀ A ∈ cover univ, A.card < k → (x - Q.coverDifferential univ x') A = 0) ∧
        ∀ J ∈ D, (J ∩ I).card < k → (z - f x' - M.differentialOn D z') J = 0 by
    obtain ⟨x', hx', z', hz', hA, hJ⟩ := H (Fintype.card ι + Fintype.card ι₁ + 1)
    refine ⟨x', hx', z', hz', funext fun A => ?_, funext fun J => ?_⟩
    · by_cases hA' : A ∈ cover univ
      · exact (sub_eq_zero.1 (hA A hA' (by have := Finset.card_le_univ A; omega))).symm
      · rw [hx.1 A hA', coverDifferential_apply, proj_apply_of_notMem hA']
    · by_cases hJ' : J ∈ D
      · have := hJ J hJ' (by have := Finset.card_le_univ (J ∩ I); omega)
        rw [Pi.sub_apply, Pi.sub_apply, sub_sub, sub_eq_zero] at this
        exact this.symm
      · rw [Pi.add_apply, (h.map_mem _ x' hx').1 J hJ', differentialOn_apply_of_notMem M hJ',
          hz.1 J hJ', add_zero]
  intro k
  induction k with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, fun A _ hA => absurd hA (Nat.not_lt_zero _),
      fun J _ hJ => absurd hJ (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨x', hx', z', hz', hk₁, hk₂⟩ := ih
    set r := x - Q.coverDifferential univ x' with hr
    set s := z - f x' - M.differentialOn D z' with hs
    have hfx' : f x' ∈ M.supported D (θ c * δ ^ (j + 1)) := by
      rw [← h.map_mul_zpow]
      exact h.map_mem _ x' hx'
    have hDU : D ⊆ cover univ := doubleSets_subset_cover
    have hrg : r ∈ Q.graded univ (c * δ₁ ^ j) :=
      sub_mem hx (Q.coverDifferential_mem_graded univ (hδ₁ ▸ hx'))
    have hsg : s ∈ M.supported D (θ c * δ ^ (j + 1)) := by
      refine sub_mem (sub_mem hz hfx') (M.differentialOn_mem_supported hDU ?_)
      rwa [hδ, ← hδ₂]
    have hr0 : Q.coverDifferential univ r = 0 := by
      rw [hr, map_sub, hx0, coverDifferential_sq Q hQ hx'.1, sub_self]
    have hrs : f r = M.differentialOn D s := by
      rw [hr, hs, map_sub, map_sub, map_sub, hxz, h.comm x' hx'.1,
        M.differentialOn_differentialOn hM ordConnected_doubleSets hz'.1, sub_zero]
    have hlow₁ : ∀ K : Finset ι₁, K.card < k → r K = 0 := fun K hK => by
      by_cases hK' : K ∈ cover univ
      · exact hk₁ K hK' hK
      · exact hrg.1 K hK'
    have hlow₂ : ∀ K : Finset ι, (K ∩ I).card < k → s K = 0 := fun K hK => by
      by_cases hK' : K ∈ D
      · exact hk₂ K hK' hK
      · exact hsg.1 K hK'
    have step : ∀ A : Finset ι₁, ∃ a ∈ Q.supported {A} (c * δ₁ ^ (j + 1)),
        ∃ w ∈ M.supported (column e B A) (θ c * δ ^ (j + 2)),
          ((A ∉ cover univ ∨ A.card ≠ k) → a = 0 ∧ w = 0) ∧ (A ∈ cover univ → A.card = k →
            Q.differentialOn {A} a = Q.projOn {A} r ∧
            M.projOn (column e B A) (f a) + M.differentialOn (column e B A) w =
              M.projOn (column e B A) s) := by
      intro A
      by_cases hA : A ∈ cover univ ∧ A.card = k
      swap
      · exact ⟨0, zero_mem _, 0, zero_mem _, fun _ => ⟨rfl, rfl⟩,
          fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hA⟩
      obtain ⟨hA, hAk⟩ := hA
      have hrA : Q.projOn {A} r ∈ Q.supported {A} (c * δ₁ ^ j) :=
        Q.projOn_mem_supported (V := cover univ) hrg
      have hsA : M.projOn (column e B A) s ∈ M.supported (column e B A) (θ c * δ ^ (j + 1)) :=
        M.projOn_mem_supported hsg
      have hd : Q.differentialOn {A} (Q.projOn {A} r) = 0 := by
        funext K
        by_cases hK : K ∈ ({A} : Set (Finset ι₁))
        swap
        · exact differentialOn_apply_of_notMem Q hK
        rw [Set.mem_singleton_iff.1 hK, differentialOn_apply_of_mem Q (Set.mem_singleton A),
          differential_congr _ _ _ (y := r) fun L hL => ?_,
          show Q.cochainDifferential r A = 0 by
            have := congrFun hr0 A
            rwa [coverDifferential_apply, proj_apply_of_mem hA] at this]
        · rfl
        rcases eq_or_ne L A with rfl | hne
        · exact proj_apply_of_mem (Set.mem_singleton L)
        · rw [LinearMap.restrictScalars_apply, proj_apply_of_notMem (U := {A}) hne,
            hlow₁ L (by
              rw [← hAk]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hL, hne⟩))]
      have hfz : M.projOn (column e B A) (f (Q.projOn {A} r)) =
          M.differentialOn (column e B A) (M.projOn (column e B A) s) := by
        funext J
        by_cases hJ : J ∈ column e B A
        swap
        · rw [differentialOn_apply_of_notMem M hJ]
          exact proj_apply_of_notMem hJ
        rw [differentialOn_apply_of_mem M hJ, LinearMap.restrictScalars_apply,
          proj_apply_of_mem hJ,
          h.apply_eq_of_eq (x := Q.projOn {A} r) (y := r) hJ.2
            (proj_apply_of_mem (Set.mem_singleton A)), hrs,
          differentialOn_apply_of_mem M hJ.1]
        refine differential_congr _ _ _ fun K hK => ?_
        by_cases hK' : K ∈ column e B A
        · exact (proj_apply_of_mem hK').symm
        rw [LinearMap.restrictScalars_apply, proj_apply_of_notMem hK']
        by_cases hKD : K ∈ D
        swap
        · exact hsg.1 K hKD
        refine hlow₂ K ?_
        rw [← hAk, ← Finset.card_map e.toEmbedding, ← hJ.2]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨Finset.inter_subset_inter_right hK, fun he => hK' ⟨hKD, he.trans hJ.2⟩⟩)
      obtain ⟨a', ha', w', hw', e₁, e₂⟩ := hcol A hA j _ hrA _ hsA hd hfz
      obtain ⟨a, ha, w, hw, e₁', e₂'⟩ := h.exists_column_primitive hA hrA
        (by rwa [hθ, ← hδ]) ha' hw' e₁ e₂
      exact ⟨a, by rwa [hδ₁], w, by rwa [hδ₂, ← hθ],
        fun h => (h.elim (· hA) (· hAk)).elim, fun _ _ => ⟨e₁', e₂'⟩⟩
    choose a ha w hw hzero hmain using step
    let x'' : Q.Cochain := fun A => a A A
    have hx'' : x'' ∈ Q.graded univ (c * δ₁ ^ (j + 1)) :=
      ⟨fun A hA => by simp [x'', (hzero A (Or.inl hA)).1], fun A => (ha A).2 A⟩
    choose base hbase using exists_column (e := e) (ι₁ := ι₁)
    let z'' : M.Cochain := fun J => w (base J) J
    have hwcol : ∀ {J A}, J ∈ column e B A → base J = A := fun {J A} hJ =>
      Finset.map_injective e.toEmbedding ((hbase J).symm.trans hJ.2)
    have hcolD : ∀ A, column e B A ⊆ D := fun A => columnSets_subset _
    have hz'' : z'' ∈ M.supported D (θ c * δ ^ (j + 2)) :=
      ⟨fun J hJ => (hw (base J)).1 J fun h' => hJ (hcolD _ h'), fun J => (hw (base J)).2 J⟩
    refine ⟨x' + x'', add_mem hx' hx'', z' + z'', add_mem hz' hz'', fun A hA hlt => ?_,
      fun J hJ hlt => ?_⟩
    · have hAk : A.card ≤ k := Nat.le_of_lt_succ hlt
      rw [map_add, ← sub_sub, ← hr, Pi.sub_apply, coverDifferential_apply, proj_apply_of_mem hA]
      have hlow : ∀ K ⊆ A, K ≠ A → x'' K = 0 := fun K hK hne => by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hK, hne⟩)
        exact congrFun (hzero K (Or.inr (by omega))).1 K
      rw [differential_congr _ _ _ (y := a A) fun K hK => by
        rcases eq_or_ne K A with rfl | hne
        · rfl
        · rw [hlow K hK hne, (ha A).1 K hne]]
      rcases lt_or_eq_of_le hAk with hlt' | heq
      · rw [(hzero A (Or.inr hlt'.ne)).1, map_zero, hk₁ A hA hlt', Pi.zero_apply, sub_zero]
      · have := congrFun (hmain A hA heq).1 A
        rw [differentialOn_apply_of_mem Q (Set.mem_singleton A), LinearMap.restrictScalars_apply,
          proj_apply_of_mem (Set.mem_singleton A)] at this
        rw [this, sub_self]
    · set A := base J with hA
      have hJc : J ∈ column e B A := ⟨hJ, hbase J⟩
      have hcard : (J ∩ I).card = A.card := by rw [hbase J, Finset.card_map]
      have hA₀ : A ∈ cover univ := by
        refine ⟨Finset.card_pos.1 (hcard ▸ Finset.card_pos.2 ?_), subset_univ _⟩
        obtain ⟨i, hi, hiB⟩ := Finset.not_subset.1 hJ.2.2
        exact ⟨i, Finset.mem_inter.2 ⟨hi, ((Finset.mem_union.1 (hJ.1 hi)).resolve_right hiB)⟩⟩
      have hAk : A.card ≤ k := hcard ▸ Nat.le_of_lt_succ hlt
      rw [map_add, map_add, show z - (f x' + f x'') - (M.differentialOn D z' +
          M.differentialOn D z'') = s - f x'' - M.differentialOn D z'' by rw [hs]; abel,
        Pi.sub_apply, Pi.sub_apply, differentialOn_apply_of_mem M hJ,
        h.apply_eq_of_eq (x := x'') (y := a A) hJc.2 rfl,
        differential_congr _ _ _ (y := w A) fun K hK => ?_]
      · rcases lt_or_eq_of_le hAk with hlt' | heq
        · obtain ⟨ha0, hw0⟩ := hzero A (Or.inr hlt'.ne)
          rw [ha0, hw0, map_zero, map_zero, hlow₂ J (hcard ▸ hlt')]
          simp
        · have := congrFun (hmain A hA₀ heq).2 J
          rw [Pi.add_apply, differentialOn_apply_of_mem M hJc, LinearMap.restrictScalars_apply,
            LinearMap.restrictScalars_apply, proj_apply_of_mem hJc, proj_apply_of_mem hJc] at this
          rw [← this]
          abel
      · by_cases hKA : base K = A
        · show w (base K) K = _
          rw [hKA]
        · have hlt' : (base K).card < k := by
            refine lt_of_lt_of_le ?_ hAk
            rw [← Finset.card_map e.toEmbedding, ← Finset.card_map e.toEmbedding (s := A),
              ← hbase K, ← hbase J]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
              ⟨Finset.inter_subset_inter_right hK, fun he => hKA
                (Finset.map_injective e.toEmbedding ((hbase K).symm.trans (he.trans (hbase J))))⟩)
          show w (base K) K = _
          rw [(hzero _ (Or.inr hlt'.ne)).2, (hw A).1 K fun h' => hKA (hwcol h')]
          rfl

/-- **The homology over the second cover from exact columns.** -/
theorem IsDoubleMap.nonempty_homology_equiv (h : IsDoubleMap f e B θ) {c : Γ₁ →* ℂˣ}
    (hcol : HasExactColumns f e B θ c) (hQ : Q.differential * Q.differential = 0)
    (hM : M.differential * M.differential = 0) (hB : ∀ i, e i ∉ B)
    (hex : ExactOn (fun i => (X i : MvPolynomial ι ℂ)) M.toLocal M.differential
      {J | J ⊆ univ.map e.toEmbedding ∪ B ∧ ¬J ⊆ univ.map e.toEmbedding}) :
    Nonempty (Q.Homology univ c ≃ₗ[ℂ] M.Homology B (θ c * δ)) :=
  nonempty_homology_equiv_of_cone hM
    (Finset.disjoint_left.2 fun a ha => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ha
      exact hB i)
    hex (fun j x hx => h.map_mul_zpow c j ▸ h.map_mem _ x hx) h.comm
    fun j _ hx _ hz h₀ h₁ => h.exists_cone_primitive hcol hQ hM j hx hz h₀ h₁

end Columns

end LocalizedCech.WeightedModule

end
