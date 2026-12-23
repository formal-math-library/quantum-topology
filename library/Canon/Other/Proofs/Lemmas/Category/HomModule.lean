import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Endomorphism rings with a split family of idempotents

Let `p i : End (c i)` be idempotents in a linear category over a field, with scalar corner rings
and no maps between different corners, such that `𝟙 X` is a combination of maps through them.
Then `End X` is a semisimple ring and its simple modules are the non-zero modules of morphisms
`c i ⟶ X` fixed by precomposition with `p i`.
-/

namespace CategoryTheory

open Linear Preadditive

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]

/-- The morphisms to `X` fixed by precomposition with `p`, as a module over `End X`. -/
def fixedHom {c : C} (p : c ⟶ c) (X : C) : Submodule (End X) (c ⟶ X) where
  carrier := {w | p ≫ w = w}
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := by simp
  smul_mem' a w hw := by
    show p ≫ (w ≫ a) = w ≫ a
    rw [← Category.assoc, hw]

theorem mem_fixedHom {c X : C} {p : c ⟶ c} {w : c ⟶ X} : w ∈ fixedHom p X ↔ p ≫ w = w :=
  Iff.rfl

/-- A family of idempotents with scalar corners, orthogonal to each other, through which the
identity of `X` factors linearly. -/
structure IsSplitFamily (k : Type*) [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {ι : Type*} (c : ι → C) (p : ∀ i, c i ⟶ c i) (X : C) : Prop where
  idem : ∀ i, p i ≫ p i = p i
  orth : ∀ i j, i ≠ j → ∀ f : c i ⟶ c j, p i ≫ f ≫ p j = 0
  scalar : ∀ i, ∀ f : c i ⟶ c i, ∃ a : k, p i ≫ f ≫ p i = a • p i
  complete : 𝟙 X ∈ Submodule.span k
    {x : X ⟶ X | ∃ i, ∃ (v : X ⟶ c i) (u : c i ⟶ X), x = v ≫ p i ≫ u}

namespace IsSplitFamily

variable {ι : Type*} {c : ι → C} {p : ∀ i, c i ⟶ c i} {X : C}

/-- A non-zero fixed morphism composes to a non-zero multiple of its idempotent. -/
theorem exists_comp_eq_smul (h : IsSplitFamily k c p X) (i : ι) {w : c i ⟶ X}
    (hw : w ∈ fixedHom (p i) X) (h0 : w ≠ 0) :
    ∃ (v : X ⟶ c i) (a : k), a ≠ 0 ∧ w ≫ v ≫ p i = a • p i := by
  by_contra hv
  push Not at hv
  have hv' : ∀ v : X ⟶ c i, w ≫ v ≫ p i = 0 := by
    intro v
    obtain ⟨a, ha⟩ := h.scalar i (w ≫ v)
    rw [← Category.assoc, ← Category.assoc, mem_fixedHom.mp hw, Category.assoc] at ha
    by_contra hne
    exact hv v a (fun e => hne (by rw [ha, e, zero_smul])) ha
  refine h0 ?_
  suffices ∀ x ∈ Submodule.span k
      {x : X ⟶ X | ∃ i, ∃ (v : X ⟶ c i) (u : c i ⟶ X), x = v ≫ p i ≫ u}, w ≫ x = 0 by
    simpa using this _ h.complete
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, v, u, rfl⟩ := hx
    rcases eq_or_ne i j with rfl | hij
    · simpa using congr($(hv' v) ≫ u)
    · have := congr($(h.orth i j hij (w ≫ v)) ≫ u)
      simpa [← Category.assoc, mem_fixedHom.mp hw] using this
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

/-- A non-zero fixed morphism can be carried to any other one by an endomorphism of `X`. -/
theorem exists_comp_eq (h : IsSplitFamily k c p X) (i : ι) {w w' : c i ⟶ X}
    (hw : w ∈ fixedHom (p i) X) (hw' : w' ∈ fixedHom (p i) X) (h0 : w ≠ 0) :
    ∃ a : X ⟶ X, w ≫ a = w' := by
  obtain ⟨v, a, ha0, hwv⟩ := h.exists_comp_eq_smul i hw h0
  refine ⟨a⁻¹ • (v ≫ p i ≫ w'), ?_⟩
  rw [Linear.comp_smul, ← Category.assoc v, ← Category.assoc, hwv, Linear.smul_comp,
    mem_fixedHom.mp hw', smul_smul, inv_mul_cancel₀ ha0, one_smul]

/-- A non-zero module of fixed morphisms is simple. -/
theorem isSimpleModule (h : IsSplitFamily k c p X) (i : ι) (hne : fixedHom (p i) X ≠ ⊥) :
    IsSimpleModule (End X) (fixedHom (p i) X) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨hne, fun S hS => ?_⟩
  rw [Submodule.eq_bot_iff]
  intro w hw
  by_contra h0
  refine hS.not_ge fun w' hw' => ?_
  obtain ⟨a, rfl⟩ := h.exists_comp_eq i (hS.le hw) hw' h0
  exact S.smul_mem a hw

/-- Each of the modules of fixed morphisms is semisimple. -/
theorem isSemisimpleModule (h : IsSplitFamily k c p X) (i : ι) :
    IsSemisimpleModule (End X) (fixedHom (p i) X) := by
  rcases eq_or_ne (fixedHom (p i) X) ⊥ with hb | hb
  · rw [hb]
    exact (isSemisimpleModule_iff _ _).mpr Subsingleton.instComplementedLattice
  · have := h.isSimpleModule i hb
    infer_instance

/-- The modules attached to different idempotents are isomorphic only when both are zero. -/
theorem eq_of_linearEquiv (h : IsSplitFamily k c p X) {i j : ι}
    (hne : fixedHom (p i) X ≠ ⊥) (φ : fixedHom (p i) X ≃ₗ[End X] fixedHom (p j) X) : i = j := by
  obtain ⟨w, hw, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  by_contra hij
  obtain ⟨v, a, ha0, hwv⟩ := h.exists_comp_eq_smul i hw h0
  let b : End X := a⁻¹ • (v ≫ p i ≫ w)
  have hb : b • (⟨w, hw⟩ : fixedHom (p i) X) = ⟨w, hw⟩ := by
    refine Subtype.ext ?_
    show w ≫ b = w
    rw [Linear.comp_smul, ← Category.assoc v, ← Category.assoc, hwv, Linear.smul_comp,
      mem_fixedHom.mp hw, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  obtain ⟨w', hw', hφe⟩ : ∃ w', w' ∈ fixedHom (p j) X ∧ (φ ⟨w, hw⟩ : c j ⟶ X) = w' :=
    ⟨_, (φ ⟨w, hw⟩).2, rfl⟩
  have hφ : φ ⟨w, hw⟩ = 0 := by
    rw [← hb, map_smul]
    refine Subtype.ext ?_
    show (φ ⟨w, hw⟩ : c j ⟶ X) ≫ (a⁻¹ • (v ≫ p i ≫ w)) = 0
    have ho := h.orth j i (Ne.symm hij) (w' ≫ v)
    rw [← Category.assoc, ← Category.assoc, mem_fixedHom.mp hw'] at ho
    rw [hφe, Linear.comp_smul, ← Category.assoc v, ← Category.assoc, ← Category.assoc, ho,
      Limits.zero_comp, smul_zero]
  exact h0 (by simpa using congrArg Subtype.val (φ.map_eq_zero_iff.mp hφ))

/-- Postcomposition of a fixed morphism with a given `v : X ⟶ c i`, as a linear map. -/
def compLeft (p : ∀ i, c i ⟶ c i) {i : ι} (v : X ⟶ c i) : fixedHom (p i) X →ₗ[End X] End X where
  toFun w := v ≫ (w : c i ⟶ X)
  map_add' _ _ := comp_add ..
  map_smul' a w := (Category.assoc v (w : c i ⟶ X) a).symm

/-- The ranges of the maps `compLeft` exhaust `End X`. -/
theorem iSup_range_compLeft (h : IsSplitFamily k c p X) :
    ⨆ x : Σ i, X ⟶ c i, LinearMap.range (compLeft p x.2) = ⊤ := by
  set S := ⨆ x : Σ i, X ⟶ c i, LinearMap.range (compLeft p x.2)
  suffices (1 : End X) ∈ S by
    refine eq_top_iff.mpr fun a _ => ?_
    simpa using S.smul_mem a this
  suffices ∀ x ∈ Submodule.span k
      {x : X ⟶ X | ∃ i, ∃ (v : X ⟶ c i) (u : c i ⟶ X), x = v ≫ p i ≫ u}, (x : End X) ∈ S from
    this _ h.complete
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, v, u, rfl⟩ := hx
    refine Submodule.mem_iSup_of_mem ⟨i, v⟩ ⟨⟨p i ≫ u, ?_⟩, rfl⟩
    rw [mem_fixedHom, ← Category.assoc, h.idem]
  | zero => exact S.zero_mem
  | add x y _ _ hx hy => exact S.add_mem hx hy
  | smul r x _ hx =>
    have : (r • x : X ⟶ X) = x ≫ (r • 𝟙 X) := by simp
    rw [this]
    exact S.smul_mem (r • 𝟙 X : End X) hx

/-- The endomorphism ring of `X` is semisimple. -/
theorem isSemisimpleRing (h : IsSplitFamily k c p X) : IsSemisimpleRing (End X) := by
  refine isSemisimpleModule_of_isSemisimpleModule_submodule'
    (p := fun x : Σ i, X ⟶ c i => LinearMap.range (compLeft p x.2)) (fun x => ?_)
    h.iSup_range_compLeft
  have := h.isSemisimpleModule x.1
  exact IsSemisimpleModule.range _

/-- Every simple `End X`-module is isomorphic to one of the modules of fixed morphisms. -/
theorem exists_linearEquiv (h : IsSplitFamily k c p X) (M : Type*) [AddCommGroup M]
    [Module (End X) M] [IsSimpleModule (End X) M] :
    ∃ i, fixedHom (p i) X ≠ ⊥ ∧ Nonempty (fixedHom (p i) X ≃ₗ[End X] M) := by
  have := IsSimpleModule.nontrivial (End X) M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let ψ : End X →ₗ[End X] M := LinearMap.toSpanSingleton (End X) M m
  by_cases hall : ∀ (i : ι) (v : X ⟶ c i), ψ.comp (compLeft p v) = 0
  · refine absurd ?_ hm
    have hle : (⊤ : Submodule (End X) (End X)) ≤ LinearMap.ker ψ := by
      rw [← h.iSup_range_compLeft]
      refine iSup_le fun x => ?_
      rw [LinearMap.range_le_ker_iff]
      exact hall x.1 x.2
    have h1 := LinearMap.mem_ker.mp (hle (Submodule.mem_top (x := (1 : End X))))
    rwa [LinearMap.toSpanSingleton_apply_one] at h1
  · push Not at hall
    obtain ⟨i, v, hv⟩ := hall
    have hne : fixedHom (p i) X ≠ ⊥ := fun hb => hv <| LinearMap.ext fun w => by
      have hw : (w : c i ⟶ X) = 0 := by
        have := w.2
        simpa [hb] using this
      rw [show w = 0 from Subtype.ext hw, map_zero, map_zero]
    have := h.isSimpleModule i hne
    exact ⟨i, hne, ⟨LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hv)⟩⟩

end IsSplitFamily

end CategoryTheory
