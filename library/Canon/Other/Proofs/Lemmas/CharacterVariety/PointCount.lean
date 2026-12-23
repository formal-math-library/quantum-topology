import Canon.Other.Proofs.Lemmas.CharacterVariety.ReducedCoordinateRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.SetTheory.Cardinal.ENat

/-!
# The character ring counts the characters and the nilradical

For a finitely generated group the values at the characters form an algebra of functions that
separates them, so their dimension is the number of characters, finite or not. Hence the
dimension of the character ring is that number plus the dimension of the nilradical.
-/

noncomputable section

open Matrix Module
open scoped MatrixGroups

/-- An algebra of functions with values in a field that separates the points takes every value on
a finite set of points. -/
lemma Subalgebra.exists_eqOn_of_separates {K X : Type*} [Field K] (B : Subalgebra K (X → K))
    (hB : ∀ x y, x ≠ y → ∃ f ∈ B, f x ≠ f y) (s : Finset X) (v : X → K) :
    ∃ f ∈ B, Set.EqOn f v s := by
  classical
  have hδ : ∀ x, ∃ f ∈ B, f x = 1 ∧ ∀ y ∈ s, y ≠ x → f y = 0 := fun x => by
    have hxy : ∀ y, ∃ f ∈ B, f x = 1 ∧ (y ≠ x → f y = 0) := fun y => by
      by_cases h : y = x
      · exact ⟨1, B.one_mem, rfl, fun h' => absurd h h'⟩
      obtain ⟨f, hf, hne⟩ := hB x y (Ne.symm h)
      refine ⟨(f x - f y)⁻¹ • (f - algebraMap K (X → K) (f y)),
        B.smul_mem (B.sub_mem hf (B.algebraMap_mem _)) _, ?_, fun _ => ?_⟩
      · simpa using inv_mul_cancel₀ (sub_ne_zero.2 hne)
      · simp
    choose f hf h1 h0 using hxy
    refine ⟨∏ y ∈ s, f y, B.prod_mem fun y _ => hf y, ?_, fun y hy hne => ?_⟩
    · simp [Finset.prod_apply, h1]
    · rw [Finset.prod_apply]
      exact Finset.prod_eq_zero hy (h0 y hne)
  choose δ hδ h1 h0 using hδ
  refine ⟨∑ x ∈ s, v x • δ x, B.sum_mem fun x _ => B.smul_mem (hδ x) _, fun y hy => ?_⟩
  rw [Finset.sum_apply, Finset.sum_eq_single y (fun x _ hne => by simp [h0 x y hy hne.symm])
    (fun h => absurd hy h)]
  simp [h1]

/-- An algebra of functions with values in a field that separates the points has as many
dimensions as there are points, counted in `ℕ∞`. -/
lemma Subalgebra.toENat_rank_eq_of_separates {K X : Type*} [Field K] (B : Subalgebra K (X → K))
    (hB : ∀ x y, x ≠ y → ∃ f ∈ B, f x ≠ f y) :
    Cardinal.toENat (Module.rank K B) = Cardinal.toENat (Cardinal.mk X) := by
  classical
  by_cases hX : Finite X
  · have := Fintype.ofFinite X
    have htop : B = ⊤ := eq_top_iff.2 fun v _ => by
      obtain ⟨f, hf, hfv⟩ := B.exists_eqOn_of_separates hB Finset.univ v
      rwa [show v = f from funext fun x => (hfv (by simp)).symm]
    subst htop
    rw [Subalgebra.rank_top, rank_fun', Cardinal.mk_fintype]
    simp
  · have : Infinite X := not_finite_iff_infinite.1 hX
    rw [Cardinal.toENat_eq_top.2 (Cardinal.aleph0_le_mk X), Cardinal.toENat_eq_top,
      Cardinal.aleph0_le]
    intro n
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq X n
    let r : B →ₗ[K] (s → K) :=
      (LinearMap.funLeft K K ((↑) : s → X)).comp B.val.toLinearMap
    have hr : Function.Surjective r := fun v => by
      obtain ⟨f, hf, hfv⟩ := B.exists_eqOn_of_separates hB s
        fun x => if h : x ∈ s then v ⟨x, h⟩ else 0
      exact ⟨⟨f, hf⟩, funext fun x => by simpa [r] using hfv x.2⟩
    simpa [hs] using LinearMap.lift_rank_le_of_surjective r hr

namespace Canon.CharacterVariety

variable {G : Type*} [Group G]

/-- For a finitely generated group an invariant function vanishes at all characters exactly when
it is nilpotent. -/
theorem ker_characterValues [Group.FG G] :
    RingHom.ker (characterValues : characterRing G →ₐ[ℂ] _) = nilradical (characterRing G) := by
  refine le_antisymm (fun f hf => ?_) (fun f hf => ?_)
  · have h0 : ∀ ρ : G →* SL(2, ℂ), evalRepresentation ρ (f : representationRing G) = 0 := by
      intro ρ
      refine Eq.trans (evalRepresentation_eq_of_character_eq (fun g => ?_) f.2)
        (congrFun hf ⟨character ρ, Set.mem_range_self ρ⟩)
      exact (congrFun (Set.mem_range_self (f := character (R := ℂ)) ρ).choose_spec g).symm
    obtain ⟨n, hn⟩ := isNilpotent_of_forall_evalRepresentation_eq_zero h0
    exact mem_nilradical.2 ⟨n, Subtype.ext hn⟩
  · exact ((mem_nilradical.1 hf).map characterValues).eq_zero

/-- The trace functions separate the characters. -/
theorem exists_mem_coordinateRing_ne (χ χ' : characterVariety G) (h : χ ≠ χ') :
    ∃ f ∈ coordinateRing G, f χ ≠ f χ' := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 fun hh => h (Subtype.ext hh)
  exact ⟨traceFunction G g, Algebra.subset_adjoin (Set.mem_range_self g), hg⟩

/-- The dimension of the character ring is the number of characters plus the dimension of the
nilradical, in `ℕ∞`. -/
theorem toENat_rank_characterRing [Group.FG G] :
    Cardinal.toENat (Module.rank ℂ (characterRing G)) =
      Cardinal.toENat (Cardinal.mk (characterVariety G)) +
        Cardinal.toENat (Module.rank ℂ (nilradical (characterRing G))) := by
  let f := (characterValues : characterRing G →ₐ[ℂ] _).toLinearMap
  have hr : Module.rank ℂ f.range = Module.rank ℂ (coordinateRing G) := by
    refine LinearEquiv.rank_eq (LinearEquiv.ofEq _ (coordinateRing G).toSubmodule ?_)
    rw [← range_characterValues]
    ext; simp [f]
  have hk : Module.rank ℂ f.ker = Module.rank ℂ (nilradical (characterRing G)) := by
    refine LinearEquiv.rank_eq
      ((LinearEquiv.ofEq _ ((nilradical (characterRing G)).restrictScalars ℂ) ?_).trans
        (Submodule.restrictScalarsEquiv ℂ _ _ _ |>.restrictScalars ℂ))
    ext x
    simp [f, ← ker_characterValues]
  rw [← Subalgebra.toENat_rank_eq_of_separates _ (exists_mem_coordinateRing_ne (G := G)),
    ← hr, ← hk, ← map_add, f.rank_range_add_rank_ker]

end Canon.CharacterVariety
