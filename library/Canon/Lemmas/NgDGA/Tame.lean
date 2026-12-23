import Canon.Lemmas.NgDGA.Graded
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Basic

/-!
# Tame automorphisms of free algebras on graded generators

An elementary map changes one generator `x` into `u • x + v`, with `u` a unit and `v` a
homogeneous element in the other generators. Tame maps are the composites of elementary maps and
of degree-preserving permutations of the generators. The main criterion: a map that respects
degrees and is triangular for some ranking of the generators is tame.
-/

namespace NgDGA

variable {R : Type*} [CommRing R] {X : Type*} {deg : X → ℕ}

/-- The subalgebra on the generators of rank less than `r`. -/
noncomputable def below (R : Type*) [CommRing R] (rank : X → ℕ) (r : ℕ) :
    Subalgebra R (FreeAlgebra R X) :=
  Algebra.adjoin R (FreeAlgebra.ι R '' {y | rank y < r})

/-- A generator of smaller rank lies below. -/
theorem ι_mem_below {rank : X → ℕ} {r : ℕ} {x : X} (h : rank x < r) :
    FreeAlgebra.ι R x ∈ below R rank r :=
  Algebra.subset_adjoin ⟨x, h, rfl⟩

/-- The subalgebras below a rank grow with the rank. -/
theorem below_mono {rank : X → ℕ} {r s : ℕ} (h : r ≤ s) : below R rank r ≤ below R rank s :=
  Algebra.adjoin_mono (Set.image_mono fun _ hx => lt_of_lt_of_le hx h)

/-- A map fixing some generators fixes what they generate. -/
theorem apply_eq_self_of_mem_adjoin {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} {s : Set X}
    (hF : ∀ x ∈ s, F (FreeAlgebra.ι R x) = FreeAlgebra.ι R x) {p : FreeAlgebra R X}
    (hp : p ∈ Algebra.adjoin R (FreeAlgebra.ι R '' s)) : F p = p := by
  have : Algebra.adjoin R (FreeAlgebra.ι R '' s) ≤ AlgHom.equalizer F (AlgHom.id R _) :=
    Algebra.adjoin_le (by rintro _ ⟨x, hx, rfl⟩; exact hF x hx)
  exact this hp

/-- An elementary map: it changes one generator by a unit and a term in the other generators. -/
def IsElem (deg : X → ℕ) (F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X) : Prop :=
  ∃ (k : X) (u : Rˣ) (v : FreeAlgebra R X), v ∈ homog R deg (deg k) ∧
    v ∈ Algebra.adjoin R (FreeAlgebra.ι R '' {k}ᶜ) ∧
    F (FreeAlgebra.ι R k) = (u : R) • FreeAlgebra.ι R k + v ∧
    ∀ l, l ≠ k → F (FreeAlgebra.ι R l) = FreeAlgebra.ι R l

/-- A map that permutes the generators, keeping their degrees. -/
def IsPermMap (deg : X → ℕ) (F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X) : Prop :=
  ∃ π : Equiv.Perm X, (∀ x, deg (π x) = deg x) ∧
    ∀ x, F (FreeAlgebra.ι R x) = FreeAlgebra.ι R (π x)

/-- The tame maps: composites of elementary maps and permutations of generators. -/
noncomputable def tame (R : Type*) [CommRing R] (deg : X → ℕ) :
    Submonoid (FreeAlgebra R X →ₐ[R] FreeAlgebra R X) :=
  Submonoid.closure {F | IsElem deg F ∨ IsPermMap deg F}

/-- An elementary map is tame. -/
theorem IsElem.mem_tame {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (h : IsElem deg F) :
    F ∈ tame R deg :=
  Submonoid.subset_closure (Or.inl h)

/-- A permutation of generators is tame. -/
theorem IsPermMap.mem_tame {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (h : IsPermMap deg F) :
    F ∈ tame R deg :=
  Submonoid.subset_closure (Or.inr h)

/-- Tame maps respect degrees on the generators. -/
theorem tame_mem_homog {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (h : F ∈ tame R deg) (x : X) :
    F (FreeAlgebra.ι R x) ∈ homog R deg (deg x) := by
  induction h using Submonoid.closure_induction generalizing x with
  | mem F hF =>
    rcases hF with ⟨k, u, v, hv, -, hk, hl⟩ | ⟨π, hπ, hx⟩
    · by_cases h : x = k
      · subst h
        rw [hk]
        exact add_mem (Submodule.smul_mem _ _ (ι_mem_homog deg x)) hv
      · rw [hl x h]
        exact ι_mem_homog deg x
    · rw [hx x, ← hπ x]
      exact ι_mem_homog deg (π x)
  | one => exact ι_mem_homog deg x
  | mul F G _ _ ihF ihG => exact map_mem_homog ihF (ihG x)

/-- A tame map has a tame inverse. -/
theorem exists_tame_inverse {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} (h : F ∈ tame R deg) :
    ∃ G ∈ tame R deg, F * G = 1 ∧ G * F = 1 := by
  classical
  induction h using Submonoid.closure_induction with
  | mem F hF =>
    rcases hF with ⟨k, u, v, hv, hv', hk, hl⟩ | ⟨π, hπ, hx⟩
    · let G : FreeAlgebra R X →ₐ[R] FreeAlgebra R X :=
        FreeAlgebra.lift R fun l => if l = k then
          ((u⁻¹ : Rˣ) : R) • FreeAlgebra.ι R k + -(((u⁻¹ : Rˣ) : R) • v) else FreeAlgebra.ι R l
      have hGl : ∀ l, l ≠ k → G (FreeAlgebra.ι R l) = FreeAlgebra.ι R l := fun l hlk => by
        simp [G, hlk]
      refine ⟨G, IsElem.mem_tame ⟨k, u⁻¹, -(((u⁻¹ : Rˣ) : R) • v),
        neg_mem (Submodule.smul_mem _ _ hv), neg_mem (Subalgebra.smul_mem _ hv' _),
        by simp [G], hGl⟩, ?_, ?_⟩
      · ext l
        by_cases h : l = k
        · subst h
          simp [G, hk, apply_eq_self_of_mem_adjoin hl hv', smul_add, smul_smul]
        · simp [hGl l h, hl l h]
      · ext l
        by_cases h : l = k
        · subst h
          simp [hk, apply_eq_self_of_mem_adjoin hGl hv']
          simp [G, smul_add, smul_smul]
        · simp [hGl l h, hl l h]
    · refine ⟨FreeAlgebra.lift R fun l => FreeAlgebra.ι R (π.symm l),
        IsPermMap.mem_tame ⟨π.symm, fun x => by rw [← hπ (π.symm x), π.apply_symm_apply],
          fun x => by simp⟩, ?_, ?_⟩ <;>
        ext l <;> simp [hx]
  | one => exact ⟨1, one_mem _, by simp, by simp⟩
  | mul F F' _ _ ihF ihF' =>
    obtain ⟨G, hG, a, a'⟩ := ihF
    obtain ⟨G', hG', b, b'⟩ := ihF'
    refine ⟨G' * G, mul_mem hG' hG, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc F', b, one_mul, a]
    · rw [mul_assoc, ← mul_assoc G, a', one_mul, b']

/-- A map that respects degrees and is triangular for a ranking of the generators is tame. -/
theorem mem_tame_of_triangular [Finite X] {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X}
    (rank : X → ℕ) (hdeg : ∀ x, F (FreeAlgebra.ι R x) ∈ homog R deg (deg x))
    (hF : ∀ x, ∃ u : Rˣ,
      F (FreeAlgebra.ι R x) - (u : R) • FreeAlgebra.ι R x ∈ below R rank (rank x)) :
    F ∈ tame R deg := by
  classical
  have : Fintype X := Fintype.ofFinite X
  suffices ∀ (s : Finset X) (T : FreeAlgebra R X →ₐ[R] FreeAlgebra R X),
      (∀ x, x ∉ s → T (FreeAlgebra.ι R x) = FreeAlgebra.ι R x) →
      (∀ x ∈ s, T (FreeAlgebra.ι R x) = F (FreeAlgebra.ι R x)) → T ∈ tame R deg from
    this Finset.univ F (fun x hx => absurd (Finset.mem_univ x) hx) fun _ _ => rfl
  intro s
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro T hout hin
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have : T = 1 := by
        ext x
        simpa using hout x (Finset.notMem_empty x)
      rw [this]
      exact one_mem _
    · obtain ⟨g, hg, hmax⟩ := s.exists_max_image rank hne
      obtain ⟨u, hu⟩ := hF g
      let v := F (FreeAlgebra.ι R g) - (u : R) • FreeAlgebra.ι R g
      have hv : v ∈ Algebra.adjoin R (FreeAlgebra.ι R '' {g}ᶜ) :=
        Algebra.adjoin_mono (Set.image_mono fun y hy => by
          rintro rfl
          exact lt_irrefl _ (Set.mem_ofPred.1 hy)) hu
      let E : FreeAlgebra R X →ₐ[R] FreeAlgebra R X :=
        FreeAlgebra.lift R fun l => if l = g then (u : R) • FreeAlgebra.ι R g + v
          else FreeAlgebra.ι R l
      have hE : ∀ l, l ≠ g → E (FreeAlgebra.ι R l) = FreeAlgebra.ι R l := fun l hl => by
        simp [E, hl]
      have hEg : IsElem deg E := ⟨g, u, v,
        sub_mem (hdeg g) (Submodule.smul_mem _ _ (ι_mem_homog deg g)), hv, by simp [E], hE⟩
      let T' : FreeAlgebra R X →ₐ[R] FreeAlgebra R X :=
        FreeAlgebra.lift R fun l => if l = g then FreeAlgebra.ι R l
          else T (FreeAlgebra.ι R l)
      have hT' : T' ∈ tame R deg := by
        refine ih (s.erase g) (Finset.erase_ssubset hg) T' (fun x hx => ?_) (fun x hx => ?_)
        · by_cases h : x = g
          · simp [T', h]
          · have : x ∉ s := fun h' => hx (Finset.mem_erase.2 ⟨h, h'⟩)
            simp [T', h, hout x this]
        · simp [T', (Finset.mem_erase.1 hx).1, hin x (Finset.mem_erase.1 hx).2]
      have hTE : T = E * T' := by
        ext x
        simp only [Function.comp_apply, AlgHom.mul_apply]
        by_cases h : x = g
        · subst h
          simp [T', E, hin x hg, v]
        · have hx : E (T (FreeAlgebra.ι R x)) = T (FreeAlgebra.ι R x) := by
            by_cases hs : x ∈ s
            · rw [hin x hs]
              obtain ⟨u', hu'⟩ := hF x
              have hv' : F (FreeAlgebra.ι R x) - (u' : R) • FreeAlgebra.ι R x ∈
                  Algebra.adjoin R (FreeAlgebra.ι R '' {g}ᶜ) :=
                Algebra.adjoin_mono (Set.image_mono fun y hy => by
                  rintro rfl
                  exact absurd (lt_of_lt_of_le (Set.mem_ofPred.1 hy) (hmax x hs)) (lt_irrefl _))
                  hu'
              have := apply_eq_self_of_mem_adjoin hE hv'
              rwa [map_sub, map_smul, hE x h, sub_left_inj] at this
            · rw [hout x hs, hE x h]
          simp [T', h, hx]
      rw [hTE]
      exact mul_mem hEg.mem_tame hT'

end NgDGA
