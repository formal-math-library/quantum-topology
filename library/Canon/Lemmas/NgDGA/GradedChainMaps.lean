/-
Elementary isomorphisms of semifree differential graded algebras as graded chain maps.
-/
import Canon.KnotContact.StableTameIsomorphism
import Canon.Lemmas.NgDGA.Tame
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Elementary isomorphisms as graded chain maps

An elementary isomorphism is a graded chain map which sends one generator to a unit times its
partner and a term in the other partners, and every other generator to its partner. That partners
have the same degree and that the term is homogeneous follows, as the map is graded.

* `KnotContact.isElementaryIsomorphism_iff`: **elementary isomorphisms are graded chain maps.**
* `KnotContact.isElementaryAutomorphism_iff`: the same for automorphisms.
-/

namespace KnotContact

open FreeAlgebra NgDGA

variable {R : Type*} [CommRing R] {X Y M : Type*} [AddCommMonoid M] {deg : X → M} {deg' : Y → M}

/-- Over a nontrivial ring a generator is homogeneous of no degree but its own. -/
theorem degree_eq_of_ι_mem_homog [Nontrivial R] {x : X} {k : M} (h : ι R x ∈ homog R deg k) :
    deg x = k := by
  let f : FreeAlgebra R X →ₐ[R] AddMonoidAlgebra R M :=
    FreeAlgebra.lift R fun y => AddMonoidAlgebra.single (deg y) 1
  have hw (w : List X) : f (w.map (ι R)).prod = AddMonoidAlgebra.single (w.map deg).sum 1 := by
    induction w with
    | nil => simp [AddMonoidAlgebra.one_def]
    | cons a w ih => simp [ih, f, AddMonoidAlgebra.single_mul_single]
  have hf : homog R deg k ≤ (LinearMap.range (AddMonoidAlgebra.lsingle k)).comap f.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨w, rfl, rfl⟩; exact ⟨1, (hw w).symm⟩)
  obtain ⟨r, hr⟩ := hf h
  by_contra hne
  have := congrArg (AddMonoidAlgebra.coeff · (deg x)) hr
  simp [f, Ne.symm hne] at this

/-- **Elementary isomorphisms are graded chain maps**: an algebra map is an elementary isomorphism
exactly if it preserves the degree, carries the one differential to the other and, for some matching
of the generators, sends one of them to a unit times its partner and a term in the other partners,
and every other one to its partner. -/
theorem isElementaryIsomorphism_iff [Nontrivial R]
    {D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X} {D' : FreeAlgebra R Y →ₗ[R] FreeAlgebra R Y}
    {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y} :
    IsElementaryIsomorphism deg deg' D D' F ↔
      (∀ k, ∀ p ∈ homog R deg k, F p ∈ homog R deg' k) ∧ (∀ p, F (D p) = D' (F p)) ∧
        ∃ (σ : X ≃ Y) (x : X) (u : Rˣ), ∃ v ∈ Algebra.adjoin R (ι R '' {σ x}ᶜ),
          F (ι R x) = (u : R) • ι R (σ x) + v ∧ ∀ y, y ≠ x → F (ι R y) = ι R (σ y) := by
  classical
  constructor
  · rintro ⟨⟨σ, x, u, v, hσ, hv, hv', hx, hy⟩, hF⟩
    refine ⟨fun k p => map_mem_homog fun y => ?_, hF, σ, x, u, v, hv', hx, hy⟩
    by_cases h : y = x
    · rw [h, hx]
      exact add_mem (Submodule.smul_mem _ _ (hσ x ▸ ι_mem_homog deg' (σ x))) hv
    · exact hy y h ▸ hσ y ▸ ι_mem_homog deg' (σ y)
  · rintro ⟨hd, hF, σ, x, u, v, hv, hx, hy⟩
    have hd (y : X) : F (ι R y) ∈ homog R deg' (deg y) := hd _ _ (ι_mem_homog deg y)
    have hvd : v ∈ homog R deg' (deg x) := by
      let f : FreeAlgebra R Y →ₐ[R] FreeAlgebra R Y :=
        FreeAlgebra.lift R fun y => if y = σ x then 0 else ι R y
      have hfv : f v = v := apply_eq_self_of_mem_adjoin (fun y hy => by simp_all [f]) hv
      have h := map_mem_homog (deg' := deg') (F := f) (fun y => by
        by_cases h : y = σ x
        · simp [f, h]
        · simpa [f, h] using ι_mem_homog deg' y) (hd x)
      simpa [hx, hfv, f] using h
    refine ⟨⟨σ, x, u, v, fun y => degree_eq_of_ι_mem_homog (R := R) ?_, hvd, hv, hx, hy⟩, hF⟩
    by_cases h : y = x
    · have := Submodule.smul_mem _ (↑u⁻¹ : R) (sub_mem (hd x) hvd)
      simpa [h, hx, smul_smul] using this
    · exact hy y h ▸ hd y

/-- **Elementary automorphisms are graded chain maps**: an algebra map is an elementary automorphism
exactly if it preserves the degree, carries the one differential to the other, sends one generator
to a unit times itself and a term in the others, and fixes every other generator. -/
theorem isElementaryAutomorphism_iff
    {D D' : FreeAlgebra R X →ₗ[R] FreeAlgebra R X} {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R X} :
    IsElementaryAutomorphism deg D D' F ↔
      (∀ k, ∀ p ∈ homog R deg k, F p ∈ homog R deg k) ∧ (∀ p, F (D p) = D' (F p)) ∧
        ∃ (x : X) (u : Rˣ), ∃ v ∈ Algebra.adjoin R (ι R '' {x}ᶜ),
          F (ι R x) = (u : R) • ι R x + v ∧ ∀ y, y ≠ x → F (ι R y) = ι R y := by
  classical
  constructor
  · rintro ⟨⟨x, u, v, hv, hv', hx, hy⟩, hF⟩
    refine ⟨fun k p => map_mem_homog fun y => ?_, hF, x, u, v, hv', hx, hy⟩
    by_cases h : y = x
    · rw [h, hx]
      exact add_mem (Submodule.smul_mem _ _ (ι_mem_homog deg x)) hv
    · exact (hy y h).symm ▸ ι_mem_homog deg y
  · rintro ⟨hd, hF, x, u, v, hv, hx, hy⟩
    refine ⟨⟨x, u, v, ?_, hv, hx, hy⟩, hF⟩
    have h := sub_mem (hd _ _ (ι_mem_homog deg x))
      (Submodule.smul_mem _ (u : R) (ι_mem_homog deg x))
    simpa [hx] using h

end KnotContact
