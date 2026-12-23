/-
Exact triangles in which one number of towers is the sum of the other two.
-/
import Canon.Lemmas.NegativeDefiniteFilling.IndexAdditivity

/-!
# Exact triangles of modules with finitely many towers

In an exact triangle `A → B → C → A` of spaces with locally nilpotent endomorphisms of finite
index, when the index of `B` is the sum of those of `A` and `C`, the third map has finite rank.
For surgery on a knot in a rational homology sphere the indices are the orders of the first
homology groups, so one of the three maps of the surgery triangle kills the towers, and the map
of a negative definite two-handle is non-zero on every tower.

## Main results

* `FloerAnalysis.TriangleRank.finiteDimensional_range`: the third map has finite rank.
-/

open Function Module

noncomputable section

namespace FloerAnalysis.TriangleRank

open IndexAdditivity

variable {K : Type*} [Field K] {A B C : Type*} [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
  {u : Module.End K A} {v : Module.End K B} {w : Module.End K C}

/-- The endomorphism that `v` gives on the range of an intertwining map. -/
def rangeEnd (f : A →ₗ[K] B) (hf : f ∘ₗ u = v ∘ₗ f) : Module.End K (LinearMap.range f) :=
  v.restrict fun _ hb => by
    obtain ⟨a, rfl⟩ := hb
    exact ⟨u a, LinearMap.congr_fun hf a⟩

/-- The map onto the range intertwines. -/
theorem rangeRestrict_comp (f : A →ₗ[K] B) (hf : f ∘ₗ u = v ∘ₗ f) :
    f.rangeRestrict ∘ₗ u = rangeEnd f hf ∘ₗ f.rangeRestrict :=
  LinearMap.ext fun a => Subtype.ext (LinearMap.congr_fun hf a)

/-- On the range of an intertwining map the index is finite. -/
theorem hasFiniteIndex_rangeEnd (hu : HasFiniteIndex u) (hv : HasFiniteIndex v)
    (f : A →ₗ[K] B) (hf : f ∘ₗ u = v ∘ₗ f) : HasFiniteIndex (rangeEnd f hf) := by
  have := hu.2; have := hv.1
  refine ⟨?_, ?_⟩
  · let j : LinearMap.ker (rangeEnd f hf) →ₗ[K] LinearMap.ker v :=
      (LinearMap.range f).subtype.restrict fun x hx => congrArg Subtype.val (LinearMap.mem_ker.1 hx)
    exact FiniteDimensional.of_injective j fun x y h =>
      Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  · let q : (A ⧸ LinearMap.range u) →ₗ[K]
        LinearMap.range f ⧸ LinearMap.range (rangeEnd f hf) :=
      Submodule.mapQ _ _ f.rangeRestrict fun _ ha => by
        obtain ⟨a, rfl⟩ := ha
        exact ⟨f.rangeRestrict a, (LinearMap.congr_fun (rangeRestrict_comp f hf) a).symm⟩
    refine Module.Finite.of_surjective q fun y => ?_
    obtain ⟨⟨_, a, rfl⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨Submodule.Quotient.mk a, rfl⟩

/-- At a vertex the index is the sum of those on the ranges of the two maps there. -/
theorem index_vertex (hu : HasFiniteIndex u) (hv : HasFiniteIndex v) (hw : HasFiniteIndex w)
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) (hf : f ∘ₗ u = v ∘ₗ f) (hg : g ∘ₗ v = w ∘ₗ g)
    (hex : Exact f g) :
    v.index = (rangeEnd f hf).index + (rangeEnd g hg).index :=
  index_eq_add (hasFiniteIndex_rangeEnd hu hv f hf) hv (hasFiniteIndex_rangeEnd hv hw g hg)
    (i := (LinearMap.range f).subtype) (p := g.rangeRestrict) Subtype.val_injective
    g.surjective_rangeRestrict
    (fun b => by
      rw [Subtype.ext_iff]
      change g b = 0 ↔ _
      rw [hex b]
      simp [LinearMap.mem_range])
    rfl (rangeRestrict_comp g hg)

/-- **The third map of the triangle has finite rank.** -/
theorem finiteDimensional_range (hu : HasFiniteIndex u) (hv : HasFiniteIndex v)
    (hw : HasFiniteIndex w) (hnil : ∀ a, ∃ n : ℕ, (u ^ n) a = 0)
    {f : A →ₗ[K] B} {g : B →ₗ[K] C} {h : C →ₗ[K] A}
    (hf : f ∘ₗ u = v ∘ₗ f) (hg : g ∘ₗ v = w ∘ₗ g) (hh : h ∘ₗ w = u ∘ₗ h)
    (hfg : Exact f g) (hgh : Exact g h) (hhf : Exact h f)
    (hsum : v.index = u.index + w.index) : FiniteDimensional K (LinearMap.range h) := by
  have e₁ := index_vertex hu hv hw f g hf hg hfg
  have e₂ := index_vertex hv hw hu g h hg hh hgh
  have e₃ := index_vertex hw hu hv h f hh hf hhf
  refine finiteDimensional_of_index_eq_zero (hasFiniteIndex_rangeEnd hw hu h hh) (fun a => ?_)
    (by omega)
  obtain ⟨n, hn⟩ := hnil a
  refine ⟨n, Subtype.ext ?_⟩
  have key : ∀ n (a : LinearMap.range h),
      ((rangeEnd h hh ^ n) a : A) = (u ^ n) a := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  rw [key, hn, ZeroMemClass.coe_zero]

end FloerAnalysis.TriangleRank

end
