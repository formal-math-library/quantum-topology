/-
Families of subspaces of a vector space.
-/
import Canon.Lemmas.FurtherNotions.ChernClass.Sum
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Families of subspaces

The vectors of a family of subspaces of a complex vector space, parametrised by a space.  Over a
compact space every complex vector bundle is of this kind.  The coordinates of the vector space are
coordinates on the family, so the Chern classes of a sum of two families are the products.

## Main definitions

* `FurtherNotions.ChernClass.SubspaceFamily E`: the vectors of the subspaces `E b`.

## Main results

* `FurtherNotions.ChernClass.SubspaceFamily.isChernClasses_prod`.
-/

open AlgebraicTopology

noncomputable section

namespace FurtherNotions.ChernClass

variable {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The vectors of the **family of subspaces** `E b`: the pairs of a point `b` and a vector of
`E b`. -/
def SubspaceFamily (E : B → Submodule ℂ F) : Type :=
  {x : B × F // x.2 ∈ E x.1}

namespace SubspaceFamily

variable (E : B → Submodule ℂ F)

instance : TopologicalSpace (SubspaceFamily E) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance : MulAction ℂ (SubspaceFamily E) where
  smul a x := ⟨(x.1.1, a • x.1.2), (E x.1.1).smul_mem a x.2⟩
  one_smul x := Subtype.ext (Prod.ext rfl (one_smul ℂ x.1.2))
  mul_smul a b x := Subtype.ext (Prod.ext rfl (mul_smul a b x.1.2))

/-- The projection of a family of subspaces. -/
def proj : C(SubspaceFamily E, B) :=
  ⟨fun x => x.1.1, continuous_subtype_val.fst⟩

variable {E}

/-- The vector of a point of a family of subspaces. -/
def vector : C(SubspaceFamily E, F) :=
  ⟨fun x => x.1.2, continuous_subtype_val.snd⟩

instance : ContinuousSMul ℂ (SubspaceFamily E) :=
  ⟨(((proj E).continuous.comp continuous_snd).prodMk
    (continuous_fst.smul (vector.continuous.comp continuous_snd))).subtype_mk _⟩

variable (E) in
/-- The zero vectors. -/
def zero : C(B, SubspaceFamily E) :=
  ⟨fun b => ⟨(b, 0), (E b).zero_mem⟩, by fun_prop⟩

/-- A vector is zero when the number zero fixes it. -/
theorem zero_smul_eq_iff {x : SubspaceFamily E} : (0 : ℂ) • x = x ↔ vector x = 0 :=
  ⟨fun h => (congrArg vector h).symm.trans (zero_smul ℂ (vector x)), fun h =>
    Subtype.ext (Prod.ext rfl ((zero_smul ℂ (vector x)).trans h.symm))⟩

/-- The vectors other than zero are an open set. -/
theorem isOpen_nonzero : IsOpen {x : SubspaceFamily E | (0 : ℂ) • x ≠ x} := by
  simpa only [ne_eq, zero_smul_eq_iff] using isOpen_ne_fun vector.continuous continuous_const

/-- **A family of lines** with local sections, on which a linear function has the value one, is a
line bundle. -/
theorem isComplexOrbibundle_line [T2Space B] (h : ∀ b, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ (f : F →L[ℂ] ℂ) (s : C(U, F)), ∀ u, f (s u) = 1 ∧ E u = Submodule.span ℂ {s u}) :
    IsComplexOrbibundle (proj E) 1 := by
  refine .of_trivialisations (E := fun b => E b) (fun b x => ⟨(b, x), x.2⟩) fun b => ?_
  obtain ⟨U, hU, hb, f, s, hs⟩ := h b
  have hsE (u : U) (a : ℂ) : a • s u ∈ E u :=
    (hs u).2 ▸ Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)
  have h0 (u : U) : s u ≠ 0 := fun h => one_ne_zero (((hs u).1.symm.trans (congrArg f h)).trans
    (map_zero f))
  have hx (x : SubspaceFamily E) (hx : proj E x ∈ U) :
      f (vector x) • s ⟨proj E x, hx⟩ = vector x := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((hs ⟨proj E x, hx⟩).2.le x.2)
    rw [show vector x = a • s ⟨proj E x, hx⟩ from ha.symm, map_smul, (hs _).1, smul_eq_mul, mul_one]
  have hf (q : U × (Fin 1 → ℂ)) : (fun _ => f (q.2 0 • s q.1)) = q.2 := funext fun i => by
    rw [map_smul, (hs q.1).1, smul_eq_mul, mul_one, Subsingleton.elim i 0]
  refine ⟨U, hU, hb, ⟨fun q => ⟨(q.1, q.2 0 • s q.1), hsE q.1 _⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk (by fun_prop)).subtype_mk _⟩,
    fun O hO => ?_, Set.Subset.antisymm ?_ fun x h => ?_, fun _ _ => rfl,
    fun a u y => Subtype.ext (Prod.ext rfl (mul_smul a (y 0) (s u))), fun q q' h => ?_,
    fun u => ⟨(LinearEquiv.funUnique (Fin 1) ℂ ℂ).trans ((LinearEquiv.toSpanNonzeroSingleton ℂ F
      (s u) (h0 u)).trans (.ofEq _ _ (hs u).2.symm)), fun _ => rfl⟩⟩
  · have hc : Continuous fun x : proj E ⁻¹' U =>
        ((⟨proj E x.1, x.2⟩ : U), fun _ : Fin 1 => f (vector x.1)) := by fun_prop
    convert (hU.preimage (proj E).continuous).isOpenMap_subtype_val _ (hO.preimage hc)
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨⟨_, q.1.2⟩, ?_, rfl⟩
      change (q.1, fun _ => f (q.2 0 • s q.1)) ∈ O
      rwa [hf]
    · rintro ⟨x, hxO, rfl⟩
      exact ⟨_, hxO, Subtype.ext (Prod.ext rfl (hx x.1 x.2))⟩
  · rintro _ ⟨q, rfl⟩
    exact q.1.2
  · exact ⟨(⟨proj E x, h⟩, fun _ => f (vector x)), Subtype.ext (Prod.ext rfl (hx x h))⟩
  · refine Prod.ext (Subtype.ext (congrArg (proj E) h)) ?_
    rw [← hf q, ← hf q']
    exact congrArg (fun x _ => f (vector x)) h

variable [FiniteDimensional ℂ F]

/-- The coordinates of the vectors. -/
def coordinate (i : Fin (Module.finrank ℂ F)) : C(SubspaceFamily E, ℂ) :=
  (⟨_, ((Module.finBasis ℂ F).coord i).continuous_of_finiteDimensional⟩ : C(F, ℂ)).comp vector

/-- The coordinates are linear. -/
theorem coordinate_smul (i) (a : ℂ) (x : SubspaceFamily E) :
    coordinate i (a • x) = a * coordinate i x :=
  map_smul ((Module.finBasis ℂ F).coord i) a (vector x)

/-- The coordinates determine the zero vectors. -/
theorem zero_smul_eq_of_coordinate (x : SubspaceFamily E) (h : ∀ i, coordinate i x = 0) :
    (0 : ℂ) • x = x :=
  zero_smul_eq_iff.2 ((Module.finBasis ℂ F).forall_coord_eq_zero_iff.1 h)

/-- **Additivity**: the Chern classes of a sum of two families of subspaces are the products. -/
theorem isChernClasses_prod {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℂ F']
    [FiniteDimensional ℂ F'] {E' : B → Submodule ℂ F'} {r s : ℕ} {c d : ℕ → ComplexCohomology B}
    (hc : IsChernClasses (proj E) r c) (hd : IsChernClasses (proj E') s d) :
    IsChernClasses (proj fun b => (E b).prod (E' b)) (r + s)
      fun k => ∑ i ∈ Finset.range (k + 1), c i * d (k - i) := by
  let S := SubspaceFamily fun b => (E b).prod (E' b)
  have hS : Continuous fun x : S => x.1 := continuous_subtype_val
  let φ : C(S, SubspaceFamily E) :=
    ⟨fun x => ⟨(x.1.1, x.1.2.1), x.2.1⟩, (hS.fst.prodMk hS.snd.fst).subtype_mk _⟩
  let ψ : C(S, SubspaceFamily E') :=
    ⟨fun x => ⟨(x.1.1, x.1.2.2), x.2.2⟩, (hS.fst.prodMk hS.snd.snd).subtype_mk _⟩
  let T := {x : SubspaceFamily E × SubspaceFamily E' // proj E x.1 = proj E' x.2}
  have hT : Continuous fun x : T => x.1 := continuous_subtype_val
  have hE (x : T) : vector x.1.2 ∈ E' (proj E x.1.1) := x.2 ▸ x.1.2.2
  let i : S ≃ₜ T :=
    { toFun x := ⟨(φ x, ψ x), rfl⟩
      invFun x := ⟨(proj E x.1.1, vector x.1.1, vector x.1.2), x.1.1.2, hE x⟩
      left_inv _ := rfl
      right_inv x := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext x.2 rfl)))
      continuous_toFun := (φ.continuous.prodMk ψ.continuous).subtype_mk _
      continuous_invFun := (((proj E).continuous.comp hT.fst).prodMk
        ((vector.continuous.comp hT.fst).prodMk (vector.continuous.comp hT.snd))).subtype_mk _ }
  exact isChernClasses_sum (φ := φ) (ψ := ψ)
    (hc.1.sum hd.1 i (fun _ => rfl) fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (fun x h h' => zero_smul_eq_iff.2 (Prod.ext (zero_smul_eq_iff.1 h) (zero_smul_eq_iff.1 h')))
    coordinate_smul zero_smul_eq_of_coordinate coordinate_smul zero_smul_eq_of_coordinate
    (z := zero E) (fun x => Subtype.ext (Prod.ext rfl (zero_smul ℂ (vector x)).symm)) hc hd

end SubspaceFamily

end FurtherNotions.ChernClass
