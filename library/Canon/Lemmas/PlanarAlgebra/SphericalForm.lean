/-
Closures by annular tangles in a spherical presentation are closures of products.
-/
import Canon.Lemmas.PlanarAlgebra.TracePositive

/-!
# Closures by annular tangles in a spherical presentation

In a spherical presentation the partition function of the closure of a tangle by an annular
tangle without outer end points is the partition function of the closure of its product with a
fixed tangle, which depends on the annular tangle only: the strings on the left of the tangle
are closed around the left instead of the right and what surrounds the tangle is gathered
below it.

## Main statements

* `PlanarAlgebraB.Presentation.IsSpherical.exists_partitionFunction_act_eq`: the closure by an
  annular tangle as the closure of a product.
-/

namespace PlanarAlgebraB

universe u v w

variable {L : ℕ → Type u}

/-- The closure of a product whose first factor leaves the last `r` strings straight: the last
`r` strings of the second factor may be closed first. -/
theorem TangleB.exists_closure_mul_eq {s : Bool} (k : ℕ) :
    ∀ (r : ℕ) (X : TangleB L s (k + r) (k + r)), ∃ E : TangleB L s k k,
      ∀ (t : List (Slice L)) (ht : Valid s k t k) (ht' : Valid s (k + r) t (k + r)),
        TangleB.closure (k + r) (TangleB.ofWord t ht' * X) =
          TangleB.closure k (TangleB.ofWord t ht * E)
  | 0, X => ⟨X, fun _ _ _ => rfl⟩
  | r + 1, X => by
    obtain ⟨E, hE⟩ := TangleB.exists_closure_mul_eq k r X.closeRight
    refine ⟨E, fun t ht ht' => ?_⟩
    have ht'' : Valid s (k + r) t (k + r) := ht.add_right r
    have e : TangleB.ofWord t ht' = (TangleB.ofWord t ht'').addStrand := rfl
    show TangleB.closure (k + r) (TangleB.ofWord t ht' * X).closeRight = _
    rw [e, TangleB.closeRight_addStrand_mul]
    exact hE t ht ht''

namespace Presentation

variable {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- In a spherical presentation the closure of a tangle by an annular tangle without outer end
points has the partition function of the closure of the product of the tangle with a fixed
tangle. -/
theorem IsSpherical.exists_partitionFunction_act_eq {Φ : Presentation K L P incl}
    (hs : Φ.IsSpherical) {k : ℕ} (A : AnnularTangle L k 0) :
    ∃ E : TangleB L false k k, ∀ T : TangleB L false k k,
      Φ.partitionFunction false (MonoidAlgebra.of K _ (A.act T)) =
        Φ.partitionFunction false (MonoidAlgebra.of K _ (TangleB.closure k (T * E))) := by
  obtain ⟨p, r, W, hp, hA⟩ := A.exists_act_eq_closure_map_shift_mul
  obtain ⟨v, hv, rfl⟩ := W.exists_ofWord
  have hpp : shade false (p + p) = false := by
    have := shade_add_double false 0 p
    rwa [Nat.zero_add] at this
  have hv' : Valid false (k + r + (p + p)) (v.map (Slice.shift p)) (k + r + (p + p)) := by
    have h : Valid (shade false p) (p + k + r) v (p + k + r) := by rw [hp]; exact hv
    exact (h.shift 0).cast (by omega) (by omega)
  have hF : Valid false (k + r) (nestCaps p ++ (v.map (Slice.shift p) ++ nestCups p)) (k + r) :=
    (valid_nestCaps false (k + r) p).append (hv'.append (valid_nestCups false (k + r) p))
  obtain ⟨E, hE⟩ := TangleB.exists_closure_mul_eq k r (TangleB.ofWord _ hF)
  refine ⟨E, fun T => ?_⟩
  obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
  have ht₁ : Valid false (p + k + r) (t.map (Slice.shift p)) (p + k + r) :=
    valid_map_shift hp (Nat.le_add_right _ _) ht
  have ht₂ : Valid false (k + r) t (k + r) := ht.add_right r
  have hw : Valid false (p + (k + r)) (t.map (Slice.shift p) ++ v) (p + (k + r)) :=
    (ht₁.append hv).cast (Nat.add_assoc p k r) (Nat.add_assoc p k r)
  have hw₂ : Valid false (k + r)
      (nestCaps p ++ (t.map (Slice.shift (p + p)) ++ (v.map (Slice.shift p) ++ nestCups p)))
      (k + r) :=
    (valid_nestCaps false (k + r) p).append
      ((valid_map_shift hpp (by omega) ht).append (hv'.append (valid_nestCups false (k + r) p)))
  have hword : nestCaps p ++ ((t.map (Slice.shift p) ++ v).map (Slice.shift p) ++ nestCups p) =
      nestCaps p ++ (t.map (Slice.shift (p + p)) ++ (v.map (Slice.shift p) ++ nestCups p)) := by
    rw [List.map_append, map_shift_map_shift, List.append_assoc]
  have h1 := Φ.partitionFunction_closure_ofWord_congr (s := false) rfl (Nat.add_assoc p k r) rfl
    (ht₁.append hv) hw
  have h2 := IsSpherical.partitionFunction_closure_nestCaps hs p (k + r) false _ hw
    (by rw [hp, hword]; exact hw₂)
  have h3 := Φ.partitionFunction_closure_ofWord_congr hp rfl hword
    (by rw [hp, hword]; exact hw₂) hw₂
  -- the nested caps pass the tangle
  have e₁ : nestCaps p ++ (t.map (Slice.shift (p + p)) ++ (v.map (Slice.shift p) ++ nestCups p)) =
      [] ++ ((nestCaps p).map (Slice.shift 0) ++ t.map (Slice.shift (p + p))) ++
        (v.map (Slice.shift p) ++ nestCups p) := by
    rw [map_shift_zero, List.nil_append, List.append_assoc]
  have h₁ := IsotopicB.interchange (nestCaps p) (valid_nestCaps (L := L) false 0 p) t 0 (p + p) 0
    (by omega) rfl [] (v.map (Slice.shift p) ++ nestCups p) (e₁ ▸ hw₂)
  have e₂ : [] ++ (t.map (Slice.shift 0) ++ (nestCaps p).map (Slice.shift 0)) ++
      (v.map (Slice.shift p) ++ nestCups p) =
      t ++ (nestCaps p ++ (v.map (Slice.shift p) ++ nestCups p)) := by
    rw [map_shift_zero, map_shift_zero, List.nil_append, List.append_assoc]
  rw [e₂] at h₁
  have h4 : TangleB.ofWord _ hw₂ = TangleB.ofWord t ht₂ * TangleB.ofWord _ hF :=
    (TangleB.ofWord_congr e₁ hw₂ (e₁ ▸ hw₂)).trans (h₁.ofWord_eq (e₁ ▸ hw₂) (ht₂.append hF))
  rw [hA t ht ht₁]
  refine h1.trans (h2.trans (h3.trans ?_))
  rw [h4, hE t ht ht₂]

end Presentation

end PlanarAlgebraB
