/-
An annular context moves to the other factor of the closure of a product.
-/
import Canon.Lemmas.PlanarAlgebra.SphericalForm
import Canon.Lemmas.PlanarAlgebra.TracePositive

/-!
# Moving an annular context across the closure

A list `u` of slices, a tangle with `i` strings on its left and `r` on its right, and a list `v`
of slices surround the tangle like an annulus.  In a spherical presentation the annulus can be
turned inside out around the closing strings: the strings that pass the tangle on the left and on
the right become nested caps and cups around the other factor of the product.

## Main results

* `Presentation.IsSpherical.partitionFunction_closure_context`: the partition function of the
  closure is kept.
-/

universe u v w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-- The closure of a product with a list of slices moved below nested caps: the strings on the
right may be closed first. -/
theorem TangleB.closure_mul_nestCaps_right {s : Bool} (j r : ℕ) {x F : List (Slice L)}
    (hx : Valid s j x j) (hxF : Valid s (j + r) (x ++ F) (j + r))
    (hG : Valid s j ((nestCaps r).map (Slice.shift j) ++ (F ++ (nestCups r).map (Slice.shift j))) j) :
    TangleB.closure (j + r) (TangleB.ofWord (x ++ F) hxF) =
      TangleB.closure j (TangleB.ofWord x hx *
        TangleB.ofWord ((nestCaps r).map (Slice.shift j) ++ (F ++ (nestCups r).map (Slice.shift j)))
          hG) := by
  have e : TangleB.ofWord x hx * TangleB.ofWord _ hG = TangleB.ofWord (x ++
      ((nestCaps r).map (Slice.shift j) ++ (F ++ (nestCups r).map (Slice.shift j))))
      (hx.append hG) := rfl
  rw [e, TangleB.closure_ofWord_eq, TangleB.closure_ofWord_eq]
  have hw := valid_nestCaps_append_nestCups (hx.append hG)
  have e₁ : nestCaps j ++ (x ++ ((nestCaps r).map (Slice.shift j) ++
      (F ++ (nestCups r).map (Slice.shift j))) ++ nestCups j) =
      nestCaps j ++ (x.map (Slice.shift 0) ++ (nestCaps r).map (Slice.shift j)) ++
        (F ++ ((nestCups r).map (Slice.shift j) ++ nestCups j)) := by
    simp only [map_shift_zero, List.append_assoc]
  have h₁ := IsotopicB.interchange x hx (nestCaps r) 0 j j (Nat.zero_add j).symm
    (Nat.zero_add j).symm (nestCaps j) (F ++ ((nestCups r).map (Slice.shift j) ++ nestCups j))
    (e₁ ▸ hw)
  have e₂ : nestCaps j ++ ((nestCaps r).map (Slice.shift j) ++ x.map (Slice.shift 0)) ++
      (F ++ ((nestCups r).map (Slice.shift j) ++ nestCups j)) =
      nestCaps (j + r) ++ (x ++ F ++ nestCups (j + r)) := by
    simp only [map_shift_zero, nestCaps_add, nestCups_add, List.append_assoc]
  rw [e₂] at h₁
  exact ((TangleB.ofWord_congr e₁ hw (e₁ ▸ hw)).trans (h₁.ofWord_eq (e₁ ▸ hw) _)).symm

namespace Presentation

section Move

variable {K : Type w} [Field K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- In a spherical presentation a list of slices around a tangle may be led around the closing
strings and turned inside out: the closure of `y` times `u`, the tangle `x` with `i` strings on
its left and `r` on its right, and `v` has the partition function of the closure of `x` times the
turned context of `y`.  The far left shading changes by the `i` strings. -/
theorem IsSpherical.partitionFunction_closure_context {Φ : Presentation K L P incl}
    (hs : Φ.IsSpherical) {s : Bool} {j i r k : ℕ} {u v x y : List (Slice L)}
    (hu : Valid s k u (i + j + r)) (hv : Valid s (i + j + r) v k)
    (hx : Valid (shade s i) j x j) (hy : Valid s k y k)
    (h : Valid s k (y ++ (u ++ (x.map (Slice.shift i) ++ v))) k)
    (h' : Valid (shade s i) j
      (((nestCaps r).map (Slice.shift j) ++ (nestCaps i ++ ((v ++ (y ++ u)).map (Slice.shift i) ++
        (nestCups i ++ (nestCups r).map (Slice.shift j))))) ++ x) j) :
    Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.closure k (TangleB.ofWord _ h))) =
      Φ.partitionFunction (shade s i)
        (MonoidAlgebra.of K _ (TangleB.closure j (TangleB.ofWord _ h'))) := by
  have hxi : Valid s (i + j + r) (x.map (Slice.shift i)) (i + j + r) := hx.shift r
  -- the closure is cyclic
  have hP : Valid s k (y ++ u) (i + j + r) := hy.append hu
  have hQ : Valid s (i + j + r) (x.map (Slice.shift i) ++ v) k := hxi.append hv
  have h1 : TangleB.closure k (TangleB.ofWord _ h) =
      TangleB.closure (i + j + r) ((TangleB.ofWord _ hQ).comp (TangleB.ofWord _ hP)) := by
    refine Eq.trans ?_ (TangleB.closure_comp_comm (TangleB.ofWord _ hP) (TangleB.ofWord _ hQ))
    exact congrArg (TangleB.closure k) (TangleB.ofWord_congr (List.append_assoc _ _ _).symm _ _)
  -- the strings on the left of the hole go around the left
  set Z := v ++ (y ++ u) with hZ
  have hZv : Valid s (i + j + r) Z (i + j + r) := hv.append hP
  have hw : Valid s (i + (j + r)) (x.map (Slice.shift i) ++ Z) (i + (j + r)) :=
    (hxi.append hZv).cast (by omega) (by omega)
  have hZ' : Valid (shade s i) (j + r + (i + i)) (Z.map (Slice.shift i)) (j + r + (i + i)) :=
    (hZv.shift_left i).cast (by omega) (by omega)
  have hF : Valid (shade s i) (j + r) (nestCaps i ++ (Z.map (Slice.shift i) ++ nestCups i))
      (j + r) :=
    (valid_nestCaps _ (j + r) i).append (hZ'.append (valid_nestCups _ (j + r) i))
  have hx₂ : Valid (shade s i) (j + r + (i + i)) (x.map (Slice.shift (i + i)))
      (j + r + (i + i)) := by
    have hii : shade (shade s i) (i + i) = shade s i := by
      have := shade_add_double (shade s i) 0 i
      rwa [Nat.zero_add] at this
    have hx' : Valid (shade (shade s i) (i + i)) j x j := by rw [hii]; exact hx
    exact (hx'.shift r).cast (by omega) (by omega)
  have hw₂ : Valid (shade s i) (j + r)
      (nestCaps i ++ (x.map (Slice.shift (i + i)) ++ (Z.map (Slice.shift i) ++ nestCups i)))
      (j + r) :=
    (valid_nestCaps _ (j + r) i).append (hx₂.append (hZ'.append (valid_nestCups _ (j + r) i)))
  have hword : nestCaps i ++ ((x.map (Slice.shift i) ++ Z).map (Slice.shift i) ++ nestCups i) =
      nestCaps i ++ (x.map (Slice.shift (i + i)) ++ (Z.map (Slice.shift i) ++ nestCups i)) := by
    rw [List.map_append, map_shift_map_shift, List.append_assoc]
  have h2 := IsSpherical.partitionFunction_closure_nestCaps hs i (j + r) s _ hw
    (by rw [hword]; exact hw₂)
  have h3 := Φ.partitionFunction_closure_ofWord_congr rfl rfl hword
    (by rw [hword]; exact hw₂) hw₂
  -- the nested caps pass the tangle
  have e₁ : nestCaps i ++ (x.map (Slice.shift (i + i)) ++ (Z.map (Slice.shift i) ++ nestCups i)) =
      [] ++ ((nestCaps i).map (Slice.shift 0) ++ x.map (Slice.shift (i + i))) ++
        (Z.map (Slice.shift i) ++ nestCups i) := by
    rw [map_shift_zero, List.nil_append, List.append_assoc]
  have h₁ := IsotopicB.interchange (nestCaps i) (valid_nestCaps (L := L) (shade s i) 0 i) x 0
    (i + i) 0 (by omega) rfl [] (Z.map (Slice.shift i) ++ nestCups i) (e₁ ▸ hw₂)
  have e₂ : [] ++ (x.map (Slice.shift 0) ++ (nestCaps i).map (Slice.shift 0)) ++
      (Z.map (Slice.shift i) ++ nestCups i) =
      x ++ (nestCaps i ++ (Z.map (Slice.shift i) ++ nestCups i)) := by
    rw [map_shift_zero, map_shift_zero, List.nil_append, List.append_assoc]
  rw [e₂] at h₁
  have hxF : Valid (shade s i) (j + r)
      (x ++ (nestCaps i ++ (Z.map (Slice.shift i) ++ nestCups i))) (j + r) :=
    (hx.add_right r).append hF
  have h4 : TangleB.ofWord _ hw₂ = TangleB.ofWord _ hxF :=
    (TangleB.ofWord_congr e₁ hw₂ (e₁ ▸ hw₂)).trans (h₁.ofWord_eq (e₁ ▸ hw₂) hxF)
  -- the strings on the right are closed around the right
  have e₃ : (nestCaps r).map (Slice.shift j) ++ (nestCaps i ++ (Z.map (Slice.shift i) ++
        (nestCups i ++ (nestCups r).map (Slice.shift j)))) =
      (nestCaps r).map (Slice.shift j) ++ ((nestCaps i ++ (Z.map (Slice.shift i) ++ nestCups i)) ++
        (nestCups r).map (Slice.shift j)) := by
    simp only [List.append_assoc]
  have hG : Valid (shade s i) j ((nestCaps r).map (Slice.shift j) ++
      ((nestCaps i ++ (Z.map (Slice.shift i) ++ nestCups i)) ++
        (nestCups r).map (Slice.shift j))) j := by
    have hc := ((valid_nestCaps (L := L) (shade (shade s i) j) 0 r).shift
      (s := shade s i) (i := j) 0).cast (show j + 0 + 0 = j by omega)
      (show j + (0 + (r + r)) + 0 = j + r + r by omega)
    have hC := ((valid_nestCups (L := L) (shade (shade s i) j) 0 r).shift
      (s := shade s i) (i := j) 0).cast (show j + (0 + (r + r)) + 0 = j + r + r by omega)
      (show j + 0 + 0 = j by omega)
    exact hc.append ((hF.add_right r).append hC)
  have h5 := TangleB.closure_mul_nestCaps_right j r hx hxF hG
  have h6 : TangleB.ofWord _ h' = TangleB.ofWord _ hG * TangleB.ofWord x hx :=
    TangleB.ofWord_congr (congrArg (· ++ x) e₃) _ _
  rw [h1, h6, TangleB.closure_mul_comm, ← h5, ← h4, ← h3, ← h2]
  exact Φ.partitionFunction_closure_ofWord_congr rfl (by omega) (by rw [hZ, List.append_assoc])
    (hQ.append hP) hw

end Move

end Presentation

end PlanarAlgebraB
