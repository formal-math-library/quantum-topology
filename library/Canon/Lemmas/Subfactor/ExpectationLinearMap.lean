import Canon.Lemmas.Subfactor.ConditionalExpectation
import Canon.Subfactor.PimsnerPopa

/-!
# A conditional expectation as a linear map of the algebra

A conditional expectation `E` of a von Neumann algebra `M` onto a subalgebra `N` is a function
on all bounded operators of which only the values on `M` matter. This file restricts it to a
linear endomorphism of the algebra `M`, a map of bimodules over `N` with values in `N`, and
writes a Pimsner–Popa basis `b` and its adjoints as elements of the algebra `M`, with the two
expansions `x = ∑ b E(b⋆ x) = ∑ E(x b) b⋆`.
-/

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

namespace IsExpectation

variable (hE : IsExpectation N M E)

/-- A conditional expectation of `M` onto `N`, as a linear endomorphism of the algebra `M`. -/
noncomputable def toLinearMap : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra where
  toFun x := ⟨E x, hE.map_mem' x.2⟩
  map_add' x y := Subtype.ext (hE.map_add x.2 y.2)
  map_smul' c x := Subtype.ext (hE.map_smul c x.2)

/-- The value of the linear map is the value of the expectation. -/
theorem coe_toLinearMap (x : ↥M.toSubalgebra) :
    ((hE.toLinearMap x : ↥M.toSubalgebra) : H →L[ℂ] H) = E x :=
  rfl

/-- The linear map takes its values in `N`. -/
theorem toLinearMap_mem (x : ↥M.toSubalgebra) :
    hE.toLinearMap x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra :=
  hE.map_mem x.2

/-- The linear map is left linear over `N`. -/
theorem toLinearMap_mul_left :
    ∀ n ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x : ↥M.toSubalgebra,
      hE.toLinearMap (n * x) = n * hE.toLinearMap x :=
  fun _ hn x => Subtype.ext (hE.map_mul_left hn x.2)

/-- The linear map is right linear over `N`. -/
theorem toLinearMap_mul_right :
    ∀ n ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x : ↥M.toSubalgebra,
      hE.toLinearMap (x * n) = hE.toLinearMap x * n :=
  fun _ hn x => Subtype.ext (hE.map_mul_right x.2 hn)

end IsExpectation

namespace IsQuasiBasis

variable {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} (hb : IsQuasiBasis M E b)

/-- The elements of a quasi-basis, as elements of the algebra `M`. -/
def elem (i : ι) : ↥M.toSubalgebra :=
  ⟨b i, hb.1 i⟩

/-- The adjoints of the elements of a quasi-basis, as elements of the algebra `M`. -/
noncomputable def starElem (i : ι) : ↥M.toSubalgebra :=
  ⟨star (b i), (star_mem (hb.1 i) : star (b i) ∈ M)⟩

/-- The expansion `x = ∑ b E(b⋆ x)` in the algebra `M`. -/
theorem sum_elem_mul (hE : IsExpectation N M E) (x : ↥M.toSubalgebra) :
    ∑ i, hb.elem i * hE.toLinearMap (hb.starElem i * x) = x := by
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  exact hb.2 x x.2

/-- The expansion `x = ∑ E(x b) b⋆` in the algebra `M`. -/
theorem sum_mul_starElem (hE : IsExpectation N M E) (x : ↥M.toSubalgebra) :
    ∑ i, hE.toLinearMap (x * hb.elem i) * hb.starElem i = x := by
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  have hx : star (x : H →L[ℂ] H) ∈ M := star_mem (show (x : H →L[ℂ] H) ∈ M from x.2)
  have h := congrArg star (hb.2 (star (x : H →L[ℂ] H)) hx)
  rw [star_star, star_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  show E ((x : H →L[ℂ] H) * b i) * star (b i) = star (b i * E (star (b i) * star (x : H →L[ℂ] H)))
  rw [star_mul, ← hE.map_star (mul_mem (star_mem (hb.1 i)) hx), star_mul, star_star,
    star_star]

end IsQuasiBasis

end Subfactor
