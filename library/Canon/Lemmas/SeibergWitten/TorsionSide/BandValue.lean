import Canon.Lemmas.SeibergWitten.TorsionSide.SurgeryValue

/-!
# The values of the band pieces

The value of a solid torus along a class is the expansion of a signed translate of
`1 / (t ^ a - 1)`, where `a` is the class of the core.  A product of a torus and an interval fills
to a solid torus, so its value is a unit, and the product of a disc with `k` holes and a circle
fills `k - 1` times to a product of a torus and an interval, so, where the circle has class one,
its value is a unit times `(t - 1) ^ (k - 1)`.

* `SeibergWitten.TorsionSide.Valuation.exists_valueAlong_eq_single_of_fill`: torus times interval.
* `SeibergWitten.TorsionSide.FillPath.exists_valueAlong_eq_replicate`: disc with holes times
  circle.
* `SeibergWitten.TorsionSide.Valuation.exists_valueAlong_eq_single_mul_sub_one`: pair of pants
  times circle.
-/

open GroupRing AddMonoidAlgebra

namespace SeibergWitten.TorsionSide

universe u v w

/-- `t ^ (-a) - 1` is a unit times `t ^ a - 1`. -/
theorem single_sub_one_neg (a : ℤ) :
    (single (-a) 1 - 1 : AddMonoidAlgebra ℤ ℤ) = single (-a) (-1) * (single a 1 - 1) := by
  rw [mul_sub, single_mul_single, neg_add_cancel, mul_one, mul_one, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.single_neg, AddMonoidAlgebra.single_neg, sub_neg_eq_add]
  abel

attribute [local instance] TorusSystem.addCommGroupH

/-- A product of `t ^ a - 1` with all `a = ± 1` is a unit times a power of `t - 1`. -/
theorem exists_listDenominator_eq_replicate (l : List ℤ) (hl : ∀ a ∈ l, a = 1 ∨ a = -1) :
    ∃ (s : ℤ) (σ : ℤˣ), (listDenominator l : AddMonoidAlgebra ℤ ℤ) =
      single s (σ : ℤ) * listDenominator (List.replicate l.length 1) := by
  induction l with
  | nil => exact ⟨0, 1, by simp [listDenominator, AddMonoidAlgebra.one_def.symm]⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.forall_mem_cons.1 hl
    obtain ⟨s, σ, h⟩ := ih hl'
    rw [List.length_cons, List.replicate_succ, listDenominator_cons, listDenominator_cons, h]
    rcases ha with rfl | rfl
    · exact ⟨s, σ, mul_left_comm _ _ _⟩
    · refine ⟨-1 + s, -σ, ?_⟩
      rw [single_sub_one_neg, Units.val_neg, ← neg_one_mul (σ : ℤ), ← single_mul_single]
      ring

variable {𝒯 : TorusSystem.{u, v, w}} {J : Valuation 𝒯}

namespace Valuation

/-- **A product of a torus and an interval**, filled to a solid torus whose value times
`t ^ a - 1`, `a` being up to sign the class of the core, is a unit, has a unit as value. -/
theorem exists_valueAlong_eq_single_of_fill {E M : 𝒯.Piece} (f : 𝒯.Filling E M)
    {c : 𝒯.H M →+ ℤ} {φ : 𝒯.H E →+ ℤ} (hc : c.comp (𝒯.fillIncl f) = φ)
    (h : 𝒯.IsAdmissible E φ) {a b : ℤ} {ε : ℤˣ}
    (ha : c (𝒯.core f) = a ∨ c (𝒯.core f) = -a)
    (hsolid : seriesAction (single a 1 - 1) (J.valueAlong M c) =
      ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff) :
    ∃ (b' : ℤ) (ε' : ℤˣ), J.valueAlong E φ =
      ⇑(single b' (ε' : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff := by
  rw [valueAlong_of_fill f hc h]
  rcases ha with ha | ha <;> rw [ha]
  · refine ⟨c (𝒯.fillShift f) + b, 𝒯.fillSign f * ε, ?_⟩
    rw [map_mul, Module.End.mul_apply, hsolid, seriesAction_coeff, single_mul_single,
      ← Units.val_mul]
  · refine ⟨c (𝒯.fillShift f) + -a + b, -(𝒯.fillSign f * ε), ?_⟩
    rw [single_sub_one_neg, ← mul_assoc, map_mul, Module.End.mul_apply, hsolid,
      seriesAction_coeff, single_mul_single, single_mul_single, Units.val_neg, Units.val_mul]
    congr 3
    ring

end Valuation

namespace FillPath

/-- **A disc with holes times a circle**: a piece filled to one whose value is a unit, with cores
of class `± 1`, has as value a unit times one factor `t - 1` for each filling. -/
theorem exists_valueAlong_eq_replicate {E M : 𝒯.Piece} (p : FillPath 𝒯 E M)
    {c : 𝒯.H M →+ ℤ} {φ : 𝒯.H E →+ ℤ} (hc : c.comp p.incl = φ) (h : 𝒯.IsAdmissible E φ)
    {b : ℤ} {ε : ℤˣ}
    (hM : J.valueAlong M c = ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcores : ∀ g ∈ p.cores, c g = 1 ∨ c g = -1) :
    ∃ (b' : ℤ) (ε' : ℤˣ), J.valueAlong E φ =
      ⇑(single b' (ε' : ℤ) * listDenominator (List.replicate p.cores.length 1) :
        AddMonoidAlgebra ℤ ℤ).coeff := by
  subst hc
  obtain ⟨-, -, s, σ, hv⟩ := p.exists_valueAlong_eq (J := J) c h
  obtain ⟨s', σ', hl⟩ := exists_listDenominator_eq_replicate (p.cores.map c)
    fun a ha => by obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha; exact hcores g hg
  rw [List.length_map] at hl
  refine ⟨s + s' + b, σ * σ' * ε, ?_⟩
  rw [hv, hM, hl, seriesAction_coeff, Units.val_mul, Units.val_mul, ← single_mul_single,
    ← single_mul_single]
  congr 2
  ring

end FillPath

namespace Valuation

/-- **A pair of pants times a circle**, filled to a product of a torus and an interval along a
core of class `± 1`, the latter filled to a solid torus, has as value a unit times `t - 1`. -/
theorem exists_valueAlong_eq_single_mul_sub_one {P E M : 𝒯.Piece} (f : 𝒯.Filling P E)
    (g : 𝒯.Filling E M) {c : 𝒯.H M →+ ℤ} {φ : 𝒯.H P →+ ℤ}
    (hc : (c.comp (𝒯.fillIncl g)).comp (𝒯.fillIncl f) = φ) (h : 𝒯.IsAdmissible P φ)
    {a b : ℤ} {ε : ℤˣ} (ha : c (𝒯.core g) = a ∨ c (𝒯.core g) = -a)
    (hsolid : seriesAction (single a 1 - 1) (J.valueAlong M c) =
      ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcircle : c (𝒯.fillIncl g (𝒯.core f)) = 1 ∨ c (𝒯.fillIncl g (𝒯.core f)) = -1) :
    ∃ (b' : ℤ) (ε' : ℤˣ), J.valueAlong P φ =
      ⇑(single b' (ε' : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff := by
  subst hc
  obtain ⟨b₁, ε₁, hE⟩ := exists_valueAlong_eq_single_of_fill g rfl
    ((𝒯.isAdmissible_fill f _).1 h).1 ha hsolid
  simpa [listDenominator, FillPath.cores] using
    (FillPath.cons f (FillPath.refl E)).exists_valueAlong_eq_replicate
      (c := c.comp (𝒯.fillIncl g)) (by simp [FillPath.incl]) h hE
      (by simpa [FillPath.cores, FillPath.incl] using hcircle)

end Valuation

end SeibergWitten.TorsionSide
