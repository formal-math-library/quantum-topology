/-
The mirrors of horizontal vertices are centralised by no closed surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Model
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.AllMirrors

/-!
# Places of the mirrors of a horizontal vertex

An even element that centralises an odd involution is known by its element of the base, and the
base is free, so the group of a closed surface of positive genus does not centralise a mirror.

## Main results

* `LowDimensionalTopology.Fibred.IsHorizontalVertex.hasMirrorPlaces`.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology.Fibred

variable {ε : Bool} {g n : ℕ} {G : Type} [Group G] {X : MarkedVertex G} {es ms : List ℕ}
  {e : G ≃* HorizontalGroup ε g n}

/-- An even element that commutes with a reflection and lies over the neutral element of the
base is trivial. -/
theorem eq_one_of_commute_reflection {i : ZMod 0} {z : HorizontalGroup ε g n}
    (hev : horizontalParity z = 1) (hr : z.right = 1)
    (hc : Commute z (SemidirectProduct.inl (sr i))) : z = 1 := by
  rw [horizontalParity_apply] at hev
  have hz : z = SemidirectProduct.inl z.left := SemidirectProduct.ext rfl hr
  rcases hl : z.left with l | l <;> rw [hl] at hev hz
  swap
  · exact absurd hev (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide)
  rw [hz, commute_iff_eq, ← map_mul, ← map_mul, SemidirectProduct.inl_inj, r_mul_sr, sr_mul_r,
    DihedralGroup.sr.injEq] at hc
  have hl0 : l = 0 := by simp only [ZMod] at *; omega
  rw [hz, hl0, r_zero, map_one]

/-- **A horizontal vertex has places for its mirrors**: no surface centralises one. -/
theorem IsHorizontalVertex.hasMirrorPlaces (h : IsHorizontalVertex X ε g n es ms e) :
    HasMirrorPlaces X := by
  intro x hx hodd k hk hiso
  exfalso
  obtain ⟨φ⟩ := hiso
  have hr := right_eq_one_of_sq h.large.bordered (x := e x) (by rw [← map_mul, hx, map_one])
  rw [h.parity, horizontalParity_apply] at hodd
  rcases hl : (e x).left with i | i <;> rw [hl] at hodd
  · exact hodd rfl
  have hex : e x = SemidirectProduct.inl (sr i) := SemidirectProduct.ext hl hr
  let π : ↥(Subgroup.centralizer {x} ⊓ X.parity.ker) →* HorizontalBase ε g n :=
    SemidirectProduct.rightHom.comp (e.toMonoidHom.comp (Subgroup.subtype _))
  have hπ : Function.Injective π := by
    refine (injective_iff_map_eq_one _).2 fun z hz => Subtype.ext (e.injective ?_)
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 z.2
    rw [OneMemClass.coe_one, map_one]
    refine eq_one_of_commute_reflection (i := i) ?_ hz ?_
    · rw [← h.parity]
      exact MonoidHom.mem_ker.1 h2
    · rw [← hex]
      exact ((Commute.symm (Subgroup.mem_centralizer_iff.1 h1 x rfl))).map e.toMonoidHom
  have := isFreeGroup_base (ε := ε) (g := g) h.large.bordered
  have hk0 := Port.SurfaceWord.eq_zero_of_mulEquiv_orientableWord
    ((MonoidHom.ofInjective hπ).symm.trans φ)
  omega

end LowDimensionalTopology.Fibred
