import Canon.Topology.GUniverse
import Canon.Lemmas.Topology.DiagonalUniverse

/-!
# Diagonal universes

A periodic family of continuous characters `χ i : G →* ℤˣ` of a topological group `G`, one of
which is trivial, makes the space `ℝ^∞` of finitely supported real sequences a `G`-universe:
the element `g` multiplies the `i`-th coordinate by the sign `χ i g`. The trivial universe of a
topological group and the sum of countably many copies of the regular representation of the
group `ℤˣ` of order two are of this kind. These universes are the examples on which the
notions built on universes are tested.
-/

namespace Topology.GUniverse

open EuclideanFinsupp

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The diagonal universe of a periodic family of continuous characters `χ i : G →* ℤˣ`, one of
which is trivial: the space `ℝ^∞` on which `g` multiplies the `i`-th coordinate by the sign
`χ i g`. -/
noncomputable def diagonal (χ : ℕ → G →* ℤˣ) (hχ : ∀ i, Continuous (χ i)) {p : ℕ} (hp : 0 < p)
    (hper : ∀ i, χ (i + p) = χ i) {i : ℕ} (hi : χ i = 1) : GUniverse G (EuclideanFinsupp ℕ) where
  act := diagAct χ
  continuous_act := continuous_diagAct χ hχ
  rank_eq := rank_nat
  exists_mem := exists_finiteDimensional_invariant_mem χ
  topology := _
  topology_eq := rfl
  exists_trivial := exists_ne_bot_fixed χ hi
  exists_copies V _ hfd hV := by
    have := hfd
    exact exists_orthogonal_copies χ hp hper V hV

/-- The trivial universe of a topological group `G`: the space `ℝ^∞` with the trivial action. -/
noncomputable def trivial (G : Type*) [Group G] [TopologicalSpace G] :
    GUniverse G (EuclideanFinsupp ℕ) :=
  diagonal (fun _ => 1) (fun _ => continuous_const) one_pos (fun _ => rfl) (i := 0) rfl

theorem trivial_act (g : G) (x : EuclideanFinsupp ℕ) : (trivial G).act g x = x :=
  EuclideanFinsupp.ext fun i => by
    change diagAct (fun _ => 1) g x i = x i
    rw [diagAct_apply, MonoidHom.one_apply, Units.val_one, Int.cast_one, one_mul]

/-- The characters of the group `ℤˣ` of order two that give the sum of countably many copies of
its regular representation: the trivial character at the even indices and the sign character at
the odd ones. -/
def regularCharacter (i : ℕ) : ℤˣ →* ℤˣ :=
  if Even i then 1 else MonoidHom.id ℤˣ

/-- The sum of countably many copies of the regular representation of the group `ℤˣ` of order
two: the space `ℝ^∞` on which `-1` changes the sign of the coordinates of odd index. -/
noncomputable def regular : GUniverse ℤˣ (EuclideanFinsupp ℕ) :=
  diagonal regularCharacter (fun _ => continuous_of_discreteTopology) (p := 2) two_pos
    (fun i => by
      have h : Even (i + 2) ↔ Even i := by rw [Nat.even_add, iff_true_right even_two]
      simp only [regularCharacter, h])
    (i := 0) (if_pos Even.zero)

/-- The orthogonal representation of a group `G` on the real line given by a character
`χ : G →* ℤˣ`: the element `g` multiplies by the sign `χ g`. -/
noncomputable def lineRep {G : Type*} [Group G] (χ : G →* ℤˣ) : G →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun g :=
    { toFun := fun x => ((χ g : ℤ) : ℝ) * x
      invFun := fun x => ((χ g : ℤ) : ℝ) * x
      map_add' := mul_add _
      map_smul' := fun c x => mul_left_comm _ c x
      left_inv := fun x => by
        change ((χ g : ℤ) : ℝ) * (((χ g : ℤ) : ℝ) * x) = x
        rw [← mul_assoc, sign_mul_sign, one_mul]
      right_inv := fun x => by
        change ((χ g : ℤ) : ℝ) * (((χ g : ℤ) : ℝ) * x) = x
        rw [← mul_assoc, sign_mul_sign, one_mul]
      norm_map' := fun x => by
        change ‖((χ g : ℤ) : ℝ) * x‖ = ‖x‖
        have h : |((χ g : ℤ) : ℝ)| * |((χ g : ℤ) : ℝ)| = 1 := by
          rw [abs_mul_abs_self, sign_mul_sign]
        rw [norm_mul, Real.norm_eq_abs, (mul_self_eq_one_iff.1 h).resolve_right
          (by linarith [abs_nonneg ((χ g : ℤ) : ℝ)]), one_mul] }
  map_one' := LinearIsometryEquiv.ext fun x => by
    change (((χ 1 : ℤˣ) : ℤ) : ℝ) * x = x
    rw [map_one, Units.val_one, Int.cast_one, one_mul]
  map_mul' g h := LinearIsometryEquiv.ext fun x => by
    change (((χ (g * h) : ℤˣ) : ℤ) : ℝ) * x = ((χ g : ℤ) : ℝ) * (((χ h : ℤ) : ℝ) * x)
    rw [map_mul, Units.val_mul, Int.cast_mul, mul_assoc]

theorem lineRep_apply {G : Type*} [Group G] (χ : G →* ℤˣ) (g : G) (x : ℝ) :
    lineRep χ g x = ((χ g : ℤ) : ℝ) * x :=
  rfl

end Topology.GUniverse
