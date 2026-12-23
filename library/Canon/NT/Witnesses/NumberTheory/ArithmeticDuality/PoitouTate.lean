import Canon.NumberTheory.ArithmeticDuality.PoitouTate

noncomputable section

open CategoryTheory

namespace NT.Witnesses.NumberTheory.ArithmeticDuality.PoitouTate

/-- `G_S = ℤ²`, written multiplicatively. -/
abbrev GS : Type := Multiplicative (ℤ × ℤ)

/-- The decomposition group `G_v = ℤ`, written multiplicatively. -/
abbrev Gv : Type := Multiplicative ℤ

instance : TopologicalSpace GS := ⊥
instance : DiscreteTopology GS := ⟨rfl⟩
instance : IsTopologicalGroup GS := { }
instance : TopologicalSpace Gv := ⊥
instance : DiscreteTopology Gv := ⟨rfl⟩
instance : IsTopologicalGroup Gv := { }

/-- `M = ℤ/2` with trivial `G_S`-action. -/
abbrev M : Rep ℤ GS := Rep.trivial ℤ GS (ZMod 2)

/-- `E = ℤ/2` with trivial `G_S`-action. -/
abbrev E : Rep ℤ GS := Rep.trivial ℤ GS (ZMod 2)

instance : TopologicalSpace M := ⊥
instance : DiscreteTopology M := ⟨rfl⟩
instance : IsTopologicalAddGroup M := { }
instance : ContinuousConstSMul ℤ M := ⟨fun _ => continuous_of_discreteTopology⟩

/-- `M^D = Hom(ℤ/2, ℤ/2)` carries the discrete topology, as in the source. -/
instance : TopologicalSpace ((Rep.ihom M).obj E) := ⊥
instance : DiscreteTopology ((Rep.ihom M).obj E) := ⟨rfl⟩

/-- The embedding `G_v = ℤ → ℤ² = G_S`, `n ↦ (0, n)`. -/
def ι : Unit → (Gv →ₜ* GS) := fun _ =>
  { toMonoidHom := AddMonoidHom.toMultiplicative (AddMonoidHom.inr ℤ ℤ)
    continuous_toFun := continuous_of_discreteTopology }

/-- The first coordinate mod `2`. -/
def x (g : GS) : ZMod 2 := ((Multiplicative.toAdd g).1 : ZMod 2)

/-- The second coordinate mod `2`. -/
def y (g : GS) : ZMod 2 := ((Multiplicative.toAdd g).2 : ZMod 2)

/-- `q(a,b) = a(a-1)/2` mod `2`. -/
def q (g : GS) : ZMod 2 :=
  (((Multiplicative.toAdd g).1 * ((Multiplicative.toAdd g).1 - 1) / 2 : ℤ) : ZMod 2)

theorem x_mul (g h : GS) : x (g * h) = x g + x h := by
  simp [x]

theorem y_mul (g h : GS) : y (g * h) = y g + y h := by
  simp [y]

theorem x_ι (n : Gv) : x (ι () n) = 0 := by
  have h : (Multiplicative.toAdd (ι () n)).1 = 0 := rfl
  simp [x, h]

theorem half_choose (a : ℤ) {m : ℤ} (hm : a * (a - 1) = m + m) : a * (a - 1) / 2 = m := by
  rw [hm, ← two_mul, Int.mul_ediv_cancel_left _ two_ne_zero]

theorem q_mul (g h : GS) : q (g * h) = q g + q h + x g * x h := by
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self (Multiplicative.toAdd g).1
  obtain ⟨n, hn⟩ := Int.even_mul_pred_self (Multiplicative.toAdd h).1
  have key : ((Multiplicative.toAdd (g * h)).1) * ((Multiplicative.toAdd (g * h)).1 - 1) =
      (m + n + (Multiplicative.toAdd g).1 * (Multiplicative.toAdd h).1) +
        (m + n + (Multiplicative.toAdd g).1 * (Multiplicative.toAdd h).1) := by
    simp only [toAdd_mul, Prod.fst_add]
    linear_combination hm + hn
  simp only [q, x]
  rw [half_choose _ key, half_choose _ hm, half_choose _ hn]
  push_cast
  ring

/-- Multiplication by `c` on `ℤ/2`, an element of `M^D = Hom(ℤ/2, ℤ/2)`. -/
def mulBy : ZMod 2 →+ (Rep.ihom M).obj E where
  toFun c := LinearMap.mulLeft ℤ c
  map_zero' := LinearMap.ext fun a => zero_mul a
  map_add' c d := LinearMap.ext fun a => add_mul c d a

theorem mulBy_apply (c a : ZMod 2) :
    (show ZMod 2 →ₗ[ℤ] ZMod 2 from mulBy c) a = c * a :=
  rfl

/-- The `2`-cocycle `x ∪ y` with values in `M^D`. -/
def α' (g : Fin 2 → GS) : (Rep.ihom M).obj E := mulBy (x (g 0) * y (g 1))

/-- The primitive `γ = -(q ∪ y)` of `x ∪ (x ∪ y)`. -/
def γ (g : Fin 2 → GS) : E := -(q (g 0) * y (g 1))

theorem d_γ (g : Fin 3 → GS) :
    (_root_.inhomogeneousCochains.d E 2).hom γ g =
      groupCohomology.cochainCup LinearMap.applyₗ (fun h : Fin 1 → GS => (x (h 0) : M)) α' g := by
  simp [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_three, groupCohomology.cochainCup, γ, α',
    Fin.contractNth]
  change _ = x (g 1) * y (g 2) * x (g 0)
  rw [q_mul, y_mul]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (q (g 1) * y (g 2) + q (g 0) * y (g 2) + q (g 0) * y (g 1)) * h2

theorem ρ_mulBy (h : GS) (c : ZMod 2) :
    ((Rep.ihom M).obj E).ρ h (mulBy c) = mulBy c :=
  rfl

theorem d_α' (g : Fin 3 → GS) : (_root_.inhomogeneousCochains.d _ 2).hom α' g = 0 := by
  simp only [inhomogeneousCochains.d_hom_apply, α', ρ_mulBy]
  simp [Fin.sum_univ_three, Fin.contractNth]
  erw [one_smul, one_smul, one_smul]
  simp only [← map_neg, ← map_add]
  rw [← map_zero mulBy]
  congr 1
  rw [x_mul, y_mul]
  ring

theorem d_α (g : Fin 2 → GS) :
    (_root_.inhomogeneousCochains.d M 1).hom (fun h : Fin 1 → GS => (x (h 0) : M)) g = 0 := by
  simp [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two, Fin.contractNth]
  rw [x_mul]
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination (x (g 0) + x (g 1)) * h2

theorem mulBy_zero : mulBy 0 = 0 :=
  map_zero mulBy

/-- Milne's choices for `a = [x] ∈ Ш¹_S(ℤ/2)`, `a' = [x ∪ y] ∈ Ш²_S((ℤ/2)^D)` over `G_S = ℤ²`
with one place whose decomposition group is `0 × ℤ`: `α = x`, `α' = x ∪ y`, `β_v = 0`,
`β'_v = 0` (both cocycles vanish on `0 × ℤ`), `γ = -(q ∪ y)`. -/
def shaPairingChoice : ContinuousCohomology.ShaPairingChoice M ι E where
  α h := (x (h 0) : M)
  α' := α'
  β _ := 0
  β' _ := 0
  γ := γ
  continuous_α := continuous_of_discreteTopology
  continuous_α' := continuous_of_discreteTopology
  continuous_β _ := continuous_of_discreteTopology
  continuous_β' _ := continuous_of_discreteTopology
  continuous_γ := continuous_of_discreteTopology
  hα := funext d_α
  hα' := funext d_α'
  hβ v := by
    rw [map_zero]
    funext g
    exact (x_ι _).symm
  hβ' v := by
    rw [map_zero]
    funext g
    show 0 = mulBy (x (ι v (g 0)) * y (ι v (g 1)))
    rw [x_ι, zero_mul, mulBy_zero]
  hγ := funext d_γ

/-- The class `a = [α]` is nonzero: `α = x` is not the coboundary of any `0`-cochain. -/
theorem shaPairingChoice_α_not_coboundary (b : (Fin 0 → GS) → M) :
    (_root_.inhomogeneousCochains.d M 0).hom b ≠ shaPairingChoice.α := by
  intro h
  have h1 := congrFun h fun _ => Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))
  have hb : ∀ c : Fin 0 → GS, b c = b Fin.elim0 := fun c => congrArg b (Subsingleton.elim _ _)
  simp [inhomogeneousCochains.d_hom_apply, shaPairingChoice, x, hb] at h1
  have hz : ∀ z : ZMod 2, z + z = 0 := by decide
  exact zero_ne_one ((hz _).symm.trans h1)

end NT.Witnesses.NumberTheory.ArithmeticDuality.PoitouTate
