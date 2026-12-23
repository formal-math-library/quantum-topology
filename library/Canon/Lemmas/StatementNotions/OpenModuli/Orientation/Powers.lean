/-
Powers of orientations as elements of determinant lines.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.DetLine
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.DetTheory

/-!
# Powers of orientations

The power of an orientation of a pair of spaces generates the power of its determinant line.

## Main definitions

* `StatementNotions.OpenModuli.PairOrientation.power`: the power of an orientation.
-/

open AlgebraicTopology ChainFactorization Function Module Set

universe u v

noncomputable section

namespace StatementNotions.OpenModuli

variable {K : Type v} [CommRing K] {d : ℤ}

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {A : Set S}
  {B : Set T} {C : Set Z}

namespace PairOrientation

variable (K d) in
/-- The power of an orientation, as an element of the power of the determinant line. -/
def power (o : PairOrientation A) : pairLine K d A :=
  ⟨fun m n b c => (o.1 m n b c ^ d) • 1, fun m n b b' c c' =>
    (congrArg (fun u : ℤˣ => (u ^ d) • (1 : K)) (Units.ext (o.2 m n b b' c c') : o.1 m n b' c' =
      (b.isUnit_det b').unit * (c.isUnit_det c').unit * o.1 m n b c)).trans <|
        (congrArg (· • (1 : K)) (mul_zpow _ _ d)).trans (mul_smul _ _ _)⟩

theorem eq_smul_power (o : PairOrientation A) (s : pairLine K d A) {m n : ℕ}
    (b : Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ A 0))
    (c : Basis (Fin n) ℤ (relativeCohomology ℤ S ℤ A 1)) :
    s = ((o.1 m n b c ^ d) • s.1 m n b c) • o.power K d := by
  refine linePower.ext_apply b c ?_
  change _ = ((o.1 m n b c ^ d) • s.1 m n b c) * ((o.1 m n b c ^ d) • (1 : K))
  rw [mul_smul_comm, mul_one, smul_smul, Int.units_mul_self, one_smul]

theorem eq_of_smul_power_eq {o : PairOrientation A} {r r' : K}
    (h : r • o.power K d = r' • o.power K d) {m n : ℕ}
    (b : Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ A 0))
    (c : Basis (Fin n) ℤ (relativeCohomology ℤ S ℤ A 1)) : r = r' := by
  have h' : r * ((o.1 m n b c ^ d) • 1) = r' * ((o.1 m n b c ^ d) • 1) :=
    congrArg (fun s => s.1 m n b c) h
  rw [mul_smul_comm, mul_smul_comm, mul_one, mul_one] at h'
  exact smul_left_cancel _ h'

theorem power_neg (o : PairOrientation A) :
    (-o).power K d = ((d.negOnePow : ℤ) : K) • o.power K d := by
  refine Subtype.ext (funext fun m => funext fun n => funext fun b => funext fun c => ?_)
  change (-o.1 m n b c) ^ d • (1 : K) = ((d.negOnePow : ℤ) : K) * ((o.1 m n b c ^ d) • (1 : K))
  rw [← neg_one_mul, mul_zpow, mul_smul, Units.smul_def, zsmul_eq_mul]
  rfl

theorem pull_smul_power {f : C(S, T)} {h : MapsTo f A B}
    (hf : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f h)) {s : pairLine K d B}
    {o : PairOrientation B} {r : K} (hs : s = r • o.power K d) :
    pairLine.pull f h hf s = r • (o.pull f h hf).power K d := by
  rw [hs]
  rfl

theorem pull_congr {f g : C(S, T)} (e : f = g) {h : MapsTo f A B}
    {hf : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f h)} {h' : MapsTo g A B}
    {hg : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i g h')} (o : PairOrientation B) :
    o.pull f h hf = o.pull g h' hg := by
  subst e
  rfl

theorem exists_pull_eq {f : C(S, T)} {h : MapsTo f A B}
    (hf : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i f h)) (o : PairOrientation A) :
    ∃ p : PairOrientation B, p.pull f h hf = o := by
  refine ⟨⟨fun m n b c => o.1 m n (b.map (LinearEquiv.ofBijective _ (hf 0 two_pos)))
    (c.map (LinearEquiv.ofBijective _ (hf 1 one_lt_two))), fun m n b b' c c' => ?_⟩,
    Subtype.ext (funext fun m => funext fun n => funext fun b => funext fun c => ?_)⟩
  · rw [o.2 m n (b.map _) _ (c.map _), det_map_map, det_map_map]
  · exact congrArg₂ (o.1 m n) (Basis.eq_of_apply_eq fun i => by simp)
      (Basis.eq_of_apply_eq fun i => by simp)

theorem mul_power_eq {u v w : ℤˣ} {k : ℕ} (h : u = (-1) ^ k * v * w) (r r' : K) (n : ℤ)
    (hn : n = d * k) :
    r * r' * (u ^ d • 1) = n.negOnePow • (r * (v ^ d • 1) * (r' * (w ^ d • 1))) := by
  rw [h, hn, Int.negOnePow_def, mul_comm d, zpow_mul, mul_zpow, mul_zpow, zpow_natCast]
  simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
  ring

end PairOrientation

end StatementNotions.OpenModuli
