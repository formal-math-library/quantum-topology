/-
Walker's invariant on a triangle of fillings of a knot exterior.
-/
import Canon.Lemmas.Casson.WalkerData
import Canon.Lemmas.FloerTheory.SlopeFillings.Order
import Canon.Lemmas.Walker.TriangleRelation

/-!
# Walker's invariant on a triangle of fillings

Let `a`, `b` be slopes of a knot with `⟨a, b⟩ = 1`.  Where the fillings of the knot exterior along
`a`, `b` and `a + b` are rational homology spheres, their Walker invariants, weighted with the
orders of the first homology groups, satisfy a linear relation.  Neither the Alexander polynomial of
the knot nor any Dedekind sum is left in it.

## Main results

* `ComparisonTheorems.Walker.surgeryJump_triangle`: the relation of the right-hand sides of Walker's
  surgery formula.
* `ComparisonTheorems.Walker.walker_triangle`: the relation of the invariants.
-/

open scoped Manifold
open Casson.IsWalkerInvariant Manifold3

noncomputable section

namespace ComparisonTheorems.Walker

/-- **Walker's surgery formula on a triangle of slopes.**  Weighted with the intersection numbers
with the rational longitude, the jumps for `a`, `b` and `a + b` satisfy a linear relation. -/
theorem surgeryJump_triangle {x y a b : ℤ × ℤ} {δ : ℕ} (hδ : δ ≠ 0) (Γ : ℚ)
    (hxy : bracket x y = 1) (hab : bracket a b = 1) (hμ : bracket (1, 0) y ≠ 0)
    (ha : bracket a y ≠ 0) (hb : bracket b y ≠ 0) (hc : bracket a y + bracket b y ≠ 0) :
    ((bracket a y : ℚ) + bracket b y) * surgeryJump x y (a + b) δ Γ =
      bracket a y * surgeryJump x y a δ Γ + bracket b y * surgeryJump x y b δ Γ +
        ((bracket a y : ℚ) * Int.sign (bracket a y * (bracket a y + bracket b y)) -
          bracket b y * Int.sign (bracket b y * (bracket a y + bracket b y))) / 4 -
        ((bracket a y : ℚ) - bracket b y) / 12 := by
  have key := bracket_mul_signedDedekindSum_add hxy hab ha hb hc
  have h1 : bracket (a + b) y = bracket a y + bracket b y := by
    simp only [bracket, Prod.fst_add, Prod.snd_add]; ring
  have h2 : bracket (1, 0) (a + b) = bracket (1, 0) a + bracket (1, 0) b := by
    simp only [bracket, Prod.fst_add, Prod.snd_add]; ring
  simp only [surgeryJump, h1, h2]
  have hδ' : (δ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hδ
  have hμ' : (bracket (1, 0) y : ℚ) ≠ 0 := Int.cast_ne_zero.2 hμ
  have ha' : (bracket a y : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have hb' : (bracket b y : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
  have hc' : (bracket a y : ℚ) + bracket b y ≠ 0 := by exact_mod_cast hc
  have e : ∀ (m r : ℚ), r ≠ 0 → r * (m / (((δ : ℚ) * bracket (1, 0) y) * ((δ : ℚ) * r))) =
      m / ((δ : ℚ) ^ 2 * bracket (1, 0) y) := fun m r hr => by field_simp
  have ea := e (bracket (1, 0) a) _ ha'
  have eb := e (bracket (1, 0) b) _ hb'
  have ec := e (bracket (1, 0) a + bracket (1, 0) b) _ hc'
  push_cast
  linear_combination key + (((δ : ℚ) ^ 2 - 1) / 12 + Γ) * (ec - ea - eb)

/-- **Walker's invariant on a triangle of fillings.**  Let `K` be a knot with a tube in a rational
homology sphere `M`, let `a`, `b` be slopes with `⟨a, b⟩ = 1`, and let the fillings `A`, `B`, `C` of
its exterior along `a`, `b` and `a + b` be rational homology spheres.  Let `u`, `v` be integers with
`|H₁(A)| = |u|`, `|H₁(B)| = |v|` and `|H₁(C)| = |u + v|`; there are some, since the order is linear
in the slope up to sign.  Then
`(u + v) λ(C) = u λ(A) + v λ(B) + (u sgn (u (u + v)) - v sgn (v (u + v))) / 4 - (u - v) / 12`,
so that `|H₁(C)| λ(C) = |H₁(A)| λ(A) + |H₁(B)| λ(B) + (|H₁(A)| - |H₁(B)|) / 6` when `u` and `v` are
positive. -/
theorem walker_triangle
    {lam : ∀ M : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → ℚ} (h : Casson.IsWalkerInvariant lam)
    {M A B C : BordismB.ClosedOrientedManifold 3}
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (hA : IsRationalHomologySphere (𝓡 3) A.carrier)
    (hB : IsRationalHomologySphere (𝓡 3) B.carrier)
    (hC : IsRationalHomologySphere (𝓡 3) C.carrier)
    {K : Knot.Link (𝓡 3) M.carrier 1} {T : Knot.Tube K} {a b : ℤ × ℤ} (hab : bracket a b = 1)
    (ha : IsOrientedDehnSurgery M.orientation T (fun _ => a.1) (fun _ => a.2) A.orientation)
    (hb : IsOrientedDehnSurgery M.orientation T (fun _ => b.1) (fun _ => b.2) B.orientation)
    (hc : IsOrientedDehnSurgery M.orientation T (fun _ => (a + b).1) (fun _ => (a + b).2)
      C.orientation)
    {u v : ℤ} (hu : u.natAbs = firstHomologyOrder A.carrier)
    (hv : v.natAbs = firstHomologyOrder B.carrier)
    (huv : (u + v).natAbs = firstHomologyOrder C.carrier) :
    ((u : ℚ) + v) * lam C hC = u * lam A hA + v * lam B hB +
      ((u : ℚ) * Int.sign (u * (u + v)) - v * Int.sign (v * (u + v))) / 4 - ((u : ℚ) - v) / 12 := by
  obtain ⟨x, y, δ, φ, hφ, Δ, hl, hΔ⟩ := exists_data M.orientation hM T
  have jA := h.2.2.1 M A hM hA K T a x y δ φ hφ Δ ha hl hΔ
  have jB := h.2.2.1 M B hM hB K T b x y δ φ hφ Δ hb hl hΔ
  have jC := h.2.2.1 M C hM hC K T (a + b) x y δ φ hφ Δ hc hl hΔ
  obtain ⟨d, hd, hfill⟩ := FloerTheory.SlopeFillings.exists_slopeOrder hM ha.2.1
  have hxy : bracket x y = 1 := hl.1
  -- the rational longitude has order zero, so the order is a multiple of `⟨·, y⟩`
  have hy : d y = 0 := by
    obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery M T ha.2.1 (p := fun _ => y.1)
      (q := fun _ => y.2) fun _ =>
        ⟨-x.2, x.1, by simp only [bracket] at hxy; linear_combination hxy⟩
    have := hM.2.2.2.2.1
    have : PathConnectedSpace M.carrier :=
      ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) _
    have := T.pathConnectedSpace_complement_of_pathConnectedSpace
    have := hN.pathConnectedSpace
    have h1 := (hfill y.1 y.2 N hN).1
    rw [hN.firstHomologyOrder_eq_index (T.torusLoop 0 y.1 y.2) fun t => T.coe_torusLoop 0 _ _ t,
      T.fromPath_torusLoop 0 y.1 y.2] at h1
    have hinf : Infinite (Additive (Abelianization
        (FundamentalGroup K.complement (T.basePoint 0)))) :=
      Infinite.of_surjective (fun g => Abelianization.lift φ g.toMul) fun n =>
        (hφ n).imp' (fun g => Additive.ofMul (Abelianization.of g)) fun g hg => by simpa using hg
    have h2 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (torusClass T y))
    rw [Nat.card_zmultiples, hl.2.2, Nat.card_eq_zero_of_infinite] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_left hl.2.1.ne'
    exact Int.natAbs_eq_zero.1 (h1.symm.trans h3)
  have hds : ∀ s : ℤ × ℤ, d s = bracket s y * d x := fun s => by
    have hs : s = bracket s y • x + bracket x s • y := by
      simp only [bracket] at hxy ⊢
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination -s.1 * hxy
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination -s.2 * hxy
    conv_lhs => rw [hs, map_add, map_zsmul, map_zsmul, hy, smul_zero, add_zero, smul_eq_mul]
  have hne : ∀ {N : BordismB.ClosedOrientedManifold 3},
      IsRationalHomologySphere (𝓡 3) N.carrier → firstHomologyOrder N.carrier ≠ 0 := fun hN => by
    have := hN.2.2.2.2.2
    exact Nat.card_pos.ne'
  have h1 : bracket (a + b) y = bracket a y + bracket b y := by
    simp only [bracket, Prod.fst_add, Prod.snd_add]; ring
  have hμ : bracket (1, 0) y ≠ 0 := fun h0 => hne hM (by rw [← hd, hds, h0, zero_mul]; rfl)
  have eA := hu.trans (hfill _ _ A ha).1
  have eB := hv.trans (hfill _ _ B hb).1
  have eC := huv.trans (hfill _ _ C hc).1
  rw [show ((a.1, a.2) : ℤ × ℤ) = a from rfl, hds] at eA
  rw [show ((b.1, b.2) : ℤ × ℤ) = b from rfl, hds] at eB
  rw [show (((a + b).1, (a + b).2) : ℤ × ℤ) = a + b from rfl, hds, h1] at eC
  have hu0 : u ≠ 0 := Int.natAbs_ne_zero.1 (hu ▸ hne hA)
  have hv0 : v ≠ 0 := Int.natAbs_ne_zero.1 (hv ▸ hne hB)
  have hw0 : u + v ≠ 0 := Int.natAbs_ne_zero.1 (huv ▸ hne hC)
  obtain ⟨r, hr, rfl, rfl⟩ : ∃ r : ℤ, r ≠ 0 ∧ u = r * bracket a y ∧ v = r * bracket b y := by
    have sA := Int.natAbs_eq_iff_mul_self_eq.1 eA
    have sB := Int.natAbs_eq_iff_mul_self_eq.1 eB
    have sC := Int.natAbs_eq_iff_mul_self_eq.1 eC
    have hx : d x ≠ 0 := fun h0 => hu0 (by simpa [h0] using eA)
    have hAB : u * v = bracket a y * d x * (bracket b y * d x) := by
      linarith [show (u + v) * (u + v) = u * u + v * v + 2 * (u * v) by ring,
        show (bracket a y + bracket b y) * d x * ((bracket a y + bracket b y) * d x) =
          bracket a y * d x * (bracket a y * d x) + bracket b y * d x * (bracket b y * d x) +
            2 * (bracket a y * d x * (bracket b y * d x)) by ring]
    rcases Int.natAbs_eq_natAbs_iff.1 eA with e | e
    · exact ⟨d x, hx, by rw [e, mul_comm], mul_left_cancel₀ hu0 (by rw [hAB, ← e]; ring)⟩
    · refine ⟨-d x, neg_ne_zero.2 hx, by rw [e]; ring, mul_left_cancel₀ hu0 ?_⟩
      rw [hAB, e]
      ring
  have hα : bracket a y ≠ 0 := right_ne_zero_of_mul hu0
  have hβ : bracket b y ≠ 0 := right_ne_zero_of_mul hv0
  have hγ : bracket a y + bracket b y ≠ 0 :=
    right_ne_zero_of_mul (a := r) (by rwa [mul_add])
  have hsign : ∀ z w : ℤ, Int.sign (r * z * (r * z + r * w)) = Int.sign (z * (z + w)) :=
    fun z w => by
      rw [show r * z * (r * z + r * w) = r * r * (z * (z + w)) by ring, Int.sign_mul,
        Int.sign_eq_one_of_pos (mul_self_pos.2 hr), one_mul]
  have key := surgeryJump_triangle hl.2.1.ne' (gamma Δ) hxy hab hμ hα hβ hγ
  rw [← jA, ← jB, ← jC] at key
  rw [hsign, add_comm (r * bracket a y), hsign, add_comm (bracket b y)]
  push_cast
  linear_combination (r : ℚ) * key

end ComparisonTheorems.Walker
