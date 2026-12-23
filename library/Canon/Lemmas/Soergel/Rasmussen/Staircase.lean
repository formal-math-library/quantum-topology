import Canon.Lemmas.Soergel.Rasmussen.Bigraded
import Canon.Lemmas.Soergel.Rasmussen.ExteriorDegree
import Canon.Lemmas.Soergel.Rasmussen.GradedPreimage

/-!
# The homology of the filtered complex of a concentrated complex of bimodules

Let `M` be a complex of graded bimodules on `n` strands that is balanced for the exponent
`N + 1`. Its Koszul chains carry three anticommuting operators: the Koszul differential `∂` of
Hochschild homology, which lowers the exterior degree by one, the exterior multiplication
`dMinus N` by the operators `π_i`, which raises it by one, and the signed differential
`vertSigned` of `M`, which preserves it. Two homologies are built from them:

* the homology of the differential induced by `dTotal N = dMinus N + vertSigned` on the homology
  of `∂` (the homology of the bigraded filtered complex `M.rasBFC N h t₀ u₀ q₀`);
* the homology of the differential induced by `vertSigned` on the cohomology of
  `dKR N = ∂ + dMinus N` (`M.totalHomology N s b`).

When the homology of `dMinus N` on the homology of `∂` is concentrated in the top exterior
degree `n` (`M.IsConcentrated N`), both are the homology of the *top row*: the cycles of `∂`
supported on the set of all the variables, modulo the exterior products of the cycles of `∂`
supported on the sets of all the variables but one, with the differential induced by
`vertSigned`. For the first homology a class is sent to its component of the top exterior
degree; for the second a cycle of the top row is a cycle of `dKR N`.

## Main statements

* `Soergel.BimoduleComplex.IsConcentrated.exists_sub_dKR_eq_zero`,
  `Soergel.BimoduleComplex.IsConcentrated.exists_sub_dTotal_mem_range`: the two staircases, from
  the inductions of `Canon.Lemmas.Homology.Staircase`.
* `Soergel.BimoduleComplex.topCycles`, `Soergel.BimoduleComplex.topBoundaries`: the top row.
* `Soergel.BimoduleComplex.IsConcentrated.nonempty_top_equiv_totalHomology`: the top row
  computes the homology of the cohomologies of `dKR N`.
* `Soergel.BimoduleComplex.IsConcentrated.nonempty_homologyN_equiv_top`: the top row computes
  the homology of the induced differential.
* `Soergel.BimoduleComplex.IsConcentrated.nonempty_homology_rasBFC_equiv_totalHomology`: the
  homology of `M.rasBFC N h t₀ u₀ q₀` in bidegree `(i, j)` is
  `M.totalHomology N (j + u₀ + (N + 1) n) (i + t₀ - n)`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (N : ℕ)

variable {M N}

/-! ### The pieces of the chains and the exterior degree -/

/-- The chains of exterior degree `c` and internal degree `s + (N - 1) c` have degree `s` for
the grading of `dKR N`. -/
theorem koszulChains_le_totalPiece {c g b s : ℤ} (hg : g = s + ((N : ℤ) - 1) * c) :
    M.koszulChains c g b ≤ M.totalPiece N s b := by
  intro z hz I
  rw [mem_koszulChains] at hz
  by_cases hI : (I.card : ℤ) = c
  · rw [hI, ← hg]
    exact (hz I).1 hI
  · rw [(hz I).2 hI]
    exact zero_mem _

/-- The chains of exterior degree `c` and bidegree `(u + 2 N c, t - c)` have total degree `t`
and weight `u`. -/
theorem koszulChains_le_chainPiece_zero {c g b t u : ℤ} (hg : g = u + 2 * (N : ℤ) * c)
    (hb : b = t - c) : M.koszulChains c g b ≤ M.chainPiece N t u 0 := by
  intro z hz I
  rw [mem_koszulChains] at hz
  refine ⟨?_, fun hI => absurd hI (by have : (0 : ℤ) ≤ I.card := Int.natCast_nonneg _; omega)⟩
  by_cases hI : (I.card : ℤ) = c
  · rw [hI, ← hg, ← hb]
    exact (hz I).1 hI
  · rw [(hz I).2 hI]
    exact zero_mem _

/-- The components of a chain of degree `s` for the grading of `dKR N` have degree `s`. -/
theorem koszulComp_mem_totalPiece {s b : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.totalPiece N s b) (c : ℤ) : koszulComp k c f ∈ M.totalPiece N s b := by
  intro I
  rw [koszulComp_apply]
  split_ifs
  · exact hf I
  · exact zero_mem _

/-- The components of a chain of a piece of the chains lie in that piece. -/
theorem koszulComp_mem_chainPiece {t u q : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.chainPiece N t u q) (c : ℤ) : koszulComp k c f ∈ M.chainPiece N t u q := by
  intro I
  rw [koszulComp_apply]
  split_ifs
  · exact hf I
  · exact ⟨zero_mem _, fun _ => rfl⟩

/-- The component of exterior degree `c` of a chain of degree `s` for the grading of `dKR N`
has internal degree `s + (N - 1) c`. -/
theorem koszulComp_mem_koszulChains_of_mem_totalPiece {s b : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.totalPiece N s b) (c : ℤ) :
    koszulComp k c f ∈ M.koszulChains c (s + ((N : ℤ) - 1) * c) b := by
  rw [mem_koszulChains]
  intro I
  refine ⟨fun hI => ?_, fun hI => koszulComp_apply_of_ne f hI⟩
  rw [koszulComp_apply, if_pos hI, ← hI]
  exact hf I

/-- The component of exterior degree `c` of a chain of total degree `t` and weight `u` has
bidegree `(u + 2 N c, t - c)`. -/
theorem koszulComp_mem_koszulChains_of_mem_chainPiece {t u q : ℤ}
    {f : Finset (Fin n) → M.carrier} (hf : f ∈ M.chainPiece N t u q) (c : ℤ) :
    koszulComp k c f ∈ M.koszulChains c (u + 2 * (N : ℤ) * c) (t - c) := by
  rw [mem_koszulChains]
  intro I
  refine ⟨fun hI => ?_, fun hI => koszulComp_apply_of_ne f hI⟩
  rw [koszulComp_apply, if_pos hI, ← hI]
  exact (hf I).1

/-- The components of a cycle of the Koszul differential are cycles. -/
theorem koszulComp_mem_hochschildCycles {t u q : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.chainPiece N t u q) (hf0 : M.hochschildDiff f = 0) (c : ℤ) :
    koszulComp k c f ∈ M.hochschildCycles c (u + 2 * (N : ℤ) * c) (t - c) :=
  Submodule.mem_inf.mpr ⟨koszulComp_mem_koszulChains_of_mem_chainPiece hf c,
    LinearMap.mem_ker.mpr (by rw [M.hochschildDiff_koszulComp, hf0, map_zero])⟩

/-- A chain of exterior degree `c` vanishes at the sets of another number of variables. -/
theorem eq_zero_of_mem_koszulChains {c g b : ℤ} {z : Finset (Fin n) → M.carrier}
    (hz : z ∈ M.koszulChains c g b) (I : Finset (Fin n)) (hI : (I.card : ℤ) ≠ c) : z I = 0 :=
  ((M.mem_koszulChains.mp hz) I).2 hI

/-- On a cycle of the Koszul differential, `dKR N` is the exterior multiplication. -/
theorem dKR_eq_dMinus {y : Finset (Fin n) → M.carrier} (hy : M.hochschildDiff y = 0) :
    M.dKR N y = M.dMinus N y := by
  rw [dKR, LinearMap.add_apply, hy, zero_add]

/-- The signed differential vanishes where the chain does. -/
theorem vertSigned_apply_eq_zero {v : Finset (Fin n) → M.carrier} {I : Finset (Fin n)}
    (hv : v I = 0) : M.vertSigned v I = 0 := by
  rw [vertSigned_apply, hv, map_zero, smul_zero]

/-! ### The two staircases -/

/-- **Removing the components of low exterior degree.** In a concentrated balanced complex, a
chain `x` of degree `s` whose image under `dKR N` vanishes at the sets of at most `κ` variables
differs by a boundary of `dKR N` from a chain that vanishes at the sets of less than `κ`
variables. -/
theorem IsConcentrated.exists_sub_dKR_eq_zero (hM : M.IsConcentrated N) (h : M.IsBalanced N)
    {s b : ℤ} {κ : ℕ} (hκ : κ ≤ n) {x : Finset (Fin n) → M.carrier}
    (hx : x ∈ M.totalPiece N s b) (hDx : ∀ I : Finset (Fin n), I.card ≤ κ → M.dKR N x I = 0) :
    ∃ v ∈ M.totalPiece N (s - (N + 1)) b,
      ∀ I : Finset (Fin n), I.card < κ → (x - M.dKR N v) I = 0 := by
  obtain ⟨v, hv, hvκ⟩ := (isBoundedGrading_koszulComp (k := k) (n := n)
      (V := M.carrier)).exists_forall_pr_sub_eq_zero
    (D₁ := M.hochschildDiff) (D₂ := M.dMinus N)
    M.hochschildDiff_koszulComp_succ M.hochschildDiff_koszulComp_zero
    (M.dMinus_koszulComp_succ N) M.hochschildDiff_hochschildDiff (M.dMinus_dMinus N)
    (fun x => eq_neg_of_add_eq_zero_left (M.hochschildDiff_dMinus N h x))
    (T := M.totalPiece N s b) (T' := M.totalPiece N (s - (N + 1)) b)
    (fun c x hx => koszulComp_mem_totalPiece hx c) (fun c x hx => koszulComp_mem_totalPiece hx c)
    (fun x hx => by
      have := M.hochschildDiff_mem_totalPiece N hx
      rwa [sub_add_cancel] at this)
    (fun x hx => by
      have := M.dMinus_mem_totalPiece N hx
      rwa [sub_add_cancel] at this)
    (fun c hc x hx hxc hx0 hxr => by
      have hx' := koszulComp_mem_koszulChains_of_mem_totalPiece hx (c : ℤ)
      rw [hxc] at hx'
      obtain ⟨y, hy, u, hu, hy0, hxyu⟩ := M.exists_mem_koszulChains_of_forall N
        ((M.isConcentrated_iff N).mp hM c hc) hx' hx0 hxr
      exact ⟨y, koszulChains_le_totalPiece (by ring) hy, u,
        koszulChains_le_totalPiece (by ring) hu, hy0, hxyu⟩)
    hκ hx (fun c hc => koszulComp_eq_zero fun I hI => hDx I (by omega))
  exact ⟨v, hv, fun I hI => by
    have h0 := congrFun (hvκ I.card hI) I
    rwa [koszulComp_apply, if_pos rfl] at h0⟩

/-- **Correcting a chain that is a cycle up to boundaries of the Koszul differential.** In a
concentrated balanced complex, a cycle `r` of the Koszul differential of total degree `t` that
vanishes at the set of all the variables and whose image under `dTotal N` is a boundary of the
Koszul differential differs by such a boundary from the image under `dTotal N` of a cycle of
the Koszul differential, which vanishes at the set of all the variables. -/
theorem IsConcentrated.exists_sub_dTotal_mem_range (hM : M.IsConcentrated N)
    (h : M.IsBalanced N) {t u : ℤ} {r : Finset (Fin n) → M.carrier}
    (hr : r ∈ M.chainPiece N t u 0) (hr0 : M.hochschildDiff r = 0)
    (hr2 : M.dTotal N r ∈ LinearMap.range M.hochschildDiff)
    (hrtop : ∀ I : Finset (Fin n), I.card = n → r I = 0) :
    ∃ g ∈ M.chainPiece N (t - 1) u 0, M.hochschildDiff g = 0 ∧
      (∀ I : Finset (Fin n), I.card = n → g I = 0) ∧
      r - M.dTotal N g ∈ LinearMap.range M.hochschildDiff := by
  obtain ⟨g, hg, hg0, hgtop, hgr⟩ := (isBoundedGrading_koszulComp (k := k) (n := n)
      (V := M.carrier)).exists_sub_mem_range
    (D₁ := M.hochschildDiff) (D₂ := M.dMinus N) (D₀ := M.vertSigned)
    M.hochschildDiff_koszulComp_succ M.hochschildDiff_koszulComp_zero
    (M.dMinus_koszulComp_succ N) (fun c x => M.vertSigned_koszulComp (c : ℤ) x)
    M.hochschildDiff_hochschildDiff (M.dMinus_dMinus N) M.vertSigned_vertSigned
    (fun x => eq_neg_of_add_eq_zero_left (M.hochschildDiff_dMinus N h x))
    (fun x => eq_neg_of_add_eq_zero_left (M.hochschildDiff_vertSigned x))
    (fun x => eq_neg_of_add_eq_zero_left (M.dMinus_vertSigned N x))
    (S := M.chainPiece N (t - 1) u 0) (S' := M.chainPiece N t u 0)
    (fun c x hx => koszulComp_mem_chainPiece hx c) (fun c x hx => koszulComp_mem_chainPiece hx c)
    (fun x hx => by
      have := M.vertSigned_mem_chainPiece N hx
      rwa [sub_add_cancel] at this)
    (fun c hc x hx hxc hx0 hxr => by
      have hx' := koszulComp_mem_koszulChains_of_mem_chainPiece hx (c : ℤ)
      rw [hxc] at hx'
      obtain ⟨y, hy, u', -, hy0, hxyu⟩ := M.exists_mem_koszulChains_of_forall N
        ((M.isConcentrated_iff N).mp hM c hc) hx' hx0 hxr
      exact ⟨y, koszulChains_le_chainPiece_zero (by ring) (by ring) hy, u', hy0, hxyu⟩)
    le_rfl hr hr0 hr2 (fun c hc => koszulComp_eq_zero fun I hI => hrtop I (by
      have h1 : I.card ≤ n := by simpa using Finset.card_le_univ I
      omega))
  refine ⟨g, hg, hg0, fun I hI => ?_, hgr⟩
  have h0 := congrFun (hgtop n (Nat.le_succ n)) I
  rwa [koszulComp_apply, if_pos (by exact_mod_cast hI)] at h0

/-- In a concentrated balanced complex every cycle of `dKR N` of degree `s` is the sum of a
cycle of the Koszul differential supported on the set of all the variables and of a boundary of
`dKR N`. -/
theorem IsConcentrated.exists_top_add_dKR (hM : M.IsConcentrated N) (h : M.IsBalanced N)
    {s b : ℤ} {f : Finset (Fin n) → M.carrier} (hf : f ∈ M.totalPiece N s b)
    (hf0 : M.dKR N f = 0) :
    ∃ v ∈ M.hochschildCycles n (s + ((N : ℤ) - 1) * n) b,
      ∃ x ∈ M.totalPiece N (s - (N + 1)) b, f = v + M.dKR N x := by
  obtain ⟨x, hx, hsupp⟩ := hM.exists_sub_dKR_eq_zero h le_rfl hf (fun I _ => by rw [hf0]; rfl)
  have hv : ∀ I : Finset (Fin n), (I.card : ℤ) ≠ n → (f - M.dKR N x) I = 0 := fun I hI =>
    hsupp I (by
      have h1 : I.card ≤ n := by simpa using Finset.card_le_univ I
      omega)
  have hvp : f - M.dKR N x ∈ M.totalPiece N s b := by
    refine sub_mem hf ?_
    have := M.dKR_mem_totalPiece N hx
    rwa [sub_add_cancel] at this
  refine ⟨f - M.dKR N x, Submodule.mem_inf.mpr ⟨M.mem_koszulChains.mpr fun I =>
    ⟨fun hI => ?_, hv I⟩, LinearMap.mem_ker.mpr ?_⟩, x, hx, by abel⟩
  · have := hvp I
    rwa [hI] at this
  · have h1 : M.dKR N (f - M.dKR N x) = 0 := by rw [map_sub, hf0, M.dKR_dKR N h, sub_zero]
    have h2 : M.hochschildDiff (f - M.dKR N x) + M.dMinus N (f - M.dKR N x) = 0 := h1
    rw [M.dMinus_eq_zero_of_top N hv, add_zero] at h2
    exact h2

/-- In a concentrated balanced complex a chain supported on the set of all the variables that
is a boundary of `dKR N` is the exterior product of a cycle of the Koszul differential
supported on the sets of all the variables but one. -/
theorem IsConcentrated.exists_eq_dMinus_of_eq_dKR (hM : M.IsConcentrated N) (h : M.IsBalanced N)
    {s b : ℤ} {w x : Finset (Fin n) → M.carrier}
    (hw : ∀ I : Finset (Fin n), (I.card : ℤ) ≠ n → w I = 0) (hx : x ∈ M.totalPiece N s b)
    (hwx : w = M.dKR N x) :
    ∃ y ∈ M.hochschildCycles (n - 1) (s + ((N : ℤ) - 1) * (n - 1)) b, w = M.dMinus N y := by
  have hwc : ∀ c' : ℤ, c' ≠ n → koszulComp k c' w = 0 := fun c' hc' =>
    koszulComp_eq_zero fun I hI => hw I (by omega)
  obtain ⟨x, hx, hwx, hsupp⟩ : ∃ x ∈ M.totalPiece N s b, w = M.dKR N x ∧
      ∀ I : Finset (Fin n), (I.card : ℤ) < n - 1 → x I = 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact ⟨x, hx, hwx, fun I hI => absurd hI (by
        have : (0 : ℤ) ≤ I.card := Int.natCast_nonneg _
        omega)⟩
    · obtain ⟨v, hv, hsupp⟩ := hM.exists_sub_dKR_eq_zero h (Nat.sub_le n 1) hx
        (fun I hI => by rw [← hwx]; exact hw I (by omega))
      refine ⟨x - M.dKR N v, sub_mem hx ?_, ?_, fun I hI => hsupp I (by omega)⟩
      · have := M.dKR_mem_totalPiece N hv
        rwa [sub_add_cancel] at this
      · rw [map_sub, M.dKR_dKR N h, sub_zero]
        exact hwx
  refine ⟨koszulComp k ((n : ℤ) - 1) x, Submodule.mem_inf.mpr
    ⟨koszulComp_mem_koszulChains_of_mem_totalPiece hx _, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
  · have h1 := M.koszulComp_dKR N ((n : ℤ) - 1 - 1) x
    rw [← hwx, hwc _ (by omega), sub_add_cancel,
      koszulComp_eq_zero (k := k) (c := (n : ℤ) - 1 - 1 - 1) (f := x)
        (fun I hI => hsupp I (by omega)), map_zero, add_zero] at h1
    exact h1.symm
  · have h1 := M.koszulComp_dKR N (n : ℤ) x
    rw [← hwx, koszulComp_eq_self hw, koszulComp_eq_zero_of_gt (by omega), map_zero,
      zero_add] at h1
    exact h1

/-! ### The top row -/

variable (M N)

/-- The cycles of the complex that computes both homologies of a concentrated complex: the
cycles `v` of the Koszul differential supported on the set of all the variables, of bidegree
`(g, b)`, whose image under the signed differential is the exterior product of a cycle of the
Koszul differential supported on the sets of all the variables but one. -/
def topCycles (g b : ℤ) : Submodule k (Finset (Fin n) → M.carrier) :=
  M.hochschildCycles n g b ⊓
    ((M.hochschildCycles (n - 1) (g - 2 * N) (b + 1)).map (M.dMinus N)).comap M.vertSigned

/-- The boundaries of the complex that computes both homologies of a concentrated complex: the
exterior products of the cycles of the Koszul differential supported on the sets of all the
variables but one, and the images under the signed differential of the cycles supported on the
set of all the variables. -/
def topBoundaries (g b : ℤ) : Submodule k (Finset (Fin n) → M.carrier) :=
  (M.hochschildCycles (n - 1) (g - 2 * N) b).map (M.dMinus N) ⊔
    (M.hochschildCycles n g (b - 1)).map M.vertSigned

variable {M N}

/-- A cycle of the Koszul differential supported on the set of all the variables is a cycle of
`dKR N`. -/
theorem mem_totalCycles_of_top {s b : ℤ} {v : Finset (Fin n) → M.carrier}
    (hv : v ∈ M.hochschildCycles n (s + ((N : ℤ) - 1) * n) b) : v ∈ M.totalCycles N s b :=
  ⟨koszulChains_le_totalPiece rfl (Submodule.mem_inf.mp hv).1, LinearMap.mem_ker.mpr (by
    rw [dKR_eq_dMinus (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hv).2),
      M.dMinus_eq_zero_of_top N (eq_zero_of_mem_koszulChains (Submodule.mem_inf.mp hv).1)])⟩

/-- The exterior product of a cycle of the Koszul differential supported on the sets of all the
variables but one is a boundary of `dKR N`. -/
theorem dMinus_mem_totalBoundaries {s b : ℤ} {y : Finset (Fin n) → M.carrier}
    (hy : y ∈ M.hochschildCycles (n - 1) (s + ((N : ℤ) - 1) * n - 2 * N) b) :
    M.dMinus N y ∈ M.totalBoundaries N s b :=
  ⟨y, koszulChains_le_totalPiece (by ring) (Submodule.mem_inf.mp hy).1,
    dKR_eq_dMinus (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hy).2)⟩

/-- The class of a cycle of `dKR N` is killed by the map induced by the differential exactly
when the signed differential of the cycle is a boundary of `dKR N`. -/
theorem totalMap_mk_eq_zero_iff {s b b' : ℤ} (hb : b + 1 = b') (z : ↥(M.totalCycles N s b)) :
    M.totalMap N s b b' hb (Submodule.Quotient.mk z) = 0 ↔
      M.vertSigned (z : Finset (Fin n) → M.carrier) ∈ M.totalBoundaries N s b' := by
  change (Submodule.Quotient.mk _ : M.totalCohomology N s b') = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  exact Iff.rfl

/-- The class of a cycle of `dKR N` lies in the image of the map induced by the differential
exactly when the cycle differs from the signed differential of a cycle by a boundary. -/
theorem mk_mem_range_totalMap_iff {s b₀ b : ℤ} (hb : b₀ + 1 = b) (z : ↥(M.totalCycles N s b)) :
    (Submodule.Quotient.mk z : M.totalCohomology N s b) ∈ LinearMap.range (M.totalMap N s b₀ b hb) ↔
      ∃ f ∈ M.totalCycles N s b₀,
        (z : Finset (Fin n) → M.carrier) - M.vertSigned f ∈ M.totalBoundaries N s b := by
  constructor
  · rintro ⟨ξ, hξ⟩
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    refine ⟨f, f.2, ?_⟩
    change (Submodule.Quotient.mk _ : M.totalCohomology N s b) = Submodule.Quotient.mk z at hξ
    rw [Submodule.Quotient.eq] at hξ
    have h2 := neg_mem hξ
    rw [neg_sub] at h2
    exact h2
  · rintro ⟨f, hf, hzf⟩
    refine ⟨Submodule.Quotient.mk ⟨f, hf⟩, ?_⟩
    change (Submodule.Quotient.mk _ : M.totalCohomology N s b) = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    have h2 := neg_mem hzf
    rw [neg_sub] at h2
    exact h2

/-- **The homology of the Koszul factorizations of a concentrated complex.** The homology of
the complex formed by the cohomologies of `dKR N` on the terms of a concentrated balanced
complex is computed by the cycles of the Koszul differential supported on the set of all the
variables. -/
theorem IsConcentrated.nonempty_top_equiv_totalHomology (hM : M.IsConcentrated N)
    (h : M.IsBalanced N) {g s : ℤ} (hg : g = s + ((N : ℤ) - 1) * n) (b : ℤ) :
    Nonempty ((↥(M.topCycles N g b) ⧸ (M.topBoundaries N g b).submoduleOf (M.topCycles N g b))
      ≃ₗ[k] M.totalHomology N s b) := by
  subst hg
  obtain ⟨e₁⟩ := Submodule.nonempty_quotient_equiv_of_map
    ((M.topCycles N (s + ((N : ℤ) - 1) * n) b).comap (M.totalCycles N s b).subtype)
    ((M.topBoundaries N (s + ((N : ℤ) - 1) * n) b).comap (M.totalCycles N s b).subtype)
    (M.topCycles N (s + ((N : ℤ) - 1) * n) b) (M.topBoundaries N (s + ((N : ℤ) - 1) * n) b)
    (M.totalCycles N s b).subtype
    (fun z hz => hz) (fun z _ hz => hz) (fun z _ hz => hz)
    (fun z' hz' => ⟨⟨z', mem_totalCycles_of_top (Submodule.mem_inf.mp hz').1⟩, hz', by
      rw [Submodule.subtype_apply, sub_self]
      exact zero_mem _⟩)
  obtain ⟨e₂⟩ := Submodule.nonempty_quotient_equiv_of_map
    ((M.topCycles N (s + ((N : ℤ) - 1) * n) b).comap (M.totalCycles N s b).subtype)
    ((M.topBoundaries N (s + ((N : ℤ) - 1) * n) b).comap (M.totalCycles N s b).subtype)
    (LinearMap.ker (M.totalMap N s b (b + 1) rfl))
    (LinearMap.range (M.totalMap N s (b - 1) b (sub_add_cancel b 1)))
    (Submodule.mkQ ((M.totalBoundaries N s b).submoduleOf (M.totalCycles N s b)))
    (by
      -- cycles go to cycles
      rintro z ⟨-, y, hy, hyz⟩
      have hyz' : M.dMinus N y = M.vertSigned (z : Finset (Fin n) → M.carrier) := hyz
      rw [LinearMap.mem_ker, Submodule.mkQ_apply, totalMap_mk_eq_zero_iff, ← hyz']
      exact dMinus_mem_totalBoundaries hy)
    (by
      -- boundaries go to boundaries
      intro z _ hz
      obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨e, he, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hz
      rw [Submodule.mkQ_apply, mk_mem_range_totalMap_iff]
      refine ⟨e, mem_totalCycles_of_top he, ?_⟩
      have h1 : (z : Finset (Fin n) → M.carrier) - M.vertSigned e = M.dMinus N y := by
        change M.dMinus N y + M.vertSigned e = z at hsum
        rw [← hsum, add_sub_cancel_right]
      rw [h1]
      exact dMinus_mem_totalBoundaries hy)
    (by
      -- a cycle whose class is a boundary is a boundary
      intro z hz hzr
      rw [Submodule.mkQ_apply, mk_mem_range_totalMap_iff] at hzr
      obtain ⟨f', hf', x₀, hx₀, hzf⟩ := hzr
      obtain ⟨v', hv', x'', hx'', hfv⟩ := hM.exists_top_add_dKR h hf'.1 hf'.2
      have hx1 : x₀ - M.vertSigned x'' ∈ M.totalPiece N (s - (N + 1)) b := by
        refine sub_mem hx₀ ?_
        have := M.vertSigned_mem_totalPiece N hx''
        rwa [sub_add_cancel] at this
      have hw : (z : Finset (Fin n) → M.carrier) - M.vertSigned v' =
          M.dKR N (x₀ - M.vertSigned x'') := by
        have h1 := M.vertSigned_dKR N x''
        have h2 : M.vertSigned f' = M.vertSigned v' + M.vertSigned (M.dKR N x'') := by
          rw [hfv, map_add]
        rw [map_sub, hzf, h2, eq_neg_of_add_eq_zero_right h1]
        abel
      have hz1 : (z : Finset (Fin n) → M.carrier) ∈ M.hochschildCycles n _ b :=
        (Submodule.mem_inf.mp hz).1
      have hwtop : ∀ I : Finset (Fin n), (I.card : ℤ) ≠ n →
          ((z : Finset (Fin n) → M.carrier) - M.vertSigned v') I = 0 := fun I hI => by
        rw [Pi.sub_apply, eq_zero_of_mem_koszulChains (Submodule.mem_inf.mp hz1).1 I hI,
          vertSigned_apply_eq_zero
            (eq_zero_of_mem_koszulChains (Submodule.mem_inf.mp hv').1 I hI), sub_zero]
      obtain ⟨y, hy, hwy⟩ := hM.exists_eq_dMinus_of_eq_dKR h hwtop hx1 hw
      have hy' : y ∈ M.hochschildCycles (n - 1) (s + ((N : ℤ) - 1) * n - 2 * N) b := by
        have e : s - ((N : ℤ) + 1) + ((N : ℤ) - 1) * ((n : ℤ) - 1) =
            s + ((N : ℤ) - 1) * n - 2 * N := by ring
        rwa [e] at hy
      have hz' : (z : Finset (Fin n) → M.carrier) = M.dMinus N y + M.vertSigned v' := by
        rw [← hwy, sub_add_cancel]
      change (z : Finset (Fin n) → M.carrier) ∈ M.topBoundaries N _ b
      rw [hz']
      exact Submodule.add_mem_sup ⟨y, hy', rfl⟩ ⟨v', hv', rfl⟩)
    (by
      -- every cycle is reached up to a boundary
      intro ξ hξ
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
      rw [LinearMap.mem_ker, totalMap_mk_eq_zero_iff] at hξ
      obtain ⟨f₁, hf₁, hff⟩ := hξ
      obtain ⟨v, hv, x, hx, hfv⟩ := hM.exists_top_add_dKR h f.2.1 f.2.2
      have hx1 : f₁ + M.vertSigned x ∈ M.totalPiece N (s - (N + 1)) (b + 1) :=
        add_mem hf₁ (M.vertSigned_mem_totalPiece N hx)
      have hw : M.vertSigned v = M.dKR N (f₁ + M.vertSigned x) := by
        have h1 := M.vertSigned_dKR N x
        have h2 : M.vertSigned (f : Finset (Fin n) → M.carrier) =
            M.vertSigned v + M.vertSigned (M.dKR N x) := by rw [hfv, map_add]
        rw [map_add, hff, h2, eq_neg_of_add_eq_zero_right h1]
        abel
      obtain ⟨y, hy, hwy⟩ := hM.exists_eq_dMinus_of_eq_dKR h
        (fun I hI => vertSigned_apply_eq_zero
          (eq_zero_of_mem_koszulChains (Submodule.mem_inf.mp hv).1 I hI)) hx1 hw
      have hy' : y ∈ M.hochschildCycles (n - 1) (s + ((N : ℤ) - 1) * n - 2 * N) (b + 1) := by
        have e : s - ((N : ℤ) + 1) + ((N : ℤ) - 1) * ((n : ℤ) - 1) =
            s + ((N : ℤ) - 1) * n - 2 * N := by ring
        rwa [e] at hy
      refine ⟨⟨v, mem_totalCycles_of_top hv⟩, ⟨hv, y, hy', hwy.symm⟩, ?_⟩
      have h0 : (Submodule.Quotient.mk f : M.totalCohomology N s b) =
          Submodule.mkQ _ (⟨v, mem_totalCycles_of_top hv⟩ : ↥(M.totalCycles N s b)) := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
        change (f : Finset (Fin n) → M.carrier) - v ∈ M.totalBoundaries N s b
        rw [hfv, add_sub_cancel_left]
        exact ⟨x, hx, rfl⟩
      rw [h0, sub_self]
      exact zero_mem _)
  exact ⟨e₁.symm.trans e₂⟩

/-! ### The homology of the induced differential -/

variable (M)

/-- The component of the top exterior degree of a class of the homology of the Koszul
differential: the boundaries have none. -/
def HomologyPlus.top : M.HomologyPlus →ₗ[k] (Finset (Fin n) → M.carrier) :=
  Submodule.liftQ _ (koszulComp k (n : ℤ) ∘ₗ (LinearMap.ker M.hochschildDiff).subtype) (by
    rintro ⟨f, hf⟩ ⟨g, hg⟩
    have hg' : M.hochschildDiff g = f := hg
    rw [LinearMap.mem_ker]
    change koszulComp k (n : ℤ) f = 0
    rw [← hg', M.koszulComp_top_hochschildDiff])

theorem HomologyPlus.top_mk (x : ↥(LinearMap.ker M.hochschildDiff)) :
    HomologyPlus.top M (HomologyPlus.mk M x) =
      koszulComp k (n : ℤ) (x : Finset (Fin n) → M.carrier) :=
  rfl

variable {M}

/-- **The homology of the induced differential of a concentrated complex.** The homology of
the differential induced by `dTotal N` on the homology of the Koszul differential of a
concentrated balanced complex, in total degree `t` and weight `u`, is computed by the cycles of
the Koszul differential supported on the set of all the variables: a class is sent to its
component of the top exterior degree. -/
theorem IsConcentrated.nonempty_homologyN_equiv_top (hM : M.IsConcentrated N)
    (h : M.IsBalanced N) {t u g b : ℤ} (hg : g = u + 2 * (N : ℤ) * n) (hb : b = t - n) :
    Nonempty ((↥(M.filtrationN N t u 0 ⊓ LinearMap.ker (M.differentialN N h)) ⧸
        ((M.filtrationN N (t - 1) u 0).map (M.differentialN N h)).submoduleOf
          (M.filtrationN N t u 0 ⊓ LinearMap.ker (M.differentialN N h))) ≃ₗ[k]
      (↥(M.topCycles N g b) ⧸ (M.topBoundaries N g b).submoduleOf (M.topCycles N g b))) := by
  subst hg hb
  have hker : ∀ {f : Finset (Fin n) → M.carrier} (hf0 : M.hochschildDiff f = 0),
      M.differentialN N h (HomologyPlus.mk M ⟨f, LinearMap.mem_ker.mpr hf0⟩) = 0 ↔
        M.dTotal N f ∈ LinearMap.range M.hochschildDiff := by
    intro f hf0
    rw [differentialN, HomologyPlus.map_mk, HomologyPlus.mk_eq_zero_iff]
  refine Submodule.nonempty_quotient_equiv_of_map _ _ _ _ (HomologyPlus.top M) ?_ ?_ ?_ ?_
  · -- cycles go to cycles
    intro x hx
    obtain ⟨hxF, hxD⟩ := Submodule.mem_inf.mp hx
    obtain ⟨f, hf, hf0, rfl⟩ := (M.mem_filtrationN N).mp hxF
    rw [LinearMap.mem_ker, hker hf0] at hxD
    obtain ⟨e, he⟩ := hxD
    rw [HomologyPlus.top_mk]
    refine Submodule.mem_inf.mpr ⟨koszulComp_mem_hochschildCycles hf hf0 _, ?_⟩
    refine ⟨-koszulComp k ((n : ℤ) - 1) f, ?_, ?_⟩
    · have := koszulComp_mem_hochschildCycles hf hf0 ((n : ℤ) - 1)
      rw [show u + 2 * (N : ℤ) * ((n : ℤ) - 1) = u + 2 * (N : ℤ) * n - 2 * N by ring,
        show t - ((n : ℤ) - 1) = t - n + 1 by ring] at this
      exact neg_mem this
    · have h1 := M.koszulComp_dTotal N (n : ℤ) f
      rw [← he, M.koszulComp_top_hochschildDiff] at h1
      rw [map_neg]
      exact neg_eq_of_add_eq_zero_right h1.symm
  · -- boundaries go to boundaries
    intro x _ hxB
    obtain ⟨x', hx', rfl⟩ := hxB
    obtain ⟨f', hf', hf'0, rfl⟩ := (M.mem_filtrationN N).mp hx'
    rw [differentialN, HomologyPlus.map_mk, HomologyPlus.top_mk]
    change koszulComp k (n : ℤ) (M.dTotal N f') ∈ _
    rw [M.koszulComp_dTotal]
    refine Submodule.add_mem_sup ⟨_, ?_, rfl⟩ ⟨_, ?_, rfl⟩
    · have := koszulComp_mem_hochschildCycles hf' hf'0 ((n : ℤ) - 1)
      rwa [show u + 2 * (N : ℤ) * ((n : ℤ) - 1) = u + 2 * (N : ℤ) * n - 2 * N by ring,
        show t - 1 - ((n : ℤ) - 1) = t - n by ring] at this
    · have := koszulComp_mem_hochschildCycles hf' hf'0 (n : ℤ)
      rwa [show t - 1 - (n : ℤ) = t - n - 1 by ring] at this
  · -- a class whose top component is a boundary is a boundary
    intro x hx hxtop
    obtain ⟨hxF, hxD⟩ := Submodule.mem_inf.mp hx
    obtain ⟨f, hf, hf0, rfl⟩ := (M.mem_filtrationN N).mp hxF
    rw [LinearMap.mem_ker, hker hf0] at hxD
    rw [HomologyPlus.top_mk] at hxtop
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨e, he, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hxtop
    have hsum' : M.dMinus N a + M.vertSigned e = koszulComp k (n : ℤ) f := hsum
    have ha' : a ∈ M.chainPiece N (t - 1) u 0 :=
      koszulChains_le_chainPiece_zero (by ring) (by ring) (Submodule.mem_inf.mp ha).1
    have he' : e ∈ M.chainPiece N (t - 1) u 0 :=
      koszulChains_le_chainPiece_zero (by ring) (by ring) (Submodule.mem_inf.mp he).1
    have ha0 : M.hochschildDiff a = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp ha).2
    have he0 : M.hochschildDiff e = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp he).2
    have hae : M.dTotal N (a + e) ∈ M.chainPiece N t u 0 := by
      have := M.dTotal_mem_chainPiece N (add_mem ha' he')
      rwa [sub_add_cancel] at this
    have hae0 : M.hochschildDiff (M.dTotal N (a + e)) = 0 := by
      have := M.hochschildDiff_dTotal N h (a + e)
      rwa [map_add M.hochschildDiff a e, ha0, he0, add_zero, map_zero, add_zero] at this
    have hrtop : ∀ I : Finset (Fin n), I.card = n → (f - M.dTotal N (a + e)) I = 0 := by
      intro I hI
      have h1 := M.koszulComp_dTotal N (n : ℤ) (a + e)
      have h2 : koszulComp k ((n : ℤ) - 1) (a + e) = a := by
        rw [map_add, koszulComp_eq_self (eq_zero_of_mem_koszulChains (Submodule.mem_inf.mp ha).1),
          koszulComp_eq_zero (fun I hI =>
            eq_zero_of_mem_koszulChains (Submodule.mem_inf.mp he).1 I (by omega)), add_zero]
      have h3 : koszulComp k (n : ℤ) (a + e) = e := by
        rw [map_add, koszulComp_eq_zero (fun I hI =>
            eq_zero_of_mem_koszulChains (Submodule.mem_inf.mp ha).1 I (by omega)),
          koszulComp_eq_self (eq_zero_of_mem_koszulChains (Submodule.mem_inf.mp he).1), zero_add]
      rw [h2, h3, hsum'] at h1
      have h4 := congrFun h1 I
      rw [koszulComp_apply, koszulComp_apply, if_pos (by exact_mod_cast hI),
        if_pos (by exact_mod_cast hI)] at h4
      rw [Pi.sub_apply, h4, sub_self]
    obtain ⟨g, hg, hg0, -, hgr⟩ := hM.exists_sub_dTotal_mem_range h (sub_mem hf hae)
      (by rw [map_sub, hf0, hae0, sub_zero])
      (by rw [map_sub, M.dTotal_dTotal, sub_zero]; exact hxD) hrtop
    have hz0 : M.hochschildDiff (a + e + g) = 0 := by
      rw [map_add, map_add, ha0, he0, hg0, add_zero, add_zero]
    refine ⟨HomologyPlus.mk M ⟨a + e + g, LinearMap.mem_ker.mpr hz0⟩,
      (M.mem_filtrationN N).mpr ⟨_, add_mem (add_mem ha' he') hg, hz0, rfl⟩, ?_⟩
    rw [differentialN, HomologyPlus.map_mk, ← sub_eq_zero, ← map_sub,
      HomologyPlus.mk_eq_zero_iff]
    change M.dTotal N (a + e + g) - f ∈ LinearMap.range M.hochschildDiff
    have e1 : M.dTotal N (a + e + g) - f = -(f - M.dTotal N (a + e) - M.dTotal N g) := by
      rw [map_add (M.dTotal N) (a + e) g]
      abel
    rw [e1]
    exact neg_mem hgr
  · -- every cycle of the top row is the top component of a cycle
    intro v hv
    obtain ⟨hvc, a, ha, hav⟩ := Submodule.mem_inf.mp hv
    have hav' : M.dMinus N a = M.vertSigned v := hav
    have hvs := eq_zero_of_mem_koszulChains (Submodule.mem_inf.mp hvc).1
    have has := eq_zero_of_mem_koszulChains (Submodule.mem_inf.mp ha).1
    have hv0 : M.hochschildDiff v = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hvc).2
    have ha0 : M.hochschildDiff a = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp ha).2
    have hv' : v ∈ M.chainPiece N t u 0 :=
      koszulChains_le_chainPiece_zero rfl rfl (Submodule.mem_inf.mp hvc).1
    have ha' : a ∈ M.chainPiece N t u 0 :=
      koszulChains_le_chainPiece_zero (by ring) (by ring) (Submodule.mem_inf.mp ha).1
    have hr : M.dTotal N (v - a) = -M.vertSigned a := by
      change M.dMinus N (v - a) + M.vertSigned (v - a) = _
      rw [map_sub, map_sub, M.dMinus_eq_zero_of_top N hvs, hav']
      abel
    obtain ⟨g, hg, hg0, hgtop, hgr⟩ := hM.exists_sub_dTotal_mem_range h
      (M.dTotal_mem_chainPiece N (sub_mem hv' ha'))
      (by
        have := M.hochschildDiff_dTotal N h (v - a)
        rwa [map_sub M.hochschildDiff v a, hv0, ha0, sub_zero, map_zero, add_zero] at this)
      (by rw [M.dTotal_dTotal]; exact zero_mem _)
      (fun I hI => by
        rw [hr, Pi.neg_apply, vertSigned_apply_eq_zero (has I (by omega)), neg_zero])
    rw [add_sub_cancel_right] at hg
    have hz0 : M.hochschildDiff (v - a - g) = 0 := by
      rw [map_sub, map_sub, hv0, ha0, hg0, sub_zero, sub_zero]
    refine ⟨HomologyPlus.mk M ⟨v - a - g, LinearMap.mem_ker.mpr hz0⟩, Submodule.mem_inf.mpr
      ⟨(M.mem_filtrationN N).mpr ⟨_, sub_mem (sub_mem hv' ha') hg, hz0, rfl⟩, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, hker hz0, map_sub (M.dTotal N) (v - a) g]
      exact hgr
    · rw [HomologyPlus.top_mk]
      have e1 : koszulComp k (n : ℤ) (v - a - g) = v := by
        rw [map_sub, map_sub, koszulComp_eq_self hvs,
          koszulComp_eq_zero (fun I hI => has I (by omega)),
          koszulComp_eq_zero (fun I hI => hgtop I (by exact_mod_cast hI)), sub_zero, sub_zero]
      rw [e1, sub_self]
      exact zero_mem _

variable (M N)

/-- The union of the steps of the filtration of the homology of the Koszul differential is its
step of index zero. -/
theorem iSup_filtrationN (t u q₀ : ℤ) :
    ⨆ p : ℤ, M.filtrationN N t u (p + q₀) = M.filtrationN N t u 0 := by
  refine le_antisymm (iSup_le fun p => ?_) (le_iSup_of_le (-q₀) (by rw [neg_add_cancel]))
  rcases le_total (p + q₀) 0 with hp | hp
  · rw [M.filtrationN_eq_of_nonpos N t u hp]
  · exact M.filtrationN_le N t u hp

variable {M N}

/-- **The homology of the bigraded filtered complex of a concentrated complex.** For a balanced
complex `M` of bimodules on `n` strands whose Koszul homology is concentrated in the top
exterior degree, the homology of the bigraded filtered complex `M.rasBFC N h t₀ u₀ q₀` in
bidegree `(i, j)` is the homology, in degree `j + u₀ + (N + 1) n` and homological degree
`i + t₀ - n`, of the complex formed by the cohomologies of `dKR N` on the terms of `M`. -/
theorem IsConcentrated.nonempty_homology_rasBFC_equiv_totalHomology (hM : M.IsConcentrated N)
    (h : M.IsBalanced N) (t₀ u₀ q₀ i j : ℤ) :
    Nonempty ((M.rasBFC N h t₀ u₀ q₀).homology i j ≃ₗ[k]
      M.totalHomology N (j + u₀ + ((N : ℤ) + 1) * n) (i + t₀ - n)) := by
  have key : ∀ Z Z' B B' : Submodule k M.HomologyPlus, Z = Z' → B = B' →
      Nonempty ((↥Z ⧸ B.submoduleOf Z) ≃ₗ[k] (↥Z' ⧸ B'.submoduleOf Z')) := by
    rintro Z _ B _ rfl rfl
    exact ⟨LinearEquiv.refl _ _⟩
  obtain ⟨e₀⟩ := key
    ((⨆ p : ℤ, M.filtrationN N (i + t₀) (j + u₀) (p + q₀)) ⊓ LinearMap.ker (M.differentialN N h))
    (M.filtrationN N (i + t₀) (j + u₀) 0 ⊓ LinearMap.ker (M.differentialN N h))
    ((⨆ p : ℤ, M.filtrationN N (i - 1 + t₀) (j + u₀) (p + q₀)).map (M.differentialN N h))
    ((M.filtrationN N (i + t₀ - 1) (j + u₀) 0).map (M.differentialN N h))
    (by rw [M.iSup_filtrationN N])
    (by rw [M.iSup_filtrationN N, show i - 1 + t₀ = i + t₀ - 1 by ring])
  obtain ⟨e₁⟩ := hM.nonempty_homologyN_equiv_top h (t := i + t₀) (u := j + u₀) rfl rfl
  obtain ⟨e₂⟩ := hM.nonempty_top_equiv_totalHomology h
    (g := j + u₀ + 2 * (N : ℤ) * n) (s := j + u₀ + ((N : ℤ) + 1) * n) (by ring) (i + t₀ - n)
  exact ⟨(e₀.trans e₁).trans e₂⟩

end BimoduleComplex

end Soergel
