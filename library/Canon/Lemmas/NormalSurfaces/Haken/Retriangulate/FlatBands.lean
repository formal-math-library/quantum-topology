/-
The bands about flat discs, on the edges and faces of a tetrahedron.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatSurface
import Canon.Lemmas.NormalSurfaces.Crushing.RimPoint

/-!
# The bands about flat discs

Numbers of triangles and squares, with one type of square at most in each tetrahedron, are those of
flat discs that do not meet.  For a point on an edge the bands about the discs are read from the
number of points on the edge, and for a point in a face from the numbers on its three edges, so the
neighbouring tetrahedra see the same bands.

## Main definitions and results

* `NormalSurfaces.Retriangulate.IsDiscNumbers`: numbers of triangles and squares.
* `NormalSurfaces.Retriangulate.IsDiscNumbers.mem_flatBand_iff_edge`,
  `NormalSurfaces.Retriangulate.IsDiscNumbers.mem_flatBand_transfer`: the bands on edges and faces.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface TetrahedralGluing

namespace NormalSurfaces.Retriangulate

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- Numbers of discs: no octagon and one type of square at most in each tetrahedron. -/
structure IsDiscNumbers (x : τ × Fin 10 → ℕ) : Prop where
  /-- One type of square at most occurs in a tetrahedron. -/
  compatible : IsCompatible x
  /-- No octagon occurs. -/
  octagon : ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0

/-- Each tetrahedron glued to a copy of itself. -/
def copyGluing (τ : Type) : TetrahedralGluing (τ × Bool) where
  partner f := ((f.1.1, !f.1.2), f.2)
  vertexMap _ := 1
  partner_partner f := by simp
  partner_ne f h := by simp [Prod.ext_iff] at h
  vertexMap_self _ := rfl
  vertexMap_partner _ := inv_one.symm

/-- The numbers repeated on the copy solve the matching equations. -/
theorem IsDiscNumbers.isFlatCoordinates (hx : IsDiscNumbers x) :
    IsFlatCoordinates (copyGluing τ) fun q : (τ × Bool) × Fin 10 => x (q.1.1, q.2) where
  matching _ _ := rfl
  compatible t := hx.compatible t.1
  octagon t := hx.octagon t.1

/-- Near different discs are different points. -/
theorem IsDiscNumbers.eq_of_near (hx : IsDiscNumbers x) {t : τ} {k k' : Fin 7} {j j' : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) (hj' : j' < x (t, k'.castLE (by norm_num)))
    {y : stdSimplex ℝ (Fin 4)} (h : |discLevel x t k y - (j + 1)| < 1 / 2)
    (h' : |discLevel x t k' y - (j' + 1)| < 1 / 2) : k = k' ∧ j = j' :=
  hx.isFlatCoordinates.eq_of_near (t := (t, false)) hj hj' h h'

/-! ### Bands on edges and faces -/

variable {t : τ}

/-- **On an edge the bands are round the points of the edge.** -/
theorem IsDiscNumbers.mem_flatBand_iff_edge (hx : IsDiscNumbers x) {R : Set ℝ}
    (hneg : ∀ r ∈ R, -r ∈ R) (hsmall : ∀ r ∈ R, |r| < 1 / 2) {b c : Fin 4} (hbc : b ≠ c)
    {y : stdSimplex ℝ (Fin 4)} (hy : ∀ a, a ≠ b → a ≠ c → (y : Fin 4 → ℝ) a = 0) :
    y ∈ flatBand x t R ↔
      ∃ i, i + 1 < edgeGaps x t b c ∧ (y : Fin 4 → ℝ) c * edgeGaps x t b c - (i + 1) ∈ R := by
  obtain ⟨a, hab, hac⟩ := (by decide : ∀ b c : Fin 4, ∃ a, a ≠ b ∧ a ≠ c) b c
  have hiff := hx.isFlatCoordinates.mem_flatBand_iff_face (t := (t, false)) hneg hsmall
    (hy a hab hac)
  refine hiff.trans ?_
  have hN := edgeGaps_eq_arcSum (x := x) (t := t) hbc hab hac
  have hlev : ∀ d, cornerLevel x t d y = (y : Fin 4 → ℝ) b * edgeGaps x t d b +
      (y : Fin 4 → ℝ) c * edgeGaps x t d c := fun d => by
    rw [cornerLevel, ← Finset.sum_pair (f := fun i => (y : Fin 4 → ℝ) i * edgeGaps x t d i) hbc]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hy i hi.1 hi.2]
  have hsum : (y : Fin 4 → ℝ) b + (y : Fin 4 → ℝ) c = 1 := by
    rw [← coord_sum y, ← Finset.sum_pair hbc]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hy i hi.1 hi.2
  have hsymm : edgeGaps x t c b = edgeGaps x t b c := by
    rw [edgeGaps_eq_arcSum hbc.symm hac hab, hN]; omega
  set N := edgeGaps x t b c
  constructor
  · rintro ⟨d, hda, i, hi, hR⟩
    change i < arcSum x (t, a) d at hi
    change cornerLevel x t d y - (i + 1) ∈ R at hR
    rw [hlev] at hR
    rcases eq_or_ne d b with rfl | hdb
    · refine ⟨i, by omega, ?_⟩
      simpa [edgeGaps_self] using hR
    rcases eq_or_ne d c with rfl | hdc
    · refine ⟨N - 2 - i, by omega, ?_⟩
      have e : ((N - 2 - i : ℕ) : ℝ) = N - 2 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
      rw [e]
      simp only [edgeGaps_self, hsymm, Nat.cast_zero, mul_zero, add_zero] at hR
      convert hneg _ hR using 1
      rw [show (y : Fin 4 → ℝ) b = 1 - (y : Fin 4 → ℝ) d by linarith]
      ring
    · -- the third corner of the face is far from the edge
      exfalso
      have hd : ∀ e, (e = b ∨ e = c) → (arcSum x (t, a) d : ℝ) + 1 ≤ edgeGaps x t d e := by
        rintro e (rfl | rfl)
        · rw [edgeGaps_eq_arcSum hdb hda.symm hab]; push_cast
          linarith [(Nat.cast_nonneg (arcSum x (t, a) e) : (0 : ℝ) ≤ _)]
        · rw [edgeGaps_eq_arcSum hdc hda.symm hac]; push_cast
          linarith [(Nat.cast_nonneg (arcSum x (t, a) e) : (0 : ℝ) ≤ _)]
      have hle : (arcSum x (t, a) d : ℝ) + 1 ≤
          (y : Fin 4 → ℝ) b * edgeGaps x t d b + (y : Fin 4 → ℝ) c * edgeGaps x t d c := by
        nlinarith [hd b (Or.inl rfl), hd c (Or.inr rfl), coord_nonneg y b, coord_nonneg y c]
      have hi' : (i : ℝ) + 1 ≤ arcSum x (t, a) d := by exact_mod_cast hi
      linarith [(abs_lt.1 (hsmall _ hR)).2]
  · rintro ⟨i, hi, hR⟩
    by_cases hib : i < arcSum x (t, a) b
    · refine ⟨b, hab.symm, i, hib, ?_⟩
      change cornerLevel x t b y - (i + 1) ∈ R
      rw [hlev]
      simpa [edgeGaps_self] using hR
    · refine ⟨c, hac.symm, N - 2 - i, show _ < arcSum x (t, a) c by omega, ?_⟩
      change cornerLevel x t c y - ((N - 2 - i : ℕ) + 1) ∈ R
      have e : ((N - 2 - i : ℕ) : ℝ) = N - 2 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
      rw [e, hlev, edgeGaps_self, hsymm]
      convert hneg _ hR using 1
      rw [show (y : Fin 4 → ℝ) b = 1 - (y : Fin 4 → ℝ) c by linarith]
      push_cast
      ring

/-- **The bands in a face are read from the numbers on its edges.** -/
theorem IsDiscNumbers.mem_flatBand_transfer (hx : IsDiscNumbers x) {R : Set ℝ}
    (hneg : ∀ r ∈ R, -r ∈ R) (hsmall : ∀ r ∈ R, |r| < 1 / 2) {u : τ} {a : Fin 4}
    (σ : Equiv.Perm (Fin 4)) {y y' : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) a = 0) (hy' : ∀ b, (y' : Fin 4 → ℝ) (σ b) = (y : Fin 4 → ℝ) b)
    (hgaps : ∀ b c, b ≠ a → c ≠ a → edgeGaps x u (σ b) (σ c) = edgeGaps x t b c) :
    y' ∈ flatBand x u R ↔ y ∈ flatBand x t R := by
  have harc : ∀ b, b ≠ a → arcSum x (u, σ a) (σ b) = arcSum x (t, a) b := by
    intro b hb
    obtain ⟨c, d, hcb, hdb, hcd, hca, hda⟩ := (by decide : ∀ a b : Fin 4, a ≠ b →
      ∃ c d, c ≠ b ∧ d ≠ b ∧ c ≠ d ∧ c ≠ a ∧ d ≠ a) a b hb.symm
    have e := fun {b c : Fin 4} (h1 : b ≠ c) (h2 : a ≠ b) (h3 : a ≠ c) => show
        arcSum x (u, σ a) (σ b) + arcSum x (u, σ a) (σ c) =
          arcSum x (t, a) b + arcSum x (t, a) c by
      have h := hgaps b c h2.symm h3.symm
      rw [edgeGaps_eq_arcSum (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h3),
        edgeGaps_eq_arcSum h1 h2 h3] at h
      omega
    have e1 := e hcb.symm hb.symm hca.symm
    have e2 := e hdb.symm hb.symm hda.symm
    have e3 := e hcd hca.symm hda.symm
    omega
  have hlev : ∀ b, b ≠ a → cornerLevel x u (σ b) y' = cornerLevel x t b y := by
    intro b hb
    rw [cornerLevel, cornerLevel, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases eq_or_ne c a with rfl | hc
    · simp [hy', hy]
    · rw [hy', hgaps b c hb hc]
  have h1 := hx.isFlatCoordinates.mem_flatBand_iff_face (t := (u, false)) hneg hsmall
    (show (y' : Fin 4 → ℝ) (σ a) = 0 by rw [hy', hy])
  have h2 := hx.isFlatCoordinates.mem_flatBand_iff_face (t := (t, false)) hneg hsmall hy
  refine h1.trans (Iff.trans ?_ h2.symm)
  constructor
  · rintro ⟨b', hb', i, hi, hR⟩
    obtain ⟨b, rfl⟩ := σ.surjective b'
    have hb : b ≠ a := fun h => hb' (congrArg σ h)
    change cornerLevel x u (σ b) y' - (i + 1) ∈ R at hR
    change i < arcSum x (u, σ a) (σ b) at hi
    exact ⟨b, hb, i, (harc b hb ▸ hi : _), (hlev b hb ▸ hR : _)⟩
  · rintro ⟨b, hb, i, hi, hR⟩
    change cornerLevel x t b y - (i + 1) ∈ R at hR
    change i < arcSum x (t, a) b at hi
    refine ⟨σ b, σ.injective.ne hb, i, show i < arcSum x (u, σ a) (σ b) from ?_,
      show cornerLevel x u (σ b) y' - (i + 1) ∈ R from ?_⟩
    · rwa [harc b hb]
    · rwa [hlev b hb]

/-- The symmetric small sets of the bands. -/
theorem band_symm_small {c : ℝ} (hc : c < 1 / 2) :
    (∀ r ∈ {r : ℝ | |r| < c}, -r ∈ {r : ℝ | |r| < c}) ∧
      (∀ r ∈ {r : ℝ | |r| < c}, |r| < 1 / 2) ∧
      (∀ r ∈ {r : ℝ | |r| ≤ c}, -r ∈ {r : ℝ | |r| ≤ c}) ∧
      ∀ r ∈ {r : ℝ | |r| ≤ c}, |r| < 1 / 2 :=
  ⟨fun r hr => by simpa using hr, fun r hr => hr.trans hc, fun r hr => by simpa using hr,
    fun r hr => lt_of_le_of_lt hr hc⟩

/-- A vertex is in no small band. -/
theorem IsDiscNumbers.notMem_flatBand_vertex (hx : IsDiscNumbers x) {R : Set ℝ}
    (hneg : ∀ r ∈ R, -r ∈ R) (hsmall : ∀ r ∈ R, |r| < 1 / 2) {t : τ} {b : Fin 4}
    {y : stdSimplex ℝ (Fin 4)} (hy : ∀ a, a ≠ b → (y : Fin 4 → ℝ) a = 0) :
    y ∉ flatBand x t R := by
  obtain ⟨c, hc⟩ := exists_ne b
  rw [hx.mem_flatBand_iff_edge hneg hsmall hc.symm fun a ha _ => hy a ha]
  rintro ⟨i, -, hR⟩
  rw [hy c hc, zero_mul] at hR
  have := (abs_lt.1 (hsmall _ hR)).1
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  linarith

end NormalSurfaces.Retriangulate
