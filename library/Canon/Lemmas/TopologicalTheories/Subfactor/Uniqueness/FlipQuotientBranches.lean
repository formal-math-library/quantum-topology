import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FlipQuotientSquare
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.UniqueStrand
import Canon.Lemmas.SmallIndexSubfactors.Duality.Click
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.FrameGeneration

/-!
# The two levels below the branches of the quotient with `k = 2`

Facts on frames along the square of the quotient with `k = 2`: all vertices up to depth four but
those of depth one at the level three are reached by one path, so their projections absorb the
levels, the Jones projections below them vanish on the branches, and the vertical edges over the
three vertices of the level two of the row `1` are given by the cells over the vertex of depth
one.

## Main results

* `FarTopology.Subfactor.FlipQuotient.branch_facts`, `dualBranch_facts`: the branches of the rows.
* `FarTopology.Subfactor.FlipQuotient.exists_base_vert`: the vertical edges at the level two.
-/

open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Subfactor.FlipQuotient

open LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

variable (F : RowFrame L 0 flipQuotientGraded.topShape)
  (E : RowFrame L 1 flipQuotientGraded.bottomShape)

/-- The vertices of the row `0` reached by one path. -/
theorem unique_top :
    HasUniqueStrand F (.inr 0) 1 ∧
      (∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 → HasUniqueStrand F (.inl x) 2) ∧
      HasUniqueStrand F (.inr 2) 3 ∧
      ∀ a : Fin 5, a = 3 ∨ a = 4 → HasUniqueStrand F (.inl a) 4 := by
  have h1 : HasUniqueStrand F (.inr 0) 1 :=
    (hasUniqueStrand_base (F := F)).succ (by decide) (by decide)
  have h2 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 → HasUniqueStrand F (.inl x) 2 := fun x hx =>
    h1.succ (by rcases hx with rfl | rfl | rfl <;> decide)
      (by rcases hx with rfl | rfl | rfl <;> decide)
  have h3 : HasUniqueStrand F (.inr 2) 3 :=
    (h2 2 (.inr (.inr rfl))).succ (by decide) (by decide)
  exact ⟨h1, h2, h3, fun a ha => h3.succ (by rcases ha with rfl | rfl <;> decide)
    (by rcases ha with rfl | rfl <;> decide)⟩

/-- The vertices of the row `1` reached by one path. -/
theorem unique_bottom :
    HasUniqueStrand E (.inr 0) 1 ∧
      (∀ u : Fin 8, u = 0 ∨ u = 1 ∨ u = 2 → HasUniqueStrand E (.inl u) 2) ∧
      HasUniqueStrand E (.inr 1) 3 ∧ HasUniqueStrand E (.inr 2) 3 ∧
      ∀ b : Fin 8, b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 → HasUniqueStrand E (.inl b) 4 := by
  have h1 : HasUniqueStrand E (.inr 0) 1 :=
    (hasUniqueStrand_base (F := E)).succ (by decide) (by decide)
  have h2 : ∀ u : Fin 8, u = 0 ∨ u = 1 ∨ u = 2 → HasUniqueStrand E (.inl u) 2 := fun u hu =>
    h1.succ (by rcases hu with rfl | rfl | rfl <;> decide)
      (by rcases hu with rfl | rfl | rfl <;> decide)
  have h31 : HasUniqueStrand E (.inr 1) 3 :=
    (h2 1 (.inr (.inl rfl))).succ (by decide) (by decide)
  have h32 : HasUniqueStrand E (.inr 2) 3 :=
    (h2 2 (.inr (.inr rfl))).succ (by decide) (by decide)
  refine ⟨h1, h2, h31, h32, fun b hb => ?_⟩
  rcases hb with rfl | rfl | rfl | rfl
  exacts [h31.succ (by decide) (by decide), h32.succ (by decide) (by decide),
    h32.succ (by decide) (by decide), h32.succ (by decide) (by decide)]

variable (hd : L.modulus = q4442Modulus)
include hd

/-- The first two levels of the row `0`. -/
theorem top_levels :
    F.proj (.inr 0) 1 = 1 ∧ F.proj (.inl 0) 2 = L.e 1 ∧
      F.proj (.inl 0) 2 + F.proj (.inl 1) 2 + F.proj (.inl 2) 2 = 1 := by
  have hv : flipQuotientGraded.topShape.adj flipQuotientGraded.topShape.base (.inr 0) := by decide
  have hw : flipQuotientGraded.topShape.weight (.inr 0) = L.modulus := by simp [hd]
  refine ⟨F.proj_one_eq_one hv hw, ?_, ?_⟩
  · change F.proj flipQuotientGraded.topShape.base (0 + 2) = _
    rw [F.proj_succ_succ _ 0 GradedShape.at_base, F.proj_base, one_mul]
  · have h := F.sum_proj_two hv hw
    rw [Fintype.sum_sum_type] at h
    simpa +decide [Fin.sum_univ_five, Fin.sum_univ_four, GradedSquare.crossRel] using h

/-- The first two levels of the row `1`. -/
theorem bottom_levels :
    E.proj (.inr 0) 1 = 1 ∧ E.proj (.inl 0) 2 = L.e 2 ∧
      E.proj (.inl 0) 2 + E.proj (.inl 1) 2 + E.proj (.inl 2) 2 = 1 := by
  have hv : flipQuotientGraded.bottomShape.adj flipQuotientGraded.bottomShape.base (.inr 0) := by
    decide
  have hw : flipQuotientGraded.bottomShape.weight (.inr 0) = L.modulus := by simp [hd]
  refine ⟨E.proj_one_eq_one hv hw, ?_, ?_⟩
  · change E.proj flipQuotientGraded.bottomShape.base (0 + 2) = _
    rw [E.proj_succ_succ _ 0 GradedShape.at_base, E.proj_base, one_mul]
  · have h := E.sum_proj_two hv hw
    rw [Fintype.sum_sum_type] at h
    simpa +decide [Fin.sum_univ_eight, Fin.sum_univ_four, GradedSquare.crossRel] using h

omit hd in
/-- A Jones projection vanishes on an absorbing projection below the level as soon as the one
before it does. -/
theorem e_mul_eq_zero_of_absorb {i : ℕ} {G : GradedShape} {F : RowFrame L i G} {b : G.V} {j : ℕ}
    (h : HasUniqueStrand F b j) {k : ℕ} (hk : 1 ≤ k) (hik : i + 1 ≤ k) (hkj : k + 2 ≤ i + j)
    (h0 : L.e k * F.proj b j = 0) : L.e (k + 1) * F.proj b j = 0 := by
  obtain ⟨c, hc⟩ := h.mul_proj
    (L.alg_mono _ _ _ _ (by omega) (by omega) (L.e_mem (k + 1) (by omega)))
  have h1 := congrArg (· * F.proj b j) (L.e_succ_mul_e_mul_e_succ k hk)
  simp only [smul_mul_assoc, mul_assoc, hc, mul_smul_comm, h0, mul_zero, smul_zero,
    smul_smul] at h1
  rcases smul_eq_zero.1 h1.symm with h2 | h2
  · rw [hc, (mul_eq_zero.1 h2).resolve_left L.inv_modulus_sq_ne_zero, zero_smul]
  · rw [h2, mul_zero]

/-- The branches of the row `0`: the projections below them and the Jones projections. -/
theorem branch_facts {a : Fin 5} (ha : a = 3 ∨ a = 4) :
    F.proj (.inl 2) 2 * F.proj (.inl a) 4 = F.proj (.inl a) 4 ∧
      F.proj (.inr 2) 3 * F.proj (.inl a) 4 = F.proj (.inl a) 4 ∧
      F.proj (.inl 2) 2 * F.proj (.inr 2) 3 = F.proj (.inr 2) 3 ∧
      ∀ k, 1 ≤ k → k ≤ 3 → L.e k * F.proj (.inl a) 4 = 0 := by
  obtain ⟨-, h2, h3, h4⟩ := unique_top F
  have hy : F.proj (.inr 2) 3 * F.proj (.inl a) 4 = F.proj (.inl a) 4 :=
    h3.proj_mul_proj_succ (by rcases ha with rfl | rfl <;> decide)
      (by rcases ha with rfl | rfl <;> decide)
  have hxy : F.proj (.inl 2) 2 * F.proj (.inr 2) 3 = F.proj (.inr 2) 3 :=
    (h2 2 (.inr (.inr rfl))).proj_mul_proj_succ (by decide) (by decide)
  have hx : F.proj (.inl 2) 2 * F.proj (.inl a) 4 = F.proj (.inl a) 4 := by
    rw [← hy, ← mul_assoc, hxy]
  have e1 : L.e 1 * F.proj (.inl a) 4 = 0 := by
    have h := F.ortho (.inl 0) (.inl 2) 2 (by decide) (h2 0 (.inl rfl)).1
      (h2 2 (.inr (.inr rfl))).1 1 (one_mem _)
    rw [mul_one, (top_levels F hd).2.1] at h
    rw [← hx, ← mul_assoc, h, zero_mul]
  have e2 := e_mul_eq_zero_of_absorb (h4 a ha) le_rfl le_rfl (by omega) e1
  have e3 := e_mul_eq_zero_of_absorb (h4 a ha) (k := 2) (by omega) (by omega) (by omega) e2
  refine ⟨hx, hy, hxy, fun k h1 hk => ?_⟩
  interval_cases k
  exacts [e1, e2, e3]

/-- The branches of the row `1`: the projection below them and the Jones projections. -/
theorem dualBranch_facts {b : Fin 8} (hb : b = 4 ∨ b = 5) :
    E.proj (.inl 2) 2 * E.proj (.inl b) 4 = E.proj (.inl b) 4 ∧
      E.proj (.inr 2) 3 * E.proj (.inl b) 4 = E.proj (.inl b) 4 ∧
      ∀ k, 2 ≤ k → k ≤ 4 → L.e k * E.proj (.inl b) 4 = 0 := by
  obtain ⟨-, h2, -, h3, h4⟩ := unique_bottom E
  have hb' : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by tauto
  have hz : E.proj (.inr 2) 3 * E.proj (.inl b) 4 = E.proj (.inl b) 4 :=
    h3.proj_mul_proj_succ (by rcases hb with rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl <;> decide)
  have huz : E.proj (.inl 2) 2 * E.proj (.inr 2) 3 = E.proj (.inr 2) 3 :=
    (h2 2 (.inr (.inr rfl))).proj_mul_proj_succ (by decide) (by decide)
  have hu : E.proj (.inl 2) 2 * E.proj (.inl b) 4 = E.proj (.inl b) 4 := by
    rw [← hz, ← mul_assoc, huz]
  have e2 : L.e 2 * E.proj (.inl b) 4 = 0 := by
    have h := E.ortho (.inl 0) (.inl 2) 2 (by decide) (h2 0 (.inl rfl)).1
      (h2 2 (.inr (.inr rfl))).1 1 (one_mem _)
    rw [mul_one, (bottom_levels E hd).2.1] at h
    rw [← hu, ← mul_assoc, h, zero_mul]
  have e3 := e_mul_eq_zero_of_absorb (h4 b hb') (k := 2) (by omega) le_rfl (by omega) e2
  have e4 := e_mul_eq_zero_of_absorb (h4 b hb') (k := 3) (by omega) (by omega) (by omega) e3
  refine ⟨hu, hz, fun k h1 hk => ?_⟩
  interval_cases k
  exacts [e2, e3, e4]

variable {F E} (V : VertFrame F E flipQuotientGraded.sideShape)

/-- The cell on top of the vertex of depth one of the row `1`, at the vertices of the level
two. -/
def base (x : Fin 5) (y : Fin 4) (u : Fin 8) : ℂ :=
  V.cell (.inl x) (.inr y) (.inr 0) (.inl u)

/-- **The vertical edges at the level two.** Over the vertices `u` of the level two of the row
`1` the edges from the vertex of depth one are sums of the reflected edges with the cells and
common factors `s u`, `β x`; at the base all coefficients are one phase. The edge over the middle
vertex from the vertex of depth three is the cell times the edge. -/
theorem exists_base_vert :
    ∃ (s : Fin 8 → ℂ) (β : Fin 5 → ℂ) (c : ℂ), (∀ u, conj (s u) * s u = 1) ∧ conj c * c = 1 ∧
      (∀ u, u = 0 ∨ u = 1 ∨ u = 2 → V.vert (.inr 0) (.inl u) 2 =
        ∑ x ∈ ({0, 1, 2} : Finset (Fin 5)),
          (conj (s u) * base V x 0 u * β x) • (F.proj (.inl x) 2 * L.e 2)) ∧
      (∀ x, x = 0 ∨ x = 1 ∨ x = 2 → conj (s 0) * base V x 0 0 * β x = c) ∧
      ∃ κ t : ℂ, β 2 = κ * flipQuotientGraded.topShape.foldRatio L.modulus (.inr 0) (.inl 2) *
          conj t ∧ conj t * t = 1 ∧ F.hop (.inr 0) (.inl 2) 1 = t • F.proj (.inl 2) 2 ∧
        V.vert (.inr 2) (.inl 2) 2 =
          (conj (s 2) * base V 2 2 2 * κ) • F.hop (.inl 2) (.inr 2) 2 := by
  obtain ⟨h1, h2, h3, -⟩ := unique_top F
  obtain ⟨g1, g2, -⟩ := unique_bottom E
  have hzu : ∀ u : Fin 8, u = 0 ∨ u = 1 ∨ u = 2 →
      flipQuotientGraded.bottomShape.adj (.inr 0) (.inl u) := fun u hu => by
    rcases hu with rfl | rfl | rfl <;> decide
  have hxy : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 →
      flipQuotientGraded.topShape.adj (.inr 0) (.inl x) := fun x hx => by
    rcases hx with rfl | rfl | rfl <;> decide
  have hvz : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 →
      flipQuotientGraded.sideShape.vadj (.inl x) (.inr 0) := fun x hx => by
    rcases hx with rfl | rfl | rfl <;> decide
  have hs : ∀ u, ∃ s : ℂ, conj s * s = 1 ∧ ((u = 0 ∨ u = 1 ∨ u = 2) →
      E.hop (.inr 0) (.inl u) 1 = s • E.proj (.inl u) 2) := fun u => by
    by_cases hu : u = 0 ∨ u = 1 ∨ u = 2
    · obtain ⟨s, hs, hs'⟩ := exists_eq_smul_of_absorb (g2 u hu)
        (E.hop_mem _ _ 1 (hzu u hu) g1.1) (E.hop_mul_proj (hzu u hu) g1.1)
        (E.star_hop_mul_hop _ _ 1 (hzu u hu) g1.1)
      exact ⟨s, hs, fun _ => hs'⟩
    · exact ⟨1, by simp, fun h => absurd h hu⟩
  choose s hs hsE using hs
  have ht : ∀ x, ∃ t : ℂ, conj t * t = 1 ∧ ((x = 0 ∨ x = 1 ∨ x = 2) →
      F.hop (.inr 0) (.inl x) 1 = t • F.proj (.inl x) 2) := fun x => by
    by_cases hx : x = 0 ∨ x = 1 ∨ x = 2
    · obtain ⟨t, ht, ht'⟩ := exists_eq_smul_of_absorb (h2 x hx)
        (F.hop_mem _ _ 1 (hxy x hx) h1.1) (F.hop_mul_proj (hxy x hx) h1.1)
        (F.star_hop_mul_hop _ _ 1 (hxy x hx) h1.1)
      exact ⟨t, ht, fun _ => ht'⟩
    · exact ⟨1, by simp, fun h => absurd h hx⟩
  choose t ht htF using ht
  have hκ : ∀ x, ∃ κ : ℂ, (x = 0 ∨ x = 1 ∨ x = 2) →
      V.vert (.inl x) (.inr 0) 1 = κ • F.proj (.inl x) 2 := fun x => by
    by_cases hx : x = 0 ∨ x = 1 ∨ x = 2
    · obtain ⟨κ, -, hκ⟩ := exists_eq_smul_of_absorb (h2 x hx)
        (V.vert_mem _ _ 1 (hvz x hx) g1.1) (V.vert_mul_proj (hvz x hx) g1.1)
        (V.star_vert_mul_vert _ _ 1 (hvz x hx) g1.1)
      exact ⟨κ, fun _ => hκ⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose κ hκV using hκ
  set β : Fin 5 → ℂ := fun x =>
    κ x * flipQuotientGraded.topShape.foldRatio L.modulus (.inr 0) (.inl x) * conj (t x) with hβ
  have hhop : ∀ x, x = 0 ∨ x = 1 ∨ x = 2 → F.hop (.inl x) (.inr 0) 2 =
      (flipQuotientGraded.topShape.foldRatio L.modulus (.inr 0) (.inl x) * conj (t x)) •
        (F.proj (.inl x) 2 * L.e 2) := fun x hx => by
    rw [F.hop_down _ _ 1 (hxy x hx) h1.1, htF x hx, star_smul, F.star_proj (h2 x hx).1,
      smul_mul_assoc, smul_smul, Complex.star_def]
  have hsq : ∀ u, u = 0 ∨ u = 1 ∨ u = 2 → ∀ y : Fin 4, flipQuotientGraded.right y u = true →
      s u • V.vert (.inr y) (.inl u) 2 = ∑ x : Fin 5,
        if flipQuotientGraded.left x 0 = true ∧ flipQuotientGraded.top x y = true then
          V.cell (.inl x) (.inr y) (.inr 0) (.inl u) •
            (V.vert (.inl x) (.inr 0) 1 * F.hop (.inl x) (.inr y) 2) else 0 := fun u hu y hy => by
    have h := V.hop_mul_vert_eq_sum (j := 1) g1.1 (hzu u hu)
      (show flipQuotientGraded.sideShape.vadj (.inr y) (.inl u) from hy)
    rw [hsE u hu, smul_mul_assoc,
      V.proj_mul_vert (.inr y) (.inl u) 2 hy (g2 u hu).1,
      Fintype.sum_sum_type] at h
    rw [h, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin 4)))
      fun a _ => if_neg fun h => Bool.false_ne_true h.1, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hc : flipQuotientGraded.left x 0 = true ∧ flipQuotientGraded.top x y = true
    · rw [if_pos hc]
      refine (if_pos hc).trans ?_
      rw [V.cellAt_eq_cell (show flipQuotientGraded.sideShape.IsSquare (Sum.inl x) (Sum.inr y)
        (Sum.inr 0) (Sum.inl u) from ⟨hc.2, hzu u hu, hc.1, hy⟩) g1.1]
    · rw [if_neg hc]
      exact if_neg hc
  have hinv : ∀ u {v : 𝔄} {w : 𝔄}, s u • v = w → v = conj (s u) • w := fun u v w h => by
    rw [← h, smul_smul, hs, one_smul]
  have vert0 : ∀ u, u = 0 ∨ u = 1 ∨ u = 2 → V.vert (.inr 0) (.inl u) 2 =
      ∑ x ∈ ({0, 1, 2} : Finset (Fin 5)),
        (conj (s u) * base V x 0 u * β x) • (F.proj (.inl x) 2 * L.e 2) := fun u hu => by
    rw [hinv u (hsq u hu 0 (by rcases hu with rfl | rfl | rfl <;> decide))]
    simp +decide only [Fin.sum_univ_five, flipQuotientGraded, flipQuotientTop, if_true, if_false,
      add_zero, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      smul_add]
    simp only [hκV _ (.inl rfl), hκV _ (.inr (.inl rfl)), hκV _ (.inr (.inr rfl)),
      hhop _ (.inl rfl), hhop _ (.inr (.inl rfl)), hhop _ (.inr (.inr rfl)), smul_mul_smul_comm,
      ← mul_assoc, F.proj_mul_proj (h2 0 (.inl rfl)).1,
      F.proj_mul_proj (h2 1 (.inr (.inl rfl))).1, F.proj_mul_proj (h2 2 (.inr (.inr rfl))).1,
      smul_smul, base, hβ, add_assoc]
  have hy0 : flipQuotientGraded.sideShape.vadj (.inr 0) (.inl 0) := by decide
  obtain ⟨c, hc, hc0⟩ := exists_eq_smul_of_absorb h1
    (V.vert_mem _ _ 0 hy0 GradedShape.at_base) (V.vert_mul_proj hy0 GradedShape.at_base)
    (V.star_vert_mul_vert _ _ 0 hy0 GradedShape.at_base)
  have hsum := vert0 0 (.inl rfl)
  rw [show V.vert (.inr 0) (.inl 0) 2 = V.vert (.inr 0) (.inl 0) (0 + 2) from rfl,
    V.vert_succ_succ _ _ 0 hy0 GradedShape.at_base, hc0, (top_levels F hd).1, smul_mul_assoc,
    one_mul] at hsum
  refine ⟨s, β, c, hs, hc, vert0, fun x hx => ?_, κ 2, t 2, rfl, ht 2, htF 2 (.inr (.inr rfl)),
    ?_⟩
  · have h := congrArg (fun z => L.tr (F.proj (.inl x) 2 * z)) hsum
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, ← mul_assoc] at h
    rw [L.tr_mul_e (by omega) (F.proj_mem _ 2 (h2 x hx).1),
      Finset.sum_eq_single x (fun a ha hax => ?_) (fun hx' => absurd (by
        rcases hx with rfl | rfl | rfl <;> simp) hx'), F.proj_mul_proj (h2 x hx).1,
      L.tr_mul_e (by omega) (F.proj_mem _ 2 (h2 x hx).1)] at h
    · exact (mul_right_cancel₀ (mul_ne_zero L.inv_modulus_sq_ne_zero
        (F.tr_proj_ne_zero (h2 x hx).1)) h).symm
    · have ha2 : a = 0 ∨ a = 1 ∨ a = 2 := by simpa using ha
      have h' := F.ortho (.inl x) (.inl a) 2 (fun e => hax (Sum.inl.inj e).symm) (h2 x hx).1
        (h2 a ha2).1 1 (one_mem _)
      rw [mul_one] at h'
      rw [h', zero_mul, map_zero, mul_zero]
  · rw [hinv 2 (hsq 2 (.inr (.inr rfl)) 2 (by decide))]
    simp +decide only [Fin.sum_univ_five, flipQuotientGraded, flipQuotientTop, if_true, if_false,
      add_zero, zero_add]
    rw [hκV 2 (.inr (.inr rfl)), smul_mul_assoc,
      F.proj_mul_hop _ _ 2 (by decide) (h2 2 (.inr (.inr rfl))).1, smul_smul, smul_smul, base,
      mul_assoc]

end FarTopology.Subfactor.FlipQuotient

end
