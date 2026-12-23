/-
The class of a diagonal disc in a product of two discs.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.DiscClass

/-!
# The class of a diagonal disc

A map of the product of two closed discs which sends the torus into `L` gives the disc
`z ↦ P (z, z)`. Its class is the sum of the classes of the map on two slices.

## Main result

* `JHolomorphic.exists_discClass_diagonal`: the statement.
-/

open Set Metric AlgebraicTopology SingularSubdivision Finsupp

noncomputable section

universe u

namespace JHolomorphic

variable {Y : Type u} [TopologicalSpace Y] {L : Set Y} {P : ℂ × ℂ → Y}

/-- The simplex of a map of the product of two discs over a tuple of pairs of vertices. -/
def pairSimplex (hP : ContinuousOn P (closedBall 0 1 ×ˢ closedBall 0 1)) {k : ℕ}
    (v : Fin (k + 1) → Fin 3 × Fin 3) : C(Splx k, Y) :=
  ⟨fun t => P (discSimplex (stdSimplex.map (Prod.fst ∘ v) t),
      discSimplex (stdSimplex.map (Prod.snd ∘ v) t)),
    hP.comp_continuous ((continuous_discSimplex.comp (stdSimplex.continuous_map _)).prodMk
      (continuous_discSimplex.comp (stdSimplex.continuous_map _)))
      fun _ => ⟨discSimplex_mem_closedBall _, discSimplex_mem_closedBall _⟩⟩

theorem pairSimplex_comp_face (hP : ContinuousOn P (closedBall 0 1 ×ˢ closedBall 0 1)) {k : ℕ}
    (v : Fin (k + 2) → Fin 3 × Fin 3) (i : Fin (k + 2)) :
    (pairSimplex hP v).comp (face k i) = pairSimplex hP (v ∘ i.succAbove) := by
  ext t
  show P (discSimplex (stdSimplex.map _ (stdSimplex.map _ t)),
    discSimplex (stdSimplex.map _ (stdSimplex.map _ t))) = _
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  rfl

theorem norm_discSimplex_map {k : ℕ} {f : Fin (k + 1) → Fin 3} {j : Fin 3} (h : ∀ i, f i ≠ j)
    (t : Splx k) : ‖discSimplex (stdSimplex.map f t)‖ = 1 := by
  have hj : (stdSimplex.map f t).1 j = 0 := by
    show FunOnFinite.linearMap ℝ ℝ f t.1 j = 0
    rw [FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (h i)
  rw [norm_discSimplex]
  generalize stdSimplex.map f t = x at hj ⊢
  have h0 : min (x.1 0) (min (x.1 1) (x.1 2)) = 0 := by
    refine le_antisymm ?_ (le_min (x.2.1 0) (le_min (x.2.1 1) (x.2.1 2)))
    rw [← hj]
    fin_cases j
    exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)]
  rw [h0, mul_zero, sub_zero]


theorem sbdry_pairSimplex (hP : ContinuousOn P (closedBall 0 1 ×ˢ closedBall 0 1))
    (a b c d : Fin 3 × Fin 3) : sbdry Y 2 (single (pairSimplex hP ![a, b, c, d]) 1) =
      single (pairSimplex hP ![b, c, d]) 1 - single (pairSimplex hP ![a, c, d]) 1 +
        single (pairSimplex hP ![a, b, d]) 1 - single (pairSimplex hP ![a, b, c]) 1 := by
  rw [sbdry_single, Fin.sum_univ_four]
  simp only [pairSimplex_comp_face]
  rw [show ![a, b, c, d] ∘ Fin.succAbove 0 = ![b, c, d] from funext fun i => by fin_cases i <;> rfl,
    show ![a, b, c, d] ∘ Fin.succAbove 1 = ![a, c, d] from funext fun i => by fin_cases i <;> rfl,
    show ![a, b, c, d] ∘ Fin.succAbove 2 = ![a, b, d] from funext fun i => by fin_cases i <;> rfl,
    show ![a, b, c, d] ∘ Fin.succAbove 3 = ![a, b, c] from funext fun i => by fin_cases i <;> rfl]
  norm_num
  abel

theorem range_pairSimplex_subset (hP : ContinuousOn P (closedBall 0 1 ×ˢ closedBall 0 1))
    (hL : MapsTo P (sphere 0 1 ×ˢ sphere 0 1) L) {k : ℕ} {v : Fin (k + 1) → Fin 3 × Fin 3}
    {j j' : Fin 3} (h : ∀ i, (v i).1 ≠ j ∧ (v i).2 ≠ j') : range (pairSimplex hP v) ⊆ L := by
  rintro _ ⟨t, rfl⟩
  exact hL ⟨mem_sphere_zero_iff_norm.2 (norm_discSimplex_map (fun i => (h i).1) t),
    mem_sphere_zero_iff_norm.2 (norm_discSimplex_map (fun i => (h i).2) t)⟩

/-- **The class of a diagonal disc** in a product of two discs. -/
theorem exists_discClass_diagonal (hP : ContinuousOn P (closedBall 0 1 ×ˢ closedBall 0 1))
    (hL : MapsTo P (sphere 0 1 ×ˢ sphere 0 1) L) : ∃ a c : ℂ, ‖a‖ = 1 ∧ ‖c‖ = 1 ∧
      discClass L (fun z => P (z, z)) =
        discClass L (fun z => P (a, z)) + discClass L fun z => P (z, c) := by
  have hv : ∀ i : Fin 3, ‖discSimplex (stdSimplex.vertex i)‖ = 1 := fun i => by
    rw [norm_discSimplex]
    fin_cases i <;> simp
  have hmap : ∀ (i : Fin 3) (t : Splx 2),
      stdSimplex.map (fun _ : Fin 3 => i) t = stdSimplex.vertex i := fun i t => by
      ext j
      show FunOnFinite.linearMap ℝ ℝ (fun _ : Fin 3 => i) t.1 j = (Pi.single i 1 : Fin 3 → ℝ) j
      rw [FunOnFinite.linearMap_apply_apply]
      rcases eq_or_ne i j with rfl | h
      · simpa using t.2.2
      · simp [h, Ne.symm h]
  have hid : ∀ (f : Fin 3 → Fin 3) (_ : f = id) (t : Splx 2), stdSimplex.map f t = t :=
    fun f hf t => by rw [hf, stdSimplex.map_id_apply]
  refine ⟨discSimplex (stdSimplex.vertex 0), discSimplex (stdSimplex.vertex 2), hv 0, hv 2, ?_⟩
  have hc : ∀ f g : ℂ → ℂ, Continuous f → Continuous g →
      MapsTo f (closedBall 0 1) (closedBall 0 1) → MapsTo g (closedBall 0 1) (closedBall 0 1) →
      ContinuousOn (fun z => P (f z, g z)) (closedBall 0 1) := fun f g hf hg hf' hg' =>
    hP.comp (hf.prodMk hg).continuousOn fun z hz => ⟨hf' hz, hg' hz⟩
  have hconst : ∀ i : Fin 3, discSimplex (stdSimplex.vertex i) ∈ closedBall (0 : ℂ) 1 := fun i =>
    discSimplex_mem_closedBall _
  have hsph : ∀ i : Fin 3, discSimplex (stdSimplex.vertex i) ∈ sphere (0 : ℂ) 1 := fun i =>
    mem_sphere_zero_iff_norm.2 (hv i)
  have h1 := hc id id continuous_id continuous_id (mapsTo_id _) (mapsTo_id _)
  have h2 := hc _ id (continuous_const (y := discSimplex (stdSimplex.vertex 0))) continuous_id
    (fun _ _ => hconst 0) (mapsTo_id _)
  have h3 := hc id _ continuous_id (continuous_const (y := discSimplex (stdSimplex.vertex 2)))
    (mapsTo_id _) (fun _ _ => hconst 2)
  have b1 : MapsTo (fun z => P (id z, id z)) (sphere 0 1) L := fun z hz => hL ⟨hz, hz⟩
  have b2 : MapsTo (fun z => P (discSimplex (stdSimplex.vertex 0), id z)) (sphere 0 1) L :=
    fun z hz => hL ⟨hsph 0, hz⟩
  have b3 : MapsTo (fun z => P (id z, discSimplex (stdSimplex.vertex 2))) (sphere 0 1) L :=
    fun z hz => hL ⟨hz, hsph 2⟩
  have e1 : toSimplex _ h1 = pairSimplex hP ![(0, 0), (1, 1), (2, 2)] := by
    ext t
    show P (discSimplex t, discSimplex t) = P (discSimplex _, discSimplex _)
    rw [hid _ (funext fun i => by fin_cases i <;> rfl),
      hid _ (funext fun i => by fin_cases i <;> rfl)]
  have e2 : toSimplex _ h2 = pairSimplex hP ![(0, 0), (0, 1), (0, 2)] := by
    ext t
    show P (_, discSimplex t) = P (discSimplex _, discSimplex _)
    rw [show Prod.fst ∘ ![((0 : Fin 3), (0 : Fin 3)), (0, 1), (0, 2)] = fun _ => 0 from
      funext fun i => by fin_cases i <;> rfl, hmap, hid _ (funext fun i => by fin_cases i <;> rfl)]
  have e3 : toSimplex _ h3 = pairSimplex hP ![(0, 2), (1, 2), (2, 2)] := by
    ext t
    show P (discSimplex t, _) = P (discSimplex _, discSimplex _)
    rw [show Prod.snd ∘ ![((0 : Fin 3), (2 : Fin 3)), (1, 2), (2, 2)] = fun _ => 2 from
      funext fun i => by fin_cases i <;> rfl, hmap, hid _ (funext fun i => by fin_cases i <;> rfl)]
  have r := fun {u : ℂ → Y} (hu : ContinuousOn u (closedBall 0 1)) (hb : MapsTo u (sphere 0 1) L) =>
    range_subset_of_boundary (mapsTo_toSimplex hu hb)
  refine (discClass_eq_relativeClass h1 b1).trans (Eq.trans ?_ (congrArg₂ (· + ·)
    (discClass_eq_relativeClass h2 b2) (discClass_eq_relativeClass h3 b3)).symm)
  rw [← relativeClass_add _ _ (r h2 b2) (r h3 b3)]
  let Q (a b c d : Fin 3 × Fin 3) : SChain Y 3 := single (pairSimplex hP ![a, b, c, d]) 1
  let T (a b c : Fin 3 × Fin 3) : SChain Y 2 := single (pairSimplex hP ![a, b, c]) 1
  refine relativeClass_eq_of_sub (r h1 b1) ?_
    (b := Q (0, 0) (0, 1) (0, 2) (2, 2) + Q (0, 1) (1, 1) (1, 2) (2, 2) -
      Q (0, 0) (0, 1) (1, 1) (2, 2) - Q (0, 1) (0, 2) (1, 2) (2, 2))
    (e := T (0, 0) (0, 2) (2, 2) + T (0, 1) (1, 1) (1, 2) - T (0, 0) (0, 1) (1, 1) -
      T (1, 1) (1, 2) (2, 2) - T (0, 1) (0, 2) (1, 2)) ?_ ?_
  · rw [map_add]
    exact range_subset_of_mem_support_add (r h2 b2) (r h3 b3)
  · rw [e1, e2, e3, map_sub, map_sub, map_add]
    simp only [Q, T, sbdry_pairSimplex]
    abel
  · have hs : ∀ {a b c : Fin 3 × Fin 3} (j j' : Fin 3),
        (∀ i, (![a, b, c] i).1 ≠ j ∧ (![a, b, c] i).2 ≠ j') → SmallSupp {L} (T a b c) :=
      fun j j' h => smallSupp_single
        (show IsSmall {L} _ from ⟨L, rfl, range_pairSimplex_subset hP hL h⟩) 1
    have := ((((hs (a := (0, 0)) (b := (0, 2)) (c := (2, 2)) 1 1 (by decide)).add
      (hs (a := (0, 1)) (b := (1, 1)) (c := (1, 2)) 2 0 (by decide))).sub
      (hs (a := (0, 0)) (b := (0, 1)) (c := (1, 1)) 2 2 (by decide))).sub
      (hs (a := (1, 1)) (b := (1, 2)) (c := (2, 2)) 0 0 (by decide))).sub
      (hs (a := (0, 1)) (b := (0, 2)) (c := (1, 2)) 2 0 (by decide))
    intro τ hτ
    obtain ⟨_, rfl, h⟩ := this τ hτ
    exact h

end JHolomorphic
