/-
No passage returns between gaps in the part beside one of multiplicity two.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.NonunitReturn
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.IndexTwo

/-!
# No return in the other part

A circle of the bottom side crosses the bottom circle evenly. If its windings are in the orbit of
a product of two powers and no residue of the other part is a unit, this excludes a passage back
between gaps there, given that no piece of the part of multiplicity two winds by zero.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_even_cut`
* `Manifold3.SeifertIsotopy.LevelBlocks.false_of_return_nonunit`
* `Manifold3.SeifertIsotopy.LevelBlocks.re_ne_of_passage`
-/

open Set Function Topology Complex MarkedSurface Metric
open FreeGroup (of)
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelBlocks

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' D F E E' : Set M}

/-- **The crossings of a period are even in number**, cut at the bottom circle. -/
theorem exists_even_cut (X : LevelBlocks o L A A') (hE : IsSideDisc L A E) (hDF : X.IsFramed D F)
    (Φ : LevelFrame L A A' D F X.α X.β)
    (hleast : ∀ D₂ F₂, X.IsFramed D₂ F₂ → (D ∩ E ∩ L).encard ≤ (D₂ ∩ E ∩ L).encard)
    {γ : C(ℝ, L)} (hT : Φ.IsTautCircle γ) (hrange : range (fun t => (γ t : M)) = E ∩ L) :
    ∃ (n : ℕ) (μ : ℕ → ℝ), Even n ∧ StrictMono μ ∧ μ n = μ 0 + 1 ∧
      (∀ i, (γ (μ i) : M) ∈ D) ∧ ∀ i, ∀ t ∈ Ioo (μ i) (μ (i + 1)), (γ t : M) ∉ D := by
  obtain ⟨f, hf, hfE, hfL⟩ := hE.1.1
  have hper : Periodic (fun t => (γ t : M)) 1 := fun t =>
    congrArg Subtype.val (hT.isCrossingCircle.periodic t)
  have hmem : ∀ t, (γ t : M) ∈ range f := fun t => hfE ▸ (hrange.le (mem_range_self t)).1
  let e := hf.toHomeomorph
  let g : C(ℝ, closedBall (0 : ℂ) 1) :=
    ⟨fun t => e.symm ⟨γ t, hmem t⟩, e.symm.continuous.comp
      ((continuous_subtype_val.comp γ.continuous).subtype_mk _)⟩
  have hfg : ∀ t, f (g t) = γ t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply ⟨(γ t : M), hmem t⟩)
  have hg : Periodic g 1 := fun t => hf.injective (by rw [hfg, hfg]; exact hper t)
  obtain ⟨hfin, htr⟩ := X.transverse_of_least hDF.1.1.1 hE.1 fun h _ hh =>
    hleast _ _ (hh (D, F) hDF)
  have hfinT : {t ∈ Ico (0 : ℝ) 1 | (γ t : M) ∈ D}.Finite := by
    refine Finite.of_finite_image (f := fun t => (γ t : M)) (hfin.subset ?_)
      fun x hx y hy h => hT.isCrossingCircle.injOn hx.1 hy.1 (Subtype.ext h)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨ht.2, (hrange.le (mem_range_self t)).1⟩, (γ t).2⟩
  obtain ⟨n, μ, hn, hμ, hμn, -, -, -, hμD, hμoff⟩ :=
    exists_cut_times hper hfinT hT.meets
  obtain ⟨heven, -⟩ := Φ.exists_returns (E := E) X.hasPlaneCharts
    (hDF.1.1.1.1.isCompact.isClosed) g ⟨f, hf.continuous⟩ hg
    (fun z => hE.2 (hfE ▸ mem_range_self z)) (fun t => show f (g t) ∈ L from (hfg t).symm ▸ (γ t).2)
    (fun t => hfE ▸ mem_range_self _)
    (fun x hx y hy h => hT.isCrossingCircle.injOn hx hy (Subtype.ext <| by
      rw [← hfg, ← hfg]; exact h))
    (fun x hxE hxD => htr.1 x ⟨hxE, hxD⟩ (notMem_empty _)) hn hμ hμn
    (fun i => show f (g (μ i)) ∈ D from (hfg _).symm ▸ hμD i)
    (fun i t ht => show f (g t) ∉ D from (hfg t).symm ▸ hμoff i t ht)
  exact ⟨n, μ, heven, hμ, by simpa using hμn 0, hμD, hμoff⟩

/-- **Beside a residue that is no unit no passage returns between gaps.** -/
theorem false_of_return_nonunit (X : LevelBlocks o L A A') (hX : X.IsReady E E')
    (hpair : IsPair L A A' E E') (hver : ¬IsVerticalPair L E' E) (hDF : X.IsFramed D F)
    (Φ : LevelFrame L A A' D F X.α X.β)
    (hleast : ∀ D₂ F₂, X.IsFramed D₂ F₂ → (D ∩ E ∩ L).encard ≤ (D₂ ∩ E ∩ L).encard)
    (hfE : (F ∩ E ∩ L).Finite) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r)
    {W : Fin 3 → M → Circle} {G : Fin 3 → M → Circle × Circle} {R : Fin 3 → M → ℝ}
    (hM : ∀ i, i ≠ 0 → Φ.IsPartMap i (W i) (G i) (R i)) (hβq : X.β q = 2) (hβr : 3 ≤ X.β r)
    (hβ0 : 3 ≤ X.β 0) {γ : C(ℝ, L)} {a b : ℝ} {c : ℝ → ℂ} (hw : Φ.IsWave E γ a b c)
    (hv : c b = c a + (X.β 0 + X.α 0 * I) ∨ c b = c a - (X.β 0 + X.α 0 * I))
    (hqne : ∀ x y z, Φ.IsPiece (fun t => (γ t : M)) q x y →
      HasWinding (W q) (fun t => (γ t : M)) x y z → z ≠ 0)
    {k : ℤ} {u w : ℝ} {z : ℝ → ℂ} (hk : stripPart k = r) (hz : Φ.IsPassage γ k u w z)
    (hu : z u ∉ spots) (hw' : z w ∉ spots) (hre : (z u).re = (z w).re) : False := by
  obtain ⟨n, μ, hn, hμ, hμn, hμD, hμoff⟩ :=
    X.exists_even_cut hpair.1 hDF Φ hleast hw.taut hw.range_eq
  have hfin : (range γ ∩ Subtype.val ⁻¹' F).Finite := by
    refine Finite.of_finite_image (hfE.subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨x, ⟨⟨t, rfl⟩, hxF⟩, rfl⟩
    exact ⟨⟨hxF, (hw.range_eq.le (mem_range_self t)).1⟩, (γ t).2⟩
  have himg : Subtype.val '' range γ = E ∩ L := (range_comp _ _).symm.trans hw.range_eq
  obtain ⟨P, hP, hdP⟩ : ∃ P : ℤ, 3 ≤ |P| ∧ (c b).re = (c a).re + P := by
    rcases hv with h | h
    · exact ⟨X.β 0, by rw [abs_of_nonneg (by omega)]; exact hβ0, by simp [h]⟩
    · exact ⟨-X.β 0, by rw [abs_neg, abs_of_nonneg (by omega)]; exact hβ0,
        by simp [h, sub_eq_add_neg]⟩
  exact hw.taut.false_of_return_nonunit hfin hq hr hqr hM hβq hβr (X.blocks.isCoprime r)
    (X.not_unit_of_partner hX.1 (hX.2.resolve_left hver) hq hr hqr hβq) hqne hn hμ hμn
    (fun i _ => hμD i) (fun i _ => hμoff i) hk hz hu hw' hre hw.isReturn hw.short.le hP hdP
    fun N ν x _ hν hp => X.isConj_powers_of_cut hDF Φ hpair.2.1 (hpair.2.2.2.resolve_right hver)
      hpair.2.2.1 hq W (fun l hl => (hM l hl).isPartTurn) γ hw.taut.isCrossingCircle.periodic
      hw.taut.isCrossingCircle.injOn himg hν (τ := fun p => if Even p then q else r)
      fun p _ => hp p

/-- **No passage returns between gaps in the other part**, given that beside such a passage no
piece of the part of multiplicity two winds by zero, and the case of a pair crossed at the
bottom. -/
theorem re_ne_of_passage (X : LevelBlocks o L A A') (hX : X.IsReady E E')
    (hpair : IsPair L A A' E E') (hDF : X.IsFramed D F) (Φ : LevelFrame L A A' D F X.α X.β)
    (hleast : ∀ D₂ F₂, X.IsFramed D₂ F₂ → (D ∩ E ∩ L).encard ≤ (D₂ ∩ E ∩ L).encard)
    (hfE : (F ∩ E ∩ L).Finite) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0) (hqr : q ≠ r)
    {W : Fin 3 → M → Circle} {G : Fin 3 → M → Circle × Circle} {R : Fin 3 → M → ℝ}
    (hM : ∀ i, i ≠ 0 → Φ.IsPartMap i (W i) (G i) (R i)) (hβq : X.β q = 2) (hβr : 3 ≤ X.β r)
    (hβ0 : 3 ≤ X.β 0) {γ : C(ℝ, L)} {a b : ℝ} {c : ℝ → ℂ} (hw : Φ.IsWave E γ a b c)
    (hv : c b = c a + (X.β 0 + X.α 0 * I) ∨ c b = c a - (X.β 0 + X.α 0 * I))
    (hzero : ∀ k u w (z : ℝ → ℂ), stripPart k = r → Φ.IsPassage γ k u w z → z u ∉ spots →
      z w ∉ spots → (z u).re = (z w).re → ∀ x y n, Φ.IsPiece (fun t => (γ t : M)) q x y →
        HasWinding (W q) (fun t => (γ t : M)) x y n → n ≠ 0)
    (hcrossed : IsVerticalPair L E' E → Φ.HasCommutatorWords γ q r W →
      ∀ k u w (z : ℝ → ℂ), stripPart k = r → Φ.IsPassage γ k u w z → z u ∉ spots →
      z w ∉ spots → (z u).re = (z w).re → (∀ x y n, Φ.IsPiece (fun t => (γ t : M)) q x y →
        HasWinding (W q) (fun t => (γ t : M)) x y n → n ≠ 0) → False) :
    ∀ k u w (z : ℝ → ℂ), stripPart k = r → Φ.IsPassage γ k u w z → z u ∉ spots → z w ∉ spots →
      (z u).re ≠ (z w).re := by
  intro k u w z hk hz hu hw' hre
  have hqne := hzero k u w z hk hz hu hw' hre
  by_cases hver : IsVerticalPair L E' E
  · exact hcrossed hver (X.hasCommutatorWords hDF Φ hpair.2.1 hver hpair.2.2.1 hq W
      (fun l hl => (hM l hl).isPartTurn) γ hw.taut.isCrossingCircle.periodic
      hw.taut.isCrossingCircle.injOn ((range_comp _ _).symm.trans hw.range_eq))
      k u w z hk hz hu hw' hre hqne
  · exact X.false_of_return_nonunit hX hpair hver hDF Φ hleast hfE hq hr hqr hM hβq hβr hβ0 hw hv
      hqne hk hz hu hw' hre

end Manifold3.SeifertIsotopy.LevelBlocks

end
