/-
A bottom disc off the circle of `E` for a pair that is not crossed, some residue being no unit.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ClosedLine
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LevelLine
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LineCrossings
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TopWord
import Canon.Lemmas.Surface.TypeCompact
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.ClosedPosition
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.MeridianOrbit
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.ClosedLift
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Step

/-!
# The disjoint case of a pair that is not crossed

Let the circle of `E` miss a framed bottom circle and let it not separate. In the plane of the
frame it is a closed curve, and then it is itself a bottom circle up to an isotopy, or a line
along the meridian. In the group of the top side the line gives a word in the orbit of the
product of two powers, as `E` crosses the separating circle of the top side twice. So beside a
residue that is no unit the line is level in the other part, and the switch makes the circle of
`E` a bottom circle. A curve off it goes about a core.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.liesAboutCore_of_disjoint_uncrossed`
-/

open Set Function Topology Metric Complex
open FreeGroup (of)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelBlocks

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {L A A' E E' γ D F : Set M}

omit [T2Space M] [CompactSpace M] in
/-- If some residue is no unit, one of the top is none, and so is no multiple away from `±1` the
first row of its gluing. -/
theorem exists_nonunit_top (X : LevelBlocks o L A A') (h : X.HasUnitBottom)
    (hn : ∃ j, ¬HasUnitResidue X.β X.b j) :
    ∃ i j : Fin 3, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ ¬X.β j ∣ X.α j - 1 ∧ ¬X.β j ∣ X.α j + 1 := by
  obtain ⟨j, hj0, hj⟩ : ∃ j, j ≠ 0 ∧ ¬HasUnitResidue X.β X.b j := by
    obtain ⟨j, hj⟩ := hn
    rcases eq_or_ne j 0 with rfl | h0
    · exact ⟨1, by decide, fun h1 => hj (h.1 1 h1)⟩
    · exact ⟨j, h0, hj⟩
  obtain ⟨i, hi0, hij⟩ : ∃ i : Fin 3, i ≠ 0 ∧ i ≠ j := by
    fin_cases j
    exacts [absurd rfl hj0, ⟨2, by decide, by decide⟩, ⟨1, by decide, by decide⟩]
  have hdet := X.blocks.det j
  refine ⟨i, j, hi0, hj0, hij, fun ⟨q, hq⟩ => hj (.inl ⟨X.a j - X.b j * q, ?_⟩),
    fun ⟨q, hq⟩ => hj (.inr ⟨X.b j * q - X.a j, ?_⟩)⟩
  · linear_combination hdet - X.b j * hq
  · linear_combination X.b j * hq - hdet

/-- **A bottom disc off the circle of `E`, not crossed, beside a residue that is no unit**, puts
the curve about a core. -/
theorem liesAboutCore_of_disjoint_uncrossed (X : LevelBlocks o L A A')
    (hp : IsPairCurve L A A' E E' γ) (hX : X.IsReady E E') (hv : IsVerticalPair L E E')
    (hn : ∃ j, ¬HasUnitResidue X.β X.b j) (hDF : X.IsFramed D F)
    (hd : Disjoint (D ∩ L) (E ∩ L)) : X.LiesAboutCore γ := by
  obtain ⟨⟨hE, hE', hEE, -⟩, hγL, hγd, -, -, ⟨gγ, -, rfl, -⟩, -, -⟩ := hp
  -- a framed bottom circle inside that of `E` is enough
  have hfinish : ∀ (X' : LevelBlocks o L A A') (D' F' : Set M), X'.IsFramed D' F' →
      X'.CoresIn X → D' ∩ L ⊆ E ∩ L → X.LiesAboutCore (range gγ) := fun X' D' F' hfr hcores hsub =>
    hcores _ <| hfr.2.2.2 _ hγL (isCompact_range gγ.continuous)
      (isPreconnected_range gγ.continuous) <| .inl <| disjoint_left.2 fun y hy hyD =>
        disjoint_left.1 hγd (Or.inl (hsub ⟨hyD, hγL hy⟩).1) hy
  obtain ⟨D₁, F₁, hfr, hd₁, hfin, htr, hret⟩ := X.exists_framed_no_null_return hE.1 hDF hd
  obtain ⟨Φ, hΦ⟩ := hfr.2.2.1
  obtain ⟨g, k, hg, hkE, hr, hinj⟩ := exists_circle_param hE.1.1
  have hkL : ∀ t, k (g t) ∈ L \ D₁ := fun t => by
    have h := hr.le (mem_range_self t)
    exact ⟨h.2, fun hD => disjoint_left.1 hd₁ ⟨hD, h.2⟩ h⟩
  obtain ⟨c, v, hv', hc, hper, hoff, hsimple, hrange⟩ := Φ.exists_line_of_null
    hfr.1.1.1.1.isCompact.isClosed g k hg (fun z => hE.2 (hkE z)) hkL (by simpa using hinj 0)
    (X.blocks.isCoprime 0)
  rw [hr] at hrange
  rcases hv' with rfl | rfl
  · obtain ⟨D₂, F₂, h₂, he⟩ := X.exists_framed_of_closed_lift ⟨2, X.isOfType⟩ hE.1 hv.1 hfr Φ hc
      (fun t => by simpa using hper t) hoff hsimple hrange
    exact hfinish X D₂ F₂ h₂ (fun _ h => h) he.le
  set P := X.β 0
  set Q := X.α 0
  have hP : 2 ≤ P := X.two_le 0
  -- begin at a crossing of the dividing circle
  obtain ⟨τ, k₀, hτ⟩ : ∃ (τ : ℝ) (k₀ : ℤ), (c τ).re = k₀ / 2 := by
    have h1 : (c 1).re = (c 0).re + P := by
      rw [show (1 : ℝ) = 0 + 1 by ring, hper]; simp
    obtain ⟨τ, -, hτ⟩ := intermediate_value_Icc (f := fun t => (c t).re) zero_le_one
      (continuous_re.comp hc).continuousOn (show (⌈(c 0).re⌉ : ℝ) ∈ Icc (c 0).re (c 1).re by
        have hP' : (2 : ℝ) ≤ P := by exact_mod_cast hP
        exact ⟨Int.le_ceil _, by linarith [Int.ceil_lt_add_one (c 0).re]⟩)
    exact ⟨τ, 2 * ⌈(c 0).re⌉, by simp [hτ]⟩
  obtain ⟨c', hc', hper', hoff', hsimple', hrange', h0⟩ : ∃ c' : ℝ → ℂ, Continuous c' ∧
      (∀ t, c' (t + 1) = c' t + (P + Q * Complex.I)) ∧ (∀ t, c' t ∉ spots) ∧
      (∀ s t, ∀ m n : ℤ, c' t = c' s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j) ∧
      range (Φ.chart ∘ c') = E ∩ L ∧ ∃ k : ℤ, (c' 0).re = k / 2 := by
    refine ⟨fun t => c (t + τ), hc.comp (by fun_prop), fun t => ?_, fun t => hoff _,
      fun s t m n h => ?_, ?_, k₀, by simpa using hτ⟩
    · show c (t + 1 + τ) = _
      rw [add_right_comm, hper]
    · obtain ⟨j, hj⟩ := hsimple _ _ m n h
      exact ⟨j, by linarith⟩
    · rw [← hrange]
      refine Subset.antisymm (range_subset_iff.2 fun t => ⟨t + τ, rfl⟩)
        (range_subset_iff.2 fun t => ⟨t - τ, ?_⟩)
      simp
  let e : ℝ → L := fun t => ⟨Φ.chart (c' t), (Φ.chart_mem (hoff' t)).1⟩
  have hec : Continuous e := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun t =>
    (Φ.continuousAt_chart (hoff' t)).comp hc'.continuousAt) _
  have hep : Periodic e 1 := fun t => Subtype.ext (by
    show Φ.chart (c' (t + 1)) = Φ.chart (c' t)
    rw [hper']
    exact Φ.chart_add_lattice (hoff' t) P Q)
  have hei : InjOn e (Ico 0 1) := fun s hs t ht h => by
    obtain ⟨m, n, hmn⟩ := (Φ.chart_eq_iff _ (hoff' s) _ (hoff' t)).1 (congrArg Subtype.val h)
    obtain ⟨j, rfl⟩ := hsimple' s t m n hmn
    have hj : |(j : ℝ)| < 1 :=
      abs_lt.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
    simp [Int.abs_lt_one_iff.1 (show |j| < 1 by exact_mod_cast hj)]
  have her : Subtype.val '' range e = E ∩ L := by
    rw [← range_comp, ← hrange']
    rfl
  have hfin' : {t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (c' t).re = k / 2}.Finite := by
    refine Finite.of_finite_image (f := fun t => Φ.chart (c' t)) (hfin.subset ?_)
      fun s hs t ht h => hei hs.1 ht.1 (Subtype.ext h)
    rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
    have h := hrange'.le (mem_range_self t)
    exact ⟨⟨(Φ.chart_mem_dividing _ (hoff' t)).2 ht, h.1⟩, h.2⟩
  -- the word
  obtain ⟨i, j, hi, hj, hij, hres, hres'⟩ := X.exists_nonunit_top hX.1 hn
  have hcop : ∀ l : Fin 3, l ≠ 0 → IsCoprime (X.α l) (X.β l) := fun l _ => X.blocks.isCoprime l
  have hLt := X.isOfType
  have : ConnectedSpace L := hLt.connectedSpace
  have : LocallyPathConnectedSpace L := X.hasPlaneCharts.locallyPathConnectedSpace
  have hpcL : IsPathConnected L :=
    isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_iff_connectedSpace.2 inferInstance)
  have hpcF : IsPathConnected (F₁ ∩ L) := by
    obtain ⟨f, hf, hfr'⟩ := hfr.2.1.1.1.1.isSimpleClosedCurve_inter
    exact hfr' ▸ isPathConnected_range hf.continuous
  have : Nonempty (M → Circle) := ⟨fun _ => 1⟩
  choose! W hW using fun (l : Fin 3) (hl : l ≠ 0) => Φ.exists_isPartTurn hl
  obtain ⟨ρ, hρ, hkill, -, hread⟩ := Φ.exists_topHom hcop hpcL hpcF hi W hW (e 0)
  obtain ⟨eE'⟩ := hE'.1.1.nonempty_homeomorph
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace E' := eE'.contractibleSpace
  let q : Path (e 0) (e 0) :=
    { toFun := fun t => e t
      continuous_toFun := hec.comp continuous_subtype_val
      source' := rfl
      target' := by simpa using hep 0 }
  obtain ⟨φ, A₀, B₀, horb⟩ := exists_orbit_word hLt hE' hv.2.1 hEE hec hep hei her rfl ρ hρ
    (fun y w r hr => hkill E' hE'.2 inferInstance y w r fun t => (hr t).1) q fun t => rfl
  obtain ⟨d, hd', hlev, hpass⟩ := exists_levelIn_of_word hi hj hij (X.two_le i) (hcop i hi)
    (X.two_le j) (hcop j hj) hres hres' hP hc' hper' hoff' h0 hfin'
    (fun x m hx => Φ.exists_sides_mul_neg hc' hoff' hsimple' hrange' htr hx)
    (hret Φ _ c' (fun e0 => by
      have := congrArg Complex.re e0
      simp at this
      omega) hc' hper' hoff' hsimple' hrange')
    fun n ν κ m f h0' h1 hν hend hin => ⟨φ, -A₀, -B₀, by
      have h : ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) = _ :=
        hread c' hc' hoff' q (fun t => rfl) n ν κ m f h0' h1 hν hend hin
      rw [h] at horb
      obtain ⟨u, hu⟩ := isConj_iff.1 horb
      refine isConj_iff.2 ⟨φ (of 0) ^ (-A₀) * u, ?_⟩
      set w := (((List.range n).map fun p =>
        stepLetter X.α X.β i (κ p) (m (p + 1) - m p) (f (p + 1) - f p)).prod)
      have hw : w = u⁻¹ * (φ (of 0 ^ A₀ * of 1 ^ B₀))⁻¹ * u := by
        rw [← hu]
        group
      rw [hw]
      simp only [map_mul, map_zpow]
      group⟩
  obtain ⟨g₁, hg₁, hhom⟩ := exists_bandLine_of_levelIn hi (d := d) (p := P) (q := Q) (by omega)
    hc' hper' hsimple' hoff' hlev hpass
  have hoff₁ : ∀ t, g₁ t ∉ spots := fun t h => hg₁.notMem t (spots_subset_barriers hi d h)
  let e₁ : ℝ → L := fun t => ⟨Φ.chart (g₁ t), (Φ.chart_mem (hoff₁ t)).1⟩
  obtain ⟨X', D', F', -, hcores, hfr', hsub⟩ := X.exists_framed_of_bandLine ⟨2, hLt⟩ Φ hi
    (X.exists_model_bandLine hX Φ hΦ hi ((abs_eq one_pos.le).1 hd')) hec hep
    (fun s t h => by
      obtain ⟨m, n, hmn⟩ := (Φ.chart_eq_iff _ (hoff' s) _ (hoff' t)).1 (congrArg Subtype.val h)
      exact hsimple' s t m n hmn)
    hg₁ (γ₁ := e₁) (fun t => rfl) (Φ.loopHomotopic_chart hhom (fun t => rfl) fun t => rfl)
  exact hfinish X' D' F' hfr' hcores (her ▸ hsub)

end Manifold3.SeifertIsotopy.LevelBlocks

end
