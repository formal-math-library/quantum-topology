/-
Hybrids of a family of collared relative links: the members of the family at times which depend
on the parameter along the centre lines.
-/
import Canon.Lemmas.Skein.RelFibred.StadiumInverse
import Canon.Lemmas.Analysis.ArcInverse
import Canon.Lemmas.Skein.RelFibred.LinkGerm
import Canon.Lemmas.Skein.RelFibred.ThinWitness

/-!
# Hybrids of a family of collared relative links

Let `b u`, `a u`, `0 ≤ u ≤ 1`, be a smooth family of parametrisations of relative framed links
with ends in standard position and collars of size `δ₀`.  The thin germs of the family
(`Skein.RelFibred.thinGerm`) form a smooth family of closed band germs, which the fragmentation
of families of closed band germs cuts into families of *thin hybrids*: closed systems which at
every parameter of a centre line are the thin germ of a time depending on the parameter.  This
file goes back from the thin hybrids to systems of closed bands and rectangles, the *hybrids*
of the family: the closed bands at the times given along their centre lines, and the rectangles
at the times given along the centre line of the stadium.  The collars of the family do not
move, so the hybrids are collared; where the thin hybrid is a band germ the hybrid is a
relative band germ; and families of hybrids inherit smoothness and the property of moving only
in one fibre chart from the families of thin hybrids.

## Main definitions

* `Skein.RelFibred.thinHybrid δ w b a τ`: the thin hybrid of the family with the times `τ`.
* `Skein.RelFibred.hybridBand b τ`, `Skein.RelFibred.hybridRect a ι τ`: the closed bands and
  the rectangles of the hybrid with the times `τ`.

## Main results

* `Skein.IsRelFamily.apply_eq_of_mem_collar`: the collars of a family do not move.
* `Skein.RelFibred.isRelBandGerm_hybrid`, `Skein.RelFibred.isClean_hybrid`: hybrids, carried
  along by a diffeomorphism which fixes the points over the zone, are clean relative band
  germs.
* `Skein.RelFibred.isRelGermFamily_hybrid`: smooth families of hybrids.
* `Skein.RelFibred.isLocalFamilyOn_hybrid`: the hybrids of a family of thin hybrids which moves
  in one fibre chart move in this fibre chart.
* `Skein.RelFibred.relGerm_hybrid_eq_of_thinHybrid_eq`: hybrids with the same thin hybrid agree
  near their centre lines.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Real

/-- Every number of absolute value less than `w / 2` is a value of the transverse coordinate
`t ↦ w t / (1 + t²)` of the straight strip of the stadium. -/
theorem exists_mul_div_one_add_sq_eq {w y : ℝ} (hy : |y| < w / 2) :
    ∃ t : ℝ, w * t / (1 + t ^ 2) = y := by
  have hc : Continuous fun t : ℝ => w * t / (1 + t ^ 2) :=
    (continuous_const.mul continuous_id).div (continuous_const.add (continuous_id.pow 2))
      fun t => by positivity
  have h := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) hc.continuousOn
  obtain ⟨t, -, ht⟩ := h (show y ∈ Icc (w * (-1) / (1 + (-1) ^ 2)) (w * 1 / (1 + 1 ^ 2)) by
    rw [abs_lt] at hy
    constructor <;> norm_num <;> linarith [hy.1, hy.2])
  exact ⟨t, ht⟩

end Real

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

variable {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ δ₀ w : ℝ} {n m : ℕ}

/-! ### Hybrids -/

/-- The **thin hybrid** of a family of closed bands `b u` and rectangles `a u` with the times
`τ`: at the parameter `σ` of the curve `x` it is the thin germ of the time `τ x σ`. -/
def thinHybrid (δ w : ℝ) (b : ℝ → Fin n → ℝ × ℝ → W) (a : ℝ → Fin m → ℝ × ℝ → W)
    (τ : Fin (n + m) → ℝ → ℝ) : Fin (n + m) → ℝ × ℝ → W :=
  fun x q => thinGerm δ w (b (τ x q.1)) (a (τ x q.1)) x q

/-- The closed bands of the **hybrid** of a family with the times `τ`: at the parameter `σ` the
`i`-th band is the band of the time `τ i σ`. -/
def hybridBand (b : ℝ → Fin n → ℝ × ℝ → W) (τ : Fin (n + m) → ℝ → ℝ) : Fin n → ℝ × ℝ → W :=
  fun i q => b (τ (Fin.castAdd m i) q.1) i q

/-- The rectangles of the **hybrid** of a family with the times `τ`, which are given along the
centre line of the stadium: at the parameter `σ` the `j`-th rectangle is the rectangle of the
time `τ j (ι σ)`, where `ι` takes the first coordinate of a point of the centre line of the
stadium to its parameter. -/
def hybridRect (a : ℝ → Fin m → ℝ × ℝ → W) (ι : ℝ → ℝ) (τ : Fin (n + m) → ℝ → ℝ) :
    Fin m → ℝ × ℝ → W :=
  fun j q => a (τ (Fin.natAdd n j) (ι q.1)) j q

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] in
/-- The first germs of the thin hybrid are the closed bands of the hybrid. -/
theorem thinHybrid_castAdd (δ w : ℝ) (b : ℝ → Fin n → ℝ × ℝ → W) (a : ℝ → Fin m → ℝ × ℝ → W)
    (τ : Fin (n + m) → ℝ → ℝ) (i : Fin n) :
    thinHybrid δ w b a τ (Fin.castAdd m i) = hybridBand b τ i := by
  funext q
  simp only [thinHybrid, hybridBand, thinGerm_castAdd]

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] in
/-- The last germs of the thin hybrid are the rectangles of the family composed with the
stadium. -/
theorem thinHybrid_natAdd (δ w : ℝ) (b : ℝ → Fin n → ℝ × ℝ → W) (a : ℝ → Fin m → ℝ × ℝ → W)
    (τ : Fin (n + m) → ℝ → ℝ) (j : Fin m) (q : ℝ × ℝ) :
    thinHybrid δ w b a τ (Fin.natAdd n j) q =
      a (τ (Fin.natAdd n j) q.1) j (Real.stadium δ w q) := by
  simp only [thinHybrid, thinGerm_natAdd]

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] in
/-- On the first half of the period the thin hybrid runs along the rectangles of the hybrid. -/
theorem thinHybrid_natAdd_eq_hybridRect (hδ : 0 < δ) (hδ' : δ < 1 / 2) (w : ℝ)
    (b : ℝ → Fin n → ℝ × ℝ → W) (a : ℝ → Fin m → ℝ × ℝ → W) {ι : ℝ → ℝ}
    (hι : ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ι (Real.stadiumLam δ σ) = σ) (τ : Fin (n + m) → ℝ → ℝ)
    (j : Fin m) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) (1 / 2)) (t : ℝ) :
    thinHybrid δ w b a τ (Fin.natAdd n j) (s₀, t) =
      hybridRect a ι τ j (Real.stadiumLam δ s₀, w * t / (1 + t ^ 2)) := by
  rw [thinHybrid_natAdd, Real.stadium_of_mem_Icc hδ hδ' w hs₀]
  simp only [hybridRect, hι s₀ hs₀]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The collars of a family do not move.**  In a family of parametrised relative links all of
whose rectangles are collared of size `δ₀` at standard ends, the rectangles are at all times
those of the time `0` to the depth `δ₀` from their ends. -/
theorem _root_.Skein.IsRelFamily.apply_eq_of_mem_collar (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ ξ b a) (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (j : Fin m) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hc : σ ≤ δ₀ ∨ 1 - δ₀ ≤ σ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    a u j (σ, t) = a 0 j (σ, t) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨c, -, hcc⟩ := exists_chart_forall_endGerm_eq hps hst hba hcol
  rcases hc with hc | hc
  · have hq : ((σ, -t) : ℝ × ℝ) ∈ Icc (0 : ℝ) δ₀ ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨hσ.1, hc⟩, by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := hcc u hu j false _ hq
    have h2 := hcc 0 h0 j false _ hq
    rw [endGerm_false, neg_neg] at h1 h2
    rw [h1, h2]
  · have hq : ((1 - σ, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) δ₀ ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨by linarith [hσ.2], by linarith⟩, ht⟩
    have h1 := hcc u hu j true _ hq
    have h2 := hcc 0 h0 j true _ hq
    rw [endGerm_true, sub_sub_cancel] at h1 h2
    rw [h1, h2]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- To the depth `δ₀` from their ends the rectangles of a hybrid are those of the time `0`. -/
theorem hybridRect_eq_of_mem_collar (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ ξ b a) (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u))
    (ι : ℝ → ℝ) {τ : Fin (n + m) → ℝ → ℝ} (hτ : ∀ x σ, τ x σ ∈ Icc (0 : ℝ) 1) (j : Fin m)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hc : σ ≤ δ₀ ∨ 1 - δ₀ ≤ σ) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : hybridRect a ι τ j (σ, t) = a 0 j (σ, t) :=
  hba.apply_eq_of_mem_collar hps hst hcol (hτ _ _) j hσ hc ht

/-! ### Smoothness of hybrids -/

omit [IsManifold (𝓡∂ 2) ∞ F] [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace F] in
/-- The closed bands of the hybrids of a smooth family, with times depending smoothly on a
parameter and followed by a smooth family of maps, depend smoothly on the parameter. -/
theorem contMDiff_hybridBand {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ ξ b a) {τ : ℝ → Fin (n + m) → ℝ → ℝ}
    (hτs : ∀ x, ContDiff ℝ ∞ fun q : ℝ × ℝ => τ q.1 x q.2) {Φ : ℝ → W → W}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × W => Φ q.1 q.2) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      fun q : ℝ × ℝ × ℝ => Φ q.1 (hybridBand b (τ q.1) i q.2) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (τ q.1 (Fin.castAdd m i) q.2.1, q.2) :=
    ((hτs (Fin.castAdd m i)).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      contDiff_snd
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      fun q : ℝ × ℝ × ℝ => b (τ q.1 (Fin.castAdd m i) q.2.1) i q.2 :=
    (hba.1 i).comp h1.contMDiff
  exact hΦ.comp ((contDiff_fst (𝕜 := ℝ)).contMDiff.prodMk h2)

omit [IsManifold (𝓡∂ 2) ∞ F] [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace F] in
/-- The rectangles of the hybrids of a smooth family, with times depending smoothly on a
parameter and followed by a smooth family of maps, depend smoothly on the parameter. -/
theorem contMDiffOn_hybridRect {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ ξ b a) {ι : ℝ → ℝ} (hι : ContDiff ℝ ∞ ι)
    {τ : ℝ → Fin (n + m) → ℝ → ℝ} (hτs : ∀ x, ContDiff ℝ ∞ fun q : ℝ × ℝ => τ q.1 x q.2)
    {Φ : ℝ → W → W} (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × W => Φ q.1 q.2)
    (j : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => Φ q.1 (hybridRect a ι (τ q.1) j q.2))
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (τ q.1 (Fin.natAdd n j) (ι q.2.1), q.2) :=
    ((hτs (Fin.natAdd n j)).comp
      (contDiff_fst.prodMk (hι.comp (contDiff_fst.comp contDiff_snd)))).prodMk contDiff_snd
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => a (τ q.1 (Fin.natAdd n j) (ι q.2.1)) j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) :=
    (hba.2.1 j).comp h1.contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩
  exact hΦ.comp_contMDiffOn ((contDiff_fst (𝕜 := ℝ)).contMDiff.contMDiffOn.prodMk h2)

/-! ### Hybrids are relative band germs -/

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Hybrids are relative band germs.**  Let `b u`, `a u` be a family of parametrised relative
links with collars of size `δ₀` at standard ends, and let a thin hybrid of sizes `δ ≤ δ₀`, `w`,
carried along by a diffeomorphism `Θ` which fixes the points over the zone of size `δ`, be a
band germ, where over the zone the thin germs of the family have only collar points.  Then the
hybrid with the same times, carried along by `Θ`, is a relative band germ with collars of size
`δ`. -/
theorem isRelBandGerm_hybrid (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a)
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u)) (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hw : 0 < w)
    (hzone : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x σ, p (thinGerm δ w (b u) (a u) x (σ, 0)) ∈ zone χ δ →
      ∃ j, x = Fin.natAdd n j ∧
        ((Real.stadium δ w (σ, 0)).1 ≤ δ ∨ 1 - δ ≤ (Real.stadium δ w (σ, 0)).1))
    {ι : ℝ → ℝ} (hιs : ContDiff ℝ ∞ ι)
    (hι : ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ι (Real.stadiumLam δ σ) = σ)
    {τ : Fin (n + m) → ℝ → ℝ} (hτs : ∀ x, ContDiff ℝ ∞ (τ x))
    (hτ : ∀ x σ, τ x σ ∈ Icc (0 : ℝ) 1) {Θ : W ≃ₘ⟮I, I⟯ W}
    (hΘ : ∀ x, p x ∈ zone χ δ → Θ x = x)
    (hg : IsBandGerm I fun x q => Θ (thinHybrid δ w b a τ x q)) :
    IsRelBandGerm I s χ δ (fun i q => Θ (hybridBand b τ i q))
      (fun j q => Θ (hybridRect a ι τ j q)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hδ₀' : δ₀ < 1 / 2 := (hcol 0 h0).2.1
  have hδ' : δ < 1 / 2 := hδ₀.trans_lt hδ₀'
  have hrel0 : IsRelBandGerm I s χ δ₀ (b 0) (a 0) :=
    (hba.2.2 0 h0).isRelBandGerm hst (hcol 0 h0)
  have hcoll : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, (σ ≤ δ₀ ∨ 1 - δ₀ ≤ σ) → ∀ t ∈ Icc (-1 : ℝ) 1,
      hybridRect a ι τ j (σ, t) = a 0 j (σ, t) := fun j σ hσ hc t ht =>
    hybridRect_eq_of_mem_collar hps hst hba hcol ι hτ j hσ hc ht
  have hzc : ∀ i, ∀ σ ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      p (collarBand s (χ i) (σ, t)) ∈ zone χ δ := fun i σ hσ t ht => by
    rw [proj_collarBand hps.proj_section]
    refine mem_iUnion.2 ⟨i, halfPoint σ t, ⟨?_, abs_le.2 ht⟩, rfl⟩
    change max σ 0 ≤ δ
    rw [max_eq_left hσ.1]
    exact hσ.2
  have hcollared : IsCollared s χ δ fun j q => Θ (hybridRect a ι τ j q) := by
    refine ⟨hδ, hδ', fun j => ?_⟩
    obtain ⟨i, i', hii⟩ := (hcol 0 h0).2.2 j
    refine ⟨i, i', fun σ hσ t ht => ?_⟩
    have hσ₀ : σ ∈ Icc (0 : ℝ) δ₀ := ⟨hσ.1, hσ.2.trans hδ₀⟩
    have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    constructor
    · change Θ (hybridRect a ι τ j (σ, t)) = _
      rw [hcoll j σ ⟨hσ.1, by linarith [hσ.2]⟩ (Or.inl hσ₀.2) t ht, (hii σ hσ₀ t ht).1]
      exact hΘ _ (hzc i σ hσ _ ht')
    · change Θ (hybridRect a ι τ j (1 - σ, t)) = _
      rw [hcoll j (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (Or.inr (by linarith [hσ.2]))
        t ht, (hii σ hσ₀ t ht).2]
      exact hΘ _ (hzc i' σ hσ t ht)
  have hcorner : ∀ i, Θ (collarBand s (χ i) (0, 0)) = collarBand s (χ i) (0, 0) := fun i =>
    hΘ _ (hzc i 0 ⟨le_rfl, hδ.le⟩ 0 h0')
  have ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q => Θ (hybridRect a ι τ j q))
      (Icc 0 1 ×ˢ Icc (-1) 1) := by
    intro j
    have h2 := contMDiffOn_hybridRect hba hιs (τ := fun _ => τ)
      (fun x => (hτs x).comp contDiff_snd) (Φ := fun _ => Θ)
      (Θ.contMDiff.comp contMDiff_snd) j
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((0 : ℝ), q) := contDiff_const.prodMk contDiff_id
    exact h2.comp h3.contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, hq⟩
  have hends : ∀ ε ∈ ({0, 1} : Set ℝ), ε ∈ Icc (0 : ℝ) 1 ∧ (ε ≤ δ₀ ∨ 1 - δ₀ ≤ ε) := by
    intro ε hε
    rcases hε with rfl | rfl
    · exact ⟨h0, Or.inl (hδ.le.trans hδ₀)⟩
    · exact ⟨h1, Or.inr (by linarith [hδ.le.trans hδ₀])⟩
  have hrel := isRelBandGerm_of_isBandGerm_of_stadium hps hst hw hg
    (a := fun j q => Θ (hybridRect a ι τ j q)) ha hcollared
    (fun i => by
      obtain ⟨j, hj⟩ := hrel0.surjective i
      refine ⟨j, ?_⟩
      rcases hj with hj | hj
      · left
        show Θ (hybridRect a ι τ j (0, 0)) = _
        rw [hcoll j 0 h0 (Or.inl (hδ.le.trans hδ₀)) 0 h0', hj]
        exact hcorner i
      · right
        show Θ (hybridRect a ι τ j (1, 0)) = _
        rw [hcoll j 1 h1 (Or.inr (by linarith [hδ.le.trans hδ₀])) 0 h0', hj]
        exact hcorner i)
    (fun j j' ε hε ε' hε' h => by
      have h2 := Θ.injective h
      rw [hcoll j ε (hends ε hε).1 (hends ε hε).2 0 h0',
        hcoll j' ε' (hends ε' hε').1 (hends ε' hε').2 0 h0'] at h2
      exact hrel0.core_injective j j' ε (hends ε hε).1 ε' (hends ε' hε').1 h2)
    (fun j σ hσ t => congrArg Θ (thinHybrid_natAdd_eq_hybridRect hδ hδ' w b a hι τ j hσ t))
    (fun x σ hx => by
      have h2 : Θ (thinHybrid δ w b a τ x (σ, 0)) = thinHybrid δ w b a τ x (σ, 0) :=
        Θ.injective (hΘ _ hx)
      rw [h2] at hx
      exact hzone (τ x σ) (hτ x σ) x σ hx)
  have hfun : (fun i => (fun x q => Θ (thinHybrid δ w b a τ x q)) (Fin.castAdd m i)) =
      fun i q => Θ (hybridBand b τ i q) := by
    funext i q
    simp only [thinHybrid_castAdd]
  rw [hfun] at hrel
  exact hrel

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Hybrids are clean.**  A hybrid of a family of relative band germs which are clean over
the zone of size `δ`, carried along by a bijection which fixes the points over the zone, is
clean over the zone. -/
theorem isClean_hybrid {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hclean : ∀ u ∈ Icc (0 : ℝ) 1, IsClean p s χ δ (b u) (a u)) (ι : ℝ → ℝ)
    {τ : Fin (n + m) → ℝ → ℝ} (hτ : ∀ x σ, τ x σ ∈ Icc (0 : ℝ) 1) {Θ : W → W}
    (hΘi : Function.Injective Θ) (hΘ : ∀ x, p x ∈ zone χ δ → Θ x = x) :
    IsClean p s χ δ (fun i q => Θ (hybridBand b τ i q))
      (fun j q => Θ (hybridRect a ι τ j q)) := by
  intro x σ hσ hx
  induction x using Fin.addCases with
  | left i =>
    rw [relGerm_castAdd] at hx ⊢
    have h2 : Θ (hybridBand b τ i (σ, 0)) = hybridBand b τ i (σ, 0) := hΘi (hΘ _ hx)
    simp only [h2] at hx ⊢
    have h3 := hclean _ (hτ (Fin.castAdd m i) σ) (Fin.castAdd m i) σ hσ
    rw [relGerm_castAdd] at h3
    exact h3 hx
  | right j =>
    rw [relGerm_natAdd] at hx ⊢
    have h2 : Θ (hybridRect a ι τ j (σ, 0)) = hybridRect a ι τ j (σ, 0) := hΘi (hΘ _ hx)
    simp only [h2] at hx ⊢
    have h3 := hclean _ (hτ (Fin.natAdd n j) (ι σ)) (Fin.natAdd n j) σ hσ
    rw [relGerm_natAdd] at h3
    exact h3 hx

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Families of hybrids.**  In the situation of `Skein.RelFibred.isRelBandGerm_hybrid` let
the times and the diffeomorphisms depend smoothly on a parameter.  Then the hybrids, carried
along by the diffeomorphisms, form a smooth family of relative band germs. -/
theorem isRelGermFamily_hybrid (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a)
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u)) (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hw : 0 < w)
    (hzone : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x σ, p (thinGerm δ w (b u) (a u) x (σ, 0)) ∈ zone χ δ →
      ∃ j, x = Fin.natAdd n j ∧
        ((Real.stadium δ w (σ, 0)).1 ≤ δ ∨ 1 - δ ≤ (Real.stadium δ w (σ, 0)).1))
    {ι : ℝ → ℝ} (hιs : ContDiff ℝ ∞ ι)
    (hι : ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ι (Real.stadiumLam δ σ) = σ)
    {τ : ℝ → Fin (n + m) → ℝ → ℝ} (hτs : ∀ x, ContDiff ℝ ∞ fun q : ℝ × ℝ => τ q.1 x q.2)
    (hτ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x σ, τ u x σ ∈ Icc (0 : ℝ) 1) {Φ : ℝ → W ≃ₘ⟮I, I⟯ W}
    (hΦs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × W => Φ q.1 q.2)
    (hΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, p x ∈ zone χ δ → Φ u x = x)
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I fun x q => Φ u (thinHybrid δ w b a (τ u) x q)) :
    IsRelGermFamily I s χ δ (fun u i q => Φ u (hybridBand b (τ u) i q))
      (fun u j q => Φ u (hybridRect a ι (τ u) j q)) :=
  ⟨contMDiff_hybridBand hba hτs (Φ := fun u => Φ u) hΦs,
    contMDiffOn_hybridRect hba hιs hτs (Φ := fun u => Φ u) hΦs,
    fun u hu => isRelBandGerm_hybrid hps hst hba hcol hδ hδ₀ hw hzone hιs hι
      (fun x => (hτs x).comp (contDiff_const.prodMk contDiff_id)) (hτ u hu) (hΦ u hu) (hg u hu)⟩

/-! ### Families of hybrids which move in one fibre chart -/

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Hybrids of a local family of thin hybrids form a local family.**  Let every parameter of
the thin hybrids of the times `τ u` be stationary or have its point in a set `C` whose image
under `Θ` lies over the closed unit disc of a chart of the base.  Then the hybrids of the times
`τ u`, carried along by `Θ`, move only over the unit disc. -/
theorem isLocalFamilyOn_hybrid (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a)
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u)) (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hw : 0 < w) {ι : ℝ → ℝ} (hι : ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ι (Real.stadiumLam δ σ) = σ)
    {τ : ℝ → Fin (n + m) → ℝ → ℝ} (hτ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x σ, τ u x σ ∈ Icc (0 : ℝ) 1)
    {Θ : W → W} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {C : Set W}
    (hC : ∀ y ∈ C, p (Θ y) ∈ e.symm '' Metric.closedBall 0 1)
    (hor : ∀ x σ, (∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
        thinHybrid δ w b a (τ u) x (σ, t) = thinHybrid δ w b a (τ 0) x (σ, t)) ∨
      ∀ u ∈ Icc (0 : ℝ) 1, thinHybrid δ w b a (τ u) x (σ, 0) ∈ C) :
    IsLocalFamilyOn p e 1 (fun u => relGerm (fun i q => Θ (hybridBand b (τ u) i q))
      (fun j q => Θ (hybridRect a ι (τ u) j q))) (relPer n m) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hδ' : δ < 1 / 2 := hδ₀.trans_lt (hcol 0 h0).2.1
  intro x σ hσ
  induction x using Fin.addCases with
  | left i =>
    simp only [relGerm_castAdd]
    rcases hor (Fin.castAdd m i) σ with h | h
    · refine Or.inl fun u hu => Eventually.of_forall fun t => ?_
      have h2 := h u hu t
      rw [thinHybrid_castAdd, thinHybrid_castAdd] at h2
      rw [h2]
    · refine Or.inr fun u hu => hC _ ?_
      have h2 := h u hu
      rwa [thinHybrid_castAdd] at h2
  | right j =>
    simp only [relGerm_natAdd]
    rw [window_eq_Icc (relPer_natAdd j)] at hσ
    by_cases hc : σ ≤ δ ∨ 1 - δ ≤ σ
    · refine Or.inl fun u hu => ?_
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
      have hc' : σ ≤ δ₀ ∨ 1 - δ₀ ≤ σ := hc.imp (fun h => h.trans hδ₀) fun h => by linarith
      rw [hybridRect_eq_of_mem_collar hps hst hba hcol ι (hτ u hu) j hσ hc' ht,
        hybridRect_eq_of_mem_collar hps hst hba hcol ι (hτ 0 h0) j hσ hc' ht]
    · push Not at hc
      obtain ⟨s₀, hs₀, rfl⟩ := Real.exists_mem_Icc_stadiumLam_eq δ (σ := σ)
        ⟨by linarith [hc.1], by linarith [hc.2]⟩
      rcases hor (Fin.natAdd n j) s₀ with h | h
      · refine Or.inl fun u hu => ?_
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < w / 2 :=
          (continuous_abs.tendsto (0 : ℝ)).eventually
            (gt_mem_nhds (by rw [abs_zero]; exact half_pos hw))
        filter_upwards [hev] with t' ht'
        obtain ⟨t, rfl⟩ := Real.exists_mul_div_one_add_sq_eq ht'
        rw [← thinHybrid_natAdd_eq_hybridRect hδ hδ' w b a hι (τ u) j hs₀ t,
          ← thinHybrid_natAdd_eq_hybridRect hδ hδ' w b a hι (τ 0) j hs₀ t, h u hu t]
      · refine Or.inr fun u hu => hC _ ?_
        have h2 := thinHybrid_natAdd_eq_hybridRect hδ hδ' w b a hι (τ u) j hs₀ 0
        simp only [mul_zero, zero_div] at h2
        rw [← h2]
        exact h u hu

/-! ### Hybrids with the same thin hybrid -/

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Hybrids with the same thin hybrid agree near their centre lines.**  If the thin hybrids
of the times `τ` and `τ'` are the same, then the hybrids of the times `τ` and `τ'` agree on the
strips of width `w / 2` around their centre lines. -/
theorem relGerm_hybrid_eq_of_thinHybrid_eq (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ ξ b a) (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u))
    (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀) (hw' : w ≤ δ / 4) {ι : ℝ → ℝ}
    (hι : ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ι (Real.stadiumLam δ σ) = σ)
    {τ τ' : Fin (n + m) → ℝ → ℝ} (hτ : ∀ x σ, τ x σ ∈ Icc (0 : ℝ) 1)
    (hτ' : ∀ x σ, τ' x σ ∈ Icc (0 : ℝ) 1)
    (h : thinHybrid δ w b a τ = thinHybrid δ w b a τ') {x : Fin (n + m)} {σ : ℝ}
    (hσ : σ ∈ window (relPer n m) x) {t : ℝ} (ht : |t| < w / 2) :
    relGerm (hybridBand b τ) (hybridRect a ι τ) x (σ, t) =
      relGerm (hybridBand b τ') (hybridRect a ι τ') x (σ, t) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hδ' : δ < 1 / 2 := hδ₀.trans_lt (hcol 0 h0).2.1
  induction x using Fin.addCases with
  | left i =>
    rw [relGerm_castAdd, relGerm_castAdd, ← thinHybrid_castAdd δ w b a τ,
      ← thinHybrid_castAdd δ w b a τ', h]
  | right j =>
    rw [relGerm_natAdd, relGerm_natAdd]
    rw [window_eq_Icc (relPer_natAdd j)] at hσ
    by_cases hc : σ ≤ δ ∨ 1 - δ ≤ σ
    · have hc' : σ ≤ δ₀ ∨ 1 - δ₀ ≤ σ := hc.imp (fun h => h.trans hδ₀) fun h => by linarith
      have ht' : t ∈ Icc (-1 : ℝ) 1 := by
        rw [abs_lt] at ht
        constructor <;> linarith [ht.1, ht.2]
      rw [hybridRect_eq_of_mem_collar hps hst hba hcol ι hτ j hσ hc' ht',
        hybridRect_eq_of_mem_collar hps hst hba hcol ι hτ' j hσ hc' ht']
    · push Not at hc
      obtain ⟨s₀, hs₀, rfl⟩ := Real.exists_mem_Icc_stadiumLam_eq δ (σ := σ)
        ⟨by linarith [hc.1], by linarith [hc.2]⟩
      obtain ⟨t₀, rfl⟩ := Real.exists_mul_div_one_add_sq_eq ht
      rw [← thinHybrid_natAdd_eq_hybridRect hδ hδ' w b a hι τ j hs₀ t₀,
        ← thinHybrid_natAdd_eq_hybridRect hδ hδ' w b a hι τ' j hs₀ t₀, h]

end Skein.RelFibred
