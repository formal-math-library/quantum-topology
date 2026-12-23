/-
Link diagrams on a surface: pictures made of graphs, carried by a vertical field.
-/
import Canon.Lemmas.SurfaceDiagram.SmoothDisc
import Canon.Lemmas.SurfaceDiagram.ChartIsotopy
import Canon.Lemmas.SurfaceDiagram.BigonCrossing
import Canon.Lemmas.PlaneIsotopy.VerticalStep

/-!
# Pictures made of graphs carried by a vertical field

Two link diagrams which, in a window of a smooth plane chart, are unions of graphs of functions
over the first coordinate, and agree outside the window, are isotopic as soon as a compactly
supported vertical field of the window carries the straight-line path from the graphs of the
first to those of the second: `Skein.SurfaceDiagram.isotopic_of_graphs_of_field`.

The isotopy is the composite of finitely many vertical steps
`(x, y) ↦ (x, y + V (k / N, x, y) / N)` of the plane (`PlaneIsotopy.exists_vertical_steps`),
implanted in the chart.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

/-- A strictly monotone function preserves the sign of a product of two differences. -/
theorem mul_sub_mul_sub_pos_iff_of_strictMono {S : ℝ → ℝ} (hS : StrictMono S) (δ y a b : ℝ) :
    0 < δ * ((S y - S a) * (S y - S b)) ↔ 0 < δ * ((y - a) * (y - b)) := by
  have hs : ∀ y a, SignType.sign (S y - S a) = SignType.sign (y - a) := by
    intro y a
    rcases lt_trichotomy y a with h | rfl | h
    · rw [sign_neg (sub_neg.2 (hS h)), sign_neg (sub_neg.2 h)]
    · simp
    · rw [sign_pos (sub_pos.2 (hS h)), sign_pos (sub_pos.2 h)]
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, sign_mul, sign_mul, sign_mul, sign_mul, hs, hs]

/-- Near a point through which only one of finitely many graphs of smooth functions passes, the
union of the graphs is a graph. -/
theorem isGraphAt_iUnion_graph {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ∀ i j, i ≠ j → z 1 = f i (z 0) → z 1 ≠ f j (z 0))
    (hzP : z ∈ {w : EuclideanSpace ℝ (Fin 2) | ∃ i, w 1 = f i (w 0)}) :
    IsGraphAt {w : EuclideanSpace ℝ (Fin 2) | ∃ i, w 1 = f i (w 0)} z := by
  obtain ⟨i, hi⟩ := hzP
  refine ⟨0, f i, ⋂ j ∈ {j | j ≠ i}, {w : EuclideanSpace ℝ (Fin 2) | w 1 ≠ f j (w 0)}, hf i,
    ?_, ?_, fun w hw => ⟨?_, fun h => ⟨i, h⟩⟩⟩
  · refine (Set.toFinite {j | j ≠ i}).isOpen_biInter fun j _ => ?_
    exact isOpen_ne_fun (by fun_prop) ((hf j).continuous.comp (by fun_prop))
  · rw [mem_iInter₂]
    intro j hj
    exact hz i j (Ne.symm hj) hi
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · rw [hji] at hj
      exact hj
    · rw [mem_iInter₂] at hw
      exact absurd hj (hw j hji)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- **The composite of the vertical steps of a field, implanted in a chart.**  Let `V (t, x, y)`
be a smooth function which vanishes unless `(x, y)` lies in a compact subset `K` of the image of
a smooth plane chart `e` of the surface.  There is `N > 0` such that for every `k ≤ N` the
composite of the first `k` vertical steps `(x, y) ↦ (x, y + V (j / N, x, y) / N)`, `j < k`, read
in the chart, is a homeomorphism `φ` of the surface which carries every link diagram to an
isotopic one, is the identity near every point outside the domain of the chart, and in the chart
is `(x, y) ↦ (x, S x y)` with `S x` strictly increasing and the identity outside `K`; a point
`(x, y₀)` which the field moves with the constant speed `d` along the first `k` steps is
carried to `(x, y₀ + k / N * d)`. -/
theorem exists_homeomorph_of_vertical_field [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hKe : K ⊆ e.target)
    {V : ℝ × ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    (hVK : ∀ t x y, !₂[x, y] ∉ K → V (t, x, y) = 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ k : ℕ, k ≤ N → ∃ (φ : F ≃ₜ F) (S : ℝ → ℝ → ℝ),
      (∀ D₁ : SurfaceDiagram B, ∃ D₁', IsImage φ D₁ D₁' ∧ D₁.IsotopicB D₁') ∧
      (∀ q ∉ e.source, ∀ᶠ x in 𝓝 q, φ x = x) ∧
      (∀ q ∈ e.source, φ q ∈ e.source ∧ e (φ q) = !₂[e q 0, S (e q 0) (e q 1)]) ∧
      (∀ x, StrictMono (S x)) ∧ (∀ x y, !₂[x, y] ∉ K → S x y = y) ∧
      ∀ x y₀ d : ℝ, (∀ j : ℕ, j < k → V ((j : ℝ) / N, x, y₀ + (j : ℝ) / N * d) = d) →
        S x y₀ = y₀ + (k : ℝ) / N * d := by
  obtain ⟨N₀, hN₀⟩ := PlaneIsotopy.exists_vertical_steps hK hV hVK
  obtain ⟨hNpos, hstep⟩ := hN₀ (N₀ + 1) (Nat.le_succ _)
  refine ⟨N₀ + 1, hNpos, fun k => ?_⟩
  have hNne : ((N₀ + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  induction k with
  | zero =>
    intro _
    exact ⟨Homeomorph.refl F, fun _ y => y,
      fun D₁ => ⟨D₁, IsImage.id D₁, IsotopicB.refl D₁⟩,
      fun q _ => Filter.Eventually.of_forall fun x => rfl,
      fun q hq => ⟨hq, PlaneIsotopy.eq_mk_apply (e q)⟩, fun x => strictMono_id,
      fun _ _ _ => rfl, fun x y₀ d _ => by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨φ, S, hiso, hout, hin, hmono, hSK, hnode⟩ := ih (Nat.le_of_succ_le hk)
    have hkN : (k : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_succ_le hk
    have ht : (k : ℝ) / ((N₀ + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by exact_mod_cast hNpos)).2 hkN⟩
    obtain ⟨G, hG1, hG0, hGK, hGstep, -, hGmono⟩ := hstep _ ht
    obtain ⟨ψ, hψB, hψiso, -, hψin, hψev⟩ := exists_diffeomorph_of_chart hB he hK hKe G hG1 hG0 hGK
    refine ⟨φ.trans ψ.toHomeomorph,
      fun x y => S x y + V ((k : ℝ) / ((N₀ + 1 : ℕ) : ℝ), x, S x y) / ((N₀ + 1 : ℕ) : ℝ),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro D₁
      obtain ⟨D₁', h1, h2⟩ := hiso D₁
      obtain ⟨D₁'', h3⟩ := exists_isImage ψ hψB D₁'
      have h4 : IsImage (⇑ψ ∘ ⇑φ) D₁ D₁'' := IsImage.comp h1 h3
      exact ⟨D₁'', h4, h2.trans (hψiso _ _ h3)⟩
    · intro q hq
      filter_upwards [hout q hq, hψev q hq] with x hx1 hx2
      show ψ (φ x) = x
      rw [hx1, hx2]
    · intro q hq
      obtain ⟨h1, h2⟩ := hin q hq
      obtain ⟨h3, h4⟩ := hψin _ h1
      refine ⟨h3, ?_⟩
      show e (ψ (φ q)) = _
      rw [h4, hGstep, h2]
      simp
    · intro x y y' hyy'
      have h1 := hGmono 1 x (hmono x hyy')
      simp only [hGstep] at h1
      simpa using h1
    · intro x y hxy
      show S x y + V (_, x, S x y) / _ = y
      rw [hSK x y hxy, hVK _ _ _ hxy, zero_div, add_zero]
    · intro x y₀ d hd
      show S x y₀ + V (_, x, S x y₀) / _ = _
      rw [hnode x y₀ d fun j hj => hd j (Nat.lt_succ_of_lt hj), hd k (Nat.lt_succ_self k)]
      push_cast
      field_simp
      ring

/-- **Two pictures made of graphs in a window, carried into each other by the
steps of a vertical field, are isotopic.**  Let `e` be smooth plane coordinates whose image
contains the closed window `|x - z₀ 0| ≤ r₁`, `|y - z₀ 1| ≤ r₂`.  In the window let `D` be the
union of the graphs of the functions `g i` and `D'` the union of the graphs of the functions
`h i`, where two graphs of `D'` meet over an abscissa `x` of the window exactly if the two
graphs of `D` with the same indices do, and at such a point `D` and `D'` mark the pair of
opposite corners given by the same sign `δ i j x`, which may depend on the abscissa: the corners
above and below both graphs if it is positive, the corners between them if it is negative; let
`D` and `D'` coincide outside the open window.  Let
`V (t, x, y)` be a smooth function which vanishes unless `(x, y)` lies in a compact subset `K`
of the open window, such that `V (t, x, g i x + t * (h i x - g i x)) = h i x - g i x` for all
`t` of `[0, 1]`, all abscissae `x` of the window and all `i`.  Then `D` and `D'` are isotopic. -/
theorem isotopic_of_graphs_of_field [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hW : {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e.target)
    {n : ℕ} {g h : Fin n → ℝ → ℝ} (hgs : ∀ i, ContDiff ℝ ∞ (g i)) (hhs : ∀ i, ContDiff ℝ ∞ (h i))
    (hgW : ∀ i x, |x - z₀ 0| ≤ r₁ → |g i x - z₀ 1| < r₂)
    (hhW : ∀ i x, |x - z₀ 0| ≤ r₁ → |h i x - z₀ 1| < r₂)
    (hgh : ∀ i j x, |x - z₀ 0| ≤ r₁ → (g i x = g j x ↔ h i x = h j x))
    {D D' : SurfaceDiagram B}
    (hD : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D.carrier ↔ ∃ i, e q 1 = g i (e q 0)))
    (hD' : ∀ q ∈ e.source, |e q 0 - z₀ 0| ≤ r₁ → |e q 1 - z₀ 1| ≤ r₂ →
      (q ∈ D'.carrier ↔ ∃ i, e q 1 = h i (e q 0)))
    (hoff : ∀ q, (q ∈ e.source → ¬ (|e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂)) →
      (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q)
    {δ : Fin n → Fin n → ℝ → ℝ}
    (hm : ∀ i j x, i ≠ j → |x - z₀ 0| < r₁ → g i x = g j x →
      D.mark (e.symm !₂[x, g i x]) =
        ((fun q => 0 < δ i j x * ((e q 1 - g i (e q 0)) * (e q 1 - g j (e q 0))) : F → Prop) :
          Filter.Germ (𝓝 (e.symm !₂[x, g i x])) Prop))
    (hm' : ∀ i j x, i ≠ j → |x - z₀ 0| < r₁ → h i x = h j x →
      D'.mark (e.symm !₂[x, h i x]) =
        ((fun q => 0 < δ i j x * ((e q 1 - h i (e q 0)) * (e q 1 - h j (e q 0))) : F → Prop) :
          Filter.Germ (𝓝 (e.symm !₂[x, h i x])) Prop))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKW : K ⊆ {z | |z 0 - z₀ 0| < r₁ ∧ |z 1 - z₀ 1| < r₂})
    {V : ℝ × ℝ × ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    (hVK : ∀ t x y, !₂[x, y] ∉ K → V (t, x, y) = 0)
    (hVg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i x, |x - z₀ 0| ≤ r₁ →
      V (t, x, g i x + t * (h i x - g i x)) = h i x - g i x) :
    D.IsotopicB D' := by
  have hKe : K ⊆ e.target := fun z hz => hW ⟨(hKW hz).1.le, (hKW hz).2.le⟩
  obtain ⟨N, hNpos, hN⟩ := exists_homeomorph_of_vertical_field (B := B) hB he hK hKe hV hVK
  obtain ⟨φ, S, hiso, hout, hin, hmono, hSK, hnode⟩ := hN N le_rfl
  have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
  -- the composite carries the graph of `g i` to the graph of `h i`
  have hSg : ∀ i x, |x - z₀ 0| ≤ r₁ → S x (g i x) = h i x := by
    intro i x hx
    rw [hnode x (g i x) (h i x - g i x) fun j hj => hVg _
      ⟨by positivity, (div_le_one hNpos').2 (by exact_mod_cast hj.le)⟩ i x hx,
      div_self hNpos'.ne']
    ring
  obtain ⟨D₁, him, hD₁⟩ := hiso D
  suffices hDD : D₁ = D' by
    rw [← hDD]
    exact hD₁
  -- the composite is the identity off the open window
  have hfix : ∀ q ∈ e.source, e q ∉ K → φ q = q := by
    intro q hq hqK
    obtain ⟨h1, h2⟩ := hin q hq
    rw [PlaneIsotopy.eq_mk_apply (e q)] at hqK
    rw [hSK _ _ hqK, ← PlaneIsotopy.eq_mk_apply] at h2
    exact e.injOn h1 hq h2
  have hoffW : ∀ q, ¬ (q ∈ e.source ∧ |e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂) →
      φ q = q ∧ ∀ᶠ x in 𝓝 q, φ x = x := by
    intro q hq
    by_cases hqs : q ∈ e.source
    · have hqK : e q ∉ K := fun hqK => hq ⟨hqs, hKW hqK⟩
      refine ⟨hfix q hqs hqK, ?_⟩
      filter_upwards [(e.isOpen_inter_preimage hK.isClosed.isOpen_compl).mem_nhds
        ⟨hqs, hqK⟩] with x hx
      exact hfix x hx.1 hx.2
    · exact ⟨(hout q hqs).self_of_nhds, hout q hqs⟩
  -- the composite in the chart, at the points of the open window
  have hinW : ∀ q ∈ e.source, |e q 0 - z₀ 0| < r₁ → |e q 1 - z₀ 1| < r₂ →
      φ q ∈ e.source ∧ e (φ q) 0 = e q 0 ∧ e (φ q) 1 = S (e q 0) (e q 1) ∧
        |e (φ q) 1 - z₀ 1| < r₂ := by
    intro q hq hq0 hq1
    obtain ⟨h1, h2⟩ := hin q hq
    have h3 : e (φ q) 0 = e q 0 := by rw [h2]; simp
    have h4 : e (φ q) 1 = S (e q 0) (e q 1) := by rw [h2]; simp
    refine ⟨h1, h3, h4, ?_⟩
    rw [h4]
    by_cases hqK : !₂[e q 0, e q 1] ∈ K
    · have h5 : !₂[e q 0, S (e q 0) (e q 1)] ∈ K := by
        by_contra hcon
        have h6 := hSK _ _ hcon
        rw [(hmono (e q 0)).injective h6] at hcon
        exact hcon hqK
      simpa using (hKW h5).2
    · rw [hSK _ _ hqK]
      exact hq1
  have hsymm : ∀ x y, |x - z₀ 0| ≤ r₁ → |y - z₀ 1| ≤ r₂ →
      e.symm !₂[x, y] ∈ e.source ∧ e (e.symm !₂[x, y]) = !₂[x, y] := by
    intro x y hx hy
    have ht : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈ e.target := hW ⟨by simpa using hx,
      by simpa using hy⟩
    exact ⟨e.map_target ht, e.right_inv ht⟩
  refine ext' ?_ (funext fun q' => ?_)
  · -- the curves
    rw [← him.1]
    ext q'
    constructor
    · rintro ⟨q, hqD, rfl⟩
      by_cases hq : q ∈ e.source ∧ |e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂
      · obtain ⟨hqs, hq0, hq1⟩ := hq
        obtain ⟨i, hi⟩ := (hD q hqs hq0.le hq1.le).1 hqD
        obtain ⟨h1, h2, h3, h4⟩ := hinW q hqs hq0 hq1
        have h5 : e (φ q) 1 = h i (e q 0) := by rw [h3, hi, hSg i _ hq0.le]
        refine (hD' (φ q) h1 (h2 ▸ hq0.le) ?_).2 ⟨i, by rw [h5, h2]⟩
        rw [h5]
        exact (hhW i _ hq0.le).le
      · rw [(hoffW q hq).1]
        exact (hoff q fun hs hw => hq ⟨hs, hw⟩).1.1 hqD
    · intro hq'
      by_cases hq : q' ∈ e.source ∧ |e q' 0 - z₀ 0| < r₁ ∧ |e q' 1 - z₀ 1| < r₂
      · obtain ⟨hqs, hq0, hq1⟩ := hq
        obtain ⟨i, hi⟩ := (hD' q' hqs hq0.le hq1.le).1 hq'
        obtain ⟨h1, h2⟩ := hsymm (e q' 0) (g i (e q' 0)) hq0.le (hgW i _ hq0.le).le
        have h3 : (e (e.symm !₂[e q' 0, g i (e q' 0)])) 0 = e q' 0 := by rw [h2]; simp
        have h4 : (e (e.symm !₂[e q' 0, g i (e q' 0)])) 1 = g i (e q' 0) := by rw [h2]; simp
        refine ⟨e.symm !₂[e q' 0, g i (e q' 0)], ?_, ?_⟩
        · refine (hD _ h1 ?_ ?_).2 ⟨i, ?_⟩
          · rw [h3]
            exact hq0.le
          · rw [h4]
            exact (hgW i _ hq0.le).le
          · rw [h4, h3]
        · obtain ⟨h5, h6⟩ := hin _ h1
          refine e.injOn h5 hqs ?_
          rw [h6, h3, h4, hSg i _ hq0.le, ← hi]
          exact (PlaneIsotopy.eq_mk_apply (e q')).symm
      · exact ⟨q', (hoff q' fun hs hw => hq ⟨hs, hw⟩).1.2 hq', (hoffW q' hq).1⟩
  · -- the marks
    obtain ⟨q, rfl⟩ := φ.surjective q'
    obtain ⟨N', hN'⟩ := exists_germ_eq (D'.mark (φ q))
    rw [hN']
    refine (him.mark_iff φ q N').2 ?_
    by_cases hq : q ∈ e.source ∧ |e q 0 - z₀ 0| < r₁ ∧ |e q 1 - z₀ 1| < r₂
    swap
    · -- off the open window the composite is the identity near the point
      obtain ⟨h1, h2⟩ := hoffW q hq
      rw [(hoff q fun hs hw => hq ⟨hs, hw⟩).2, (mark_congr D' h1 _).1 hN', germ_eq_iff]
      filter_upwards [h2] with x hx
      rw [hx]
    obtain ⟨hqs, hq0, hq1⟩ := hq
    obtain ⟨h1, h2, h3, h4⟩ := hinW q hqs hq0 hq1
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | |z 0 - z₀ 0| < r₁ ∧ |z 1 - z₀ 1| < r₂} := by
      have h5 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | |z 0 - z₀ 0| < r₁} :=
        isOpen_lt (by fun_prop) continuous_const
      have h6 : IsOpen {z : EuclideanSpace ℝ (Fin 2) | |z 1 - z₀ 1| < r₂} :=
        isOpen_lt (by fun_prop) continuous_const
      exact h5.inter h6
    have hφq : Filter.Tendsto φ (𝓝 q) (𝓝 (φ q)) := φ.continuous.tendsto q
    by_cases hc : ∃ i j, i ≠ j ∧ e q 1 = g i (e q 0) ∧ e q 1 = g j (e q 0)
    · -- a common point of two graphs
      obtain ⟨i, j, hij, hi, hj⟩ := hc
      have hgij : g i (e q 0) = g j (e q 0) := hi.symm.trans hj
      have hhij : h i (e q 0) = h j (e q 0) := (hgh i j _ hq0.le).1 hgij
      have hq' : q = e.symm !₂[e q 0, g i (e q 0)] := by
        rw [← hi, ← PlaneIsotopy.eq_mk_apply, e.left_inv hqs]
      have hφq' : φ q = e.symm !₂[e q 0, h i (e q 0)] := by
        rw [← hSg i _ hq0.le, ← hi, ← h3, ← h2, ← PlaneIsotopy.eq_mk_apply, e.left_inv h1]
      have hmq := (mark_congr D hq'.symm _).1 (hm i j (e q 0) hij hq0 hgij)
      have hmq' := (mark_congr D' hφq'.symm _).1 (hm' i j (e q 0) hij hq0 hhij)
      rw [hN', germ_eq_iff] at hmq'
      rw [hmq, germ_eq_iff]
      filter_upwards [hφq.eventually hmq', (e.isOpen_inter_preimage hopen).mem_nhds
        ⟨hqs, hq0, hq1⟩] with x hx ⟨hxs, hx0, hx1⟩
      obtain ⟨-, h5, h6, -⟩ := hinW x hxs hx0 hx1
      rw [hx, h5, h6, ← hSg i _ hx0.le, ← hSg j _ hx0.le]
      exact (mul_sub_mul_sub_pos_iff_of_strictMono (hmono (e x 0)) _ _ _ _).symm
    · -- a point on at most one graph: nothing is marked
      push Not at hc
      have hmq : D.mark q = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 q) Prop) :=
        mark_eq_false_of_isGraphAt D he hqs hopen (show e q ∈ _ from ⟨hq0, hq1⟩)
          (P := {w | ∃ i, w 1 = g i (w 0)}) (fun x hxs hx => hD x hxs hx.1.le hx.2.le)
          (isGraphAt_iUnion_graph hgs fun i j hij hi => hc i j hij hi)
      have hmq' : D'.mark (φ q) = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 (φ q)) Prop) :=
        mark_eq_false_of_isGraphAt D' he h1 hopen (show e (φ q) ∈ _ from ⟨h2 ▸ hq0, h4⟩)
          (P := {w | ∃ i, w 1 = h i (w 0)}) (fun x hxs hx => hD' x hxs hx.1.le hx.2.le)
          (isGraphAt_iUnion_graph hhs fun i j hij hi hj => by
            rw [h2] at hi hj
            have hgij : g i (e q 0) = g j (e q 0) := (hgh i j _ hq0.le).2 (hi.symm.trans hj)
            have h5 : e q 1 = g i (e q 0) := by
              apply (hmono (e q 0)).injective
              rw [hSg i _ hq0.le, ← h3, hi]
            exact hc i j hij h5 (h5.trans hgij))
      rw [hN', germ_eq_iff] at hmq'
      rw [hmq, germ_eq_iff]
      filter_upwards [hφq.eventually hmq'] with x hx
      exact hx.symm

end SurfaceDiagram

end Skein
