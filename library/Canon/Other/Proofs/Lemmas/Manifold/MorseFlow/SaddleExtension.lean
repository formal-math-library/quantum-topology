import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Extending a map commuting with flows over linear zeros

A linear map commuting with the rates commutes with the linear flow. A map commuting with two
flows, given on an invariant open set `W` and equal to such linear maps in charts at linear zeros,
extends over the orbits of small boxes about the zeros, if the points of the boxes outside `W`
tend to their zero in one common direction of time.

## Main results

* `rateMap`, `linFlow_map_of_commutes`;
* `exists_linear_extension`.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ}

/-- The linear field with `i` rates `-1` and the others `1`. -/
def rateMap (i : ℕ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun l => morseSign i l * y l

variable {i : ℕ}

/-- The linear flow is a combination of the identity and of the linear field. -/
theorem linFlow_eq_cosh_add_sinh (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    linFlow i t y = cosh t • y + sinh t • rateMap i y := by
  ext l
  simp only [linFlow_apply, rateMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases morseSign_eq_or i l with e | e <;>
    simp only [e, neg_mul, one_mul, cosh_eq, sinh_eq] <;> ring

/-- A linear map commuting with the rates commutes with the linear flow. -/
theorem linFlow_map_of_commutes {L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hL : ∀ y, L (rateMap i y) = rateMap i (L y)) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    L (linFlow i t y) = linFlow i t (L y) := by
  simp [linFlow_eq_cosh_add_sinh, hL]

/-- The coordinates of rate `d` vanish exactly on the eigenvectors of rate `-d`. -/
theorem forall_eq_zero_iff_rateMap {d : ℝ} (hd : d = 1 ∨ d = -1)
    (y : EuclideanSpace ℝ (Fin n)) :
    (∀ l, morseSign i l = d → y l = 0) ↔ rateMap i y = -d • y := by
  refine ⟨fun h => ?_, fun h l hl => ?_⟩
  · ext l
    simp only [rateMap, PiLp.smul_apply, smul_eq_mul]
    rcases morseSign_eq_or i l with e | e <;> rcases hd with rfl | rfl <;>
      simp [e] at h ⊢ <;> simp [h l e]
  · have := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z l) h
    simp only [rateMap, PiLp.smul_apply, smul_eq_mul, hl] at this
    rcases hd with rfl | rfl <;> linarith

/-- A linear map commuting with the rates preserves the vanishing of the coordinates of one rate. -/
theorem forall_map_eq_zero_of_commutes {L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hL : ∀ y, L (rateMap i y) = rateMap i (L y)) {d : ℝ} (hd : d = 1 ∨ d = -1)
    {y : EuclideanSpace ℝ (Fin n)} (h : ∀ l, morseSign i l = d → y l = 0) :
    ∀ l, morseSign i l = d → L y l = 0 := by
  rw [forall_eq_zero_iff_rateMap hd] at h ⊢
  rw [← hL, h, map_smul]

/-- A point of a cube with the growing coordinates zero stays in it. -/
theorem linFlow_mem_coordBox_of_zero {r d t : ℝ} (hd : d = 1 ∨ d = -1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ coordBox r)
    (h : ∀ l, morseSign i l = d → y l = 0) (ht : 0 ≤ d * t) : linFlow i t y ∈ coordBox r :=
  fun l => by
    by_cases hl : morseSign i l = d
    · simpa [h l hl] using (abs_nonneg _).trans (hy l)
    · refine le_trans ?_ (hy l)
      rw [linFlow_apply, abs_mul, abs_exp]
      refine mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 ?_)
      rcases morseSign_eq_or i l with e | e <;> rcases hd with rfl | rfl <;> simp [e] at hl ⊢ <;>
        linarith

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

omit [IsManifold (𝓡 n) ∞ M] in
/-- A chart of the maximal atlas is a local diffeomorphism on its source. -/
theorem isLocalDiffeomorphAt_of_mem_maximalAtlas
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {x : M} (hx : x ∈ φ.source) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ φ x :=
  ⟨⟨φ.toPartialEquiv, φ.open_source, φ.open_target, contMDiffOn_of_mem_maximalAtlas hφ,
    contMDiffOn_symm_of_mem_maximalAtlas hφ⟩, hx, fun _ _ => rfl⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- The inverse of a chart of the maximal atlas is a local diffeomorphism on the target. -/
theorem isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ φ.target) : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ φ.symm y :=
  ⟨⟨φ.symm.toPartialEquiv, φ.open_target, φ.open_source, contMDiffOn_symm_of_mem_maximalAtlas hφ,
    contMDiffOn_of_mem_maximalAtlas hφ⟩, hy, fun _ _ => rfl⟩

variable [T2Space M] [T2Space N] {X : M → EuclideanSpace ℝ (Fin n)}
  {Y : N → EuclideanSpace ℝ (Fin n)} {fM : ℝ → M → M} {fN : ℝ → N → N} {ι : Type*}
  {c : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  {c' : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}
  {p : ι → M} {q : ι → N} {r r' : ι → ℝ}

/-- A map commuting with the flows on an invariant open set extends over the orbits of boxes about
linear zeros, where it is prescribed by linear maps commuting with the rates. -/
theorem exists_linear_extension (hM : IsFlowOf fM X) (hN : IsFlowOf fN Y)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) N))
    (hc : ∀ a, IsLinearChart X (p a) i (c a)) (hc' : ∀ a, IsLinearChart Y (q a) i (c' a))
    (hr : ∀ a, 0 < r a) (hr₁ : ∀ a, coordBox (r a) ⊆ (c a).target)
    (hr₂ : ∀ a, coordBox (r' a) ⊆ (c' a).target) (hp : Function.Injective p)
    {L : ι → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hL : ∀ a y, L a (rateMap i y) = rateMap i (L a y))
    {U : ι → Set (EuclideanSpace ℝ (Fin n))} (hU : ∀ a, IsOpen (U a))
    (hU₁ : ∀ a, U a ⊆ coordBox (r a)) (hU₂ : ∀ a, ∀ y ∈ U a, L a y ∈ coordBox (r' a))
    {W : Set M} {g : M → N} (hW : IsOpen W) (hinv : ∀ x t, x ∈ W → fM t x ∈ W)
    (hg : ∀ x t, x ∈ W → g (fM t x) = fN t (g x))
    (hgd : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ g x) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (hout : ∀ a, ∀ y ∈ U a, (c a).symm y ∉ W → ∀ l, morseSign i l = d → y l = 0)
    (hgl : ∀ a, ∀ y ∈ U a, (c a).symm y ∈ W → g ((c a).symm y) = (c' a).symm (L a y)) :
    ∃ h : M → N, EqOn h g W ∧ (∀ a, ∀ y ∈ U a, h ((c a).symm y) = (c' a).symm (L a y)) ∧
      ∀ x ∈ W ∪ ⋃ a, {x | ∃ t, fM t x ∈ (c a).source ∩ c a ⁻¹' U a},
        IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ h x ∧ ∀ t, h (fM t x) = fN t (h x) := by
  set B : ι → Set M := fun a => (c a).source ∩ c a ⁻¹' U a
  set l : ι → M → N := fun a x => (c' a).symm (L a (c a x))
  have hzero : ∀ a, ∀ x ∈ B a, x ∉ W → ∀ j, morseSign i j = d → c a x j = 0 := fun a x hx hw =>
    hout a _ hx.2 (by rwa [(c a).left_inv hx.1])
  -- Forwards in the direction `d`, an orbit outside `W` moves linearly in its box.
  have fwd : ∀ a x t, x ∈ B a → fM t x ∈ B a → x ∉ W → 0 ≤ d * t →
      l a (fM t x) = fN t (l a x) := fun a x t hx _ hw ht => by
    have h0 := hzero a x hx hw
    have hm := linFlow_mem_coordBox_of_zero hd (hU₁ a hx.2) h0 ht
    have hm' := linFlow_mem_coordBox_of_zero hd (hU₂ a _ hx.2)
      (forall_map_eq_zero_of_commutes (hL a) hd h0) ht
    simp only [l]
    rw [(hc a).flow_eq hM hX (hr₁ a) hx.1 (hU₁ a hx.2) hm, (c a).right_inv (hr₁ a hm),
      linFlow_map_of_commutes (hL a), ← (hc' a).flow_symm hN hY (hr₂ a) (hU₂ a _ hx.2) hm']
  have hlim : ∀ a x, x ∈ B a → x ∉ W → Tendsto (fun t => fM (d * t) x) atTop (𝓝 (p a)) :=
    fun a x hx hw => ((hc a).tendsto_iff hM hX hd (hr a) (hr₁ a)).2
      ⟨0, by rw [hM.map_zero]; exact hx.1, by rw [hM.map_zero]; exact hU₁ a hx.2,
        by rw [hM.map_zero]; exact hzero a x hx hw⟩
  obtain ⟨h, h₁, h₂, h₃⟩ := exists_equivariant_extension hM hN (B := B) (l := l) hW
    (fun a => (c a).isOpen_inter_preimage (hU a)) hinv hg
    (fun a x hx hw => by
      have := hgl a _ hx.2 (by rwa [(c a).left_inv hx.1])
      rw [(c a).left_inv hx.1] at this
      exact this.symm)
    (fun a b x t hw hx hz => by
      have hwz : fM t x ∉ W := fun h => hw (hM.neg_apply t x ▸ hinv _ (-t) h)
      have hab : a = b := hp <| tendsto_nhds_unique (hlim a x hx hw) <| by
        refine ((hlim b _ hz hwz).comp
          (tendsto_atTop_add_const_right atTop (-(d * t)) tendsto_id)).congr fun s => ?_
        change fM (d * (s + -(d * t))) (fM t x) = fM (d * s) x
        rw [← hM.map_add]
        congr 1
        rcases hd with rfl | rfl <;> ring
      subst hab
      rcases le_total 0 (d * t) with ht | ht
      · exact fwd a x t hx hz hw ht
      · have := fwd a (fM t x) (-t) hz (by rwa [hM.neg_apply]) hwz (by linarith)
        rw [hM.neg_apply] at this
        rw [this, hN.apply_neg])
    hgd (fun a x hx => by
      refine ((isLocalDiffeomorphAt_of_mem_maximalAtlas (hc a).mem_atlas hx.1).comp (𝓡 n) _
        ((L a).toDiffeomorph.isLocalDiffeomorph _)).comp (𝓡 n) N ?_
      exact isLocalDiffeomorphAt_symm_of_mem_maximalAtlas (hc' a).mem_atlas
        (hr₂ a (hU₂ a _ hx.2)))
  refine ⟨h, h₁, fun a y hy => ?_, h₃⟩
  have hy' := hr₁ a (hU₁ a hy)
  rw [h₂ a (show (c a).symm y ∈ B a from ⟨(c a).map_target hy', by
    rw [mem_preimage, (c a).right_inv hy']; exact hy⟩)]
  simp only [l, (c a).right_inv hy']

end Canon
