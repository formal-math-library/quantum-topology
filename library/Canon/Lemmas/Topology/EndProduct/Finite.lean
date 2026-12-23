/-
Embeddings of half-open cylinders have products above them over finitely many points.
-/
import Canon.Lemmas.Topology.EndProduct.Remainder
import Mathlib.Topology.Separation.Connected

/-!
# Products over finitely many points

An embedding of half-open cylinders may keep the lines over finitely many points.  The image of the
smaller cylinder over such a point consists of the points below some height, and what it leaves
there is a vertical interval.

## Main result

* `EndProduct.exists_isProductAbove_of_finite`: the product.
-/

open Set Function Topology
open scoped unitInterval

namespace EndProduct

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : Y × Ioc (0 : ℝ) 1 → X × Ioc (0 : ℝ) 1}

/-- Over a finite set that the embedding `j` keeps, the image of the smaller cylinder consists of
the points below some heights. -/
theorem IsEndEmbedding.exists_height [CompactSpace X] [T1Space X] (hj : IsEndEmbedding j)
    {V : Set X} (hV : V.Finite) {V' : Set Y} (hjV : ∀ q, (j q).1 ∈ V ↔ q.1 ∈ V') {x : X}
    (hx : x ∈ V) :
    ∃ h : Ioc (0 : ℝ) 1, (∀ t, (x, t) ∈ j '' {q | (q.2 : ℝ) < 1} ↔ t < h) ∧
      ∀ t, (x, t) ∈ j '' {q | (q.2 : ℝ) = 1} ↔ t = h := by
  have hjc := hj.isClosedEmbedding.continuous
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioc
  -- the lines of the smaller cylinder lie over points
  have hline : ∀ y ∈ V', ∀ s t, (j (y, s)).1 = (j (y, t)).1 := fun y hy s t => by
    by_contra hne
    have hc : Continuous fun s => (j (y, s)).1 := by fun_prop
    refine IsPreconnected.infinite_of_nontrivial (isPreconnected_range hc)
      ⟨_, mem_range_self s, _, mem_range_self t, hne⟩ (hV.subset ?_)
    rintro _ ⟨s, rfl⟩
    exact (hjV (y, s)).2 hy
  -- the heights on a line are connected, and some of them are small
  have hiv : ∀ y a b (t : Ioc (0 : ℝ) 1), (j (y, a)).2 ≤ t → t ≤ (j (y, b)).2 →
      ∃ u : I, (j (y, heightBetween a b u)).2 = t := fun y a b t ha hb =>
    mem_range_of_exists_le_of_exists_ge (f := fun u : I => (j (y, heightBetween a b u)).2)
      (by fun_prop) ⟨0, by rwa [heightBetween_zero]⟩ ⟨1, by rwa [heightBetween_one]⟩
  have hsmall := fun t : Ioc (0 : ℝ) 1 => hj.exists_forall_apply_lt t.2.1
  obtain ⟨ε, hε, hεj⟩ := hj.exists_mem_range
  let t₀ : Ioc (0 : ℝ) 1 := ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _⟩
  obtain ⟨⟨y, s₀⟩, hs₀⟩ := hεj (x, t₀) ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hy : y ∈ V' := (hjV (y, s₀)).1 (by rw [hs₀]; exact hx)
  have hyx : ∀ s, (j (y, s)).1 = x := fun s => (hline y hy s s₀).trans (congrArg Prod.fst hs₀)
  -- there is only one line over `x`
  have huniq : ∀ y' s, (j (y', s)).1 = x → y' = y := fun y' s hs => by
    have hy' : y' ∈ V' := (hjV (y', s)).1 (by rw [hs]; exact hx)
    obtain ⟨a, ha⟩ := hsmall t₀
    obtain ⟨b, hb⟩ := hsmall (j (y', a)).2
    obtain ⟨u, hu⟩ := hiv y b s₀ (j (y', a)).2 (hb (y, b) le_rfl).le
      (by rw [hs₀]; exact (ha (y', a) le_rfl).le)
    have h : j (y', a) = j (y, heightBetween b s₀ u) :=
      Prod.ext ((hline y' hy' a s).trans (hs.trans (hyx _).symm)) hu.symm
    exact congrArg Prod.fst (hj.isClosedEmbedding.injective h)
  have h1 : j (y, ⟨1, one_pos, le_rfl⟩) = (x, (j (y, ⟨1, one_pos, le_rfl⟩)).2) :=
    Prod.ext (hyx _) rfl
  refine ⟨(j (y, ⟨1, one_pos, le_rfl⟩)).2, fun t => ⟨?_, fun ht => ?_⟩, fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨y', s⟩, hs, e⟩
    obtain rfl := huniq y' s (congrArg Prod.fst e)
    by_contra ht
    obtain ⟨a, ha⟩ := hsmall (j (y', ⟨1, one_pos, le_rfl⟩)).2
    obtain ⟨u, hu⟩ := hiv y' (min a s) s _ (ha (y', min a s) (min_le_left _ _)).le
      (by rw [e]; exact not_lt.1 ht)
    have h2 : j (y', heightBetween (min a s) s u) = j (y', ⟨1, one_pos, le_rfl⟩) :=
      Prod.ext ((hyx _).trans (hyx _).symm) hu
    have h3 := congrArg (fun q => (q.2 : ℝ)) (hj.isClosedEmbedding.injective h2)
    have hs' : (s : ℝ) < 1 := hs
    have has : ((min a s : Ioc (0 : ℝ) 1) : ℝ) ≤ s := min_le_right a s
    exact (heightBetween_lt (has.trans_lt hs') hs' u).ne h3
  · obtain ⟨a, ha⟩ := hsmall t
    obtain ⟨u, hu⟩ := hiv y a ⟨1, one_pos, le_rfl⟩ t (ha (y, a) le_rfl).le ht.le
    refine ⟨(y, heightBetween a ⟨1, one_pos, le_rfl⟩ u), lt_of_le_of_ne
      (heightBetween a ⟨1, one_pos, le_rfl⟩ u).2.2 fun h => ?_, Prod.ext (hyx _) hu⟩
    rw [show heightBetween a ⟨1, one_pos, le_rfl⟩ u = ⟨1, one_pos, le_rfl⟩ from Subtype.ext h] at hu
    exact ht.ne hu.symm
  · rintro ⟨⟨y', s⟩, hs, e⟩
    obtain rfl := huniq y' s (congrArg Prod.fst e)
    obtain rfl : s = ⟨1, one_pos, le_rfl⟩ := Subtype.ext hs
    exact (congrArg Prod.snd e).symm
  · rintro rfl
    exact ⟨_, rfl, h1⟩

/-- **Over finitely many points that the embedding keeps there is a product** along the vertical
lines. -/
theorem exists_isProductAbove_of_finite [CompactSpace X] [T1Space X]
    {k : Y × Ioo (0 : ℝ) 2 → X × Ioc (0 : ℝ) 1} (hj : IsEndEmbedding (k ∘ inclusion)) {V : Set X}
    (hV : V.Finite) {V' : Set Y} (hkV : ∀ q, (k q).1 ∈ V ↔ q.1 ∈ V') :
    ∃ Φ, IsProductAbove (k ∘ inclusion) V Φ ∧ ∀ x ∈ V, ∀ t, (Φ (x, t)).1 = x := by
  have h := fun x hx => hj.exists_height hV (fun q => hkV (inclusion q)) (x := x) hx
  choose! h hlt heq using h
  have h1 : ∀ x ∈ V, (h x : ℝ) < 1 := fun x hx => by
    obtain ⟨q, -, e⟩ := (heq x hx _).2 rfl
    exact (congrArg (fun p => (p.2 : ℝ)) e).symm.trans_lt (hj.lt_one q)
  have : Finite V := hV
  exact ⟨fun q => (q.1, heightBetween (h q.1) ⟨1, one_pos, le_rfl⟩ q.2),
    isProductAbove_of_height (continuousOn_iff_continuous_domRestrict.2
      continuous_of_discreteTopology) h1 hlt heq fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end EndProduct
