import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossExists
import Canon.Lemmas.RefinedNotions.StringNet.DrawnLoop
import Canon.Lemmas.RefinedNotions.StringNet.LoopAgreement
import Canon.Lemmas.RefinedNotions.StringNet.SmallLoop
import Canon.TensorCat.DrinfeldCenter.Rigid

/-!
# Loops along the boundary circles and small loops round the marked points

A disc is glued to every boundary circle of a surface. A loop along such a circle, which crosses the
leg there by the half-braiding, becomes a small loop round the marked point in the disc.

## Main results

* `RefinedNotions.StringNet.IsFilling.frequently_isCrossLoop`: the loop of a drawn graph.
* `RefinedNotions.StringNet.IsFilling.exists_frequently_crossLoop`: the loops as operators.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory ExactPairing TensorCat Set Function Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe w s t v u

/-- **A change of the height between two heights** that moves a given height up to another one. -/
theorem exists_liftTo {a b x d : ℝ} (hab : a < b) (hbx : b ≤ x) (hxd : x < d) : ∃ f : ℝ ≃o ℝ,
    HasPieces (0 < ·) f ∧ (∀ y ∉ Ioo a d, f y = y) ∧ f b = x := by
  have h1 : 0 < (x - a) / (b - a) := div_pos (by linarith) (by linarith)
  have h2 : 0 < (d - x) / (d - b) := div_pos (by linarith) (by linarith)
  have h1' : 1 ≤ (x - a) / (b - a) := (one_le_div (by linarith)).2 (by linarith)
  have h2' : (d - x) / (d - b) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  set g₁ := affineIso h1 (a - (x - a) / (b - a) * a)
  set g₂ := affineIso h2 (d - (d - x) / (d - b) * d)
  have e : ∀ y, maxIso (OrderIso.refl ℝ) (minIso g₁ g₂) y = max y (min (g₁ y) (g₂ y)) :=
    fun _ => rfl
  have e₁ : ∀ y, g₁ y = a + (x - a) / (b - a) * (y - a) := fun y => by
    rw [affineIso_apply]
    ring
  have e₂ : ∀ y, g₂ y = d + (d - x) / (d - b) * (y - d) := fun y => by
    rw [affineIso_apply]
    ring
  refine ⟨maxIso (OrderIso.refl ℝ) (minIso g₁ g₂),
    hasPieces_refl.max ((hasPieces_affineIso _ _).min (hasPieces_affineIso _ _)),
    fun y hy => (e y).trans (max_eq_left ?_), ?_⟩
  · rcases le_or_gt y a with h | h
    · exact min_le_of_left_le (by rw [e₁]; nlinarith)
    · have h : d ≤ y := not_lt.1 fun h' => hy ⟨h, h'⟩
      exact min_le_of_right_le (by rw [e₂]; nlinarith)
  · have hb₁ : g₁ b = x := by
      rw [e₁, div_mul_cancel₀ _ (by linarith)]
      ring
    have hb₂ : g₂ b = x := by
      rw [e₂, ← neg_sub d b, mul_neg, div_mul_cancel₀ _ (by linarith)]
      ring
    rw [e, hb₁, hb₂, min_self, max_eq_right hbx]

/-- **Two graphs that are one edge in a disc**, drawn along the same path up to the rim: what occurs
outside the disc occurs outside the rim. -/
theorem occursOutside_of_ray {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [RightRigidCategory C] {X : Type t} {G G' : GraphData C X} {B R : Set X} {ρ : ℝ → X}
    (h : G.OccursOutside G' B) (hR : ρ 1 ∈ R) {p : Fin G.numVertices} {e : Fin G.numEdges}
    {p' : Fin G'.numVertices} {e' : Fin G'.numEdges} {κ κ' : ℝ}
    (hp : G.vertex p = ρ 0) (hp' : G'.vertex p' = ρ 0)
    (hpe : G.halfEdges p = [(e, true)]) (hpe' : G'.halfEdges p' = [(e', true)])
    (hc : G.vertexColour p = 0) (hc' : G'.vertexColour p' = 0) (hec : G'.colour e' = G.colour e)
    (hκ : κ ∈ Ioc (0 : ℝ) 1) (hκ' : κ' ∈ Ioc (0 : ℝ) 1)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, G.edge e (κ * s) = ρ s)
    (he' : ∀ s ∈ Icc (0 : ℝ) 1, G'.edge e' (κ' * s) = ρ s)
    (hv : ∀ w, G.vertex w ∈ B → G.vertex w ∉ R → w = p)
    (hu : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, G.edge d t ∈ B → G.edge d t ∉ R → d = e ∧ t < κ) :
    G.OccursOutside G' R := by
  obtain ⟨h₁, h₂⟩ := h
  have hκ0 : κ ≠ 0 := hκ.1.ne'
  have hpos : 0 < κ' / κ := div_pos hκ'.1 hκ.1
  have mono : StrictMono fun t : ℝ => κ' / κ * t := fun x y hxy =>
    mul_lt_mul_of_pos_left hxy hpos
  have cont : Continuous fun t : ℝ => κ' / κ * t := continuous_const.mul continuous_id
  have key : ∀ t ∈ Icc 0 κ, κ' / κ * t ∈ Icc (0 : ℝ) 1 ∧
      G'.edge e' (κ' / κ * t) = G.edge e t := by
    intro t ht
    have hs : t / κ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hκ.1.le, (div_le_one hκ.1).2 ht.2⟩
    have e₁ : κ' / κ * t = κ' * (t / κ) := by ring
    have e₂ : κ * (t / κ) = t := by field_simp
    rw [e₁]
    refine ⟨⟨mul_nonneg hκ'.1.le hs.1, mul_le_one₀ hκ'.2 hs.1 hs.2⟩, ?_⟩
    rw [he' _ hs, ← he _ hs, e₂]
  refine ⟨?_, ?_⟩
  · intro d a ha b hb hab hd
    by_cases hB : ∃ t ∈ Icc a b, G.edge d t ∈ B
    · obtain ⟨t, ht, htB⟩ := hB
      have h01 : ∀ x ∈ Icc a b, x ∈ Icc (0 : ℝ) 1 := fun x hx =>
        ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
      obtain ⟨rfl, htκ⟩ := hu d t (h01 t ht) htB (hd t ht)
      have hlt : ∀ x ∈ Icc a b, x < κ := by
        intro x hx
        by_contra hx'
        refine hd κ ⟨ht.1.trans htκ.le, (not_lt.1 hx').trans hx.2⟩ ?_
        have h1 := he 1 ⟨zero_le_one, le_rfl⟩
        rw [mul_one] at h1
        rwa [h1]
      have hI : ∀ x ∈ Icc a b, x ∈ Icc 0 κ := fun x hx => ⟨(h01 x hx).1, (hlt x hx).le⟩
      exact ⟨e', fun t => κ' / κ * t, hec, mono.strictMonoOn _, cont.continuousOn,
        fun x hx => (key x (hI x hx)).1, fun x hx => (key x (hI x hx)).2⟩
    · exact h₁ d a ha b hb hab fun t ht htB => hB ⟨t, ht, htB⟩
  · intro w hw
    by_cases hB : G.vertex w ∈ B
    · have hwp := hv w hB hw
      subst hwp
      have hends : G.ends w = G'.ends p' := by simp [GraphData.ends, hpe, hpe', hec]
      refine ⟨p', hp'.trans hp.symm, hends, ?_, ?_⟩
      · rw [hc, hc', Limits.zero_comp]
      · intro i a ha
        rw [hpe] at ha
        rcases i with _ | i
        · obtain rfl : (e, true) = a := by simpa using ha
          exact ⟨(e', true), by rw [hpe']; rfl, κ, hκ, fun t => κ' / κ * t, mul_zero _,
            mono.strictMonoOn _, cont.continuousOn, fun x hx => (key x hx).1,
            fun x hx => (key x hx).2⟩
        · simp at ha
    · exact h₂ w hB

/-- **The ray to the middle of a side** of the square leaves the square there. -/
theorem rim_mem_and_le_one : rim (5 / 8) ∈ unitSquare ∧
    ∀ s : ℝ, AffineMap.lineMap squareCentre (rim (5 / 8)) s ∈ unitSquare → s ≤ 1 := by
  constructor
  · norm_num [rim, unitSquare, Complex.mem_reProdIm]
  · intro s hs
    norm_num [AffineMap.lineMap_apply, rim, unitSquare, squareCentre, Complex.mem_reProdIm] at hs
    casesm* _ ∧ _
    linarith

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} [Fintype A] {c : Collars σ A} {τ : SurfaceOrientation T}
  {ι : S → T} {h : A → ℂ → T}

/-- **The edge at a vertex with one edge** meets the rest of the graph at its other end only. -/
theorem leg_unique {I : Type*} {P : Set S} {v : I → ℝ → S} {V : I → C} (G : MarkedGraph σ P v V)
    {p : Fin G.1.numVertices} {e : Fin G.1.numEdges} (hp : G.1.halfEdges p = [(e, true)]) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) : (∀ w, G.1.vertex w = G.1.edge e x → w = p) ∧
      ∀ d, ∀ y ∈ Icc (0 : ℝ) 1, G.1.edge d y = G.1.edge e x → d = e ∧ y = x := by
  have hs : G.1.source e = p :=
    (G.1.mem_halfEdges p (e, true)).1 (by rw [hp]; exact List.mem_singleton.2 rfl)
  have h0 : G.1.edge e 0 = G.1.vertex p := (G.1.edge_zero e).trans (congrArg G.1.vertex hs)
  have hin : ∀ (d : Fin G.1.numEdges), ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w : Fin G.1.numVertices,
      G.1.vertex w ≠ G.1.edge d t := fun d t ht w hw => (G.1.edge_mem d t ht).2 ⟨w, hw⟩
  rcases hx.1.eq_or_lt with rfl | hx0
  · refine ⟨fun w hw => G.1.vertex_injective (hw.trans h0), fun d y hy hdy => ?_⟩
    have hdp := hdy.trans h0
    rcases hy.1.eq_or_lt with rfl | hy0
    · have hd : G.1.source d = p := G.1.vertex_injective ((G.1.edge_zero d).symm.trans hdp)
      have hm : (d, true) ∈ G.1.halfEdges p := (G.1.mem_halfEdges p (d, true)).2 hd
      rw [hp] at hm
      exact ⟨(Prod.mk.inj (List.mem_singleton.1 hm)).1, rfl⟩
    · rcases hy.2.eq_or_lt with rfl | hy1
      · have hd : G.1.target d = p := G.1.vertex_injective ((G.1.edge_one d).symm.trans hdp)
        have hm : (d, false) ∈ G.1.halfEdges p := (G.1.mem_halfEdges p (d, false)).2 hd
        rw [hp] at hm
        simp at hm
      · exact absurd hdp.symm (hin d y ⟨hy0, hy1⟩ p)
  · have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx.2⟩
    refine ⟨fun w hw => absurd hw (hin e x hxI w), fun d y hy hdy => ?_⟩
    rcases hy.1.eq_or_lt with rfl | hy0
    · exact absurd ((G.1.edge_zero d).symm.trans hdy) (hin e x hxI _)
    · rcases hy.2.eq_or_lt with rfl | hy1
      · exact absurd ((G.1.edge_one d).symm.trans hdy) (hin e x hxI _)
      · by_cases hne : d = e
        · subst hne
          exact ⟨rfl, G.1.edge_injOn _ ⟨hy0, hy1⟩ hxI hdy⟩
        · exact absurd hdy (G.1.edge_disjoint d e hne y ⟨hy0, hy1⟩ x hxI)

/-- **A small loop round a marked point** changes the graph on the rim of the small disc only. -/
theorem eventually_agreeOutside_rim {I : Type*} {P : Set S} {v : I → ℝ → S} {V : I → C} {i : I}
    {d : ℂ → S} {θ : ℝ} (hd : IsEmbeddedDisc σ univ d) (hi : d squareCentre = v i 0) {q : ℝ}
    (hq : 0 < q) (hθ : θ ∈ Icc (0 : ℝ) 1) (hm : rim θ ∈ unitSquare)
    (hside : ∀ s : ℝ, AffineMap.lineMap squareCentre (rim θ) s ∈ unitSquare → s ≤ 1)
    (hleg : ∀ s ∈ Icc (0 : ℝ) 1, v i (q * s) = d (AffineMap.lineMap squareCentre (rim θ) s))
    (y : Center C) (B : C) (G : MarkedGraph σ P v V) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ L : MarkedGraph σ P v V,
      IsCrossLoop d θ r y B G.1.toGraphData L.1.toGraphData →
        G.1.toGraphData.AgreeOutside L.1.toGraphData
          (shrunkDisc d r '' (rim '' Icc (0 : ℝ) 1)) := by
  have := σ.t2Space
  obtain ⟨p, e, hp, hpe, hpc, hec, κ, hκ, ε, hε, hκε, hlin, K, hK, hiK, hrest⟩ :=
    exists_leg_ray (G := G) hd hi hq hθ hleg
  have hO : Kᶜ ∈ 𝓝 (d squareCentre) := by
    rw [hi]
    exact hK.isOpen_compl.mem_nhds hiK
  filter_upwards [eventually_shrunkDisc_subset hd hO, Ioo_mem_nhdsGT (half_pos hε.1)] with r hB hr
  rintro L ⟨h₁, h₂, p', q', e', l, l', hp', -, -, hpe', -, he', -⟩
  have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, by linarith [hr.2, hε.2, hε.1]⟩
  have hκr : κ * r < 1 :=
    (mul_lt_mul_of_pos_left (by linarith [hr.2, hε.1] : r < ε) hκ).trans_le hκε
  have hρ : ∀ s : ℝ, shrunkDisc d r (AffineMap.lineMap squareCentre (rim θ) s) =
      d (AffineMap.lineMap squareCentre (rim θ) (r * s)) := fun s => by
    simp only [shrunkDisc, Function.comp_apply, AffineMap.homothety_apply,
      AffineMap.lineMap_apply, vadd_vsub, smul_smul]
  have hρ0 : shrunkDisc d r (AffineMap.lineMap squareCentre (rim θ) (0 : ℝ)) = v i 0 := by
    rw [hρ, mul_zero, AffineMap.lineMap_apply_zero, hi]
  have hR : shrunkDisc d r (AffineMap.lineMap squareCentre (rim θ) (1 : ℝ)) ∈
      shrunkDisc d r '' (rim '' Icc (0 : ℝ) 1) := by
    rw [AffineMap.lineMap_apply_one]
    exact ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
  -- inside the rim, both graphs are the edge from the marked point
  have hG : ∀ x ∈ G.1.support, x ∈ shrunkDisc d r '' unitSquare →
      x ∉ shrunkDisc d r '' (rim '' Icc (0 : ℝ) 1) → ∃ s ∈ Ico 0 r, x = G.1.edge e (κ * s) := by
    intro x hx hxB hxR
    obtain ⟨s, hs, rfl⟩ := hrest x hx (hB hxB)
    obtain ⟨z, hz, hze⟩ := hxB
    have hsm : AffineMap.lineMap squareCentre (rim θ) s ∈ unitSquare := by
      have h := homothety_mem_unitSquare
        (⟨hs.1, by linarith [hs.2, hε.2, hε.1]⟩ : s ∈ Icc (0 : ℝ) 1) hm
      rwa [AffineMap.homothety_eq_lineMap] at h
    have e₁ : AffineMap.homothety squareCentre r z =
        AffineMap.lineMap squareCentre (rim θ) s :=
      hd.injOn (homothety_mem_unitSquare hr1 hz) hsm hze
    simp only [AffineMap.homothety_apply, AffineMap.lineMap_apply] at e₁
    have e₂ := vadd_right_cancel _ e₁
    have e₃ : AffineMap.lineMap squareCentre (rim θ) (s / r) = z := by
      rw [AffineMap.lineMap_apply, div_eq_inv_mul, mul_smul, ← e₂, inv_smul_smul₀ hr.1.ne',
        vsub_vadd]
    have hsr : s ≤ r := (div_le_one hr.1).1 (hside _ (by rw [e₃]; exact hz))
    refine ⟨s, ⟨hs.1, hsr.lt_of_ne fun h => hxR ?_⟩,
      (hlin s ⟨hs.1, by linarith [hs.2, hε.1]⟩).symm⟩
    have h' := hR
    rw [hρ, mul_one] at h'
    rwa [h]
  have hL : ∀ x ∈ L.1.support, x ∈ shrunkDisc d r '' unitSquare →
      x ∉ shrunkDisc d r '' (rim '' Icc (0 : ℝ) 1) →
        ∃ s ∈ Ico (0 : ℝ) 1, x = L.1.edge e' s := by
    intro x hx hxB hxR
    obtain ⟨z, hz | hz, rfl⟩ := h₂ ⟨hx, hxB⟩
    · rw [segment_eq_image_lineMap] at hz
      obtain ⟨s, hs, rfl⟩ := hz
      refine ⟨s, ⟨hs.1, hs.2.lt_of_ne ?_⟩, (he' s hs).1.symm⟩
      rintro rfl
      exact hxR hR
    · exact absurd ⟨z, hz, rfl⟩ hxR
  have hκs : ∀ s ∈ Ico 0 r, κ * s ∈ Ico (0 : ℝ) 1 := fun s hs =>
    ⟨mul_nonneg hκ.le hs.1, (mul_lt_mul_of_pos_left hs.2 hκ).trans hκr⟩
  -- the colours of the loop at the marked point
  obtain ⟨p₂, e₂, hp₂, hpe₂, hpc₂, hec₂, -⟩ := exists_leg_ray (G := L) hd hi hq hθ hleg
  have hpp : p₂ = p' := (leg_unique L hpe' ⟨le_rfl, one_pos⟩).1 p₂
    (hp₂.trans (hρ0.symm.trans (he' 0 ⟨le_rfl, zero_le_one⟩).1.symm))
  subst hpp
  have hee : e₂ = e' := by simpa using hpe₂.symm.trans hpe'
  subst hee
  have hv₁ := hp.trans hρ0.symm
  have hv₂ := hp₂.trans hρ0.symm
  have hκ₁ : κ * r ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hκ hr.1, hκr.le⟩
  have hκ₂ : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hed₁ : ∀ s ∈ Icc (0 : ℝ) 1, G.1.edge e (κ * r * s) =
      shrunkDisc d r (AffineMap.lineMap squareCentre (rim θ) s) := fun s hs => by
    have h := mul_le_of_le_one_right hr.1.le hs.2
    rw [mul_assoc, hlin (r * s) ⟨mul_nonneg hr.1.le hs.1, by linarith [hr.2, hε.1]⟩, hρ]
  have hed₂ : ∀ s ∈ Icc (0 : ℝ) 1, L.1.edge e₂ (1 * s) =
      shrunkDisc d r (AffineMap.lineMap squareCentre (rim θ) s) := fun s hs => by
    rw [one_mul]
    exact (he' s hs).1
  refine ⟨occursOutside_of_ray
      (ρ := fun s : ℝ => shrunkDisc d r (AffineMap.lineMap squareCentre (rim θ) s))
      h₁.1 hR hv₁ hv₂ hpe hpe₂ hpc hpc₂ (hec₂.trans hec.symm) hκ₁ hκ₂ hed₁ hed₂ ?_ ?_,
    occursOutside_of_ray
      (ρ := fun s : ℝ => shrunkDisc d r (AffineMap.lineMap squareCentre (rim θ) s))
      h₁.2 hR hv₂ hv₁ hpe₂ hpe hpc₂ hpc (hec.trans hec₂.symm) hκ₂ hκ₁ hed₂ hed₁ ?_ ?_⟩
  · intro w hwB hwR
    obtain ⟨s, hs, hx⟩ := hG _ (.inl ⟨w, rfl⟩) hwB hwR
    exact (leg_unique G hpe (hκs s hs)).1 w hx
  · intro a t ht haB haR
    obtain ⟨s, hs, hx⟩ := hG _ (.inr (mem_iUnion.2 ⟨a, t, ht, rfl⟩)) haB haR
    obtain ⟨h, h'⟩ := (leg_unique G hpe (hκs s hs)).2 a t ht hx
    exact ⟨h, h'.trans_lt (mul_lt_mul_of_pos_left hs.2 hκ)⟩
  · intro w hwB hwR
    obtain ⟨s, hs, hx⟩ := hL _ (.inl ⟨w, rfl⟩) hwB hwR
    exact (leg_unique L hpe₂ hs).1 w hx
  · intro a t ht haB haR
    obtain ⟨s, hs, hx⟩ := hL _ (.inr (mem_iUnion.2 ⟨a, t, ht, rfl⟩)) haB haR
    obtain ⟨h, h'⟩ := (leg_unique L hpe₂ hs).2 a t ht hx
    exact ⟨h, h'.trans_lt hs.2⟩

/-- **A loop along a boundary circle** becomes a small loop round the marked point when a disc is
glued to the circle. -/
theorem IsFilling.frequently_isCrossLoop [DecidableEq A] (H : IsFilling c τ ι h)
    (hC : IsUnitCentral C) {Y : A → C}
    (Γ : GraphWithLegs σ c.interior (c.value fun a => legValue (Y a))) (f : A) (B : C)
    {β : HalfBraiding (Y f)} {β' : HalfBraiding ((Y f)ᘁ : C)}
    (hβ : ∀ U, (β'.β U).hom = rotate (Y f) ((Y f)ᘁ : C) (β.β U).inv) : ∃ᶠ r in 𝓝[>] (0 : ℝ),
      ∃ L : MarkedGraph τ (range fun a => h a squareCentre) (ray h) fun a => (Y a)ᘁ,
        IsCrossLoop (h f) (5 / 8) r (⟨_, β'⟩ : Center C) B (H.straight Γ).1.toGraphData
          L.1.toGraphData ∧ markedMk k L = markedMk k (H.capped (fun _ => rfl) (collarInsertion Γ
            (update (fun a => identityGraph (legValue (Y a))) f
              (loopTube (Y f) B true (letterCrossing (⟨Y f, β⟩ : Center C) (B, true)))))) := by
  have := τ.t2Space
  -- small loops of the radii `2 ^ (-n)`
  have hr : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-n : ℤ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n =>
      (by positivity : (0 : ℝ) < 2 ^ (-n : ℤ))⟩
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
  refine hr.frequently (Eventually.frequently ?_)
  filter_upwards [hr.eventually (exists_isCrossLoop (finite_range _) (H.disc f)
    (i := f) (τ := 5 / 8) (ray_zero h f).symm one_pos (m := 2) (by norm_num)
      (fun s _ => by rw [one_mul]; rfl) (y := ⟨_, β'⟩) rfl B (H.straight Γ)), eventually_ge_atTop 3,
    hr.eventually (eventually_agreeOutside_rim (i := f) (θ := 5 / 8) (H.disc f)
      (ray_zero h f).symm one_pos ⟨by norm_num, by norm_num⟩ rim_mem_and_le_one.1
      rim_mem_and_le_one.2 (fun s _ => by rw [one_mul]; rfl) (⟨_, β'⟩ : Center C) B
      (H.straight Γ))]
    with n ⟨L, hL⟩ hn hag
  refine ⟨L, hL, ?_⟩
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast hn
  -- a change of the height that moves the loop up
  obtain ⟨f₁, p₁, id₁, h₁⟩ := exists_liftTo (a := -3) (b := -2) (x := 3 / 8) (d := 7 / 16)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f₂, p₂, id₂, h₂⟩ := exists_liftTo (a := -n - 1) (b := -n) (x := 1 / 8) (d := 3 / 8)
    (by linarith) (by linarith) (by norm_num)
  have hagree : (H.straight Γ).1.toGraphData.AgreeOutside L.1.toGraphData
      (shrunkDisc (h f) (2 ^ (-(n : ℤ))) '' (rim '' Icc (0 : ℝ) 1)) := hag L hL
  set g : A → ℝ ≃o ℝ := update (fun _ => OrderIso.refl ℝ) f (f₁.trans f₂)
  have hgf : g f = f₁.trans f₂ := update_self _ _ _
  have hne : ∀ a ≠ f, g a = OrderIso.refl ℝ := fun a ha => update_of_ne ha _ _
  have hg : ∀ a, HasPieces (0 < ·) (g a) := fun a => by
    by_cases ha : a = f
    · rw [ha, hgf]
      exact p₂.comp p₁ fun _ _ => mul_pos
    · rw [hne a ha]
      exact hasPieces_refl
  have hid : ∀ a, ∀ y ∉ Icc (-n - 1 : ℝ) (7 / 16), g a y = y := fun a y hy => by
    by_cases ha : a = f
    · rw [ha, hgf, OrderIso.trans_apply, id₁ y fun h => hy ⟨by linarith [h.1], h.2.le⟩,
        id₂ y fun h => hy ⟨h.1.le, h.2.le.trans (by norm_num)⟩]
    · rw [hne a ha]
      rfl
  have hm2 : g f (-2) = 3 / 8 := by
    rw [hgf, OrderIso.trans_apply, h₁, id₂ _ fun h => h.2.false]
  have hmn : g f ((-n : ℤ) : ℝ) = 1 / 8 := by
    push_cast
    rw [hgf, OrderIso.trans_apply, id₁ _ fun h => by linarith [h.1], h₂]
  have key := H.exists_markedMk_eq (k := k) hC hg hid (ray_zero h) (V := fun a => (Y a)ᘁ)
  rw [show (range fun a => ray h a 0) = range fun a => h a squareCentre by simp_rw [ray_zero]]
    at key
  obtain ⟨L', hL', hmk⟩ := key L
  have hι := H.isSurfaceEmbedding
  have hd : IsEmbeddedDisc τ (range fun a => h a squareCentre)ᶜ (loopBox c ι f) :=
    (hι.disc ((c.isSurfaceEmbedding f).disc (isEmbeddedDisc_patch (U := univ) (by norm_num)
      (by norm_num) (by norm_num) fun _ _ _ _ => trivial))).mono (by
        rw [← H.range_eq]
        exact image_subset_range _ _)
  rw [← hmk, ← markedClass_of_isMarkedGraph, ← markedClass_of_isMarkedGraph]
  exact (KillsNullGraphs.eq (killsNullGraphs_markedClass (k := k)
    (P := range fun a => h a squareCentre) (v := ray h) (V := fun a => (Y a)ᘁ)
    (fun a => ⟨a, (ray_zero h a).symm⟩) hd) (hd.mono (subset_univ _)) (H.agreeOutside_crossLoop Γ f
      B _ hg hne (hid f) hm2 (by omega) hmn hL hagree hL') _ _ (H.hasValue_loopBox Γ hβ)
        (H.hasValue_smallLoop Γ (by omega) hL (hid f) hm2 hmn hL')).symm

theorem points_oneLeg {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Type}
    (Y : A → DrinfeldCenter C) (a : A) : (oneLeg (Y a)).points = [(1 / 2, (Y a).1)] :=
  rfl

/-- **The loops along a boundary circle as operators** are small loops round the marked point in the
disc that is glued to the circle. -/
theorem IsFilling.exists_frequently_crossLoop {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [PivotalCategoryB C] [IsFusion k C] (H : IsFilling c τ ι h) (Y : A → DrinfeldCenter C) (a : A)
    (B : C) : ∃ s : Set (SpaceWithLegs k σ c.interior (c.value fun a => oneLeg (Y a))),
      Submodule.span k s = ⊤ ∧ ∀ x ∈ s,
        ∃ G : MarkedGraph τ (range fun a => h a squareCentre) (ray h)
            fun a => ((Y a)ᘁ : DrinfeldCenter C).1,
          H.forwardMap k (points_oneLeg Y) x = markedMk k G ∧ ∃ᶠ r in 𝓝[>] (0 : ℝ),
            ∃ L : MarkedGraph τ (range fun a => h a squareCentre) (ray h)
                fun a => ((Y a)ᘁ : DrinfeldCenter C).1,
              IsCrossLoop (h a) (5 / 8) r ((Y a)ᘁ : DrinfeldCenter C) B G.1.toGraphData
                  L.1.toGraphData ∧
                markedMk k L = H.forwardMap k (points_oneLeg Y)
                  (actAt k c (W := fun a => oneLeg (Y a)) a (loopNet k (Y a) (Bᘁ : C)) x) := by
  classical
  have hC := isUnitCentral_of_isFusion k C
  refine ⟨range (SpaceWithLegs.mk k), eq_top_iff.2 fun z _ => ?_, ?_⟩
  · obtain ⟨n, x, Γ, rfl⟩ := SpaceWithLegs.exists_sum z
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Γ i, rfl⟩)
  rintro _ ⟨Γ, rfl⟩
  rw [actAt_loopNet_mk, ← c.mk_insertion_identity (k := k) Γ hC, H.forwardMap_mk k,
    H.forwardMap_mk k]
  exact ⟨_, rfl, H.frequently_isCrossLoop k hC (Y := fun a => (Y a).1) Γ a B fun _ => rfl⟩

end RefinedNotions.StringNet
