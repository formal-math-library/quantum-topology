/-
The classes of the caps at a saddle of a band.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.ArcClass
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandRoute
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SaddleColumn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SaddleSide

/-!
# The end of a band at a saddle

The push of the route along one arc to the branch at a saddle, across the box and back along the
next arc is a path `L` between the beginnings of the two arcs. The cap below the saddle on the
left edge has the class of `L` between the corners of the two arcs; the cap on the right edge, seen
across the seam, has that of `L` conjugated by the two arcs. The chord at the saddle is not on the
side of the meridian discs, so `L` conjugates the runs of the cycles of the two arcs. Everything is
said for any height of which the column is one, so it serves both saddles of a slab.

## Main definitions

* `Manifold3.SeifertIsotopy.IsBandGraph.bandCorner`

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.exists_saddleEnd`
* `Manifold3.SeifertIsotopy.IsBandPushed.exists_isArcClass_persist`
-/

open Set Function Filter Topology Port Surface AlgebraicTopology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
  {x y a₀ a₁ c₀ c₁ b b' : X} {u v : Y}

/-- The image of a route is that of its cap closed up along the edge. -/
private theorem class_cap (p : Path x y) (A : Path x a₁) (P : Path a₁ b) (Q : Path b b')
    (P' : Path b' c₁) (A' : Path c₁ y)
    (hp : p.Homotopic (A.trans (P.trans (Q.trans (P'.trans A'))))) (eu : u = f a₁)
    (ev : v = f c₁) :
    Path.Homotopic.Quotient.mk ((((P.trans Q).trans P').map f.continuous).cast eu ev) =
      ((Path.Homotopic.Quotient.mk ((A.symm.map f.continuous).cast eu rfl)).trans
        (Path.Homotopic.Quotient.mk (p.map f.continuous))).trans
          (Path.Homotopic.Quotient.mk ((A'.map f.continuous).cast ev rfl)).symm := by
  subst eu ev
  simp only [Path.cast_rfl_rfl]
  rw [Path.Homotopic.Quotient.eq.2 (hp.map f)]
  simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  simp [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.symm _)]

/-- The image of a route along one arc is that of the arc closed up along the two edges. -/
private theorem class_arc (p : Path x y) (A : Path x a₁) (P : Path a₁ c₁) (A' : Path c₁ y)
    (hp : p.Homotopic (A.trans (P.trans A'))) (eu : u = f a₁) (ev : v = f c₁) :
    Path.Homotopic.Quotient.mk ((P.map f.continuous).cast eu ev) =
      ((Path.Homotopic.Quotient.mk ((A.symm.map f.continuous).cast eu rfl)).trans
        (Path.Homotopic.Quotient.mk (p.map f.continuous))).trans
          (Path.Homotopic.Quotient.mk ((A'.map f.continuous).cast ev rfl)).symm := by
  subst eu ev
  simp only [Path.cast_rfl_rfl]
  rw [Path.Homotopic.Quotient.eq.2 (hp.map f)]
  simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  simp [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.symm _)]

/-- Routes between the two ends of two arcs differ by the arcs. -/
private theorem class_seam (P₁ : Path a₁ b) (Q : Path b b') (P₂ : Path b' c₁) (F : Path a₀ a₁)
    (F' : Path c₀ c₁) (P : Path a₀ b) (P' : Path b' c₀) (h₁ : P₁.Homotopic (F.symm.trans P))
    (h₂ : P₂.Homotopic (P'.trans F')) (eu : u = f a₁) (ev : v = f c₁) :
    ((Path.Homotopic.Quotient.mk ((F.map f.continuous).cast rfl eu)).symm.trans
        (Path.Homotopic.Quotient.mk (((P.trans Q).trans P').map f.continuous))).trans
          (Path.Homotopic.Quotient.mk ((F'.map f.continuous).cast rfl ev)) =
      Path.Homotopic.Quotient.mk ((((P₁.trans Q).trans P₂).map f.continuous).cast eu ev) := by
  subst eu ev
  simp only [Path.cast_rfl_rfl, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.2 (h₁.map f), Path.Homotopic.Quotient.eq.2 (h₂.map f),
    ← Path.map_symm, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

end

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ}
  {Θ : ℝ → M → M} {U U' : Set M} {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ}
  {q q' t₀ t₀' : ℤ} {c c' d d' t ta : ℝ} {η : I} {n : ℕ} {τ : ℤ} {θ θ' : ℤ → ℝ}
  {w : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = ta}} {cc : ZMod n → C(I, {y : M // h y = ta})}

/-- The beginning of an arc of a spanning level as a point of a band of heights. -/
def IsBandGraph.bandCorner (G : IsBandGraph γ a h ta τ θ θ' w P cc) (hta : ta ∈ Icc c' d') (l : ℤ) :
    ↥(bandDomain (h ∘ a) c' d') :=
  ⟨w l (2 * ((0 : I) : ℝ) - 1), IsBandPushed.mem_bandDomain_arc G hta l 0⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem IsBandGraph.coe_bandCorner (G : IsBandGraph γ a h ta τ θ θ' w P cc)
    (hta : ta ∈ Icc c' d') (l : ℤ) : (G.bandCorner hta l : ℝ × ℝ) = (-1, θ l) := by
  show w l (2 * ((0 : I) : ℝ) - 1) = _
  rw [Icc.coe_zero, mul_zero, zero_sub, G.family.left]

namespace IsBandPushed

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A cap with a route has the class of the route between copies of the corners. -/
private theorem isArcClass_of_route (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
    {X : Set (ℝ × ℝ)} (hX : X ⊆ bandDomain (h ∘ a) c' d') {c₀ x a₀ a₀' y : ℝ} (hc : |c₀| = 1)
    {p p' : ℝ × ℝ} {K S K' : Set (ℝ × ℝ)} {cap : ℝ → ℝ × ℝ} (hcap : Continuous cap)
    (hcapX : cap '' Icc (-1) 1 ⊆ X) (hl : cap (-1) = (c₀, x)) (hr : cap 1 = (c₀, y))
    (hroute : IsCapRoute X c₀ x a₀ a₀' y p p' (cap '' Icc (-1) 1) K S K')
    (hA : ({c₀} ×ˢ uIcc x a₀ : Set (ℝ × ℝ)) ⊆ X) (hA' : ({c₀} ×ˢ uIcc y a₀' : Set (ℝ × ℝ)) ⊆ X)
    {a₁ b₁ b₂ a₂ : X} (ha : a₁.1 = (c₀, a₀)) (hb : b₁.1 = p) (hb' : b₂.1 = p')
    (ha' : a₂.1 = (c₀, a₀')) (P : Path a₁ b₁) (Q : Path b₁ b₂) (P' : Path b₂ a₂)
    (hP : ∀ s, (P s).1 ∈ K) (hQ : ∀ s, (Q s).1 ∈ S) (hP' : ∀ s, (P' s).1 ∈ K')
    {z₀ z₁ : ↥(bandDomain (h ∘ a) c' d')} (he₀ : coverMap (ψ z₀) = coverMap (ψ a₁.1))
    (he₁ : coverMap (ψ z₁) = coverMap (ψ a₂.1)) :
    hp.IsArcClass cap z₀ z₁ (Path.Homotopic.Quotient.mk
      ((((P.trans Q).trans P').map (f := hp.push ∘ inclusion hX)
        (hp.push.continuous.comp (continuous_inclusion hX))).cast (hp.push_congr he₀)
          (hp.push_congr he₁))) := by
  let inc : C(↥X, ↥(bandDomain (h ∘ a) c' d')) := ⟨inclusion hX, continuous_inclusion hX⟩
  let Cap : C(I, ↥X) := ⟨fun s => ⟨cap (2 * (s : ℝ) - 1),
    hcapX (mem_image_of_mem _ (time_mem s))⟩, (hcap.comp (by fun_prop)).subtype_mk _⟩
  have h0 : (Cap 0).1 = (c₀, x) := by
    show cap (2 * ((0 : I) : ℝ) - 1) = _
    rw [Icc.coe_zero, mul_zero, zero_sub, hl]
  have h1 : (Cap 1).1 = (c₀, y) := by
    show cap (2 * ((1 : I) : ℝ) - 1) = _
    rw [Icc.coe_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, hr]
  have hedge : ∀ x y : ℝ, IsSimplyConnected ({c₀} ×ˢ uIcc x y : Set (ℝ × ℝ)) := fun x y =>
    isSimplyConnected_edge c₀ isPreconnected_uIcc nonempty_uIcc
  obtain ⟨A, hAm⟩ := exists_path_mem (hedge x a₀) hA (x := Cap 0) (y := a₁)
    (h0 ▸ ⟨rfl, left_mem_uIcc⟩) (ha ▸ ⟨rfl, right_mem_uIcc⟩)
  obtain ⟨A', hA'm⟩ := exists_path_mem (hedge y a₀') hA' (x := a₂) (y := Cap 1)
    (ha' ▸ ⟨rfl, right_mem_uIcc⟩) (h1 ▸ ⟨rfl, left_mem_uIcc⟩)
  have key := hroute (x₁ := Cap 0) (y₁ := Cap 1) h0 ha hb hb' ha' h1 ⟨Cap, rfl, rfl⟩ A P Q P' A'
    (fun s => mem_image_of_mem cap (time_mem s)) hAm hP hQ hP'
    fun s => uIcc_comm y a₀' ▸ hA'm s
  refine ⟨inc (Cap 0), inc (Cap 1), ⟨inc.comp Cap, rfl, rfl⟩, _, _, fun s => rfl,
    ⟨inc a₁, A.symm.map inc.continuous, he₀, ?_, fun s => ?_, rfl⟩,
    ⟨inc a₂, A'.map inc.continuous, he₁, ?_, fun s => ?_, rfl⟩,
    class_cap (hp.push.comp inc) _ A P Q P' A' key (hp.push_congr he₀) (hp.push_congr he₁)⟩
  · show |(Cap 0).1.1| = 1
    rw [h0, hc]
  · show (A _).1.1 = (Cap 0).1.1
    rw [h0]
    exact (hAm _).1
  · show |(Cap 1).1.1| = 1
    rw [h1, hc]
  · show (A' _).1.1 = (Cap 1).1.1
    rw [h1]
    exact (hA'm _).1

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The end of the band at a saddle.** The column of any height `g` with the levels `t₁ ≤ t₂`,
whose band lies in that of the push, gives the push `L` of the route with a lift `Z`, the classes
of the caps on the two edges and the conjugation of the runs. -/
theorem exists_saddleEnd [NeZero n] [CompactSpace {y : M // h y = ta}]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = ta}]
    (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η) (hS : IsStripSide a U Φ ψ δ q t₀)
    (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀') (B : IsBandMap γ α a) (hUU : Disjoint U U')
    (hcompl : U ∪ U' = (a '' strip)ᶜ) (G : IsBandGraph γ a h ta τ θ θ' w P cc) {e e' : ℤ}
    (he : ∀ i, θ' i + δ = θ (i + e)) (he' : ∀ i, θ' i + δ' = θ (i + e'))
    (hp' : IsPushed h γ Θ c d t Φ (IsStripSide.liftArc ψ G.family.arc) (τ + e) t₀ η)
    (hP : IsArcGraph P cc) (hta : ta ∈ Ioo c' d')
    (hdom : ∀ x, h (Φ (coverMap x)) ∈ Icc c' d' → x ∈ pushDomain h Φ c d η) (hq' : q' ≠ 0)
    (hfree : ∀ x, IsFreeGroup (FundamentalGroup (LevelOff h γ t) x)) {N : ℕ}
    (hN : IsHomologyFinite {y : M // h y = ta} N)
    (hmeet : ∀ x : {y : M // h y = ta}, (connectedComponent x ∩ graph P cc).Nonempty)
    (hχ : ∀ (l : ℤ) (y : {y : M // h y = ta}), IsAdjacentFace
        ⟨Subtype.val, continuous_subtype_val⟩ Φ (IsStripSide.liftArc ψ G.family.arc) l
        (connectedComponentIn (graph P cc)ᶜ y) →
      eulerCharacteristic ↥(connectedComponentIn (graph P cc)ᶜ y) = 0)
    (hd : IsMeridianDiscSide ⟨Subtype.val, continuous_subtype_val⟩ (graph P cc) Φ'
      (IsStripSide.liftArc ψ' G.family.arc) (τ + e') n)
    (hsh : Even (τ + e')) (hn : Even n)
    {g : ℝ × ℝ → ℝ} {t₁ t₂ r ν : ℝ} {E : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {k m : ℤ}
    {θ₁ θ₁' : ℤ → ℝ} (hX : bandDomain g t₁ t₂ ⊆ bandDomain (h ∘ a) c' d') (ht : t₁ ≤ t₂)
    (hF : IsSpanningFamily g t₂ n τ θ θ' w)
    (hC : IsSaddleColumn g E t₁ t₂ r n τ k m ν θ θ' θ₁ θ₁' w) (hr : 0 ≤ r)
    (haxis : ∀ x ∈ Icc (-r) r, ((x, 0) : ℝ × ℝ) ∈ E.target)
    {V : Set M} (hV : V = U ∨ V = U') (H : C(I × I, M)) (hlev : ∀ s, h (H (0, s)) = ta)
    (hside : ∀ s : I, 0 < s → s < 1 → H (0, s) ∈ V)
    (hone : ∀ s : I, H (1, s) = a (E.symm (r * (2 * s - 1), 0)))
    (hends : ∀ u, H (u, 0) = a (E.symm (-r, 0)) ∧ H (u, 1) = a (E.symm (r, 0)))
    (hins : ∀ s : I, |(E.symm (r * (2 * s - 1), 0)).1| < 1)
    (hheight : ∀ p, h (H p) ∈ Icc c' d')
    (hor : ∀ u s : I, H (u, s) ∈ V ∨ H (u, s) = a (E.symm (r * (2 * s - 1), 0))) :
    ∃ (L : Path (hp'.base k) (hp'.base (k + 1))) (Z : C(I, Cover)),
      ((∀ s, Z s ∈ pushDomain h Φ c d η) ∧ Z 0 = IsStripSide.liftArc ψ G.family.arc k 0 ∧
        Z 1 = IsStripSide.liftArc ψ G.family.arc (k + 1) 0 ∧
        ∀ s, ((L s : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (Z s)) ∧
      (∃ cap, IsSideArc g t₁ (-1) (θ₁ k) (θ₁ (k + 1)) cap ∧
        hp.IsArcClass cap (G.bandCorner (Ioo_subset_Icc_self hta) k)
          (G.bandCorner (Ioo_subset_Icc_self hta) (k + 1)) (Path.Homotopic.Quotient.mk L)) ∧
      (∃ cap, IsSideArc g t₁ 1 (θ₁' (k + τ)) (θ₁' (k + 1 + τ)) cap ∧
        hp.IsArcClass cap (G.bandCorner (Ioo_subset_Icc_self hta) (k + (τ + e)))
          (G.bandCorner (Ioo_subset_Icc_self hta) (k + 1 + (τ + e)))
          (((Path.Homotopic.Quotient.mk (hp'.arc k)).symm.trans
            (Path.Homotopic.Quotient.mk L)).trans
              (Path.Homotopic.Quotient.mk (hp'.arc (k + 1))))) ∧
      ∀ (k' : ℕ) (jc : ℤ), (k' : ℤ) * (τ + e) = n * jc → q * jc + t₀ * k' ≠ 0 →
        ∀ (el : hp'.base k = hp'.base (k + k' * (τ + e)))
          (el' : hp'.base (k + 1) = hp'.base (k + 1 + k' * (τ + e))),
          ((L.trans ((hp'.run (k + 1) k').cast rfl el')).trans L.symm).Homotopic
            ((hp'.run k k').cast rfl el) := by
  have hh : Continuous h := hp.continuous
  have hgs := hS.isGraphSide hS' G B hh hUU hcompl he
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = ta}
  set X := bandDomain g t₁ t₂
  let inc : C(↥X, ↥(bandDomain (h ∘ a) c' d')) := ⟨inclusion hX, continuous_inclusion hX⟩
  let f : C(↥X, LevelOff h γ t) := hp.push.comp inc
  have hband : ∀ {v : ℝ → ℝ × ℝ} {u : ℝ}, IsBandArc g u v → u ∈ Icc t₁ t₂ →
      v '' Icc (-1) 1 ⊆ X := by
    rintro v u hv hu _ ⟨y, hy, rfl⟩
    exact ⟨hv.abs_fst_le hy, show g (v y) ∈ _ from (hv.level y hy).symm ▸ hu⟩
  have hwX := fun l => hband (hF.arc l) (right_mem_Icc.2 ht)
  let A : ℤ → C(I, ↥X) := fun l => ⟨fun s => ⟨w l (2 * (s : ℝ) - 1),
    hwX l (mem_image_of_mem _ (time_mem s))⟩,
    ((hF.arc l).smooth.continuous.comp (by fun_prop)).subtype_mk _⟩
  -- the segment across the box, towards the arc `k + 1`
  obtain ⟨ρ, hρ, hρend, hρin⟩ : ∃ ρ : C(I, I),
      (∀ s : I, r * (2 * (ρ s : ℝ) - 1) = -ν * (r * (2 * (s : ℝ) - 1))) ∧
      (∀ s, s = 0 ∨ s = 1 → ρ s = 0 ∨ ρ s = 1) ∧ ∀ s, 0 < s → s < 1 → 0 < ρ s ∧ ρ s < 1 := by
    rcases (abs_eq zero_le_one).1 hC.sign with hν | hν
    · refine ⟨⟨unitInterval.symm, unitInterval.continuous_symm⟩, fun s => ?_, ?_, fun s h₀ h₁ =>
        ⟨?_, ?_⟩⟩
      · simp only [ContinuousMap.coe_mk, unitInterval.coe_symm_eq, hν]
        ring
      · rintro s (rfl | rfl) <;> simp
      · show (0 : ℝ) < 1 - (s : ℝ)
        linarith [show (s : ℝ) < 1 from h₁]
      · show 1 - (s : ℝ) < 1
        linarith [show (0 : ℝ) < s from h₀]
    · exact ⟨ContinuousMap.id I, fun s => by simp [hν], fun s hs => hs,
        fun s h₀ h₁ => ⟨h₀, h₁⟩⟩
  have hIcc : ∀ s : I, r * (2 * (ρ s : ℝ) - 1) ∈ Icc (-r) r := fun s =>
    ⟨by nlinarith [(ρ s).2.1], by nlinarith [(ρ s).2.2]⟩
  let zf : C(I, ℝ × ℝ) := ⟨fun s => E.symm (r * (2 * (ρ s : ℝ) - 1), 0) + (0, (m : ℝ)),
    (E.continuousOn_symm.comp_continuous (by fun_prop) fun s => haxis _ (hIcc s)).add
      continuous_const⟩
  have hzi : ∀ s, |(zf s).1| < 1 := fun s => by simpa [zf] using hins (ρ s)
  have hz0 : zf 0 = E.symm (ν * r, 0) + (0, (m : ℝ)) := by
    show E.symm _ + _ = _
    rw [hρ, Icc.coe_zero, show -ν * (r * (2 * (0 : ℝ) - 1)) = ν * r by ring]
  have hz1 : zf 1 = E.symm (-ν * r, 0) + (0, (m : ℝ)) := by
    show E.symm _ + _ = _
    rw [hρ, Icc.coe_one, show -ν * (r * (2 * (1 : ℝ) - 1)) = -ν * r by ring]
  -- the branches are inside the two arcs
  have hbranch : ∀ l (v : I), zf v ∈ w l '' Icc (-1) 1 →
      ∃ s : I, 0 < s ∧ s < 1 ∧ w l (2 * (s : ℝ) - 1) = zf v := by
    rintro l v ⟨y, hy, hyv⟩
    have hne : y ≠ -1 ∧ y ≠ 1 := by
      constructor <;> rintro rfl <;> refine (hzi v).ne ?_ <;> rw [← hyv]
      exacts [(hF.arc l).start, (hF.arc l).finish]
    refine ⟨⟨(y + 1) / 2, by linarith [hy.1], by linarith [hy.2]⟩, ?_, ?_, ?_⟩
    · show (0 : ℝ) < (y + 1) / 2
      linarith [hy.1.lt_of_ne hne.1.symm]
    · show (y + 1) / 2 < 1
      linarith [hy.2.lt_of_ne hne.2]
    · show w l (2 * ((y + 1) / 2) - 1) = _
      rw [show 2 * ((y + 1) / 2) - 1 = y by ring, hyv]
  obtain ⟨s₁, h₁, h₁', hs₁⟩ := hbranch k 0 (hz0 ▸ hC.mem)
  obtain ⟨s₂, h₂, h₂', hs₂⟩ := hbranch (k + 1) 1 (hz1 ▸ hC.mem')
  let z : Path (w k (2 * (s₁ : ℝ) - 1)) (w (k + 1) (2 * (s₂ : ℝ) - 1)) := ⟨zf, hs₁.symm, hs₂.symm⟩
  have hzS : ∀ s, z s ∈ axisSegment E r m := fun s => ⟨_, hIcc s, rfl⟩
  let Q : Path (A k s₁) (A (k + 1) s₂) :=
    ⟨⟨fun s => ⟨z s, hC.segment (hzS s)⟩, z.continuous.subtype_mk _⟩, Subtype.ext z.source,
      Subtype.ext z.target⟩
  let R : Path (A k 0) (A (k + 1) 0) :=
    ((curveSegment (A k) 0 s₁).trans Q).trans (curveSegment (A (k + 1)) s₂ 0)
  let Z : C(I, Cover) :=
    ⟨fun s => ψ (R s), ψ.continuous.comp (continuous_subtype_val.comp R.continuous)⟩
  have hA0 : ∀ l, (A l 0).1 = (-1, θ l) := fun l => by
    show w l (2 * ((0 : I) : ℝ) - 1) = _
    rw [Icc.coe_zero, mul_zero, zero_sub, hF.left]
  have hA1 : ∀ l, (A l 1).1 = (1, θ' (l + τ)) := fun l => by
    show w l (2 * ((1 : I) : ℝ) - 1) = _
    rw [Icc.coe_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, hF.right]
  have hseg : ∀ l (x y : I) (s : I), (curveSegment (A l) x y s).1 ∈ w l '' Icc (-1) 1 :=
    fun l x y s => mem_image_of_mem (w l) (time_mem _)
  refine ⟨R.map f.continuous, Z, ⟨fun s => hp.height _ (hX (R s).2), congrArg (fun x : X => ψ x)
    R.source, congrArg (fun x : X => ψ x) R.target, fun s => rfl⟩, ?_, ?_, fun k' jc hk hw el el' =>
      ?_⟩
  · -- the cap on the left edge
    obtain ⟨cap, hcap, hroute⟩ := hC.cap
    exact ⟨cap, hcap, isArcClass_of_route hp hX (by simp) hcap.arc.smooth.continuous
      (hband hcap.arc (left_mem_Icc.2 ht)) hcap.left hcap.right hroute (hC.edge k)
      (hC.edge (k + 1)) (hA0 k) (hs₁.trans hz0) (hs₂.trans hz1) (hA0 (k + 1)) _ _ _
      (hseg _ _ _) hzS (hseg _ _ _) rfl rfl⟩
  · -- the cap on the right edge, seen across the seam
    obtain ⟨cap, hcap, hroute⟩ := hC.cap'
    have hseam : ∀ l, coverMap (ψ (G.bandCorner (c' := c') (d' := d') (Ioo_subset_Icc_self hta)
        (l + (τ + e)))) = coverMap (ψ (A l 1).1) := fun l => by
      rw [G.coe_bandCorner, hA1, hS.seam, coverMap_shift, he,
        show l + τ + e = l + (τ + e) by ring]
    have harc : ∀ l, hp'.arc l = ((⟨A l, rfl, rfl⟩ : Path (A l 0) (A l 1)).map
        f.continuous).cast rfl (hp.push_congr (z' := inc (A l 1)) (hseam l)) :=
      fun l => Path.ext (funext fun s => rfl)
    have hhalf : ∀ (l : ℤ) {x y : X} (p p' : Path x y), (∀ s, (p s).1 ∈ w l '' Icc (-1) 1) →
        (∀ s, (p' s).1 ∈ w l '' Icc (-1) 1) → p.Homotopic p' := fun l _ _ =>
      homotopic_of_isSimplyConnected (isSimplyConnected_arc (hF.arc l)) (hwX l)
    have hfull : ∀ l (s : I), (A l s).1 ∈ w l '' Icc (-1) 1 := fun l s =>
      mem_image_of_mem (w l) (time_mem s)
    refine ⟨cap, hcap, ?_⟩
    have hclass := class_seam f (curveSegment (A k) 1 s₁) Q (curveSegment (A (k + 1)) s₂ 1)
      ⟨A k, rfl, rfl⟩ ⟨A (k + 1), rfl, rfl⟩
      (curveSegment (A k) 0 s₁) (curveSegment (A (k + 1)) s₂ 0)
      (hhalf k _ _ (hseg _ _ _) (forall_mem_trans (fun s => hfull _ _) (hseg _ _ _)))
      (hhalf (k + 1) _ _ (hseg _ _ _) (forall_mem_trans (hseg _ _ _) fun s => hfull _ _))
      (hp.push_congr (z' := inc (A k 1)) (hseam k))
      (hp.push_congr (z' := inc (A (k + 1) 1)) (hseam (k + 1)))
    rw [harc, harc]
    refine (congrArg (hp.IsArcClass cap _ _) hclass).mpr ?_
    exact isArcClass_of_route hp hX (by simp) hcap.arc.smooth.continuous
      (hband hcap.arc (left_mem_Icc.2 ht)) hcap.left hcap.right hroute (hC.edge' (k + τ))
      (hC.edge' (k + 1 + τ)) (hA1 k) (hs₁.trans hz0) (hs₂.trans hz1) (hA1 (k + 1)) _ _ _
      (hseg _ _ _) hzS (hseg _ _ _) (hseam k) (hseam (k + 1))
  · -- the chord is on the pushed side
    have hP' : ∀ v ∈ P, ∃ l : ℤ, cc l 0 = v := fun v hv => G.exists_start B hv
    let H' : C(I × I, M) := H.comp ⟨fun p => (p.1, ρ p.2), by fun_prop⟩
    have hband' : ∀ s, a (z s) = a (E.symm (r * (2 * (ρ s : ℝ) - 1), 0)) := fun s =>
      band_add_int B _ m
    have hH1 : ∀ s, H' (1, s) = a (z s) := fun s => (hone (ρ s)).trans (hband' s).symm
    have hHe : ∀ u, H' (u, 0) = a (w k (2 * (s₁ : ℝ) - 1)) ∧
        H' (u, 1) = a (w (k + 1) (2 * (s₂ : ℝ) - 1)) := fun u => by
      have hend : ∀ s, s = 0 ∨ s = 1 → H' (u, s) = a (z s) := fun s hs => by
        show H (u, ρ s) = _
        rw [hband']
        rcases hρend s hs with h0 | h0 <;> rw [h0]
        · rw [Icc.coe_zero, show r * (2 * (0 : ℝ) - 1) = -r by ring]
          exact (hends u).1
        · rw [Icc.coe_one, show r * (2 * (1 : ℝ) - 1) = r by ring]
          exact (hends u).2
      rw [hend 0 (Or.inl rfl), hend 1 (Or.inr rfl), z.source, z.target]
      exact ⟨rfl, rfl⟩
    have hH0 : ∀ s, 0 < s → s < 1 → H' (0, s) ∈ V := fun s h₀ h₀' =>
      hside _ (hρin s h₀ h₀').1 (hρin s h₀ h₀').2
    have hHor : ∀ u s, H' (u, s) ∈ V ∨ H' (u, s) = a (z s) := fun u s =>
      (hor u (ρ s)).imp_right fun hu => hu.trans (hband' s).symm
    obtain rfl : V = U := hV.resolve_right fun hVU => by
      subst hVU
      have hev := hS'.even_sub_of_chord hS G B hh hUU.symm ((union_comm _ _).trans hcompl) he' hP
        hd hsh hn z hzi H' (fun s => hlev (ρ s)) hH0 hH1 hHe hHor
      simp at hev
    obtain ⟨y, hy, hfl⟩ := hgs.exists_isAdjacentFace hP IsEmbedding.subtypeVal
      (fun v hv => (hP' v hv).elim fun i hi => ⟨_, hi⟩) k
    obtain ⟨hfo, -, -, hfn⟩ := face_isOpen_not_isCompact hmeet hy
    have : NoncompactSpace ↥(connectedComponentIn (graph P cc)ᶜ y) :=
      not_compactSpace_iff.1 fun hK => hfn (isCompact_iff_compactSpace.2 hK)
    obtain ⟨⟨N', hN'⟩, -⟩ := hP.eulerCharacteristic_compl hN
    exact hp.homotopic_conj_route hS G he B hS' hUU hcompl hP hta hdom hq' hfree rfl hfo
      (isHomologyFinite_face isClosed_graph hN' y) (hχ k y hfl) hfl h₁ h₁' h₂ h₂' z hzi H'
      (fun s => hlev (ρ s)) hH0 hH1 hHe hHor (fun p => hheight _) (R.map inc.continuous)
      (fun s => by
        simp only [R, Path.map_coe, comp_apply, Path.trans_apply]
        split_ifs <;> rfl)
      hk hw rfl rfl el el'

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- **The arcs that persist.** An arc of the column other than `k` and `k + 1` has become an arc at
the bottom whose class is that of the arc. -/
theorem exists_isArcClass_persist (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
    (hS : IsStripSide a U Φ ψ δ q t₀) (G : IsBandGraph γ a h ta τ θ θ' w P cc) {e : ℤ}
    (he : ∀ i, θ' i + δ = θ (i + e))
    (hp' : IsPushed h γ Θ c d t Φ (IsStripSide.liftArc ψ G.family.arc) (τ + e) t₀ η)
    (hta : ta ∈ Icc c' d') {g : ℝ × ℝ → ℝ} {t₁ t₂ r ν : ℝ}
    {E : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {k m : ℤ} {θ₁ θ₁' : ℤ → ℝ}
    (hX : bandDomain g t₁ t₂ ⊆ bandDomain (h ∘ a) c' d') (ht : t₁ ≤ t₂)
    (hF : IsSpanningFamily g t₂ n τ θ θ' w)
    (hC : IsSaddleColumn g E t₁ t₂ r n τ k m ν θ θ' θ₁ θ₁' w) {l : ℤ} (hk : ¬(n : ℤ) ∣ l - k)
    (hk' : ¬(n : ℤ) ∣ l - (k + 1)) :
    ∃ L, IsBandArc g t₁ L ∧ L (-1) = (-1, θ₁ l) ∧ L 1 = (1, θ₁' (l + τ)) ∧
      hp.IsArcClass L (G.bandCorner hta l) (G.bandCorner hta (l + (τ + e)))
        (Path.Homotopic.Quotient.mk (hp'.arc l)) := by
  obtain ⟨L, hL, hl, hr, hroute⟩ := hC.persist l hk hk'
  set X := bandDomain g t₁ t₂
  let inc : C(↥X, ↥(bandDomain (h ∘ a) c' d')) := ⟨inclusion hX, continuous_inclusion hX⟩
  let f : C(↥X, LevelOff h γ t) := hp.push.comp inc
  have hband : ∀ {v : ℝ → ℝ × ℝ} {u : ℝ}, IsBandArc g u v → u ∈ Icc t₁ t₂ →
      ∀ s : I, v (2 * (s : ℝ) - 1) ∈ X := fun {v u} hv hu s =>
    ⟨hv.abs_fst_le (time_mem s), show g _ ∈ _ from (hv.level _ (time_mem s)).symm ▸ hu⟩
  let Cap : C(I, ↥X) := ⟨fun s => ⟨L (2 * (s : ℝ) - 1), hband hL (left_mem_Icc.2 ht) s⟩,
    (hL.smooth.continuous.comp (by fun_prop)).subtype_mk _⟩
  let A : C(I, ↥X) := ⟨fun s => ⟨w l (2 * (s : ℝ) - 1), hband (hF.arc l) (right_mem_Icc.2 ht) s⟩,
    ((hF.arc l).smooth.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hc : ∀ (v : ℝ → ℝ × ℝ), v (2 * ((0 : I) : ℝ) - 1) = v (-1) ∧
      v (2 * ((1 : I) : ℝ) - 1) = v 1 := fun v => by norm_num
  have h0 : (Cap 0).1 = (-1, θ₁ l) := ((hc L).1).trans hl
  have h1 : (Cap 1).1 = (1, θ₁' (l + τ)) := ((hc L).2).trans hr
  have ha : (A 0).1 = (-1, θ l) := ((hc (w l)).1).trans (hF.left l)
  have ha' : (A 1).1 = (1, θ' (l + τ)) := ((hc (w l)).2).trans (hF.right l)
  have hedge : ∀ c₁ x y : ℝ, IsSimplyConnected ({c₁} ×ˢ uIcc x y : Set (ℝ × ℝ)) := fun c₁ x y =>
    isSimplyConnected_edge c₁ isPreconnected_uIcc nonempty_uIcc
  obtain ⟨Y, hY⟩ := exists_path_mem (hedge (-1) (θ₁ l) (θ l)) (hC.edge l) (x := Cap 0) (y := A 0)
    (h0 ▸ ⟨rfl, left_mem_uIcc⟩) (ha ▸ ⟨rfl, right_mem_uIcc⟩)
  obtain ⟨Y', hY'⟩ := exists_path_mem (hedge 1 (θ₁' (l + τ)) (θ' (l + τ))) (hC.edge' (l + τ))
    (x := A 1) (y := Cap 1) (ha' ▸ ⟨rfl, right_mem_uIcc⟩) (h1 ▸ ⟨rfl, left_mem_uIcc⟩)
  have key := hroute (x₁ := Cap 0) (y₁ := Cap 1) h0 ha ha' h1 ⟨Cap, rfl, rfl⟩ Y ⟨A, rfl, rfl⟩ Y'
    (fun s => mem_image_of_mem L (time_mem s)) hY (fun s => mem_image_of_mem _ (time_mem s))
    fun s => uIcc_comm (θ₁' (l + τ)) (θ' (l + τ)) ▸ hY' s
  have hseam : coverMap (ψ (G.bandCorner hta (l + (τ + e)))) = coverMap (ψ (A 1).1) := by
    rw [G.coe_bandCorner, ha', hS.seam, coverMap_shift, he, add_assoc]
  refine ⟨L, hL, hl, hr, inc (Cap 0), inc (Cap 1), ⟨inc.comp Cap, rfl, rfl⟩, _, _, fun s => rfl,
    ⟨inc (A 0), Y.symm.map inc.continuous, rfl, ?_, fun s => ?_, rfl⟩,
    ⟨inc (A 1), Y'.map inc.continuous, hseam, ?_, fun s => ?_, rfl⟩,
    (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)).trans
      (class_arc f _ Y ⟨A, rfl, rfl⟩ Y' key rfl (hp.push_congr (z' := inc (A 1)) hseam))⟩
  · show |(Cap 0).1.1| = 1
    rw [h0]
    simp
  · show (Y _).1.1 = (Cap 0).1.1
    rw [h0]
    exact (hY _).1
  · show |(Cap 1).1.1| = 1
    rw [h1]
    simp
  · show (Y' _).1.1 = (Cap 1).1.1
    rw [h1]
    exact (hY' _).1

end IsBandPushed

end Manifold3.SeifertIsotopy

end
