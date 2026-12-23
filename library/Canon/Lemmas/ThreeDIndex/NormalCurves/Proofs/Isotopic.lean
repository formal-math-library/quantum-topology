/-
Oriented normal curves are normally isotopic exactly when they have the same record.
-/
import Canon.Lemmas.ThreeDIndex.NormalCurves.Isotopy
import Canon.Lemmas.ThreeDIndex.NormalCurves.Proofs.Record
import Canon.Lemmas.Topology.TorusUntwist

/-!
# Normal isotopy of oriented normal curves

Two families of oriented simple closed curves in normal position on the boundary of an oriented
ideal triangulation are normally isotopic exactly when the records of their arcs are equal.

## Main results

* `TuraevViro.GluedTetrahedra.NormalCurves.isNormallyIsotopic_iff`
-/

noncomputable section

open Set Equiv NormalSurface

namespace TuraevViro.GluedTetrahedra.NormalCurves

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {c c' : T.NormalCurves}
  {arcs arcs' : T.Tet → Fin 4 → Fin 4 → List Bool}

/-- An isotopy of the boundary that carries the points of one family to those of another one carries
the crossings of every side to crossings, in their order. -/
theorem exists_bijOn_sidePoints (hI : ∀ t a, T.ideal t a)
    {Φ : C(unitInterval × T.truncationSurface, T.truncationSurface)} (hΦ : IsSurfaceIsotopy Φ)
    (hs : ∀ x : T.truncationSurface, (∃ i z, (Φ (1, x) : M) = c'.curve i z) ↔
      ∃ i z, (x : M) = c.curve i z) (t : T.Tet) (π : Perm (Fin 4)) :
    ∃ ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4), IsFaceMap (π 0) ψ ∧
      (∀ x ∈ faceSet (π 0), ∀ y : T.truncationSurface, (y : M) = T.triangleChart t (π 0) x →
        (Φ (1, y) : M) = T.triangleChart t (π 0) (ψ x)) ∧
      BijOn ψ (c.sidePoints t π) (c'.sidePoints t π) ∧
        ∀ x ∈ c.sidePoints t π, ∀ y ∈ c.sidePoints t π,
          (x : Fin 4 → ℝ) (π 3) < (y : Fin 4 → ℝ) (π 3) →
            (ψ x : Fin 4 → ℝ) (π 3) < (ψ y : Fin 4 → ℝ) (π 3) := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨc, hval⟩ := hΦ.exists_faceMap t (π 0)
  have hf := hΨ 1
  have hpart {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceSet (π 0)) :
      Ψ 1 x ∈ c'.part t (π 0) ↔ x ∈ c.part t (π 0) := by
    have h := hs ⟨T.triangleChart t (π 0) x, SpineCalculus.surfaceMap_mem _ (hI t (π 0))⟩
    rw [hval 1 x hx _ rfl] at h
    exact and_congr (iff_of_true (hf.bijOn.mapsTo hx) hx) h
  have hedge (s : unitInterval) {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceSet (π 0)) :
      Ψ s x ∈ edgeOf (π 2) (π 3) ↔ x ∈ edgeOf (π 2) (π 3) :=
    forall_congr' fun i => forall_congr' fun _ => forall_congr' fun _ =>
      (hΨ s).apply_eq_zero_iff x hx i
  refine ⟨Ψ 1, hf, hval 1, ⟨fun x hx => ?_, hf.bijOn.injOn.mono fun x hx => hx.1.1, fun y hy => ?_⟩,
    fun x hx y hy hxy => ?_⟩
  · exact ⟨(hpart hx.1.1).2 hx.1, (hedge 1 hx.1.1).2 hx.2⟩
  · obtain ⟨x, hx, rfl⟩ := hf.bijOn.surjOn hy.1.1
    exact ⟨x, ⟨(hpart hx).1 hy.1, (hedge 1 hx).1 hy.2⟩, rfl⟩
  · by_contra hle
    have hc {z : stdSimplex ℝ (Fin 4)} (hz : z ∈ faceSet (π 0)) :
        Continuous fun s => (Ψ s z : Fin 4 → ℝ) (π 3) :=
      (continuous_apply (π 3)).comp (continuous_subtype_val.comp (hΨc.comp_continuous
        (f := fun s : unitInterval => (s, z)) (by fun_prop) fun s => ⟨mem_univ s, hz⟩))
    obtain ⟨s, h0⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ))
      ((hc hy.1.1).sub (hc hx.1.1)) ⟨1, sub_nonpos.2 (not_lt.1 hle)⟩
      ⟨0, by simpa only [Pi.sub_apply, hΨ0 _ hx.1.1, hΨ0 _ hy.1.1] using (sub_pos.2 hxy).le⟩
    have h1 := injOn_edge (π.injective.ne (show (2 : Fin 4) ≠ 3 by decide))
      ((hedge s hy.1.1).2 hy.2) ((hedge s hx.1.1).2 hx.2) (sub_eq_zero.1 h0)
    rw [(hΨ s).bijOn.injOn hy.1.1 hx.1.1 h1] at hxy
    exact lt_irrefl _ hxy

/-- A map of the triangle that carries a curve to a curve, with increasing parameters for `d = 1`
and decreasing ones for `d = -1`, keeps or reverses its direction at the sides. -/
theorem meets_map {d e : ℝ} (hd : d * d = 1) (he : e * e = 1) {t : T.Tet} {a : Fin 4}
    {i : Fin c.count} {p : C(unitInterval, stdSimplex ℝ (Fin 4))} {θ : C(unitInterval, ℝ)}
    (hθ : StrictMono θ) (hf : ∀ u, p u ∈ faceSet a)
    (hi : ∀ u ∈ Ioo 0 1, ∀ i, i ≠ a → (p u : Fin 4 → ℝ) i ≠ 0)
    (hq : ∀ u, T.triangleChart t a (p u) = c.curve i (Circle.exp (e * θ u)))
    {ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4)} (hψ : IsFaceMap a ψ) {j : Fin c'.count}
    {F : ℝ → ℝ} (hFc : Continuous F) (hF : StrictMono fun u => d * F u)
    (hval : ∀ y ∈ faceSet a, ∀ u, T.triangleChart t a y = c.curve i (Circle.exp u) →
      T.triangleChart t a (ψ y) = c'.curve j (Circle.exp (F u))) :
    c'.Meets (d * e) t a (ψ (p 1)) := by
  refine ⟨j, ⟨fun u => ψ (p u), hψ.continuousOn.comp_continuous p.continuous hf⟩,
    ⟨fun u => d * e * F (e * θ u), by fun_prop⟩, rfl, fun u v huv => ?_,
    fun u => hψ.bijOn.mapsTo (hf u), fun u hu k hk => ?_, fun u => ?_⟩
  · show d * e * F (e * θ u) < d * e * F (e * θ v)
    have h := hθ huv
    rcases mul_self_eq_one_iff.1 he with rfl | rfl
    · simpa using hF h
    · have := hF (neg_lt_neg h)
      simp only [mul_neg, mul_one, neg_mul, one_mul] at this ⊢
      linarith
  · exact fun h0 => hi u hu k hk ((hψ.apply_eq_zero_iff _ (hf u) k).1 h0)
  · refine (hval _ (hf u) _ (hq u)).trans ?_
    have : d * e * (d * e * F (e * θ u)) = F (e * θ u) := by
      linear_combination (F (e * θ u)) * e * e * hd + (F (e * θ u)) * he
    exact congrArg _ (congrArg _ this.symm)

/-- **Normally isotopic curves have the same record.** -/
theorem IsNormallyIsotopic.arcs_eq (hI : ∀ t a, T.ideal t a) (h : IsNormallyIsotopic c c')
    (ha : c.HasArcs arcs) (ha' : c'.HasArcs arcs') : arcs = arcs' := by
  obtain ⟨Φ, hΦ, σ, hσ⟩ := h
  choose g hg hgz using hσ
  choose F hFc hF hFe _ using fun i => Circle.exists_strictMono_lift (g i) (hg i)
  have hs (x : T.truncationSurface) : (∃ i z, (Φ (1, x) : M) = c'.curve i z) ↔
      ∃ i z, (x : M) = c.curve i z := by
    constructor
    · rintro ⟨i, z, h⟩
      obtain ⟨i, rfl⟩ := σ.surjective i
      obtain ⟨z, rfl⟩ := (g i).surjective z
      exact ⟨i, z, congrArg Subtype.val
        ((hΦ.bijective 1).injective (Subtype.ext (h.trans (hgz i z).symm)))⟩
    · rintro ⟨i, z, h⟩
      exact ⟨σ i, g i z, (congrArg (fun y => (Φ (1, y) : M)) (Subtype.ext h)).trans (hgz i z)⟩
  refine ha.eq_of_sideCrossings_eq ha' fun t π hπ => ?_
  obtain ⟨ψ, hψ, hval, hb, hlt⟩ := exists_bijOn_sidePoints hI hΦ hs t π
  have key {e : ℝ} (he : e * e = 1) {x} (hx : c.Meets e t (π 0) x) :
      c'.Meets e t (π 0) (ψ x) := by
    obtain ⟨i, p, θ, rfl, hθ, hf, hi, hq⟩ := hx
    refine one_mul e ▸ meets_map (one_mul 1) he hθ hf hi hq hψ (hFc i)
      (by simpa only [one_mul] using hF i) (j := σ i) fun y hy u hu => ?_
    rw [hFe, ← hgz i, ← hval y hy ⟨_, c.mem_surface i _⟩ hu.symm]
  have h10 : π 1 ≠ π 0 := π.injective.ne (by decide)
  have hx1 {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ edgeOf (π 2) (π 3)) : (x : Fin 4 → ℝ) (π 1) = 0 :=
    hx _ (π.injective.ne (by decide)) (π.injective.ne (by decide))
  refine ha.sideCrossings_eq ha' hπ hb hlt fun x hx => ⟨key (one_mul 1), fun h => ?_⟩
  by_contra hne
  have hx' := hb.mapsTo hx
  exact (meets_neg_iff hx'.1 h10 (hx1 hx'.2)).1
    (key (by norm_num) ((meets_neg_iff hx.1 h10 (hx1 hx.2)).2 hne)) h

/-- A homeomorphism of disjoint unions of circles carries circles to circles. -/
theorem exists_equiv_of_homeomorph {ι κ : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace κ] [DiscreteTopology κ] (G : ι × Circle ≃ₜ κ × Circle) :
    ∃ σ : ι ≃ κ, ∀ i, ∃ g : Circle ≃ₜ Circle, ∀ z, G (i, z) = (σ i, g z) := by
  have h1 (i : ι) (z w : Circle) : (G (i, z)).1 = (G (i, w)).1 :=
    PreconnectedSpace.constant inferInstance (f := fun z => (G (i, z)).1) (by fun_prop)
  have h2 (j : κ) (z w : Circle) : (G.symm (j, z)).1 = (G.symm (j, w)).1 :=
    PreconnectedSpace.constant inferInstance (f := fun z => (G.symm (j, z)).1) (by fun_prop)
  let σ : ι ≃ κ :=
    { toFun := fun i => (G (i, 1)).1
      invFun := fun j => (G.symm (j, 1)).1
      left_inv := fun i => (h2 _ 1 (G (i, 1)).2).trans (congrArg Prod.fst (G.symm_apply_apply _))
      right_inv := fun j => (h1 _ 1 (G.symm (j, 1)).2).trans
        (congrArg Prod.fst (G.apply_symm_apply _)) }
  have h3 (i : ι) (z : Circle) : G (i, z) = (σ i, (G (i, z)).2) := Prod.ext (h1 i z 1) rfl
  have h4 (i : ι) (w : Circle) : G.symm (σ i, w) = (i, (G.symm (σ i, w)).2) :=
    Prod.ext ((h2 _ w 1).trans (σ.left_inv i)) rfl
  refine ⟨σ, fun i => ⟨⟨⟨fun z => (G (i, z)).2, fun w => (G.symm (σ i, w)).2, fun z => ?_,
    fun w => ?_⟩, by fun_prop, by fun_prop⟩, h3 i⟩⟩
  · show (G.symm (σ i, (G (i, z)).2)).2 = z
    rw [← h3, G.symm_apply_apply]
  · show (G (i, (G.symm (σ i, w)).2)).2 = w
    rw [← h4, G.apply_symm_apply]

/-- A bijection of the boundary that carries the points of the curves to those of the other family
carries curves to curves. -/
theorem exists_curve_equiv {φ : T.truncationSurface → T.truncationSurface} (hφ : Continuous φ)
    (hb : Function.Bijective φ)
    (hs : ∀ x, (∃ i z, (φ x : M) = c'.curve i z) ↔ ∃ i z, (x : M) = c.curve i z) :
    ∃ σ : Fin c.count ≃ Fin c'.count, ∀ i, ∃ g : Circle ≃ₜ Circle,
      ∀ z, (φ ⟨c.curve i z, c.mem_surface i z⟩ : M) = c'.curve (σ i) (g z) := by
  choose j w hjw using fun x : Fin c.count × Circle =>
    (hs ⟨c.curve x.1 x.2, c.mem_surface x.1 x.2⟩).2 ⟨x.1, x.2, rfl⟩
  have hc : Continuous fun x => (j x, w x) := by
    refine c'.isClosedEmbedding.isEmbedding.continuous_iff.2 (Continuous.congr ?_ hjw)
    exact continuous_subtype_val.comp (hφ.comp (c.isClosedEmbedding.continuous.subtype_mk _))
  have hG : Function.Bijective fun x => (j x, w x) := by
    refine ⟨fun x y h => c.injective ?_, fun y => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have := (hjw x).trans ((congrArg₂ (fun a b => c'.curve a b) h1 h2).trans (hjw y).symm)
      exact congrArg Subtype.val (hb.injective (Subtype.ext this))
    · obtain ⟨x, hx⟩ := hb.surjective ⟨c'.curve y.1 y.2, c'.mem_surface y.1 y.2⟩
      obtain ⟨i, z, hz⟩ := (hs x).1 ⟨y.1, y.2, congrArg Subtype.val hx⟩
      refine ⟨(i, z), c'.injective ?_⟩
      exact (hjw (i, z)).symm.trans ((congrArg (fun y => (φ y : M)) (Subtype.ext hz.symm)).trans
        (congrArg Subtype.val hx))
  obtain ⟨σ, hσ⟩ := exists_equiv_of_homeomorph
    (hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hG))
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨g, hg⟩ := hσ i
  refine ⟨g, fun z => (hjw (i, z)).trans ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hg z)
  exact congrArg₂ (fun a b => c'.curve a b) h1 h2

/-- A homeomorphism of the circle of degree `-1` has a decreasing lift to the line. -/
theorem exists_strictAnti_lift (g : Circle ≃ₜ Circle)
    (hg : Circle.degree (g : C(Circle, Circle)) = -1) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (StrictMono fun u => -1 * F u) ∧
      ∀ u, Circle.exp (F u) = g (Circle.exp u) := by
  have hd : Circle.degree
      ((g.trans (Homeomorph.inv Circle) : Circle ≃ₜ Circle) : C(Circle, Circle)) = 1 := by
    have h := Circle.degree_comp ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow _⟩ g
    rw [Circle.degree_zpow, hg] at h
    rw [← show -1 * -1 = (1 : ℤ) by norm_num, ← h]
    exact congrArg _ (ContinuousMap.ext fun z => (zpow_neg_one (g z)).symm)
  obtain ⟨K, hKc, hK, hKe, -⟩ := Circle.exists_strictMono_lift _ hd
  refine ⟨fun u => -K u, hKc.neg, by simpa using hK, fun u => ?_⟩
  rw [Circle.exp_neg, hKe]
  exact inv_inv _

/-- On every curve there is a point at which it arrives at a side. -/
theorem exists_meets (hI : ∀ t a, T.ideal t a) (i : Fin c.count) :
    ∃ t, ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ ∃ x ∈ c.sidePoints t π, c.Meets 1 t (π 0) x ∧
      ∃ z, T.triangleChart t (π 0) x = c.curve i z := by
  obtain ⟨t, a, x, hx, hxz⟩ := exists_triangleChart_eq hI ⟨c.curve i 1, c.mem_surface i 1⟩
  obtain ⟨n, L, hL, hu⟩ := c.exists_layout t a
  obtain ⟨b, k, hk, hxk⟩ := mem_layoutUnion.1 (hu.superset ⟨hx, i, 1, hxz⟩)
  have hA := hL.isCornerArc b k hk
  have hsub : L b k ⊆ c.part t a := fun y hy => hu.subset (mem_layoutUnion.2 ⟨b, k, hk, hy⟩)
  obtain ⟨d, e, hn, hr⟩ : ∃ d e, [a, b, d, e].Nodup ∧ c.RunsAlong t a (L b k) d e := by
    obtain ⟨d, e, hn, hn'⟩ : ∃ d e, [a, b, d, e].Nodup ∧ [a, b, e, d].Nodup := by
      have := hA.1
      clear * - this
      revert a b
      decide
    exact (c.runsAlong_or hn hA hsub).elim (fun h => ⟨d, e, hn, h⟩) fun h => ⟨e, d, hn', h⟩
  obtain ⟨j, p, θ, -, hp, -, h1, -, hq⟩ := id hr
  have hq1 : p 1 ∈ L b k := hp.subset ⟨1, rfl⟩
  obtain ⟨u, rfl⟩ := hp.superset hxk
  obtain ⟨rfl, -⟩ := Prod.mk.inj (c.injective (a₁ := (j, _)) (a₂ := (i, 1)) ((hq u).symm.trans hxz))
  have hae : a ≠ e := fun h => by simp [h] at hn
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a e hae
  refine ⟨t, π, hπ, p 1, ⟨hsub hq1, fun l h2 h3 => ?_⟩, (hr.meets hn hA hq1).1 h1, _, hq 1⟩
  obtain ⟨l, rfl⟩ := π.surjective l
  obtain rfl | rfl : l = 0 ∨ l = 1 := by
    have h2 := fun h => h2 (congrArg π h)
    have h3 := fun h => h3 (congrArg π h)
    clear * - h2 h3
    revert l
    decide
  exacts [(hsub hq1).1, h1]

/-- **Curves with the same record are normally isotopic.** -/
theorem HasArcs.isNormallyIsotopic (hI : ∀ t a, T.ideal t a) (h : c.HasArcs arcs)
    (h' : c'.HasArcs arcs) : IsNormallyIsotopic c c' := by
  obtain ⟨Φ, hΦ, hs⟩ := exists_isotopy_union c c' hI fun t a => by
    obtain ⟨L, hL, hu, -⟩ := h t a
    obtain ⟨L', hL', hu', -⟩ := h' t a
    exact ⟨_, L, L', hL, hu, hL', hu'⟩
  obtain ⟨σ, hσ⟩ := exists_curve_equiv (φ := fun x => Φ (1, x)) (by fun_prop) (hΦ.bijective 1) hs
  refine ⟨Φ, hΦ, σ, fun i => ?_⟩
  obtain ⟨g, hg⟩ := hσ i
  refine ⟨g, (Circle.degree_homeomorph g).resolve_right fun hd => ?_, hg⟩
  obtain ⟨F, hFc, hF, hFe⟩ := exists_strictAnti_lift g hd
  obtain ⟨t, π, hπ, x, hx, hm, z, hz⟩ := exists_meets hI i
  obtain ⟨ψ, hψ, hval, hb, hlt⟩ := exists_bijOn_sidePoints hI hΦ hs t π
  have hx' := hb.mapsTo hx
  have hm' : c'.Meets 1 t (π 0) (ψ x) := by
    have h1 := (h.getElem?_sideCrossings t hπ).2.2 x hx
    have h2 := (h'.getElem?_sideCrossings t hπ).2.2 _ hx'
    rw [ncard_lt_eq_of_bijOn hb ((injOn_edge (π.injective.ne (show (2 : Fin 4) ≠ 3 by decide))).mono
      inter_subset_right) hlt hx, h1, Option.some.injEq, decide_eq_decide] at h2
    exact h2.1 hm
  obtain ⟨j, p, θ, rfl, hθ, hf, hi, hq⟩ := hm
  obtain ⟨rfl, -⟩ := Prod.mk.inj (c.injective (a₁ := (j, _)) (a₂ := (i, z)) ((hq 1).symm.trans hz))
  refine (meets_neg_iff hx'.1 (π.injective.ne (show (1 : Fin 4) ≠ 0 by decide)) (hx'.2 _
    (π.injective.ne (by decide)) (π.injective.ne (by decide)))).1 ?_ hm'
  refine mul_one (-1 : ℝ) ▸ meets_map (by norm_num) (one_mul 1) hθ hf hi hq hψ hFc hF (j := σ j)
    fun y hy u hu => ?_
  rw [hFe, ← hg, ← hval y hy ⟨_, c.mem_surface j _⟩ hu.symm]

/-- **Oriented normal curves are normally isotopic exactly when they have the same record.** -/
theorem isNormallyIsotopic_iff (hI : ∀ t a, T.ideal t a) (h : c.HasArcs arcs)
    (h' : c'.HasArcs arcs') : IsNormallyIsotopic c c' ↔ arcs = arcs' :=
  ⟨fun hi => hi.arcs_eq hI h h', fun e => h.isNormallyIsotopic hI (e ▸ h')⟩

end TuraevViro.GluedTetrahedra.NormalCurves

end
