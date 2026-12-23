/-
The coupons of a ribbonisation, with the ribbons at them.
-/
import Canon.Lemmas.DGGPR.CompositeCoupons
import Canon.Lemmas.DefectTQFT.Orbifold.RibbonisationCoupons

/-!
# The coupons of a ribbonisation, with the ribbons at them

At a point of the foam dual to a triangulation four lines meet.  In a ribbonisation of the foam two
of them come from below to the coupon of this point and two go on at its top; at the coupons of the
networks the ribbons are those of the network.

## Main results

* `DefectTQFT.SpecialOrbifoldDatum.exists_couponRow_of_isRibbonisation`: the coupons with the ribbons
  at their bottom and at their top.
-/

open scoped Manifold
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe w v u

namespace DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {R R' : DGGPR.DecoratedSurface C}
  {W : BordismB R.surface R'.surface} {τ : OrderedTriangulation R.surface}
  {τ' : OrderedTriangulation R'.surface} {t : BordismTriangulation W τ τ'}

/-- **The coupons of a ribbonisation** with the colours and directions of the ribbons at their bottom
and at their top: that of the point in a tetrahedron `0 < 1 < 2 < 3` joins the lines dual to the faces
without the vertices `1, 3` and `2, 0`, and all others are those of the lines with networks. -/
theorem exists_couponRow_of_isRibbonisation {m : t.toTriangulation.Simplex 2 → D.LineLabel}
    {γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A)} {a : t.toTriangulation.Simplex 3 → Arrow C}
    {G : DGGPR.CobordismGraph (S := R) (S' := R') W} (h : D.IsRibbonisation t m γ a G) :
    ∃ f N, (∀ e, e.1 ⊆ (f e).1 ∧ IsNetwork (γ e) (N e) 1) ∧ ∀ c,
      (∃ s, G.diagram.couponRow c =
        ((legFaces (t.sign s) false).map fun i => ((m (s.face i)).1, true),
          (legFaces (t.sign s) true).map fun i => ((m (s.face i)).1, true), a s)) ∨
      ∃ F, G.diagram.couponRow c ∈
        RibbonDiagramB.couponRows (D.lineWithNetworks t f N (m F) F) := by
  obtain ⟨G₀, line, point, f, N, β, ⟨_, _, -, -, -, hlegs, -⟩, hm, ha, hf, hβ, -, hout⟩ := h
  refine ⟨f, N, hf, fun c => ?_⟩
  obtain ⟨hn, hc⟩ := G.exists_mem_figure_snd c
  by_cases hF : ∃ F, (range (G.chart hn ∘ unitSquare.domRestrict (G.diagram.plaque c)) ∩
    β F '' Icc 0 1).Nonempty
  · obtain ⟨F, hF⟩ := hF
    obtain ⟨E, hE⟩ := (D.lineWithNetworks t f N (m F) F).isDrawn
    have hp := (hβ F).2.2.2
    rw [← hE] at hp
    obtain ⟨_, ⟨c₀, rfl⟩, harr, hsame⟩ := (congrArg Prod.snd hp).subset ⟨hc, hF⟩
    have hI : ∀ {p}, p ∈ E.support → p ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun hp => by
      obtain ⟨⟨hx, hy⟩, hz⟩ := E.mem_openSquare_and_mem_Icc_of_mem_support hp
      exact ⟨⟨hx.1.le, hy.1.le, hz.1⟩, hx.2.le, hy.2.le, hz.2⟩
    have key := G.map_legs_eq_of_isSameCoupon (D := E) (ψ := β F) (N := Icc 0 1) (c := c₀)
      (fun q hq => hI (Or.inr (mem_iUnion.2 ⟨c₀, q, hq, rfl⟩))) (hβ F).1.2.2
      (fun q _ => (hβ F).1.1.mdifferentiableAt (by simp)) (fun q hq y hy => ?_) hsame.symm
    · refine Or.inr ⟨F, ?_⟩
      rw [show G.diagram.couponRow c = E.couponRow c₀ from
        Prod.ext (key false).symm (Prod.ext (key true).symm harr)]
      exact RibbonDiagramB.couponRow_mem_couponRows _ hE c₀
    · refine ⟨fun hyG => ?_, ?_⟩
      · obtain ⟨z, hz, rfl⟩ := (congrArg Prod.fst hp).subset ⟨hyG, hy ▸ mem_image_of_mem _
          (hI (Or.inr (mem_iUnion.2 ⟨c₀, q, hq, rfl⟩)))⟩
        exact ⟨z, hz, hI (E.fst_mem_support_of_mem_figure hz), rfl⟩
      · rintro ⟨z, hz, -, rfl⟩
        exact ((congrArg Prod.fst hp).superset ⟨z, hz, rfl⟩).1
  · have hU : ∀ q ∈ unitSquare, G.chart hn (G.diagram.plaque c q) ∈ (⋃ F, β F '' Icc 0 1)ᶜ :=
      fun q hq hq' => by
        obtain ⟨F, h⟩ := mem_iUnion.1 hq'
        exact hF ⟨F, _, ⟨⟨q, hq⟩, rfl⟩, h⟩
    have h0 : (0, 0) ∈ unitSquare := by simp [unitSquare]
    obtain ⟨hn', _, ⟨c₀, rfl⟩, harr, hsame⟩ := (G₀.mem_figure_snd_iff _).1
      ((congrArg Prod.snd hout).subset ⟨hc, _, ⟨⟨_, h0⟩, rfl⟩, hU _ h0⟩).1
    have key := G.map_legs_eq_of_isSameCoupon (D := G₀.diagram) (ψ := G₀.chart hn')
      (N := G₀.nhd ∩ openCube) (c := c₀) (fun q hq => G₀.plaque_mem_nhd_inter c₀ hq)
      ((G₀.injOn_chart hn').mono inter_subset_left)
      (fun q hq => G₀.mdifferentiableAt_chart hn' (G₀.plaque_mem_nhd_inter c₀ hq).1)
      (fun q hq y hy => ?_) hsame.symm
    · have hrow : ∀ top, G₀.diagram.legRow c₀ top =
          (legFaces (t.sign (point c₀)) top).map fun i => ((m ((point c₀).face i)).1, true) :=
        fun top => by
          have h1 : (G₀.diagram.graph.legs c₀ top).map (fun b => line b.1) =
              (legFaces (t.sign (point c₀)) top).map (point c₀).face :=
            (hlegs c₀ top).1.trans (List.filter_eq_self.2 fun F _ => by simp)
          refine (List.map_congr_left (g := fun b => ((m (line b.1)).1, true)) fun b hb =>
            Prod.ext (hm b.1) ((hlegs c₀ top).2 b hb)).trans ?_
          have h2 := congrArg (List.map fun F => ((m F).1, true)) h1
          rwa [List.map_map, List.map_map] at h2
      exact Or.inl ⟨point c₀, Prod.ext ((key false).symm.trans (hrow false))
        (Prod.ext ((key true).symm.trans (hrow true)) (harr.trans (ha c₀)))⟩
    · have hy' : y.1 ∈ (⋃ F, β F '' Icc 0 1)ᶜ := by
        obtain ⟨q', hq'⟩ := hsame.range_eq.superset (mem_range_self ⟨q, hq⟩)
        exact hy ▸ hq'.subst (motive := (· ∈ (⋃ F, β F '' Icc 0 1)ᶜ)) (hU q' q'.2)
      have h1 : y ∈ G.figure.1 ↔ y ∈ G₀.figure.1 :=
        ⟨fun h => ((congrArg Prod.fst hout).subset ⟨h, hy'⟩).1,
          fun h => ((congrArg Prod.fst hout).superset ⟨h, hy'⟩).1⟩
      rw [h1, G₀.mem_figure_fst_iff]
      exact ⟨fun ⟨_, z, hz, hz', e⟩ => ⟨z, hz, ⟨G₀.mem_nhd_of_mem_figure hz hz', hz'⟩, e⟩,
        fun ⟨z, hz, hz', e⟩ => ⟨hn', z, hz, hz'.2, e⟩⟩

end DefectTQFT.SpecialOrbifoldDatum

end
