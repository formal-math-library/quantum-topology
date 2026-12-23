import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Agree
import Canon.Lemmas.RefinedNotions.StringNet.CapGraph
import Canon.Lemmas.RefinedNotions.StringNet.Column
import Canon.Lemmas.RefinedNotions.StringNet.DoubleTurn

/-!
# The strand from a marked point

## Main results

* `RefinedNotions.StringNet.IsFilling.hasValue_column`: a graph that leaves a marked point and runs
  straight up in the collar has the value of a strand there.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

universe s t v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {T : Type t}
  [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type} {c : Collars σ A} {τ : SurfaceOrientation T} {ι : S → T}
  {h : A → ℂ → T} {P : Set T} {V : A → C}

namespace IsFilling

/-- The path from the marked point in the collar. -/
theorem map_half (H : IsFilling c τ ι h) (a : A) {y : ℝ} (hy : y ≤ 0) :
    ι (c.map a (proj ⟨1 / 2, y⟩)) = ray h a (radius y) := by
  rw [H.collar a _ hy, polar_half, ray]

/-- **The strand from a marked point**: a graph that leaves it and is the vertical line below the
height `3 / 4` of the collar has the value of a strand there. -/
theorem hasValue_column (H : IsFilling c τ ι h) {G : ColouredGraph C τ (univ : Set T)}
    (hV : IsMarkedGraph P (ray h) V G.toGraphData) {a : A}
    (hv : ∀ x : Cylinder, x.2 ≤ 3 / 4 → ι (c.map a x) ∉ range G.vertex)
    (hs : ∀ x : Cylinder, x.2 ≤ 3 / 4 → (ι (c.map a x) ∈ G.support ↔ x = proj ⟨1 / 2, x.2⟩)) :
    HasValue G.toGraphData (column c ι a) unitSquare
      [⟨⟨1 / 2, 1⟩, (V a, true)⟩, ⟨⟨1 / 2, 0⟩, (V a, false)⟩] (turnOn (V a, true)) := by
  have := τ.t2Space
  obtain ⟨p, e₀, -, -, -, hc, ε, hε, ψ₀, -, hm₀, -, hI₀, he₀⟩ := hV.leg a
  obtain ⟨z, hz⟩ := exists_radius_eq hε.1
  have hz3 : min z (-3) ≤ -3 := min_le_right _ _
  set y₂ := min z (-3)
  have hy : y₂ - 1 ≤ 3 / 4 := by linarith
  let γ : ℝ → T := fun y => ι (c.map a (proj ⟨1 / 2, y⟩))
  have hγi : Function.Injective γ := fun y y' e =>
    congrArg Prod.snd ((c.isSurfaceEmbedding a).injective (H.isSurfaceEmbedding.injective e))
  have hγc : Continuous γ := H.isSurfaceEmbedding.continuous.comp
    ((c.isSurfaceEmbedding a).continuous.comp (continuous_proj.comp
      (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun y : ℝ =>
        ((1 / 2 : ℝ), y)))))
  obtain ⟨e, ψ, hψc, hψ⟩ := exists_edge_time G hy hγc.continuousOn fun t ht =>
    ⟨(hs (proj ⟨1 / 2, t⟩) ht.2).2 rfl, hv (proj ⟨1 / 2, t⟩) ht.2⟩
  have hψi : InjOn ψ (Icc (y₂ - 1) (3 / 4)) := fun x hx y hy hxy =>
    hγi ((hψ x hx).2.symm.trans ((congrArg _ hxy).trans (hψ y hy).2))
  have key : ∀ t ∈ Icc (y₂ - 1) y₂, e₀ = e ∧ ψ₀ (radius t) = ψ t ∧ radius t ∈ Icc 0 ε :=
    fun t ht => by
    have ht' : t ∈ Icc (y₂ - 1) (3 / 4) := ⟨ht.1, by linarith [ht.2]⟩
    have hr : radius t ∈ Icc 0 ε :=
      ⟨(radius_pos t).le, hz ▸ strictMono_radius.monotone (ht.2.trans (min_le_left _ _))⟩
    have := eq_of_edge_eq G (hψ t ht').1 (hI₀ hr) ((hψ t ht').2.trans
      ((H.map_half a (by linarith [ht.2])).trans (he₀ _ hr).symm))
    exact ⟨this.1, this.2, hr⟩
  have h₁ := key (y₂ - 1) ⟨le_rfl, by linarith⟩
  have h₂ := key y₂ ⟨by linarith, le_rfl⟩
  have hm : StrictMonoOn ψ (Icc (y₂ - 1) (3 / 4)) :=
    (hψc.strictMonoOn_of_injOn_Icc' hy hψi).resolve_right fun hanti => by
      have h₃ := hm₀ h₁.2.2 h₂.2.2 (strictMono_radius (sub_one_lt y₂))
      rw [h₁.2.1, h₂.2.1] at h₃
      exact h₃.asymm (hanti ⟨le_rfl, hy⟩ ⟨by linarith, by linarith⟩ (sub_one_lt y₂))
  obtain rfl := h₂.1
  rw [← hc]
  have hcol : ∀ y : ℝ, column c ι a ⟨1 / 2, (y + 3) * 4 / 15⟩ = γ y := fun y => column_half
  have hI : ∀ b ∈ Icc (-3 : ℝ) (-9 / 8), MapsTo (fun r : ℝ => b + 15 / 8 * r) (Icc 0 1)
      (Icc (y₂ - 1) (3 / 4)) := fun b hb r hr =>
    ⟨by linarith [hb.1, hr.1], by linarith [hb.2, hr.2]⟩
  have hlo := hI (-3) ⟨le_rfl, by norm_num⟩
  have hhi := hI (-9 / 8) ⟨by norm_num, le_rfl⟩
  have hfr : ∀ y : ℝ, y = 0 ∨ y = 1 → (⟨1 / 2, y⟩ : ℂ) ∈ frontier unitSquare := fun y hy => by
    refine ⟨subset_closure ⟨by norm_num, ?_⟩, ?_⟩
    · rcases hy with rfl | rfl <;> simp
    · rw [interior_unitSquare]
      rintro ⟨-, h1, h2⟩
      rcases hy with rfl | rfl <;> simp at h1 h2
  refine HasValue.strand e₀ ⟨1 / 2, 0⟩ ⟨1 / 2, 1 / 2⟩ ⟨1 / 2, 1⟩ (fun r => ψ (-3 + 15 / 8 * r))
    (fun r => ψ (-9 / 8 + 15 / 8 * r)) ?_ (hfr _ (.inl rfl)) (hfr _ (.inr rfl)) (by norm_num)
    (fun r hr r' hr' hrr => hm (hlo hr) (hlo hr') (by linarith)) (hψc.comp (by fun_prop) hlo)
    (fun r hr => Ioo_subset_Icc_self (hψ _ (hlo hr)).1)
    (fun r hr r' hr' hrr => hm (hhi hr) (hhi hr') (by linarith)) (hψc.comp (by fun_prop) hhi)
    (fun r hr => Ioo_subset_Icc_self (hψ _ (hhi hr)).1)
    (fun r hr => ⟨(hψ _ (hlo hr)).2.trans ((hcol _).symm.trans (congrArg _ ?_)),
      (hψ _ (hhi hr)).2.trans ((hcol _).symm.trans (congrArg _ ?_))⟩) ?_ ?_
  · rw [interior_unitSquare]
    constructor <;> constructor <;> norm_num
  · apply Complex.ext <;> simp <;> ring
  · apply Complex.ext <;> simp <;> ring
  · rintro _ ⟨hx, h'⟩
    obtain ⟨s, -, y, hy', rfl⟩ := exists_of_mem_column h'
    rw [(hs (proj ⟨s, y⟩) hy'.2).1 hx]
    change γ y ∈ _
    rw [← hcol]
    exact mem_image_of_mem _ ((le_total ((y + 3) * 4 / 15) (1 / 2)).imp
      (fun h1 => mem_segment_line (Icc_subset_uIcc ⟨by linarith [hy'.1], h1⟩))
      fun h1 => mem_segment_line (Icc_subset_uIcc ⟨h1, by linarith [hy'.2]⟩))
  · refine disjoint_left.2 fun x hx h' => ?_
    obtain ⟨s, -, y, hy', rfl⟩ := exists_of_mem_column h'
    exact hv (proj ⟨s, y⟩) hy'.2 hx

end IsFilling

end RefinedNotions.StringNet
