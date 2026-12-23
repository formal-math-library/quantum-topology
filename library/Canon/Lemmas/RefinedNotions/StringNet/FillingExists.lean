import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossGerm
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LegDisc
import Canon.Lemmas.RefinedNotions.StringNet.Filling
import Canon.Lemmas.RefinedNotions.StringNet.PuncturedCollars

/-!
# Surfaces with holes at marked points

A closed surface with finitely many marked points of a cell decomposition is the surface with discs
that belongs to a surface with boundary circles: the surface without the marked points. The discs
are squares round the marked points, and the edge from a marked point runs straight up in its disc.

## Main results

* `RefinedNotions.StringNet.isSurfaceEmbedding_disc_comp`: an embedding followed by a disc.
* `RefinedNotions.StringNet.exists_isLegSquare_up`: squares in which the edge runs straight up.
* `RefinedNotions.StringNet.exists_filling`: the surface with boundary circles.
-/

namespace RefinedNotions.StringNet

open Set Function TopologicalSpace Topology
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open Supplements.StringNet (openOrientation isSurfaceEmbedding_val)
open scoped Manifold

universe s t u

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {T : Type t} [TopologicalSpace T]
  [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {τ : SurfaceOrientation T}

/-- An embedding into the inside of the square, followed by a disc, is an embedding. -/
theorem isSurfaceEmbedding_disc_comp {g : ℂ → T} {V : Set T} (hg : IsEmbeddedDisc τ V g) {φ : S → ℂ}
    (hφ : IsSurfaceEmbedding σ plane φ) (hs : ∀ x, φ x ∈ openUnitSquare) :
    IsSurfaceEmbedding σ τ (g ∘ φ) where
  continuous := (continuousOn_disc hg).comp_continuous hφ.continuous fun x =>
    openUnitSquare_subset (hs x)
  injective x y h := hφ.injective
    (hg.injOn (openUnitSquare_subset (hs x)) (openUnitSquare_subset (hs y)) h)
  positive e he e' he' x hx hx' := by
    classical
    obtain ⟨u, hu, A, hA, h⟩ := hφ.positive e he (.refl ℂ) rfl x hx trivial
    obtain ⟨u', hu', B, hB, h'⟩ := hg.positive (φ x) (hs x) e' he' hx'
    refine ⟨u ∩ φ ⁻¹' u', Filter.inter_mem hu (hφ.continuous.continuousAt hu'),
      Finset.image₂ (fun b a => b.comp a) B A, fun c hc => ?_, fun y hy => ?_⟩
    · obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_image₂.1 hc
      simpa [LinearMap.det_comp] using mul_pos (by simpa using hB b hb) (by simpa using hA a ha)
    · obtain ⟨a, ha, ea⟩ := h y hy.1
      obtain ⟨b, hb, eb⟩ := h' _ hy.2
      exact ⟨_, Finset.mem_image₂_of_mem hb ha, eb.trans (congrArg b ea)⟩

variable {D V E F : Type u} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Φ : Set F}

/-- **Every neighbourhood of a marked point holds a square round it** in which the edge from the
marked point runs straight up. -/
theorem exists_isLegSquare_up (Δ : CellDecomposition τ M base) (f : Φ) {O : Set T}
    (hO : O ∈ 𝓝 (Δ.point (M.vert (base.1 f)))) :
    ∃ g time place q, IsLegSquare Δ f g time place (5 / 8) q ∧ MapsTo g unitSquare O := by
  have := τ.t2Space
  obtain ⟨g, hg, hgp, -, q, hq, hleg⟩ := exists_disc_leg_up Δ f Filter.univ_mem
  have hup : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      markedArc Δ f t ∈ g '' segment ℝ squareCentre (⟨1 / 2, 1⟩ : ℂ) := by
    filter_upwards [Ioc_mem_nhdsGT hq.1] with t ht
    have h1 : t / q ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1.le hq.1.le, (div_le_one hq.1).2 ht.2⟩
    rw [← mul_div_cancel₀ t hq.1.ne', hleg _ h1, segment_eq_image_lineMap]
    exact mem_image_of_mem g (mem_image_of_mem _ h1)
  obtain ⟨a, -, ha⟩ := exists_isLegSquare_box Δ f hg hgp hup.frequently le_rfl
    (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl le_rfl one_pos (zero_add 1)
  obtain ⟨ρ, time, place, q', H⟩ := ha.exists
  obtain ⟨r, hr, hr'⟩ := ((eventually_shrunkDisc_subset H.disc (H.centre ▸ hO)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨_, _, _, _, H.shrink hr', mapsTo_iff_image_subset.2 hr⟩

/-- **A closed surface with marked points belongs to a surface with boundary circles.** The discs
are squares round the marked points, in which the edges from the marked points run straight up. -/
theorem exists_filling (Δ : CellDecomposition τ M base) {A : Type} [Finite A] (φ : A → Φ)
    (hφ : Injective fun a => M.vert (base.1 (φ a))) :
    ∃ (h : A → ℂ → T) (U : Opens T) (c : Collars (openOrientation τ U) A),
      IsFilling c τ Subtype.val h ∧
      ∀ a, ∃ time place q, IsLegSquare Δ (φ a) (h a) time place (5 / 8) q := by
  have := τ.t2Space
  set p : A → T := fun a => Δ.point (M.vert (base.1 (φ a)))
  have hpi : Injective p := Δ.point_injective.comp hφ
  -- squares in disjoint neighbourhoods of the marked points
  obtain ⟨O, hO, hd⟩ := (finite_range p).t2_separation
  choose g time place q hg hgO using fun a =>
    exists_isLegSquare_up Δ (φ a) ((hO (p a)).2.mem_nhds (hO (p a)).1)
  obtain ⟨ψ, hψ, hψs, hψp⟩ := exists_collarMap
  have hs : ∀ x, ψ x ∈ unitSquare := fun x => openUnitSquare_subset (hψs x).1
  have hc : squareCentre ∈ unitSquare := openUnitSquare_subset squareCentre_mem
  have hgc : ∀ a, g a squareCentre = p a := fun a => (hg a).centre
  have hdis : ∀ {a b}, a ≠ b → Disjoint (O (p a)) (O (p b)) := fun hab =>
    hd (mem_range_self _) (mem_range_self _) (hpi.ne hab)
  let U : Opens T := ⟨(range p)ᶜ, (finite_range p).isClosed.isOpen_compl⟩
  have hU : ∀ a x, (g a ∘ ψ) x ∈ U := by
    rintro a x ⟨b, hb⟩
    obtain rfl : a = b := by_contra fun hab =>
      disjoint_left.1 (hdis hab) (hgO a (hs x)) (hb ▸ (hO (p b)).1)
    exact (hψs x).2 ((hg a).disc.injOn (hs x) hc (hb.symm.trans (hgc a).symm))
  set h : A → ℂ → T := fun a => g a ∘ AffineMap.homothety squareCentre (1 / 2 : ℝ)
  have hsq : ∀ a, IsLegSquare Δ (φ a) (h a) (time a) (fun x => place a x * (1 / 2)) (5 / 8)
      (q a * (1 / 2)) := fun a => (hg a).shrink ⟨by norm_num, by norm_num⟩
  have hcl : IsClosed ((⋃ a, (g a ∘ ψ) '' {x | x.2 ≤ 0}) ∪ (U : Set T)ᶜ) := by
    have e : (⋃ a, (g a ∘ ψ) '' {x | x.2 ≤ 0}) ∪ (U : Set T)ᶜ = ⋃ a, h a '' unitSquare := by
      have e1 : (U : Set T)ᶜ = ⋃ a, {p a} := by simp [U, iUnion_singleton_eq_range]
      have e2 : unitSquare = polar '' {x | x.2 ≤ 0} ∪ {squareCentre} := by
        rw [image_polar, sdiff_union_self, union_eq_left.2 (singleton_subset_iff.2 hc)]
      rw [e1]
      refine subset_antisymm (union_subset (iUnion_mono fun a => ?_) (iUnion_mono fun a => ?_))
        (iUnion_subset fun a => ?_)
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨polar x, e2 ▸ .inl ⟨x, hx, rfl⟩, congrArg (g a) (hψp x hx).symm⟩
      · exact singleton_subset_iff.2 ⟨_, hc, (hsq a).centre⟩
      · rintro _ ⟨z, hz, rfl⟩
        rw [e2] at hz
        obtain ⟨x, hx, rfl⟩ | rfl := hz
        · exact .inl (mem_iUnion.2 ⟨a, x, hx, congrArg (g a) (hψp x hx)⟩)
        · exact .inr (mem_iUnion.2 ⟨a, (hsq a).centre⟩)
    rw [e]
    exact isClosed_iUnion_of_finite fun a =>
      (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc (hsq a).disc)).isClosed
  obtain ⟨c, hcE⟩ := exists_collars (fun a => isSurfaceEmbedding_disc_comp (hg a).disc hψ
    fun x => (hψs x).1) hU (fun a b hab => disjoint_left.2 (by
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have hy : g b (ψ y) = g a (ψ x) := hy
      exact disjoint_left.1 (hdis hab) (hgO a (hs x)) (hy ▸ hgO b (hs y)))) hcl
  refine ⟨h, U, c, ⟨isSurfaceEmbedding_val τ U, ?_, fun a => (hsq a).disc, fun a x hx =>
    (hcE a x).trans (congrArg (g a) (hψp x hx))⟩, fun a => ⟨_, _, _, hsq a⟩⟩
  rw [Subtype.range_coe]
  exact congrArg compl (congrArg range (funext fun a => (hsq a).centre.symm))

end RefinedNotions.StringNet
