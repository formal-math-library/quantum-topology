/-
Isotopies of space carry ribbon diagrams over a surface through isotopies of ribbon graphs.
-/
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Perturb
import Canon.Lemmas.RibbonGraph.Surface.EndCollar
import Canon.Lemmas.RibbonGraph.Surface.FigureFrame
import Canon.Lemmas.RibbonGraph.Surface.Motion
import Canon.Published5.RibbonIsotopy

/-!
# Isotopies of space are isotopies of ribbon graphs

An isotopy between ribbon diagrams over a surface, `RibbonGraphB.SurfaceDiagram.IsIsotopy`, moves
the points of `M × ℝ` and carries the first diagram `S`, at each time, onto the figure of some
diagram. These diagrams can be given the graph, the colours and the parameters of `S`, and then they
form an isotopy of ribbon graphs, `Published5.IsRibbonIsotopy`.

The vectors along the moved ribbons are the images of the framing vectors of `S`. Near a free end
they must be the framing vector of this end, so there the images are divided by their length in a
chart and changed by a multiple of the velocity.

## Main results

* `RibbonGraphB.MotionFamily.exists_image`: the image of a diagram, with its graph.
* `RibbonGraphB.MotionFamily.exists_coefficients`: the vectors along a moved ribbon.
* `RibbonGraphB.SurfaceDiagram.IsotopicB.ribbonIsotopic`: isotopic diagrams over a surface are
  isotopic as ribbon graphs.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

namespace MotionFamily

/-! ### Smooth vectors along moved curves -/

section Smooth

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- The differential of a map that depends on a time, in a direction in which the time stands
still. -/
theorem mfderiv_still {F : ℝ × M × ℝ → N} {t : ℝ} {q : M × ℝ}
    (hF : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) J F (t, q))
    (v : (ℝ × ℝ) × ℝ) :
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) J F (t, q) ((0 : ℝ), v) : E') =
      mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) J (fun y => F (t, y)) q v := by
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (fun y : M × ℝ => (t, y)) q :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have e := mfderiv_prod_right (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (x₀ := t) (y₀ := q)
  exact (congrArg _ (congrArg (fun L => L v) e).symm).trans
    (mfderiv_comp_apply (f := fun y : M × ℝ => (t, y)) q hF hd v).symm

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- The images of smooth vectors along a smooth curve of `M × ℝ` under the differentials of a
smooth family of maps depend smoothly on the time and the parameter together. -/
theorem contMDiff_spaceMapDeriv {H : ℝ → M × ℝ → M × ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => H z.1 z.2))
    {γ : ℝ → M × ℝ} {ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ fun s => (γ s).2)
    (hν : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
      (⟨(γ s).1, ((ν s).1, (ν s).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)))
    (hν₃ : ContDiff ℝ ∞ fun s => (ν s).2.2) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun p : ℝ × ℝ =>
        (⟨(H p.1 (γ p.2)).1, ((spaceMapDeriv (H p.1) (γ p.2) (ν p.2)).1,
          (spaceMapDeriv (H p.1) (γ p.2) (ν p.2)).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (spaceMapDeriv (H p.1) (γ p.2) (ν p.2)).2.2 := by
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun s => (⟨(γ s).2, (ν s).2.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
      ⟨hγ.contMDiff.contMDiffOn, hν₃.contMDiff.contMDiffOn⟩)
  have hlift : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun s => (⟨γ s, (((ν s).1, (ν s).2.1), (ν s).2.2)⟩ :
        TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (M × ℝ))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ × ℝ)) (M := M) (I' := 𝓘(ℝ, ℝ))
      (M' := ℝ)).comp (hν.prodMk hline)
  have htime : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent ∞
      (fun p : ℝ × ℝ => (⟨p.1, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
      ⟨contDiff_fst.contMDiff.contMDiffOn, contMDiffOn_const⟩)
  have hall : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))).tangent ∞
      (fun p : ℝ × ℝ => (⟨(p.1, γ p.2),
        ((0 : ℝ), (((ν p.2).1, (ν p.2).2.1), (ν p.2).2.2))⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (ℝ × M × ℝ))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (I' := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (M' := M × ℝ)).comp
      (htime.prodMk (hlift.comp contDiff_snd.contMDiff))
  have h1 := ((contMDiff_fst.comp hH).contMDiff_tangentMap (m := ∞) le_rfl).comp hall
  have h2 := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
    (((contMDiff_snd.comp hH).contMDiff_tangentMap (m := ∞) le_rfl).comp hall)
  have hd : ∀ t q, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (fun z : ℝ × M × ℝ => H z.1 z.2) (t, q) := fun t q =>
    hH.mdifferentiableAt (by simp)
  constructor
  · convert h1 using 1
    funext p
    have e := mfderiv_still (hd p.1 (γ p.2)).fst (((ν p.2).1, (ν p.2).2.1), (ν p.2).2.2)
    exact congrArg (fun w => (⟨(H p.1 (γ p.2)).1, w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) e.symm
  · convert contMDiff_iff_contDiff.1 h2 using 1
    funext p
    exact (mfderiv_still (hd p.1 (γ p.2)).snd (((ν p.2).1, (ν p.2).2.1), (ν p.2).2.2)).symm

/-- Combinations with smooth coefficients of smooth vectors along a map to `M` are smooth. -/
theorem contMDiffOn_combination {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P → M}
    {v w : P → ℝ × ℝ × ℝ} {a b : P → ℝ} {T : Set P} (ha : ContDiffOn ℝ ∞ a T)
    (hb : ContDiffOn ℝ ∞ b T)
    (hv : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun p =>
      (⟨f p, ((v p).1, (v p).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) T)
    (hw : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun p =>
      (⟨f p, ((w p).1, (w p).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) T) :
    ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun p =>
      (⟨f p, ((a p • v p + b p • w p).1, (a p • v p + b p • w p).2.1)⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) T := by
  intro x hx
  obtain ⟨hproj, hv⟩ := contMDiffWithinAt_totalSpace.1 (hv x hx)
  obtain ⟨-, hw⟩ := contMDiffWithinAt_totalSpace.1 (hw x hx)
  refine contMDiffWithinAt_totalSpace.2 ⟨hproj, ?_⟩
  set e := trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _) (f x)
  have hmem := FiberBundle.mem_baseSet_trivializationAt' (F := ℝ × ℝ)
    (E := (TangentSpace 𝓘(ℝ, ℝ × ℝ) : M → Type _)) (f x)
  have key : ∀ p, f p ∈ e.baseSet →
      (e ⟨f p, ((a p • v p + b p • w p).1, (a p • v p + b p • w p).2.1)⟩).2 =
        a p • (e ⟨f p, ((v p).1, (v p).2.1)⟩).2 + b p • (e ⟨f p, ((w p).1, (w p).2.1)⟩).2 :=
    fun p hp => by
      have hl := e.linear ℝ hp
      exact (hl.map_add (a p • ((v p).1, (v p).2.1)) (b p • ((w p).1, (w p).2.1))).trans
        (congrArg₂ (· + ·) (hl.map_smul (a p) ((v p).1, (v p).2.1))
          (hl.map_smul (b p) ((w p).1, (w p).2.1)))
  exact (((ha x hx).contMDiffWithinAt.smul hv).add
    ((hb x hx).contMDiffWithinAt.smul hw)).congr_of_eventuallyEq
    ((hproj.continuousWithinAt.eventually_mem (e.open_baseSet.mem_nhds hmem)).mono key)
    (key x hmem)

end Smooth

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S E : SurfaceDiagram U A B} {Θ : M × ℝ → M × ℝ}

/-! ### The ends of a moved ribbon -/

/-- The point of a ribbon with its direction and its framing vector is part of the figure. -/
theorem mem_figure (S : SurfaceDiagram U A B) (r : Fin S.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (S.strand r s, outward (S.graph.dir r) • spaceDeriv (S.strand r) s 1, S.framing r s,
      S.colouring.ribbon r) ∈ S.figure.1 :=
  ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, by rw [one_mul, one_smul, zero_smul, add_zero]⟩

/-- Let `Θ` carry the diagram `S` onto the figure of a diagram, and a free end of a ribbon to a
point `a` of the bottom or of the top. Near this end the moved ribbon is vertical over `a`, and the
image of its framing vector is a positive multiple of that of `a` up to a vertical vector. -/
theorem eventually_vertical [T2Space M] (hΘ : Continuous Θ) (hE : E.figure = S.figure.mapSpace Θ)
    {r : Fin S.graph.ribbons} {e top : Bool} {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool}
    (ha : a ∈ (if top then B else A).pts) (h0 : Θ (S.strand r (level e)) = (a.1.proj, level top)) :
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level e), (Θ (S.strand r s)).1 = a.1.proj ∧
      (∃ b > (0 : ℝ), ∃ c : ℝ, spaceMapDeriv Θ (S.strand r s) (S.framing r s) =
        (b * (a.1.snd : ℝ × ℝ).1, b * (a.1.snd : ℝ × ℝ).2, c)) ∧
      ∃ z : ℝ, z ≠ 0 ∧
        spaceMapDeriv Θ (S.strand r s) (spaceDeriv (S.strand r) s 1) = (0, 0, z) := by
  obtain ⟨δ, hδ, -, hcyl, -⟩ := E.exists_end_collar
  have hc : Continuous fun s => Θ (S.strand r s) := hΘ.comp (S.contMDiff_strand r).continuous
  have hheight : ∀ᶠ s in 𝓝 (level e), |(Θ (S.strand r s)).2 - level top| < δ := by
    refine (hc.snd.sub continuous_const).abs.continuousAt.eventually_lt_const ?_
    show |(Θ (S.strand r (level e))).2 - level top| < δ
    rw [h0, sub_self, abs_zero]
    exact hδ
  have hpt : ∀ᶠ s in 𝓝 (level e), ∀ a' ∈ (if top then B else A).pts, a'.1.proj ≠ a.1.proj →
      (Θ (S.strand r s)).1 ≠ a'.1.proj := by
    refine (if top then B else A).finite.eventually_all.2 fun a' ha' => ?_
    by_cases h : a'.1.proj = a.1.proj
    · exact Filter.Eventually.of_forall fun s hs => absurd h hs
    · refine (hc.fst.continuousAt.eventually_ne ?_).mono fun s hs _ => hs
      rw [h0]
      exact Ne.symm h
  filter_upwards [nhdsWithin_le_nhds hheight, nhdsWithin_le_nhds hpt, self_mem_nhdsWithin]
    with s hs hs' hsI
  have hz : (Θ (S.strand r s), spaceMapDeriv Θ (S.strand r s) (outward (S.graph.dir r) •
      spaceDeriv (S.strand r) s 1), spaceMapDeriv Θ (S.strand r s) (S.framing r s),
      S.colouring.ribbon r) ∈ E.figure.1 := by
    rw [hE]
    exact ⟨_, mem_figure S r hsI, rfl⟩
  obtain ⟨a', ha', h, -, x, hx, y, hy, w, e'⟩ := (hcyl top _ hs.le).1 hz
  simp only [Prod.mk.injEq] at e'
  obtain ⟨h1, h2, h3, -⟩ := e'
  have hp : (Θ (S.strand r s)).1 = a'.1.proj := congrArg Prod.fst h1
  obtain rfl : a' = a := (if top then B else A).position_injective a' ha' a ha
    (by_contra fun hne => hs' a' ha' hne hp)
  have ho : ∀ b, outward b * outward b = 1 := fun b => by cases b <;> norm_num [outward]
  refine ⟨hp, ⟨y, hy, w, h3⟩, outward (S.graph.dir r) * (x * outward a'.2.2), ?_, ?_⟩
  · exact mul_ne_zero (fun h => by simpa [h] using ho (S.graph.dir r))
      (mul_ne_zero hx.ne' fun h => by simpa [h] using ho a'.2.2)
  · rw [spaceMapDeriv_smul] at h2
    have h4 := congrArg (fun u => outward (S.graph.dir r) • u) h2
    simp only [smul_smul, ho, one_smul] at h4
    rw [h4]
    simp

/-! ### The image of a diagram -/

/-- A map that fixes the points outside the heights between `0` and `1`, is injective on a diagram
and carries it onto the figure of a diagram keeps the points over the surface at these heights. -/
theorem apply_mem (hinj : InjOn Θ S.support) (hface : ∀ q : M × ℝ, q.2 ∉ Ioo (0 : ℝ) 1 → Θ q = q)
    (hE : E.figure = S.figure.mapSpace Θ) {q : M × ℝ} (hq : q ∈ S.support)
    (hq' : q.2 ∈ Ioo (0 : ℝ) 1) : (Θ q).1 ∈ U ∧ (Θ q).2 ∈ Ioo (0 : ℝ) 1 := by
  have h : Θ q ∈ E.support := by
    rw [E.support_eq_figure, hE, SurfaceFigure.points_mapSpace, ← S.support_eq_figure]
    exact mem_image_of_mem _ hq
  rcases E.mem_inside_or_mem_face h with h | ⟨top, a, ha, h⟩
  · exact h
  · have hfix : Θ (a.1.proj, level top) = (a.1.proj, level top) :=
      hface _ (level_notMem_openUnit top)
    have e := hinj hq (S.boundary_mem_support top a ha) (h.trans hfix.symm)
    rw [e] at hq'
    exact absurd hq' (level_notMem_openUnit top)

/-- **The image of a diagram.** Let `Θ` be a smooth map of `M × ℝ` that fixes the points outside
the heights between `0` and `1`, is injective on the points of the diagram `S` and carries `S` onto
the figure of some diagram. Then the ribbons and the coupons of `S`, moved by `Θ`, form a diagram on
the coloured graph of `S` for all vectors along the ribbons that are positive multiples of the
images of the framing vectors up to multiples of the velocities, are periodic along annuli, and are
the old framing vectors near the free ends. -/
theorem exists_image [T2Space M]
    (hΘ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Θ)
    (hinj : InjOn Θ S.support) (hface : ∀ q : M × ℝ, q.2 ∉ Ioo (0 : ℝ) 1 → Θ q = q)
    (hE : E.figure = S.figure.mapSpace Θ) {F : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (hF : ∀ r, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
        (⟨(Θ (S.strand r s)).1, ((F r s).1, (F r s).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) ∧
      ContDiff ℝ ∞ fun s => (F r s).2.2)
    (hcomb : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ c : ℝ,
      F r s = b • spaceMapDeriv Θ (S.strand r s) (S.framing r s) +
        c • spaceMapDeriv Θ (S.strand r s) (spaceDeriv (S.strand r) s 1))
    (hper : ∀ r, S.graph.annular r = true → (F r).Periodic 1)
    (hfree : ∀ r e, S.graph.IsFree (r, e) → ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level e),
      F r s = S.framing r (level e)) :
    ∃ D : SurfaceDiagram U A B, FurtherNotions.RibbonGraphB.SurfaceDiagram.data D =
        ⟨S.graph, S.colouring, fun r s => Θ (S.strand r s), F, fun c q => Θ (S.plaque c q)⟩ ∧
      D.figure = S.figure.mapSpace Θ := by
  have hΘd : ∀ p, MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ p :=
    fun p => hΘ.mdifferentiableAt (by simp)
  have hγd : ∀ r s, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (S.strand r) s :=
    fun r s => (S.contMDiff_strand r).mdifferentiableAt (by simp)
  have hκd : ∀ c q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (S.plaque c) q :=
    fun c q => (S.contMDiff_plaque c).mdifferentiableAt (by simp)
  have hvel : ∀ r s, spaceDeriv (fun s => Θ (S.strand r s)) s 1 =
      spaceMapDeriv Θ (S.strand r s) (spaceDeriv (S.strand r) s 1) := fun r s =>
    spaceDeriv_comp_space (hΘd _) (hγd r s) 1
  have hmem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, S.strand r s ∈ S.support := fun r s hs =>
    Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)
  have hmem' : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ∈ S.support := fun c q hq =>
    Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  have hplaque : ∀ c : Fin S.graph.coupons, ∃ c' : Fin E.graph.coupons, ∀ q ∈ unitSquare, ∀ v,
      spaceDeriv (fun q => Θ (S.plaque c q)) q v = spaceDeriv (E.plaque c') q v := fun c => by
    obtain ⟨c', hc'⟩ := SurfaceDiagram.exists_plaque_map_of_figure_eq hE c fun q _ => hΘd _
    exact ⟨c', fun q hq v => (spaceDeriv_comp_space (hΘd _) (hκd c q) v).trans
      ((hc' q hq).2 v).symm⟩
  have ho : ∀ b, outward b * outward b = 1 := fun b => by cases b <;> norm_num [outward]
  let D : SurfaceDiagram U A B :=
    { graph := S.graph
      colouring := S.colouring
      strand := fun r s => Θ (S.strand r s)
      framing := F
      plaque := fun c q => Θ (S.plaque c q)
      boundary_covered := fun top a ha => by
        obtain ⟨b, hb, hb'⟩ := S.boundary_covered top a ha
        exact ⟨b, hb, by rw [hb', hface _ (level_notMem_openUnit top)]⟩
      plaque_upward := fun c q hq => by
        obtain ⟨c', hc'⟩ := hplaque c
        rw [hc' q hq]
        exact E.plaque_upward c' q hq
      strand_contMDiff := fun r =>
        ⟨contMDiff_fst.comp (hΘ.comp (S.contMDiff_strand r)),
          contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hΘ.comp (S.contMDiff_strand r)))⟩
      framing_contMDiff := hF
      plaque_contMDiff := fun c =>
        ⟨contMDiff_fst.comp (hΘ.comp (S.contMDiff_plaque c)),
          contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hΘ.comp (S.contMDiff_plaque c)))⟩
      framing_independent := fun r s hs => by
        obtain ⟨b, hb, c, h⟩ := hcomb r s hs
        have hli := SurfaceDiagram.linearIndependent_map_of_figure_eq hE (mem_figure S r hs)
        simp only [spaceMapDeriv_smul] at hli
        rw [h, hvel]
        rw [LinearIndependent.pair_iff] at hli ⊢
        intro x y hxy
        obtain ⟨h1, h2⟩ := hli ((x + y * c) * outward (S.graph.dir r)) (y * b) (by
          rw [smul_smul, mul_assoc, ho, mul_one, ← hxy]
          simp only [smul_add, smul_smul, add_smul]
          abel)
        have hy : y = 0 := (mul_eq_zero.1 h2).resolve_right hb.ne'
        subst hy
        have ho' : outward (S.graph.dir r) ≠ 0 := fun h => by simpa [h] using ho (S.graph.dir r)
        exact ⟨by simpa using (mul_eq_zero.1 h1).resolve_right ho', rfl⟩
      plaque_immersion := fun c q hq => by
        obtain ⟨c', hc'⟩ := hplaque c
        rw [show spaceDeriv (fun q => Θ (S.plaque c q)) q = spaceDeriv (E.plaque c') q from
          funext (hc' q hq)]
        exact E.plaque_immersion c' q hq
      annular_periodic := fun r hr =>
        ⟨fun s => by simp only [(S.annular_periodic r hr).1 s], hper r hr⟩
      strand_injective := fun r r' s s' hs hs' h =>
        S.strand_injective r r' s s' hs hs' (hinj (hmem r s hs) (hmem r' s' hs') h)
      plaque_injective := fun c c' q q' hq hq' h =>
        S.plaque_injective c c' q q' hq hq' (hinj (hmem' c q hq) (hmem' c' q' hq') h)
      strand_plaque := fun r c s q hs hq h =>
        S.strand_plaque r c s q hs hq (hinj (hmem r s hs) (hmem' c q hq) h)
      legs_attached := fun c top => by
        obtain ⟨xs, h1, h2, h3⟩ := S.legs_attached c top
        refine ⟨xs, h1, h2, ?_⟩
        rw [List.forall₂_iff_zip] at h3 ⊢
        refine ⟨h3.1, fun {b x} hbx => ?_⟩
        have hq := Diagram.mem_unitSquare_level (h2 x (List.of_mem_zip hbx).2) top
        have hpt : S.plaque c (x, level top) = S.strand b.1 (level b.2) := (h3.2 hbx).1.symm
        have hdet := SurfaceDiagram.det3_spaceMapCLM_pos_of_meet hE
          (mem_figure S b.1 (level_mem_Icc b.2)) hq hpt fun q _ => hΘd _
        obtain ⟨k1, ⟨u, v, hv, k2⟩, k3⟩ := (h3.2 hbx).mapSpace hΘd (by rw [hpt]; exact hdet)
          (hγd b.1 _) (hκd c _)
        refine ⟨k1, ⟨u, v, hv, k2⟩, ?_⟩
        obtain ⟨β, hβ, w, hw⟩ := hcomb b.1 (level b.2) (level_mem_Icc b.2)
        have hvel' : spaceDeriv (fun s => Θ (S.strand b.1 s)) (level b.2) 1 =
            (-outward b.2 * u) • spaceDeriv (fun q => Θ (S.plaque c q)) (x, level top) (1, 0) +
              (-outward b.2 * (v * outward top)) •
                spaceDeriv (fun q => Θ (S.plaque c q)) (x, level top) (0, 1) := by
          rw [← smul_smul, ← smul_smul, ← smul_add, ← k2, smul_smul, neg_mul_neg, ho, one_smul]
        rw [hw, ← hvel, hvel', det3_add_right, det3_smul_right, det3_smul_right, det3_combination,
          mul_zero, add_zero]
        exact mul_pos hβ k3
      strand_mem := fun r s hs h =>
        apply_mem hinj hface hE (hmem r s hs) (S.strand_mem r s hs h).2
      plaque_mem := fun c q hq => apply_mem hinj hface hE (hmem' c q hq) (S.plaque_mem c q hq).2
      free_end := fun b hb => by
        obtain ⟨top, a, ha, h1, h2, h3, h4, h5⟩ := S.free_end b hb
        have h0 : Θ (S.strand b.1 (level b.2)) = (a.1.proj, level top) := by
          rw [h3, hface _ (level_notMem_openUnit top)]
        have hb' := hfree b.1 b.2 hb
        have hb0 := hb'.self_of_nhdsWithin (level_mem_Icc b.2)
        refine ⟨top, a, ha, h1, h2, h0, hb0.trans h4, ?_⟩
        filter_upwards [hb', eventually_vertical hΘ.continuous hE ha h0] with s hs hs'
        exact ⟨hs'.1, hs.trans hb0.symm⟩ }
  refine ⟨D, rfl, Prod.ext ?_ ?_⟩
  · ext z
    simp only [SurfaceDiagram.figure, SurfaceFigure.mapSpace, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨β, hβ, w, hw⟩ := hcomb r s hs
      refine ⟨_, ⟨r, s, hs, a, ha, b * β, mul_pos hb hβ, b * w + c, rfl⟩, ?_⟩
      show _ = (Θ (S.strand r s), (a * outward (S.graph.dir r)) •
        spaceDeriv (fun s => Θ (S.strand r s)) s 1, b • F r s +
          c • spaceDeriv (fun s => Θ (S.strand r s)) s 1, S.colouring.ribbon r)
      rw [hvel, hw]
      simp only [← spaceMapCLM_apply, map_add, map_smul, smul_add, smul_smul, add_smul, add_assoc]
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      obtain ⟨β, hβ, w, hw⟩ := hcomb r s hs
      refine ⟨r, s, hs, a, ha, b / β, div_pos hb hβ, c - b / β * w, ?_⟩
      show _ = (Θ (S.strand r s), (a * outward (S.graph.dir r)) •
        spaceDeriv (fun s => Θ (S.strand r s)) s 1, (b / β) • F r s +
          (c - b / β * w) • spaceDeriv (fun s => Θ (S.strand r s)) s 1, S.colouring.ribbon r)
      rw [hvel, hw]
      simp only [← spaceMapCLM_apply, map_add, map_smul, smul_add, smul_smul, sub_smul,
        div_mul_cancel₀ b hβ.ne', add_assoc, add_sub_cancel]
  · simp only [SurfaceDiagram.figure, SurfaceFigure.mapSpace]
    rw [← range_comp]
    rfl

/-! ### The vectors along a moved ribbon -/

omit [IsOrientedAtlas M] in
/-- The velocity of a smooth curve in `M × ℝ` is smooth. -/
theorem contMDiff_velocity {γ : ℝ → M × ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ γ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
        (⟨(γ s).1, ((spaceDeriv γ s 1).1, (spaceDeriv γ s 1).2.1)⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) ∧
      ContDiff ℝ ∞ fun s => (spaceDeriv γ s 1).2.2 :=
  ⟨(hγ.fst.contMDiff_tangentMap (m := ∞) le_rfl).comp (contMDiffOn_univ.1
      (Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
        ⟨contMDiffOn_id, contMDiffOn_const (c := (1 : ℝ))⟩)),
    (hγ.snd.contDiff.fderiv_right (m := ∞) le_rfl).clm_apply (contDiff_const (c := (1 : ℝ)))⟩

variable [T2Space M] {H : ℝ → M × ℝ → M × ℝ}

/-- Along a moved ribbon the images of the framing vectors can be multiplied by positive numbers and
changed by multiples of the velocity, smoothly in the time and the parameter together, such that
near a free end they are the framing vector of this end at all times. -/
theorem exists_coefficients_end (S : SurfaceDiagram U A B)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => H z.1 z.2))
    (hface : ∀ t, ∀ q : M × ℝ, q.2 ∉ Ioo (0 : ℝ) 1 → H t q = q)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, ∃ E : SurfaceDiagram U A B, E.figure = S.figure.mapSpace (H t))
    (r : Fin S.graph.ribbons) (e : Bool) :
    ∃ β c : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ β (Icc 0 1 ×ˢ univ) ∧ ContDiffOn ℝ ∞ c (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s, 0 < β (t, s)) ∧
      (S.graph.IsFree (r, e) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level e),
        β (t, s) • spaceMapDeriv (H t) (S.strand r s) (S.framing r s) +
          c (t, s) • spaceMapDeriv (H t) (S.strand r s) (spaceDeriv (S.strand r) s 1) =
            S.framing r (level e)) := by
  by_cases hb : S.graph.IsFree (r, e)
  swap
  · exact ⟨fun _ => 1, fun _ => 0, contDiffOn_const, contDiffOn_const, fun _ _ _ => one_pos,
      fun h => absurd h hb⟩
  obtain ⟨top, a, ha, -, -, h1, h2, -⟩ := S.free_end (r, e) hb
  have h0 : ∀ t, H t (S.strand r (level e)) = (a.1.proj, level top) := fun t => by
    rw [h1, hface t _ (level_notMem_openUnit top)]
  have hHt : ∀ t, Continuous (H t) := fun t =>
    hH.continuous.comp (continuous_const.prodMk continuous_id)
  set W : ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    spaceMapDeriv (H p.1) (S.strand r p.2) (S.framing r p.2) with hW
  set V : ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    spaceMapDeriv (H p.1) (S.strand r p.2) (spaceDeriv (S.strand r) p.2 1) with hV
  have hvert : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level e),
      (H t (S.strand r s)).1 = a.1.proj ∧
      (∃ b > (0 : ℝ), ∃ c : ℝ, W (t, s) = (b * (a.1.snd : ℝ × ℝ).1, b * (a.1.snd : ℝ × ℝ).2, c)) ∧
      ∃ z : ℝ, z ≠ 0 ∧ V (t, s) = (0, 0, z) := fun t ht => by
    obtain ⟨E, hE⟩ := hE t ht
    exact eventually_vertical (hHt t) hE ha (h0 t)
  obtain ⟨hW₁, hW₃⟩ := contMDiff_spaceMapDeriv hH (S.strand_contMDiff r).2
    (S.framing_contMDiff r).1 (S.framing_contMDiff r).2
  obtain ⟨-, hV₃⟩ := contMDiff_spaceMapDeriv hH (S.strand_contMDiff r).2
    (contMDiff_velocity (S.contMDiff_strand r)).1 (contMDiff_velocity (S.contMDiff_strand r)).2
  -- the length of the vector in a chart, measured by a linear function
  set χ := chartAt (ℝ × ℝ) a.1.proj with hχ
  set u : ℝ × ℝ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) χ a.1.proj a.1.snd with hu
  have hu0 : u ≠ 0 := fun h => (if top then B else A).framing_ne_zero a ha
    ((mdifferentiable_chart (I := 𝓘(ℝ, ℝ × ℝ)) a.1.proj).mfderiv_injective
      (mem_chart_source _ _) (h.trans (map_zero _).symm))
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu0
  set b : ℝ × ℝ → ℝ := fun p =>
    l ((mapDeriv χ (H p.1 (S.strand r p.2)).1 (W p)).1,
      (mapDeriv χ (H p.1 (S.strand r p.2)).1 (W p)).2.1) with hbdef
  have hbeq : ∀ p (k c : ℝ), (H p.1 (S.strand r p.2)).1 = a.1.proj →
      W p = (k * (a.1.snd : ℝ × ℝ).1, k * (a.1.snd : ℝ × ℝ).2, c) → b p = k := by
    intro p k c hp hk
    have e : mapDeriv χ (H p.1 (S.strand r p.2)).1 (W p) = ((k • u).1, (k • u).2, c) := by
      let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) χ a.1.proj
      have hL : L (k • (a.1.snd : ℝ × ℝ)) = k • u := L.map_smul k _
      rw [hp, hk, ← hL]
      rfl
    simp only [hbdef, e]
    show l (k • u) = k
    rw [map_smul, hl, smul_eq_mul, mul_one]
  have hfc : Continuous fun p : ℝ × ℝ => (H p.1 (S.strand r p.2)).1 :=
    (hH.continuous.comp (continuous_fst.prodMk
      ((S.contMDiff_strand r).continuous.comp continuous_snd))).fst
  set J : Set (ℝ × ℝ) := (fun p => (H p.1 (S.strand r p.2)).1) ⁻¹' χ.source with hJ
  have hJo : IsOpen J := χ.open_source.preimage hfc
  have hbs : ContDiffOn ℝ ∞ b J := by
    have h := FurtherNotions.SurfaceDeformation.contDiffOn_mapDeriv_chart
      (f := fun p : ℝ × ℝ => H p.1 (S.strand r p.2)) hW₁ hW₃ a.1.proj
    exact l.contDiff.comp_contDiffOn (h.fst.prodMk h.snd.fst)
  -- near the end the coefficients are smooth at all times
  set O : Set (ℝ × ℝ) := (J ∩ b ⁻¹' Ioi 0) ∩ {p | (V p).2.2 ≠ 0} with hO
  have hOo : IsOpen O := (hbs.continuousOn.isOpen_inter_preimage hJo isOpen_Ioi).inter
    (isOpen_ne_fun hV₃.continuous continuous_const)
  have hsub : Icc (0 : ℝ) 1 ×ˢ {level e} ⊆ O := by
    rintro ⟨t, s⟩ ⟨ht, rfl⟩
    obtain ⟨k1, ⟨k, hk, c, k2⟩, z, hz, k3⟩ := (hvert t ht).self_of_nhdsWithin (level_mem_Icc e)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show (H t (S.strand r (level e))).1 ∈ χ.source
      rw [k1]
      exact mem_chart_source _ _
    · show 0 < b (t, level e)
      rw [hbeq (t, level e) k c k1 k2]
      exact hk
    · show (V (t, level e)).2.2 ≠ 0
      rw [k3]
      exact hz
  obtain ⟨T, Z, -, hZ, hIT, hZe, hTZ⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hOo hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hZ (level e) (hZe rfl)
  let φ : ContDiffBump (level e) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hφZ : tsupport φ ⊆ Z := by
    rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hsm : ∀ g : ℝ × ℝ → ℝ, (∀ p ∈ O, ContDiffAt ℝ ∞ g p) →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ p.2 * g p) (Icc 0 1 ×ˢ univ) := by
    intro g hg p hp
    by_cases hpZ : p.2 ∈ Z
    · exact ((φ.contDiff.comp contDiff_snd).contDiffAt.mul
        (hg p (hTZ ⟨hIT hp.1, hpZ⟩))).contDiffWithinAt
    · have h : ∀ᶠ q : ℝ × ℝ in 𝓝 p, φ q.2 * g q = 0 := by
        have h' : ∀ᶠ y in 𝓝 p.2, φ y = 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hpZ (hφZ h)
        exact (continuous_snd.continuousAt.eventually h').mono fun q hq => by rw [hq, zero_mul]
      exact (contDiffAt_const.congr_of_eventuallyEq h).contDiffWithinAt
  have hbO : ∀ p ∈ O, ContDiffAt ℝ ∞ b p ∧ b p ≠ 0 ∧ (V p).2.2 ≠ 0 := fun p hp =>
    ⟨hbs.contDiffAt (hJo.mem_nhds hp.1.1), (ne_of_gt hp.1.2), hp.2⟩
  refine ⟨fun p => 1 + φ p.2 * ((b p)⁻¹ - 1), fun p => φ p.2 * -((W p).2.2 / (b p * (V p).2.2)),
    contDiffOn_const.add (hsm _ fun p hp => ((hbO p hp).1.inv (hbO p hp).2.1).sub contDiffAt_const),
    hsm _ fun p hp => (hW₃.contDiffAt.div ((hbO p hp).1.mul hV₃.contDiffAt)
      (mul_ne_zero (hbO p hp).2.1 (hbO p hp).2.2)).neg, fun t ht s => ?_, fun _ t ht => ?_⟩
  · by_cases hs : φ s = 0
    · show 0 < 1 + φ s * _
      rw [hs, zero_mul, add_zero]
      exact one_pos
    · have hsZ : s ∈ Z := hφZ (subset_tsupport _ (Function.mem_support.2 hs))
      have hb0 : 0 < b (t, s) := (hTZ (show (t, s) ∈ T ×ˢ Z from ⟨hIT ht, hsZ⟩)).1.2
      have h1 : φ s ≤ 1 := φ.le_one
      have h2 : 0 < φ s := lt_of_le_of_ne φ.nonneg (Ne.symm hs)
      have h3 : 0 < φ s * (b (t, s))⁻¹ := mul_pos h2 (inv_pos.2 hb0)
      show 0 < 1 + φ s * ((b (t, s))⁻¹ - 1)
      rw [mul_sub, mul_one]
      linarith
  · filter_upwards [hvert t ht, nhdsWithin_le_nhds φ.eventuallyEq_one] with s hs hφs
    obtain ⟨k1, ⟨k, hk, c, k2⟩, z, hz, k3⟩ := hs
    have hφ1 : φ s = 1 := hφs
    show (1 + φ s * ((b (t, s))⁻¹ - 1)) • W (t, s) +
      (φ s * -((W (t, s)).2.2 / (b (t, s) * (V (t, s)).2.2))) • V (t, s) = _
    have hk' := hk.ne'
    rw [hφ1, hbeq (t, s) k c k1 k2, k2, k3, h2, one_mul, one_mul, add_sub_cancel]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [hk']
    · simp [hk']
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring

/-- Along a moved ribbon the images of the framing vectors can be multiplied by positive numbers and
changed by multiples of the velocity, smoothly in the time and the parameter together, such that
near every free end they are the framing vector of this end at all times. Along annuli the images
are kept. -/
theorem exists_coefficients (S : SurfaceDiagram U A B)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => H z.1 z.2))
    (hface : ∀ t, ∀ q : M × ℝ, q.2 ∉ Ioo (0 : ℝ) 1 → H t q = q)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, ∃ E : SurfaceDiagram U A B, E.figure = S.figure.mapSpace (H t))
    (r : Fin S.graph.ribbons) :
    ∃ β c : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ β (Icc 0 1 ×ˢ univ) ∧ ContDiffOn ℝ ∞ c (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s, 0 < β (t, s)) ∧
      (S.graph.annular r = true → ∀ p, β p = 1 ∧ c p = 0) ∧
      ∀ e, S.graph.IsFree (r, e) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level e),
        β (t, s) • spaceMapDeriv (H t) (S.strand r s) (S.framing r s) +
          c (t, s) • spaceMapDeriv (H t) (S.strand r s) (spaceDeriv (S.strand r) s 1) =
            S.framing r (level e) := by
  by_cases hr : S.graph.annular r = true
  · exact ⟨fun _ => 1, fun _ => 0, contDiffOn_const, contDiffOn_const, fun _ _ _ => one_pos,
      fun _ _ => ⟨rfl, rfl⟩, fun e h => by simp [RibbonGraphB.IsFree, hr] at h⟩
  choose β c hβ hc hpos hend using exists_coefficients_end S hH hface hE r
  set σ : ℝ × ℝ → ℝ := fun p => Real.smoothTransition (3 * p.2 - 1) with hσ
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hσ0 : ∀ p, 0 ≤ σ p := fun p => Real.smoothTransition.nonneg _
  have hσ1 : ∀ p, σ p ≤ 1 := fun p => Real.smoothTransition.le_one _
  refine ⟨fun p => (1 - σ p) * β false p + σ p * β true p,
    fun p => (1 - σ p) * c false p + σ p * c true p,
    ((contDiff_const.sub hσs).contDiffOn.mul (hβ false)).add (hσs.contDiffOn.mul (hβ true)),
    ((contDiff_const.sub hσs).contDiffOn.mul (hc false)).add (hσs.contDiffOn.mul (hc true)),
    fun t ht s => ?_, fun h => absurd h hr, fun e he t ht => ?_⟩
  · have h0 := hpos false t ht s
    have h1 := hpos true t ht s
    rcases (hσ1 (t, s)).eq_or_lt with h | h
    · show 0 < (1 - σ (t, s)) * _ + σ (t, s) * _
      rw [h, sub_self, zero_mul, zero_add, one_mul]
      exact h1
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) h0) (mul_nonneg (hσ0 _) h1.le)
  · have key : ∀ᶠ s in 𝓝 (level e), σ (t, s) = level e := by
      cases e
      · filter_upwards [Iio_mem_nhds (show level false < 1 / 3 by norm_num [level])] with s hs
        exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hs])
      · filter_upwards [Ioi_mem_nhds (show 2 / 3 < level true by norm_num [level])] with s hs
        exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hs])
    filter_upwards [hend e he t ht, nhdsWithin_le_nhds key] with s hs hs'
    rw [← hs]
    simp only [hs']
    cases e <;> simp [level]

end MotionFamily

/-- **Isotopic diagrams are isotopic as ribbon graphs.** An isotopy of `M × ℝ` that carries a
diagram over a surface through diagrams to a second one gives an isotopy of ribbon graphs from the
first diagram to the second. -/
theorem SurfaceDiagram.IsotopicB.ribbonIsotopic {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] {U : Opens M}
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S S' : SurfaceDiagram U A B} (h : S.IsotopicB S') :
    Published5.RibbonIsotopic S S' := by
  obtain ⟨H, hH, h0, ⟨K, -, hK, hKfix⟩, hE, h1⟩ := h
  have hface : ∀ t, ∀ q : M × ℝ, q.2 ∉ Ioo (0 : ℝ) 1 → H t q = q := fun t q hq =>
    hKfix t q fun h => hq (by
      have h' := interior_mono hK h
      rw [interior_prod_eq, interior_Icc] at h'
      exact h'.2)
  choose β c hβ hc hpos hann hfree using
    MotionFamily.exists_coefficients S hH hface fun t ht => (hE t ht).2
  let ν : Fin S.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ := fun r p =>
    β r p • spaceMapDeriv (H p.1) (S.strand r p.2) (S.framing r p.2) +
      c r p • spaceMapDeriv (H p.1) (S.strand r p.2) (spaceDeriv (S.strand r) p.2 1)
  have hν : ∀ r, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun p : ℝ × ℝ =>
        (⟨(H p.1 (S.strand r p.2)).1, ((ν r p).1, (ν r p).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
        (Icc 0 1 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun p => (ν r p).2.2) (Icc 0 1 ×ˢ univ) := fun r => by
    obtain ⟨hW, hW₃⟩ := MotionFamily.contMDiff_spaceMapDeriv hH (S.strand_contMDiff r).2
      (S.framing_contMDiff r).1 (S.framing_contMDiff r).2
    obtain ⟨hV, hV₃⟩ := MotionFamily.contMDiff_spaceMapDeriv hH (S.strand_contMDiff r).2
      (MotionFamily.contMDiff_velocity (S.contMDiff_strand r)).1
      (MotionFamily.contMDiff_velocity (S.contMDiff_strand r)).2
    exact ⟨MotionFamily.contMDiffOn_combination (hβ r) (hc r) hW.contMDiffOn hV.contMDiffOn,
      ((hβ r).mul hW₃.contDiffOn).add ((hc r).mul hV₃.contDiffOn)⟩
  have hD : ∀ t : unitInterval, ∃ D : SurfaceDiagram U A B,
      FurtherNotions.RibbonGraphB.SurfaceDiagram.data D = ⟨S.graph, S.colouring,
        fun r s => H t (S.strand r s), fun r s => ν r (t, s), fun c q => H t (S.plaque c q)⟩ ∧
      D.figure = S.figure.mapSpace (H t) := fun t => by
    obtain ⟨hinj, E, hE⟩ := hE t t.2
    have hs : ∀ s : ℝ, ((t : ℝ), s) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun s => ⟨t.2, mem_univ s⟩
    have hline : ContDiff ℝ ∞ fun s : ℝ => ((t : ℝ), s) := contDiff_const.prodMk contDiff_id
    refine MotionFamily.exists_image (hH.comp (contMDiff_const.prodMk contMDiff_id)) hinj (hface t)
      hE (F := fun r s => ν r (t, s)) (fun r => ⟨?_, ?_⟩) (fun r s _ =>
        ⟨β r (t, s), hpos r t t.2 s, c r (t, s), rfl⟩) (fun r hr s => ?_)
      fun r e he => hfree r e he t t.2
    · exact contMDiffOn_univ.1 ((hν r).1.comp hline.contMDiff.contMDiffOn fun s _ => hs s)
    · exact contDiffOn_univ.1 ((hν r).2.comp hline.contDiffOn fun s _ => hs s)
    · simp only [ν, (hann r hr _).1, (hann r hr _).2, one_smul, zero_smul, add_zero,
        (S.annular_periodic r hr).1 s, (S.annular_periodic r hr).2 s]
  choose D hdata hfig using hD
  have hstep : Published5.RibbonIsotopyStep (D 0) (D 1) :=
    ⟨D, ⟨S.graph, S.colouring, fun r p => H p.1 (S.strand r p.2), ν,
      fun c p => H p.1 (S.plaque c p.2), fun r => ⟨?_, (hν r).1, (hν r).2⟩, fun c => ?_, hdata⟩,
      rfl, rfl⟩
  · refine .trans _ (D 0) _ (.rel _ _ (Or.inl ?_))
      (.trans _ (D 1) _ (.rel _ _ (Or.inr hstep)) (.rel _ _ (Or.inl ?_)))
    · rw [hfig, show H ((0 : unitInterval) : ℝ) = fun y => y from funext h0,
        SurfaceFigure.mapSpace_id]
    · rw [hfig, h1]
      rfl
  · exact (hH.comp (contDiff_fst.contMDiff.prodMk
      ((S.contMDiff_strand r).comp contDiff_snd.contMDiff))).contMDiffOn
  · exact (hH.comp (contDiff_fst.contMDiff.prodMk
      ((S.contMDiff_plaque c).comp contDiff_snd.contMDiff))).contMDiffOn

end RibbonGraphB

end
