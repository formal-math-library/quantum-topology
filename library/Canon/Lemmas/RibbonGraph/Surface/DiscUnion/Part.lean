/-
The part of a ribbon diagram that lies over one piece of a separated surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.Lemmas.RibbonGraph.Surface.Motion
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.RibbonGraph.Surface.FigureEq

/-!
# The part of a diagram over an open piece

Let `V` be an open subset of the surface `U` whose rest in `U` is open too. Every ribbon and every
coupon of a diagram over `U` lies wholly over `V` or wholly over the rest, and a coupon lies over
`V` exactly when the ribbons attached to it do. So the ribbons and coupons over `V` form a diagram
over `V` between the points of bottom and top that lie in `V`.

## Main definitions

* `RibbonGraphB.SurfaceBoundary.part`: the points of a boundary in an open set.
* `RibbonGraphB.SurfaceFigure.over`: the points and squares of a figure over a set.
* `RibbonGraphB.SurfaceDiagram.part`: the part of a diagram over an open piece.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_part`: the part exists.
* `RibbonGraphB.SurfaceDiagram.figure_part`: its figure.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

section Separated

variable {M : Type*} [TopologicalSpace M] {U V : Opens M}

/-- A preconnected subset of `U` with a point in `V` lies in `V`, when the rest of `U` is open. -/
theorem subset_of_isPreconnected_of_isOpen_sdiff (hsep : IsOpen ((U : Set M) \ V)) {s : Set M}
    (hs : IsPreconnected s) (hsU : s ⊆ U) {p : M} (hp : p ∈ s) (hpV : p ∈ V) : s ⊆ V :=
  hs.subset_left_of_subset_union V.isOpen hsep disjoint_sdiff_right
    (fun x hx => by
      by_cases h : x ∈ (V : Set M)
      · exact Or.inl h
      · exact Or.inr ⟨hsU hx, h⟩)
    ⟨p, hp, hpV⟩

/-- Two points of a preconnected subset of `U` lie over `V` together, when the rest of `U` is
open. -/
theorem mem_iff_mem_of_isPreconnected (hsep : IsOpen ((U : Set M) \ V)) {X : Type*}
    [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s) {f : X → M} (hf : ContinuousOn f s)
    (hfU : MapsTo f s U) {x y : X} (hx : x ∈ s) (hy : y ∈ s) : f x ∈ V ↔ f y ∈ V :=
  ⟨fun h => subset_of_isPreconnected_of_isOpen_sdiff hsep (hs.image f hf) hfU.image_subset
      (mem_image_of_mem f hx) h (mem_image_of_mem f hy),
    fun h => subset_of_isPreconnected_of_isOpen_sdiff hsep (hs.image f hf) hfU.image_subset
      (mem_image_of_mem f hy) h (mem_image_of_mem f hx)⟩

end Separated

variable {C : Type u} [Category.{v} C]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The points of a boundary that lie in the open set `V`, as a boundary over `V`. -/
def SurfaceBoundary.part {U : Opens M} (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (V : Opens M) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C where
  pts := {a ∈ A.pts | a.1.proj ∈ V}
  finite := A.finite.subset fun _ ha => ha.1
  mem_surface _ ha := ha.2
  framing_ne_zero a ha := A.framing_ne_zero a ha.1
  position_injective a ha b hb h := A.position_injective a ha.1 b hb.1 h

/-- The points of a figure over the set `W`, and its squares that lie over `W`. -/
def SurfaceFigure.over (W : Set M) (T : SurfaceFigure M C) : SurfaceFigure M C :=
  ({z | z ∈ T.1 ∧ z.1.1 ∈ W}, {w | w ∈ T.2 ∧ ∀ q, (w.1 q).1 ∈ W})

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U V : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

variable (S : SurfaceDiagram U A B)

variable (hsep : IsOpen ((U : Set M) \ V))

include hsep in
/-- A ribbon lies wholly over `V` or wholly over the rest. -/
theorem strand_fst_mem_iff (r : Fin S.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (S.strand r s).1 ∈ V ↔ (S.strand r 0).1 ∈ V :=
  mem_iff_mem_of_isPreconnected hsep isPreconnected_Icc
    (f := fun s => (S.strand r s).1) (S.strand_contMDiff r).1.continuous.continuousOn
    (fun _ ht => S.strand_fst_mem r ht) hs ⟨le_rfl, zero_le_one⟩

include hsep in
/-- A coupon lies wholly over `V` or wholly over the rest. -/
theorem plaque_fst_mem_iff (c : Fin S.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (S.plaque c q).1 ∈ V ↔ (S.plaque c (0, 0)).1 ∈ V :=
  mem_iff_mem_of_isPreconnected hsep (isPreconnected_Icc.prod isPreconnected_Icc)
    (f := fun q => (S.plaque c q).1) (S.plaque_contMDiff c).1.continuous.continuousOn
    (fun _ ht => (S.plaque_mem c _ ht).1) hq
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩

/-- An attached base of a ribbon is a point of its coupon. -/
theorem exists_strand_eq_plaque {c : Fin S.graph.coupons} {top : Bool}
    {b : Fin S.graph.ribbons × Bool} (hb : b ∈ S.graph.legs c top) :
    ∃ q ∈ unitSquare, S.strand b.1 (level b.2) = S.plaque c q := by
  obtain ⟨xs, -, hI, hxs⟩ := S.legs_attached c top
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hi' : i < xs.length := hxs.length_eq ▸ hi
  have h := (List.forall₂_iff_get.1 hxs).2 i hi hi'
  simp only [List.get_eq_getElem] at h
  have hx := hI _ (List.getElem_mem hi')
  exact ⟨(xs[i], level top), ⟨Ioo_subset_Icc_self hx, level_mem_Icc top⟩, h.1⟩

include hsep in
/-- A coupon lies over `V` exactly when a ribbon attached to it does. -/
theorem plaque_iff_strand_of_mem_legs {c : Fin S.graph.coupons} {top : Bool}
    {b : Fin S.graph.ribbons × Bool} (hb : b ∈ S.graph.legs c top) :
    (S.plaque c (0, 0)).1 ∈ V ↔ (S.strand b.1 0).1 ∈ V := by
  obtain ⟨q, hq, h⟩ := S.exists_strand_eq_plaque hb
  rw [← S.strand_fst_mem_iff hsep b.1 (level_mem_Icc b.2), h, S.plaque_fst_mem_iff hsep c hq]

include hsep in
/-- **The part of a diagram over an open piece.** The ribbons and coupons over `V` form a diagram
over `V` whose figure is the figure over `V`. -/
theorem exists_part :
    ∃ T : SurfaceDiagram V (A.part V) (B.part V), T.figure = S.figure.over V := by
  classical
  let R := {r : Fin S.graph.ribbons // (S.strand r 0).1 ∈ V}
  let K := {c : Fin S.graph.coupons // (S.plaque c (0, 0)).1 ∈ V}
  let er : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  let ec : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
  let ι : Fin (Fintype.card R) × Bool → Fin S.graph.ribbons × Bool := fun b => ((er b.1).1, b.2)
  have hι : Injective ι := fun b b' h => Prod.ext
    (er.injective (Subtype.ext (congrArg Prod.fst h)))
    (congrArg (fun x : Fin S.graph.ribbons × Bool => x.2) h)
  let legs : Fin (Fintype.card K) → Bool → List (Fin (Fintype.card R) × Bool) := fun c top =>
    (S.graph.legs (ec c).1 top).pmap
      (fun b (hb : (S.strand b.1 0).1 ∈ V) => (er.symm ⟨b.1, hb⟩, b.2))
      fun b hb => (S.plaque_iff_strand_of_mem_legs hsep hb).1 (ec c).2
  have hlegs : ∀ c top, (legs c top).map ι = S.graph.legs (ec c).1 top := fun c top => by
    rw [List.map_pmap]
    simp [ι]
  have hmem : ∀ c top b, b ∈ legs c top ↔ ι b ∈ S.graph.legs (ec c).1 top := fun c top b => by
    rw [← hlegs, List.mem_map_of_injective hι]
  let Γ : RibbonGraphB :=
    { ribbons := Fintype.card R
      coupons := Fintype.card K
      dir := fun r => S.graph.dir (er r).1
      annular := fun r => S.graph.annular (er r).1
      legs := legs
      legs_nodup := fun c top => .of_map ι (by rw [hlegs]; exact S.graph.legs_nodup _ _)
      legs_disjoint := fun c top c' top' h b hb hb' =>
        S.graph.legs_disjoint (ec c).1 top (ec c').1 top'
          (fun he => h (Prod.ext (ec.injective (Subtype.ext (congrArg Prod.fst he)))
            (congrArg (fun x : Fin S.graph.coupons × Bool => x.2) he)))
          ((hmem c top b).1 hb) ((hmem c' top' b).1 hb')
      annular_not_leg := fun r e c top hr hm =>
        S.graph.annular_not_leg _ e _ top hr ((hmem c top _).1 hm) }
  have hfree : ∀ b, Γ.IsFree b ↔ S.graph.IsFree (ι b) := fun b => by
    refine and_congr_right fun _ => ⟨fun h c top hb => ?_, fun h c top hb => ?_⟩
    · have hc : (S.plaque c (0, 0)).1 ∈ V :=
        (S.plaque_iff_strand_of_mem_legs hsep hb).2 (er b.1).2
      refine h (ec.symm ⟨c, hc⟩) top ?_
      refine (hmem _ top b).2 ?_
      rw [Equiv.apply_symm_apply]
      exact hb
    · exact h _ top ((hmem c top b).1 hb)
  have hcol : ∀ c top, Γ.baseColour (fun r => S.colouring.ribbon (er r).1) c top =
      S.graph.baseColour S.colouring.ribbon (ec c).1 top := fun c top => by
    unfold RibbonGraphB.baseColour
    rw [← hlegs, List.map_map]
    rfl
  have hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (S.strand (er r).1 s).1 ∈ V := fun r s hs =>
    (S.strand_fst_mem_iff hsep _ hs).2 (er r).2
  have hplaque : ∀ c, ∀ q ∈ unitSquare, (S.plaque (ec c).1 q).1 ∈ V := fun c q hq =>
    (S.plaque_fst_mem_iff hsep _ hq).2 (ec c).2
  let T : SurfaceDiagram V (A.part V) (B.part V) :=
    { graph := Γ
      colouring :=
        { ribbon := fun r => S.colouring.ribbon (er r).1
          coupon := fun c => eqToHom (hcol c false) ≫ S.colouring.coupon (ec c).1 ≫
            eqToHom (hcol c true).symm }
      strand := fun r => S.strand (er r).1
      framing := fun r => S.framing (er r).1
      plaque := fun c => S.plaque (ec c).1
      boundary_covered := fun top a ha => by
        have ha' : a ∈ (if top then B else A).pts ∧ a.1.proj ∈ V := by cases top <;> exact ha
        obtain ⟨b, hb, h⟩ := S.boundary_covered top a ha'.1
        have hr : (S.strand b.1 0).1 ∈ V := by
          rw [← S.strand_fst_mem_iff hsep b.1 (level_mem_Icc b.2), h]
          exact ha'.2
        have hbι : ι (er.symm ⟨b.1, hr⟩, b.2) = b := by simp [ι]
        refine ⟨(er.symm ⟨b.1, hr⟩, b.2), (hfree _).2 (by rw [hbι]; exact hb), ?_⟩
        simpa using h
      plaque_upward := fun c q hq => S.plaque_upward _ q hq
      strand_contMDiff := fun r => S.strand_contMDiff _
      framing_contMDiff := fun r => S.framing_contMDiff _
      plaque_contMDiff := fun c => S.plaque_contMDiff _
      framing_independent := fun r s hs => S.framing_independent _ s hs
      plaque_immersion := fun c q hq => S.plaque_immersion _ q hq
      annular_periodic := fun r hr => S.annular_periodic _ hr
      strand_injective := fun r r' s s' hs hs' h => by
        obtain ⟨h1, h2⟩ := S.strand_injective _ _ s s' hs hs' h
        exact ⟨er.injective (Subtype.ext h1), h2⟩
      plaque_injective := fun c c' q q' hq hq' h => by
        obtain ⟨h1, h2⟩ := S.plaque_injective _ _ q q' hq hq' h
        exact ⟨ec.injective (Subtype.ext h1), h2⟩
      strand_plaque := fun r c s q hs hq h => by
        obtain ⟨e, top, hb, h1, h2⟩ := S.strand_plaque _ _ s q hs hq h
        exact ⟨e, top, (hmem c top (r, e)).2 hb, h1, h2⟩
      legs_attached := fun c top => by
        obtain ⟨xs, h1, h2, h3⟩ := S.legs_attached (ec c).1 top
        refine ⟨xs, h1, h2, ?_⟩
        rw [← hlegs, List.forall₂_map_left_iff] at h3
        exact h3
      strand_mem := fun r s hs h => ⟨hstrand r s hs, (S.strand_mem _ s hs fun e he =>
        h e ((hfree (r, e)).2 he)).2⟩
      plaque_mem := fun c q hq => ⟨hplaque c q hq, (S.plaque_mem _ q hq).2⟩
      free_end := fun b hb => by
        obtain ⟨top, a, ha, h1, h2, h3⟩ := S.free_end (ι b) ((hfree b).1 hb)
        have hp : a.1.proj ∈ V := by
          rw [show a.1.proj = (S.strand (er b.1).1 (level b.2)).1 from
            (congrArg Prod.fst h3.1).symm]
          exact hstrand _ _ (level_mem_Icc _)
        exact ⟨top, a, by cases top <;> exact ⟨ha, hp⟩, h1, h2, h3⟩ }
  refine ⟨T, Prod.ext ?_ ?_⟩
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨⟨(er r).1, s, hs, a, ha, b, hb, c, rfl⟩, hstrand r s hs⟩
    · rintro ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hz⟩
      refine ⟨er.symm ⟨r, (S.strand_fst_mem_iff hsep r hs).1 hz⟩, s, hs, a, ha, b, hb, c, ?_⟩
      simp only [T, Γ, Equiv.apply_symm_apply]
  · ext w
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨⟨(ec c).1, Prod.ext rfl ?_⟩, fun q => hplaque c q q.2⟩
      exact (arrow_mk_eqToHom_comp _ _ _).symm
    · rintro ⟨⟨c, rfl⟩, hw⟩
      have hc : (S.plaque c (0, 0)).1 ∈ V :=
        hw ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
      refine ⟨ec.symm ⟨c, hc⟩, Prod.ext ?_ ((arrow_mk_eqToHom_comp _ _ _).trans ?_)⟩
      · exact congrArg (fun k : K => unitSquare.domRestrict (S.plaque k.1)) (ec.apply_symm_apply _)
      · exact congrArg (fun k : K => Arrow.mk (S.colouring.coupon k.1)) (ec.apply_symm_apply _)

/-- The part of a diagram over the open piece `V`. -/
def part : SurfaceDiagram V (A.part V) (B.part V) :=
  (S.exists_part hsep).choose

/-- The figure of the part over `V` is the figure over `V`. -/
theorem figure_part : (S.part hsep).figure = S.figure.over V :=
  (S.exists_part hsep).choose_spec

end SurfaceDiagram

end RibbonGraphB

end
