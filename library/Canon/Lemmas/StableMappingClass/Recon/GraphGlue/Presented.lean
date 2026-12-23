/-
Gluings along stable graphs, presented.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Vertex

/-!
# Presentations of curves glued along graphs

A gluing of presented curves is presented by their disjoint union.  So the values of the gluing
maps of Deligne–Mumford data are presented on surfaces built from those of the curves glued.

## Main definitions

* `StableMappingClass.Recon.IsPresentedAt`: a point of `M(g, n)` has a presentation.

## Main results

* `presentedAt_relabel`, `presentedAt_glueSep`, `presentedAt_glueNonsep`, `presentedAt_glueGraph`:
  relabelling and the gluings carry presentations to presentations.
-/

open Function Set Topology AlgebraicTopology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

variable {g n : ℕ}

/-- **A gluing of presented curves is presented by their disjoint union.** -/
theorem isPresented_glueMany {ι : Type} {gs ns : ι → ℕ} {C : StableNodalCurve g n}
    {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
    {leg : Fin n → Σ v, Fin (ns v)} (hC : C.IsGluing Cs joins leg) {X : ι → Type}
    [∀ v, TopologicalSpace (X v)] [∀ v, ChartedSpace ℂ (X v)] [∀ v, RiemannSurface (X v)]
    {P : ∀ v, Set (Sym2 (X v))} {m : ∀ v, Fin (ns v) → X v}
    (h : ∀ v, IsPresented (Cs v) (P v) (m v)) :
    IsPresented C
      ((⋃ v, Sym2.map (Sigma.mk v) '' P v) ∪
        Sym2.map (fun p => (⟨p.1, m p.1 p.2⟩ : Σ v, X v)) '' joins)
      fun j => ⟨(leg j).1, m (leg j).1 (leg j).2⟩ := by
  choose e he hme using h
  obtain ⟨-, i, hi, hb, hn, hm⟩ := hC
  have hbij : Bijective fun p : Σ v, X v => i p.1 ((e p.1).toEquiv p.2) :=
    hb.comp (f := fun p : Σ v, X v => (⟨p.1, (e p.1).toEquiv p.2⟩ : Σ v, (Cs v).carrier))
      (Equiv.bijective (Equiv.sigmaCongrRight fun v => (e v).toEquiv))
  obtain ⟨f, hf⟩ := exists_biholomorph_of_bijective
    (f := fun p : Σ v, X v => i p.1 ((e p.1).toEquiv p.2))
    (mdifferentiable_of_comp_sigmaMk fun v => (hi v).1.comp (e v).mdifferentiable_toFun)
    (isOpenEmbedding_of_partition (fun v => (hi v).2.comp (biholHomeomorph (e v)).isOpenEmbedding)
      hbij.1) hbij
  refine ⟨f, ?_, fun j => ?_⟩
  · rw [hn, image_union, image_iUnion]
    simp only [← he, ← image_comp, comp_def, Sym2.map_map, hf, hme]
  · rw [hm, hme, hf]

variable (M : ModuliIntersectionData.{1}) (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)

/-- The point has the presentation `(P, m)`. -/
def IsPresentedAt {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    (x : M.space g n) (P : Set (Sym2 X)) (m : Fin n → X) : Prop :=
  ∃ C : StableNodalCurve g n, e g n x = .mk C ∧ IsPresented C P m

/-- The homeomorphisms turn the maps of `M` into gluings of curves. -/
structure IsGluingHomeomorph : Prop where
  /-- Relabelling is relabelling of curves. -/
  relabel : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (C D : StableNodalCurve g n),
    D.IsGluing (ι := Unit) (fun _ => C) ∅ (fun j => ⟨(), σ.symm j⟩) →
      e g n (M.relabel σ ((e g n).symm (.mk C))) = .mk D
  /-- Separating gluing is gluing of curves. -/
  glueSep : ∀ (gs ns : Bool → ℕ) (g n : ℕ) (h : gs false + gs true = g)
    (h' : ns false + ns true = n) (Cs : ∀ b, StableNodalCurve (gs b) (ns b + 1))
    (C : StableNodalCurve g n),
    C.IsGluing Cs {s(⟨false, Fin.last _⟩, ⟨true, Fin.last _⟩)}
      (fun j => Sum.elim (fun a => ⟨false, a.castSucc⟩) (fun b => ⟨true, b.castSucc⟩)
        (finSumFinEquiv.symm (Fin.cast h'.symm j))) →
      e g n (M.glueSep h h' ((e _ _).symm (.mk (Cs false)), (e _ _).symm (.mk (Cs true)))) = .mk C
  /-- Non-separating gluing is gluing of curves. -/
  glueNonsep : ∀ (g g' n : ℕ) (h : g' + 1 = g) (C₀ : StableNodalCurve g' (n + 2))
    (C : StableNodalCurve g n),
    C.IsGluing (ι := Unit) (fun _ => C₀)
      {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)}
      (fun j => ⟨(), j.castSucc.castSucc⟩) →
      e g n (M.glueNonsep h ((e _ _).symm (.mk C₀))) = .mk C
  /-- Gluing along a graph is gluing of curves. -/
  glueGraph : ∀ (g n : ℕ) (Γ : StableGraph g n)
    (Cs : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)) (C : StableNodalCurve g n),
    C.IsGluing Cs (graphJoins Γ) (graphLeg Γ) →
      e g n (M.glueGraph Γ fun v => (e _ _).symm (.mk (Cs v))) = .mk C

/-- Deligne–Mumford data have such homeomorphisms. -/
theorem exists_isGluingHomeomorph (hM : M.IsDeligneMumford) :
    ∃ e, IsGluingHomeomorph M e := by
  obtain ⟨e, hr, hs, hn, hg, -⟩ := hM
  exact ⟨e, hr, hs, hn, fun g n Γ Cs C hC => hg g n Γ Cs C _ (slot_graphLeg Γ) hC⟩

variable {M e}
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- **Every point is presented.** -/
theorem exists_isPresentedAt (x : M.space g n) :
    ∃ C : StableNodalCurve g n, IsPresentedAt M e x C.nodePairs C.mark := by
  obtain ⟨C, hC⟩ := exists_mk_eq (e g n x)
  exact ⟨C, C, hC.symm, isPresented_self C⟩

/-- **Points with the same presentation are equal.** -/
theorem IsPresentedAt.eq {x y : M.space g n} {P Q : Set (Sym2 X)} {m m' : Fin n → X}
    (hx : IsPresentedAt M e x P m) (hy : IsPresentedAt M e y Q m') (hPQ : P = Q)
    (hm : ∀ j, m j = m' j) : x = y := by
  obtain ⟨C, hC, hCp⟩ := hx
  obtain ⟨D, hD, hDp⟩ := hy
  exact (e g n).injective (by rw [hC, hD, hCp.mk_eq hDp hPQ hm])

/-- A presentation carries over by a biholomorphism. -/
theorem IsPresentedAt.map {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    {x : M.space g n} {P : Set (Sym2 X)} {m : Fin n → X} (hx : IsPresentedAt M e x P m)
    (f : RiemannSurface.Biholomorph X Y) :
    IsPresentedAt M e x (Sym2.map f.toEquiv '' P) (f.toEquiv ∘ m) :=
  let ⟨C, hC, hCp⟩ := hx
  ⟨C, hC, hCp.map f⟩

/-- A point moved between spaces of equal type keeps its presentation. -/
theorem IsPresentedAt.castMap {g' n' : ℕ} (hg : g = g') (hn : n = n') {x : M.space g n}
    {P : Set (Sym2 X)} {m : Fin n → X} (hx : IsPresentedAt M e x P m) :
    IsPresentedAt M e (Cut.Part.castMap M hg hn x) P (m ∘ Fin.cast hn.symm) := by
  subst hg hn
  exact hx

namespace IsGluingHomeomorph

variable (he : IsGluingHomeomorph M e)
include he

/-- Relabelling renumbers the points of a presentation. -/
theorem presentedAt_relabel {x : M.space g n} {P : Set (Sym2 X)} {m : Fin n → X}
    (hx : IsPresentedAt M e x P m) (σ : Equiv.Perm (Fin n)) :
    IsPresentedAt M e (M.relabel σ x) P fun j => m (σ.symm j) := by
  obtain ⟨C, hC, hCp⟩ := hx
  obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_relabel g σ) fun _ => C
  obtain rfl : x = (e g n).symm (.mk C) := by rw [← hC, Homeomorph.symm_apply_apply]
  exact ⟨D, he.relabel g n σ C D hD, by simpa using hCp.glueOne hD⟩

/-- Separating gluing joins the last points of two presentations. -/
theorem presentedAt_glueSep {g₁ n₁ g₂ n₂ : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {x : M.space g₁ (n₁ + 1)} {y : M.space g₂ (n₂ + 1)}
    {PX : Set (Sym2 X)} {PY : Set (Sym2 Y)} {a : Fin (n₁ + 1) → X} {b : Fin (n₂ + 1) → Y}
    (hx : IsPresentedAt M e x PX a) (hy : IsPresentedAt M e y PY b) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) :
    IsPresentedAt M e (M.glueSep h h' (x, y))
      (Sym2.map Sum.inl '' PX ∪ Sym2.map Sum.inr '' PY ∪
        {s(Sum.inl (a (Fin.last n₁)), Sum.inr (b (Fin.last n₂)))})
      fun j => Sum.elim (fun i => Sum.inl (a i.castSucc)) (fun i => Sum.inr (b i.castSucc))
        (finSumFinEquiv.symm (Fin.cast h'.symm j)) := by
  obtain ⟨A, hA, hAp⟩ := hx
  obtain ⟨B, hB, hBp⟩ := hy
  obtain rfl : x = (e _ _).symm (.mk A) := by rw [← hA, Homeomorph.symm_apply_apply]
  obtain rfl : y = (e _ _).symm (.mk B) := by rw [← hB, Homeomorph.symm_apply_apply]
  obtain ⟨D, hD, hDp⟩ := exists_presented_glueSepMap hAp hBp h h'
  let Cs : ∀ v : Bool, StableNodalCurve (cond v g₂ g₁) (cond v n₂ n₁ + 1) := fun v =>
    Bool.rec (motive := fun v => StableNodalCurve (cond v g₂ g₁) (cond v n₂ n₁ + 1)) A B v
  obtain ⟨D', hD'⟩ := exists_isGluing
    (isGluingPattern_sep (fun v => cond v g₂ g₁) (fun v => cond v n₂ n₁) h h') Cs
  refine ⟨D, ?_, hDp⟩
  rw [← hD]
  exact (he.glueSep (fun v => cond v g₂ g₁) (fun v => cond v n₂ n₁) g n h h' Cs D' hD').trans
    (glueSepMap_eq (gs := fun v => cond v g₂ g₁) (ns := fun v => cond v n₂ n₁) h h' hD').symm

/-- Non-separating gluing joins the last two points of a presentation. -/
theorem presentedAt_glueNonsep {g' : ℕ} {x : M.space g' (n + 2)} {P : Set (Sym2 X)}
    {m : Fin (n + 2) → X} (hx : IsPresentedAt M e x P m) (h : g' + 1 = g) :
    IsPresentedAt M e (M.glueNonsep (n := n) h x)
      (P ∪ {s(m (Fin.last n).castSucc, m (Fin.last (n + 1)))})
      fun j => m j.castSucc.castSucc := by
  obtain ⟨C₀, hC, hCp⟩ := hx
  obtain rfl : x = (e _ _).symm (.mk C₀) := by rw [← hC, Homeomorph.symm_apply_apply]
  obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_nonsep h) fun _ => C₀
  exact ⟨D, he.glueNonsep g g' n h C₀ D hD, by simpa using hCp.glueOne hD⟩

/-- Gluing along a graph joins the presentations at its vertices. -/
theorem presentedAt_glueGraph (Γ : StableGraph g n) {X : Fin Γ.numVertices → Type}
    [∀ v, TopologicalSpace (X v)] [∀ v, ChartedSpace ℂ (X v)] [∀ v, RiemannSurface (X v)]
    {x : ∀ v, M.space (Γ.genus v) (Γ.valence v)} {P : ∀ v, Set (Sym2 (X v))}
    {m : ∀ v, Fin (Γ.valence v) → X v} (hx : ∀ v, IsPresentedAt M e (x v) (P v) (m v)) :
    IsPresentedAt M e (M.glueGraph Γ x)
      ((⋃ v, Sym2.map (Sigma.mk v) '' P v) ∪
        Sym2.map (fun p => (⟨p.1, m p.1 p.2⟩ : Σ v, X v)) '' graphJoins Γ)
      fun j => ⟨(graphLeg Γ j).1, m (graphLeg Γ j).1 (graphLeg Γ j).2⟩ := by
  choose Cs hCs hCsp using hx
  obtain rfl : x = fun v => (e _ _).symm (.mk (Cs v)) :=
    funext fun v => by rw [← hCs, Homeomorph.symm_apply_apply]
  obtain ⟨C, hC⟩ := exists_isGluing (isGluingPattern_graph Γ) Cs
  exact ⟨C, he.glueGraph g n Γ Cs C hC, isPresented_glueMany hC hCsp⟩

/-- The vertex map of a full part puts the points of a presentation at the places. -/
theorem presentedAt_vertexMap {Γ : StableGraph g n} {h m : ℕ} {L : StableGraph h m}
    {q : Cut.Part Γ L} (hq : q.IsFull) (v : Fin L.numVertices)
    {x : M.space (Γ.genus (q.vertex v)) (Γ.valence (q.vertex v))} {P : Set (Sym2 X)}
    {a : Fin (Γ.valence (q.vertex v)) → X} (hx : IsPresentedAt M e x P a) :
    IsPresentedAt M e (Cut.Part.vertexMap M hq v x) P
      fun i => a (Cut.Part.slotPerm hq v i) := by
  have hc := he.presentedAt_relabel (hx.castMap (q.genus_vertex v) (hq.valence_eq v))
    (Cut.Part.vertexPerm hq v)
  obtain ⟨C, hC, hCp⟩ := hc
  refine ⟨C, hC, ?_⟩
  convert hCp using 1
  exact funext fun i => congrArg a (Fin.ext rfl)

end IsGluingHomeomorph

end StableMappingClass.Recon
