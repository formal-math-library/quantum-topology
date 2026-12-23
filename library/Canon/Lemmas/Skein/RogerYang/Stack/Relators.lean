/-
The local configurations of the skein relations of arcs and links are carried along by stacking.
-/
import Canon.Lemmas.Skein.RogerYang.Stack.Isotopy
import Canon.Lemmas.Skein.TangleSkeinStack

/-!
# Stacking and the relations of the skein algebra of arcs and links

Each of the four local configurations (crossing, trivial knot, two consecutive ends at a puncture,
small loop around a puncture) is again one after a height change with positive derivative and the
addition of a link in a layer of other heights.  So the span of the four relations is stable under
stacking on either side.

## Main results

* `Skein.RogerYang.IsCrossingTriple.layers`, `IsPunctureTriple.layers`,
  `IsTrivialLoopUnion.layers`, `IsPunctureLoopUnion.layers`.
* `Skein.RogerYang.mapDomain_mul_left_mem_span`, `mapDomain_mul_right_mem_span`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

open TangleStack

attribute [local instance] LinkClass.monoid

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar} {g g' : ℝ → ℝ}

omit [T2Space Sbar] in
/-- A ball around a puncture pushed along a height change with positive derivative is one. -/
theorem IsPunctureBall.push {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}
    (hφ : IsPunctureBall o V v φ) (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t) :
    IsPunctureBall o V v (Prod.map id g ∘ φ) := by
  obtain ⟨hb, ψ, h, hh, hψ, hp, hV⟩ := hφ
  refine ⟨isOrientedBall_push hb hg hd, ψ, g ∘ h, (strictMono_of_deriv_pos hd).comp hh, hψ,
    fun p => ?_, fun p hp' => hV p hp'⟩
  rw [Function.comp_apply, hp p]
  rfl

/-- A crossing triple pushed along a height change, with a link in another layer added, is a
crossing triple. -/
theorem IsCrossingTriple.layers {Tp T0 Ti U Vp V0 Vi : Link V}
    (h : IsCrossingTriple o Tp T0 Ti) (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t)
    (hg' : ContDiff ℝ ∞ g') (hd' : ∀ t, 0 < deriv g' t) (hsep : ∀ s t, g s ≠ g' t)
    (hp : Vp.1 = Prod.map id g '' Tp.1 ∪ Prod.map id g' '' U.1)
    (h0 : V0.1 = Prod.map id g '' T0.1 ∪ Prod.map id g' '' U.1)
    (hi : Vi.1 = Prod.map id g '' Ti.1 ∪ Prod.map id g' '' U.1) :
    IsCrossingTriple o Vp V0 Vi := by
  obtain ⟨φ, hφ, hV, ⟨n, m, c, a, hca, hTp, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := h
  obtain ⟨n', m', c', a', hca', hU⟩ := U.2
  have hinj : Function.Injective g := Height.injective_of_deriv_pos hd
  refine ⟨Prod.map id g ∘ φ, isOrientedBall_push hφ hg hd, hV,
    ⟨n + n', m + m', _, _, (hca.prodMap_id hg hd).append (hca'.prodMap_id hg' hd') ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [bandSystemSet_comp, bandSystemSet_comp]
    exact Height.disjoint_image_of_forall_ne hsep _ _
  · rw [hp, bandSystemSet_append, bandSystemSet_comp, bandSystemSet_comp, hTp, hU]
  · exact hover.imp (isCrossStrip_append_comp _ _) (isArcCrossStrip_append_comp _ _)
  · exact hunder.imp (isCrossStrip_append_comp _ _) (isArcCrossStrip_append_comp _ _)
  · rw [hp, image_comp, Height.union_inter_image hinj hsep, e1, image_comp]
  · rw [h0, image_comp, Height.union_inter_image hinj hsep, e2, image_comp]
  · rw [hi, image_comp, Height.union_inter_image hinj hsep, e3, image_comp]
  · rw [hp, h0, image_comp, Height.union_diff_image hinj hsep, Height.union_diff_image hinj hsep,
      e4]
  · rw [hp, hi, image_comp, Height.union_diff_image hinj hsep, Height.union_diff_image hinj hsep,
      e5]

/-- Two strands at a puncture with their two resolutions, pushed along a height change and with a
link in another layer added, are again such a triple. -/
theorem IsPunctureTriple.layers {Tp Tl Tr U Vp Vl Vr : Link V}
    (h : IsPunctureTriple o v Tp Tl Tr) (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t)
    (hsep : ∀ s t, g s ≠ g' t)
    (hp : Vp.1 = Prod.map id g '' Tp.1 ∪ Prod.map id g' '' U.1)
    (hl : Vl.1 = Prod.map id g '' Tl.1 ∪ Prod.map id g' '' U.1)
    (hr : Vr.1 = Prod.map id g '' Tr.1 ∪ Prod.map id g' '' U.1) :
    IsPunctureTriple o v Vp Vl Vr := by
  obtain ⟨φ, hφ, e1, e2, e3, e4, e5⟩ := h
  have hinj : Function.Injective g := Height.injective_of_deriv_pos hd
  refine ⟨Prod.map id g ∘ φ, hφ.push hg hd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, image_comp, Height.union_inter_image hinj hsep, e1, image_comp]
  · rw [hl, image_comp, Height.union_inter_image hinj hsep, e2, image_comp]
  · rw [hr, image_comp, Height.union_inter_image hinj hsep, e3, image_comp]
  · rw [hp, hl, image_comp, Height.union_diff_image hinj hsep, Height.union_diff_image hinj hsep,
      e4]
  · rw [hp, hr, image_comp, Height.union_diff_image hinj hsep, Height.union_diff_image hinj hsep,
      e5]

/-- The union with a trivial knot, pushed along a height change and with a link in another layer
added, is again a union with a trivial knot. -/
theorem IsTrivialLoopUnion.layers {T T' U W W' : Link V} (h : IsTrivialLoopUnion o T T')
    (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t) (hsep : ∀ s t, g s ≠ g' t)
    (hW : W.1 = Prod.map id g '' T.1 ∪ Prod.map id g' '' U.1)
    (hW' : W'.1 = Prod.map id g '' T'.1 ∪ Prod.map id g' '' U.1) :
    IsTrivialLoopUnion o W W' := by
  obtain ⟨φ, hφ, hV, hdisj, hT'⟩ := h
  have hinj : Function.Injective (Prod.map (id : Sbar → Sbar) g) :=
    Function.injective_id.prodMap (Height.injective_of_deriv_pos hd)
  refine ⟨Prod.map id g ∘ φ, isOrientedBall_push hφ hg hd, hV, ?_, ?_⟩
  · rw [hW, image_comp, disjoint_union_right]
    exact ⟨(disjoint_image_iff hinj).2 hdisj, Height.disjoint_image_of_forall_ne hsep _ _⟩
  · rw [hW', hW, hT', image_union, image_comp, union_right_comm]

/-- The union with a small loop around a puncture, pushed along a height change and with a link in
another layer added, is again such a union. -/
theorem IsPunctureLoopUnion.layers {T T' U W W' : Link V} (h : IsPunctureLoopUnion o v T T')
    (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t) (hsep : ∀ s t, g s ≠ g' t)
    (hW : W.1 = Prod.map id g '' T.1 ∪ Prod.map id g' '' U.1)
    (hW' : W'.1 = Prod.map id g '' T'.1 ∪ Prod.map id g' '' U.1) :
    IsPunctureLoopUnion o v W W' := by
  obtain ⟨φ, hφ, hdisj, hT'⟩ := h
  have hinj : Function.Injective (Prod.map (id : Sbar → Sbar) g) :=
    Function.injective_id.prodMap (Height.injective_of_deriv_pos hd)
  refine ⟨Prod.map id g ∘ φ, hφ.push hg hd, ?_, ?_⟩
  · rw [hW, image_comp, disjoint_union_right]
    exact ⟨(disjoint_image_iff hinj).2 hdisj, Height.disjoint_image_of_forall_ne hsep _ _⟩
  · rw [hW', hW, hT', image_union, image_comp, union_right_comm]

variable (o) (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ)

/-- A map of isotopy classes that sends each of the four local configurations to one of the same
kind sends the span of the relations into itself. -/
theorem mapDomain_mem_span_relators {f : LinkClass V → LinkClass V} {G : Link V → Link V}
    (hf : ∀ L, f (LinkClass.mk L) = LinkClass.mk (G L))
    (hc : ∀ Lp LA LB : Link V,
      IsCrossingTriple o Lp LA LB → IsCrossingTriple o (G Lp) (G LA) (G LB))
    (hp : ∀ (v : V) (Lp Ll Lr : Link V),
      IsPunctureTriple o v.1 Lp Ll Lr → IsPunctureTriple o v.1 (G Lp) (G Ll) (G Lr))
    (ht : ∀ L L' : Link V, IsTrivialLoopUnion o L L' → IsTrivialLoopUnion o (G L) (G L'))
    (hl : ∀ (v : V) (L L' : Link V),
      IsPunctureLoopUnion o v.1 L L' → IsPunctureLoopUnion o v.1 (G L) (G L'))
    {x : LinkClass V →₀ R} (hx : x ∈ Submodule.span R (relators o R s u)) :
    Finsupp.mapDomain f x ∈ Submodule.span R (relators o R s u) := by
  refine RelatorAlgebra.mapDomain_mem_span _ _ (fun ρ hρ => Submodule.subset_span ?_) x hx
  rcases hρ with ((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, Lp, Ll, Lr, h, rfl⟩) | ⟨L, L', h, rfl⟩) |
    ⟨v, L, L', h, rfl⟩
  · refine Or.inl (Or.inl (Or.inl ⟨_, _, _, hc _ _ _ h, ?_⟩))
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, hf]
  · refine Or.inl (Or.inl (Or.inr ⟨v, _, _, _, hp _ _ _ _ h, ?_⟩))
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, hf]
  · refine Or.inl (Or.inr ⟨_, _, ht _ _ h, ?_⟩)
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, hf]
  · refine Or.inr ⟨v, _, _, hl _ _ _ h, ?_⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, hf]

/-- The span of the relations is stable under stacking a link on top. -/
theorem mapDomain_mul_left_mem_span (q : LinkClass V) (x : LinkClass V →₀ R)
    (hx : x ∈ Submodule.span R (relators o R s u)) :
    Finsupp.mapDomain (q * ·) x ∈ Submodule.span R (relators o R s u) := by
  induction q using Quot.ind with | _ U =>
  have hsep : ∀ a b, Height.down a ≠ Height.up b := fun a b => (Height.up_ne_down b a).symm
  exact mapDomain_mem_span_relators o R s u (G := fun L => U.stack L) (fun _ => rfl)
    (fun _ _ _ h => h.layers (U := U) Height.contDiff_down Height.deriv_down_pos
      Height.contDiff_up Height.deriv_up_pos hsep (union_comm _ _) (union_comm _ _)
      (union_comm _ _))
    (fun _ _ _ _ h => h.layers (U := U) Height.contDiff_down Height.deriv_down_pos hsep
      (union_comm _ _) (union_comm _ _) (union_comm _ _))
    (fun _ _ h => h.layers (U := U) Height.contDiff_down Height.deriv_down_pos hsep
      (union_comm _ _) (union_comm _ _))
    (fun _ _ _ h => h.layers (U := U) Height.contDiff_down Height.deriv_down_pos hsep
      (union_comm _ _) (union_comm _ _)) hx

/-- The span of the relations is stable under stacking a link below. -/
theorem mapDomain_mul_right_mem_span (q : LinkClass V) (x : LinkClass V →₀ R)
    (hx : x ∈ Submodule.span R (relators o R s u)) :
    Finsupp.mapDomain (· * q) x ∈ Submodule.span R (relators o R s u) := by
  induction q using Quot.ind with | _ U =>
  exact mapDomain_mem_span_relators o R s u (G := fun L => L.stack U) (fun _ => rfl)
    (fun _ _ _ h => h.layers (U := U) Height.contDiff_up Height.deriv_up_pos
      Height.contDiff_down Height.deriv_down_pos Height.up_ne_down rfl rfl rfl)
    (fun _ _ _ _ h => h.layers (U := U) Height.contDiff_up Height.deriv_up_pos Height.up_ne_down
      rfl rfl rfl)
    (fun _ _ h => h.layers (U := U) Height.contDiff_up Height.deriv_up_pos Height.up_ne_down
      rfl rfl)
    (fun _ _ _ h => h.layers (U := U) Height.contDiff_up Height.deriv_up_pos Height.up_ne_down
      rfl rfl) hx

end Skein.RogerYang
