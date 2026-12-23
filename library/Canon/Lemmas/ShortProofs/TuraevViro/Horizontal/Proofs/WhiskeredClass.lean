/-
Whiskerings and cylinders for the triangulated whiskering.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassCalculus
import Canon.Lemmas.Bordism.TwoHGlue
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.FullEnds
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.WhiskeredSurface

/-!
# The inputs of a triangulated whiskering

A cobordism with corners has a whiskering in every presentation of its two surfaces as gluings,
and its class is the horizontal composite with the class of the cylinder.  When two triangulations
of the glued surface `A` agree on the circles without a common chord and the part `T` is full in
the second, there is a cylinder between them that has no simplex on vertices of `T` other than
those of `T`, so that it makes a union with every cobordism out of `T`.

## Main results

* `exists_whiskering`: the whiskering and its class.
* `exists_cylinder_full`: the cylinder.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB TuraevViro

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N P : ClosedOrientedManifold 1} {reversed : Bool} {ι ι' : Type}
  {p : ι → N.carrier} {p' : ι' → P.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {l : BordismB N P}
  {A B : BordismB (ClosedOrientedManifold.empty 1) P}
  {a₁ : S.carrier → A.carrier} {a₂ : l.carrier → A.carrier}
  {b₁ : S'.carrier → B.carrier} {b₂ : l.carrier → B.carrier}

/-- **The whiskering**: its class is the horizontal composite with the class of the cylinder. -/
theorem exists_whiskering (hA : BordismB.IsGluing S l A a₁ a₂)
    (hB : BordismB.IsGluing S' l B b₁ b₂) (W : BordismB.TwoBordism S S') :
    ∃ (X : BordismB.TwoBordism A B) (j : W.carrier → X.carrier)
      (j' : (TwoBordism.cylinder l).carrier → X.carrier),
      TwoBordism.IsHorizontalGluing W (TwoBordism.cylinder l) X a₁ a₂ b₁ b₂ j j' ∧
        TwoBordism.Class.mk X =
          TwoBordism.Class.hcomp hA hB (TwoBordism.Class.mk W) (TwoBordism.Class.id l) := by
  obtain ⟨X, j, j', h⟩ :=
    TwoBordism.exists_isHorizontalGluing hA hB W (TwoBordism.cylinder l)
  exact ⟨X, j, j', h,
    TwoBordism.Class.IsHComp.eq_hcomp ⟨W, _, X, j, j', rfl, rfl, rfl, h⟩ hA hB⟩

/-- **A cylinder that meets the part only in its simplices.** -/
theorem exists_cylinder_full (hA : BordismB.IsGluing S l A a₁ a₂)
    {T : SurfaceTriangulation reversed S p} {U₀ U : SurfaceTriangulation reversed A p'}
    (hagree : U₀.AgreeOnCircles U) (hno : U₀.HaveNoCommonChord U)
    {e : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices} (he : StrictMono e)
    (heU : ∀ s ∈ T.triangulation.faces, s.image e ∈ U.triangulation.faces)
    (hep : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map e x : Fin U.triangulation.numVertices → ℝ) ∈
        U.triangulation.complex.stdRealization),
      U.triangulation.toHomeomorph ⟨_, hy⟩ = a₁ (T.triangulation.toHomeomorph ⟨_, hx⟩))
    (hTU : ∀ u : Finset (Fin T.triangulation.numVertices),
      u.image e ∈ U.triangulation.faces → u ∈ T.triangulation.faces) :
    ∃ Z : CobordismTriangulation (TwoBordism.cylinder A) U₀ U,
      ∀ u : Finset (Fin T.triangulation.numVertices),
        u.image (Z.relative.target ∘ e) ∈ Z.triangulation.faces → u ∈ T.triangulation.faces := by
  obtain ⟨Z₀⟩ := nonempty_cobordismTriangulation (TwoBordism.cylinder A) hagree hno
  obtain ⟨Z, hZ⟩ := exists_isEndFull Z₀
  refine ⟨Z, fun u hu => ?_⟩
  rcases hZ _ hu fun v hv => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hv
    exact Or.inr ⟨e z, rfl⟩ with ⟨a, ha, hae⟩ | ⟨a, ha, hae⟩
  · -- a vertex of `T` is on no circle of `A`
    exfalso
    obtain ⟨z, hz⟩ := Finset.image_nonempty.1 (Z.triangulation.nonempty_of_mem _ hu)
    obtain ⟨y, hy, hyz⟩ := Finset.mem_image.1 (hae.ge (Finset.mem_image_of_mem _ hz))
    obtain ⟨x, hxc⟩ := exists_carrier_eq (Finset.singleton_nonempty z)
    obtain ⟨x₀, hx₀c⟩ := exists_carrier_eq (Finset.singleton_nonempty y)
    have hx : (x : Fin T.triangulation.numVertices → ℝ) ∈
        T.triangulation.complex.stdRealization :=
      (mem_stdRealization_iff _ _).2 (hxc ▸ T.triangulation.singleton_mem z)
    have hx₀ : (x₀ : Fin U₀.triangulation.numVertices → ℝ) ∈
        U₀.triangulation.complex.stdRealization :=
      (mem_stdRealization_iff _ _).2 (hx₀c ▸ U₀.triangulation.singleton_mem y)
    have hxe := map_mem_stdRealization (K := T.triangulation.complex)
      (L := U.triangulation.complex) he.injective heU hx
    have hmap : stdSimplex.map Z.relative.source x₀ =
        stdSimplex.map Z.relative.target (stdSimplex.map e x) := by
      refine eq_of_carrier_eq_singleton (v := Z.relative.source y) ?_ ?_
      · rw [carrier_map Z.relative.source_strictMono.injective, hx₀c, Finset.image_singleton]
      · rw [stdSimplex.map_comp_apply,
          carrier_map (Z.relative.target_strictMono.injective.comp he.injective), hxc,
          Finset.image_singleton, hyz]
    have hs := Z.source_point x₀ hx₀
      (map_mem_stdRealization (K := U₀.triangulation.complex)
        Z.relative.source_strictMono.injective
        (fun s hs => Z.relative.image_source_mem s hs) hx₀)
    have ht := Z.target_point (stdSimplex.map e x) hxe
      (map_mem_stdRealization (K := U.triangulation.complex)
        Z.relative.target_strictMono.injective
        (fun s hs => Z.relative.image_target_mem s hs) hxe)
    have heq := (hs.symm.trans (congrArg Z.triangulation.toHomeomorph (Subtype.ext
      (congrArg (fun w : stdSimplex ℝ (Fin Z.triangulation.numVertices) => w.1) hmap)))).trans ht
    rw [zero_eq_halfLineMk] at heq
    obtain ⟨w, -, hw⟩ := (mk_sourceCollar_eq_mk_targetCollar_iff _ _ _).1 heq
    obtain ⟨εa, hεa, houta⟩ := hA.2.2.2.2.2.2.2
    have h0 : ((halfLineMk 0, w) : EuclideanHalfSpace 1 × P.carrier).1.1 0 = 0 :=
      halfLineCoord_mk_of_nonneg le_rfl
    have hw' := (hep x hx hxe).symm.trans (hw.trans (houta _ (h0.trans_lt hεa)).symm)
    obtain ⟨y', -, hy'⟩ := (hA.eq_iff _ _).1 hw'
    exact Set.disjoint_left.1 l.disjoint_range ⟨(halfLineMk 0, y'), rfl⟩
      ⟨(halfLineMk 0, w), hy'⟩
  · refine hTU u ?_
    rw [← Finset.image_image] at hae
    rwa [← Finset.image_injective Z.relative.target_strictMono.injective hae]

end ShortProofs.TuraevViroExtended
