import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ModificationClass

/-!
# Bundles glued along a thickening

A modification of a bundle `P` with a frame on the disc gives a frame on the punctured disc of the
bundle before the modification.  If this bundle and the frame extend along a map of algebras, then
so does `P`, by gluing.

## Main results

* `SatakeTheory.HeckeSlices.exists_mapOver_of_frame`: maps of torsors from an open and a disc.
* `SatakeTheory.HeckeSlices.exists_target_extension`: the bundle after the modification extends.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement SatakeTheory.CoarseFunctor
open BeilinsonDrinfeldGrassmannian (HasGlueCharts)

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Glue

variable [Algebra.FinitePresentation k H] {Y Y' U D Dp : Over (Spec (CommRingCat.of k))}
  {j : U ⟶ Y'} {i : D ⟶ Y'} {u : Dp ⟶ U} {w : Dp ⟶ D} (hp : IsPullback u w j i)
  (hg : HasGlueCharts j i) {Q : SchemeTorsor (hopfGroup k H) U} {τ : Dp ⟶ Q.tot}
  (hτ : τ ≫ Q.proj = u)

include hp hg hτ

/-- A torsor on an open with a frame on the punctured disc extends, with a frame on the disc. -/
theorem exists_extension_of_frame [CompactSpace Y'.left] :
    ∃ (N : SchemeTorsor (hopfGroup k H) Y') (a : MapOver j Q N) (σ : D ⟶ N.tot),
      σ ≫ N.proj = i ∧ τ ≫ a.hom = w ≫ σ := by
  obtain ⟨E⟩ := DiscCover.nonempty_glued (C := ⟨U, D, Dp, j, i, u, w, hp, hg⟩) hτ
  exact ⟨E.torsor, E.off, E.frame, E.frame_proj, E.comp_off⟩

/-- **A map of torsors on an open extends** if it takes a frame on the disc to such a frame. -/
theorem exists_mapOver_of_frame {N : SchemeTorsor (hopfGroup k H) Y'}
    {N₀ : SchemeTorsor (hopfGroup k H) Y} {f : Y' ⟶ Y} (a : MapOver j Q N)
    (a₀ : MapOver (j ≫ f) Q N₀) {σ : D ⟶ N.tot} (hσ : σ ≫ N.proj = i) {σ₀ : D ⟶ N₀.tot}
    (hσ₀ : σ₀ ≫ N₀.proj = i ≫ f) (ha : τ ≫ a.hom = w ≫ σ) (h : τ ≫ a₀.hom = w ≫ σ₀) :
    ∃ m : MapOver f N N₀, a.hom ≫ m.hom = a₀.hom ∧ σ ≫ m.hom = σ₀ := by
  have := DiscCover.flat_hopfGroup (k := k) (H := H)
  let G := hopfGroup k H
  let eP := ofPoint _ τ hτ
  let eQ := ofPoint (trivial G D) (w ≫ unitSection G D) (comp_unitSection_proj _)
  have hb {Z : Over (Spec (.of k))} {Q : SchemeTorsor G Z} {g : D ⟶ Z} (s : D ⟶ Q.tot)
      (hs : s ≫ Q.proj = g) : unitSection G Dp ≫ eQ.hom ≫ (ofPoint Q s hs).hom = w ≫ s := by
    rw [← Category.assoc, unitSection_ofPoint, Category.assoc, unitSection_ofPoint]
  obtain ⟨n, hn, hn'⟩ := hg.exists_mapOver hp eP eQ a (ofPoint _ σ hσ)
    (hom_eq_of_unitSection (eP.comp a).act_hom (eQ.comp (ofPoint _ σ hσ)).act_hom (by
      rw [hb, ← Category.assoc, unitSection_ofPoint, ha])) rfl rfl a₀ (ofPoint _ σ₀ hσ₀)
    (hom_eq_of_unitSection (eP.comp a₀).act_hom (eQ.comp (ofPoint _ σ₀ hσ₀)).act_hom (by
      rw [hb, ← Category.assoc, unitSection_ofPoint, h]))
  refine ⟨n, hn, ?_⟩
  have h := congrArg (unitSection G D ≫ ·) hn'
  rwa [← Category.assoc, unitSection_ofPoint, unitSection_ofPoint] at h

end Glue

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}

variable (hV hs) in
/-- The punctured discs off the graphs are natural. -/
theorem puncturedOff_comp {A B : CommAlgCat.{u} k} {q : specOver A ⟶ X} (hq : ⊤ ≤ q.left ⁻¹ᵁ V)
    {q' : specOver B ⟶ X} (hq' : ⊤ ≤ q'.left ⁻¹ᵁ V) (f : A ⟶ B)
    (h : algHomEquivSpec f.hom ≫ q = q') :
    puncturedDiscOverMap f ≫ puncturedOff hV hs hq = puncturedOff hV hs hq' ≫
      graphsComplementMap (algHomEquivSpec f.hom) (oneTuple q) (oneTuple q') fun _ => h.symm := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, Category.assoc, graphsComplementMap_ι, puncturedOff_ι, ← Category.assoc,
    ← Category.assoc, puncturedOff_ι, Category.assoc, Category.assoc]
  exact (inclusion_comp f (seriesDisc_comp hV hs hq hq' f h)).symm

variable {R S S₀ : CommAlgCat.{u} k} {x : specOver R ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)} (σ : DiscFrame hV hs hx P)
  (M : Modification S₀ (oneTuple x) P)

/-- The restriction of a bundle off the graph maps to its inverse image. -/
def offTarget : MapOver (graphsComplementι (paramTuple (oneTuple x) M.map))
    (P.pullback (offToBase (oneTuple x) M.map)) (P.pullback (X ◁ algHomEquivSpec M.map)) :=
  (MapOver.ofPullback P _).lift (.ofPullback P _) _ rfl

/-- The inverse image of a frame. -/
def targetFrame : DiscFrame hV hs (le_preimage_paramTuple hx M.map)
    (P.pullback (X ◁ algHomEquivSpec M.map)) where
  hom := (P.isPullback_pullbackFst _).lift (discOverMap (CommAlgCat.ofHom M.map) ≫ σ.hom)
    (seriesDisc hV hs (le_preimage_paramTuple hx M.map)) (by
      rw [Category.assoc, σ.hom_proj]
      exact (seriesDisc_comp hV hs hx _ (CommAlgCat.ofHom M.map) rfl).symm)
  hom_proj := IsPullback.lift_snd _ _ _ _

theorem targetFrame_fst : (targetFrame σ M).hom ≫ P.pullbackFst (X ◁ algHomEquivSpec M.map) =
    discOverMap (CommAlgCat.ofHom M.map) ≫ σ.hom :=
  IsPullback.lift_fst _ _ _ _

theorem offFrame_offTarget : offFrame σ M ≫ (offTarget M).hom =
    puncturedDiscInclusion k S₀ ≫ (targetFrame σ M).hom := by
  refine (P.isPullback_pullbackFst (X ◁ algHomEquivSpec M.map)).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, targetFrame_fst, ← offFrame_fst]
    exact congrArg (_ ≫ ·) (MapOver.lift_hom_fst _ _ _ _)
  · rw [Category.assoc, Category.assoc, (offTarget M).isPullback.w, (targetFrame σ M).hom_proj,
      ← Category.assoc, offFrame_proj, paramOff_ι]

variable {f : S ⟶ S₀} {q : specOver S ⟶ X} {hq : ⊤ ≤ q.left ⁻¹ᵁ V}
  (hpos : algHomEquivSpec f.hom ≫ q = paramTuple (oneTuple x) M.map ⟨⟩)
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ specOver S)}
  (e : MapOver (X ◁ algHomEquivSpec f.hom) M.source E)
  {t : puncturedDiscOver k S ⟶ (E.pullback (graphsComplementι (oneTuple q))).tot}
  (ht : t ≫ (E.pullback (graphsComplementι (oneTuple q))).proj = puncturedOff hV hs hq)
  (h : sourceFrame σ M ≫ e.hom = puncturedDiscOverMap f ≫ t ≫ E.pullbackFst _)

include ht h

/-- The frames off the graphs correspond. -/
theorem offFrame_comp
    {m : MapOver (graphsComplementMap (algHomEquivSpec f.hom) (oneTuple q)
        (paramTuple (oneTuple x) M.map) fun _ => hpos.symm)
      (P.pullback (offToBase (oneTuple x) M.map)) (E.pullback (graphsComplementι (oneTuple q)))}
    (hm : m.hom ≫ E.pullbackFst (graphsComplementι (oneTuple q)) = M.off.hom ≫ e.hom) :
    offFrame σ M ≫ m.hom = puncturedDiscOverMap f ≫ t := by
  refine (E.isPullback_pullbackFst _).hom_ext ?_ ?_
  · rw [Category.assoc, hm, Category.assoc, ← h, sourceFrame, Category.assoc]
  · rw [Category.assoc, m.isPullback.w, ← Category.assoc, offFrame_proj, Category.assoc, ht]
    exact (puncturedOff_comp hV hs hq (le_preimage_paramTuple hx M.map) f hpos).symm

variable [Algebra.FinitePresentation k H]

/-- **The bundle after a modification extends** along a map of algebras with the one before it, if
the frame on the punctured disc does. -/
theorem exists_target_extension :
    ∃ (N : SchemeTorsor (hopfGroup k H) (X ⊗ specOver S))
      (a : MapOver (graphsComplementι (oneTuple q)) (E.pullback (graphsComplementι (oneTuple q))) N)
      (τ : DiscFrame hV hs hq N)
      (m : MapOver (graphsComplementMap (algHomEquivSpec f.hom) (oneTuple q)
        (paramTuple (oneTuple x) M.map) fun _ => hpos.symm)
        (P.pullback (offToBase (oneTuple x) M.map)) (E.pullback (graphsComplementι (oneTuple q))))
      (n : MapOver (X ◁ algHomEquivSpec f.hom) (P.pullback (X ◁ algHomEquivSpec M.map)) N),
      t ≫ a.hom = puncturedDiscInclusion k S ≫ τ.hom ∧
      m.hom ≫ E.pullbackFst (graphsComplementι (oneTuple q)) = M.off.hom ≫ e.hom ∧
      (offTarget M).hom ≫ n.hom = m.hom ≫ a.hom ∧
      (targetFrame σ M).hom ≫ n.hom = discOverMap f ≫ τ.hom := by
  have : CompactSpace (X ⊗ specOver S).left :=
    inferInstanceAs (CompactSpace (X ⊗ testScheme S).left)
  have h1 := isPullback_puncturedOff hV hs hq
  have h2 := isPullback_puncturedOff hV hs (le_preimage_paramTuple hx M.map)
  obtain ⟨N, a, τ, hτ, ha⟩ := exists_extension_of_frame h1.1 h1.2 ht
  obtain ⟨m, hm⟩ : ∃ m : MapOver (graphsComplementMap (algHomEquivSpec f.hom) (oneTuple q)
      (paramTuple (oneTuple x) M.map) fun _ => hpos.symm)
      (P.pullback (offToBase (oneTuple x) M.map)) (E.pullback (graphsComplementι (oneTuple q))),
      m.hom ≫ E.pullbackFst (graphsComplementι (oneTuple q)) = M.off.hom ≫ e.hom :=
    ⟨_, MapOver.lift_hom_fst (.ofPullback E _) (M.off.compOver e rfl) _
      (graphsComplementMap_ι _ _ _ _)⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : MapOver (graphsComplementι (paramTuple (oneTuple x) M.map) ≫
      X ◁ algHomEquivSpec f.hom) (P.pullback (offToBase (oneTuple x) M.map)) N,
      a₀.hom = m.hom ≫ a.hom := ⟨m.compOver a (graphsComplementMap_ι _ _ _ _), rfl⟩
  have h3 : (discOverMap f ≫ τ) ≫ N.proj =
      seriesDisc hV hs (le_preimage_paramTuple hx M.map) ≫ X ◁ algHomEquivSpec f.hom := by
    rw [Category.assoc, hτ, seriesDisc_comp hV hs hq (le_preimage_paramTuple hx M.map) f hpos]
  have h4 : offFrame σ M ≫ a₀.hom = puncturedDiscInclusion k S₀ ≫ discOverMap f ≫ τ := by
    rw [ha₀, inclusion_comp f rfl, ← ha, ← Category.assoc, ← Category.assoc,
      ← offFrame_comp σ M hpos e ht h hm]
  obtain ⟨n, hn, hn'⟩ := exists_mapOver_of_frame h2.1 h2.2 (offFrame_proj σ M) (offTarget M) a₀
    (targetFrame σ M).hom_proj h3 (offFrame_offTarget σ M) h4
  exact ⟨N, a, ⟨τ, hτ⟩, m, n, ha, hm, hn.trans ha₀, hn'⟩

end SatakeTheory.HeckeSlices

end
