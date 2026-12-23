/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsTheory.Spherical.SectionMaps
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FramedSlice

/-!
# Modifications of a framed bundle at a point are classes of loops

A bundle with a frame on the formal disc at a point is changed there by regluing it along the
punctured disc.  So a modification at the point is determined by its class in the affine
Grassmannian, and the class of every loop is that of a modification.

## Main results

* `SatakeTheory.HeckeSlices.isPush_of_map_modificationClass`: a modification is the inverse image of
  another one if its class is.
* `SatakeTheory.HeckeSlices.exists_modificationClass_eq`: every loop is the class of a modification.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement SatakeTheory.CoarseFunctor
open BeilinsonDrinfeldGrassmannian (HasGlueCharts)
open scoped MonObj

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Glue

variable {Y Y' U D Dp : Over (Spec (CommRingCat.of k))}

/-- **Maps of torsors glued from an open and a disc**: a map on the open extends if there is a map
on the disc with the same value on a section over the punctured disc. -/
theorem exists_mapOver_of_section {j : U ⟶ Y'} {i : D ⟶ Y'} {u : Dp ⟶ U} {w : Dp ⟶ D}
    (hp : IsPullback u w j i) (hg : HasGlueCharts j i)
    {N : SchemeTorsor (hopfGroup k H) Y'} {N₀ : SchemeTorsor (hopfGroup k H) Y}
    {Q : SchemeTorsor (hopfGroup k H) U} {f : Y' ⟶ Y} {fU : U ⟶ Y} {fD : D ⟶ Y} (hU : j ≫ f = fU)
    (hD : i ≫ f = fD) (a : MapOver j Q N) (a₀ : MapOver fU Q N₀) (b₀ : MapOver fD (N.pullback i) N₀)
    {τ : Dp ⟶ Q.tot} (hτ : τ ≫ Q.proj = u) {τ' : Dp ⟶ (N.pullback i).tot}
    (hτ' : τ' ≫ (N.pullback i).proj = w) (ha : τ' ≫ N.pullbackFst i = τ ≫ a.hom)
    (h : τ ≫ a₀.hom = τ' ≫ b₀.hom) : ∃ m : MapOver f N N₀, a.hom ≫ m.hom = a₀.hom := by
  let eP := MapOver.ofPullback Q u
  let b := MapOver.ofPullback N i
  let eQ := b.lift (eP.comp a) w hp.w.symm
  have hw : u ≫ fU = w ≫ fD := by
    rw [← hU, ← hD, ← Category.assoc, hp.w, Category.assoc]
  have hab : eQ.hom ≫ b.hom = eP.hom ≫ a.hom := MapOver.lift_hom_fst _ _ _ _
  let t : Dp ⟶ (Q.pullback u).tot :=
    (Q.isPullback_pullbackFst u).lift τ (𝟙 _) (by rw [hτ, Category.id_comp])
  have ht : t ≫ eP.hom = τ := IsPullback.lift_fst _ _ _ _
  have ht' : t ≫ (Q.pullback u).proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  have htQ : t ≫ eQ.hom = τ' := by
    refine (N.isPullback_pullbackFst i).hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) hab).trans ?_)
      rw [← Category.assoc, ht, ha]
    · rw [Category.assoc, eQ.isPullback.w, ← Category.assoc, ht', Category.id_comp, hτ']
  have hab₀ := congrArg MapOver.hom (LanglandsTheory.mapOver_ext_of_section
    (m := eP.compOver a₀ hw) (m' := eQ.comp b₀) t ht' (by
      show t ≫ eP.hom ≫ a₀.hom = t ≫ eQ.hom ≫ b₀.hom
      rw [← Category.assoc, ht, ← Category.assoc, htQ, h]))
  obtain ⟨m, hm, -⟩ := hg.exists_mapOver hp eP eQ a b hab.symm hU hD a₀ b₀ hab₀
  exact ⟨m, hm⟩

/-- The frame of a torsor glued along a translate of a frame. -/
theorem frame_of_glued {C : DiscCover Y} {Q : SchemeTorsor (hopfGroup k H) C.off}
    {τ : C.punctured ⟶ Q.tot}
    {c : C.punctured ⟶ hopfGroup k H} (E : C.Glued Q (lift τ c⁻¹ ≫ Q.act)) :
    lift (C.toDisc ≫ E.frame) c ≫ E.torsor.act = τ ≫ E.off.hom := by
  have h : lift (lift τ c⁻¹ ≫ Q.act) c ≫ Q.act = τ := by
    rw [← Q.action.act_mul, inv_mul_cancel, Q.action.act_one_point]
  rw [← E.comp_off, ← act_lift_mapOver, h]

end Glue

section Disc

variable {Y Y' : Over (Spec (CommRingCat.of k))} {A B : CommAlgCat.{u} k}

/-- An equality of classes of torsors with sections over the punctured disc gives a map. -/
theorem exists_mapOver_of_map_onDisc {g : A ⟶ B} {Q : SchemeTorsor (hopfGroup k H) Y}
    {Q' : SchemeTorsor (hopfGroup k H) Y'} {d : discOver k A ⟶ Y} {d' : discOver k B ⟶ Y'}
    {t : puncturedDiscOver k A ⟶ Q.tot} {t' : puncturedDiscOver k B ⟶ Q'.tot}
    (ht : t ≫ Q.proj = puncturedDiscInclusion k A ≫ d)
    (ht' : t' ≫ Q'.proj = puncturedDiscInclusion k B ≫ d')
    (h : (torsorGrassmannian (hopfGroup k H)).map g (onDisc Q d t ht).toClass =
      (onDisc Q' d' t' ht').toClass) :
    ∃ m : MapOver (discOverMap g ≫ d) (Q'.pullback d') Q,
      (onDisc Q' d' t' ht').triv ≫ m.hom = puncturedDiscOverMap g ≫ t := by
  obtain ⟨e, he⟩ := TrivialisedTorsor.toClass_eq_iff.1 h
  let m := ((MapOver.ofIso e.symm).compOver (.ofPullback (Q.pullback d) (discOverMap g))
    (Category.id_comp _)).comp (.ofPullback Q d)
  have he' : e.hom.hom ≫ e.inv.hom = 𝟙 _ := by
    rw [← SchemeTorsor.comp_hom, e.hom_inv_id, SchemeTorsor.id_hom]
  refine ⟨m, ?_⟩
  rw [← he]
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) (Eq.trans ?_
    (Category.id_comp ((Q.pullback d).pullbackFst (discOverMap g) ≫ Q.pullbackFst d)))) ?_)
  · rw [← he', Category.assoc]
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q.pullbackFst d)
      (TrivialisedTorsor.pullback_triv_fst _ _ _ _)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _))))

/-- The class of a torsor on the disc with a section is that of the point which moves the section to
the trivialisation. -/
theorem onDisc_toClass_eq_ofSection [Algebra.FinitePresentation k H]
    {Q : SchemeTorsor (hopfGroup k H) Y} {d : discOver k A ⟶ Y} {t : puncturedDiscOver k A ⟶ Q.tot}
    (ht : t ≫ Q.proj = puncturedDiscInclusion k A ≫ d) (e : discOver k A ⟶ Q.tot)
    (he : e ≫ Q.proj = d) (c : puncturedDiscOver k A ⟶ hopfGroup k H)
    (h : lift (puncturedDiscInclusion k A ≫ e) c ≫ Q.act = t) :
    (onDisc Q d t ht).toClass =
      (TrivialisedTorsor.ofSection (puncturedDiscInclusion k A) c).toClass := by
  have := SatakeTheory.CoarseFunctor.DiscCover.flat_hopfGroup (k := k) (H := H)
  let s : discOver k A ⟶ (Q.pullback d).tot :=
    (Q.isPullback_pullbackFst d).lift e (𝟙 _) (he.trans (Category.id_comp _).symm)
  have hs : s ≫ Q.pullbackFst d = e := IsPullback.lift_fst _ _ _ _
  have hs' : s ≫ (Q.pullback d).proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  refine PointFibre.toClass_eq_ofSection (onDisc Q d t ht) s hs' c ?_
  refine (Q.isPullback_pullbackFst d).hom_ext ?_ ?_
  · refine (act_lift_mapOver (MapOver.ofPullback Q d) _ _).trans
      (Eq.trans ?_ (IsPullback.lift_fst _ _ _ _).symm)
    refine Eq.trans ?_ h
    exact congrArg (fun z => lift z c ≫ Q.act) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hs))
  · refine (act_lift_proj _ _ _).trans (Eq.trans ?_ (IsPullback.lift_snd _ _ _ _).symm)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs').trans (Category.comp_id _))

end Disc

variable {X : Over (Spec (CommRingCat.of k))}

/-- A modification is the inverse image of another one if there is a map on a disc. -/
theorem isPush_of_mapOver_disc [IsSeparated X.hom] {I R A B : Type u} [Fintype I] [CommRing R]
    [Algebra k R] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
    {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {M : Modification A x P} {M' : Modification B x P} {g : A →ₐ[k] B} (hg : g.comp M.map = M'.map)
    {D Dp : Over (Spec (CommRingCat.of k))} {i : D ⟶ X ⊗ (Spec (.of B)).asOver (Spec (.of k))}
    {u : Dp ⟶ graphsComplement (paramTuple x M'.map)} {w : Dp ⟶ D}
    (hp : IsPullback u w (graphsComplementι (paramTuple x M'.map)) i)
    (hc : HasGlueCharts (graphsComplementι (paramTuple x M'.map)) i)
    {fD : D ⟶ X ⊗ (Spec (.of A)).asOver (Spec (.of k))} (hD : i ≫ X ◁ algHomEquivSpec g = fD)
    (b₀ : MapOver fD (M'.source.pullback i) M.source)
    {τ : Dp ⟶ (P.pullback (offToBase x M'.map)).tot}
    (hτ : τ ≫ (P.pullback (offToBase x M'.map)).proj = u) {τ' : Dp ⟶ (M'.source.pullback i).tot}
    (hτ' : τ' ≫ (M'.source.pullback i).proj = w)
    (ha : τ' ≫ M'.source.pullbackFst i = τ ≫ M'.off.hom)
    {v : Dp ⟶ (P.pullback (offToBase x M.map)).tot}
    (hv : τ ≫ P.pullbackFst (offToBase x M'.map) = v ≫ P.pullbackFst (offToBase x M.map))
    (hv' : u ≫ complementMap x hg = v ≫ (P.pullback (offToBase x M.map)).proj)
    (h : v ≫ M.off.hom = τ' ≫ b₀.hom) : Modification.IsPush g M M' := by
  have hv : τ ≫ (offMap x P hg).hom = v := by
    refine (P.isPullback_pullbackFst (offToBase x M.map)).hom_ext ?_ ?_
    · rw [Category.assoc, offMap_hom_fst, hv]
    · rw [Category.assoc, (offMap x P hg).isPullback.w, ← Category.assoc, hτ, hv']
  obtain ⟨m, hm⟩ := exists_mapOver_of_section hp hc rfl hD M'.off
    ((offMap x P hg).compOver M.off (complementMap_ι x hg)) b₀ hτ hτ' ha
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ M.off.hom) hv).trans h))
  exact ⟨hg, m, hm⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)}

omit [IsAlgClosed k] in
/-- In a square with gluing charts, the open may be replaced by an equal one. -/
private theorem isPullback_hasGlueCharts_of_comp {Y U U' D Dp : Over (Spec (CommRingCat.of k))}
    {j : U ⟶ Y} {j' : U' ⟶ Y} (_ : Mono j) (_ : Mono j') {i : D ⟶ Y} {u : Dp ⟶ U} {w : Dp ⟶ D}
    (hp : IsPullback u w j i) (hg : HasGlueCharts j i) {r : U ⟶ U'} (r' : U' ⟶ U)
    (h : r ≫ j' = j) (h' : r' ≫ j = j') :
    IsPullback (u ≫ r) w j' i ∧ HasGlueCharts j' i := by
  have : IsIso r := ⟨r', (cancel_mono j).1 (by simp [h, h']), (cancel_mono j').1 (by simp [h, h'])⟩
  have : IsOpenImmersion (𝟙 Y : Y ⟶ Y).left := by
    rw [Over.id_left]
    infer_instance
  exact ⟨hp.of_iso (Iso.refl _) (asIso r) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
    (by simp [h]) (by simp), hg.of_isPullback (c₀ := 𝟙 _) (pU := inv r) (pD := 𝟙 _)
      (IsPullback.of_horiz_isIso ⟨by simp [← h]⟩) (IsPullback.of_horiz_isIso ⟨by simp⟩)⟩

/-- The punctured disc is the part of the disc off the graph, and there are gluing charts. -/
theorem isPullback_puncturedOff (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
    {A : CommAlgCat.{u} k} {q : specOver A ⟶ X} (hq : ⊤ ≤ q.left ⁻¹ᵁ V) :
    IsPullback (puncturedOff hV hs hq) (puncturedDiscInclusion k A)
      (graphsComplementι (oneTuple q)) (seriesDisc hV hs hq) ∧
    HasGlueCharts (graphsComplementι (oneTuple q)) (seriesDisc hV hs hq) :=
  isPullback_hasGlueCharts_of_comp ⟨fun _ _ => graphsComplement.hom_ext⟩
    ⟨fun _ _ => graphsComplement.hom_ext⟩ (pointCover (R := A) hq hV hs).isPullback
    (pointCover (R := A) hq hV hs).hasGlueCharts
    (graphsComplementUnlabel (oneLabel q) (fun p =>
      ⟨⟨⟩, Subtype.ext (Finset.mem_singleton.1 p.2).symm⟩) (PointFibre.pointTuple (onePoint q)))
    (graphsComplementRelabel_ι (oneLabel q) _) (graphsComplementUnlabel_ι _ _ _)

variable {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s} {R : CommAlgCat.{u} k}
  {x : specOver R ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)} (σ : DiscFrame hV hs hx P)
  {A B : CommAlgCat.{u} k}

/-- **Modifications are determined by their classes.** -/
theorem isPush_of_map_modificationClass {M : Modification A (oneTuple x) P}
    {M' : Modification B (oneTuple x) P} (g : A ⟶ B) (hg : g.hom.comp M.map = M'.map)
    (h : (torsorGrassmannian (hopfGroup k H)).map g (modificationClass σ M) =
      modificationClass σ M') : Modification.IsPush g.hom M M' := by
  obtain ⟨b₀, hb₀⟩ := exists_mapOver_of_map_onDisc _ _ h
  exact isPush_of_mapOver_disc hg
    (isPullback_puncturedOff hV hs (le_preimage_paramTuple hx M'.map)).1
    (isPullback_puncturedOff hV hs (le_preimage_paramTuple hx M'.map)).2
    (seriesDisc_source (hx := hx) hg).symm b₀ (offFrame_proj σ M')
    (TrivialisedTorsor.triv_proj (onDisc M'.source
      (seriesDisc hV hs (le_preimage_paramTuple hx M'.map)) (sourceFrame σ M')
      (sourceFrame_proj σ M'))) (IsPullback.lift_fst _ _ _ _)
    (v := puncturedDiscOverMap g ≫ offFrame σ M)
    (by
      rw [offFrame_fst, Category.assoc, offFrame_fst]
      exact discFrame_comp σ hg)
    (by
      rw [Category.assoc, offFrame_proj]
      exact paramOff_complementMap hg)
    ((Category.assoc _ _ _).trans hb₀.symm)

variable [Algebra.FinitePresentation k H]

/-- **Every loop is the class of a modification.** -/
theorem exists_modificationClass_eq (f : (R : Type u) →ₐ[k] A) (g : LoopGroup k H A) :
    ∃ M : Modification A (oneTuple x) P, M.map = f ∧
      modificationClass σ M = loopTorsorClass k H A g := by
  let Q := P.pullback (offToBase (oneTuple x) f)
  let M₀ : Modification A (oneTuple x) P :=
    { map := f
      source := P.pullback (X ◁ algHomEquivSpec f)
      off := (MapOver.ofPullback P _).lift (.ofPullback P _) _ rfl }
  let C : DiscCover (X ⊗ specOver A) :=
    { off := graphsComplement (paramTuple (oneTuple x) f)
      disc := discOver k A
      punctured := puncturedDiscOver k A
      offι := graphsComplementι (paramTuple (oneTuple x) f)
      discι := seriesDisc hV hs (le_preimage_paramTuple hx f)
      toOff := paramOff hV hs hx f
      toDisc := puncturedDiscInclusion k A
      isPullback := (isPullback_puncturedOff hV hs (le_preimage_paramTuple hx f)).1
      hasGlueCharts := (isPullback_puncturedOff hV hs (le_preimage_paramTuple hx f)).2 }
  have : CompactSpace (X ⊗ specOver A).left :=
    inferInstanceAs (CompactSpace (X ⊗ testScheme A).left)
  obtain ⟨E⟩ := C.nonempty_glued (P := Q)
    (τ := lift (offFrame σ M₀) (loopSection k H A g⁻¹)⁻¹ ≫ Q.act)
    ((Q.act_lift_proj _ _).trans (offFrame_proj σ M₀))
  exact ⟨⟨f, E.torsor, E.off⟩, rfl, onDisc_toClass_eq_ofSection _ E.frame E.frame_proj _
    (frame_of_glued E)⟩

end SatakeTheory.HeckeSlices
