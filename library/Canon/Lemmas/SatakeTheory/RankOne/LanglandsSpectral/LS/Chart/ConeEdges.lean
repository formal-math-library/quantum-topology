import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.EdgeFamilies

/-!
# Edges of families of cones along which descent holds

For a family of cones over cospans along whose members a left fibration is local, the points over
the family are the compatible pairs of points over the legs. So connected fibres at the left leg
give injectivity on components at the edge from the point to the right corner, and injectivity
there gives connected fibres at the legs when the corners are equivalent over the base.

## Main results

* `LanglandsSpectral.edgeInjective_starRight_of_edgeConnected`,
  `LanglandsSpectral.edgeInjective_starLeft_of_edgeConnected`
* `LanglandsSpectral.edgeConnected_of_edgeInjective`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat DerivedGeometry SatakeTheory.RankOne.DerivedGeometry HomotopicalAlgebra
  SSet.modelCategoryQuillen
open SSet (leftFibrations leftLeg rightLeg)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] {L : Type (u + 1)} [Category.{u + 1} L]
  {W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- The cospan is thin, and so is its cone. -/
theorem isThin_withInitial_walkingCospan : Quiver.IsThin (WithInitial WalkingCospan) :=
  have := isThin_squareOverShape
  fun _ _ => ⟨fun _ _ => WithTerminal.incl.map_injective (Subsingleton.elim _ _)⟩

/-- An arrow of the cospan between objects of a set, as an edge of that part. -/
def legEdgeMap {P : Set WalkingCospan} {i j : WalkingCospan} (e : i ⟶ j) (hi : i ∈ P)
    (hj : j ∈ P) : nerve (AsSmall.{u + 1} (Fin 2)) ⟶ (objectSubcomplex.{u + 1} P : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (smallMap.{u + 1} (ComposableArrows.mk₁ e))
    fun _ _ hy => by
      obtain ⟨y, rfl⟩ := hy
      refine (mem_objectSubcomplex_iff _).2 fun l => ?_
      show (ComposableArrows.mk₁ e).obj _ ∈ P
      generalize (AsSmall.down.obj ((y : ComposableArrows _ _).obj l) : Fin 2) = m
      fin_cases m
      · exact hi
      · exact hj

/-- The edge of a part lies over its map of shapes. -/
@[reassoc]
theorem legEdgeMap_ι {P : Set WalkingCospan} {i j : WalkingCospan} (e : i ⟶ j) (hi : i ∈ P)
    (hj : j ∈ P) : legEdgeMap.{u} e hi hj ≫ (objectSubcomplex.{u + 1} P).ι =
      smallMap.{u + 1} (ComposableArrows.mk₁ e) :=
  SSet.Subcomplex.lift_ι _ _

/-- An edge of a family of cones, as a restriction of the family. -/
theorem smallMap_comp_shapeIncl_resolvedFamily {i j : WalkingCospan} (e : i ⟶ j)
    (F : L ⥤ (WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k)) :
    (smallMap.{u + 1} (ComposableArrows.mk₁ e) ▷ nerve L) ≫
        (nerveMap (shapeIncl.{u} WalkingCospan) ▷ nerve L) ≫ resolvedFamily F =
      resolvedFamily (edgeOf F (WithInitial.incl.map e)) := by
  have h : ComposableArrows.mk₁ e ⋙ WithInitial.incl =
      ComposableArrows.mk₁ (WithInitial.incl.map e) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [edgeOf, ← h, ← comp_whiskerRight_assoc]
  exact whiskerRight_resolvedFamily (ComposableArrows.mk₁ e ⋙ WithInitial.incl) F

variable (hW : leftFibrations W.hom) (F : L ⥤ (WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k))
  (hloc : ∀ l, SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} WalkingCospan)) rfl :
    Over.mk (nerveMap (shapeIncl.{u} WalkingCospan) ≫ resolvedDiagram (F.obj l)) ⟶
      Over.mk (resolvedDiagram (F.obj l))) W)

/-- The points over a family of cospans, from a family of cones. -/
abbrev cospanFamily (F : L ⥤ (WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k)) :
    nerve (AsSmall.{u + 1} WalkingCospan) ⊗ nerve L ⟶ animatedAlgebras k :=
  (nerveMap (shapeIncl.{u} WalkingCospan) ▷ nerve L) ≫ resolvedFamily F

include hW hloc

/-- Injectivity at the edge from the point to a corner is injectivity of restriction to a part
of the cospan that this corner generates. -/
theorem edgeInjective_starEdge_iff {S : (nerve (AsSmall.{u + 1} WalkingCospan)).Subcomplex}
    {i : WalkingCospan} {v : (S : SSet.{u + 1}) _⦋0⦌}
    (hv : v.1 = ComposableArrows.mk₀ (AsSmall.up.obj i))
    (ha : SSet.leftAnodyne (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ (S : SSet.{u + 1}))) :
    EdgeInjective W (edgeOf F (WithInitial.starInitial.to (WithInitial.of i))) ↔
      InjectiveAlong W (S.ι ▷ nerve L) (cospanFamily F) := by
  have := isThin_withInitial_walkingCospan
  let r : WithInitial WalkingCospan := WithInitial.of i
  let cr : (Δ[0] : SSet.{u + 1}) ⟶ (S : SSet.{u + 1}) := SSet.const v
  have hcr : cr ≫ S.ι ≫ nerveMap (shapeIncl.{u} WalkingCospan) = shapeVertex r := by
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
    refine congrArg SSet.const ?_
    change (nerveMap (shapeIncl.{u} WalkingCospan)).app _ v.1 = _
    rw [hv]
    exact smallMap_mk₀ _ _
  have hwI := isWeakEquivalence_precomp_shapeIncl hW F (rfl : _ = cospanFamily F) hloc
  have : Mono cr := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have hwR : HigherCat.IsWeakEquivalence (mapOver.precomp (cr ▷ nerve L)
      (rfl : (cr ▷ nerve L) ≫ (S.ι ▷ nerve L) ≫ cospanFamily F = _) W.hom) :=
    isWeakEquivalence_precomp_whiskerRight hW cr _ rfl fun _ =>
      SSet.isLocalAlong_of_leftAnodyne _ ha hW
  let G : Fin 2 ⥤ WithInitial WalkingCospan :=
    ComposableArrows.mk₁ (WithInitial.starInitial.to r)
  have hG : (smallMap.{u + 1} G ▷ nerve L) ≫ resolvedFamily F =
      resolvedFamily (edgeOf F (WithInitial.starInitial.to r)) :=
    whiskerRight_resolvedFamily G F
  have h₁ : InjectiveAlong W (shapeVertex r ▷ nerve L) (resolvedFamily F) ↔
      EdgeInjective W (edgeOf F (WithInitial.starInitial.to r)) :=
    injectiveAlong_iff_of_commSq (g' := 𝟙 ((Δ[0] : SSet.{u + 1}) ⊗ nerve L))
      (by rw [Category.id_comp, ← comp_whiskerRight, shapeVertex_smallMap]; rfl) hG
      (isWeakEquivalence_precomp_smallMap hW G (z := 0) (fun j => ⟨homOfLE (Fin.zero_le j)⟩)
        (fun j => ⟨WithInitial.starInitial.to j⟩) _ hG)
      (mapOver.isWeakEquivalence_precomp_iso (Iso.refl _) rfl _)
  have hcomp : shapeVertex r ▷ nerve L = ((cr ▷ nerve L) ≫ (S.ι ▷ nerve L)) ≫
      (nerveMap (shapeIncl.{u} WalkingCospan) ▷ nerve L) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, Category.assoc, hcr]
  rw [← h₁, hcomp]
  refine ⟨fun h => (h.of_comp_surjective hwI.bijective_mapπ₀.2).of_comp, fun h => ?_⟩
  exact (injectiveAlong_of_isWeakEquivalence hwI).comp
    (h.comp (injectiveAlong_of_isWeakEquivalence hwR))

/-- Connected fibres at one leg give injectivity at the edge from the point to the other corner. -/
theorem edgeInjective_of_edgeConnected_leg {P R : Set WalkingCospan}
    (hPR : objectSubcomplex.{u + 1} P ⊔ objectSubcomplex R = ⊤) {i j : WalkingCospan} (e : j ⟶ i)
    (hj : j ∈ P) (hiP : i ∈ P) (hiR : i ∈ R) (hjP : ∀ l ∈ P, Nonempty (j ⟶ l))
    (hiI : ∀ l ∈ P ∩ R, Nonempty (i ⟶ l)) {c : WalkingCospan} (hc : c ∈ R)
    (hcR : ∀ l ∈ R, Nonempty (c ⟶ l)) (h : EdgeConnected W (edgeOf F (WithInitial.incl.map e))) :
    EdgeInjective W (edgeOf F (WithInitial.starInitial.to (WithInitial.of c))) := by
  obtain ⟨vc, hvc, hac⟩ := SSet.leftAnodyne_const_of_eq.{u + 1} (P := R) rfl hc hcR
  obtain ⟨vm, hvm, ham⟩ := SSet.leftAnodyne_const_of_eq.{u + 1}
    (SSet.objectSubcomplex_inf P R) (z := i) ⟨hiP, hiR⟩ hiI
  obtain ⟨vl, hvl, hal⟩ := SSet.leftAnodyne_const_of_eq.{u + 1} (P := P) rfl hj hjP
  refine (edgeInjective_starEdge_iff hW F hloc hvc hac).2
    (ConnectedAlong.injectiveAlong_union hW hPR _ ?_)
  let A := objectSubcomplex.{u + 1} P
  let m : (Δ[0] : SSet.{u + 1}) ⟶ ((A ⊓ objectSubcomplex R : _) : SSet.{u + 1}) :=
    SSet.const vm
  let g := legEdgeMap.{u} e hj hiP
  have hgv : g.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj (0 : Fin 2))) = vl :=
    Subtype.ext (Eq.trans (smallMap_mk₀ (ComposableArrows.mk₁ e) 0) hvl.symm)
  have hm : shapeVertex (1 : Fin 2) ≫ g =
      m ≫ SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ objectSubcomplex R ≤ A) := by
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    exact congrArg SSet.const (Subtype.ext (Eq.trans
      (smallMap_mk₀ (ComposableArrows.mk₁ e) 1) hvm.symm))
  have hΨ : (g ▷ nerve L) ≫ (A.ι ▷ nerve L) ≫ cospanFamily F =
      resolvedFamily (edgeOf F (WithInitial.incl.map e)) := by
    rw [← comp_whiskerRight_assoc, legEdgeMap_ι]
    exact smallMap_comp_shapeIncl_resolvedFamily _ F
  have : Mono (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ objectSubcomplex R ≤ A) ▷ nerve L) :=
    mono_whiskerRight' _
  have : Mono m := SSet.stdSimplex.isTerminalObj₀.mono_from _
  refine (connectedAlong_iff_of_commSq hW (g := g ▷ nerve L) (g' := m ▷ nerve L)
    (by rw [← comp_whiskerRight, ← comp_whiskerRight, hm]) hΨ ?_ ?_).2 h
  · exact isWeakEquivalence_precomp_whiskerRight_of_vertex hW _ _ hΨ hgv hal
      (leftAnodyne_const_mk₀ fun j => ⟨homOfLE (Fin.zero_le j)⟩)
  · exact isWeakEquivalence_precomp_whiskerRight hW m _ rfl fun _ =>
      SSet.isLocalAlong_of_leftAnodyne _ ham hW

/-- **Connected fibres at the left leg give injectivity at the edge from the point to the right
corner.** -/
theorem edgeInjective_starRight_of_edgeConnected
    (h : EdgeConnected W (edgeOf F (WithInitial.incl.map WalkingCospan.Hom.inl))) :
    EdgeInjective W (edgeOf F (WithInitial.starInitial.to
      (WithInitial.of WalkingCospan.right))) :=
  edgeInjective_of_edgeConnected_leg hW F hloc SSet.leftLeg_sup_rightLeg WalkingCospan.Hom.inl
    nofun nofun nofun
    (by rintro (_ | _ | _) hl; exacts [⟨WalkingCospan.Hom.inl⟩, ⟨𝟙 _⟩, (hl rfl).elim])
    (by rintro (_ | _ | _) hl; exacts [⟨𝟙 _⟩, (hl.2 rfl).elim, (hl.1 rfl).elim])
    nofun
    (by rintro (_ | _ | _) hl; exacts [⟨WalkingCospan.Hom.inr⟩, (hl rfl).elim, ⟨𝟙 _⟩]) h

/-- **Connected fibres at the right leg give injectivity at the edge from the point to the left
corner.** -/
theorem edgeInjective_starLeft_of_edgeConnected
    (h : EdgeConnected W (edgeOf F (WithInitial.incl.map WalkingCospan.Hom.inr))) :
    EdgeInjective W (edgeOf F (WithInitial.starInitial.to
      (WithInitial.of WalkingCospan.left))) :=
  edgeInjective_of_edgeConnected_leg hW F hloc
    ((sup_comm _ _).trans SSet.leftLeg_sup_rightLeg) WalkingCospan.Hom.inr
    nofun nofun nofun
    (by rintro (_ | _ | _) hl; exacts [⟨WalkingCospan.Hom.inr⟩, (hl rfl).elim, ⟨𝟙 _⟩])
    (by rintro (_ | _ | _) hl; exacts [⟨𝟙 _⟩, (hl.1 rfl).elim, (hl.2 rfl).elim])
    nofun
    (by rintro (_ | _ | _) hl; exacts [⟨WalkingCospan.Hom.inl⟩, ⟨𝟙 _⟩, (hl rfl).elim]) h

/-- The functor that reads the cospan in a chain ending at its base. -/
abbrev cospanToChain : WalkingCospan ⥤ Fin 3 :=
  cospan (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) (homOfLE (show (0 : Fin 3) ≤ 2 by decide))

/-- **Injectivity at the edge from the point to the right corner gives connected fibres at the
right leg**, when the cospans are those of a chain from the right corner to the base through the
left one whose first map is bijective on homology. -/
theorem edgeConnected_of_edgeInjective (C : L ⥤ ComposableArrows (CommDGAlgCat.{u} k) 2)
    (hC : C ⋙ (Functor.whiskeringLeft _ _ _).obj cospanToChain =
      F ⋙ (Functor.whiskeringLeft _ _ _).obj WithInitial.incl)
    (hdeg : ∀ l i, ∀ n < 0, ((C.obj l).obj i).obj.deg n = ⊥)
    (hbij : ∀ l, IsHomologyBijective ((C.obj l).map (homOfLE (Fin.zero_le (1 : Fin 3)))))
    (h : EdgeInjective W (edgeOf F (WithInitial.starInitial.to
      (WithInitial.of WalkingCospan.right)))) :
    EdgeConnected W (edgeOf F (WithInitial.incl.map WalkingCospan.Hom.inr)) := by
  have := isThin_withInitial_walkingCospan
  obtain ⟨⟨vl, hvl, hal⟩, ⟨vr, hvr, har⟩, vm, hvm, ham⟩ := SSet.exists_leg_vertices.{u + 1}
  let A := leftLeg.{u + 1}
  let R := rightLeg.{u + 1}
  let N := nerve L
  let Φ := resolvedFamily C
  let Ψ := cospanFamily F
  let G := smallMap.{u + 1} cospanToChain
  have hGΦ : (G ▷ N) ≫ Φ = Ψ := by
    have e₁ : (G ▷ N) ≫ Φ =
        resolvedFamily (C ⋙ (Functor.whiskeringLeft _ _ _).obj cospanToChain) :=
      whiskerRight_resolvedFamily cospanToChain C
    have e₂ : (nerveMap (shapeIncl.{u} WalkingCospan) ▷ N) ≫ resolvedFamily F =
        resolvedFamily (F ⋙ (Functor.whiskeringLeft _ _ _).obj WithInitial.incl) :=
      whiskerRight_resolvedFamily WithInitial.incl F
    exact e₁.trans ((congrArg resolvedFamily hC).trans e₂.symm)
  have hA : ((A.ι ≫ G) ▷ N) ≫ Φ = (A.ι ▷ N) ≫ Ψ := by
    rw [comp_whiskerRight, Category.assoc, hGΦ]
  have hR : ((R.ι ≫ G) ▷ N) ≫ Φ = (R.ι ▷ N) ≫ Ψ := by
    rw [comp_whiskerRight, Category.assoc, hGΦ]
  have hI : (((A ⊓ R).ι ≫ G) ▷ N) ≫ Φ = ((A ⊓ R).ι ▷ N) ≫ Ψ := by
    rw [comp_whiskerRight, Category.assoc, hGΦ]
  have hA' : (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ R ≤ A) ▷ N) ≫ (A.ι ▷ N) ≫ Ψ =
      ((A ⊓ R).ι ▷ N) ≫ Ψ := by
    rw [← comp_whiskerRight_assoc, SSet.Subcomplex.homOfLE_ι]
  have hR' : (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ R ≤ R) ▷ N) ≫ (R.ι ▷ N) ≫ Ψ =
      ((A ⊓ R).ι ▷ N) ≫ Ψ := by
    rw [← comp_whiskerRight_assoc, SSet.Subcomplex.homOfLE_ι]
  have : Mono G := by
    have hf : (AsSmall.down ⋙ cospanToChain ⋙ AsSmall.up :
        AsSmall.{u + 1} WalkingCospan ⥤ AsSmall.{u + 1} (Fin 3)).Faithful :=
      ⟨fun {_ _} _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)⟩
    refine SSet.mono_nerveMap_of_injective _ fun a b hab => ?_
    rcases a with ⟨_ | _ | _⟩ <;> rcases b with ⟨_ | _ | _⟩ <;>
      first
        | rfl
        | exact absurd (congrArg (fun x : AsSmall.{u + 1} (Fin 3) => AsSmall.down.obj x) hab)
            (by decide)
  have : Mono (((A ⊓ R).ι ≫ G) ▷ N) := mono_whiskerRight' _
  have : Mono (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ R ≤ A) ▷ N) := mono_whiskerRight' _
  have : Mono (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ R ≤ R) ▷ N) := mono_whiskerRight' _
  have := hW.kanComplex_mapOver Φ
  have := hW.kanComplex_mapOver Ψ
  have := hW.kanComplex_mapOver ((A.ι ▷ N) ≫ Ψ)
  have := hW.kanComplex_mapOver ((R.ι ▷ N) ≫ Ψ)
  have := hW.kanComplex_mapOver (((A ⊓ R).ι ▷ N) ≫ Ψ)
  have := hW.fibration_precomp (((A ⊓ R).ι ≫ G) ▷ N) hI
  have := hW.fibration_precomp (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ R ≤ A) ▷ N) hA'
  have := hW.fibration_precomp (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ R ≤ R) ▷ N) hR'
  -- both legs are equivalent to the chain
  have hwR : HigherCat.IsWeakEquivalence (mapOver.precomp ((R.ι ≫ G) ▷ N) hR W.hom) :=
    isWeakEquivalence_precomp_whiskerRight_of_vertex hW _ Φ hR
      (v := ComposableArrows.mk₀ (AsSmall.up.obj (0 : Fin 3))) (v' := vr)
      (by change G.app _ vr.1 = _; rw [hvr]; exact smallMap_mk₀ _ _)
      (leftAnodyne_const_mk₀ fun j => ⟨homOfLE (Fin.zero_le j)⟩) har
  have hwA : HigherCat.IsWeakEquivalence (mapOver.precomp ((A.ι ≫ G) ▷ N) hA W.hom) := by
    let l : (Δ[0] : SSet.{u + 1}) ⟶ (A : SSet.{u + 1}) := SSet.const vl
    have : Mono l := SSet.stdSimplex.isTerminalObj₀.mono_from _
    have hl : (l ▷ N) ≫ ((A.ι ≫ G) ▷ N) = shapeVertex (1 : Fin 3) ▷ N := by
      rw [← comp_whiskerRight]
      refine congrArg (· ▷ N) ?_
      rw [SSet.const_comp]
      refine congrArg SSet.const ?_
      change G.app _ vl.1 = _
      rw [hvl]
      exact smallMap_mk₀ _ _
    have h₁ : (shapeVertex (1 : Fin 3) ▷ N) ≫ Φ = (l ▷ N) ≫ (A.ι ▷ N) ≫ Ψ := by
      rw [← hA, ← hl, Category.assoc]
    have := hW.kanComplex_mapOver ((l ▷ N) ≫ (A.ι ▷ N) ≫ Ψ)
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_precomp_whiskerRight hW l ((A.ι ▷ N) ≫ Ψ) rfl fun _ =>
        SSet.isLocalAlong_of_leftAnodyne _ hal hW) ?_
    rw [SSet.ArrowRetraction.precomp_comp]
    simp only [hl]
    exact isWeakEquivalence_precomp_shapeVertex_of_hom hW C (z := (0 : Fin 3))
      (fun j => ⟨homOfLE (Fin.zero_le j)⟩) (homOfLE (Fin.zero_le (1 : Fin 3))) hdeg hbij h₁
  have e₁ : mapOver.precomp ((A.ι ≫ G) ▷ N) hA W.hom ≫
      mapOver.precomp (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ R ≤ A) ▷ N) hA' W.hom =
        mapOver.precomp (((A ⊓ R).ι ≫ G) ▷ N) hI W.hom := by
    rw [SSet.ArrowRetraction.precomp_comp]
    simp only [← comp_whiskerRight, SSet.Subcomplex.homOfLE_ι_assoc]
  have e₂ : mapOver.precomp ((R.ι ≫ G) ▷ N) hR W.hom ≫
      mapOver.precomp (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ R ≤ R) ▷ N) hR' W.hom =
        mapOver.precomp (((A ⊓ R).ι ≫ G) ▷ N) hI W.hom := by
    rw [SSet.ArrowRetraction.precomp_comp]
    simp only [← comp_whiskerRight, SSet.Subcomplex.homOfLE_ι_assoc]
  have hinj : InjectiveAlong W (R.ι ▷ N) Ψ :=
    (edgeInjective_starEdge_iff hW F hloc hvr har).1 h
  have hconn : ConnectedAlong W (((A ⊓ R).ι ≫ G) ▷ N) Φ :=
    (connectedAlong_iff hI).2 fun b => subsingleton_π₀_fibre_of_comparison hwA hwR e₁ e₂
      (isPullback_precomp_union_whiskerRight W.hom SSet.leftLeg_sup_rightLeg Ψ hA' hR') hinj b
  -- the right leg as an edge of the chain
  let Ge : Fin 2 ⥤ Fin 3 := ComposableArrows.mk₁ WalkingCospan.Hom.inr ⋙ cospanToChain
  let m : (Δ[0] : SSet.{u + 1}) ⟶ ((A ⊓ R : _) : SSet.{u + 1}) := SSet.const vm
  have : Mono m := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have hE : (smallMap.{u + 1} Ge ▷ N) ≫ Φ =
      resolvedFamily (edgeOf F (WithInitial.incl.map WalkingCospan.Hom.inr)) := by
    refine Eq.trans ?_ (smallMap_comp_shapeIncl_resolvedFamily WalkingCospan.Hom.inr F)
    refine Eq.trans ?_ (congrArg ((smallMap.{u + 1} (ComposableArrows.mk₁
      WalkingCospan.Hom.inr)) ▷ N ≫ ·) hGΦ)
    rw [← comp_whiskerRight_assoc]
    rfl
  have hsq : shapeVertex (1 : Fin 2) ≫ smallMap.{u + 1} Ge = m ≫ (A ⊓ R).ι ≫ G := by
    rw [shapeVertex_smallMap, ← Category.assoc, SSet.const_comp, SSet.const_comp]
    refine congrArg SSet.const ?_
    change _ = G.app _ vm.1
    rw [hvm]
    exact (smallMap_mk₀ _ _).symm
  refine (connectedAlong_iff_of_commSq hW (g := smallMap.{u + 1} Ge ▷ N) (g' := m ▷ N)
    (by rw [← comp_whiskerRight, ← comp_whiskerRight, hsq]) hE ?_ ?_).1 hconn
  · exact isWeakEquivalence_precomp_smallMap hW Ge (z := (0 : Fin 2))
      (fun j => ⟨homOfLE (Fin.zero_le j)⟩) (fun j => ⟨homOfLE (Fin.zero_le j)⟩) Φ hE
  · exact isWeakEquivalence_precomp_whiskerRight hW m _ rfl fun _ =>
      SSet.isLocalAlong_of_leftAnodyne _ ham hW

end SatakeTheory.RankOne.LanglandsSpectral

end
