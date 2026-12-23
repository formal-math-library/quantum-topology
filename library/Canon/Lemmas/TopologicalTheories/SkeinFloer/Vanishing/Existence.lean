/-
The perverse sheaf of a pair from generators of the stalks of vanishing cycles.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.MapDerivedHomology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.PullbackCompStalk
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.PulledGenerator
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.StalkGenerators

/-!
# Existence of the perverse sheaf of a pair

Let charts cover the intersection of a pair, cut into finitely many disjoint open pieces, and let
the stalks of the vanishing cycles of all families have natural generators in the degrees of the
pieces.  Then a piecewise constant complex is the perverse sheaf of the pair: over a family it is
identified with the vanishing cycles by sending the pulled back generator to the generator.  Both
sides being split by the pieces, these identifications are natural because they are on stalks.

## Main results

* `FarTopology.SkeinFloer.StalkGenerators.exists_section_top`: the generators as global sections.
* `FarTopology.SkeinFloer.StalkGenerators.isPerverseSheafOfPair`: the piecewise constant complex
  is the perverse sheaf.
* `FarTopology.SkeinFloer.StalkGenerators.exists_isPerverseSheafOfPair`: existence.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-- Maps of sheaves equal on all stalks are equal. -/
theorem hom_ext_stalk {k : Type} [Field k] {P : TopCat.{0}} {F H : P.Sheaf (ModuleCat.{0} k)}
    {α β : F ⟶ H} (h : ∀ z : P, (moduleStalk k z).map α = (moduleStalk k z).map β) :
    α = β := by
  refine ObjectProperty.hom_ext _ ?_
  ext U s
  refine TopCat.Presheaf.section_ext H _ _ _ fun z hz => ?_
  exact (moduleStalk_map_germ α U.unop hz s).symm.trans
    ((ConcreteCategory.congr_hom (h z) _).trans (moduleStalk_map_germ β U.unop hz s))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}
  {k : Type} [Field k] {ι : Type} {Z : ι → Opens L.intersection} {d : ι → ℤ}
  (hd : Pairwise fun a b => Disjoint (Z a) (Z b)) (hc : ⨆ a, Z a = ⊤)

include hd in
/-- The preimages of disjoint pieces are disjoint. -/
theorem pairwise_disjoint_preimage {P : TopCat.{0}} (f : P ⟶ L.intersection) :
    Pairwise fun a b => Disjoint ((Opens.map f).obj (Z a)) ((Opens.map f).obj (Z b)) :=
  fun a b hab => disjoint_iff_inf_le.2 fun x hx => (hd hab).le_bot (⟨hx.1, hx.2⟩ : f x ∈ Z a ⊓ Z b)

include hc in
/-- The preimages of the pieces cover. -/
theorem iSup_preimage {P : TopCat.{0}} (f : P ⟶ L.intersection) :
    ⨆ a, (Opens.map f).obj (Z a) = ⊤ := top_le_iff.1 fun x _ => by
  obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (hc ▸ (Opens.mem_top (f x)) : f x ∈ ⨆ a, Z a)
  exact Opens.mem_iSup.2 ⟨a, ha⟩

namespace StalkGenerators

variable (G : StalkGenerators L k Z d)

include hd hc in
/-- The generators of a degree are the germs of a global section, which generates. -/
theorem exists_section_top (c : ChartFamily L) (j : ℤ) :
    ∃ t : ((c.vanishingCycles k).homology j).presheaf.obj (op ⊤),
      IsPieceGenerator (degreePiece (fun i => (Opens.map c.toIntersection).obj (Z i)) d j)
        ((c.vanishingCycles k).homology j) t ∧
      ∀ (z : c.crit) (i : ι), c.toIntersection z ∈ Z i → d i = j →
        ((c.vanishingCycles k).homology j).presheaf.germ ⊤ z (Opens.mem_top z) t =
          G.gen c z j := by
  classical
  let F := (c.vanishingCycles k).homology j
  have hp : ∀ z : c.crit, ∃ i, c.toIntersection z ∈ Z i := fun z =>
    Opens.mem_iSup.1 (hc ▸ (Opens.mem_top _) : c.toIntersection z ∈ ⨆ a, Z a)
  choose p hp using hp
  have huniq : ∀ z i, c.toIntersection z ∈ Z i → p z = i := fun z i hi => by
    by_contra hne
    exact (hd hne).le_bot (⟨hp z, hi⟩ : c.toIntersection z ∈ Z (p z) ⊓ Z i)
  let a : ∀ z : c.crit, F.presheaf.stalk z := fun z => if d (p z) = j then G.gen c z j else 0
  have hloc : ∀ z, ∃ (O : Opens c.crit) (_ : z ∈ O) (s : F.presheaf.obj (op O)),
      ∀ y (hy : y ∈ O), F.presheaf.germ O y hy s = a y := fun z => by
    by_cases hj : d (p z) = j
    · subst hj
      obtain ⟨O, hzO, s, hs⟩ := G.exists_section c z (p z) (hp z)
      refine ⟨O ⊓ (Opens.map c.toIntersection).obj (Z (p z)), ⟨hzO, hp z⟩,
        F.presheaf.map (homOfLE inf_le_left).op s, fun y hy => ?_⟩
      refine (F.presheaf.germ_res_apply (homOfLE inf_le_left) y hy s).trans ?_
      refine (hs y hy.1 hy.2).trans (if_pos (congrArg d (huniq y (p z) hy.2))).symm
    · refine ⟨(Opens.map c.toIntersection).obj (Z (p z)), hp z, 0, fun y hy => ?_⟩
      refine (map_zero _).trans (if_neg ?_).symm
      rwa [huniq y (p z) hy]
  choose O hO s hs using hloc
  have hcompat : TopCat.Presheaf.IsCompatible F.presheaf O s := fun z z' => by
    refine TopCat.Presheaf.section_ext F _ _ _ fun y hy => ?_
    rw [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply, hs z y hy.1, hs z' y hy.2]
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing' O ⊤ (fun z => homOfLE le_top)
    (fun z _ => Opens.mem_iSup.2 ⟨z, hO z⟩) s hcompat
  have hgerm : ∀ z, F.presheaf.germ ⊤ z (Opens.mem_top z) t = a z := fun z => by
    rw [← hs z z (hO z), ← ht z, F.presheaf.germ_res_apply]
  refine ⟨t, ⟨fun z hz => ?_, fun z hz => ?_⟩, fun z i hi hij => ?_⟩
  · exact G.isZero c z (p z) j (hp z) fun h => hz (mem_degreePiece h.symm (hp z))
  · obtain ⟨⟨i, hij⟩, hi⟩ := Opens.mem_iSup.1 hz
    subst hij
    have ha : a z = G.gen c z (d i) := if_pos (by rw [huniq z i hi])
    rw [hgerm z, ha]
    exact G.bijective c z i hi
  · exact (hgerm z).trans (if_pos (by rw [huniq z i hi, hij]))

include hd hc in
/-- **The piecewise constant complex is the perverse sheaf of the pair.** -/
theorem isPerverseSheafOfPair [Finite ι]
    (hcov : ∀ x : L.intersection, ∃ c : ChartFamily L,
      c.paramDim = 0 ∧ x ∈ Set.range c.toIntersection)
    (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k)))
    (s : ∀ j, (K.obj.homology j).presheaf.obj (op ⊤))
    (hs : ∀ j, IsPieceGenerator (degreePiece Z d j) (K.obj.homology j) (s j))
    (G : StalkGenerators L k Z d) : IsPerverseSheafOfPair L k K := by
  choose t ht htgen using fun c j => G.exists_section_top hd hc c j
  choose σ hσ hσgerm using fun c : ChartFamily L =>
    exists_pieceGenerators_pullback (f := c.toIntersection) hs
  choose θ φ hφ hθ using fun c : ChartFamily L => exists_iso_of_pieceGenerators
    (pairwise_disjoint_preimage hd c.toIntersection) (iSup_preimage hc c.toIntersection)
    (hσ c) (ht c)
  refine ⟨hcov, θ, fun c' c g => ?_⟩
  let P := TopCat.Sheaf.pullback (ModuleCat.{0} k) g.critMap
  let A := pulledComplex c.toIntersection K.obj
  let A' := pulledComplex c'.toIntersection K.obj
  obtain ⟨τ, hτ, hτgerm⟩ := exists_pieceGenerators_pullback (f := g.critMap) (hσ c)
  have hpieces : (fun i => (Opens.map g.critMap).obj ((Opens.map c.toIntersection).obj (Z i))) =
      fun i => (Opens.map c'.toIntersection).obj (Z i) := funext fun i => by
    rw [← g.critMap_toIntersection]
    rfl
  simp only [hpieces] at hτ
  have hd' := pairwise_disjoint_preimage hd c'.toIntersection
  have hc' := iSup_preimage hc c'.toIntersection
  refine hom_ext_of_pieces hd' hc' (C := pulledComplex g.critMap A)
    (C' := c'.vanishingCycles k) (isZero_stalk_of_pieceGenerators hd' hτ)
    (isZero_stalk_of_pieceGenerators hd' (ht c')) _ _ fun j => ?_
  let Hc := DerivedCategory.homologyFunctor (c'.crit.Sheaf (ModuleCat.{0} k)) j
  let e := DerivedCategory.homologyFunctorFactors (c'.crit.Sheaf (ModuleCat.{0} k)) j
  let ψ₁ : (pulledComplex g.critMap A).homology j ⟶ (c'.vanishingCycles k).homology j :=
    HomologicalComplex.homologyMap ((g.intersectionPullbackIso k).hom.app K.obj) j ≫ (φ c' j).hom
  let ψ₂ : (pulledComplex g.critMap A).homology j ⟶ (c'.vanishingCycles k).homology j :=
    ((A.sc j).mapHomologyIso P).hom ≫ P.map (φ c j).hom ≫
      (((c.vanishingCycles k).sc j).mapHomologyIso P).inv ≫
        HomologicalComplex.homologyMap (g.vanishingCyclesPullback k) j
  suffices hψ : ψ₁ = ψ₂ by
    refine (cancel_mono (e.hom.app (c'.vanishingCycles k))).1 ?_
    refine Eq.trans ?_ (Eq.trans (congrArg (e.hom.app (pulledComplex g.critMap A) ≫ ·) hψ) ?_)
    · refine (congrArg (· ≫ _) (Hc.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (_ ≫ ·) (hθ c' j)).trans ?_
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (φ c' j).hom)
        (DerivedCategory.homologyFunctorFactors_hom_naturality _ j))).trans (Category.assoc _ _ _)
    · refine Eq.symm ?_
      refine (congrArg (fun u => Hc.map u ≫ _) (show _ =
        (P.mapDerivedCategoryFactors.inv.app A ≫ P.mapDerivedCategory.map (θ c).hom ≫
          P.mapDerivedCategoryFactors.hom.app (c.vanishingCycles k)) ≫
            DerivedCategory.Q.map (g.vanishingCyclesPullback k) by
          rw [Category.assoc, Category.assoc])).trans ?_
      refine (congrArg (· ≫ _) (Hc.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (_ ≫ ·) (DerivedCategory.homologyFunctorFactors_hom_naturality _ j)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (homologyFunctor_map_mapDerivedCategory P (θ c).hom j (φ c j).hom (hθ c j)))).trans ?_
      simp only [ψ₂]
      rfl
  refine hom_ext_stalk fun z => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hc' ▸ (Opens.mem_top z) : z ∈ ⨆ a,
    (Opens.map c'.toIntersection).obj (Z a))
  rcases ne_or_eq j (d i) with hj | rfl
  · have : Subsingleton ((moduleStalk k z).obj ((c'.vanishingCycles k).homology j)) :=
      ModuleCat.subsingleton_of_isZero (isZero_stalk_of_pieceGenerators hd' (ht c') i j hj z hi)
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  obtain ⟨r, rfl⟩ := ((hτ (d i)).2 z (mem_degreePiece rfl hi)).2 v
  refine (map_smul ((moduleStalk k z).map ψ₁).hom r _).trans
    (Eq.trans (congrArg (r • ·) ?_) (map_smul ((moduleStalk k z).map ψ₂).hom r _).symm)
  have hiz : c.toIntersection (g.critMap z) ∈ Z i := by
    have := hi
    rw [← g.critMap_toIntersection] at this
    exact this
  have hτz := hτgerm (d i) z
  rw [hσgerm c (d i) (g.critMap z)] at hτz
  have h₁ : (moduleStalk k z).map ψ₁
      (((pulledComplex g.critMap A).homology (d i)).presheaf.germ ⊤ z (Opens.mem_top z)
        (τ (d i))) = G.gen c' z (d i) := by
    rw [hτz]
    refine (ConcreteCategory.congr_hom ((moduleStalk k z).map_comp _ _) _).trans ?_
    refine (congrArg ((moduleStalk k z).map (φ c' (d i)).hom) ?_).trans
      ((moduleStalk_map_germ (φ c' (d i)).hom ⊤ (Opens.mem_top z) (σ c' (d i))).trans
        ((congrArg _ (hφ c' (d i))).trans (htgen c' (d i) z i hi rfl)))
    refine Eq.trans ?_ (hσgerm c' (d i) z).symm
    refine Eq.trans ?_ (stalkHomologyMap_intersectionPullbackIso k g K.obj z (d i) ⊤
      (Opens.mem_top _) (Opens.mem_top _) (s (d i)))
    exact (ConcreteCategory.congr_hom
      (stalkHomologyMap_eq_comp ((g.intersectionPullbackIso k).hom.app K.obj) z (d i)) _).symm
  have h₂ : (moduleStalk k z).map ψ₂
      (((pulledComplex g.critMap A).homology (d i)).presheaf.germ ⊤ z (Opens.mem_top z)
        (τ (d i))) = G.gen c' z (d i) := by
    refine Eq.trans ?_ (G.natural c' c g z i hi)
    rw [hτgerm (d i) z]
    let ν := pullbackStalkHom g.critMap (A.homology (d i)) z
    have hcancel : ((A.sc (d i)).mapHomologyIso P).inv ≫
        HomologicalComplex.homologyMap (𝟙 (pulledComplex g.critMap A)) (d i) ≫ ψ₂ =
          P.map (φ c (d i)).hom ≫ (((c.vanishingCycles k).sc (d i)).mapHomologyIso P).inv ≫
            HomologicalComplex.homologyMap (g.vanishingCyclesPullback k) (d i) := by
      refine (congrArg (_ ≫ ·) ((congrArg (· ≫ ψ₂)
        (HomologicalComplex.homologyMap_id _ _)).trans (Category.id_comp _))).trans ?_
      exact Iso.inv_hom_id_assoc _ _
    have hgen : (moduleStalk k (g.critMap z)).map (φ c (d i)).hom
        ((A.homology (d i)).presheaf.germ ⊤ (g.critMap z) (Opens.mem_top _) (σ c (d i))) =
          G.gen c (g.critMap z) (d i) :=
      (moduleStalk_map_germ (φ c (d i)).hom ⊤ _ (σ c (d i))).trans
        ((congrArg _ (hφ c (d i))).trans (htgen c (d i) (g.critMap z) i hiz rfl))
    rw [← hgen]
    generalize ((A.homology (d i)).presheaf.germ ⊤ (g.critMap z) (Opens.mem_top _) (σ c (d i))) = b
    have key : ν ≫ (moduleStalk k z).map (P.map (φ c (d i)).hom ≫
        (((c.vanishingCycles k).sc (d i)).mapHomologyIso P).inv ≫
          HomologicalComplex.homologyMap (g.vanishingCyclesPullback k) (d i)) =
        (moduleStalk k (g.critMap z)).map (φ c (d i)).hom ≫
          stalkHomologyMap (g.vanishingCyclesPullback k) z (d i) :=
      ((congrArg (ν ≫ ·) ((moduleStalk k z).map_comp _ _)).trans
        (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ _)
          (pullbackStalkHom_naturality g.critMap (φ c (d i)).hom z)).trans (Category.assoc _ _ _))
    refine Eq.trans ?_ (ConcreteCategory.congr_hom key b)
    exact ConcreteCategory.congr_hom ((Category.assoc _ _ _).trans (congrArg (ν ≫ ·)
      (((moduleStalk k z).map_comp _ _).symm.trans (congrArg _ ((Category.assoc _ _ _).trans
        hcancel))))) b
  exact h₁.trans h₂.symm

include hd hc in
/-- **Existence**: with covering charts and natural generators the pair has a perverse sheaf,
piecewise constant with a generator in each degree. -/
theorem exists_isPerverseSheafOfPair [Finite ι]
    (hcov : ∀ x : L.intersection, ∃ c : ChartFamily L,
      c.paramDim = 0 ∧ x ∈ Set.range c.toIntersection)
    (G : StalkGenerators L k Z d) :
    ∃ (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k)))
      (s : ∀ j, (K.obj.homology j).presheaf.obj (op ⊤)),
      (∀ j, IsPieceGenerator (degreePiece Z d j) (K.obj.homology j) (s j)) ∧
        IsPerverseSheafOfPair L k K := by
  have hbdd : ∃ a : ℤ, ∀ i, a ≤ d i :=
    ((Set.finite_range d).bddBelow).imp fun a ha i => ha ⟨i, rfl⟩
  obtain ⟨K, s, hs⟩ := exists_pieceModel (R := k) hd hc (d := d) hbdd
  exact ⟨K, s, hs, isPerverseSheafOfPair hd hc hcov K s hs G⟩

end StalkGenerators

end FarTopology.SkeinFloer

end
