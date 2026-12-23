import Canon.Lemmas.SatakeTheory.Existence.Strata.EquivalentAdjoints
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelLoci
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TupleSheaves
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableFibres

/-!
# Strata of labelled spaces

Let restriction along maps of operations be, for a space over the operations, restriction to loci of
labelled points.  Transport of sheaves along an operator that restricts one colour is then
restriction of the sheaf at this colour to a locus.  So the sheaves over tuples of colours have
strata.

## Main results

* `SatakeTheory.exists_equivalence_restrict`: transport is restriction to a locus.
* `SatakeTheory.hasColourStrata_sheafTransport`: the strata.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
open SatakeTheory.LocalHecke (colourIdentity toInputIdentity toOutputIdentity)
open LanglandsStatement.FactorisationOperation (labelMap labelMap_id colour Label)

noncomputable section

namespace SatakeTheory

section

variable {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} (hf : IsUnaryMap f)

include hf

/-- The map from a restriction to the identity of its input reaches the steps. -/
theorem IsUnaryMap.reachesSteps_toInputIdentity {r : Fin Y.index.card} {s : Fin Z.index.card}
    (h : f.index r = some s) : ReachesSteps (toInputIdentity (f := f) h) where
  surjective := hf.surjective r s h
  subset_inputsBelow := fun a ha => by
    obtain rfl := (hf.existsUnique s).unique ha.2 h
    exact ⟨ha.1, a, trivial, rfl, rfl⟩
  eq_of_index := fun ha hb _ _ => (hf.existsUnique s).unique ha.2 hb.2

/-- The map from a restriction to the identity of its output reaches the steps. -/
theorem IsUnaryMap.reachesSteps_toOutputIdentity (s : Fin Z.index.card) :
    ReachesSteps (toOutputIdentity s f) where
  surjective i := ⟨i, rfl⟩
  subset_inputsBelow := fun _ ha => ⟨ha.1, s, trivial, ha.2, rfl⟩
  eq_of_index := fun ha hb _ _ => (hf.existsUnique s).unique ha.2 hb.2

end

section

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {hV : leftFibrations (lift ω a)} {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  (S : LabelledSpace X hV) [InnerFibration (sheafFamily.proj ω a)]
  (hq : IsCoCartesianFibration (sheafFamily.proj ω a)) {Y Z : FactorisationOperad.{u + 1}}
  {f : Y ⟶ Z} {r : Fin Y.index.card} {R C : Setoid (Y.colour r).Label}

omit [CharZero k] in
/-- The inclusion of all points is an equivalence. -/
theorem isPointwiseEquivalence_subprestackMap {U : Prestack k} {P : Set (U.points _⦋0⦌)}
    (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) (h : ∀ x, x ∈ P) :
    Prestack.IsPointwiseEquivalence (Prestack.subprestackMap U hP) := by
  refine Prestack.isPointwiseEquivalence_of_rlp ?_
  have : IsIso (InfinityCat.fullSubcomplex U.points P).ι := by
    have := fun d => (isIso_iff_bijective ((InfinityCat.fullSubcomplex U.points P).ι.app d)).2
      ⟨Subtype.val_injective, fun x => ⟨⟨x, fun v => h _⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  intro A B i _
  exact inferInstanceAs (HasLiftingProperty i (InfinityCat.fullSubcomplex U.points P).ι)

/-- **Transport along a restriction of one colour is restriction to a locus.** -/
theorem exists_equivalence_restrict (hf : RestrictsTo f r R C) :
    ∃ G : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Z) : SSet.{u + 1}) ⟶
        Prestack.QCoh ((S.labels (colourIdentity Y r)).part R C (S.map _)),
      InfinityCat.IsEquivalence G ∧
        AreNaturallyEquivalent ((chosenTransport hq f).functor.hom ≫ G)
          (colourSheaf hV Y r ≫ Prestack.underlyingPullback (Prestack.subprestackMap _ _)) := by
  obtain ⟨s, hs, hsu, hR, hC⟩ := hf.exists_label
  obtain rfl : Setoid.ker (f.label r s hs) = R := Setoid.ext hR
  obtain rfl : (Z.colour s).cluster.comap (f.label r s hs) = C := Setoid.ext hC
  obtain ⟨hin, win, hin', hwin, rfl⟩ := S.exists_transport (hf.reachesSteps_toInputIdentity hs)
  obtain ⟨hout, wout, hout', hwout, rfl⟩ :=
    S.exists_transport (hf.reachesSteps_toOutputIdentity s)
  have hE : Prestack.IsPointwiseEquivalence (wout ≫ Prestack.subprestackMap _ _) :=
    hwout.comp (isPointwiseEquivalence_subprestackMap _ fun x => by
      have := S.mem_locus (colourIdentity Z s)
      exact ⟨fun i j h => (this _).1 i j h, (this _).2⟩)
  have h := areNaturallyEquivalent_colourSheaf hV hq hsu (fun i' => ⟨fun h =>
    (hf.existsUnique s).unique h hs, fun h => h ▸ hs⟩) hin' hout' hE (carries_chosenTransport hq f)
  have := (innerFibration_moduleFamilyProj k)
  have := quasicategory_moduleFamily k
  have hU : ∀ U : Prestack k, Quasicategory (Prestack.QCoh U : SSet.{u + 1}) := fun U =>
    (Prestack.isStableCategory_qcoh U).quasicategory
  obtain ⟨hP, hQ, E, h₁, h₂⟩ := Prestack.isEquivalence_underlying_pullback_of_fibrewise win hwin
  refine ⟨colourSheaf hV Z s ≫ Prestack.underlyingPullback (wout ≫ Prestack.subprestackMap _ _) ≫ E,
    ?_, ?_⟩
  · exact (isEquivalence_colourSheaf hV hsu).comp
      ((Prestack.isEquivalence_underlying_pullback_of_fibrewise _ hE).comp
        ⟨hQ, hP, _, h₂.symm, h₁.symm⟩)
  · have e := congrArg (colourSheaf hV Y r ≫ ·)
      (Prestack.underlyingPullback_comp win (Prestack.subprestackMap _ _))
    refine AreNaturallyEquivalent.trans ?_ (h₁.symm.comp_left (colourSheaf hV Y r ≫
      Prestack.underlyingPullback (Prestack.subprestackMap _ _)))
    exact ((congrArg (AreNaturallyEquivalent _) e).mp h).comp_right E

variable (ω a) in
/-- Sheaves over a tuple of colours are stable. -/
theorem isStableCategory_fibreQCat (Y : FactorisationOperad.{u + 1}) :
    IsStableCategory (fibreQCat (sheafFamily.proj ω a) Y).obj :=
  have : InnerFibration (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :=
      inferInstanceAs (InnerFibration (sheafFamily.proj ω a))
  isStableCategory_tupleFibre _ _ (ComposableArrows.mk₀ Y)

/-- Transport of sheaves over tuples of colours, on homotopy categories. -/
abbrev sheafTransport {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z) :
    StableHomotopy (isStableCategory_fibreQCat ω a Y) ⥤
      StableHomotopy (isStableCategory_fibreQCat ω a Z) :=
  fibreTransport hq (isStableCategory_fibreQCat ω a) f

variable (hV) in
/-- The sheaf at a colour, on homotopy categories. -/
abbrev colourSheafHo (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :
    StableHomotopy (isStableCategory_fibreQCat ω a Y) ⥤
      StableHomotopy (Prestack.isStableCategory_qcoh (colourPrestack hV Y r)) :=
  StableHomotopy.map _ _ (colourSheaf hV Y r)

/-- The restriction to a locus. -/
abbrev locusRestriction (r : Fin Y.index.card) (R C : Setoid (Y.colour r).Label) :
    StableHomotopy (Prestack.isStableCategory_qcoh (colourPrestack hV Y r)) ⥤
      StableHomotopy (Prestack.isStableCategory_qcoh
        ((S.labels (colourIdentity Y r)).part R C (S.map _))) :=
  StableHomotopy.map _ _ (Prestack.underlyingPullback (Prestack.subprestackMap _ _))

theorem exists_functor_restrict (hf : RestrictsTo f r R C) :
    ∃ G : StableHomotopy (isStableCategory_fibreQCat ω a Z) ⥤
        StableHomotopy (Prestack.isStableCategory_qcoh
          ((S.labels (colourIdentity Y r)).part R C (S.map _))),
      G.IsEquivalence ∧ IsExactFunctor G ∧
        Nonempty (sheafTransport hq f ⋙ G ≅ colourSheafHo hV Y r ⋙ locusRestriction S r R C) := by
  obtain ⟨G, hG, e⟩ := exists_equivalence_restrict S hq hf
  have := hG.1
  have := hG.2.1
  refine ⟨StableHomotopy.map _ _ G, StableHomotopy.isEquivalence_map hG,
    StableHomotopy.isExactFunctor_map.{u, u + 1} hG.preservesSmallColimits, ?_⟩
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_fibreQCat ω a Y)
    (hD := Prestack.isStableCategory_qcoh _) e
  exact ⟨eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ i ≪≫ eqToIso (StableHomotopy.map_comp _ _)⟩

omit [InnerFibration (sheafFamily.proj ω a)] in
/-- Restriction to the locus of all points is an equivalence. -/
theorem isEquivalence_locusRestriction (r : Fin Y.index.card) :
    (locusRestriction S r ⊥ (Y.colour r).cluster).IsEquivalence := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  exact StableHomotopy.isEquivalence_map (Prestack.isEquivalence_underlying_pullback_of_fibrewise _
    (isPointwiseEquivalence_subprestackMap _ fun x => S.mem_locus (colourIdentity Y r) _))

/-- The sheaf at the colour of a tuple with one colour is an equivalence. -/
theorem isEquivalence_colourSheafHo (hr : ∀ r', r' = r) : (colourSheafHo hV Y r).IsEquivalence :=
  StableHomotopy.isEquivalence_map (isEquivalence_colourSheaf hV hr)

include S

/-- Sheaves over a tuple are families of restrictions to its colours. -/
theorem isEquivalence_pi'_sheafTransport {Z : Fin Y.index.card → FactorisationOperad.{u + 1}}
    {f : ∀ r, Y ⟶ Z r} (hf : ∀ r, RestrictsTo (f r) r ⊥ (Y.colour r).cluster) :
    (Functor.pi' fun r => sheafTransport hq (f r)).IsEquivalence := by
  choose G hG _ hi using fun r => exists_functor_restrict S hq (hf r)
  exact isEquivalence_pi'_of_iso hG (isEquivalence_locusRestriction S ·)
    (isEquivalence_pi'_colourSheaf hV Y) hi

/-- Transport along a restriction of one colour is exact. -/
theorem isExactFunctor_of_restrictsTo (hf : RestrictsTo f r R C) :
    IsExactFunctor (sheafTransport hq f) := by
  obtain ⟨G, hG, hG', ⟨e⟩⟩ := exists_functor_restrict S hq hf
  have h : IsExactFunctor (colourSheafHo hV Y r ⋙ locusRestriction S r R C) :=
    (StableHomotopy.isExactFunctor_map.{u, u + 1} (preservesSmallColimits_colourSheaf hV Y r)).comp
      (StableHomotopy.isExactFunctor_map.{u, u + 1}
        (Prestack.preservesSmallColimits_underlyingPullback_field _))
  exact .of_comp (I := PUnit.{1}) (H := fun _ => G) (fun _ => hG')
    (fun A B => ⟨fun φ ψ h => G.map_injective (congrFun h ⟨⟩), fun φ =>
      ⟨G.preimage (φ ⟨⟩), funext fun _ => G.map_preimage _⟩⟩) fun _ => .of_iso e.symm h

/-- Transport along a family of restrictions is exact. -/
theorem isExactFunctor_sheafTransport (hf : IsUnaryMap f) :
    IsExactFunctor (sheafTransport hq f) := by
  choose P p hp using fun s => exists_restrictsTo Z s (bot_le (a := (Z.colour s).cluster)) le_rfl
  have h := isEquivalence_pi'_sheafTransport S hq hp
  have h' := Functor.FullyFaithful.ofFullyFaithful (Functor.pi' fun s => sheafTransport hq (p s))
  refine .of_comp (fun s => isExactFunctor_of_restrictsTo S hq (hp s)) h'.map_bijective fun s => ?_
  obtain ⟨e⟩ := nonempty_fibreTransport_comp hq (isStableCategory_fibreQCat ω a) f (p s)
  obtain ⟨t, -, ht, -⟩ := (hp s).exists_label
  obtain ⟨r, R, C, hr, -⟩ := (hf.comp (hp s).toIsUnaryMap).exists_restrictsTo ht
  exact .of_iso e.symm (isExactFunctor_of_restrictsTo S hq hr)

variable [AlgebraicGeometry.IsSmoothProjectiveCurve X.hom]

/-- **Restriction to the diagonal of two labels** has a fully faithful left adjoint. -/
theorem exists_leftAdjoint_sheafTransport (hr : ∀ r', r' = r) {i j : (Y.colour r).Label}
    (hij : (Y.colour r).cluster i j) (hf : RestrictsTo f r (pairSetoid i j) (Y.colour r).cluster) :
    ∃ (L : StableHomotopy (isStableCategory_fibreQCat ω a Z) ⥤
        StableHomotopy (isStableCategory_fibreQCat ω a Y)) (adj : L ⊣ sheafTransport hq f),
      IsIso adj.unit ∧ ∀ {U : FactorisationOperad.{u + 1}} {g : Y ⟶ U}
        {R C : Setoid (Y.colour r).Label}, RestrictsTo g r R C → ¬ C i j →
          ∀ B, IsZero ((sheafTransport hq g).obj (L.obj B)) := by
  obtain ⟨G, hG, -, ⟨e⟩⟩ := exists_functor_restrict S hq hf
  obtain ⟨L₀, adj₀, hu, hL₀⟩ := PointLabels.exists_leftAdjoint (t := S.map (colourIdentity Y r))
    (S.mem_locus (colourIdentity Y r)) hij
  obtain ⟨L, adj, hu', hL⟩ := exists_leftAdjoint_of_equivalences
    (isEquivalence_colourSheafHo (hV := hV) hr) hG e adj₀ hu
  refine ⟨L, adj, hu', fun {U g R C} hg hC B => ?_⟩
  obtain ⟨G', hG', -, ⟨e'⟩⟩ := exists_functor_restrict S hq hg
  obtain ⟨l⟩ := hL B
  exact .of_full_of_faithful_of_isZero G' _ ((hL₀ hC (G.obj B)).of_iso
    (e'.app (L.obj B) ≪≫ (locusRestriction S r R C).mapIso l))

/-- **Restriction to the locus where all labels are disjoint** has a fully faithful right
adjoint. -/
theorem exists_rightAdjoint_sheafTransport (hr : ∀ r', r' = r) (hf : RestrictsTo f r ⊥ ⊥) :
    ∃ (R : StableHomotopy (isStableCategory_fibreQCat ω a Z) ⥤
        StableHomotopy (isStableCategory_fibreQCat ω a Y)) (adj : sheafTransport hq f ⊣ R),
      IsIso adj.counit := by
  obtain ⟨G, hG, -, ⟨e⟩⟩ := exists_functor_restrict S hq hf
  obtain ⟨R₀, adj₀, hc⟩ := (S.labels (colourIdentity Y r)).exists_rightAdjoint
    (S.map (colourIdentity Y r))
  exact exists_rightAdjoint_of_equivalences (isEquivalence_colourSheafHo (hV := hV) hr) hG e adj₀ hc

/-- **Detection on strata.** -/
theorem isZero_of_sheafTransport (hr : ∀ r', r' = r)
    {A : StableHomotopy (isStableCategory_fibreQCat ω a Y)}
    (hA : ∀ {U : FactorisationOperad.{u + 1}} {g : Y ⟶ U} {R : Setoid (Y.colour r).Label},
      RestrictsTo g r R R → IsZero ((sheafTransport hq g).obj A)) : IsZero A := by
  have hE := isEquivalence_colourSheafHo (hV := hV) hr
  refine .of_full_of_faithful_of_isZero (colourSheafHo hV Y r) _ (PointLabels.isZero_of_restrict
    (t := S.map (colourIdentity Y r)) (S.mem_locus (colourIdentity Y r)) fun R hR => ?_)
  obtain ⟨U, g, hg⟩ := exists_restrictsTo Y r le_rfl hR
  obtain ⟨G, hG, hG', ⟨e⟩⟩ := exists_functor_restrict S hq hg
  exact (hG'.isZero (hA hg)).of_iso (e.symm.app A)

/-- **The strata of a labelled space.** -/
theorem hasColourStrata_sheafTransport : HasColourStrata fun {Y Z} =>
    sheafTransport (ω := ω) (a := a) hq (Y := Y) (Z := Z) where
  nonempty_comp := nonempty_fibreTransport_comp hq (isStableCategory_fibreQCat ω a)
  isExact := isExactFunctor_sheafTransport S hq
  isEquivalence_pi' := isEquivalence_pi'_sheafTransport S hq
  exists_leftAdjoint hr _ _ hij _ _ hf := exists_leftAdjoint_sheafTransport S hq hr hij hf
  exists_rightAdjoint hr _ hf := exists_rightAdjoint_sheafTransport S hq hr hf
  isZero := isZero_of_sheafTransport S hq

end

end SatakeTheory

end
