import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepChains
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedCurveChains

/-!
# Chains on the curve from lifts of their first bundle

Let a chain on a curve for the second group of an isogeny have a part after its first modification
that comes from the first group.  If its bundle before this modification does so too, compatibly,
then the whole chain comes from the first group.

## Main results

* `MainEquivalence.exists_curveChain_of_startLift`: the lift of the chain, with its first bundle.
* `MainEquivalence.exists_hom_toCurveLifts_of_startLift`: such a pair of chains comes from a chain
  of the first group.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra DerivedGeometry LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  SatakeTheory.Tori SatakeTheory.HeckeKernel ModuleOperation
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

section Curves

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A map of the bundle at a cut is determined by one of its inverse image on the curve. -/
theorem exists_cutMap_of_sourceMap {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {P Q : GlobalChain.{u, w} X G} (f : GlobalChain.Hom P Q) (d : GlobalCut P.operation)
    {N : GlobalNode Q.operation} (h : d.1 ≤ N.lift f.operation)
    {Y Y' : Over (Spec (CommRingCat.of k))} {R : SchemeTorsor G Y'} {S : SchemeTorsor G Y}
    {y} (μ : MapOver y (P.cutBundle d.1 d.2).torsor R) {x : Y' ⟶ Y} (π : MapOver x R S)
    {g : N.domain Q.points ⟶ Y'} {r : MapOver g (Q.torsor N) R}
    (hμ : (sourceMap f d N h).hom ≫ μ.hom = r.hom) :
    ((f.torsor N).hom ≫ (P.restrict h).hom) ≫ (((toCutBundle P d).comp μ).comp π).hom =
      r.hom ≫ π.hom := by
  rw [← hμ, sourceMap_hom]
  simp only [MapOver.comp, Category.assoc]

variable {P Q : GlobalChain.{u, w} X (hopfGroup k H₁)} (T : InducedGlobalBundles φ P)
  (T' : InducedGlobalBundles φ Q) (f : GlobalChain.Hom P Q) {c : GlobalNode P.operation}
  {N : GlobalNode Q.operation} (h : c ≤ N.lift f.operation)

/-- The extension of a map of bundles to the induced ones, at a node of a part. -/
theorem mapTorsor_comp_mapAlong {Y : Over (Spec (CommRingCat.of k))}
    {S : SchemeTorsor (hopfGroup k H₁) Y} {S' : SchemeTorsor (hopfGroup k H₂) Y}
    (w : TorsorMapAlong φ S S') {y} (μ : MapOver y (P.torsor c) S) {g}
    (t : MapOver g (T'.torsor N) S')
    (hμ : (((f.torsor N).hom ≫ (P.restrict h).hom) ≫ μ.hom) ≫ w.hom = (T'.along N).hom ≫ t.hom) :
    ((InducedGlobalBundles.map T T' f).torsor N).hom ≫ (T.restrict h).hom ≫
      (mapAlong (T.along c) w μ).hom = t.hom := by
  refine hom_ext_along (T'.along N) (m := ((InducedGlobalBundles.map T T' f).torsor N).comp
    ((T.restrict h).comp (mapAlong (T.along c) w μ))) (n := t) (Eq.trans ?_ hμ)
  have h₁ := InducedGlobalBundles.along_mapTorsor T T' f N
  change (T'.along N).hom ≫ (InducedGlobalBundles.mapTorsor T T' f N).hom ≫ (T.restrict h).hom ≫
    (mapAlong (T.along c) w μ).hom = _
  rw [reassoc_of% h₁, ← reassoc_of% T.restrict_along h, hom_mapAlong, Category.assoc,
    Category.assoc]

/-- **The map of induced bundles at a cut** from a lift of the bundle of a second chain. -/
theorem exists_mapAt_cut {A : GlobalChain.{u, w} X (hopfGroup k H₂)}
    (t : GlobalChain.Hom A T'.chain) (d : GlobalCut P.operation) (hd : d.1 ≤ N.lift f.operation)
    {m n : GlobalNode A.operation} (hm : m ≤ N.lift t.operation) (hn : n ≤ m)
    (hn' : n ≤ N.lift t.operation) (hN : N ≤ N.lift (𝟙 Q.operation))
    {S : SchemeTorsor (hopfGroup k H₁) (m.domain A.points)}
    {g : N.domain Q.points ⟶ m.domain A.points} {s : MapOver g (Q.torsor N) S}
    (w : TorsorMapAlong φ S (A.torsor m))
    (h : s.hom ≫ w.hom = (T'.along N).hom ≫ (t.torsor N).hom ≫ (A.restrict hm).hom)
    {Y : Over (Spec (CommRingCat.of k))} {R : SchemeTorsor (hopfGroup k H₁) Y} {y}
    (μ : MapOver y (P.cutBundle d.1 d.2).torsor R) {x : Y ⟶ m.domain A.points} (π : MapOver x R S)
    {l : N.domain Q.points ⟶ Y} {r : MapOver l (Q.torsor N) R}
    (hμ : (sourceMap f d N hd).hom ≫ μ.hom = r.hom) (hr : r.hom ≫ π.hom = s.hom)
    {L : d.1.domain P.points ⟶ n.domain A.points}
    (hL : ((cutι P d ≫ y) ≫ x) ≫ GlobalNode.restrictDomain A.points hn = L) :
    ∃ M : MapOver L (T.torsor d.1) (A.torsor n),
      (((InducedGlobalBundles.map T T' f).torsor N).hom ≫ (T.restrict hd).hom) ≫ M.hom =
        (((GlobalChain.Hom.id T'.chain).torsor N).hom ≫ (T'.restrict hN).hom) ≫
          (t.torsor N).hom ≫ (A.restrict hn').hom := by
  let μ' := ((toCutBundle P d).comp μ).comp π
  have h₁ := mapTorsor_comp_mapAlong T T' f hd w μ' ((t.torsor N).comp (A.restrict hm))
    ((congrArg (· ≫ w.hom) ((exists_cutMap_of_sourceMap f d hd μ π hμ).trans hr)).trans h)
  have h₂ : ((GlobalChain.Hom.id T'.chain).torsor N).hom ≫ (T'.restrict hN).hom = 𝟙 _ :=
    (T'.restrict_trans hN (GlobalNode.lift_id N).le).trans (T'.restrict_refl N)
  refine ⟨(mapAlong (T.along d.1) w μ').compOver (A.restrict hn) hL, ?_⟩
  rw [h₂, Category.id_comp, ← A.restrict_trans hn hm]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine Eq.trans ?_ (congrArg (· ≫ (A.restrict hn).hom) h₁)
  simp only [Category.assoc]
  rfl

end Curves

/-- Lifts of a torsor along a map of groups move along isomorphisms. -/
theorem exists_along_of_isIso {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁]
    [CommRing H₂] [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {Z Y : Over (Spec (CommRingCat.of k))}
    {d : Z ⟶ Y} [IsIso d] {P : SchemeTorsor (hopfGroup k H₁) Z}
    {P' : SchemeTorsor (hopfGroup k H₂) Z} {T : SchemeTorsor (hopfGroup k H₂) Y}
    (p : TorsorMapAlong φ P P') (a : MapOver d P' T) :
    ∃ (S : SchemeTorsor (hopfGroup k H₁) Y) (s : MapOver d P S) (w : TorsorMapAlong φ S T),
      s.hom ≫ w.hom = p.hom ≫ a.hom := by
  let e := MapOver.ofPullback P (inv d)
  refine ⟨P.pullback (inv d), e.lift (MapOver.idMap P (f := 𝟙 Z) rfl) d (IsIso.hom_inv_id d),
    ⟨e.hom ≫ p.hom ≫ a.hom, ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, Category.assoc, a.isPullback.w, reassoc_of% p.hom_proj,
      reassoc_of% e.isPullback.w, IsIso.inv_hom_id, Category.comp_id]
  · rw [reassoc_of% e.act_hom, reassoc_of% p.act_hom, a.act_hom]
    simp only [comp_lift_assoc]
    simp
  · rw [← Category.assoc, MapOver.lift_hom_fst]
    exact Category.id_comp _

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁}

/-- Equal maps of torsors along a map of groups lie over the same map of bases. -/
theorem base_eq_of_along {Y Y' : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor (hopfGroup k H₁) Y} {P' : SchemeTorsor (hopfGroup k H₂) Y}
    {Q : SchemeTorsor (hopfGroup k H₁) Y'} {Q' : SchemeTorsor (hopfGroup k H₂) Y'} {f g : Y' ⟶ Y}
    {m : MapOver f Q P} {p : TorsorMapAlong φ P P'} {q : TorsorMapAlong φ Q Q'}
    {n : MapOver g Q' P'} (h : m.hom ≫ p.hom = q.hom ≫ n.hom) : f = g := by
  refine Q.cancel_proj ?_
  rw [← m.isPullback.w, ← p.hom_proj, ← Category.assoc, h, Category.assoc, n.isPullback.w,
    reassoc_of% q.hom_proj]

variable [IsAlgClosed k] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [IsAlgClosed k] [Algebra.FiniteType k H₂] in
/-- The inclusion of the part of the curve of a node followed by a map to that of a cut under it. -/
theorem domainι_comp_eq {A U : GlobalChain.{u, w} X (hopfGroup k H₂)} (t : GlobalChain.Hom A U)
    {N : GlobalNode U.operation} {m : GlobalNode A.operation} (h : m ≤ N.lift t.operation)
    {x : X ⊗ testScheme U.algebra ⟶ m.domain A.points}
    (hx : x ≫ domainι A.points m = X ◁ testHom t.map) :
    domainι U.points N ≫ x = GlobalChain.liftDomain t.operation t.map t.points_eq N ≫
      GlobalNode.restrictDomain A.points h := by
  refine graphsComplement.hom_ext ?_
  change (domainι U.points N ≫ x) ≫ domainι A.points m = (_ ≫ _) ≫ domainι A.points m
  rw [Category.assoc, Category.assoc, hx, restrictDomain_domainι, liftDomain_ι]

/-- A map to the image of a chain over a whole from one to the image of its part and a lift of the
first bundle. -/
theorem exists_hom_of_startLift {A : GlobalChain.{u, u + 1} X (hopfGroup k H₂)}
    {P Q : GlobalChain.{u, u + 1} X (hopfGroup k H₁)} {f : GlobalChain.Hom P Q}
    (hf : IsNodeExtension f.operation) (ha : P.algebra = Q.algebra) (hfm : f.map = eqToHom ha)
    {t : GlobalChain.Hom A (inducedGlobal φ Q).chain} (hA : A.operation = P.operation)
    (ht' : eqToHom hA ≫ f.operation = t.operation) {N : GlobalNode Q.operation}
    {m : GlobalNode A.operation} (hm : m.inputs = ∅) (hm' : m.punctured = ∅)
    (hle : m ≤ N.lift t.operation) {S : SchemeTorsor (hopfGroup k H₁) (m.domain A.points)}
    {g : N.domain Q.points ⟶ m.domain A.points} (s : MapOver g (Q.torsor N) S)
    (w : TorsorMapAlong φ S (A.torsor m))
    (h : s.hom ≫ w.hom = ((inducedGlobal φ Q).along N).hom ≫ (t.torsor N).hom ≫
      (A.restrict hle).hom)
    {d : GlobalCut P.operation} (hd : d = GlobalCut.start P.operation)
    (hle' : d.1 ≤ N.lift f.operation) {x : X ⊗ testScheme Q.algebra ⟶ m.domain A.points}
    (hx : x ≫ domainι A.points m = X ◁ testHom t.map)
    {R : SchemeTorsor (hopfGroup k H₁) (X ⊗ testScheme Q.algebra)} (π : MapOver x R S)
    {l} {r : MapOver l (Q.torsor N) R} (hr : r.hom ≫ π.hom = s.hom)
    (μ : MapOver (X ◁ testHom (eqToHom ha.symm)) (P.cutBundle d.1 d.2).torsor R)
    (hμ : (sourceMap f d N hle').hom ≫ μ.hom = r.hom) :
    ∃ χ : GlobalChain.Hom A (inducedGlobal φ P).chain, χ.operation = eqToHom hA ∧
      χ.map = t.map ≫ eqToHom ha.symm ∧
        χ.comp (InducedGlobalBundles.map (inducedGlobal φ P) (inducedGlobal φ Q) f) = t := by
  let f' := InducedGlobalBundles.map (inducedGlobal φ P) (inducedGlobal φ Q) f
  let e : A.operation ⟶ (inducedGlobal φ P).chain.operation := eqToHom hA
  let ψ : A.algebra ⟶ (inducedGlobal φ P).chain.algebra := t.map ≫ eqToHom ha.symm
  have hi : IsIso f'.map := (congrArg IsIso hfm).mpr inferInstance
  have key := exists_chainHom_of_comp t f' (GlobalChain.Hom.id _) (e := e) (ψ := ψ)
    hf (ht'.trans (Category.comp_id _).symm)
    ((congrArg (ψ ≫ ·) hfm).trans ((Category.assoc _ _ _).trans (congrArg (t.map ≫ ·)
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _))))) fun c hc hp => ?_
  · obtain ⟨χ, hχo, hψ, hχ⟩ := key
    exact ⟨χ, hχo, hψ, hχ.trans (GlobalChain.Hom.comp_id t)⟩
  obtain rfl : c = d := ((hf.exists_cut_lift_or_start c).resolve_left fun ⟨c', hc'⟩ =>
    hc c'.1 (congrArg Subtype.val hc').symm).1.trans hd.symm
  have hn : c.1.lift e = m := GlobalNode.ext
    ((inputs_lift_eqToHom _ (congrArg (·.1.inputs) hd)).trans hm.symm)
    ((congrArg (labelMap e '' ·) c.2).trans ((Set.image_empty _).trans hm'.symm))
  have hb : ((cutι P c ≫ X ◁ testHom (eqToHom ha.symm)) ≫ x) ≫
      GlobalNode.restrictDomain A.points hn.le = GlobalChain.liftDomain e ψ hp c.1 := by
    refine graphsComplement.hom_ext (Eq.trans ?_ (GlobalNode.domainHom_ι ..).symm)
    refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (restrictDomain_domainι A.points hn.le))).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hx).trans ((Category.assoc _ _ _).trans
      (congrArg (domainι P.points c.1 ≫ ·) ?_)))
    exact (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (X ◁ ·) (PuncturedDiscData.testHom_comp _ _).symm)
  have hN' : N ≤ N.lift (𝟙 Q.operation) := (GlobalNode.lift_id _).ge
  obtain ⟨M, hM⟩ := exists_mapAt_cut (inducedGlobal φ P) (inducedGlobal φ Q) f t c hle' hle hn.le
    (hn.le.trans hle) hN' w h μ π hμ hr hb
  exact ⟨N, hle', N, hN', hn.le.trans hle, M, hM⟩

/-- **A chain lifts along a map of groups** if a part after its first modification and its first
bundle do so, compatibly. -/
theorem exists_curveChain_of_startLift {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ}
    (ho : IsNodeExtension o) {N : GlobalNode σ} (hN : IsLeastOverStart o N)
    {A : GlobalChain.{u, u + 1} X (hopfGroup k H₂)} (hA : A.operation = ρ)
    (Q : (curveFibre X (hopfGroup k H₁) σ).obj)
    (t : GlobalChain.Hom A (inducedGlobal φ Q.1).chain) (ht : IsIso t.map)
    (ht' : t.operation = eqToHom hA ≫ o ≫ eqToHom (operation_eq Q).symm)
    {m : GlobalNode A.operation} (hm : m.inputs = ∅) (hm' : m.punctured = ∅)
    (hle : m ≤ (nodeAt Q N).lift t.operation)
    {S : SchemeTorsor (hopfGroup k H₁) (m.domain A.points)}
    {g : (nodeAt Q N).domain Q.1.points ⟶ m.domain A.points}
    (s : MapOver g (Q.1.torsor (nodeAt Q N)) S) (w : TorsorMapAlong φ S (A.torsor m))
    (h : s.hom ≫ w.hom = ((inducedGlobal φ Q.1).along (nodeAt Q N)).hom ≫
      (t.torsor (nodeAt Q N)).hom ≫ (A.restrict hle).hom) :
    ∃ (P : (curveFibre X (hopfGroup k H₁) ρ).obj) (f : P.1 ⟶ Q.1)
      (χ : A ⟶ (globalChainFunctor φ X).obj P.1)
      (b : X ⊗ testScheme P.1.algebra ⟶ m.domain A.points)
      (_ : MapOver b ((cutFunctor (GlobalCut.start ρ)).obj P).torsor S),
      GlobalChain.Hom.operation χ = eqToHom (hA.trans (operation_eq P).symm) ∧
        IsIso (GlobalChain.Hom.map χ) ∧ χ ≫ (globalChainFunctor φ X).map f = t ∧
          b ≫ domainι A.points m = X ◁ testHom (GlobalChain.Hom.map χ) := by
  have := GlobalNode.isIso_ι A.points hm'
  let x : X ⊗ testScheme Q.1.algebra ⟶ m.domain A.points :=
    X ◁ testHom t.map ≫ inv (domainι A.points m)
  have hx' : x ≫ domainι A.points m = X ◁ testHom t.map := by simp [x]
  have hx : domainι Q.1.points (nodeAt Q N) ≫ x = g := (domainι_comp_eq t hle hx').trans
    (base_eq_of_along (n := (t.torsor (nodeAt Q N)).comp (A.restrict hle)) h).symm
  obtain ⟨a, ha, f, hf, μ, hfm, hμ⟩ := exists_chain_over_node ho hN Q (S.pullback x)
    ((MapOver.ofPullback S x).lift s _ hx)
  obtain ⟨χ, hχo, hψ, hχ⟩ := exists_hom_of_startLift
    ((congrArg IsNodeExtension hf).mpr (ho.conj (operation_eq a) (operation_eq Q).symm)) ha hfm
    (hA.trans (operation_eq a).symm) ((congrArg (_ ≫ ·) hf).trans
      ((eqToHom_trans_assoc _ _ _).trans ht'.symm)) hm hm' hle s w h
    (d := cutAt a (GlobalCut.start ρ)) (start_lift_eqToHom (operation_eq a))
    (wholeStart_le_lift f hf hN.start_le) hx'
    (MapOver.ofPullback S x) (MapOver.lift_hom_fst (MapOver.ofPullback S x) s _ hx) μ hμ
  refine ⟨a, f, χ, _, μ.comp (MapOver.ofPullback S x), hχo, (congrArg IsIso hψ).mpr inferInstance,
    hχ, (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hx').trans
      ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (X ◁ ·)
        ((PuncturedDiscData.testHom_comp _ _).symm.trans (congrArg testHom hψ.symm)))))⟩

/-- A chain with compatible lifts of a part and of its first bundle lifts. -/
theorem exists_chain_of_startLift {ρ σ : ModuleOperation.{u + 1}} {o : ρ ⟶ σ}
    (ho : IsNodeExtension o) {N : GlobalNode σ} (hN : IsLeastOverStart o N)
    {A : GlobalChain.{u, u + 1} X (hopfGroup k H₂)} (hA : A.operation = ρ)
    (Q : (curveFibre X (hopfGroup k H₁) σ).obj)
    (t : GlobalChain.Hom A (inducedGlobal φ Q.1).chain) (ht : IsIso t.map)
    (ht' : t.operation = eqToHom hA ≫ o ≫ eqToHom (operation_eq Q).symm)
    {m : GlobalNode A.operation} (hm : m.inputs = ∅) (hm' : m.punctured = ∅)
    (hle : m ≤ (nodeAt Q N).lift t.operation)
    {S : SchemeTorsor (hopfGroup k H₁) (m.domain A.points)}
    {g : (nodeAt Q N).domain Q.1.points ⟶ m.domain A.points}
    (s : MapOver g (Q.1.torsor (nodeAt Q N)) S) (w : TorsorMapAlong φ S (A.torsor m))
    (h : s.hom ≫ w.hom = ((inducedGlobal φ Q.1).along (nodeAt Q N)).hom ≫
      (t.torsor (nodeAt Q N)).hom ≫ (A.restrict hle).hom) :
    ∃ (P : GlobalChain.{u, u + 1} X (hopfGroup k H₁)) (hP : P.operation = ρ) (f : P ⟶ Q.1)
      (χ : A ⟶ (globalChainFunctor φ X).obj P),
      GlobalChain.Hom.operation χ = eqToHom (hA.trans hP.symm) ∧ IsIso (GlobalChain.Hom.map χ) ∧
        χ ≫ (globalChainFunctor φ X).map f = t :=
  let ⟨P, f, χ, _, _, h₁, h₂, h₃, _⟩ :=
    exists_curveChain_of_startLift ho hN hA Q t ht ht' hm hm' hle s w h
  ⟨P.1, operation_eq P, f, χ, h₁, h₂, h₃⟩

/-- **A chain on the curve with a lift of its part lifts** if its bundle before the first
modification does, compatibly. -/
theorem exists_hom_toCurveLifts_of_startLift {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
    {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
    (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {ρ σ : ModuleOperation.{u + 1}}
    {o : ρ ⟶ σ} (ho : IsNodeExtension o) {N : GlobalNode σ} (hN : IsLeastOverStart o N)
    {b : (curveLifts i o).obj}
    {m : GlobalNode b.fst.1.chain.operation} (hm : m.inputs = ∅) (hm' : m.punctured = ∅)
    {n : GlobalNode b.snd.1.chain.operation} (hn : n = nodeAt ((forgetCurveRoots L₁ σ).obj b.snd) N)
    (hle : m ≤ n.lift (RootedGlobalChain.Hom.chain (curveOuterMap b)).operation)
    {S : SchemeTorsor (hopfGroup k H₁) (m.domain b.fst.1.chain.points)}
    {g : n.domain b.snd.1.chain.points ⟶ m.domain b.fst.1.chain.points}
    (s : MapOver g (b.snd.1.chain.torsor n) S) (w : TorsorMapAlong φ S (b.fst.1.chain.torsor m))
    (h : s.hom ≫ w.hom = ((inducedGlobal φ b.snd.1.chain).along n).hom ≫
      ((RootedGlobalChain.Hom.chain (curveOuterMap b)).torsor n).hom ≫
        (b.fst.1.chain.restrict hle).hom) :
    ∃ (y : (rootedCurveFibre L₁ ρ).obj) (f : b.fst.1.chain.algebra ⟶ y.1.chain.algebra)
      (g : X ⊗ testScheme y.1.chain.algebra ⟶ m.domain b.fst.1.chain.points)
      (_ : MapOver g
        ((cutFunctor (GlobalCut.start ρ)).obj ((forgetCurveRoots L₁ ρ).obj y)).torsor S),
      IsIso f ∧ Nonempty (b ⟶ (toCurveLifts i o).obj y) ∧
        g ≫ domainι b.fst.1.chain.points m = X ◁ testHom f := by
  subst hn
  obtain ⟨P, f, χ, g, μ, hχo, hχm, hχ, hg⟩ := exists_curveChain_of_startLift ho hN
    (A := b.fst.1.chain) b.fst.2 ((forgetCurveRoots L₁ σ).obj b.snd)
    (RootedGlobalChain.Hom.chain (curveOuterMap b)) (isIso_map_curveOuterMap i b)
    (operation_curveOuterMap i b) hm hm' hle s w h
  obtain ⟨P, hP⟩ := P
  obtain ⟨y, rfl, l⟩ := exists_hom_toCurveLifts_of_curveChain i hP f χ hχo hχm hχ
  exact ⟨y, GlobalChain.Hom.map χ, g, μ, hχm, l, hg⟩

end MainEquivalence
