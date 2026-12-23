import Canon.Lemmas.MainEquivalence.Isogeny.LastParts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.InducedPairs
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.StartLifts
import Canon.Lemmas.MainEquivalence.Parabolic.ReducedSources

/-!
# Chains on the curve whose first bundle reduces

A chain on the curve by which one colour acts, with a lift of its last bundle along a homomorphism
of groups, is a modification of the image of this lift. If the source of the modification has a
reduction to the first group that agrees with the lift off the points, then the chain comes from
one of the first group.

## Main definitions

* `MainEquivalence.outerSlice`: the chain over the image of the lift.
* `MainEquivalence.liftedModification`: its modification.
* `MainEquivalence.lastLift`, with `MainEquivalence.lastAlong`: the lift of the last bundle.

## Main results

* `MainEquivalence.exists_startLift_of_reducesTo`: a lift of the bundle before a modification.
* `MainEquivalence.exists_hom_toCurveLifts_of_reducesTo`: such a chain lifts, with its first bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.Tori ModuleOperation
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.HeckeKernel (toCommon)

namespace MainEquivalence

/-- The faces of a diagram with one edge reversed. -/
theorem comp_eq_of_faces {C : Type*} [Category* C] {N Q S₀ S A R B P T : C} {v : N ⟶ Q}
    {o : Q ⟶ S₀} {s : S₀ ⟶ S} {w : S ⟶ A} {w₀ : S₀ ⟶ R} {m : R ⟶ B} {p : B ⟶ A} {u : Q ⟶ P}
    {f : P ⟶ R} {t₁ : P ⟶ T} {b : T ⟶ B} {t₀ : Q ⟶ N} {l : N ⟶ T} {r : T ⟶ A}
    (hs : s ≫ w = w₀ ≫ m ≫ p) (h₀ : o ≫ w₀ = u ≫ f) (hf : f ≫ m = t₁ ≫ b)
    (ht : t₀ ≫ l = u ≫ t₁) (hv : v ≫ t₀ = 𝟙 N) (hb : b ≫ p = r) : ((v ≫ o) ≫ s) ≫ w = l ≫ r := by
  rw [Category.assoc, Category.assoc, hs, reassoc_of% h₀, reassoc_of% hf, ← reassoc_of% ht,
    reassoc_of% hv, hb]

section Bottom

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {P Q : GlobalChain.{u, u + 1} X (hopfGroup k H₁)} (T : InducedGlobalBundles φ P)
  (T' : InducedGlobalBundles φ Q) (f : GlobalChain.Hom P Q)

/-- The maps from a node of a part to a cut commute with the maps to induced bundles. -/
theorem along_sourceMap (c : GlobalCut P.operation) (N : GlobalNode Q.operation)
    (h : c.1 ≤ N.lift f.operation) :
    (T'.along N).hom ≫ (sourceMap (T.map T' f) c N h).hom =
      (sourceMap f c N h).hom ≫ (T.cutAlong c).hom := by
  have h₁ := sourceMap_hom_fst (T.map T' f) c N h
  have h₂ := sourceMap_hom_fst f c N h
  have h₃ : (P.torsor c.1).pullbackFst (c.1.wholeCurve P.points c.2) ≫ (T.along c.1).hom =
      (T.cutAlong c).hom ≫ (T.chain.torsor c.1).pullbackFst (c.1.wholeCurve T.chain.points c.2) :=
    (T.along c.1).pullback_hom_pullbackFst _
  refine ((T.chain.torsor c.1).isPullback_pullbackFst
    (c.1.wholeCurve T.chain.points c.2)).hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (Eq.trans ?_
      ((congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm)))
    refine Eq.trans ?_ ((congrArg (· ≫ _) h₂.symm).trans (Category.assoc _ _ _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (T.along_mapTorsor T' f N)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (T.restrict_along h).symm).trans
        (Category.assoc _ _ _).symm)))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (sourceMap (T.map T' f) c N h).isPullback.w).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (T'.along N).hom_proj).trans ((sourceMap f c N h).isPullback.w.symm.trans
          ((congrArg (_ ≫ ·) (T.cutAlong c).hom_proj.symm).trans (Category.assoc _ _ _).symm)))))

variable {A : GlobalChain.{u, u + 1} X (hopfGroup k H₂)} (t : GlobalChain.Hom A T'.chain)
  [IsIso t.map] {c : GlobalCut P.operation} {d : GlobalCut A.operation} {N : GlobalNode Q.operation}
  (h₁ : c.1 ≤ N.lift f.operation) (h₂ : d.1 ≤ N.lift t.operation) {I : Type u} [Fintype I]
  {x : I → (testScheme P.algebra ⟶ X)} (ψ : P.algebra ⟶ A.algebra) (hψ : ψ ≫ t.map = f.map)
  (hN : ∀ i ∈ N.punctured, ∃ j : I, testHom (inv t.map) ≫ Q.points i = paramTuple x ψ.hom j)

/-- **A lift of the bundle before a modification** from a reduction of its source. -/
theorem exists_startLift_of_reducesTo
    (hN' : ∀ j : I, ∃ i ∈ N.punctured, testHom (inv t.map) ≫ Q.points i = paramTuple x ψ.hom j)
    {M : Modification A.algebra x (T.chain.cutBundle c.1 c.2).torsor}
    {S₀ : SchemeTorsor (hopfGroup k H₁) (X ⊗ (Spec (.of A.algebra)).asOver (Spec (.of k)))}
    (hM : ReducesTo (T.cutAlong c) M S₀) (e : Modification.IsPush (AlgHom.id k A.algebra)
      (bottomModification t (T.map T' f) d c N h₁ h₂ ψ hψ x hN) M) :
    ∃ (S : SchemeTorsor (hopfGroup k H₁) (d.1.domain A.points))
      (g : N.domain Q.points ⟶ d.1.domain A.points) (s : MapOver g (Q.torsor N) S)
      (w : TorsorMapAlong φ S (A.torsor d.1)) (_ : MapOver (d.1.wholeCurve A.points d.2) S₀ S),
        s.hom ≫ w.hom = (T'.along N).hom ≫ (t.torsor N).hom ≫ (A.restrict h₂).hom := by
  obtain ⟨μ, R, off⟩ := M
  obtain ⟨o, w₀, h₀⟩ := hM
  obtain ⟨hμ, m, hm⟩ := e
  obtain rfl : ψ.hom = μ := hμ
  let a₀ : graphsComplement (paramTuple x ψ.hom) ⟶ N.domain Q.points :=
    offToDomain N Q.points (inv t.map) ψ x hN
  have : IsIso a₀ := isIso_offToDomain N Q.points (inv t.map) ψ x hN hN'
  have ha : a₀ ≫ sourceBase f c N = offToBase x ψ.hom :=
    bottomDomain_toBase t (T.map T' f) d c N ψ hψ x hN
  let T₀ : MapOver a₀ ((P.cutBundle c.1 c.2).torsor.pullback (offToBase x ψ.hom)) (Q.torsor N) :=
    toCommon (sourceMap f c N h₁) ha
  have hT := toCommon_along ha (T'.along N) (T.cutAlong c) (along_sourceMap T T' f c N h₁)
  let a : MapOver (d.1.wholeCurve A.points d.2) R (A.torsor d.1) :=
    m.compOver (MapOver.ofPullback _ _) ((congrArg (· ≫ _)
      Modification.whiskerLeft_algHomEquivSpec_id).trans (Category.id_comp _))
  have : IsIso (domainι A.points d.1) := GlobalNode.isIso_ι A.points d.2
  have hd : IsIso (d.1.wholeCurve A.points d.2) := IsIso.inv_isIso
  obtain ⟨S, s, w, hs⟩ := @exists_along_of_isIso _ _ _ _ _ _ _ _ _ _ _ _ hd _ _ _ w₀ a
  exact ⟨S, _, ((invOver T₀).comp o).comp s, w, s, comp_eq_of_faces hs h₀ (hm.trans
    ((congrArg (· ≫ _) (Modification.offMap_id _)).trans (Category.id_comp _))) hT
      (MapOver.lift_hom_fst _ _ _ _) (sourceMap_hom_fst t d N h₂)⟩

end Bottom

/-- The modification of a point and that of a chain under it. -/
theorem isPush_stepModification_of_hom {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ρ σ : ModuleOperation.{u + 1}}
    {o : ρ ⟶ σ} {N : GlobalNode σ} {v : (curveFibre X G σ).obj} (hN : N.inputs = ∅)
    (hN' : (GlobalCut.start ρ).1 ≤ N.lift o) (y : (sliceTotal (curveTransport X G o) v).obj)
    {W U : GlobalChain.{u, u + 1} X G} (e : GlobalChain.Hom (stepChain y).1 W)
    (j : GlobalChain.Hom ((curveTransport X G o).obj (stepChain y)).1 U) (f : GlobalChain.Hom W U)
    [IsIso f.map] {d : GlobalCut W.operation} {M : GlobalNode U.operation}
    {g : GlobalChain.Hom v.1 U} (h₁ : (cutAt v (GlobalCut.start σ)).1 ≤ M.lift g.operation)
    (h₂ : d.1 ≤ M.lift f.operation) (ψ : v.1.algebra ⟶ W.algebra) (hψ : ψ ≫ f.map = g.map)
    (hM : ∀ i ∈ M.punctured, ∃ j, testHom (inv f.map) ≫ U.points i =
      paramTuple (stepPoints N v) ψ.hom j)
    (hd : (cutAt (stepChain y) (GlobalCut.start ρ)).1 ≤ d.1.lift e.operation)
    (hNM : nodeAt ((curveTransport X G o).obj (stepChain y)) N ≤ M.lift j.operation)
    (hj : GlobalChain.Hom.comp e f = GlobalChain.Hom.comp (stepSource y) j)
    (hg : GlobalChain.Hom.comp (stepTarget y).1 j = g) :
    Modification.IsPush e.map.hom (stepModification hN hN' y)
      (bottomModification f g d (cutAt v (GlobalCut.start σ)) M h₁ h₂ ψ hψ (stepPoints N v) hM) :=
  isPush_bottomModification e j f hd hNM hj hg (congrArg CommAlgCat.Hom.hom
    ((cancel_mono f.map).1 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (congrArg GlobalChain.Hom.map hj)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ j.map) (stepParam_comp y)).trans
          ((congrArg GlobalChain.Hom.map hg).trans hψ.symm)))))))

section Chains

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))} {ρ σ : ModuleOperation.{u + 1}}
  {o : ρ ⟶ σ}

/-- A chain with a lift of a part, without its roots, as a chain over the image of the lift. -/
def outerSlice (b : (curveLifts i o).obj) : (sliceTotal (curveTransport X (hopfGroup k H₂) o)
    ((forgetCurveRoots L₂ σ).obj ((curveFibreMap i σ).obj b.snd))).obj :=
  ⟨((toRootedTarget o).obj b.fst).fst,
    (forgetCurveRoots L₂ σ).map b.iso.inv ≫ ((toRootedTarget o).obj b.fst).iso.inv⟩

/-- The first bundle of a chain as a modification of the image of the lift of the last one. -/
abbrev liftedModification (b : (curveLifts i (toLastPart ρ)).obj) :=
  stepModification (N := reachedNode ρ) rfl (isLeastOverStart_reachedNode ρ).start_le
    (outerSlice b)

/-- The lift of the last bundle. -/
abbrev lastLift (b : (curveLifts i (toLastPart ρ)).obj) : BunPoint X (hopfGroup k H₁) :=
  (cutFunctor (GlobalCut.start _)).obj ((forgetCurveRoots L₁ _).obj b.snd)

/-- The map of the lift of the last bundle to its image. -/
abbrev lastAlong (b : (curveLifts i (toLastPart ρ)).obj) : TorsorMapAlong φ (lastLift b).torsor
    (stepBundle ((forgetCurveRoots L₂ _).obj ((curveFibreMap i _).obj b.snd))).torsor :=
  cutWholeAlong (GlobalCut.start _) b.snd

/-- The maps from chains to the images of the lifts of their parts are natural. -/
theorem curveOuterMap_naturality {a b : (curveLifts i o).obj} (n : a ⟶ b) :
    n.fst.1 ≫ curveOuterMap b = curveOuterMap a ≫ (rootedGlobalFunctor X i).map n.snd.1 := by
  have h := (existsUnique_transportMap (rootedCurveBase L₂) (rootedCurveBase_exists_lift L₂)
    (rootedCurveBase_existsUnique_factor L₂) o n.fst).choose_spec.1.2
  have h' : ((rootedCurveTransport L₂ o).map n.fst).1 ≫ b.iso.hom.1 =
    a.iso.hom.1 ≫ (rootedGlobalFunctor X i).map n.snd.1 := congrArg Subtype.val n.w
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.iso.hom.1) h.symm).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)

/-- A chain maps to the image of the lift of its part through the transport. -/
theorem exists_comp_stepSource_eq (b : (curveLifts i o).obj) :
    ∃ κ : (curveTransport X (hopfGroup k H₂) o).obj (stepChain (outerSlice b)) ⟶
        (forgetCurveRoots L₂ σ).obj ((curveFibreMap i σ).obj b.snd),
      (outerSlice b).2 ≫ κ = 𝟙 _ ∧ GlobalChain.Hom.comp (stepSource (outerSlice b)) κ.1 =
        RootedGlobalChain.Hom.chain (curveOuterMap b) := by
  let y := (toRootedTarget o).obj b.fst
  let j := (forgetCurveRoots L₂ σ).mapIso b.iso
  let θ := fibreTransportApp (RootedGlobalChain.toChain L₂) (𝟭 _) rfl
    (rootedCurveBase_exists_lift L₂) curveBase_exists_lift curveBase_existsUnique_factor o b.fst
  have hθ : θ.hom.1 ≫ θ.inv.1 = 𝟙 _ := congrArg Subtype.val θ.hom_inv_id
  have h := (fibreTransportApp_spec (RootedGlobalChain.toChain L₂) (𝟭 _) rfl
    (rootedCurveBase_exists_lift L₂) curveBase_exists_lift curveBase_existsUnique_factor o b.fst).2
  exact ⟨y.iso.hom ≫ j.hom, (Category.assoc _ _ _).trans ((congrArg (j.inv ≫ ·)
    (y.iso.inv_hom_id_assoc j.hom)).trans j.inv_hom_id),
      (congrArg (· ≫ θ.inv.1 ≫ j.hom.1) h.symm).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ j.hom.1) hθ).trans (Category.id_comp _)))))⟩

/-- **A chain whose modification reduces** to the group of the lift of its last bundle lifts, with
this reduction of its first bundle. -/
theorem exists_hom_toCurveLifts_of_reducesTo [IsAlgClosed k] (hρ : (actingInputs ρ).Subsingleton)
    {a b : (curveLifts i (toLastPart ρ)).obj} (n : a ⟶ b)
    (hb : Nontrivial ((curveLifts i (toLastPart ρ)).p.obj b))
    {M : Modification ((curveLifts i (toLastPart ρ)).p.obj b) (stepPoints (reachedNode ρ) _) _}
    (hM : (liftedModification a).IsPush ((curveLifts i (toLastPart ρ)).p.map n).hom M)
    {S : SchemeTorsor (hopfGroup k H₁)
      (X ⊗ (Spec (.of ((curveLifts i (toLastPart ρ)).p.obj b))).asOver (Spec (.of k)))}
    (h : ReducesTo (lastAlong a) M S) :
    ∃ y : (rootedCurveFibre L₁ ρ).obj, Nontrivial ((rootedCurveFibre L₁ ρ).p.obj y) ∧
      Nonempty (b ⟶ (toCurveLifts i (toLastPart ρ)).obj y) ∧
      Nonempty ((⟨.of k ((curveLifts i (toLastPart ρ)).p.obj b), S⟩ : BunPoint X (hopfGroup k H₁)) ⟶
        (cutFunctor (GlobalCut.start ρ)).obj ((forgetCurveRoots L₁ ρ).obj y)) := by
  let P := (forgetCurveRoots L₁ _).obj a.snd
  let Q := (forgetCurveRoots L₁ _).obj b.snd
  let N := nodeAt Q (reachedNode ρ)
  let f : P ⟶ Q := (forgetCurveRoots L₁ _).map n.snd
  let f' := (inducedGlobal φ P.1).map (inducedGlobal φ Q.1) f.1
  let t : GlobalChain.Hom b.fst.1.chain (inducedGlobal φ Q.1).chain :=
    RootedGlobalChain.Hom.chain (curveOuterMap b)
  have ht : IsIso t.map := isIso_map_curveOuterMap i b
  let B := (forgetCurveRoots L₂ _).obj b.fst
  let d := cutAt B (GlobalCut.start ρ)
  have hl := nodeAt_lift f (reachedNode ρ)
  have h₁ : (cutAt P (GlobalCut.start _)).1 ≤ N.lift f'.operation := cutStart_le_lift f rfl
  have h₂ : d.1 ≤ N.lift t.operation := wholeStart_le_lift (a := B)
    (b := (forgetCurveRoots L₂ _).obj ((curveFibreMap i _).obj b.snd)) t
      (operation_curveOuterMap i b) (isLeastOverStart_reachedNode ρ).start_le
  -- the points of the modification are the punctured ones
  let ψ : P.1.algebra ⟶ b.fst.1.chain.algebra := GlobalChain.Hom.map f.1 ≫ inv t.map
  have hψ : ψ ≫ t.map = GlobalChain.Hom.map f.1 := by simp [ψ]
  let x := stepPoints (reachedNode ρ) ((forgetCurveRoots L₂ _).obj ((curveFibreMap i _).obj a.snd))
  have hx (i) : testHom (inv t.map) ≫ Q.1.points i =
      algHomEquivSpec ψ.hom ≫ P.1.points (labelMap (GlobalChain.Hom.operation f.1) i) := by
    rw [f.1.points_eq i, ← Category.assoc, ← PuncturedDiscData.testHom_comp]
    exact congrArg (· ≫ _) (algHomEquivSpec_eq_testHom ψ).symm
  have hN (i) (hi : i ∈ N.punctured) :
      ∃ j, testHom (inv t.map) ≫ Q.1.points i = paramTuple x ψ.hom j :=
    ⟨⟨⟨_, hl ▸ ⟨i, hi, rfl⟩⟩⟩, hx i⟩
  have hN' (j) : ∃ i ∈ N.punctured, testHom (inv t.map) ≫ Q.1.points i = paramTuple x ψ.hom j := by
    obtain ⟨i, hi, hj⟩ : j.down.1 ∈ (N.lift (GlobalChain.Hom.operation f.1)).punctured :=
      hl ▸ j.down.2
    exact ⟨i, hi, (hx i).trans (congrArg (_ ≫ P.1.points ·) hj)⟩
  -- the modification is that of the chain over the image of its lift
  obtain ⟨κ, hκ, hκ'⟩ := exists_comp_stepSource_eq a
  let j : GlobalChain.Hom ((curveTransport X (hopfGroup k H₂) _).obj
    (stepChain (outerSlice a))).1 (inducedGlobal φ Q.1).chain := GlobalChain.Hom.comp κ.1 f'
  have e := isPush_stepModification_of_hom (M := N) (d := d) (g := f') rfl
    (isLeastOverStart_reachedNode ρ).start_le (outerSlice a) n.fst.1.chain j t h₁ h₂ ψ hψ hN
    (congrArg Subtype.val (cutAt_lift ((forgetCurveRoots L₂ _).map n.fst) (GlobalCut.start ρ))).le
    (nodeAt_lift (κ ≫ (forgetCurveRoots L₂ _).map ((curveFibreMap i _).map n.snd))
      (reachedNode ρ)).le
    ((congrArg RootedGlobalChain.Hom.chain (curveOuterMap_naturality n)).trans
      ((congrArg (GlobalChain.Hom.comp · _) hκ'.symm).trans
        (Category.assoc (obj := GlobalChain.{u, u + 1} X (hopfGroup k H₂)) _ _ _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (congrArg Subtype.val hκ)).trans
      (Category.id_comp _)))
  obtain ⟨S', g, s, w, r, hs⟩ := exists_startLift_of_reducesTo (inducedGlobal φ P.1)
    (inducedGlobal φ Q.1) f.1 t h₁ h₂ ψ hψ hN hN' h (e.unique hM)
  obtain ⟨y, q, g', μ, hq, l, hg⟩ := exists_hom_toCurveLifts_of_startLift i
    (isNodeExtension_toLastPart ρ hρ) (isLeastOverStart_reachedNode ρ) (m := d.1)
    (inputs_lift_eqToHom (operation_eq B) rfl) d.2 rfl h₂ s w hs
  have hb' : Nontrivial b.fst.1.chain.algebra := hb
  have : IsIso (domainι b.fst.1.chain.points d.1) := GlobalNode.isIso_ι b.fst.1.chain.points d.2
  have hd : IsIso (d.1.wholeCurve b.fst.1.chain.points d.2) := IsIso.inv_isIso
  exact ⟨y, (CommAlgCat.algEquivOfIso (asIso q)).symm.toEquiv.nontrivial, l,
    ⟨q, μ.compOver (invOver r) ((congrArg (g' ≫ ·) (IsIso.inv_eq_of_hom_inv_id
      (GlobalNode.wholeCurve_ι b.fst.1.chain.points d.1 d.2))).trans hg)⟩⟩

/-- Such a chain has a point in the image of the chains of the first group. -/
theorem not_mem_pointsOff_of_reducesAlong [IsAlgClosed k] (hρ : (actingInputs ρ).Subsingleton)
    {a b : (curveLifts i (toLastPart ρ)).obj} (n : a ⟶ b)
    (hb : Nontrivial ((curveLifts i (toLastPart ρ)).p.obj b))
    {M : Modification ((curveLifts i (toLastPart ρ)).p.obj b) (stepPoints (reachedNode ρ) _) _}
    (hM : (liftedModification a).IsPush ((curveLifts i (toLastPart ρ)).p.map n).hom M)
    (h : ReducesAlong (lastAlong a) M) : b ∉ pointsOff (toCurveLifts i (toLastPart ρ)) := by
  obtain ⟨S, h⟩ := h
  obtain ⟨y, hy, ⟨l⟩, -⟩ := exists_hom_toCurveLifts_of_reducesTo hρ n hb hM h
  exact not_mem_pointsOff_of_hom l hy

end Chains

end MainEquivalence
