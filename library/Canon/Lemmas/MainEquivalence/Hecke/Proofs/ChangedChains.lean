import Canon.Lemmas.MainEquivalence.Hecke.ChangedBundles
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PairCrystal

/-!
# Chains from a root of a changed bundle

Let one colour act, and let a loop change the last bundle of its chains into another bundle at the
point of the colour.  Then every square root over the changed bundle is the root of the first bundle
of a chain with roots.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 1.4.

## Main results

* `SatakeTheory.MainEquivalence.exists_chain_of_modification`: chains from modifications.
* `SatakeTheory.MainEquivalence.exists_chain_of_isChangedBy`: chains from loops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.ModuleOperation
open SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.OpenWindow

/-- A point under an image of a morphism of prestacks is isomorphic to an image. -/
theorem DerivedGeometry.ClassicalPrestack.exists_hom_obj_of_hom {k : Type u} [CommRing k]
    {W W' : ClassicalPrestack k} (F : W.toBasedCategory ⥤ᵇ W'.toBasedCategory) {A : W.obj}
    {Q : W'.obj} (r : F.obj A ⟶ Q) :
    ∃ (c : W.obj) (χ : Q ⟶ F.obj c), IsIso (W'.p.map χ) := by
  have e : W'.p.obj (F.obj A) = W.p.obj A := F.w_obj A
  let g := eqToHom e.symm ≫ W'.p.map r
  obtain ⟨c, l, hl⟩ := W.exists_lift A g
  have e₁ : W.p.obj c = W'.p.obj Q := IsHomLift.codomain_eq W.p g l
  have e₂ : W'.p.obj (F.obj c) = W.p.obj c := F.w_obj c
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := W'.existsUnique_factor r (F.map l) (eqToHom (e₂.trans e₁).symm) (by
    have h : W'.p.map (F.map l) = eqToHom e ≫ W.p.map l ≫ eqToHom e₂.symm :=
      Functor.congr_hom F.w l
    rw [h, IsHomLift.fac' W.p g l]
    simp [g])
  exact ⟨c, χ, hχ ▸ inferInstance⟩

namespace SatakeTheory.MainEquivalence

section Changed

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {P Q : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {σ : PointSection P x} {ψ : P.algebra ⟶ Q.algebra}
  {g : LoopGroup k H Q.algebra}

set_option backward.isDefEq.respectTransparency false in
/-- **A bundle changed by a loop** is the source of a modification at any points that all agree. -/
theorem IsChangedBy.exists_modification (h : IsChangedBy hV hs hx σ ψ g) {I : Type u} [Fintype I]
    [Nonempty I] {y : I → (testScheme P.algebra ⟶ X)} (hy : ∀ i, y i = x) :
    ∃ M : Modification Q.algebra y P.torsor, M.map = ψ.hom ∧ M.source = Q.torsor ∧
      σ.modificationClass hy hV hs hx M = loopTorsorClass k H _ g := by
  obtain rfl : y = fun _ => x := funext hy
  obtain ⟨⟨φ, S, a⟩, hφ, hS, hg⟩ := h
  let θ : MapOver (𝟙 _) P.torsor P.torsor := .idMap P.torsor rfl
  let i : PUnit.{u + 1} → I := fun _ => Classical.arbitrary I
  refine ⟨⟨φ, S, (relabelOff θ x i φ).compOver a (graphsComplementRelabel_ι _ _)⟩, hφ, hS,
    Eq.trans ?_ hg⟩
  have e := congrArg (· ≫ a.hom) (bandSection_relabelOff θ i φ (Category.comp_id σ.hom))
  exact congrArg (fun q => seriesClass hV hs _ (TrivialisedTorsor.toClass q))
    (TrivialisedTorsor.ofPart_congr ((Category.assoc _ _ _).symm.trans e) _ _)

end Changed

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Push

variable {P : BunPoint X (hopfGroup k H)} {I : Type u} [Fintype I]
  {y : I → (testScheme P.algebra ⟶ X)} {A B : CommAlgCat.{u} k}

/-- Inverse images of modifications along equal algebras. -/
theorem isPush_eqToHom_symm {M : Modification A y P.torsor} {N : Modification B y P.torsor}
    (e : A = B) (h : M.IsPush (eqToHom e).hom N) : N.IsPush (eqToHom e.symm).hom M := by
  subst e
  exact h.symm

/-- An inverse image of a modification is a map of the modified bundles. -/
theorem exists_bundleMap_of_isPush {Q : BunPoint X (hopfGroup k H)}
    {M : Modification Q.algebra y P.torsor} (hM : M.source = Q.torsor)
    {N : Modification B y P.torsor} {g : Q.algebra ⟶ B} (h : M.IsPush g.hom N) :
    ∃ b : Q ⟶ ⟨B, N.source⟩, BunPoint.Hom.map b = g := by
  obtain ⟨-, t, -⟩ := h
  exact ⟨⟨g, hM ▸ t⟩, rfl⟩

end Push

variable {L : StackLine (bunStack X (hopfGroup k H))} {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z}
  {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})

include ha in
/-- **A root over the first bundle of a chain** with a root of the last bundle is that of a chain
with roots. -/
theorem exists_chain_of_firstRoot (y : (rootedTarget (toEnd h) L).obj) {w : SquareRootPoint L}
    (b : w.point ⟶ (cutFunctor (GlobalCut.start (mapOperation h))).obj y.fst) :
    ∃ (c : (rootedCurveFibre L (mapOperation h)).obj) (n : y ⟶ (toRootedTarget (toEnd h)).obj c)
      (m : (show (squareRootGerbe L).obj from w) ⟶
        (rootFunctor L (GlobalCut.start (mapOperation h))).obj c),
      IsIso ((rootedTarget (toEnd h) L).p.map n) ∧
        SquareRootPoint.Hom.point m = b ≫ (cutFunctor _).map n.fst := by
  have := (isIdle_identityOperation Z).subsingleton_globalCut
  let c₀ := GlobalCut.start (identityOperation Z)
  let D := GlobalCut.start (mapOperation h)
  obtain ⟨N, hN, sq, hs, m, hm⟩ := exists_squareRootPoint_push w b
  let R : RootAt (cutLine (L := L) (toEnd h) (fun _ : Fin 1 => D) 0) y := ⟨N, hN, sq, hs⟩
  obtain ⟨A, ⟨r⟩⟩ := exists_hom_startRoots c₀ (eq_start_or_eq_lift_toEnd ha c₀)
    (fun h' => inputs_lift_toEnd_ne ha c₀ (h' ▸ rfl)) R.point
  obtain ⟨c, χ, hχ⟩ := ClassicalPrestack.exists_hom_obj_of_hom _ r
  obtain ⟨v, hv, -⟩ := exists_lowerHom (toEnd h) (fun _ : Fin 1 => D) 0 R c χ.point χ rfl
  have hm' : (m ≫ v).point = b ≫ (cutFunctor _).map χ.point.fst :=
    (SquareRootPoint.comp_point _ _).trans (congrArg₂ (· ≫ ·) hm hv)
  exact ⟨c, χ.point, m ≫ v, hχ, hm'⟩

variable [IsAlgClosed k] {v : (rootedCurveFibre L (identityOperation Z)).obj}

/-- **A modification of a bundle, with a root of the modified bundle**, is that of a chain with
roots. -/
theorem exists_chain_of_modification {w : SquareRootPoint L} (hw : IsReduced w.point.algebra)
    (M : Modification w.point.algebra (stepPoints (endNode h a) ((forgetCurveRoots L _).obj v))
      (stepBundle ((forgetCurveRoots L _).obj v)).torsor) (hM : M.source = w.point.torsor) :
    ∃ (c : (rootedCurveFibre L (mapOperation h)).obj)
      (n : v ⟶ (lastChain L h).obj ((toRootedTarget (toEnd h)).obj c))
      (m : (show (squareRootGerbe L).obj from w) ⟶
        (rootFunctor L (GlobalCut.start (mapOperation h))).obj c),
      IsIso m ∧
        M.IsPush ((squareRootGerbe L).p.map m).hom (lastModification ha (lastPoint c n)) := by
  let P := stepBundle ((forgetCurveRoots L _).obj v)
  obtain ⟨y, e, he⟩ := exists_lastModification ha hw M
  have he' := isPush_eqToHom_symm (P := P) e he
  obtain ⟨b, hb⟩ := exists_bundleMap_of_isPush (P := P) (Q := w.point) hM he'
  obtain ⟨c, n, m, hn, hm⟩ := exists_chain_of_firstRoot ha y.1 b
  let f : y ⟶ lastPoint c (y.2 ≫ (lastChain L h).map n) := CategoryOfElements.homMk _ _ n rfl
  have hp : (squareRootGerbe L).p.map m = eqToHom e.symm ≫ (lastSlice h v).p.map f :=
    (congrArg BunPoint.Hom.map hm).trans (congrArg (· ≫ _) hb)
  refine ⟨c, y.2 ≫ (lastChain L h).map n, m, ?_, ?_⟩
  · refine isIso_of_isIso_map (Z := squareRootGerbe L) m (hp ▸ ?_)
    exact IsIso.comp_isIso' (eqToIso e.symm).isIso_hom hn
  · rw [hp]
    exact he'.comp (isPush_lastModification ha f)

variable [Algebra.FinitePresentation k H]
  {x : testScheme (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ X}
  [Nonempty (StepLabel (endNode h a) ((forgetCurveRoots L _).obj v))]
  (hy : ∀ i, stepPoints (endNode h a) ((forgetCurveRoots L _).obj v) i = x)
  (σ : PointSection (stepBundle ((forgetCurveRoots L _).obj v)) x)
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

/-- **Chains from a root of the changed bundle**: every root over the bundle that a loop makes of
the last bundle is the first root of a chain. -/
theorem exists_chain_of_isChangedBy {w : SquareRootPoint L} (hw : IsReduced w.point.algebra)
    {ψ : (stepBundle ((forgetCurveRoots L _).obj v)).algebra ⟶ w.point.algebra}
    {g : LoopGroup k H w.point.algebra} (hg : IsChangedBy hV ht hx σ ψ g) :
    ∃ (c : (rootedCurveFibre L (mapOperation h)).obj)
      (n : v ⟶ (lastChain L h).obj ((toRootedTarget (toEnd h)).obj c))
      (m : (show (squareRootGerbe L).obj from w) ⟶
        (rootFunctor L (GlobalCut.start (mapOperation h))).obj c),
      IsIso m ∧ CommAlgCat.ofHom (lastModification ha (lastPoint c n)).map =
          ψ ≫ (squareRootGerbe L).p.map m ∧
        (lastClass ha hy σ hV ht hx).cls (lastPoint c n) =
          loopTorsorClass k H _ ((loopGroupPresheaf k H).map ((squareRootGerbe L).p.map m) g) := by
  let P := stepBundle ((forgetCurveRoots L _).obj v)
  obtain ⟨M, hM, hM', hM''⟩ := IsChangedBy.exists_modification (P := P) (Q := w.point) hg hy
  obtain ⟨c, n, m, hm, hp⟩ := exists_chain_of_modification ha hw M hM'
  refine ⟨c, n, m, hm, ?_, ?_⟩
  · have h₁ := hp.choose
    rw [hM] at h₁
    exact (congrArg CommAlgCat.ofHom h₁).symm
  · have h₁ := PointSection.map_modificationClass (P := P) hy σ hV ht hx hp
    exact h₁.symm.trans ((congrArg ((torsorGrassmannian (hopfGroup k H)).map _) hM'').trans
      (AlgebraicGeometry.map_loopTorsorClass k H _ g))

end SatakeTheory.MainEquivalence

end
