import Canon.Lemmas.LanglandsTheory.Hecke.Segal.DiscRegion
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedChainMaps

/-!
# Lifts of bundles on the curve, glued from discs

Let a chain on the curve for the second group of an isogeny map to the image of a chain on discs for
the first one, over an algebraically closed field.  If its bundle after a modification comes from
the first group, then so does the bundle before it: the two bundles of the first group agree on the
discs off their points, since all points of the second group over discs lift, and they glue.

## Main definitions

* `MainEquivalence.nodeUnder`: the node on the curve of a node on discs.

## Main results

* `MainEquivalence.exists_glued_along`: lifts of a torsor along a map of groups glue.
* `MainEquivalence.exists_comp_isogenyHom_eq_of_isAlgClosed`: points over discs lift.
* `MainEquivalence.exists_startLift`: the bundle before a modification lifts.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsStatement LanglandsSpectral SatakeTheory.MainEquivalence
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open AlgebraicGeometry.SchemeTorsor (MapOver)
open BeilinsonDrinfeldGrassmannian (HasGlueCharts)
open scoped MonObj

namespace MainEquivalence

section Torsors

/-- Points lift along a quotient of groups where the torsors of the kernel have sections. -/
theorem exists_comp_eq_of_sections {B : Scheme.{u}} {F G G' Y : Over B} [GrpObj F] [GrpObj G]
    {j : F ⟶ G} [IsMonHom j] {π : G ⟶ G'} (hπ : IsPullback (centralMul j) (fst G F) π π)
    [Flat π.left] [Surjective π.left] [LocallyOfFinitePresentation π.left] (a : Y ⟶ G')
    (hY : ∀ P : SchemeTorsor F Y, ∃ s : Y ⟶ P.tot, s ≫ P.proj = 𝟙 Y) :
    ∃ b : Y ⟶ G, b ≫ π = a := by
  have e {T : Over B} (g : T ⟶ G) (z : T ⟶ F) : lift g z ≫ centralMul j = g * (z ≫ j) := by
    rw [centralMul, MonObj.comp_mul, lift_fst, lift_snd_assoc]
  let P : SchemeTorsor F G' :=
    { tot := G
      proj := π
      action := .ofPoints (centralMul j) (fun g => by rw [e, MonObj.one_comp, mul_one])
        fun g z w => by rw [e, e, e, MonObj.mul_comp, mul_assoc]
      act_proj := hπ.w
      isPullback := hπ
      flat := inferInstance
      surjective := inferInstance
      locallyOfFinitePresentation := inferInstance }
  obtain ⟨s, hs⟩ := hY (P.pullback a)
  refine ⟨s ≫ P.pullbackFst a, ?_⟩
  rw [Category.assoc]
  exact (congrArg (s ≫ ·) (P.isPullback_pullbackFst a).w).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) hs).trans (Category.id_comp a)))

/-- Equal maps of torsors lie over the same map of bases. -/
theorem base_eq_of_hom_eq {B : Scheme.{u}} {G Y Y' : Over B} [GrpObj G] {P : SchemeTorsor G Y}
    {Q : SchemeTorsor G Y'} {f g : Y' ⟶ Y} {m : MapOver f Q P} {n : MapOver g Q P}
    (h : m.hom = n.hom) : f = g :=
  Q.cancel_proj (m.isPullback.w.symm.trans ((congrArg (· ≫ P.proj) h).trans n.isPullback.w))

/-- **Lifts of a torsor along a map of groups glue** from an open and a completion. -/
theorem exists_glued_along {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁]
    [Algebra.FinitePresentation k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
    {φ : H₂ →ₐc[k] H₁} {Y U D V : Over (Spec (CommRingCat.of k))} [CompactSpace Y.left]
    {j : U ⟶ Y} {i : D ⟶ Y} {u : V ⟶ U} {w : V ⟶ D} (h : HasGlueCharts j i)
    (hV : IsPullback u w j i) {P : SchemeTorsor (hopfGroup k H₁) U}
    {Q : SchemeTorsor (hopfGroup k H₁) D} {M : SchemeTorsor (hopfGroup k H₁) V}
    {P' : SchemeTorsor (hopfGroup k H₂) U} {Q' : SchemeTorsor (hopfGroup k H₂) D}
    {T : SchemeTorsor (hopfGroup k H₂) Y} (p : TorsorMapAlong φ P P') (q : TorsorMapAlong φ Q Q')
    (eP : MapOver u M P) (eQ : MapOver w M Q) (a : MapOver j P' T) (b : MapOver i Q' T)
    (e : eP.hom ≫ p.hom ≫ a.hom = eQ.hom ≫ q.hom ≫ b.hom) :
    ∃ (S : SchemeTorsor (hopfGroup k H₁) Y) (s : MapOver j P S) (v : TorsorMapAlong φ S T),
      s.hom ≫ v.hom = p.hom ≫ a.hom := by
  obtain ⟨S, s, r, hs⟩ := h.canGlue hV eP eQ
  obtain ⟨T₀, ⟨v⟩⟩ := exists_torsorMapAlong φ S
  obtain ⟨M', ⟨m⟩⟩ := exists_torsorMapAlong φ M
  obtain ⟨n, hn, -⟩ := h.exists_hom hV (mapAlong m p eP) (mapAlong m q eQ) (mapAlong p v s)
    (mapAlong q v r) (comp_eq_comp_along m v p q (hom_mapAlong _ _ _) (hom_mapAlong _ _ _)
      (hom_mapAlong _ _ _) (hom_mapAlong _ _ _) hs) a b
    (hom_ext_along m (m := (mapAlong m p eP).comp a) (n := (mapAlong m q eQ).comp b) (by
      change m.hom ≫ (mapAlong m p eP).hom ≫ a.hom = m.hom ≫ (mapAlong m q eQ).hom ≫ b.hom
      rw [hom_mapAlong_assoc, hom_mapAlong_assoc, e]))
  refine ⟨S, s, ⟨v.hom ≫ n.hom, ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, n.hom_proj, v.hom_proj]
  · rw [reassoc_of% v.act_hom, n.act_hom, comp_lift_assoc]
    simp
  · rw [← hn, hom_mapAlong_assoc]

end Torsors

section Nodes

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The node on the curve of a node of a chain on discs. -/
abbrev nodeUnder [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G} (v : CrossChain A B)
    (n : ChainNode B.chain.operation) : GlobalNode A.operation :=
  v.operation.lift (B.node n)

/-- The part of the curve of a node without punctured labels is compact. -/
theorem compactSpace_domain [IsSmoothProjectiveCurve X.hom] {ρ : ModuleOperation.{w}}
    {R : CommAlgCat.{u} k} (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n : GlobalNode ρ}
    (hn : n.punctured = ∅) : CompactSpace (n.domain x).left := by
  have : CompactSpace (testScheme R).left := inferInstanceAs (CompactSpace (Spec _))
  have : CompactSpace (X ⊗ testScheme R).left :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd X.hom (testScheme R).hom)
  have := GlobalNode.isIso_ι x hn
  have : IsIso (domainι x n).left :=
    inferInstanceAs (IsIso ((Over.forget (Spec (CommRingCat.of k))).map (domainι x n)))
  exact QuasiCompact.compactSpace_of_compactSpace (domainι x n).left

end Nodes

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁]
  [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]

/-- **Points over discs at several points lift along isogenies** over algebraically closed
fields. -/
theorem exists_comp_isogenyHom_eq_of_isAlgClosed (h : IsIsogeny P₁ P₂ φ f) (h₁ : IsReductive k H₁)
    (h₂ : IsReductive k H₂) {D : PuncturedDiscData X} (hD : D.punctured = ∅)
    (e : D.algebra ≅ CommAlgCat.of k K)
    (a : testScheme (functionsFunctor.obj D) ⟶ hopfGroup k H₂) :
    ∃ b : testScheme (functionsFunctor.obj D) ⟶ hopfGroup k H₁, b ≫ isogenyHom φ = a := by
  obtain ⟨hπ, _, _, _⟩ := isPullback_centralMul h₁ h₂ h
  have := h.finite_quotient
  have := HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec (IsIsogeny.kernelHom P₁ f)
  exact exists_comp_eq_of_sections hπ a fun P => exists_section_of_isAlgClosed hD e P

variable [Algebra.FiniteType k H₁] {A : GlobalChain.{u, w} X (hopfGroup k H₂)}
  {τ : ColourOperation.{w}} {F : ChainPoint.{u, w} X (hopfGroup k H₁)}
  {hF : F.operation = ColourOperation.toFactorisation.obj τ} {T : InducedBundles φ F}
  {v : CrossChain A ⟨τ, T.chain, hF⟩} {n : ChainNode F.operation}

/-- **The bundle of a chain on discs maps to a lift** of that on the curve at the same node, over
an algebraically closed field. -/
theorem exists_discLift (h : IsIsogeny P₁ P₂ φ f) (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (e : F.algebra ≅ CommAlgCat.of k K) (hn : n.punctured = ∅) {Z : Over (Spec (CommRingCat.of k))}
    {d : Z ⟶ (nodeUnder v n).domain A.points} [IsIso d] {P : SchemeTorsor (hopfGroup k H₁) Z}
    {P' : SchemeTorsor (hopfGroup k H₂) Z} (p : TorsorMapAlong φ P P')
    (a : MapOver d P' (A.torsor _)) :
    ∃ l : MapOver ((v.restriction n).base ≫ inv d) (F.torsor n) P,
      l.hom ≫ p.hom ≫ a.hom = (T.along n).hom ≫ (v.restriction n).torsor.hom := by
  have hD : (n.disc F.points).punctured = ∅ := by simp [ChainNode.pointsAt, hn]
  let g := (v.restriction n).base ≫ inv d
  let m : MapOver g (T.torsor n) P' := a.lift (v.restriction n).torsor g
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id d)).trans
      (Category.comp_id _)))
  obtain ⟨t, ht⟩ := exists_section_of_isAlgClosed hD e (F.torsor n)
  obtain ⟨s, hs⟩ := exists_section_of_isAlgClosed hD e (P.pullback g)
  let u := s ≫ (MapOver.ofPullback P g).hom
  have hu : u ≫ P.proj = g := (Category.assoc _ _ _).trans
    ((congrArg (s ≫ ·) (MapOver.ofPullback P g).isPullback.w).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hs).trans (Category.id_comp g))))
  have hm : ((t ≫ (T.along n).hom) ≫ m.hom) ≫ P'.proj = (u ≫ p.hom) ≫ P'.proj := by
    rw [Category.assoc, m.isPullback.w, Category.assoc, reassoc_of% (T.along n).hom_proj,
      reassoc_of% ht, Category.assoc, p.hom_proj, hu]
  obtain ⟨b, hb⟩ := exists_comp_isogenyHom_eq_of_isAlgClosed h h₁ h₂ hD e
    (P'.isPullback.lift _ _ hm ≫ snd _ _)
  obtain ⟨l, hl⟩ := exists_mapOver_along_eq (T.along n) p ht hu (n := m) (b := b) (by
    rw [hb]
    exact (P'.isPullback.lift_fst _ _ hm).symm.trans (congrArg (· ≫ P'.act)
      (CartesianMonoidalCategory.hom_ext _ _ ((P'.isPullback.lift_snd _ _ _).trans
        (lift_fst _ _).symm) (lift_snd _ _).symm)))
  refine ⟨l, ?_⟩
  rw [reassoc_of% hl]
  exact congrArg (_ ≫ ·) (MapOver.lift_hom_fst _ _ _ _)

/-- **The bundle before a modification lifts** if that after it and the modification on discs do. -/
theorem exists_startLift [Algebra.FiniteType k H₂] (h : IsIsogeny P₁ P₂ φ f)
    (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (e : F.algebra ≅ CommAlgCat.of k K)
    [IsIso v.map] {m t : ChainNode F.operation} (hn : n.punctured = ∅)
    (hms : m.support = Set.univ) (hm : m.punctured = ∅) (hts : t.support = Set.univ)
    (ht : t.punctured = Set.univ) (hnt : n ≤ t) (hmt : m ≤ t)
    (hn' : nodeUnder v n ≤ nodeUnder v t) (hm' : nodeUnder v m ≤ nodeUnder v t)
    {Z Z' : Over (Spec (CommRingCat.of k))} {d : Z ⟶ (nodeUnder v n).domain A.points} [IsIso d]
    {d' : Z' ⟶ (nodeUnder v t).domain A.points} [IsIso d']
    {P : SchemeTorsor (hopfGroup k H₁) Z} {P' : SchemeTorsor (hopfGroup k H₂) Z}
    {Q : SchemeTorsor (hopfGroup k H₁) Z'} {Q' : SchemeTorsor (hopfGroup k H₂) Z'}
    (p : TorsorMapAlong φ P P') (a : MapOver d P' (A.torsor _)) (q : TorsorMapAlong φ Q Q')
    (b : MapOver d' Q' (A.torsor _)) {g : Z' ⟶ Z} (r : MapOver g Q P)
    (hg : g ≫ d = d' ≫ GlobalNode.restrictDomain A.points hn')
    (hr : r.hom ≫ p.hom ≫ a.hom = q.hom ≫ b.hom ≫ (A.restrict hn').hom) :
    ∃ (S : SchemeTorsor (hopfGroup k H₁) ((nodeUnder v m).domain A.points))
      (s : MapOver (d' ≫ GlobalNode.restrictDomain A.points hm') Q S)
      (w : TorsorMapAlong φ S (A.torsor _)),
      s.hom ≫ w.hom = q.hom ≫ b.hom ≫ (A.restrict hm').hom := by
  obtain ⟨l, hl⟩ := exists_discLift h h₁ h₂ e hn p a
  have ht₀ : t.support.Nonempty := hts ▸ Set.univ_nonempty
  have hnat : (T.restrict hnt).hom ≫ (v.restriction n).torsor.hom =
    (v.restriction t).torsor.hom ≫ (A.restrict hn').hom := v.naturality hnt ht₀
  have hnat' : (T.restrict hmt).hom ≫ (v.restriction m).torsor.hom =
    (v.restriction t).torsor.hom ≫ (A.restrict hm').hom := v.naturality hmt ht₀
  -- the bundle on the discs off their points maps to the lift on the curve
  let i := (v.restriction t).base ≫ inv d'
  have hi : i ≫ d' = (v.restriction t).base := by simp [i]
  have hb : functionsTestHom X (ChainNode.discHom F.disjoint hnt) ≫ (v.restriction n).base =
      (v.restriction t).base ≫ GlobalNode.restrictDomain A.points hn' :=
    base_eq_of_hom_eq (m := (T.restrict hnt).comp (v.restriction n).torsor)
      (n := (v.restriction t).torsor.comp (A.restrict hn')) hnat
  let l' : MapOver i (F.torsor t) Q := r.lift ((F.restrict hnt).comp l) i (by
    rw [← cancel_mono d, Category.assoc, hg, reassoc_of% hi, ← hb]
    simp)
  have hl' : l'.hom ≫ r.hom = (F.restrict hnt).hom ≫ l.hom := MapOver.lift_hom_fst _ _ _ _
  have hq : l'.hom ≫ q.hom ≫ b.hom = (T.along t).hom ≫ (v.restriction t).torsor.hom := by
    refine (A.restrict hn').isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, ← hr, reassoc_of% hl', hl, Category.assoc, ← hnat]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (T.restrict_along hnt)).trans
        (Category.assoc _ _ _))
    · rw [Category.assoc, Category.assoc, b.isPullback.w, reassoc_of% q.hom_proj,
        reassoc_of% l'.isPullback.w, hi, Category.assoc]
      exact ((congrArg ((T.along t).hom ≫ ·) (v.restriction t).torsor.isPullback.w).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (T.along t).hom_proj))).symm
  -- it glues with the bundle on the discs
  have := compactSpace_domain A.points (v.lift_punctured_eq_empty hm)
  have : IsOpenImmersion (𝟙 ((nodeUnder v m).domain A.points) : _ ⟶ _).left := by
    rw [Over.id_left]
    infer_instance
  have hj : HasGlueCharts (d' ≫ GlobalNode.restrictDomain A.points hm') (v.restriction m).base :=
    (LanglandsTheory.Segal.hasGlueCharts_restriction v hms hm hm' ht).of_isPullback (c₀ := 𝟙 _)
      (pU := d') (pD := 𝟙 _) (IsPullback.of_horiz_isIso ⟨by simp⟩)
      (IsPullback.of_horiz_isIso ⟨by simp⟩)
  have hV : IsPullback i (functionsTestHom X (ChainNode.discHom F.disjoint hmt))
      (d' ≫ GlobalNode.restrictDomain A.points hm') (v.restriction m).base :=
    (LanglandsTheory.Segal.isPullback_restriction v hms hm hmt hm' hts).of_iso (Iso.refl _)
      (asIso d').symm (Iso.refl _) (Iso.refl _) (by simp [i]) (by simp) (by simp) (by simp)
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H₁›
  refine exists_glued_along hj hV q (T.along m) l' (F.restrict hmt) (b.comp (A.restrict hm'))
    (v.restriction m).torsor ?_
  refine (congrArg (l'.hom ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hq).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hnat'.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (T.restrict_along hmt).symm).trans
    (Category.assoc _ _ _))

end MainEquivalence
