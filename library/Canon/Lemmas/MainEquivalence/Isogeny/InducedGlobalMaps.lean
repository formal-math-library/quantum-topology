import Canon.Lemmas.LanglandsSpectral.HK.Segal.MorphismsFromCuts
import Canon.Lemmas.MainEquivalence.Hecke.DiscGluing
import Canon.Lemmas.MainEquivalence.Isogeny.GlobalChains
import Canon.Lemmas.MainEquivalence.Isogeny.InducedChainMaps

/-!
# Maps of chains on the curve and of the chains induced along an isogeny

Over a reduced algebra a map of the chains of modifications on the curve induced along an isogeny
comes from a map of the given chains as soon as it does so off all labels: the curve has there
charts by discs that are normal off the labels, and the maps to the induced bundles are integral.

## Main results

* `MainEquivalence.exists_mapOver_of_charts`: maps of bundles extend with those of induced bundles.
* `MainEquivalence.InducedGlobalBundles.exists_map_eq_of_top`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor
open BeilinsonDrinfeldGrassmannian (HasGlueCharts)
open SatakeTheory.MainEquivalence (isogenyHom hasGlueCharts_tupleDiscToCurve
  isPullback_tuplePuncturedToCurve)

namespace MainEquivalence

section Charts

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [Algebra.Smooth k H₁] {φ : H₂ →ₐc[k] H₁}
  {Y Y₀ U D V : Over (Spec (CommRingCat.of k))} {j : U ⟶ Y} {i : D ⟶ Y} {u : V ⟶ U} {w : V ⟶ D}
  {g : Y ⟶ Y₀} {g' : U ⟶ Y₀} {E : SchemeTorsor (hopfGroup k H₁) Y}
  {E' : SchemeTorsor (hopfGroup k H₁) U} {T : SchemeTorsor (hopfGroup k H₂) Y}
  {P : SchemeTorsor (hopfGroup k H₁) Y₀} {P' : SchemeTorsor (hopfGroup k H₂) Y₀}

/-- **Maps of torsors extend with those of induced torsors** from an open of charts, if the other
chart is normal off it. -/
theorem exists_mapOver_of_charts (hφ : IsIntegralHom (isogenyHom φ).left) (h : HasGlueCharts j i)
    (hV : IsPullback u w j i) [QuasiCompact w.left] [QuasiSeparated w.left]
    [IsIso (Scheme.Hom.fromNormalization w.left)] (e : MapOver j E' E) (t : TorsorMapAlong φ E T)
    (p : TorsorMapAlong φ P P') (m : MapOver g T P') (hg : j ≫ g = g') (m' : MapOver g' E' P)
    (hm : m'.hom ≫ p.hom = e.hom ≫ t.hom ≫ m.hom) :
    ∃ n : MapOver g E P, e.hom ≫ n.hom = m'.hom := by
  have : Smooth (hopfGroup k H₁).hom :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 ‹_›)
  obtain ⟨F, ⟨v⟩⟩ := exists_torsorMapAlong φ (E.pullback i)
  let b := MapOver.ofPullback E i
  let eQ := MapOver.ofPullback (E.pullback i) w
  let eP : MapOver u ((E.pullback i).pullback w) E' := e.lift (eQ.comp b) u hV.w
  have heP : eP.hom ≫ e.hom = eQ.hom ≫ b.hom := MapOver.lift_hom_fst _ _ _ _
  obtain ⟨n, hn, -⟩ := exists_mapOver_of_along eQ v.hom_proj v.act_hom p.hom_proj p.act_hom
    ((mapAlong v t b).comp m) (eP.comp m') (by
      change (eP.hom ≫ m'.hom) ≫ p.hom = eQ.hom ≫ v.hom ≫ (mapAlong v t b).hom ≫ m.hom
      rw [Category.assoc, hm, reassoc_of% heP, hom_mapAlong_assoc])
  obtain ⟨r, hr, -⟩ := h.exists_mapOver hV eP eQ e b heP hg rfl m' n hn.symm
  exact ⟨r, hr⟩

end Charts

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **The curve has a chart that is normal off all labels**, over a reduced algebra. -/
theorem exists_normalCharts {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k} [_root_.IsReduced R]
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {c : GlobalNode ρ} (hc : c.punctured = ∅) :
    ∃ (D V : Over (Spec (CommRingCat.of k))) (i : D ⟶ c.domain x)
      (u : V ⟶ (wholeNode ρ).domain x) (w : V ⟶ D) (_ : IsAffineHom w.left),
      HasGlueCharts (GlobalNode.restrictDomain x (le_wholeNode c)) i ∧
        IsPullback u w (GlobalNode.restrictDomain x (le_wholeNode c)) i ∧
        IsIso (Scheme.Hom.fromNormalization w.left) := by
  let y : ULift.{u} (Fin ρ.tgt.size) → (testScheme R ⟶ X) := x ∘ ULift.down
  let N := wholeNode ρ
  let f : ULift.{u} (Fin ρ.tgt.size) → {q // q ∈ N.puncturedPoints x} := fun i =>
    ⟨y i, (GlobalNode.mem_puncturedPoints x).2 ⟨i.down, Set.mem_univ _, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨l, -, rfl⟩ := (GlobalNode.mem_puncturedPoints x).1 hq
    exact ⟨⟨l⟩, rfl⟩
  have hμ : graphsComplementUnlabel f hf (fun q => q.1) ≫ domainι x N = graphsComplementι y :=
    graphsComplementUnlabel_ι f hf fun q => q.1
  have hμ' : graphsComplementRelabel f (fun q => q.1) ≫ graphsComplementι y = domainι x N :=
    graphsComplementRelabel_ι f fun q => q.1
  let μ : graphsComplement y ≅ N.domain x :=
    ⟨graphsComplementUnlabel f hf fun q => q.1, graphsComplementRelabel f fun q => q.1,
      graphsComplement.hom_ext ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hμ').trans
        (hμ.trans (Category.id_comp _).symm))),
      graphsComplement.hom_ext ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hμ).trans
        (hμ'.trans (Category.id_comp _).symm)))⟩
  have := GlobalNode.isIso_ι x hc
  let e : c.domain x ≅ X ⊗ testScheme R := asIso (domainι x c)
  have hr : GlobalNode.restrictDomain x (le_wholeNode c) ≫ e.hom = μ.inv ≫ graphsComplementι y :=
    (restrictDomain_domainι x _).trans hμ'.symm
  have := μ.isIso_inv
  have : IsOpenImmersion e.hom.left := inferInstanceAs (IsOpenImmersion (domainι x c).left)
  refine ⟨_, _, tupleDiscToCurve y ≫ e.inv, tuplePuncturedToCurve y ≫ μ.hom,
    tuplePuncture (y ∘ ULift.up), inferInstanceAs (IsAffineHom (Spec.map _)), ?_, ?_, ?_⟩
  · exact (hasGlueCharts_tupleDiscToCurve y).of_isPullback (c₀ := e.hom) (pU := μ.inv) (pD := 𝟙 _)
      (IsPullback.of_horiz_isIso ⟨hr.symm⟩) (IsPullback.of_horiz_isIso ⟨by simp⟩)
  · exact (isPullback_tuplePuncturedToCurve y).of_iso (Iso.refl _) μ (Iso.refl _) e.symm (by simp)
      (by simp) (by rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hr, Iso.hom_inv_id_assoc])
      (by simp)
  · exact isIso_fromNormalization_functionsTestHom (D := tupleDisc x ∅) (by simp) _ rfl

variable {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  {φ : H₂ →ₐc[k] H₁} {A B : GlobalChain.{u, w} X (hopfGroup k H₁)}

namespace InducedGlobalBundles

variable (T : InducedGlobalBundles φ A) (S : InducedGlobalBundles φ B)
  (g : GlobalChain.Hom T.chain S.chain)

/-- A map of the bundles at a node. -/
abbrev NodeMap (n : GlobalNode B.operation) :=
  MapOver (GlobalChain.liftDomain (A := A) (B := B) g.operation g.map g.points_eq n) (B.torsor n)
    (A.torsor (n.lift g.operation))

/-- It induces the map of induced bundles. -/
abbrev IsOver {n : GlobalNode B.operation} (m : NodeMap T S g n) : Prop :=
  m.hom ≫ (T.along (n.lift g.operation)).hom = (S.along n).hom ≫ (g.torsor n).hom

variable {T S g} [Algebra.FiniteType k H₂] [Algebra.Smooth k H₁]

/-- **Maps of induced bundles come from maps of the bundles** at all cuts, over a reduced algebra,
if they do off all labels. -/
theorem exists_nodeMap (hφ : IsIntegralHom (isogenyHom φ).left) [_root_.IsReduced B.algebra]
    {top : NodeMap T S g (wholeNode _)} (htop : IsOver T S g top) {c : GlobalNode B.operation}
    (hc : c.punctured = ∅) :
    ∃ m : NodeMap T S g c, (B.restrict (le_wholeNode c)).hom ≫ m.hom =
      top.hom ≫ (A.restrict (GlobalNode.lift_monotone g.operation (le_wholeNode c))).hom := by
  obtain ⟨D, V, i, u, w, _, h, hV, _⟩ := exists_normalCharts B.points hc
  refine exists_mapOver_of_charts hφ h hV (B.restrict (le_wholeNode c)) (S.along c) (T.along _)
    (g.torsor c) (restrictDomain_liftDomain g.operation g.map g.points_eq (le_wholeNode c))
    (top.comp (A.restrict (GlobalNode.lift_monotone g.operation (le_wholeNode c)))) ?_
  exact comp_comp_eq_of_comp htop (T.restrict_along _) (S.restrict_along (le_wholeNode c))
    (g.naturality (le_wholeNode c))

/-- **A map of induced chains comes from the chains**, over a reduced algebra, if it does so off all
labels. -/
theorem exists_map_eq_of_top (hφ : IsIntegralHom (isogenyHom φ).left) [_root_.IsReduced B.algebra]
    {top : NodeMap T S g (wholeNode _)} (htop : IsOver T S g top) :
    ∃ f : GlobalChain.Hom A B, map T S f = g ∧
      ∀ h : (wholeNode _).lift g.operation ≤ (wholeNode _).lift f.operation,
        (f.torsor (wholeNode _)).hom ≫ (A.restrict h).hom = top.hom := by
  obtain ⟨f, ho, hf, ht⟩ := exists_torsor_of_cuts (A := A) (B := B) g.operation g.map g.points_eq
    top fun c hc => exists_nodeMap hφ htop hc
  have hr : (wholeNode B.operation).lift g.operation ≤ (wholeNode _).lift f.operation := by
    rw [ho]
  refine ⟨f, globalHom_ext (A := T.chain) (B := S.chain) ho hf
    (hom_ext_along (S.along (wholeNode _)) (m := (mapTorsor T S f (wholeNode _)).comp
      (T.restrict hr)) (n := g.torsor (wholeNode _)) (Eq.trans ?_ htop)), fun _ => ht⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (along_mapTorsor T S f _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (T.restrict_along hr).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ht)))))

end InducedGlobalBundles

end MainEquivalence
