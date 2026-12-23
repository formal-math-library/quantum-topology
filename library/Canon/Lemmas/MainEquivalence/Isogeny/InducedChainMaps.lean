import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms
import Canon.Lemmas.MainEquivalence.Isogeny.ChainPoints
import Canon.Lemmas.MainEquivalence.Isogeny.DiscNormality
import Canon.Lemmas.MainEquivalence.Isogeny.InducedIntegral

/-!
# Maps of chains and of the chains induced along an isogeny

Over a reduced algebra a map of the chains of modifications induced along an isogeny comes from a
map of the given chains as soon as it does so at one cut, or off all points: the bundles on the
discs are normal off the points, and the maps to the induced bundles are integral.

## Main results

* `MainEquivalence.InducedBundles.exists_map_eq`,
  `MainEquivalence.InducedBundles.exists_map_eq_of_top`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory (aroundAll)
open LanglandsTheory.Hecke (topNode le_topNode)
open SatakeTheory.MainEquivalence (isogenyHom)

namespace MainEquivalence

/-- The composites around two pairs of squares agree. -/
theorem comp_comp_eq_of_comp {C : Type*} [Category C] {a b c d e f g h : C} {t : a ⟶ b} {p : b ⟶ c}
    {s : a ⟶ d} {u : d ⟶ c} {r : b ⟶ e} {q : e ⟶ f} {r' : c ⟶ f} {ρ : a ⟶ g} {s' : g ⟶ h}
    {σ : d ⟶ h} {v : h ⟶ f} (h₁ : t ≫ p = s ≫ u) (h₂ : r ≫ q = p ≫ r') (h₃ : ρ ≫ s' = s ≫ σ)
    (h₄ : σ ≫ v = u ≫ r') : (t ≫ r) ≫ q = ρ ≫ s' ≫ v := by
  rw [Category.assoc, h₂, reassoc_of% h₁, reassoc_of% h₃, h₄]

/-- The composites along three faces of a cube agree. -/
theorem comp_comp_eq_comp {C : Type*} [Category C] {b c d e f g h : C} {r : b ⟶ c} {ρ : b ⟶ d}
    {m : d ⟶ c} {q : c ⟶ e} {s : d ⟶ f} {v : f ⟶ e} {σ : b ⟶ g} {s' : g ⟶ f} {t : g ⟶ h}
    {u : h ⟶ e} (h₁ : r = ρ ≫ m) (h₂ : m ≫ q = s ≫ v) (h₃ : ρ ≫ s = σ ≫ s')
    (h₄ : s' ≫ v = t ≫ u) : r ≫ q = σ ≫ t ≫ u := by
  rw [h₁, Category.assoc, h₂, reassoc_of% h₃, h₄]

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H₁)}

namespace InducedBundles

variable (T : InducedBundles φ A) (S : InducedBundles φ B) (g : ChainPoint.Hom T.chain S.chain)

/-- A map of the bundles at a node. -/
abbrev NodeMap (n : ChainNode B.operation) :=
  MapOver (functionsTestHom X
    (ChainPoint.liftDiscHom (A := A) (B := B) g.operation g.map g.points_eq n)) (B.torsor n)
    (A.torsor (n.lift g.operation))

/-- It induces the map of induced bundles. -/
abbrev IsOver {n : ChainNode B.operation} (m : NodeMap T S g n) : Prop :=
  m.hom ≫ (T.along (n.lift g.operation)).hom = (S.along n).hom ≫ (g.torsor n).hom

variable {T S g}

/-- **Maps of induced bundles come from maps of the bundles** at all cuts, over a reduced algebra,
if they do where all points are removed. -/
theorem exists_nodeMap [Algebra.Smooth k H₁] (hφ : IsIntegralHom (isogenyHom φ).left)
    [_root_.IsReduced B.algebra] {h' : (FactorisationOperation.colour B.operation).isHecke = true}
    {top : NodeMap T S g (topNode h')} (htop : IsOver T S g top) (c : ChainNode B.operation) :
    ∃ m : NodeMap T S g (aroundAll c ∅), (B.restrict (le_topNode h' c ∅)).hom ≫ m.hom =
      top.hom ≫ (A.restrict (ChainNode.lift_monotone g.operation (le_topNode h' c ∅))).hom := by
  have : Smooth (hopfGroup k H₁).hom :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 ‹_›)
  have := isIso_fromNormalization_functionsTestHom (D := (aroundAll c ∅).disc B.points)
    (by simp [ChainNode.pointsAt]) (ChainNode.discHom B.disjoint (le_topNode h' c ∅)) rfl
  obtain ⟨m, hm, -⟩ := exists_mapOver_of_along (B.restrict (le_topNode h' c ∅)) (S.along _).hom_proj
    (S.along _).act_hom (T.along _).hom_proj (T.along _).act_hom (g.torsor (aroundAll c ∅))
    (top.comp (A.restrict (ChainNode.lift_monotone g.operation (le_topNode h' c ∅))))
    (comp_comp_eq_of_comp htop (T.restrict_along _) (S.restrict_along (le_topNode h' c ∅))
      (g.naturality (le_topNode h' c ∅)))
  exact ⟨m, hm⟩

omit [IsAlgClosed k] in
/-- A map at a node induces the map of induced bundles if it does so after a restriction. -/
theorem isOver_of_comp_restrict {n : ChainNode B.operation} {a : ChainNode A.operation}
    (h : a ≤ n.lift g.operation) {m : NodeMap T S g n}
    (hm : (m.hom ≫ (A.restrict h).hom) ≫ (T.along a).hom =
      (S.along n).hom ≫ (g.torsor n).hom ≫ (T.restrict h).hom) : IsOver T S g m := by
  refine (T.restrict h).isPullback.hom_ext (((Category.assoc _ _ _).trans
    (congrArg (m.hom ≫ ·) (T.restrict_along h).symm)).trans ((Category.assoc _ _ _).symm.trans
      (hm.trans (Category.assoc _ _ _).symm))) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (m.hom ≫ ·) (T.along _).hom_proj).trans
    (m.isPullback.w.trans ?_))
  refine ((congrArg (· ≫ _) (S.along _).hom_proj).symm.trans (Category.assoc _ _ _)).trans ?_
  exact (congrArg ((S.along _).hom ≫ ·) (g.torsor _).isPullback.w.symm).trans
    (Category.assoc _ _ _).symm

omit [IsAlgClosed k] in
/-- A map at a cut that induces the map of induced bundles restricts to one where all points are
removed. -/
theorem exists_top {c : ChainNode B.operation} {m : NodeMap T S g (aroundAll c ∅)}
    (hm : IsOver T S g m) (h' : (FactorisationOperation.colour B.operation).isHecke = true) :
    ∃ top : NodeMap T S g (topNode h'), IsOver T S g top ∧
      top.hom ≫ (A.restrict (ChainNode.lift_monotone g.operation (le_topNode h' c ∅))).hom =
        (B.restrict (le_topNode h' c ∅)).hom ≫ m.hom := by
  let h := le_topNode h' c ∅
  let hA := ChainNode.lift_monotone g.operation h
  let top : NodeMap T S g (topNode h') := (A.restrict hA).lift
    ((B.restrict h).compOver m (LanglandsTheory.Hecke.restrict_liftDiscHom (A := A) (B := B)
      g.operation g.map g.points_eq h)) _ rfl
  have ht : top.hom ≫ (A.restrict hA).hom = (B.restrict h).hom ≫ m.hom :=
    MapOver.lift_hom_fst _ _ _ _
  exact ⟨top, isOver_of_comp_restrict hA
    (comp_comp_eq_comp ht hm (S.restrict_along h) (g.naturality h)), ht⟩

/-- **A map of induced chains comes from the chains**, over a reduced algebra, if it does so where
all points are removed. -/
theorem exists_map_eq_of_top [Algebra.Smooth k H₁] (hφ : IsIntegralHom (isogenyHom φ).left)
    [_root_.IsReduced B.algebra] {h' : (FactorisationOperation.colour B.operation).isHecke = true}
    {top : NodeMap T S g (topNode h')} (htop : IsOver T S g top) :
    ∃ f : ChainPoint.Hom A B, map T S f = g ∧
      ∀ h : (topNode h').lift g.operation ≤ (topNode h').lift f.operation,
        (f.torsor (topNode h')).hom ≫ (A.restrict h).hom = top.hom := by
  choose n hn using exists_nodeMap hφ htop
  obtain ⟨f, ho, hf, ht⟩ := LanglandsTheory.Hecke.exists_chainHom_of_cuts (A := A) (B := B) h'
    g.operation g.map g.points_eq top n hn
  have hr : (topNode h').lift g.operation ≤ (topNode h').lift f.operation := by
    rw [ho]
  refine ⟨f, LanglandsTheory.Hecke.chainHom_ext_top (A := T.chain) (B := S.chain) h' ho hf
    (hom_ext_along (S.along (topNode h')) (m := (mapTorsor T S f (topNode h')).comp (T.restrict hr))
      (n := g.torsor (topNode h')) (Eq.trans ?_ htop)), fun _ => ht⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (along_mapTorsor T S f _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (T.restrict_along hr).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ht)))))

/-- The same, if it does so at one cut. -/
theorem exists_map_eq [Algebra.Smooth k H₁] (hφ : IsIntegralHom (isogenyHom φ).left)
    [_root_.IsReduced B.algebra] {c : ChainNode B.operation} {m : NodeMap T S g (aroundAll c ∅)}
    (hm : IsOver T S g m) :
    ∃ f : ChainPoint.Hom A B, map T S f = g ∧
      ∀ h : (aroundAll c ∅).lift g.operation ≤ (aroundAll c ∅).lift f.operation,
        (f.torsor (aroundAll c ∅)).hom ≫ (A.restrict h).hom = m.hom := by
  obtain ⟨top, htop, ht₀⟩ := exists_top hm c.isHecke
  obtain ⟨f, rfl, ht⟩ := exists_map_eq_of_top hφ htop
  refine ⟨f, rfl, fun h => (ChainPoint.comp_restrict_self (A := A) _ h).trans (congrArg MapOver.hom
    (LanglandsTheory.Hecke.mapOver_eq_of_topNode (le_topNode c.isHecke c ∅) rfl
      ((f.naturality (le_topNode c.isHecke c ∅)).trans (Eq.trans ?_ ht₀))))⟩
  exact congrArg (· ≫ _) ((ChainPoint.comp_restrict_self (A := A) _ le_rfl).symm.trans (ht le_rfl))

end InducedBundles

end MainEquivalence
