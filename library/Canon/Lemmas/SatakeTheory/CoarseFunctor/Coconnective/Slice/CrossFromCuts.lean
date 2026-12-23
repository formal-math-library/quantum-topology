import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms
import Canon.Lemmas.LanglandsTheory.Hecke.Segal.CrossGlue
import Canon.Lemmas.LanglandsSpectral.HK.CrossFactor
import Canon.Lemmas.LanglandsSpectral.HK.DiscToDomain
import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts

/-!
# Maps from a chain on the curve to one on discs, from its maps at the cuts

The labels of a chain on discs meet a chain on the curve.  Maps from the bundles at the cuts of the
first chain to those of the second one that agree where all labels are punctured are those of one
map of chains.  It suffices to map the bundles on the discs to bundles on the whole curve.

## Main results

* `SatakeTheory.CoarseFunctor.exists_crossChain_of_cuts`
* `SatakeTheory.CoarseFunctor.exists_crossChain_of_maps`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsSpectral LanglandsSpectral.CrossChain
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory (aroundAll)
open LanglandsTheory.Hecke (topNode le_topNode exists_chainHom_of_cuts restrict_liftDiscHom)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : GlobalChain.{u, w} X (hopfGroup k H)} {D B : ColourChain.{u, w} X (hopfGroup k H)}

/-- The points of a part of a chain on discs. -/
theorem points_chainOperation (x : CrossChain A D) (g : D.operation ⟶ B.operation)
    (ψ : D.chain.algebra ⟶ B.chain.algebra)
    (hp : ∀ i, B.chain.points (B.label i) = testHom (x.map ≫ ψ) ≫
      A.points ((x.operation.postcomp g).labelMap i))
    (i : FactorisationOperation.Label B.chain.operation) :
    B.chain.points i = testHom ψ ≫
      D.chain.points (FactorisationOperation.labelMap (chainOperation g) i) := by
  obtain ⟨j, rfl, e⟩ := label_chainOperation g i
  rw [hp, e, x.points_eq, PuncturedDiscData.testHom_comp, Category.assoc,
    x.operation.labelMap_postcomp]

/-- Maps at the cuts that agree where all labels are punctured factor a map to discs. -/
theorem exists_factor_of_cuts
    (hB : (FactorisationOperation.colour B.chain.operation).isHecke = true)
    (x : CrossChain A D) (g : D.operation ⟶ B.operation) (ψ : D.chain.algebra ⟶ B.chain.algebra)
    {o : CrossMap A.operation B.operation} {φ : A.algebra ⟶ B.chain.algebra}
    (hg : x.operation.postcomp g = o) (hψ : x.map ≫ ψ = φ)
    (hp : ∀ i, B.chain.points (B.label i) = testHom φ ≫ A.points (o.labelMap i))
    (top : DiscRestriction (B.chain.torsor (topNode hB)) (A.torsor (o.lift (B.node (topNode hB))))
      (graphsComplementι _) φ)
    (m : ∀ c, DiscRestriction (B.chain.torsor (aroundAll c ∅))
      (A.torsor (o.lift (B.node (aroundAll c ∅)))) (graphsComplementι _) φ)
    (hle : ∀ c, o.lift (B.node (aroundAll c ∅)) ≤ o.lift (B.node (topNode hB)))
    (hm : ∀ c, (B.chain.restrict (le_topNode hB c ∅)).hom ≫ (m c).torsor.hom =
      top.torsor.hom ≫ (A.restrict (hle c)).hom) :
    ∃ y : CrossChain A B, ∃ ho : y.operation = o, y.map = φ ∧
      (y.restriction (topNode hB)).torsor.hom ≫ (A.restrict (n := o.lift (B.node (topNode hB)))
        (n' := y.operation.lift (B.node (topNode hB))) (by rw [ho])).hom = top.torsor.hom := by
  have hp' := points_chainOperation x g ψ (by rw [hg, hψ]; exact hp)
  have hlift : ∀ n : ChainNode B.chain.operation, o.lift (B.node n) ≤
      x.operation.lift (D.node (n.lift (chainOperation g))) := fun n => by
    rw [node_lift_chainOperation, ← hg, x.operation.lift_postcomp]
  let e := fun n : ChainNode B.chain.operation =>
    (x.restriction (n.lift (chainOperation g))).torsor.comp (A.restrict (hlift n))
  have key : ∀ {n : ChainNode B.chain.operation}
      (t : DiscRestriction (B.chain.torsor n) (A.torsor (o.lift (B.node n)))
        (graphsComplementι _) φ),
      ∃ t' : MapOver (functionsTestHom X (ChainPoint.liftDiscHom (chainOperation g) ψ hp' n))
          (B.chain.torsor n) (D.chain.torsor (n.lift (chainOperation g))),
        t'.hom ≫ (e n).hom = t.torsor.hom := fun {n} t =>
    ⟨(e n).lift t.torsor _ (base_comp_eq (chainOperation g) ψ hp' hψ n (hlift n)
      (x.restriction _) t), MapOver.lift_hom_fst _ _ _ _⟩
  choose top' htop using key top
  choose m' hm' using fun c => key (m c)
  have hn : (topNode hB).support.Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Set.mem_univ _⟩
  obtain ⟨⟨o', ψ', hq, t, hnat⟩, ho, hψ', ht⟩ :=
      exists_chainHom_of_cuts hB (chainOperation g) ψ hp' top' m' fun c => by
    refine (e (aroundAll c ∅)).isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hm', hm, ← htop]
      change (_ ≫ _ ≫ _) ≫ _ = (_ ≫ _) ≫ _ ≫ _
      have hr := x.naturality (ChainNode.lift_monotone (chainOperation g) (le_topNode hB c ∅))
        (hn.image _)
      simp only [Category.assoc]
      rw [reassoc_of% hr, A.restrict_trans, A.restrict_trans]
    · have h₁ := ((B.chain.restrict (le_topNode hB c ∅)).comp (m' c)).isPullback.w
      have h₂ := (top'.comp (D.chain.restrict
        (ChainNode.lift_monotone (chainOperation g) (le_topNode hB c ∅)))).isPullback.w
      exact h₁.trans ((congrArg (_ ≫ ·) (restrict_liftDiscHom (chainOperation g) ψ hp'
        (le_topNode hB c ∅))).trans h₂.symm)
  dsimp only at ho hψ' ht
  subst ho hψ'
  let f : D ⟶ B := ⟨g, ⟨chainOperation g, ψ', hq, t, hnat⟩, by simp [chainOperation]⟩
  have ht' : (t (topNode hB)).hom = top'.hom := (ChainPoint.comp_restrict_self _ _).symm.trans ht
  refine ⟨x.postcomp f, hg, hψ, ?_⟩
  change (((t (topNode hB)).hom ≫ (x.restriction _).torsor.hom) ≫ (A.restrict _).hom) ≫ _ = _
  rw [ht', ← htop, Category.assoc, Category.assoc, A.restrict_trans]
  rfl

/-- **Maps at the cuts that agree where all labels are punctured are those of a map to discs.** -/
theorem exists_crossChain_of_cuts
    (hB : (FactorisationOperation.colour B.chain.operation).isHecke = true)
    {o : CrossMap A.operation B.operation} {φ : A.algebra ⟶ B.chain.algebra}
    (hp : ∀ i, B.chain.points (B.label i) = testHom φ ≫ A.points (o.labelMap i))
    (top : DiscRestriction (B.chain.torsor (topNode hB)) (A.torsor (o.lift (B.node (topNode hB))))
      (graphsComplementι _) φ)
    (m : ∀ c, DiscRestriction (B.chain.torsor (aroundAll c ∅))
      (A.torsor (o.lift (B.node (aroundAll c ∅)))) (graphsComplementι _) φ)
    (hle : ∀ c, o.lift (B.node (aroundAll c ∅)) ≤ o.lift (B.node (topNode hB)))
    (hm : ∀ c, (B.chain.restrict (le_topNode hB c ∅)).hom ≫ (m c).torsor.hom =
      top.torsor.hom ≫ (A.restrict (hle c)).hom) :
    ∃ y : CrossChain A B, y.operation = o ∧ y.map = φ ∧ ∀ c
      (h : o.lift (B.node (aroundAll c ∅)) ≤ y.operation.lift (B.node (aroundAll c ∅))),
        (y.restriction (aroundAll c ∅)).torsor.hom ≫ (A.restrict h).hom = (m c).torsor.hom := by
  obtain ⟨⟨o', φ', hp', r, hr⟩, ho, hφ, ht⟩ := exists_factor_of_cuts hB (toRestrict A o φ) (𝟙 _)
    (𝟙 _) (Category.comp_id (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}) o)
    (Category.comp_id φ) hp top m hle hm
  dsimp only at ho hφ ht
  subst ho hφ
  refine ⟨⟨o', φ', hp', r, hr⟩, rfl, rfl, fun c h => ?_⟩
  have hb : (r (aroundAll c ∅)).base = (m c).base := graphsComplement.hom_ext
    (discToCurve_eq (r (aroundAll c ∅)).isDiscToCurve (m c).isDiscToCurve)
  refine (GlobalChain.comp_restrict_self _ _).trans (congrArg MapOver.hom
    (LanglandsTheory.Hecke.mapOver_eq_of_topNode (m := (r (aroundAll c ∅)).torsor)
      (m' := ⟨(m c).torsor.hom, ChainPoint.isPullback_of_eq hb.symm (m c).torsor.isPullback,
        (m c).torsor.act_hom⟩) (le_topNode hB c ∅) rfl ?_))
  refine (hr (le_topNode hB c ∅) ⟨⟨0, Nat.succ_pos _⟩, Set.mem_univ _⟩).trans (Eq.trans ?_
    (hm c).symm)
  exact congrArg (· ≫ _) ((GlobalChain.comp_restrict_self _ _).symm.trans ht)

/-- The maps of discs to the curve commute with restriction. -/
theorem restriction_base_comp {φ : A.algebra ⟶ B.chain.algebra} {n n' : ChainNode B.chain.operation}
    {N N' : GlobalNode A.operation}
    (D : DiscRestriction (B.chain.torsor n) (A.torsor N) (graphsComplementι _) φ)
    (D' : DiscRestriction (B.chain.torsor n') (A.torsor N') (graphsComplementι _) φ)
    (h : n ≤ n') (h' : N ≤ N') :
    functionsTestHom X (ChainNode.discHom B.chain.disjoint h) ≫ D.base =
      D'.base ≫ GlobalNode.restrictDomain A.points h' := by
  refine graphsComplement.hom_ext ?_
  have hD := D.isDiscToCurve.functionsTestHom_comp (ChainNode.discHom B.chain.disjoint h)
  rw [Category.assoc, Category.assoc]
  exact (discToCurve_eq (Eq.mp (congrArg (IsDiscToCurve _ · _) (Category.comp_id φ)) hD)
    D'.isDiscToCurve).trans (congrArg (D'.base ≫ ·) (restrictDomain_domainι A.points h').symm)

variable {o : CrossMap A.operation B.operation} {φ : A.algebra ⟶ B.chain.algebra}
  (hp : ∀ i, B.chain.points (B.label i) = testHom φ ≫ A.points (o.labelMap i))

include hp

/-- Maps to a bundle on the curve from that on the disc and from that of the node under it give a
map to the latter. -/
theorem exists_discRestriction {n : ChainNode B.chain.operation}
    {S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A.algebra)}
    (e : MapOver (domainι A.points (o.lift (B.node n))) (A.torsor (o.lift (B.node n))) S)
    {i : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc B.chain.points)) ⟶
      X ⊗ testScheme A.algebra} (hi : IsDiscToCurve (n.disc B.chain.points) φ i)
    (s : MapOver i (B.chain.torsor n) S) :
    ∃ D : DiscRestriction (B.chain.torsor n) (A.torsor (o.lift (B.node n))) (graphsComplementι _) φ,
      D.torsor.hom ≫ e.hom = s.hom := by
  obtain ⟨j, hj⟩ := exists_discToDomain A.points (o.lift (B.node n)) (n.disc B.chain.points) φ
    (by
      rintro _ hq
      obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hq
      exact (ChainNode.mem_pointsAt _).2 ⟨_, B.mem_node_punctured.1 hi, hp i⟩)
  exact ⟨⟨j, hj, e.lift s j (discToCurve_eq hj hi)⟩,
    MapOver.lift_hom_fst e s j (discToCurve_eq hj hi)⟩

variable (hB : (FactorisationOperation.colour B.chain.operation).isHecke = true)
  {c₀ c₁ : ChainNode B.chain.operation} {ι : Type u} [Fintype ι]
  {z : ι → (testScheme A.algebra ⟶ X)}
  {S Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme A.algebra)}
  {P : SchemeTorsor (hopfGroup k H) (graphsComplement z)}
  (q₀ : MapOver (graphsComplementι z) P S) (q₁ : MapOver (graphsComplementι z) P Q)
  (a : MapOver (domainι A.points (o.lift (B.node (aroundAll c₀ ∅)))) (A.torsor _) S)
  (b : MapOver (domainι A.points (o.lift (B.node (aroundAll c₁ ∅)))) (A.torsor _) Q)
  {ν : (o.lift (B.node (topNode hB))).domain A.points ⟶ graphsComplement z}
  (n : MapOver ν (A.torsor _) P)
  {i₀ : testScheme (PuncturedDiscData.functionsFunctor.obj ((aroundAll c₀ ∅).disc B.chain.points)) ⟶
    X ⊗ testScheme A.algebra}
  {i₁ : testScheme (PuncturedDiscData.functionsFunctor.obj ((aroundAll c₁ ∅).disc B.chain.points)) ⟶
    X ⊗ testScheme A.algebra}
  {j : testScheme (PuncturedDiscData.functionsFunctor.obj ((topNode hB).disc B.chain.points)) ⟶
    graphsComplement z}
  (s : MapOver i₀ (B.chain.torsor (aroundAll c₀ ∅)) S)
  (t : MapOver i₁ (B.chain.torsor (aroundAll c₁ ∅)) Q)
  (p : MapOver j (B.chain.torsor (topNode hB)) P)

/-- **Maps of the bundles of a chain on discs to those of a chain on the curve** that agree off the
labels give a map of chains. -/
theorem exists_crossChain_of_maps
    (hc : ∀ c : ChainNode B.chain.operation, aroundAll c ∅ = aroundAll c₀ ∅ ∨
      aroundAll c ∅ = aroundAll c₁ ∅)
    (hi₀ : IsDiscToCurve ((aroundAll c₀ ∅).disc B.chain.points) φ i₀)
    (hi₁ : IsDiscToCurve ((aroundAll c₁ ∅).disc B.chain.points) φ i₁)
    (hj : IsDiscToCurve ((topNode hB).disc B.chain.points) φ (j ≫ graphsComplementι z))
    (ha : ∀ h, (A.restrict h).hom ≫ a.hom = n.hom ≫ q₀.hom)
    (hb : ∀ h, (A.restrict h).hom ≫ b.hom = n.hom ≫ q₁.hom)
    (hν : ν ≫ graphsComplementι z = domainι A.points _)
    (hs : (B.chain.restrict (le_topNode hB c₀ ∅)).hom ≫ s.hom = p.hom ≫ q₀.hom)
    (ht : (B.chain.restrict (le_topNode hB c₁ ∅)).hom ≫ t.hom = p.hom ≫ q₁.hom) :
    ∃ y : CrossChain A B, y.operation = o ∧ y.map = φ ∧
      ∀ h, (y.restriction (aroundAll c₀ ∅)).torsor.hom ≫ (A.restrict h).hom ≫ a.hom = s.hom := by
  have hle := fun c => o.lift_mono (B.node_mono (le_topNode hB c ∅))
    (B.node_support_nonempty (LanglandsTheory.Segal.nonempty_univ B))
  obtain ⟨top, htop⟩ := exists_discRestriction hp (n := topNode hB)
    ((A.restrict (hle c₀)).compOver a (restrictDomain_domainι A.points (hle c₀))) hj
    (p.compOver q₀ rfl)
  have hn : top.torsor.hom ≫ n.hom = p.hom := by
    refine congrArg MapOver.hom (q₀.hom_ext_of_comp (m := top.torsor.compOver n
      (graphsComplement.hom_ext ?_)) (m' := p) ?_)
    · rw [Category.assoc, hν]
      exact discToCurve_eq top.isDiscToCurve hj
    · refine (Category.assoc _ _ _).trans ?_
      rw [← ha (hle c₀)]
      exact htop
  have key : ∀ m, (m = aroundAll c₀ ∅ ∨ m = aroundAll c₁ ∅) →
      ∃ D : DiscRestriction (B.chain.torsor m) (A.torsor (o.lift (B.node m)))
          (graphsComplementι _) φ, ∀ (h : m ≤ topNode hB)
        (h' : o.lift (B.node m) ≤ o.lift (B.node (topNode hB))),
          (B.chain.restrict h).hom ≫ D.torsor.hom = top.torsor.hom ≫ (A.restrict h').hom := by
    rintro _ (rfl | rfl)
    · obtain ⟨D, hD⟩ := exists_discRestriction hp a hi₀ s
      refine ⟨D, fun h h' => congrArg MapOver.hom (a.hom_ext_of_comp
        (m := (B.chain.restrict h).comp D.torsor) (m' := top.torsor.compOver (A.restrict h')
          (restriction_base_comp D top h h').symm) ?_)⟩
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [hD, hs, ha, ← Category.assoc, hn]
    · obtain ⟨D, hD⟩ := exists_discRestriction hp b hi₁ t
      refine ⟨D, fun h h' => congrArg MapOver.hom (b.hom_ext_of_comp
        (m := (B.chain.restrict h).comp D.torsor) (m' := top.torsor.compOver (A.restrict h')
          (restriction_base_comp D top h h').symm) ?_)⟩
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [hD, ht, hb, ← Category.assoc, hn]
  choose m hm using fun c => key (aroundAll c ∅) (hc c)
  obtain ⟨y, ho, hφ, hy⟩ := exists_crossChain_of_cuts hB hp top m hle fun c => hm c _ _
  refine ⟨y, ho, hφ, fun h => ?_⟩
  rw [← Category.assoc, hy c₀ h]
  refine congrArg MapOver.hom (LanglandsTheory.Hecke.mapOver_eq_of_topNode
    (m := (m c₀).torsor.compOver a (discToCurve_eq (m c₀).isDiscToCurve hi₀)) (m' := s)
    (le_topNode hB c₀ ∅) rfl ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [hm c₀ _ (hle c₀), Category.assoc, ha, ← Category.assoc, hn, hs]

end SatakeTheory.CoarseFunctor

end
