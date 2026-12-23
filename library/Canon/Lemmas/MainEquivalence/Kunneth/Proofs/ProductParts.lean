import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ExtensionHom
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GluedLifts
import Canon.Lemmas.MainEquivalence.Kunneth.GluedProducts
import Canon.Lemmas.MainEquivalence.Kunneth.LeftFactors

/-!
# Chains on the curve with a part that is a product

Let a group be the product of two.  Let a chain of modifications on the curve have a part whose
bundles are products with the inverse images of a fixed bundle of the second factor.  Then the whole
chain is such a product as soon as its bundle before the modifications is one, compatibly.  This is
so if the restriction of the chain to discs comes from the first factor: the second factor of the
bundle is then not modified.

## Main definitions

* `MainEquivalence.productPartMap`: the map of products of the map to a part.
* `MainEquivalence.IsProductAt`: the bundle at a node is a product, compatibly with the part.

## Main results

* `MainEquivalence.exists_hom_of_isProductAt`: chains whose bundles are products.
* `MainEquivalence.isProductAt_of_crossChain`: one modification that comes from the first factor.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke ModuleOperation
open AlgebraicGeometry.SchemeTorsor (MapOver PairMaps)

namespace MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {Q : GlobalChain.{u, u + 1} X (hopfGroup k H₁)}
  {a : R ⟶ A.algebra} {q : R ⟶ Q.algebra} {U : InducedGlobalBundles φ₁ A}
  (T : CurveBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) U.chain a)
  (S : CurveBundles (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) Q q)
  (t : GlobalChain.Hom A S.chain)

/-- The map of products of the map of first factors. -/
abbrev productPartMap (h : a ≫ t.map = q) : GlobalChain.Hom T.chain S.chain :=
  T.map S (U.map S.leftFactor t) h

/-- **The bundle at a node is the product** of its first factor and the fixed bundle, compatibly
with the part. -/
def IsProductAt (c : GlobalNode A.operation) : Prop :=
  ∃ (N : GlobalNode Q.operation) (hN : c ≤ N.lift t.operation)
    (m : MapOver (𝟙 _) (A.torsor c) (T.torsor c)),
    (A.restrict hN).hom ≫ m.hom ≫ (T.along c).left = (A.restrict hN).hom ≫ (U.along c).hom ∧
    (t.torsor N).hom ≫ (A.restrict hN).hom ≫ m.hom ≫ (T.along c).right = (S.along N).right

/-- The map to the product is then compatible with the part. -/
theorem torsor_comp_eq (h : a ≫ t.map = q) {N : GlobalNode Q.operation}
    {c : GlobalNode A.operation} (hN : c ≤ N.lift t.operation)
    {m : MapOver (𝟙 _) (A.torsor c) (T.torsor c)}
    (h₁ : (A.restrict hN).hom ≫ m.hom ≫ (T.along c).left = (A.restrict hN).hom ≫ (U.along c).hom)
    (h₂ : (t.torsor N).hom ≫ (A.restrict hN).hom ≫ m.hom ≫ (T.along c).right =
      (S.along N).right) :
    (t.torsor N).hom ≫ (A.restrict hN).hom ≫ m.hom =
      ((productPartMap T S t h).torsor N).hom ≫ (T.restrict hN).hom := by
  have h₃ : ((productPartMap T S t h).torsor N).hom ≫ (T.along _).left =
      (S.along N).left ≫ ((U.map S.leftFactor t).torsor N).hom :=
    PairMaps.mapOver_left _ _ (liftDomain_domainPoint (U.map S.leftFactor t) h N) _
  have h₄ : ((productPartMap T S t h).torsor N).hom ≫ (T.along _).right = (S.along N).right :=
    PairMaps.mapOver_right _ _ (liftDomain_domainPoint (U.map S.leftFactor t) h N) _
  have h₅ : (T.restrict hN).hom ≫ (T.along _).left = (T.along _).left ≫ (U.restrict hN).hom :=
    PairMaps.mapOver_left _ _ (restrictDomain_domainPoint U.chain a hN) _
  have h₆ : (T.restrict hN).hom ≫ (T.along _).right = (T.along _).right :=
    PairMaps.mapOver_right _ _ (restrictDomain_domainPoint U.chain a hN) _
  have h₇ : (S.along N).left ≫ ((U.map S.leftFactor t).torsor N).hom =
    (t.torsor N).hom ≫ (U.along _).hom := U.along_mapTorsor S.leftFactor t N
  have e₁ : (((productPartMap T S t h).torsor N).hom ≫ (T.restrict hN).hom) ≫ (T.along c).left =
      ((t.torsor N).hom ≫ (U.along _).hom) ≫ (U.restrict hN).hom :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₅).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (h₃.trans h₇))))
  have e₂ : (((productPartMap T S t h).torsor N).hom ≫ (T.restrict hN).hom) ≫ (T.along c).right =
      (S.along N).right :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₆).trans h₄)
  refine (T.along c).hom_ext (Eq.trans ?_ e₁.symm) (Eq.trans ?_ e₂.symm)
  · rw [Category.assoc, Category.assoc, h₁, Category.assoc, U.restrict_along]
  · rw [Category.assoc, Category.assoc, h₂]

/-- **A chain with a part that is a product is a product** if its bundles outside the part are. -/
theorem exists_hom_of_isProductAt [IsAlgClosed k] [IsIso t.map] (h : a ≫ t.map = q)
    (ho : IsNodeExtension t.operation) (hd : ∀ c : GlobalCut A.operation,
      (∀ m : GlobalNode Q.operation, m.lift t.operation ≠ c.1) → IsProductAt T S t c.1) :
    ∃ χ : GlobalChain.Hom A T.chain, χ.operation = 𝟙 _ ∧ χ.map = 𝟙 _ ∧
      χ.comp (productPartMap T S t h) = t := by
  have : IsIso (productPartMap T S t h).map := ‹IsIso t.map›
  obtain ⟨χ, h₁, h₂, h₃⟩ := exists_chainHom_of_comp t (productPartMap T S t h)
    (GlobalChain.Hom.id _) (e := 𝟙 A.operation) (ψ := 𝟙 A.algebra) ho
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun c hc hp => by
      obtain ⟨N, hN, m, h₁, h₂⟩ := hd c hc
      refine ⟨N, hN, N, (GlobalNode.lift_id N).ge, (GlobalNode.lift_id c.1).le.trans hN,
        (invOver m).compOver (A.restrict (GlobalNode.lift_id c.1).le) ?_, ?_⟩
      · refine graphsComplement.hom_ext (Eq.trans ?_ (GlobalNode.domainHom_ι ..).symm)
        refine ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (restrictDomain_domainι A.points _))).trans ?_
        rw [IsIso.inv_id, Category.id_comp]
        exact ((congrArg (domainι A.points c.1 ≫ ·)
          (LanglandsStatement.whiskerLeft_testHom_id A.algebra)).trans (Category.comp_id _)).symm
      · have e₁ : ((GlobalChain.Hom.id S.chain).torsor N).hom ≫
            (S.chain.restrict (GlobalNode.lift_id N).ge).hom = 𝟙 _ :=
          (S.restrict_trans (GlobalNode.lift_id N).ge (GlobalNode.lift_id N).le).trans
            (S.restrict_refl N)
        have e₂ : ((t.torsor N).hom ≫ (A.restrict hN).hom ≫ m.hom) ≫ (invOver m).hom ≫
            (A.restrict (GlobalNode.lift_id c.1).le).hom =
              (t.torsor N).hom ≫ (A.restrict ((GlobalNode.lift_id c.1).le.trans hN)).hom := by
          have := hom_comp_invOver m
          rw [Category.assoc, Category.assoc, reassoc_of% this, A.restrict_trans]
        refine Eq.trans ?_ ((congrArg (· ≫ _) e₁).trans (Category.id_comp _)).symm
        exact (congrArg (· ≫ _) (torsor_comp_eq T S t h hN h₁ h₂).symm).trans e₂
  exact ⟨χ, h₁, h₂, h₃.trans (GlobalChain.Hom.comp_id t)⟩

section PartRight

variable [IsIso t.map] (N : GlobalNode Q.operation)

/-- The map from the bundle of the part to the fixed bundle. -/
def partRight : (A.torsor (N.lift t.operation)).tot ⟶ P.tot :=
  have := isIso_liftDomain t.operation t.map t.points_eq N
  (invOver (t.torsor N)).hom ≫ (S.along N).right

theorem torsor_partRight : (t.torsor N).hom ≫ partRight S t N = (S.along N).right := by
  have := isIso_liftDomain t.operation t.map t.points_eq N
  have h₁ := hom_comp_invOver (t.torsor N)
  rw [partRight, reassoc_of% h₁]

theorem partRight_proj (h : a ≫ t.map = q) : partRight S t N ≫ P.proj =
    (A.torsor (N.lift t.operation)).proj ≫ domainPoint A a (N.lift t.operation) := by
  have := isIso_liftDomain t.operation t.map t.points_eq N
  rw [partRight, Category.assoc, (S.along N).right_proj,
    reassoc_of% (invOver (t.torsor N)).isPullback.w]
  exact congrArg (_ ≫ ·) ((IsIso.inv_comp_eq _).2 (liftDomain_domainPoint t h N).symm)

theorem act_partRight : (A.torsor (N.lift t.operation)).act ≫ partRight S t N =
    lift (fst _ _ ≫ partRight S t N) (snd _ _ ≫ algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) ≫ P.act := by
  have := isIso_liftDomain t.operation t.map t.points_eq N
  rw [partRight, reassoc_of% (invOver (t.torsor N)).act_hom, (S.along N).act_right]
  simp

/-- It restricts to the same map at all nodes. -/
theorem restrict_partRight {M : GlobalNode Q.operation} (hM : M ≤ N) :
    (A.restrict (GlobalNode.lift_monotone t.operation hM)).hom ≫ partRight S t M =
      partRight S t N := by
  have := isIso_torsor_hom (A := A) (B := S.chain) t N
  have h₁ : (S.restrict hM).hom ≫ (S.along M).right = (S.along N).right :=
    PairMaps.mapOver_right _ _ (restrictDomain_domainPoint Q q hM) _
  have h₂ := t.naturality hM
  rw [← cancel_epi (t.torsor N).hom, torsor_partRight, ← reassoc_of% h₂, torsor_partRight, h₁]

end PartRight

variable [IsAlgClosed k] (h : a ≫ t.map = q) {φ : H →ₐc[k] H₁}
  (h₂ : (φ : H →ₐ[k] H₁).comp (φ₂ : H₂ →ₐ[k] H) =
    (Algebra.ofId k H₁).comp (Bialgebra.counitAlgHom k H₂))
  {F : ChainPoint.{u, u + 1} X (hopfGroup k H₁)} {τ : ColourOperation.{u + 1}}
  {hF : F.operation = ColourOperation.toFactorisation.obj τ} {D : InducedBundles φ F}
  (v : CrossChain A ⟨τ, D.chain, hF⟩) {m n p : ChainNode F.operation}

include h₂ h in
/-- The map from the bundle of the part to the fixed bundle, on a disc where the modification comes
from the first factor, is a point over the disc. -/
theorem exists_discSection [IsIso t.map] (hp : p.support.Nonempty) (hnp : n ≤ p) (hmp : m ≤ p)
    (d : n.disc F.points ⟶ m.disc F.points) (hd : d.map = 𝟙 F.algebra)
    {M N : GlobalNode Q.operation} (hM : M ≤ N) (hn' : M.lift t.operation ≤ nodeUnder v n)
    (hp' : N.lift t.operation ≤ nodeUnder v p) :
    ∃ s : testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc F.points)) ⟶ P.tot,
      s ≫ P.proj = (v.restriction m).base ≫ domainPoint A a (nodeUnder v m) ∧
      (D.along p).hom ≫ (v.restriction p).torsor.hom ≫ (A.restrict hp').hom ≫ partRight S t N =
        (F.torsor p).proj ≫ functionsTestHom X (ChainNode.discHom F.disjoint hmp) ≫ s := by
  let r := (A.restrict hn').hom ≫ partRight S t M
  have hr : (A.torsor (nodeUnder v n)).act ≫ r = lift (fst _ _ ≫ r)
      (snd _ _ ≫ algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) ≫ P.act := by
    rw [reassoc_of% (A.restrict hn').act_hom, act_partRight]
    simp [r]
  have hr' : r ≫ P.proj = (A.torsor (nodeUnder v n)).proj ≫ domainPoint A a (nodeUnder v n) := by
    rw [Category.assoc, partRight_proj S t M h, reassoc_of% (A.restrict hn').isPullback.w,
      restrictDomain_domainPoint]
  obtain ⟨s, hs⟩ := exists_section_of_trivial h₂ (P := P) (D.along n)
    (r := (v.restriction n).torsor.hom ≫ r) (by
      rw [reassoc_of% (v.restriction n).torsor.act_hom, hr]
      simp)
  have hs' : s ≫ P.proj = (v.restriction n).base ≫ domainPoint A a (nodeUnder v n) := by
    refine (F.torsor n).cancel_proj ?_
    rw [reassoc_of% hs, hr', reassoc_of% (v.restriction n).torsor.isPullback.w,
      reassoc_of% (D.along n).hom_proj]
  refine ⟨functionsTestHom X d ≫ s, ?_, ?_⟩
  · have hb : functionsTestHom X d ≫ (v.restriction n).base ≫ domainι A.points (nodeUnder v n) =
        (v.restriction m).base ≫ domainι A.points (nodeUnder v m) :=
      discToCurve_eq ((v.restriction n).isDiscToCurve.functionsTestHom_comp d)
        ((congrArg (fun x => IsDiscToCurve _ x _) ((congrArg (v.map ≫ ·) hd).trans
          (Category.comp_id v.map))).mpr (v.restriction m).isDiscToCurve)
    rw [Category.assoc, hs', domainPoint, domainPoint, ← reassoc_of% hb]
  · have hpn : nodeUnder v n ≤ nodeUnder v p :=
      v.operation.lift_mono (ColourChain.node_mono _ hnp) (ColourChain.node_support_nonempty _ hp)
    have hnat : (D.restrict hnp).hom ≫ (v.restriction n).torsor.hom =
      (v.restriction p).torsor.hom ≫ (A.restrict hpn).hom := v.naturality hnp hp
    have hd' : functionsTestHom X (ChainNode.discHom F.disjoint hmp) ≫ functionsTestHom X d =
        functionsTestHom X (ChainNode.discHom F.disjoint hnp) :=
      ChainPoint.functionsTestHom_comp _ _ _ ((congrArg (· ≫ _) hd).trans (Category.comp_id _))
    rw [reassoc_of% hd', ← reassoc_of% (F.restrict hnp).isPullback.w, hs,
      reassoc_of% D.restrict_along hnp, reassoc_of% hnat, ← restrict_partRight S t N hM,
      ← Category.assoc (A.restrict hp').hom, A.restrict_trans,
      ← Category.assoc (A.restrict hpn).hom, A.restrict_trans]

include h₂ h in
/-- **The bundle before a modification is a product** if that after it is and the modification comes
from the first factor on discs. -/
theorem isProductAt_of_crossChain [IsIso t.map] [IsIso v.map] (hms : m.support = Set.univ)
    (hm : m.punctured = ∅) (hps : p.support = Set.univ) (hp : p.punctured = Set.univ) (hnp : n ≤ p)
    (hmp : m ≤ p) (d : n.disc F.points ⟶ m.disc F.points) (hd : d.map = 𝟙 F.algebra)
    {M N : GlobalNode Q.operation} (hM : M ≤ N) (hn' : M.lift t.operation ≤ nodeUnder v n)
    (hp' : nodeUnder v p = N.lift t.operation) {c : GlobalNode A.operation}
    (hc : nodeUnder v m = c) : IsProductAt T S t c := by
  subst hc
  have hp₀ : p.support.Nonempty := hps ▸ Set.univ_nonempty
  have hm' : nodeUnder v m ≤ nodeUnder v p :=
    v.operation.lift_mono (ColourChain.node_mono _ hmp) (ColourChain.node_support_nonempty _ hp₀)
  have hnat : (D.restrict hmp).hom ≫ (v.restriction m).torsor.hom =
    (v.restriction p).torsor.hom ≫ (A.restrict hm').hom := v.naturality hmp hp₀
  obtain ⟨s, hs, hs'⟩ := exists_discSection S t h h₂ v hp₀ hnp hmp d hd hM hn' hp'.ge
  let c : GlobalNode A.operation := nodeUnder v m
  let r := (A.restrict hp'.ge).hom ≫ partRight S t N
  have hr : r ≫ P.proj = (A.torsor (nodeUnder v p)).proj ≫ GlobalNode.restrictDomain A.points hm' ≫
      domainPoint A a c := by
    rw [Category.assoc, partRight_proj S t N h, reassoc_of% (A.restrict hp'.ge).isPullback.w,
      restrictDomain_domainPoint, restrictDomain_domainPoint]
  have hr' : (A.torsor (nodeUnder v p)).act ≫ r = lift (fst _ _ ≫ r)
      (snd _ _ ≫ algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) ≫ P.act := by
    rw [reassoc_of% (A.restrict hp'.ge).act_hom, act_partRight]
    simp [r]
  obtain ⟨μ, h₃, h₄⟩ := exists_mapOver_pair h₂ (T.along c)
    (LanglandsTheory.Segal.hasGlueCharts_restriction v hms hm hm' hp)
    (LanglandsTheory.Segal.isPullback_restriction v hms hm hmp hm' hps) (U.along c)
    (A.restrict hm') (v.restriction m).torsor (v.restriction p).torsor (D.restrict hmp) hnat.symm
    (D.along m) (D.along p) (F.restrict hmp) (D.restrict_along hmp) hr hr' hs hs'
  have h₅ := A.restrict_trans hm' hp'.le
  refine ⟨N, hm'.trans hp'.le, μ, ?_, ?_⟩
  · rw [← h₅, Category.assoc, Category.assoc, h₃]
  · rw [← h₅, Category.assoc, h₄, ← Category.assoc (A.restrict hp'.le).hom, A.restrict_trans,
      A.restrict_refl, Category.id_comp, torsor_partRight]

end MainEquivalence
