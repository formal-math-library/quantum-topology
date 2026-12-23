import Canon.Lemmas.MainEquivalence.Isogeny.HeckeChains
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurvePoints
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleAdjoints
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ProductParts

/-!
# Lifts of one modification on the curve to a product

Let a group be the product of two, and let a bundle of the second factor on the curve depend on a
point of affine space.  Let a chain with at most one modification on the curve have a last bundle
that is the product of a bundle of the first factor with one of these.  If its restriction to discs
comes from the first factor, then it has a point over which the whole chain is such a product.

## Main results

* `MainEquivalence.not_mem_pointsOff_toBundleLifts`: chains without modification.
* `MainEquivalence.not_mem_pointsOff_toBundleLifts_of_cross`: chains with one modification.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.Tori
  DerivedGeometry ModuleOperation
open LanglandsTheory (aroundAll aroundAll_mono)

namespace MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H H₁ H₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L : StackLine (bunStack X (hopfGroup k H))}
  {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R)
  (ℓ : LineExtension (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) L₁ L) {ρ : ModuleOperation.{u + 1}}

variable {e ℓ} in
/-- The map of chains to the image of the lift of the last part. -/
abbrev chainOuterMap (q : (bundleLifts e ℓ (toLastPart ρ)).obj) :
    GlobalChain.Hom q.fst.1.chain (partBundles q).chain :=
  RootedGlobalChain.Hom.chain (bundleOuterMap q)

/-- The operations under it. -/
theorem operation_chainOuterMap (q : (bundleLifts e ℓ (toLastPart ρ)).obj) :
    (chainOuterMap q).operation = eqToHom q.fst.2 ≫ toLastPart ρ ≫ eqToHom q.snd.2.symm :=
  fst_map_transportHom_comp (rootedCurveBase_exists_lift L) (a := q.fst) q.iso.hom

instance isIso_map_chainOuterMap (q : (bundleLifts e ℓ (toLastPart ρ)).obj) :
    IsIso (chainOuterMap q).map :=
  isIso_map_bundleOuterMap q

/-- With at most one colour that acts, it extends the last part by a first bundle. -/
theorem isNodeExtension_chainOuterMap (hρ : (actingInputs ρ).Subsingleton)
    (q : (bundleLifts e ℓ (toLastPart ρ)).obj) : IsNodeExtension (chainOuterMap q).operation :=
  (congrArg IsNodeExtension (operation_chainOuterMap e ℓ q)).mpr
    ((isNodeExtension_toLastPart ρ hρ).conj q.fst.2 q.snd.2.symm)

variable [IsAlgClosed k] [Algebra.FiniteType k H₁]

/-- **A chain on the curve with a lift of its last part lifts** if its bundles outside this part are
products. -/
theorem exists_iso_of_isProductAt (hρ : (actingInputs ρ).Subsingleton)
    (q : (bundleLifts e ℓ (toLastPart ρ)).obj) (hd : ∀ c : GlobalCut q.fst.1.chain.operation,
      (∀ m : GlobalNode q.snd.1.1.chain.operation, m.lift (chainOuterMap q).operation ≠ c.1) →
        IsProductAt (factorBundles q) (partBundles q) (chainOuterMap q) c.1) :
    ∃ a, Nonempty (q ≅ (toBundleLifts e ℓ (toLastPart ρ)).obj a) := by
  obtain ⟨χ, h₁, h₂, h₃⟩ := exists_hom_of_isProductAt (factorBundles q) (partBundles q)
    (chainOuterMap q) (affinePoint_factorOuterMap q) (isNodeExtension_chainOuterMap e ℓ hρ q) hd
  exact exists_iso_toBundleLifts (A := (globalChainFunctor φ₁ X).obj q.fst.1.chain) q.fst.2
    (factorOuterMap q) (map_partCoordinates q) χ (h₁.trans (eqToHom_refl _ _).symm)
      ((congrArg IsIso h₂).mpr inferInstance) h₃

/-- **A chain on the curve without modification lifts** with its bundle. -/
theorem not_mem_pointsOff_toBundleLifts (hρ : actingInputs ρ = ∅)
    (b : (bundleLifts e ℓ (toLastPart ρ)).obj)
    (hb : Nontrivial ((bundleLifts e ℓ (toLastPart ρ)).p.obj b)) :
    b ∉ pointsOff (toBundleLifts e ℓ (toLastPart ρ)) := by
  have hA : b.fst.1.chain.operation = ρ := b.fst.2
  have hA' : actingInputs b.fst.1.chain.operation = ∅ :=
    hA.symm.rec (motive := fun σ _ => actingInputs σ = ∅) hρ
  have hM := globalNode_cast hA ((reachedNode ρ).lift (toLastPart ρ)) (inputs_lift_toLastPart ρ _)
  have h₁ : ((reachedNode ρ).lift (toLastPart ρ)).punctured = ∅ := by
    rw [punctured_lift_toLastPart]
    exact Set.eq_empty_of_forall_notMem fun j ⟨a, ha, _⟩ => (hρ ▸ ha : a ∈ (∅ : Set _))
  have key (c : GlobalCut b.fst.1.chain.operation) :
      ((reachedNode ρ).lift (eqToHom b.snd.2)).lift
        (chainOuterMap b).operation = c.1 :=
    (lift_lastPart hA b.snd.2 (operation_chainOuterMap e ℓ b) _).trans (GlobalNode.ext
      ((hM.1.trans hA').trans (Set.subset_empty_iff.1 (hA' ▸ c.1.inputs_subset)).symm)
        ((hM.2.1 h₁).trans c.2.symm))
  obtain ⟨a, ⟨i⟩⟩ := exists_iso_of_isProductAt e ℓ (hρ ▸ Set.subsingleton_empty) b
    fun c hc => (hc _ (key c)).elim
  exact not_mem_pointsOff_of_hom i.hom (CommAlgCat.algEquivOfIso
    ((bundleLifts e ℓ (toLastPart ρ)).p.mapIso i)).symm.toEquiv.nontrivial

variable {φ : H →ₐc[k] H₁} (h₂ : (φ : H →ₐ[k] H₁).comp (φ₂ : H₂ →ₐ[k] H) =
  (Algebra.ofId k H₁).comp (Bialgebra.counitAlgHom k H₂))

include h₂ in
/-- **A modification lifts to a product** if the bundle after it does and its restriction to discs
comes from the first factor. -/
theorem not_mem_pointsOff_of_crossProduct (hρ : (actingInputs ρ).Subsingleton)
    {b : (bundleLifts e ℓ (toLastPart ρ)).obj} {F : ChainPoint.{u, u + 1} X (hopfGroup k H₁)}
    (hK : Nontrivial F.algebra) {τ : ColourOperation.{u + 1}}
    {hF : F.operation = ColourOperation.toFactorisation.obj τ} {D : InducedBundles φ F}
    (v : CrossChain b.fst.1.chain ⟨τ, D.chain, hF⟩) (hv : IsIso v.map)
    (hB : (FactorisationOperation.colour F.operation).isHecke = true)
    (hb : v.operation.inputsBelow = actingInputs b.fst.1.chain.operation) :
    b ∉ pointsOff (toBundleLifts e ℓ (toLastPart ρ)) := by
  have ho := isNodeExtension_chainOuterMap e ℓ hρ b
  obtain ⟨hm, hn, hp⟩ :=
    nodeUnder_lastPart v hB hb b.fst.2 b.snd.2 (operation_chainOuterMap e ℓ b)
  obtain ⟨a, ⟨i⟩⟩ := exists_iso_of_isProductAt e ℓ hρ b fun c hc => by
    have hc' := ((ho.exists_cut_lift_or_start c).resolve_left fun ⟨c', hc'⟩ =>
      hc c'.1 (congrArg Subtype.val hc').symm).1
    exact isProductAt_of_crossChain (factorBundles b) (partBundles b) (chainOuterMap b)
      (affinePoint_factorOuterMap b) h₂ v
      (m := ChainPoint.startNode hB) (n := ChainPoint.endNode hB)
      (p := aroundAll (ChainPoint.endNode hB) Set.univ) rfl rfl rfl rfl
      (aroundAll_mono _ (Set.empty_subset _))
      ⟨subset_rfl, fun _ h => h.elim, fun _ _ _ _ _ => trivial⟩ (𝟙 _) rfl
      (GlobalNode.lift_monotone _ (start_le_of_inputs_eq_empty rfl)) hn.ge hp
      (GlobalNode.ext (hm.trans (congrArg (·.1.inputs) hc').symm)
        ((v.lift_punctured_eq_empty rfl).trans c.2.symm))
  let w : (bundleLifts e ℓ (toLastPart ρ)).p.obj b ≅ F.algebra := @asIso _ _ _ _ v.map hv
  exact not_mem_pointsOff_of_hom i.hom (CommAlgCat.algEquivOfIso
    (((bundleLifts e ℓ (toLastPart ρ)).p.mapIso i).symm ≪≫ w)).toEquiv.nontrivial

include h₂ in
/-- **One modification on the curve lifts to a product at some point** if the bundle after it does
and its restriction to discs comes from the first factor. -/
theorem not_mem_pointsOff_toBundleLifts_of_cross [Algebra.FiniteType k H]
    (hφ : DetTransfer.{u, u + 1} φ) {χ : RatioFamily.{u, u + 1} L}
    (hρ : (actingInputs ρ).Subsingleton) (b : (bundleLifts e ℓ (toLastPart ρ)).obj)
    {F : RootedColourChain.{u, u + 1} k H₁ X} (hF : IsField F.point.chain.algebra)
    (m : RootedCrossChain χ b.fst.1 ((rootedColourFunctor X hφ).obj F))
    (hm : m.chain.operation.inputsBelow = actingInputs b.fst.1.chain.operation) :
    b ∉ pointsOff (toBundleLifts e ℓ (toLastPart ρ)) := by
  intro hb
  let D := bundleLifts e ℓ (toLastPart ρ)
  let A := b.fst.1.chain
  let y : CrossChain A ⟨F.operation, (induced φ F.point.chain).chain, F.operation_eq⟩ := m.chain
  have := hF.nontrivial
  by_cases h₀ : actingInputs ρ = ∅
  · exact not_mem_pointsOff_toBundleLifts e ℓ h₀ b y.map.hom.toRingHom.domain_nontrivial hb
  have hA : A.operation = ρ := b.fst.2
  obtain ⟨a, ha⟩ : (actingInputs A.operation).Nonempty :=
    Set.nonempty_iff_ne_empty.2 (hA ▸ h₀)
  obtain ⟨hk, a', ha', hr⟩ := hm.ge ha
  have hB : (FactorisationOperation.colour F.point.chain.operation).isHecke = true :=
    F.operation_eq ▸ F.operation.hom.points.hecke_of_meets hr (y.operation.pre.points.hecke_of_meets
      ha' hk)
  let g₀ : D.p.obj b ⟶ F.point.chain.algebra := y.map
  obtain ⟨b', n, hn⟩ := D.exists_lift b g₀
  have hb' : b' ∈ pointsOff (toBundleLifts e ℓ (toLastPart ρ)) := fun a ha =>
    ⟨fun l => (hb a ha).false (n ≫ l)⟩
  have eK : b'.fst.1.chain.algebra = F.point.chain.algebra := IsHomLift.codomain_eq D.p g₀ n
  let o : CrossMap b'.fst.1.chain.operation F.operation :=
    y.operation.precomp (eqToHom (b'.fst.2.trans b.fst.2.symm))
  obtain ⟨v, ho, hv⟩ := exists_crossChain_factor (RootedGlobalChain.Hom.chain n.fst.1) y o
    (precomp_eqToHom (b.fst.2.trans b'.fst.2.symm) (fiber_map_fst (rootedCurveBase L) n.fst))
    (eqToHom eK) ((IsHomLift.fac D.p g₀ n).trans (Category.id_comp _)).symm
  have hi : IsIso (eqToHom eK) := inferInstance
  exact not_mem_pointsOff_of_crossProduct e ℓ h₂ hρ hF.nontrivial v ((congrArg IsIso hv).mpr hi) hB
    ((congrArg CrossMap.inputsBelow ho).trans (inputsBelow_precomp_eqToHom _ hm)) hb'

end MainEquivalence
