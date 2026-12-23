import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingCuts
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.StepInsertion

/-!
# The locus of chains with an idle step

The chains with roots that are read over two steps from a chain with two roots are those whose
bundles at nodes read as one agree.

## Main results

* `SatakeTheory.StepInsertion.mem_agreeing`, `SatakeTheory.StepInsertion.exists_hom`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke SSet
  LanglandsTheory.LoopFamilies

namespace SatakeTheory

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {ρ : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}} {h : Y ⟶ ρ.tgt}
  {r : NodeReading ρ h}

/-- The bundles of a chain read over another operation agree at cuts read as one. -/
theorem cutsExtend_readFibre (hr : ∀ n, r.inputs (aroundAll n ∅) = r.inputs n)
    (A : ChainFibre k H X ρ) {n n' : ChainNode (otherOperation ρ h)}
    (e : r.inputs n = r.inputs n') : UnitLocus.CutsExtend
      ((readFibre chainBase_exists_lift chainBase_existsUnique_factor r).obj A).1
      (nodeAt (otherOperation_castHom A.2.symm h).symm n)
      (nodeAt (otherOperation_castHom A.2.symm h).symm n') := by
  obtain ⟨A, rfl⟩ := A
  have hn : r.node (aroundAll n' ∅) ≤ r.node (aroundAll n ∅) :=
    le_of_eq (ChainNode.ext rfl rfl (((hr n').trans e.symm).trans (hr n).symm))
  exact ⟨ChainNode.discHom A.disjoint hn, rfl, A.restrict hn, A.restrict_trans _ _⟩

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ σ σ' : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}} {h : Y ⟶ ρ.tgt}
  {r : NodeReading ρ h} {f : otherOperation ρ h ⟶ σ} {o : ρ ⟶ σ}

section Image

variable (hH : HopfAlgebra.IsReductive k H)
  {hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ}
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)

include hH hR' in
/-- **A chain with one run that is read has a root** when an image of the chain read has. -/
theorem exists_rooted_of_read (hρ : ∃ E : RootSet ρ, ∀ E', E' = E)
    (hσ : ∃ E : RootSet σ, ∀ E', E' = E) (hf : r.Follows (.self σ) f o)
    (hl : ∀ n : ChainNode σ, n.lift o ≤ r.node (n.lift f)) (A : ChainFibre k H X ρ)
    (V : RootedFibre k H X σ)
    {g : ((readFibre chainBase_exists_lift chainBase_existsUnique_factor r).obj A).1 ⟶ V.1.chain}
    (hg : IsMapOver (chainBase k H X) f g) :
    ∃ (a : RootedFibre k H X ρ) (e : forgetObj a = A)
      (l : (transportObj (RootedChainPoint.toBase k H X) hR o a).1 ⟶ V.1),
      readImage hf a ≫ (RootedChainPoint.toChain k H X).map l =
        ((readFibre chainBase_exists_lift chainBase_existsUnique_factor r).map (eqToHom e)).1 ≫
          g := by
  obtain ⟨c, rfl⟩ := A
  obtain ⟨v, rfl⟩ := V
  obtain ⟨D, hD⟩ := hρ
  obtain ⟨E, hE⟩ := hσ
  have hgm := isIso_map_of_isMapOver hg
  obtain ⟨_, _, hal, e⟩ := hg
  have hgo : ChainPoint.Hom.operation g = f :=
    (congrArg Prod.fst e).trans ((Category.id_comp _).trans (Category.comp_id f))
  obtain ⟨φ, ho, hφ⟩ := exists_readMap_eq (rA := r) (rB := .self v.chain.operation)
    (fun m => ⟨m, rfl⟩) hf hl g hgo
  have hφm : ChainPoint.Hom.map φ = ChainPoint.Hom.map g := congrArg ChainPoint.Hom.map hφ
  have : IsIso (ChainPoint.Hom.map φ) := by
    rw [hφm]
    exact hgm
  obtain ⟨w, rfl, ψ, hψ⟩ := exists_rooted_of_image (invertible_runDet_chainPoint hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h) hD (v := v) φ hE
    (hD (RootSet.comap _ E) ▸ RootSet.isComap_comap _ E)
  have hψ' : (RootedChainPoint.toChain k H X).map ψ = φ :=
    hψ.trans (Category.id_comp (show w.chain ⟶ v.chain from φ))
  let a : RootedFibre k H X w.chain.operation := ⟨w, rfl⟩
  obtain ⟨l, ⟨hl₁, hl₂⟩, -⟩ := IsMapOver.existsUnique_factor hR' (g := 𝟙 v.chain.operation)
    (isMapOver_transportHom hR o a) (l := ψ) ⟨rfl, rfl, hal, Prod.ext
      ((congrArg ChainPoint.Hom.operation hψ').trans (ho.trans
        ((Category.id_comp _).trans ((Category.comp_id _).trans (Category.comp_id o))).symm))
      ((congrArg ChainPoint.Hom.map hψ').trans (hφm.trans (congrArg Prod.snd e)))⟩
  refine ⟨a, rfl, l, Eq.trans ?_ ((congrArg (fun m => Subtype.val m ≫ g)
    ((readFibre chainBase_exists_lift chainBase_existsUnique_factor r).map_id _)).trans
      (Category.id_comp g)).symm⟩
  have key : ∀ {φ' : ChainPoint.Hom w.chain v.chain} (_ : φ' = φ)
      {f' : otherOperation w.chain.operation h ⟶ v.chain.operation} (_ : f' = f)
      (hf' : r.Follows (.self v.chain.operation) f' φ'.operation), readMap φ' hf' = g := by
    rintro _ rfl _ rfl _
    exact hφ
  let s : ChainPoint.Hom w.chain (transportObj (RootedChainPoint.toBase k H X) hR o a).1.chain :=
    rootedTransportChain hR o a
  let m : ChainPoint.Hom (transportObj (RootedChainPoint.toBase k H X) hR o a).1.chain v.chain :=
    (RootedChainPoint.toChain k H X).map l
  have hs := follows_transport (hR := hR) hf a
  have hm := NodeReading.follows_self m.operation
  refine (congrArg (ChainPoint.Hom.comp (readMap s hs)) (readMap_self m hm).symm).trans
    ((readMap_comp s m hs hm rfl (hs.comp hm)).symm.trans (key ?_ ?_ _))
  · exact ((RootedChainPoint.toChain k H X).map_comp _ l).symm.trans
      ((congrArg (RootedChainPoint.toChain k H X).map hl₂).trans hψ')
  · obtain ⟨p, q, _, e'⟩ := hl₁
    have hm' : m.operation = eqToHom (p.trans q.symm) := by
      refine (congrArg Prod.fst e').trans ?_
      exact (eqToHom_eq_comp _ p q.symm).symm
    exact (congrArg (_ ≫ ·) hm').trans ((Hecke.eqToHom_conj_comp f _ rfl _ _ rfl).trans
      ((Category.id_comp _).trans (Category.comp_id f)))

end Image

section Signs

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

variable {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}

/-- Maps over an operation take the change of sign at an input to that at its image. -/
theorem inputCentre_comp_of_isMapOver {τ : FactorisationOperation.{u + 1}} {g : τ ⟶ σ}
    {A : (localFibre hL τ).obj} {B : (localFibre hL σ).obj} {φ : A.1 ⟶ B.1}
    (hφ : IsMapOver (chainBase k H X) g ((RootedChainPoint.toChain k H X).map φ))
    {a : Fin τ.src.index.card} (ha : (τ.src.colour a).isHecke = true) {b : Fin σ.src.index.card}
    (hb : (σ.src.colour b).isHecke = true) (h : g.pre.index a = some b) :
    ((inputCentre hL ha).1.app A).1 ≫ φ = φ ≫ ((inputCentre hL hb).1.app B).1 := by
  obtain ⟨_, _, _, e⟩ := hφ
  exact markNeg_naturality_of_operation φ A.2 B.2 g (congrArg Prod.fst e) ha h

end Signs

namespace StepInsertion

variable {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {f' : otherOperation ρ h ⟶ σ'} {o' : ρ ⟶ σ'} {hf : r.Follows (.self σ) f o}
  {hf' : r.Follows (.self σ') f' o'} (J : StepInsertion hL hf hf')

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **The bundles of the chains read agree** at the nodes that are read as one. -/
theorem mem_agreeing (hr : ∀ n, r.inputs (aroundAll n ∅) = r.inputs n)
    (z : (rootPairs hL ρ).obj) :
    J.functor.obj z ∈ agreeing hL {p | r.inputs p.1 = r.inputs p.2} := fun p hp => by
  let A := (readPairs hL r).obj z
  let B : ChainFibre k H X (otherOperation ρ h) := forgetObj (J.functor.obj z)
  have e : A = B :=
    (CategoryTheory.Functor.congr_obj (congrArg BasedFunctor.toFunctor J.forget_eq) z).symm
  obtain ⟨hl, hn⟩ := surjective_and_le_lift_nodeAt A.2.symm B.2.symm
    (chainFibre_hom_operation (eqToHom e))
  exact (cutsExtend_readFibre hr (forgetObj z.fst) hp).map (eqToHom e).1 hl (hn _) (hn _)

variable (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **Chains whose bundles agree at the nodes read as one are read**, when the nodes are read
back. -/
theorem exists_hom (hρ : ∃ E : RootSet ρ, ∀ E', E' = E) (hs : IsStepSpan f f')
    (hl : ∀ n : ChainNode σ, n.lift o ≤ r.node (n.lift f))
    (hl' : ∀ n : ChainNode σ', n.lift o' ≤ r.node (n.lift f'))
    (s : NodeReading (otherOperation ρ h) ρ.hom) (hrs : ∀ m : ChainNode ρ, r.node (s.node m) = m)
    {w : (localFibre hL (otherOperation ρ h)).obj}
    (hw : w ∈ agreeing hL {p | r.inputs p.1 = r.inputs p.2}) :
    ∃ z, Nonempty (J.functor.obj z ⟶ w) := by
  let R := readFibre (chainBase_exists_lift (H := H) (X := X)) chainBase_existsUnique_factor r
  let U := RootedChainPoint.toChain k H X
  have hL₁ := exists_isHomLift_of_leftFibrations hL
  obtain ⟨D₁, D₂, D₃, S, E, E', hD, -, hE, hE', -⟩ := hs.exists_runs
  obtain ⟨A, μ, hμ⟩ := exists_readFibre_hom chainBase_exists_lift chainBase_existsUnique_factor r s
    hrs (forgetObj w) fun n n' e => hw (n, n') e
  let t := transportHom (RootedChainPoint.toBase k H X) hL₁ f w
  let t' := transportHom (RootedChainPoint.toBase k H X) hL₁ f' w
  have ht : IsMapOver (chainBase k H X) f (U.map t) := isMapOver_transportHom hL₁ f w
  have ht' : IsMapOver (chainBase k H X) f' (U.map t') := isMapOver_transportHom hL₁ f' w
  obtain ⟨a, ea, l, hla⟩ := exists_rooted_of_read hH (hR := hL₁)
    (existsUnique_factor_of_leftFibrations hL) hρ ⟨E, hE⟩ hf hl A ((localTransport hL f).obj w)
    ((hμ.comp ht).congr (Category.id_comp f))
  obtain ⟨b, eb, l', hlb⟩ := exists_rooted_of_read hH (hR := hL₁)
    (existsUnique_factor_of_leftFibrations hL) hρ ⟨E', hE'⟩ hf' hl' A ((localTransport hL f').obj w)
    ((hμ.comp ht').congr (Category.id_comp f'))
  have e : (localForget hL ρ).obj a = (localForget hL ρ).obj b := ea.trans eb.symm
  let z : (rootPairs hL ρ).obj := ⟨a, b, eqToIso e, IsHomLift.eqToHom_domain_lift_id e rfl⟩
  have hn : R.map z.iso.hom ≫ R.map (eqToHom eb) = R.map (eqToHom ea) :=
    (R.map_comp _ _).symm.trans (congrArg R.map (eqToHom_trans e eb))
  have h₁ : U.map (J.union.app z ≫ l) =
      ((toReadPairs J.forget_eq z).1 ≫ (R.map (eqToHom ea)).1 ≫ μ.1) ≫ U.map t := by
    refine (U.map_comp _ _).trans ((congrArg (· ≫ U.map l) (J.union_chain z)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hla).trans ?_)
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  have h₂ : U.map (J.kept.app z ≫ l') =
      ((toReadPairs J.forget_eq z).1 ≫ (R.map (eqToHom ea)).1 ≫ μ.1) ≫ U.map t' := by
    refine (U.map_comp _ _).trans ((congrArg (· ≫ U.map l') (J.kept_chain z)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) hlb))).trans ?_)
    refine Eq.trans ?_ ((congrArg (fun n => ((toReadPairs J.forget_eq z).1 ≫ n ≫ μ.1) ≫ U.map t')
      (congrArg Subtype.val hn)))
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (Category.assoc _ _ _)))).symm
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := existsUnique_hom_of_isMapOver hH hs _ ht ht' h₁ h₂
  exact ⟨z, ⟨rootedFibreHom χ ((congrArg ChainPoint.Hom.operation hχ).trans
    (chainFibre_hom_operation (toReadPairs J.forget_eq z ≫ R.map (eqToHom ea) ≫ μ)))⟩⟩

include hH in
/-- **The sign of the first root is the sign at the new step.** -/
theorem map_firstSign (hs : IsStepSpan f f') {a : Fin ρ.src.index.card}
    (ha : (ρ.src.colour a).isHecke = true) {b : Fin σ.src.index.card}
    (hb : (σ.src.colour b).isHecke = true) (hoa : o.pre.index a = some b) {c : Fin Y.index.card}
    (hc : (Y.colour c).isHecke = true) (hfc : f.pre.index c = some b) {d : Fin σ'.src.index.card}
    (hd : (σ'.src.colour d).isHecke = true) (hfd : f'.pre.index c = some d)
    (h1 : inputCentre hL hd = 1) (z : (rootPairs hL ρ).obj) :
    J.functor.map ((firstSign hL ha).1.app z) =
      (inputCentre (ρ := otherOperation ρ h) hL hc).1.app (J.functor.obj z) := by
  let β := (firstSign hL ha).1.app z
  have hβ : forgetMap (J.functor.map β) = 𝟙 _ := eq_of_comp_isIso (J.isIso_toReadPairs z)
    ((J.toReadPairs_naturality β).trans ((congrArg (_ ≫ ·) ((readPairs hL r).map_id z)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))
  refine Subtype.ext ((existsUnique_hom_of_isMapOver hH hs (𝟙 _) (J.isMapOver_union z)
    (J.isMapOver_kept z) (l := J.union.app z ≫ ((inputCentre hL hb).1.app _).1)
    (l' := J.kept.app z) ?_ ?_).unique ⟨congrArg Subtype.val hβ, ?_, ?_⟩ ⟨rfl, ?_, ?_⟩)
  · exact ((RootedChainPoint.toChain k H X).map_comp _ _).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (Category.id_comp _).symm
  · exact (J.union.naturality β).trans (congrArg (J.union.app z ≫ ·)
      (congrArg Subtype.val (localTransport_map_inputCentre hL ha o hb hoa z.fst)))
  · exact (J.kept.naturality β).trans ((congrArg (J.kept.app z ≫ ·)
      (congrArg Subtype.val ((localTransport hL o').map_id z.snd))).trans (Category.comp_id _))
  · exact inputCentre_comp_of_isMapOver (B := (localTransport hL o).obj z.fst)
      (J.isMapOver_union z) hc hb hfc
  · refine (inputCentre_comp_of_isMapOver (B := (localTransport hL o').obj z.snd)
      (J.isMapOver_kept z) hc hd hfd).trans ?_
    rw [h1]
    exact Category.comp_id _

end StepInsertion

end SatakeTheory

end
