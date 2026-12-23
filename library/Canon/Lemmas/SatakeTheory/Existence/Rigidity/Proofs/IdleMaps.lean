import Canon.Lemmas.SatakeTheory.Existence.Rigidity.DiscPoints
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.FramedCharts
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.IdleLocus
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SignAlgebra
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TrivialAutomorphisms
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TupleCharts

/-!
# Maps of crystals on the chains whose bundles all agree

An automorphism of a trivial chain with roots is an element of the group over the disc around all
labels together with a system of signs.  Over a chart of the tuples these are the points of an
affine scheme that contracts to a smooth one.  So the space of maps between two crystals on the
chains whose bundles all agree is contractible as soon as it is so on the chart.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions and results

* `SatakeTheory.IdleAut`, `SatakeTheory.idleAut`: the automorphisms;
* `SatakeTheory.exists_idleAlgebra`: they are the points of an affine scheme;
* `SatakeTheory.trivialFibrations_toUnit_mapSpace_idle`: **spaces of maps.**
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory Opposite AlgebraicGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra SSet
  LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
open DerivedGeometry.ClassicalPrestack (ofFunctor restrictPoints restrictPointsι restrictPointsLift)
open LanglandsStatement.FactorisationOperation (colour Label labelMap)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.LocalHecke
open scoped TensorProduct Simplicial

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [ConnectedSpace (PrimeSpectrum H)]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
  {ρ : FactorisationOperation.{u + 1}}

/-- The automorphisms of a trivial chain over its algebra. -/
@[reducible] def IdleAut (y : (ofFunctor (colourTuples X (colour ρ))).obj) : Type u :=
  {g : (trivialIdle hL ρ hH).obj y ⟶ (trivialIdle hL ρ hH).obj y // (idleFibre hL ρ).p.map g = 𝟙 _}

variable {hL hH}

/-- The underlying map of chains with roots. -/
@[reducible]
def IdleAut.rooted {y : (ofFunctor (colourTuples X (colour ρ))).obj} (g : IdleAut hL hH y) :
    tupleRoots ρ y.2.1 y.2.2 hH ⟶ tupleRoots ρ y.2.1 y.2.2 hH :=
  g.1.hom.1

/-- It lies over the identity of the operation. -/
theorem IdleAut.operation_eq {y : (ofFunctor (colourTuples X (colour ρ))).obj}
    (g : IdleAut hL hH y) : (RootedChainPoint.Hom.chain g.rooted).operation = 𝟙 ρ :=
  (LanglandsSpectral.fiber_map_fst (RootedChainPoint.toBase k H X) g.1.hom).trans
    (eqToHom_refl _ _)

variable (h : (colour ρ).isHecke = true)

/-- The automorphism given by an element of the group on the disc and signs. -/
def idleAut (y : (ofFunctor (colourTuples X (colour ρ))).obj)
    (a : testScheme (functionsFunctor.obj ((startAround h).disc y.2.1)) ⟶ hopfGroup k H)
    {ε : RootSet ρ → y.1} (hε : IsSignSystem ε) : IdleAut hL hH y :=
  have hc := chain_trivialAutomorphism (hx := y.2.2) hH h a hε
  ⟨⟨⟨trivialAutomorphism (hx := y.2.2) hH h a hε, IsHomLift.of_fac' _ _ _ rfl rfl
    ((congrArg ChainPoint.Hom.operation hc).trans
      ((Category.id_comp _).trans (Category.id_comp _)).symm)⟩⟩, congrArg ChainPoint.Hom.map hc⟩

/-- The automorphism determines the element and the signs. -/
theorem idleAut_injective {y : (ofFunctor (colourTuples X (colour ρ))).obj}
    {a a' : testScheme (functionsFunctor.obj ((startAround h).disc y.2.1)) ⟶ hopfGroup k H}
    {ε ε' : RootSet ρ → y.1} {hε : IsSignSystem ε} {hε' : IsSignSystem ε'}
    (e : idleAut (hL := hL) (hH := hH) h y a hε = idleAut h y a' hε') : a = a' ∧ ε = ε' := by
  have e' : trivialAutomorphism (hx := y.2.2) hH h a hε = trivialAutomorphism hH h a' hε' :=
    congrArg IdleAut.rooted e
  constructor
  · have hc := (chain_trivialAutomorphism (hx := y.2.2) hH h a hε).symm.trans
      ((congrArg RootedChainPoint.Hom.chain e').trans (chain_trivialAutomorphism hH h a' hε'))
    exact (nodeValue_translateChain h _ _ _ a).symm.trans
      ((congrArg (nodeValue · (startAround h)) hc).trans (nodeValue_translateChain h _ _ _ a'))
  · exact (trivialSign_trivialAutomorphism (hx := y.2.2) hH h a hε).symm.trans
      ((congrArg trivialSign e').trans (trivialSign_trivialAutomorphism hH h a' hε'))

/-- Equal elements and signs give equal automorphisms. -/
theorem idleAut_congr {y : (ofFunctor (colourTuples X (colour ρ))).obj}
    {a a' : testScheme (functionsFunctor.obj ((startAround h).disc y.2.1)) ⟶ hopfGroup k H}
    {ε ε' : RootSet ρ → y.1} {hε : IsSignSystem ε} {hε' : IsSignSystem ε'} (ha : a = a')
    (he : ε = ε') : idleAut (hL := hL) (hH := hH) h y a hε = idleAut h y a' hε' := by
  subst ha he
  rfl

/-- Every automorphism is given by an element and signs. -/
theorem idleAut_nodeValue {y : (ofFunctor (colourTuples X (colour ρ))).obj}
    (g : IdleAut hL hH y) :
    idleAut h y (nodeValue (RootedChainPoint.Hom.chain g.rooted) (startAround h))
      (isSignSystem_trivialSign g.rooted) = g :=
  Subtype.ext (ObjectProperty.hom_ext _ (Subtype.ext
    (eq_trivialAutomorphism hH h g.rooted g.operation_eq g.2)))

/-- The automorphisms are natural. -/
theorem map_idleAut {y y' : (ofFunctor (colourTuples X (colour ρ))).obj} (φ : y ⟶ y')
    {a : testScheme (functionsFunctor.obj ((startAround h).disc y.2.1)) ⟶ hopfGroup k H}
    {a' : testScheme (functionsFunctor.obj ((startAround h).disc y'.2.1)) ⟶ hopfGroup k H}
    {ε : RootSet ρ → y.1} {ε' : RootSet ρ → y'.1} (hε : IsSignSystem ε) (hε' : IsSignSystem ε')
    (d : (startAround h).disc y.2.1 ⟶ (startAround h).disc y'.2.1) (hd : d.map = φ.1)
    (ha : functionsTestHom X d ≫ a = a') (he : ∀ D, φ.1.hom (ε D) = ε' D) :
    (trivialIdle hL ρ hH).map φ ≫ (idleAut h y' a' hε').1 =
      (idleAut h y a hε).1 ≫ (trivialIdle hL ρ hH).map φ := by
  subst ha
  obtain rfl : (fun D => φ.1.hom (ε D)) = ε' := funext he
  refine ObjectProperty.hom_ext _ (Subtype.ext ?_)
  exact trivialAutomorphism_natural hH h _ a hε d hd


include h in
/-- The automorphisms over the points of an affine scheme, for a colour of Hecke kind. -/
theorem exists_idleAlgebra_of_isHecke {A : Type u} [CommRing A] [Algebra k A]
    (x : (colourTuples X (colour ρ)).obj (CommAlgCat.of k A)) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (_ : Algebra A C) (_ : IsScalarTower k A C)
      (_ : ContractsToSmooth A C) (α : ∀ z : (coyoneda.obj (op (CommAlgCat.of k A))).Elements,
        {γ : CommAlgCat.of k C ⟶ z.1 //
          CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C) ≫ γ = z.2} →
            IdleAut hL hH ((pointChart x).obj z)), (∀ z, Function.Bijective (α z)) ∧
      ∀ {z w : (coyoneda.obj (op (CommAlgCat.of k A))).Elements} (g : z ⟶ w) γ δ,
        γ.1 ≫ g.1 = δ.1 → (trivialIdle hL ρ hH).map ((pointChart x).map g) ≫ (α w δ).1 =
          (α z γ).1 ≫ (trivialIdle hL ρ hH).map ((pointChart x).map g) := by
  have : Algebra.Smooth k H := hH.1
  have : Finite (RootSet ρ) := Finite.of_injective RootSet.carrier fun _ _ => RootSet.ext
  let N := startAround h
  have hN {R : CommAlgCat.{u} k} (y : Label ρ → (testScheme R ⟶ X)) : (N.disc y).punctured = ∅ :=
    Finset.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hp
      exact hi.elim
  obtain ⟨B₁, _, _, _, _, hB₁, κ, hκ⟩ := exists_discPoints (N.disc x.1) (hN _) H
  obtain ⟨B₂, _, _, _, ε₀, h₁, h₂, hu⟩ :=
    exists_signAlgebra k (RootSet ρ) {t | RootSet.IsSplit t.1 t.2.1 t.2.2}
  obtain ⟨E, _, _, _, _, b, c, hE, sq, hi⟩ := ContractsToSmooth.exists_pushout (k := k) hB₁
    (ContractsToSmooth.of_smooth (A := A) (A ⊗[k] B₂))
  let P := colourTuples X (colour ρ)
  let f (z : (coyoneda.obj (op (CommAlgCat.of k A))).Elements) :
      N.disc x.1 ⟶ N.disc ((pointChart x).obj z).2.1 := discChange N z.2 fun _ => rfl
  have hf (z) : ∀ p ∈ (N.disc x.1).points, testHom (f z).map ≫ p ∈
      (N.disc ((pointChart x).obj z).2.1).points := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩
  let T (z : (coyoneda.obj (op (CommAlgCat.of k A))).Elements) : Type u :=
    {γ : CommAlgCat.of k E ⟶ z.1 // CommAlgCat.ofHom (IsScalarTower.toAlgHom k A E) ≫ γ = z.2}
  let β (z) (γ : T z) : {β : B₁ →ₐ[k] z.1 // ∀ r, β (algebraMap A B₁ r) = z.2.hom r} :=
    ⟨(b ≫ γ.1).hom, fun r => (congrArg (fun t => (t ≫ γ.1).hom r) hi).trans
      (congrArg (fun t => t.hom r) γ.2)⟩
  let a (z) (γ : T z) : H →ₐ[k] functionsFunctor.obj (N.disc ((pointChart x).obj z).2.1) :=
    κ (f z) (hN _) (hf z) (β z γ)
  let σ (z) (γ : T z) : B₂ →ₐ[k] z.1 :=
    (c ≫ γ.1).hom.comp (Algebra.TensorProduct.includeRight : B₂ →ₐ[k] A ⊗[k] B₂)
  have hε₀ : IsSignSystem ε₀ := ⟨h₁, fun {D₁ D₂ D₃} h => h₂ (D₁, D₂, D₃) h⟩
  have hcA (z) (γ : T z) (r : A) : (c ≫ γ.1).hom (r ⊗ₜ[k] (1 : B₂)) = z.2.hom r :=
    (congrArg (fun t => (t ≫ γ.1).hom r) sq.w).symm.trans ((β z γ).2 r)
  refine ⟨E, _, _, _, ‹_›, hE, fun z γ => idleAut h _ (algHomEquivSpec (a z γ))
    (hε₀.map (σ z γ).toRingHom), fun z => ⟨fun γ γ' e => ?_, fun g => ?_⟩,
      fun {z w} g γ δ e => ?_⟩
  · obtain ⟨e₁, e₂⟩ := idleAut_injective h e
    have hb : β z γ = β z γ' := (κ (f z) (hN _) (hf z)).injective (algHomEquivSpec.injective e₁)
    have hs : σ z γ = σ z γ' := (hu z.1 _ (hε₀.map (σ z γ).toRingHom).mul_self
      fun t ht => (hε₀.map (σ z γ).toRingHom).mul_eq ht).unique (fun _ => rfl) fun D =>
        (congrFun e₂ D).symm
    refine Subtype.ext (sq.hom_ext (CommAlgCat.hom_ext (congrArg Subtype.val hb))
      (CommAlgCat.hom_ext (Algebra.TensorProduct.ext (AlgHom.ext fun r => ?_) hs)))
    exact (hcA z γ r).trans (hcA z γ' r).symm
  · let ε₁ : RootSet ρ → z.1 := trivialSign g.rooted
    have hε₁ : IsSignSystem ε₁ := isSignSystem_trivialSign g.rooted
    let β₁ := (κ (f z) (hN _) (hf z)).symm
      (algHomEquivSpec.symm (nodeValue (RootedChainPoint.Hom.chain g.rooted) N))
    obtain ⟨γ₂, hγ₂, -⟩ := hu z.1 ε₁ hε₁.mul_self fun t ht => hε₁.mul_eq ht
    let γ : CommAlgCat.of k E ⟶ z.1 := sq.desc (CommAlgCat.ofHom β₁.1)
      (CommAlgCat.ofHom (Algebra.TensorProduct.productMap z.2.hom γ₂))
        (CommAlgCat.hom_ext (AlgHom.ext fun r => (β₁.2 r).trans
          (Algebra.TensorProduct.productMap_left_apply z.2.hom γ₂ r).symm))
    have hb : b ≫ γ = CommAlgCat.ofHom β₁.1 := sq.inl_desc _ _ _
    have hc : c ≫ γ = CommAlgCat.ofHom (Algebra.TensorProduct.productMap z.2.hom γ₂) :=
      sq.inr_desc _ _ _
    have hγ : CommAlgCat.ofHom (IsScalarTower.toAlgHom k A E) ≫ γ = z.2 :=
      (congrArg (· ≫ γ) hi.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hb).trans (CommAlgCat.hom_ext (AlgHom.ext β₁.2))))
    refine ⟨⟨γ, hγ⟩, Eq.trans (idleAut_congr h ?_ (funext fun D => ?_)) (idleAut_nodeValue h g)⟩
    · have e : β z ⟨γ, hγ⟩ = β₁ := Subtype.ext (congrArg CommAlgCat.Hom.hom hb)
      exact (congrArg (fun t => algHomEquivSpec (κ (f z) (hN _) (hf z) t)) e).trans
        ((congrArg algHomEquivSpec (Equiv.apply_symm_apply _ _)).trans
          (algHomEquivSpec.apply_symm_apply _))
    · exact (congrArg (fun t => t.hom (1 ⊗ₜ[k] ε₀ D)) hc).trans
        ((Algebra.TensorProduct.productMap_right_apply z.2.hom γ₂ _).trans (hγ₂ D))
  · let d : N.disc ((pointChart x).obj z).2.1 ⟶ N.disc ((pointChart x).obj w).2.1 :=
      discChange N g.1 fun i => congrFun (congrArg Subtype.val ((pointChart x).map g).2).symm i
    refine map_idleAut h ((pointChart x).map g) _ _ d rfl ?_ fun D => ?_
    · have key {f₁ f₂ : N.disc x.1 ⟶ N.disc ((pointChart x).obj w).2.1} (e : f₁ = f₂) (h₁ h₂ β₁ β₂)
          (e' : β₁.1 = β₂.1) : κ f₁ (hN _) h₁ β₁ = κ f₂ (hN _) h₂ β₂ := by
        subst e
        exact congrArg _ (Subtype.ext e')
      have hfd : f z ≫ d = f w := PuncturedDiscData.Hom.ext g.2
      refine (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec ?_)
      exact (hκ (f z) d (hN _) (hN _) (hf z) (hfd ▸ hf w) (β z γ)).symm.trans (key hfd _ _ _ _
        (congrArg (fun t => (b ≫ t).hom) e))
    · exact congrArg (fun t => (c ≫ t).hom (1 ⊗ₜ[k] ε₀ D)) e

/-- Over a colour that is not of Hecke kind there are no automorphisms. -/
theorem IdleAut.eq_id (h : (colour ρ).isHecke ≠ true)
    {y : (ofFunctor (colourTuples X (colour ρ))).obj} (g : IdleAut hL hH y) : g.1 = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ (Subtype.ext (RootedChainPoint.Hom.ext'
    (ChainPoint.Hom.ext' g.operation_eq g.2 fun n => absurd n.isHecke h)
      fun {_ D} _ _ _ => absurd D.isHecke h))

/-- **The automorphisms over the points of an affine scheme** of tuples are the points of one that
contracts to a smooth one over it. -/
theorem exists_idleAlgebra {A : Type u} [CommRing A] [Algebra k A]
    (x : (colourTuples X (colour ρ)).obj (CommAlgCat.of k A)) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (_ : Algebra A C) (_ : IsScalarTower k A C)
      (_ : ContractsToSmooth A C) (α : ∀ z : (coyoneda.obj (op (CommAlgCat.of k A))).Elements,
        {γ : CommAlgCat.of k C ⟶ z.1 //
          CommAlgCat.ofHom (IsScalarTower.toAlgHom k A C) ≫ γ = z.2} →
            IdleAut hL hH ((pointChart x).obj z)), (∀ z, Function.Bijective (α z)) ∧
      ∀ {z w : (coyoneda.obj (op (CommAlgCat.of k A))).Elements} (g : z ⟶ w) γ δ,
        γ.1 ≫ g.1 = δ.1 → (trivialIdle hL ρ hH).map ((pointChart x).map g) ≫ (α w δ).1 =
          (α z γ).1 ≫ (trivialIdle hL ρ hH).map ((pointChart x).map g) := by
  by_cases h : (colour ρ).isHecke = true
  · exact exists_idleAlgebra_of_isHecke h x
  have : Algebra.Smooth A A := ⟨inferInstance, inferInstance⟩
  refine ⟨A, _, _, _, inferInstance, .of_smooth A, fun z _ => ⟨𝟙 _, (idleFibre hL ρ).p.map_id _⟩,
    fun z => ⟨fun γ δ _ => Subtype.ext (γ.2.trans δ.2.symm), fun g =>
      ⟨⟨z.2, rfl⟩, Subtype.ext (g.eq_id h).symm⟩⟩, fun g _ _ _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- **Spaces of maps of crystals on the chains whose bundles all agree** are contractible when they
are so on a chart of their tuples. -/
theorem trivialFibrations_toUnit_mapSpace_idle {A : Type u} [CommRing A] [Algebra k A]
    {x : (colourTuples X (colour ρ)).obj (CommAlgCat.of k A)} (hx : IsTupleChart (colour ρ) x)
    {a b : (Prestack.QCoh (idleFibre hL ρ).deRham : SSet.{u + 1}) _⦋0⦌}
    (hab : HasContractibleMaps
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
        ((specToFunctor x).comp (trivialIdle hL ρ hH)))).app _ a)
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
        ((specToFunctor x).comp (trivialIdle hL ρ hH)))).app _ b)) :
    SSet.trivialFibrations (toUnit
      ((Prestack.QCoh (idleFibre hL ρ).deRham : SSet.{u + 1}).mapSpace a b)) := by
  obtain ⟨B, _, _, _, _, _, t, ht, ht'⟩ := hx.exists_pairs
  obtain ⟨C, _, _, _, _, hC, α, hα, hα'⟩ := exists_idleAlgebra (hL := hL) (hH := hH) x
  exact trivialFibrations_toUnit_mapSpace_of_frames (trivialIdle_comp_chainTuples hL hH)
    (fun b _ p => exists_hom_trivialIdle hL hH b p) x hx.exists_lift t ht ht' hC α hα hα' hab

end SatakeTheory

end
