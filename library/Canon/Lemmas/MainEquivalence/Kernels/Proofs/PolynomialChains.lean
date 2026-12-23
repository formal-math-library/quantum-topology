import Canon.Lemmas.MainEquivalence.Irregular.OrbitPointMaps
import Canon.Lemmas.MainEquivalence.Kernels.CommonExtensions
import Canon.Lemmas.MainEquivalence.Kernels.PolynomialLines
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ConstantChainRoots
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartCover

/-!
# Chains at disjoint labels over affine spaces

A chain of modifications at disjoint labels is the image of a chain with a step for each label.
Over an affine space over a smooth domain the steps have roots after an extension of the domain:
the relative determinants become free after a localisation, and the maps of roots are determined by
those at the origin.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_hasRoots`: roots of independent steps.
* `SatakeTheory.MainEquivalence.exists_common_extension`: maps of roots over maps of chains.
* `SatakeTheory.MainEquivalence.exists_hom_transport_of_polynomial`: chains with roots are images.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  LanglandsStatement.FactorisationOperation DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open MvPolynomial (C aeval aeval_C aeval_zero constantCoeff_map mapAlgHom map_C)
open SatakeTheory.LocalHecke (localFibre localTransport)
open SatakeTheory.OneLabel (chainsOver)

namespace SatakeTheory.MainEquivalence

/-- A domain with a prime over zero in an algebra of finite type embeds into a smooth domain under
the algebra. -/
theorem exists_injective_smooth_domain {k : Type u} [Field k] [PerfectField k]
    {S A : CommAlgCat.{u} k} [Algebra.FiniteType k A] (i : S ⟶ A) (Q : PrimeSpectrum A)
    (hQ : Q.asIdeal.comap i.hom = ⊥) : ∃ (S' : CommAlgCat.{u} k) (_ : Algebra.Smooth k S')
      (_ : IsDomain S') (j : A ⟶ S'), Function.Injective (i ≫ j).hom := by
  let Ω := FractionRing (A ⧸ Q.asIdeal)
  let κ : A →ₐ[k] Ω := (IsScalarTower.toAlgHom k (A ⧸ Q.asIdeal) Ω).comp (Ideal.Quotient.mkₐ k _)
  obtain ⟨S', _, _, _, _, _, _, -, j, -, h, -⟩ := _root_.MainEquivalence.exists_smooth_domain κ
    (Algebra.ofId k Ω) (g := 1) (by rw [map_one]; exact one_ne_zero)
  refine ⟨CommAlgCat.of k S', inferInstance, inferInstance, CommAlgCat.ofHom j, .of_comp (h ▸
    (injective_iff_map_eq_zero (κ.comp i.hom)).2 fun x hx => Ideal.mem_bot.1 (hQ.le ?_))⟩
  exact (Ideal.Quotient.eq_zero_iff_mem (I := Q.asIdeal)).1
    (IsFractionRing.injective (A ⧸ Q.asIdeal) Ω (hx.trans (map_zero _).symm))

section Operations

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}

/-- A map of objects over an operation gives one of their images along a map of operations. -/
theorem exists_map_of_isMapOver {ρ σ : B} {o : ρ ⟶ σ} {a b : (operationFibre p hlift hfac ρ).obj}
    {a' b' : (operationFibre p hlift hfac σ).obj} {c : a.1 ⟶ a'.1} {d : b.1 ⟶ b'.1}
    (hc : IsMapOver p o c) (hd : IsMapOver p o d) (β : a ⟶ b) : ∃ (γ : a' ⟶ b')
      (h : (operationFibre p hlift hfac σ).p.obj a' = (operationFibre p hlift hfac ρ).p.obj a)
      (h' : (operationFibre p hlift hfac ρ).p.obj b = (operationFibre p hlift hfac σ).p.obj b'),
      (operationFibre p hlift hfac σ).p.map γ =
        eqToHom h ≫ (operationFibre p hlift hfac ρ).p.map β ≫ eqToHom h' := by
  obtain ⟨_, _, h, hc⟩ := hc
  obtain ⟨_, _, h', hd⟩ := hd
  obtain ⟨γ, ⟨hγ, -⟩, -⟩ := hfac c (β.1 ≫ d) (Prod.mkHom (eqToHom (a'.2.trans b'.2.symm))
    (eqToHom h.symm ≫ (p.map β.1).2 ≫ eqToHom h')) (by
      rw [hc, p.map_comp, hd]
      exact Prod.ext (by simp [fiber_map_fst p β]) (by simp))
  exact ⟨⟨γ, IsHomLift.of_fac' _ _ _ a'.2 b'.2 ((congrArg Prod.fst hγ).trans (by simp))⟩, h.symm,
    h', congrArg Prod.snd hγ⟩

end Operations

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (hH : IsReductive k H)
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {ρ σ : FactorisationOperation.{u + 1}}

/-- A map of roots over a map of chains over an operation is one over the operation. -/
theorem exists_forgetMap_eq {a b : RootedFibre k H X σ} {φ : forgetObj a ⟶ forgetObj b}
    {l : a.1 ⟶ b.1} (h : (RootedChainPoint.toChain k H X).map l = φ.1) :
    ∃ l : a ⟶ b, forgetMap l = φ := by
  have := φ.2
  exact ⟨⟨l, IsHomLift.of_fac' _ _ _ a.2 b.2 ((congrArg (fun c => ((chainBase k H X).map c).1)
    h).trans (IsHomLift.fac' (chainBase k H X ⋙ CategoryTheory.Prod.fst _ _) (𝟙 σ) φ.1))⟩,
    Subtype.ext h⟩

/-- Maps of chains with roots factor through maps of chains when their maps of algebras do. -/
theorem exists_factor_forgetMap {y v z : (localFibre hL σ).obj} {γ : forgetObj y ⟶ forgetObj v}
    {g : (localFibre hL σ).p.obj y ⟶ (localFibre hL σ).p.obj v}
    (hγ : (chainsOver k H X σ).p.map γ = g) {n : y ⟶ z}
    (w : (localFibre hL σ).p.obj v ⟶ (localFibre hL σ).p.obj z)
    (h : (localFibre hL σ).p.map n = g ≫ w) : ∃ f : forgetObj v ⟶ forgetObj z,
      (chainsOver k H X σ).p.map f = w ∧ γ ≫ f = forgetMap n := by
  subst hγ
  exact (chainsOver k H X σ).exists_factor γ (forgetMap n) w h

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

include hH in
/-- A chain with one run over polynomials has roots after a localisation of the coefficients. -/
theorem exists_forall_rooted {S I : Type u} [CommRing S] [IsDomain S]
    (B : ChainPoint.{u, u + 1} X (hopfGroup k H)) [hB : Subsingleton (RootSet B.operation)]
    (e : MvPolynomial I S ≃+* B.algebra) : ∃ r : S, r ≠ 0 ∧
      ∀ {D : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : B ⟶ D)
        [Subsingleton (RootSet D.operation)], IsUnit ((ChainPoint.Hom.map f).hom (e (C r))) →
          ∃ w : RootedChainPoint.{u, u + 1} k H X, w.chain = D := by
  by_cases hE : Nonempty (RootSet B.operation)
  · obtain ⟨E⟩ := hE
    have := invertible_runDet_chainPoint hH B E
    obtain ⟨ψ, n, r, hr, h⟩ := Module.Invertible.exists_dual_apply_eq_map_C e (M := B.RunDet E)
    refine ⟨r, hr, fun {D} f _ hu => exists_rooted_of_scalars D fun F => ?_⟩
    have := invertible_runDet_chainPoint hH D F
    obtain ⟨q, hq, -⟩ := exists_runPushMap hH f (D := E) (D' := F)
      (hB.elim E (RootSet.comap _ F) ▸ RootSet.isComap_comap _ F)
    exact exists_bijective_of_span
      (span_singleton_eq_top q.toAddMonoidHom (map_smulₛₗ q) hq n ψ (h ▸ hu))
  · exact ⟨1, one_ne_zero, fun {D} f _ _ => exists_rooted_of_scalars D fun F =>
      (hE ⟨RootSet.comap (ChainPoint.Hom.operation f) F⟩).elim⟩

include hH in
/-- **Chains with independent steps over polynomials have roots** after a localisation of the
coefficients. -/
theorem exists_forall_hasRoots {S I : Type u} [CommRing S] [IsDomain S]
    (hρ : ∀ a b, ¬ Precedes ρ a b) (b : (chainsOver k H X ρ).obj)
    (e : MvPolynomial I S ≃+* b.1.algebra) : ∃ r : S, r ≠ 0 ∧ ∀ {b' : (chainsOver k H X ρ).obj}
      (m : b ⟶ b'), IsUnit ((ChainPoint.Hom.map m.1).hom (e (C r))) →
        ∃ w : RootedChainPoint.{u, u + 1} k H X, w.chain = b'.1 := by
  choose P f hf using fun a : heckeInputs ρ => Factorisation.exists_isInputPart ρ a
  let T (a) := operationTransport (chainBase k H X) chainBase_exists_lift
    chainBase_existsUnique_factor (f a)
  let t (a b) := transportHom (chainBase k H X) chainBase_exists_lift (f a) b
  have ht (a b) : IsMapOver (chainBase k H X) (f a) (t a b) :=
    isMapOver_transportHom chainBase_exists_lift (f a) b
  have hS (a) (b : (chainsOver k H X (P a)).obj) : Subsingleton (RootSet b.1.operation) :=
    (congrArg RootSet b.2.symm).rec ⟨(hf a).eq_of_rootSet⟩
  have hi (a) : IsIso (ChainPoint.Hom.map (t a b)) := isIso_map_of_isMapOver (ht a b)
  choose r hr h using fun a => have := hS a ((T a).obj b)
    exists_forall_rooted hH ((T a).obj b).1
      (e.trans (CommAlgCat.algEquivOfIso (asIso (ChainPoint.Hom.map (t a b)))).toRingEquiv)
  have := Fintype.ofFinite (heckeInputs ρ)
  refine ⟨∏ a, r a, Finset.prod_ne_zero_iff.2 fun a _ => hr a, fun {b'} m hu =>
    exists_rooted_of_parts hH b' hρ fun a => ?_⟩
  have hm : t a b ≫ ((T a).map m).1 = m.1 ≫ t a b' :=
    (existsUnique_transportMap _ _ chainBase_existsUnique_factor (f a) m).choose_spec.1.2
  have := hS a ((T a).obj b')
  obtain ⟨w, hw⟩ := h a ((T a).map m).1 (by
    refine (congrArg (fun c => IsUnit ((ChainPoint.Hom.map c).hom (e (C (r a))))) hm).mpr ?_
    exact (isUnit_of_dvd_unit (map_dvd ((ChainPoint.Hom.map m.1).hom.toRingHom.comp
      (e.toRingHom.comp C)) (Finset.dvd_prod_of_mem r (Finset.mem_univ a))) hu).map
        (ChainPoint.Hom.map (t a b')).hom)
  obtain ⟨π, hπ⟩ : ∃ π : b'.1 ⟶ w.chain, IsMapOver (chainBase k H X) (f a) π :=
    hw ▸ ⟨t a b', ht a b'⟩
  exact ⟨P a, f a, w, π, hf a, hπ⟩

variable [hσ : Subsingleton (RootSet σ)] [hσ' : Nonempty (RootSet σ)] {S : CommAlgCat.{u} k}
  {I : Type u} [Finite I]

include hH in
/-- **Chains with one run over polynomials** whose chains are the same have a common image after an
extension of the coefficients. -/
theorem exists_common_extension {S₁ : CommAlgCat.{u} k} [Algebra.FiniteType k S₁]
    {y v : (localFibre hL σ).obj}
    (e : CommAlgCat.of k (MvPolynomial I S) ≅ (localFibre hL σ).p.obj y)
    (e₁ : CommAlgCat.of k (MvPolynomial I S₁) ≅ (localFibre hL σ).p.obj v) (i : S ⟶ S₁)
    {γ : forgetObj y ⟶ forgetObj v} (hγ : (chainsOver k H X σ).p.map γ =
      e.inv ≫ CommAlgCat.ofHom (mapAlgHom i.hom) ≫ e₁.hom)
    (p : PrimeSpectrum S₁) (hp : p.asIdeal.comap i.hom = ⊥) :
    ∃ (S' : CommAlgCat.{u} k) (_ : Algebra.Smooth k S') (_ : IsDomain S') (q : S ⟶ S')
      (_ : Function.Injective q.hom) (y' : (localFibre hL σ).obj) (η : y ⟶ y')
      (e' : CommAlgCat.of k (MvPolynomial I S') ≅ (localFibre hL σ).p.obj y'),
        (localFibre hL σ).p.map η = e.inv ≫ CommAlgCat.ofHom (mapAlgHom q.hom) ≫ e'.hom ∧
          Nonempty (v ⟶ y') := by
  let P (R : CommAlgCat.{u} k) := CommAlgCat.of k (MvPolynomial I R)
  let M {R R' : CommAlgCat.{u} k} (f : R ⟶ R') : P R ⟶ P R' := CommAlgCat.ofHom (mapAlgHom f.hom)
  let o (R : CommAlgCat.{u} k) : P R ⟶ R :=
    CommAlgCat.ofHom ((aeval (0 : I → R)).restrictScalars k)
  have ho {R R' W : CommAlgCat.{u} k} (f : R ⟶ R') (w : R' ⟶ W) :
      M f ≫ o R' ≫ w = o R ≫ f ≫ w := by
    have h : M f ≫ o R' = o R ≫ f := CommAlgCat.hom_ext (AlgHom.ext fun r => (aeval_zero _).trans
      ((constantCoeff_map f.hom.toRingHom r).trans (congrArg f.hom (aeval_zero r).symm)))
    rw [← Category.assoc, h, Category.assoc]
  have hs (v : (localFibre hL σ).obj) : Subsingleton (RootSet v.1.chain.operation) :=
    (congrArg RootSet v.2.symm).rec hσ
  have hn (v : (localFibre hL σ).obj) : Nonempty (RootSet v.1.chain.operation) :=
    (congrArg RootSet v.2.symm).rec hσ'
  -- the maps of chains at the origin lift to the roots over a smooth domain
  obtain ⟨y₀, m₀, ε₀, hm₀⟩ := (localFibre hL σ).exists_lift_iso y (e.inv ≫ M i ≫ o S₁)
  obtain ⟨f₀, hf₀, hf₀'⟩ := exists_factor_forgetMap hγ (n := m₀) (e₁.inv ≫ o S₁ ≫ ε₀.hom)
    (by simp [hm₀, M])
  obtain ⟨z₀, m, l, hl, hm, Q, hQ⟩ := exists_smooth_rootMap hH (Q := localFibre hL σ)
    Functor.Fiber.fiberInclusion (Iso.refl _) hn hs y₀
      (PrimeSpectrum.comap ε₀.inv.hom.toRingHom p) (A := v.1) (hA := hs v) f₀.1
  obtain ⟨l, hl⟩ : ∃ l : v ⟶ z₀, forgetMap l = f₀ ≫ forgetMap m := exists_forgetMap_eq hl
  have hl' : (localFibre hL σ).p.map l =
      (e₁.inv ≫ o S₁ ≫ ε₀.hom) ≫ (localFibre hL σ).p.map m :=
    (congrArg (chainsOver k H X σ).p.map hl).trans (((chainsOver k H X σ).p.map_comp _ _).trans
      (congrArg (· ≫ _) hf₀))
  have : Algebra.FiniteType k ((localFibre hL σ).p.obj z₀) := by
    have h : (ε₀.hom ≫ (localFibre hL σ).p.map m).hom.toRingHom.FiniteType :=
      (RingHom.FiniteType.of_finitePresentation hm.finitePresentation).comp
        (RingHom.FiniteType.of_surjective _ (CommAlgCat.algEquivOfIso ε₀).surjective)
    have := h.comp (RingHom.finiteType_algebraMap.2 ‹Algebra.FiniteType k S₁›)
    exact RingHom.finiteType_algebraMap.1
      ((ε₀.hom ≫ (localFibre hL σ).p.map m).hom.comp_algebraMap ▸ this)
  obtain ⟨S', _, _, j, hj⟩ := exists_injective_smooth_domain
    (i ≫ ε₀.hom ≫ (localFibre hL σ).p.map m) Q (by
      refine (Ideal.ext fun x => ?_).trans hp
      refine (SetLike.ext_iff.1 (congrArg PrimeSpectrum.asIdeal hQ) (ε₀.hom.hom (i.hom x))).trans
        (Iff.of_eq (congrArg (· ∈ p.asIdeal) ?_))
      exact CommAlgCat.inv_hom_apply ε₀ _)
  -- so do those over the affine space
  obtain ⟨q, hq⟩ : ∃ q : S₁ ⟶ S', q = ε₀.hom ≫ (localFibre hL σ).p.map m ≫ j := ⟨_, rfl⟩
  have hq' {W : CommAlgCat.{u} k} (w : S' ⟶ W) :
      ε₀.hom ≫ (localFibre hL σ).p.map m ≫ j ≫ w = q ≫ w := by simp [hq]
  obtain ⟨y', η, e', hη⟩ := (localFibre hL σ).exists_lift_iso y (e.inv ≫ M i ≫ M q)
  obtain ⟨v', υ, e₁', hυ⟩ := (localFibre hL σ).exists_lift_iso v (e₁.inv ≫ M q)
  obtain ⟨z, n, ε, hn'⟩ := (localFibre hL σ).exists_lift_iso z₀ j
  have hγ' : (chainsOver k H X σ).p.map (γ ≫ forgetMap υ) =
      (e.inv ≫ M i ≫ e₁.hom) ≫ (localFibre hL σ).p.map υ :=
    ((chainsOver k H X σ).p.map_comp γ _).trans (congrArg (· ≫ _) hγ)
  obtain ⟨f, hf, hf'⟩ := exists_factor_forgetMap hγ' (n := η) (e₁'.inv ≫ e'.hom)
    (by simp [hη, hυ])
  obtain ⟨ν, hν, hν'⟩ := (localFibre hL σ).exists_factor η (m₀ ≫ m ≫ n)
    (e'.inv ≫ o S' ≫ ε.hom) (by simp [hη, hm₀, hn', ho, hq'])
  obtain ⟨μ, hμ, hμ'⟩ := (localFibre hL σ).exists_factor υ (l ≫ n)
    (e₁'.inv ≫ o S' ≫ ε.hom) (by simp [hυ, hl', hn', ho, hq'])
  have hμν : forgetMap μ = f ≫ forgetMap ν := by
    refine (chainsOver k H X σ).hom_ext_of_factor (γ ≫ forgetMap υ) ?_ ?_
    · have h : (chainsOver k H X σ).p.map (f ≫ forgetMap ν) =
          (e₁'.inv ≫ e'.hom) ≫ (localFibre hL σ).p.map ν :=
        ((chainsOver k H X σ).p.map_comp _ _).trans (congrArg (· ≫ _) hf)
      exact (hμ.trans (by simp [hν])).trans h.symm
    · calc (γ ≫ forgetMap υ) ≫ forgetMap μ = γ ≫ forgetMap (υ ≫ μ) := Category.assoc _ _ _
        _ = γ ≫ (f₀ ≫ forgetMap m) ≫ forgetMap n :=
          (congrArg (γ ≫ forgetMap ·) hμ').trans (congrArg (γ ≫ · ≫ forgetMap n) hl)
        _ = (γ ≫ f₀) ≫ forgetMap m ≫ forgetMap n := by rw [Category.assoc, Category.assoc]
        _ = forgetMap η ≫ forgetMap ν := (congrArg (· ≫ _) hf₀').trans (congrArg forgetMap hν').symm
        _ = (γ ≫ forgetMap υ) ≫ f ≫ forgetMap ν :=
          (congrArg (· ≫ _) hf').symm.trans (Category.assoc _ _ _)
  have hfi : IsIso (ChainPoint.Hom.map f.1) :=
    (congrArg IsIso hf).mpr (inferInstanceAs (IsIso (e₁'.inv ≫ e'.hom)))
  have := hs y'
  obtain ⟨l₁, hl₁⟩ := exists_rootMap_of_constantCoeff hH (hn z) f.1 μ.1 ν.1 (𝟙 z.1)
    ((congrArg _ ((RootedChainPoint.toChain k H X).map_id _)).trans
      ((Category.comp_id _).trans (congrArg Subtype.val hμν)))
    (CommAlgCat.algEquivOfIso e').symm.toRingEquiv (by
      change Function.Surjective ((localFibre hL σ).p.map ν).hom
      rw [hν]
      exact (CommAlgCat.algEquivOfIso ε).surjective.comp (Function.Surjective.comp
        (fun s => ⟨C s, aeval_C _ s⟩) (CommAlgCat.algEquivOfIso e').symm.surjective)) fun r hr => by
      change ((localFibre hL σ).p.map ν).hom r = 1 at hr
      rw [hν] at hr
      exact (aeval_zero _).symm.trans
        ((CommAlgCat.algEquivOfIso ε).injective (hr.trans (map_one _).symm))
  obtain ⟨l₁, -⟩ : ∃ l : v' ⟶ y', forgetMap l = f := exists_forgetMap_eq hl₁
  refine ⟨S', inferInstance, inferInstance, i ≫ q, ?_, y', η, e', ?_, ⟨υ ≫ l₁⟩⟩
  · simpa [hq] using hj
  · have h : CommAlgCat.ofHom (mapAlgHom (i ≫ q).hom) = M i ≫ M q :=
      CommAlgCat.hom_ext (AlgHom.ext fun r => (MvPolynomial.map_map _ _ r).symm)
    simp [hη, h]

variable (hL)

include hH in
/-- **Chains at disjoint labels over an affine space** are images of chains with roots, after an
extension of the coefficients. -/
theorem exists_hom_transport_of_polynomial {o : ρ ⟶ σ} (hρ : ∀ a b, ¬ Precedes ρ a b)
    [Algebra.Smooth k S] [IsDomain S] {y : (localFibre hL σ).obj}
    (e : CommAlgCat.of k (MvPolynomial I S) ≅ (localFibre hL σ).p.obj y)
    (b : (chainsOver k H X ρ).obj) {c : b.1 ⟶ y.1.chain} (hc : IsMapOver (chainBase k H X) o c) :
    ∃ (S' : CommAlgCat.{u} k) (_ : Algebra.Smooth k S') (_ : IsDomain S') (q : S ⟶ S')
      (_ : Function.Injective q.hom), ∀ {z : (localFibre hL σ).obj} (m : y ⟶ z)
        (f : S' ⟶ (localFibre hL σ).p.obj z),
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ e.hom ≫ (localFibre hL σ).p.map m =
          q ≫ f → ∃ (x : (localFibre hL ρ).obj) (l : (localTransport hL o).obj x ⟶ z),
            (localFibre hL σ).p.IsHomLift (𝟙 ((localFibre hL σ).p.obj z)) l := by
  -- the steps have roots after a localisation
  have h₀ : (chainsOver k H X ρ).p.obj b = (localFibre hL σ).p.obj y :=
    hc.choose_spec.choose_spec.choose
  let e₀ : CommAlgCat.of k (MvPolynomial I S) ≅ (chainsOver k H X ρ).p.obj b :=
    e ≪≫ eqToIso h₀.symm
  obtain ⟨r, hr, hb⟩ := exists_forall_hasRoots hH hρ b (CommAlgCat.algEquivOfIso e₀).toRingEquiv
  let S₁ := CommAlgCat.of k (Localization.Away r)
  let i : S ⟶ S₁ := CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _)
  let M : CommAlgCat.of k (MvPolynomial I S) ⟶ CommAlgCat.of k (MvPolynomial I S₁) :=
    CommAlgCat.ofHom (mapAlgHom i.hom)
  obtain ⟨⟨b₁, hb₁⟩, β, e₁, hβ⟩ := (chainsOver k H X ρ).exists_lift_iso b (e₀.inv ≫ M)
  obtain ⟨w, rfl⟩ := hb β (by
    have h : (ChainPoint.Hom.map β.1).hom (e₀.hom.hom (C r)) = e₁.hom.hom (M.hom (C r)) :=
      (congrArg (fun f => f.hom (e₀.hom.hom (C r))) hβ).trans (by simp)
    have h' : M.hom (C r) = C (algebraMap S (Localization.Away r) r) := map_C _ _
    refine (congrArg IsUnit (h.trans (congrArg _ h'))).mpr (IsUnit.map e₁.hom.hom ?_)
    exact (IsLocalization.Away.algebraMap_isUnit r).map C)
  -- the image of the chain with roots is over the same chain
  let x : (localFibre hL ρ).obj := ⟨w, hb₁⟩
  have hx : IsMapOver (chainBase k H X) o (rootedTransportChain
    (exists_isHomLift_of_leftFibrations hL) o x) := isMapOver_transportHom _ o x
  obtain ⟨γ, h, h', hγ⟩ := exists_map_of_isMapOver (hlift := chainBase_exists_lift)
    (hfac := chainBase_existsUnique_factor) (a' := forgetObj y)
    (b' := forgetObj ((localTransport hL o).obj x)) hc hx β
  have hr' := powers_le_nonZeroDivisors_of_noZeroDivisors hr
  have : IsDomain S₁ := IsLocalization.isDomain_localization hr'
  obtain ⟨S', _, _, q, hq, y', η, e', hη, ⟨n⟩⟩ := exists_common_extension hH (I := I) e
    (v := (localTransport hL o).obj x) (e₁ ≪≫ eqToIso h') i (hγ.trans (by
      simp only [hβ, e₀, Iso.trans_inv, eqToIso.inv, Category.assoc, eqToHom_trans_assoc]
      exact Category.id_comp _)) ⟨⊥, Ideal.isPrime_bot⟩
      (Ideal.comap_bot_of_injective _ (IsLocalization.injective _ hr'))
  refine ⟨S', inferInstance, inferInstance, q, hq, fun {z} m f hf => ?_⟩
  obtain ⟨χ, -⟩ := (localFibre hL σ).exists_factor η m
    (e'.inv ≫ (CommAlgCat.isPushout_mvPolynomial q.hom I).desc _ f hf) (by simp [hη])
  obtain ⟨x', i, ε, hi⟩ := exists_hom_of_obj_hom (F := localTransport hL o) (x := x) (n ≫ χ)
  obtain ⟨l, hl, -⟩ := (localFibre hL σ).exists_factor i (𝟙 z) (eqToHom ε.symm) (by simp [hi])
  exact ⟨x', l, IsHomLift.of_fac' _ _ _ ε.symm rfl (by simp [hl])⟩

end SatakeTheory.MainEquivalence
