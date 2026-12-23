import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.HigherPoleVanishing
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ColourCoefficient

/-!
# Vanishing of Whittaker coefficients at several points

At finitely many points of a curve take universal loops in `N`, with poles of bounded order. The
convolution of an object `V` of the Satake category with the exponential on the orbit of `1` is zero
off one orbit of the loops in `N`. At a loop `g` off this orbit, the crystal of `V` has no
coefficient: its integral over all loops in `N`, of its value at `g⁻¹ n` for the loop `n` at one of
the points, against the exponential of the sum of all residues, is zero.

## Main results

* `SatakeTheory.MainEquivalence.isZero_colourCoefficient_orbits`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry
  LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel LanglandsStatement LanglandsSatake
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap ofFunctor ofFunctorMap)
open DerivedGeometry.Prestack (QCoh)
open ClassicalLanglands (pushforwardDModule)
open SSet (hoObj)
open scoped Simplicial

namespace MvPolynomial

/-- Polynomials in families of variables are polynomials in the variables of one family, over those
in the others. -/
theorem exists_algEquiv_sigma (S : Type*) [CommRing S] {J : Type*} {I : J → Type*} (r : J) :
    ∃ θ : MvPolynomial (I r) (MvPolynomial (Σ j : {j // j ≠ r}, I j) S) ≃ₐ[S]
        MvPolynomial (Σ j, I j) S,
      (∀ i, θ (X i) = X ⟨r, i⟩) ∧ ∀ p, θ (C p) = rename (fun x => ⟨x.1.1, x.2⟩) p := by
  let f : I r ⊕ (Σ j : {j // j ≠ r}, I j) → Σ j, I j := Sum.elim (Sigma.mk r) fun x => ⟨x.1.1, x.2⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, fun ⟨j, i⟩ => ?_⟩
    · rintro (i | ⟨⟨j, hj⟩, i⟩) (i' | ⟨⟨j', hj'⟩, i'⟩) h
      · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj h).2)
      · exact absurd (congrArg Sigma.fst h).symm hj'
      · exact absurd (congrArg Sigma.fst h) hj
      · obtain ⟨h, h'⟩ := Sigma.mk.inj h
        exact congrArg Sum.inr (Sigma.ext (Subtype.ext h) h')
    · by_cases h : j = r
      · subst h
        exact ⟨.inl i, rfl⟩
      · exact ⟨.inr ⟨⟨j, h⟩, i⟩, rfl⟩
  refine ⟨(sumAlgEquiv S _ _).symm.trans (renameEquiv S (Equiv.ofBijective f hf)), fun i => ?_,
    fun p => ?_⟩
  · simp [f]
  · induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p x hp => simp [← hp, f]

end MvPolynomial

namespace SatakeTheory.MainEquivalence

open CoarseFunctor (hoPull)
open InfinityCat.Operators (underlyingToColoursIso)
open CoarseFunctor.Joint (coefficient isZero_coefficient_comp nonempty_hoPull_coefficient_iso)

/-- Coefficients of a sheaf at a point are those of its pullback to the spectrum of an isomorphic
algebra. -/
theorem isZero_colourCoefficient_of_bijective {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {Z : ClassicalPrestack k} {w : Z.obj} [Algebra.Smooth k (Z.p.obj w)] {S C : CommAlgCat.{u} k}
    [Algebra.Smooth k S] [Algebra.Smooth k ((ofFunctor (coyoneda.obj (op C))).p.obj ⟨_, 𝟙 _⟩)]
    {σ : Z.p.obj w ⟶ C} (hσ : Function.Bijective σ.hom) {f : S ⟶ Z.p.obj w} {ψ : Z.p.obj w}
    {T : sheafColours Z.deRham}
    {T' : StableHomotopy (Prestack.isStableCategory_qcoh (ofFunctor (coyoneda.obj (op C))).deRham)}
    (i : (toSheafColours _).obj T' ≅ (colourPullback (deRhamMap (ofFunctorMap
      (coyoneda.map σ.op)))).obj ((colourPullback (deRhamMap (pointsTo w))).obj T))
    (h : IsZero ((coefficient (⟨_, 𝟙 _⟩ : (ofFunctor (coyoneda.obj (op C))).obj) (f ≫ σ).hom
      (σ.hom ψ)).obj T')) : IsZero ((colourCoefficient w f ψ).obj T) := by
  have : (toSheafColours Z.deRham).IsEquivalence := isEquivalence_toSheafColours Z.deRham
  have := isEquivalence_toSheafColours (ofFunctor (coyoneda.obj (op C))).deRham
  let x : (ofFunctor (coyoneda.obj (op C))).obj := ⟨_, 𝟙 _⟩
  let F := (ofFunctorMap (coyoneda.map σ.op)).comp (pointsTo w)
  let m := pointLiftHom w ((ofFunctorMap (coyoneda.map σ.op)).obj x)
  have hm : Z.p.IsHomLift (σ ≫ 𝟙 _) m := (Z.exists_lift w _).choose_spec.choose_spec
  obtain ⟨j⟩ := nonempty_hoPull_coefficient_iso F (x := x) m (hφ := Category.comp_id σ ▸ hm) hσ
    (f := f.hom) (ψ := ψ) rfl rfl
  let M := (toSheafColours Z.deRham).inv.obj T
  let i' : (toSheafColours _).obj T' ≅ (toSheafColours _).obj ((hoPull (deRhamMap F)).obj M) :=
    i ≪≫ eqToIso (colourPullback_deRhamMap_comp_obj _ _ _).symm ≪≫
      (colourPullback (deRhamMap F)).mapIso
        ((toSheafColours _).asEquivalence.counitIso.app T).symm ≪≫
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap F))).app M
  exact (h.of_iso ((coefficient x (f ≫ σ).hom (σ.hom ψ)).mapIso ((toSheafColours
    (ofFunctor (coyoneda.obj (op C))).deRham).preimageIso i').symm)).of_iso (j.symm.app M)

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The crystal of `V` at two loops, times a crystal of parameters, under a change of algebras. -/
theorem nonempty_satakeKernel_tensor_iso (V : ρ.SatakeCategory P) {A A' B : CommAlgCat.{u} k}
    (σ : A ⟶ A') {l : Fin 2 → LoopGroup k H A} {l' : Fin 2 → LoopGroup k H A'}
    (hl : ∀ i, (DiscChange.ofUnit σ 1).loops H (l i) = l' i) {φ : B ⟶ A} {φ' : B ⟶ A'}
    (hφ : φ ≫ σ = φ') (N : sheafColours (ofFunctor (coyoneda.obj (op B))).deRham) :
    Nonempty ((colourPullback (deRhamMap (ofFunctorMap (coyoneda.map σ.op)))).obj
        ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2) ⟨A, l⟩))).obj
          (satakeKernel L V) ⊗
            (colourPullback (deRhamMap (ofFunctorMap (coyoneda.map φ.op)))).obj N) ≅
      (colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2) ⟨A', l'⟩))).obj
        (satakeKernel L V) ⊗ (colourPullback (deRhamMap (ofFunctorMap
          (coyoneda.map φ'.op)))).obj N) := by
  obtain ⟨s⟩ := nonempty_satakeKernel_iso L V σ (l := l) (l' := l') 1 fun i => by
    rw [mul_one, ← DiscChange.loops_ofUnit_one, hl, inv_mul_cancel]
    exact one_mem _
  have e : coyoneda.map σ.op ≫ coyoneda.map φ.op = coyoneda.map φ'.op := by
    rw [← Functor.map_comp, ← op_comp, hφ]
  have h := (colourPullback_deRhamMap_comp_obj _ _ N).symm.trans
    (congrArg (fun F => (colourPullback (deRhamMap F)).obj N) (ofFunctorMap_comp_eq e))
  exact ⟨(Functor.Monoidal.μIso (colourPullback _) _ _).symm ≪≫ (s ⊗ᵢ eqToIso h)⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include hH hroot hev htor hlpos in
/-- **Vanishing at several points.** The `n j` are universal loops in `N` with poles of order at
most `c j ht β`, one for each `j`, and `g` is a loop over `S` that is nowhere in the orbit of
`t ^ κ`. A sheaf that is the crystal of `V` at `g⁻¹ n r`, times a crystal that does not depend on
`n r`, has no coefficient over `S` for the sum of all residues. -/
theorem isZero_colourCoefficient_orbits
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {W : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e)) 0 W)
    {V : ρ.SatakeCategory P}
    {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : IsConvolution L V 1 Φ) {κ : X →+ ℤ} (hκ' : ∀ j ∈ b.support, 0 ≤ D.P.root' j κ)
    (hκ : zeroColours (Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height κ).obj z ⟶ Q)}) (Φ.obj W))
    {J : Type u} [Fintype J] {c : J → ℕ} {r : J} (hc : 1 ≤ c r)
    {S : CommAlgCat.{u} k} [Algebra.Smooth k S] {g : LoopGroup k H S}
    (hg : (⟨S, fun _ => g⟩ : FramedChain k H 1) ∈ Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b (c r • b.height) κ).obj z ⟶ Q)})
    {Z : ClassicalPrestack k} {w : Z.obj} [Algebra.Smooth k (Z.p.obj w)]
    (a : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (c j • b.height) (0 : X →+ ℤ)) S) ≅
      Z.p.obj w) {f : S ⟶ Z.p.obj w}
    (hf : CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ a.hom = f) (φ : S)
    {T : sheafColours Z.deRham} {N : sheafColours (ofFunctor (coyoneda.obj (op (.of k (MvPolynomial
      (Σ j : {j // j ≠ r}, D.OrbitIndex b (c j.1 • b.height) (0 : X →+ ℤ)) S))))).deRham}
    (i : (colourPullback (deRhamMap (pointsTo w))).obj T ≅
      (colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
        ⟨_, ![(DiscChange.ofUnit f 1).loops H g,
          (DiscChange.ofUnit (CommAlgCat.ofHom ((MvPolynomial.rename (Sigma.mk r)).restrictScalars
            k) ≫ a.hom) 1).loops H (D.orbitLoop b (c r • b.height) 0 S)]⟩))).obj
              (satakeKernel L V) ⊗
      (colourPullback (deRhamMap (ofFunctorMap (coyoneda.map (CommAlgCat.ofHom
        ((MvPolynomial.rename fun x : Σ j : {j // j ≠ r}, D.OrbitIndex b (c j.1 • b.height) 0 =>
          (⟨x.1.1, x.2⟩ : Σ j, D.OrbitIndex b (c j • b.height) 0)).restrictScalars k) ≫
            a.hom).op)))).obj N) :
    IsZero ((colourCoefficient w f (a.hom (MvPolynomial.C φ + ∑ j,
      MvPolynomial.rename (Sigma.mk j) (D.residueCharacter b (c j • b.height) 0 S)))).obj T) := by
  classical
  let I (j : J) := D.OrbitIndex b (c j • b.height) (0 : X →+ ℤ)
  let B : CommAlgCat.{u} k := .of k (MvPolynomial (Σ j : {j // j ≠ r}, I j) S)
  let C : CommAlgCat.{u} k := .of k (MvPolynomial (I r) B)
  obtain ⟨θ, hθ, hθ'⟩ := MvPolynomial.exists_algEquiv_sigma S (I := I) r
  let jB : S ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _)
  let σ : Z.p.obj w ⟶ C := a.inv ≫ CommAlgCat.ofHom (θ.symm.toAlgHom.restrictScalars k)
  let g' : LoopGroup k H B := (DiscChange.ofUnit jB 1).loops H g
  have hg' : (⟨B, fun _ => g'⟩ : FramedChain k H 1) ∈ Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b (c r • b.height) κ).obj z ⟶ Q)} :=
    mem_avoiding_of_hom (FramedChain.toPush (⟨S, fun _ => g⟩ : FramedChain k H 1) jB) hg
  have hs (A : Type u) [CommRing A] (J : Type u) [Finite J] : Algebra.Smooth A (MvPolynomial J A) :=
    ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k B := .comp k S (MvPolynomial (Σ j : {j // j ≠ r}, I j) S)
  have : Algebra.Smooth k ((ofFunctor (coyoneda.obj (op C))).p.obj ⟨_, 𝟙 _⟩) :=
    .comp k B (MvPolynomial (I r) B)
  have h₁ : f ≫ σ = jB ≫ toOrbit D b (c r • b.height) 0 B := by
    rw [← hf]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (a.hom_inv_id_assoc _)).trans ?_)
    exact CommAlgCat.hom_ext (AlgHom.ext fun s => θ.symm.commutes s)
  have h₂ : (CommAlgCat.ofHom ((MvPolynomial.rename fun x : Σ j : {j // j ≠ r},
      D.OrbitIndex b (c j.1 • b.height) 0 => (⟨x.1.1, x.2⟩ : Σ j, D.OrbitIndex b (c j • b.height)
        0)).restrictScalars k) ≫ a.hom) ≫ σ = toOrbit D b (c r • b.height) 0 B := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (a.hom_inv_id_assoc _)).trans ?_)
    exact CommAlgCat.hom_ext (AlgHom.ext fun s => θ.symm_apply_eq.2 (hθ' s).symm)
  let ν : MvPolynomial (I r) S →ₐ[k] MvPolynomial (I r) B :=
    (θ.symm.toAlgHom.comp (MvPolynomial.rename (Sigma.mk r))).restrictScalars k
  have hX (i : I r) : ν (MvPolynomial.X i) = MvPolynomial.X i := θ.symm_apply_eq.2 (by simp [hθ])
  have h₃ : (CommAlgCat.ofHom ((MvPolynomial.rename (Sigma.mk r)).restrictScalars k) ≫ a.hom) ≫ σ =
      CommAlgCat.ofHom ν :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (a.hom_inv_id_assoc _))
  have hl {A A' A'' : CommAlgCat.{u} k} (φ : A ⟶ A') (χ : A' ⟶ A'') (l : LoopGroup k H A) :
      (DiscChange.ofUnit χ 1).loops H ((DiscChange.ofUnit φ 1).loops H l) =
        (DiscChange.ofUnit (φ ≫ χ) 1).loops H l := by
    rw [DiscChange.ofUnit_comp_one, DiscChange.loops_comp]
  obtain ⟨s⟩ := nonempty_satakeKernel_tensor_iso (L := L) V σ
    (l := ![(DiscChange.ofUnit f 1).loops H g, (DiscChange.ofUnit (CommAlgCat.ofHom
      ((MvPolynomial.rename (Sigma.mk r)).restrictScalars k) ≫ a.hom) 1).loops H
        (D.orbitLoop b (c r • b.height) 0 S)])
    (l' := ![(DiscChange.ofUnit (toOrbit D b (c r • b.height) 0 B) 1).loops H g',
      D.orbitLoop b (c r • b.height) 0 B])
    (Fin.forall_fin_two.2 ⟨(hl _ _ _).trans ((congrArg (fun φ => (DiscChange.ofUnit φ 1).loops H g)
      h₁).trans (hl _ _ _).symm), (hl _ _ _).trans
        ((congrArg (fun φ => (DiscChange.ofUnit φ 1).loops H _) h₃).trans
          ((DiscChange.loops_ofUnit_one (CommAlgCat.ofHom ν) _).trans
            (D.map_orbitLoop_eq b (c r • b.height) 0 hX)))⟩) h₂ N
  have := isEquivalence_toSheafColours (ofFunctor (coyoneda.obj (op C))).deRham
  let M := (colourPullback (deRhamMap (ofFunctorMap (coyoneda.map σ.op)))).obj
    ((colourPullback (deRhamMap (pointsTo w))).obj T)
  let t := (toSheafColours (ofFunctor (coyoneda.obj (op C))).deRham).objObjPreimageIso M
  have key := isZero_coefficient_comp
    (isZero_coefficient_residues hH R hroot hev htor hlpos he hW hΦ hκ' hκ hc hg'
      (t ≪≫ (colourPullback _).mapIso i ≪≫ s)) jB.hom
    (MvPolynomial.C φ + ∑ j : {j // j ≠ r}, MvPolynomial.rename (Sigma.mk j)
      (D.residueCharacter b (c j • b.height) 0 S))
  have hσ : Function.Bijective σ.hom :=
    θ.symm.bijective.comp (CommAlgCat.algEquivOfIso a.symm).bijective
  refine isZero_colourCoefficient_of_bijective hσ t ?_
  have hψ : σ.hom (a.hom (MvPolynomial.C φ + ∑ j, MvPolynomial.rename (Sigma.mk j)
      (D.residueCharacter b (c j • b.height) 0 S))) =
      D.residueCharacter b (c r • b.height) 0 B + (toOrbit D b (c r • b.height) 0 B).hom
        (MvPolynomial.C φ + ∑ j : {j // j ≠ r}, MvPolynomial.rename (Sigma.mk j)
          (D.residueCharacter b (c j • b.height) 0 S)) := by
    have hr := (θ.symm_apply_eq.1 (D.map_residueCharacter_eq b (c r • b.height) 0 hX)).symm
    refine (congrArg θ.symm congr($(a.hom_inv_id).hom _)).trans (θ.symm_apply_eq.2 ?_)
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hr (hθ' _)).symm.trans (map_add θ _ _).symm)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ r]
    simp only [map_add, map_sum, MvPolynomial.rename_C, MvPolynomial.rename_rename]
    exact add_left_comm _ _ _
  rw [h₁]
  exact hψ ▸ key

end SatakeTheory.MainEquivalence
