import Canon.Lemmas.SatakeTheory.Existence.Rigidity.SignSystems
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TrivialChains

/-!
# Signs of maps of chains with coordinates of roots

Let the roots of chains have coordinates in the algebras, in which squares and products are those of
the algebras.  A map of such chains acts on the root of every run of steps by a scalar.  When it
takes the scalars of relative determinants to their images these are signs, the sign of a run being
the product of those of an earlier and of a later part.  This is so for chains of trivial bundles
with the roots of square one.

## Main definitions and results

* `SatakeTheory.RootCoordinates`: coordinates of roots;
* `SatakeTheory.RootCoordinates.sign`, `SatakeTheory.RootCoordinates.isSignSystem_sign`: the signs of a
  map;
* `SatakeTheory.RootCoordinates.eq_of_sign_eq`: they and the map of chains determine it;
* `SatakeTheory.trivialSign`: the signs of a map of trivial chains.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory.UnitSection LanglandsStatement.FactorisationOperation
open scoped TensorProduct

namespace SatakeTheory

section Coordinates

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Coordinates of the roots of a chain, in which squares and products are those of the algebra, for
scalars `s` of relative determinants. -/
structure RootCoordinates (A : RootedChainPoint.{u, u + 1} k H X)
    (s : ∀ D : RootSet A.chain.operation, A.chain.RunDet D → A.chain.algebra) where
  /-- The coordinate of a root. -/
  coord (D : RootSet A.chain.operation) : A.root D ≃ₗ[A.chain.algebra] A.chain.algebra
  scalar_square {D : RootSet A.chain.operation} (a b : A.root D) :
    s D (A.square D (a ⊗ₜ b)) = coord D a * coord D b
  coord_mul {D₁ D₂ D₃ : RootSet A.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃) (a : A.root D₁)
    (b : A.root D₂) : coord D₃ (A.mul h (a ⊗ₜ b)) = coord D₁ a * coord D₂ b

namespace RootCoordinates

variable {A B C : RootedChainPoint.{u, u + 1} k H X}
  {s : ∀ D : RootSet A.chain.operation, A.chain.RunDet D → A.chain.algebra}
  {s' : ∀ D : RootSet B.chain.operation, B.chain.RunDet D → B.chain.algebra}
  {t : ∀ D : RootSet C.chain.operation, C.chain.RunDet D → C.chain.algebra}
  (a : RootCoordinates A s) (b : RootCoordinates B s') (c : RootCoordinates C t) (g : A ⟶ B)

/-- The scalar by which a map of chains acts on the root of a run. -/
def sign (E : RootSet B.chain.operation) : B.chain.algebra :=
  b.coord E (RootedChainPoint.Hom.root g
    (RootSet.isComap_comap (RootedChainPoint.Hom.chain g).operation E) ((a.coord _).symm 1))

theorem coord_root_one {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain g).operation D E) :
    b.coord E (RootedChainPoint.Hom.root g h ((a.coord D).symm 1)) = a.sign b g E := by
  obtain rfl := h.eq_comap
  rfl

/-- They determine the maps of roots. -/
theorem coord_root {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain g).operation D E) (r : A.root D) :
    b.coord E (RootedChainPoint.Hom.root g h r) =
      (RootedChainPoint.Hom.chain g).map.hom (a.coord D r) * a.sign b g E := by
  have e : r = a.coord _ r • (a.coord _).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  rw [e, map_smulₛₗ, map_smul, ← e, coord_root_one]
  rfl

/-- A map of chains with coordinates of roots is determined by its map of chains and its signs. -/
theorem eq_of_sign_eq {g g' : A ⟶ B}
    (hc : RootedChainPoint.Hom.chain g = RootedChainPoint.Hom.chain g')
    (h : a.sign b g = a.sign b g') : g = g' :=
  RootedChainPoint.Hom.ext' hc fun {D E} h₁ h₂ r => (b.coord E).injective (by
    rw [coord_root a b g h₁, coord_root a b g' h₂, hc, h])

/-- The signs of a composite. -/
theorem sign_comp (g' : B ⟶ C) {D : RootSet B.chain.operation} {E : RootSet C.chain.operation}
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain g').operation D E) :
    a.sign c (g ≫ g') E =
      (RootedChainPoint.Hom.chain g').map.hom (a.sign b g D) * b.sign c g' E := by
  have h₁ := RootSet.isComap_comap (RootedChainPoint.Hom.chain g).operation D
  exact (a.coord_root_one c (g ≫ g') (h₁.comp h)).symm.trans ((congrArg (c.coord E)
    (RootedChainPoint.Hom.comp_root g g' (h₁.comp h) h₁ h _)).trans (b.coord_root c g' h _))

/-- The signs of a change of signs. -/
theorem sign_signMap {ε : RootSet B.chain.operation → B.chain.algebra} (hε : IsSignSystem ε) :
    b.sign b (signMap B hε) = ε := funext fun E => by
  refine (b.coord_root_one b (signMap B hε) (RootSet.isComap_id_iff.2 (rfl : E = E))).symm.trans
    ((map_smul (b.coord E) (ε E) ((b.coord E).symm 1)).trans ?_)
  rw [LinearEquiv.apply_symm_apply]
  exact mul_one (ε E)

/-- **The signs of a map** form a system, if the map keeps the scalars of determinants. -/
theorem isSignSystem_sign
    (hs : ∀ {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
      (h : RootSet.IsComap (RootedChainPoint.Hom.chain g).operation D E) (ω : A.chain.RunDet D)
      (ω' : B.chain.RunDet E), ChainPoint.IsRunPushed (RootedChainPoint.Hom.chain g) h ω ω' →
        s' E ω' = (RootedChainPoint.Hom.chain g).map.hom (s D ω)) :
    IsSignSystem (a.sign b g) where
  mul_self E := by
    have h := RootSet.isComap_comap (RootedChainPoint.Hom.chain g).operation E
    refine (b.scalar_square _ _).symm.trans ((hs h _ _ (RootedChainPoint.Hom.root_square g h
      ((a.coord _).symm 1) ((a.coord _).symm 1))).trans ?_)
    rw [a.scalar_square, LinearEquiv.apply_symm_apply, one_mul]
    exact map_one _
  mul_eq {E₁ E₂ E₃} h' := by
    have h := RootSet.isComap_comap (RootedChainPoint.Hom.chain g).operation
    have e := congrArg (b.coord E₃) (RootedChainPoint.Hom.root_mul g (h E₁) (h E₂) (h E₃)
      (h'.comap (h E₁) (h E₂) (h E₃)) h' ((a.coord _).symm 1) ((a.coord _).symm 1))
    refine (b.coord_mul h' _ _).symm.trans (e.symm.trans ((a.coord_root b g (h E₃) _).trans ?_))
    rw [a.coord_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, one_mul]
    exact (congrArg (· * a.sign b g E₃) (map_one _)).trans (one_mul _)

end RootCoordinates

/-- The coordinates of free roots. -/
def freeCoordinates {A : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    {s : ∀ D : RootSet A.operation, A.RunDet D →ₗ[A.algebra] A.algebra}
    {hs : ∀ D, Function.Bijective (s D)}
    {hmul : ∀ {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) a₁ a₂ a₃,
      s D₃ a₃ = s D₁ a₁ * s D₂ a₂ → A.IsRunComposite h a₁ a₂ a₃}
    {σ : ∀ D : RootSet A.operation, A.RunDet D → A.algebra} (hσ : ∀ D ω, σ D ω = s D ω) :
    RootCoordinates (multiplicativeRoots A s hs hmul) σ where
  coord _ := LinearEquiv.refl A.algebra A.algebra
  scalar_square {D} a b := (hσ D _).trans (scalar_freeSquare A s hs D a b)
  coord_mul _ _ _ := rfl

section Trivial

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {ρ : FactorisationOperation.{u + 1}} {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {hx : IsClusterDisjoint X (colour ρ) x}

/-- The scalar of a relative determinant of a trivial chain. -/
def trivialScalar (D : RootSet (trivialChain H ρ x hx).operation)
    (ω : (trivialChain H ρ x hx).RunDet D) : (trivialChain H ρ x hx).algebra :=
  runScalar H ρ x hx D ω

theorem trivialScalar_eq (D : RootSet (trivialChain H ρ x hx).operation)
    (ω : (trivialChain H ρ x hx).RunDet D) : trivialScalar D ω = runScalar H ρ x hx D ω :=
  (rfl)

end Trivial

end Coordinates

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [ConnectedSpace (PrimeSpectrum H)]
  {ρ : FactorisationOperation.{u + 1}} {R S T : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {hx : IsClusterDisjoint X (colour ρ) x} {y : Label ρ → (testScheme S ⟶ X)}
  {hy : IsClusterDisjoint X (colour ρ) y} {z : Label ρ → (testScheme T ⟶ X)}
  {hz : IsClusterDisjoint X (colour ρ) z} {hH : HopfAlgebra.IsReductive k H}

/-- The roots of a trivial chain are the algebra. -/
def trivialCoordinates : RootCoordinates (tupleRoots ρ x hx hH) trivialScalar :=
  freeCoordinates (hs := fun D => runScalar_bijective hH ρ x hx D)
    (hmul := fun h _ _ _ e => isRunComposite_of_runScalar_eq_mul ρ x hx hH h e) trivialScalar_eq

/-- The signs of a map of trivial chains with roots. -/
def trivialSign (g : tupleRoots ρ x hx hH ⟶ tupleRoots ρ y hy hH) : RootSet ρ → S :=
  trivialCoordinates.sign trivialCoordinates g

/-- They form a system. -/
theorem isSignSystem_trivialSign (g : tupleRoots ρ x hx hH ⟶ tupleRoots ρ y hy hH) :
    IsSignSystem (trivialSign g) :=
  trivialCoordinates.isSignSystem_sign trivialCoordinates g fun h ω ω' hω =>
    (trivialScalar_eq _ ω').trans ((runScalar_of_isRunPushed hH ρ x hx ρ y hy _ h hω).trans
      (congrArg _ (trivialScalar_eq _ ω).symm))

/-- A map of trivial chains with roots is determined by its map of chains and its signs. -/
theorem eq_of_trivialSign_eq {g g' : tupleRoots ρ x hx hH ⟶ tupleRoots ρ y hy hH}
    (hc : RootedChainPoint.Hom.chain g = RootedChainPoint.Hom.chain g')
    (h : trivialSign g = trivialSign g') : g = g' :=
  trivialCoordinates.eq_of_sign_eq trivialCoordinates hc h

/-- The signs of a composite of maps of trivial chains. -/
theorem trivialSign_comp (g : tupleRoots ρ x hx hH ⟶ tupleRoots ρ y hy hH)
    (g' : tupleRoots ρ y hy hH ⟶ tupleRoots ρ z hz hH)
    (ho : (RootedChainPoint.Hom.chain g').operation = 𝟙 ρ) {f : S ⟶ T}
    (hf : (RootedChainPoint.Hom.chain g').map = f) (D : RootSet ρ) :
    trivialSign (g ≫ g') D = f.hom (trivialSign g D) * trivialSign g' D :=
  hf ▸ trivialCoordinates.sign_comp trivialCoordinates trivialCoordinates g g'
    (ho ▸ RootSet.isComap_id_iff.2 rfl)

/-- The maps that are natural in chains have trivial signs. -/
theorem trivialSign_tupleRootsMap
    (c : ChainPoint.Hom (trivialChain H ρ x hx) (trivialChain H ρ y hy)) :
    trivialSign (tupleRootsMap hH c) = fun _ => 1 :=
  funext fun _ => map_one c.map.hom

/-- The signs of a change of signs of a trivial chain. -/
theorem trivialSign_signMap {ε : RootSet ρ → R} (hε : IsSignSystem ε) :
    trivialSign (signMap (tupleRoots ρ x hx hH) hε) = ε :=
  trivialCoordinates.sign_signMap hε

end SatakeTheory

end
