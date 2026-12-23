import Canon.NumberTheory.ClassFieldTheory.WeilGroup
import Canon.NumberTheory.ArithmeticDuality.Torus
import Canon.AlgebraicGeometry.Shimura.Datum.Adelic
import Canon.RepresentationTheory.Soergel.FreeMonodromic
import Canon.NumberTheory.Automorphic.LGroup.Geometric
import Mathlib.Algebra.Module.Shrink
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.InfiniteSum.Basic

noncomputable section

universe u w

open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGroup

variable {K : Type u} [Field K] (L : Type u) [CommRing L] [Algebra K L]

/-- The `Gal(L/K)`-equivariant homomorphisms `A → (R ⊗_K L)ˣ`, `σ` acting on `R ⊗_K L` by `id ⊗ σ`.
See more: milne-adt, §8, p.113 (pdf p.121), prose, before Theorem 8.13.
Catalogue: nt-def-dual-torus. -/
def equivariantPoints (A : Rep.{w} ℤ (L ≃ₐ[K] L)) (R : CommAlgCat.{u} K) :
    Subgroup (Multiplicative A →* (R ⊗[K] L)ˣ) where
  carrier := {f | ∀ (σ : L ≃ₐ[K] L) (a : A), f (.ofAdd (A.ρ σ a)) =
    Units.map (Algebra.TensorProduct.map (AlgHom.id K R) (σ : L →ₐ[K] L) : R ⊗[K] L →* R ⊗[K] L)
      (f (.ofAdd a))}
  mul_mem' {f g} hf hg σ a := by simp only [MonoidHom.mul_apply, hf σ a, hg σ a, map_mul]
  one_mem' σ a := by simp only [MonoidHom.one_apply, map_one]
  inv_mem' {f} hf σ a := by simp only [MonoidHom.inv_apply, hf σ a, map_inv]

/-- The torus over `K` split by `L` with character module `A`: `R ↦ Hom_{Gal(L/K)}(A, (R ⊗_K L)ˣ)`.
See more: milne-adt, §8, p.113 (pdf p.121), prose, before Theorem 8.13.
Catalogue: nt-def-dual-torus. -/
def torusOfCharacters (A : Rep.{w} ℤ (L ≃ₐ[K] L)) : CommAlgCat.{u} K ⥤ CommGrpCat.{max u w} where
  obj R := CommGrpCat.of (equivariantPoints L A R)
  map {R S} φ := CommGrpCat.ofHom
    { toFun := fun f => ⟨(Units.map (Algebra.TensorProduct.map φ.hom (AlgHom.id K L) :
          R ⊗[K] L →* S ⊗[K] L)).comp f.1, fun σ a => by
        have h : (Algebra.TensorProduct.map φ.hom (AlgHom.id K L)).comp (Algebra.TensorProduct.map
            (AlgHom.id K R) (σ : L →ₐ[K] L)) = (Algebra.TensorProduct.map (AlgHom.id K S)
            (σ : L →ₐ[K] L)).comp (Algebra.TensorProduct.map φ.hom (AlgHom.id K L)) :=
          Algebra.TensorProduct.ext' fun _ _ => rfl
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, f.2 σ a]
        exact Units.ext (DFunLike.congr_fun h _)⟩
      map_one' := Subtype.ext (MonoidHom.ext fun _ => by
        simp only [OneMemClass.coe_one, MonoidHom.comp_one, MonoidHom.one_apply])
      map_mul' := fun f g => Subtype.ext (MonoidHom.ext fun _ => by
        simp only [Subgroup.coe_mul, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.mul_apply,
          map_mul]) }
  map_id R := CommGrpCat.ext fun f => Subtype.ext <| MonoidHom.ext fun a => Units.ext <| by
    simp only [CommAlgCat.hom_id, Algebra.TensorProduct.map_id, ConcreteCategory.hom_ofHom,
      MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.coe_comp, Function.comp_apply, Units.coe_map,
      MonoidHom.coe_coe, AlgHom.coe_id, id_eq, CommGrpCat.hom_id, MonoidHom.id_apply]
  map_comp φ ψ := CommGrpCat.ext fun f => Subtype.ext <| MonoidHom.ext fun a => Units.ext <|
    DFunLike.congr_fun (Algebra.TensorProduct.map_comp ψ.hom φ.hom (.id K L) (.id K L)) _

variable (T : CommAlgCat.{u} K ⥤ CommGrpCat.{u})

/-- `X_*(T)` over `K^s` as a `Gal(K^s/K)`-module (`σ` acts by `λ ↦ σ ∘ λ ∘ σ⁻¹`).
See more: milne-adt, §8, p.113 (pdf p.121), prose, before Theorem 8.13.
Catalogue: nt-def-dual-torus. -/
abbrev cocharacterModule : Rep.{u + 1} ℤ (SeparableClosure K ≃ₐ[K] SeparableClosure K) :=
  underHomRep K (commMultiplicativeGroup K ⋙ CommGrpCat.toAddCommGrp)
    (T ⋙ CommGrpCat.toAddCommGrp) (SeparableClosure K)

/-- The dual torus `T^`: the torus over `K` with `X^*(T^) = X_*(T)` as `Gal(K^s/K)`-modules
(so `X_*(T^) = X^*(T)`). `X_*(T)` is taken through a `u`-small copy (`Small.{u}`, true for a
torus, `X_*(T) ≅ ℤ^n`), so that `T^` is again a group functor `CommAlgCat.{u} K ⥤ CommGrpCat.{u}`.
See more: milne-adt, §8, p.113 (pdf p.121), prose, before Theorem 8.13.
Catalogue: nt-def-dual-torus. -/
def dualTorus [Small.{u} (cocharacterModule T)] : CommAlgCat.{u} K ⥤ CommGrpCat.{u} :=
  torusOfCharacters (SeparableClosure K) (Rep.of
    ((Shrink.linearEquiv.{u} ℤ (cocharacterModule T)).symm.conjRingEquiv.toMonoidHom.comp
      (cocharacterModule T).ρ))

variable [TopologicalSpace K]

/-- A generalised character `χ : T(K) → ℂˣ` is unramified: continuous and trivial on every
compact subgroup of `T(K)` (the maximal one being `T(O_K)`).
See more: milne-adt, §8, p.115 (pdf p.123), prose, before Theorem 8.15.
Catalogue: nt-def-unramified-character-3. -/
def IsUnramifiedCharacter (χ : T.obj (.of K K) →* ℂˣ) : Prop :=
  @Continuous _ _ (pointsTopology T (.of K K)) _ χ ∧ ∀ H : Subgroup (T.obj (.of K K)),
    @IsCompact _ (pointsTopology T (.of K K)) H → ∀ h ∈ H, χ h = 1

/-- `χ̃ ∈ ^L T^0 = Hom(X_*(T), ℂˣ)` extends `λ ↦ χ(λ(ϖ))` on `X_*(T)^{Gal}` (`ϖ` a uniformiser).
See more: milne-adt, §8, p.115 (pdf p.123), prose, before Theorem 8.15.
Catalogue: nt-def-unramified-character-3. -/
def IsUnramifiedLift (χ : T.obj (.of K K) →* ℂˣ) (ϖ : (commMultiplicativeGroup K).obj (.of K K))
    (t : Multiplicative (cocharacterModule T) →* ℂˣ) : Prop :=
  let ι := CommAlgCat.ofHom (Algebra.ofId K (SeparableClosure K))
  ∀ c : cocharacterModule T, (∀ σ, (cocharacterModule T).ρ σ c = c) → ∀ x : T.obj (.of K K),
    Additive.ofMul ((T.map ι).hom x) = (c.app (Under.mk (𝟙 _))).hom
      (Additive.ofMul (((commMultiplicativeGroup K).map ι).hom ϖ)) → t (.ofAdd c) = χ x

end AlgebraicGroup

namespace Rep

variable {Γ : Type*} [Group Γ] (A : Rep.{w} ℤ Γ) {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `Γ` acting on `^L T^0 = T^(ℂ) = Hom(A, ℂˣ)` through `A`: `(σ f)(a) = f(σ⁻¹ a)`.
See more: milne-adt, §8, p.114 (pdf p.122), prose, before Theorem 8.14.
Catalogue: nt-con-l-group-langlands-dual-group. -/
def dualTorusAction : Γ →* MulAut (Multiplicative A →* ℂˣ) where
  toFun σ :=
    { toFun := fun f => f.comp (A.ρ σ⁻¹).toAddMonoidHom.toMultiplicative
      invFun := fun f => f.comp (A.ρ σ).toAddMonoidHom.toMultiplicative
      left_inv := fun f => MonoidHom.ext fun a => by
        simp only [MonoidHom.coe_comp, AddMonoidHom.coe_toMultiplicative,
          LinearMap.toAddMonoidHom_coe, Function.comp_apply, toAdd_ofAdd,
          Representation.inv_self_apply, ofAdd_toAdd]
      right_inv := fun f => MonoidHom.ext fun a => by
        simp only [MonoidHom.coe_comp, AddMonoidHom.coe_toMultiplicative,
          LinearMap.toAddMonoidHom_coe, Function.comp_apply, toAdd_ofAdd,
          Representation.self_inv_apply, ofAdd_toAdd]
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun f => MonoidHom.ext fun a => by
    simp only [inv_one, map_one, MulEquiv.coe_mk, Equiv.coe_fn_mk, MonoidHom.coe_comp,
      AddMonoidHom.coe_toMultiplicative, LinearMap.toAddMonoidHom_coe, Function.comp_apply,
      Module.End.one_apply, ofAdd_toAdd, MulAut.one_apply]
  map_mul' σ τ := MulEquiv.ext fun f => MonoidHom.ext fun a => by
    simp only [mul_inv_rev, map_mul, MulEquiv.coe_mk, Equiv.coe_fn_mk, MonoidHom.coe_comp,
      AddMonoidHom.coe_toMultiplicative, LinearMap.toAddMonoidHom_coe, Function.comp_apply,
      Module.End.mul_apply, MulAut.mul_apply, toAdd_ofAdd]

/-- The L-group `^L T = T^(ℂ) ⋊ Γ`, `T^(ℂ) = Hom(A, ℂˣ)`, for `A = X_*(T)` and `Γ = G_K`.
See more: milne-adt, §8, p.114 (pdf p.122), prose, before Theorem 8.14.
Catalogue: nt-con-l-group-langlands-dual-group. -/
abbrev LGroup : Type _ := (Multiplicative A →* ℂˣ) ⋊[A.dualTorusAction] Γ

/-- `^L T` carries pointwise convergence on `T^(ℂ)` (the complex topology) times that of `Γ`.
See more: milne-adt, §8, p.114 (pdf p.122), prose, before Theorem 8.14.
Catalogue: nt-con-l-group-langlands-dual-group. -/
instance [TopologicalSpace Γ] : TopologicalSpace A.LGroup :=
  TopologicalSpace.induced (fun x => ((⇑x.left : Multiplicative A → ℂˣ), x.right)) inferInstance

/-- `L(s,χ,r) = det(1 - r(χ̃ ⋊ σ) q^{-s} | V)⁻¹`, `χ̃ ∈ ^L T^0` from `χ`, `σ` Frobenius, `q = N(ω)`.
See more: milne-adt, §8, p.115 (pdf p.123), prose, before Theorem 8.15.
Catalogue: nt-def-l-series-of-an-unramified-character-and-a-representation-of. -/
def unramifiedLFactor (r : Representation ℂ A.LGroup V) (t : Multiplicative A →* ℂˣ) (σ : Γ)
    (q : ℕ) (s : ℂ) : ℂ :=
  (LinearMap.det (1 - ((q : ℂ) ^ (-s)) • r (SemidirectProduct.inl t * SemidirectProduct.inr σ)))⁻¹

/-- `L^S(s,χ,r) = ∏_{v ∉ S} L(s,χ_v,r_v)`, from `χ̃_v`, `Frob_v ∈ Γ` and `q_v` at each place.
See more: milne-adt, §8, p.115 (pdf p.123), prose, before Theorem 8.15.
Catalogue: nt-def-automorphic-l-series-l-s-s-r-of-a-torus-character. -/
def partialLSeries (r : Representation ℂ A.LGroup V) {P : Type*} (S : Finset P)
    (t : P → Multiplicative A →* ℂˣ) (σ : P → Γ) (q : P → ℕ) (s : ℂ) : ℂ :=
  ∏' v : {v // v ∉ S}, A.unramifiedLFactor r (t v) (σ v) (q v) s

end Rep

namespace MonoidHom

variable {L Γ W : Type*} [Group L] [Group Γ] [Group W] [TopologicalSpace L] [TopologicalSpace W]

/-- `φ : W → L` is admissible: continuous and compatible with `p : L → Γ` and `π : W → Γ`.
See more: milne-adt, §8, p.114 (pdf p.122), prose, before Theorem 8.14.
Catalogue: nt-def-admissible-homomorphism-l-parameter. -/
def IsLParameter (p : L →* Γ) (π : W →* Γ) (φ : W →* L) : Prop := Continuous φ ∧ p.comp φ = π

end MonoidHom

namespace RootPairing

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- L-group datum of a reductive `G` with root datum `P` and `*`-action `μ` of `Γ = G_K`: a split
`Ĝ` over `ℂ` with root datum identified with `P^∨`, a pinning of `Ĝ`, and `Γ` acting on `Ĝ` by the
pinned automorphisms dual to `μ` (`Pinning.IsPinnedAut`: on `X^*(T^) = X_*(T)` by `μ σ`, the simple
root homomorphisms permuted as `μ σ` permutes the simple roots), with open kernel. So `μ σ = 1`
forces `σ` to fix `T^` and every simple root homomorphism.
See more: milne-adt, §8, p.116 (pdf p.124), prose (The general conjecture).
Catalogue: nt-con-l-group-langlands-dual-group-of-a-reductive-group. -/
structure LGroupDatum (P : RootDatum ι X Y) (μ : Γ →* P.Aut) where
  /-- The coordinate ring `ℂ[Ĝ]`. -/ Hopf : Type
  [commRing : CommRing Hopf] [hopfAlgebra : HopfAlgebra ℂ Hopf]
  /-- `Ĝ`, split reductive with root datum `(Y, X)`. -/
  dualGroup : HopfAlgebra.SplitReductiveGroup ℂ Hopf ι Y X
  /-- The root datum of `Ĝ` is identified with the dual `P^∨` of `P`. -/
  dualEquiv : RootPairing.Equiv dualGroup.rootDatum P.flip
  /-- A pinning `(T^, B^, {x_α})` of `Ĝ`. -/ pinning : dualGroup.Pinning
  /-- The action of `Γ` on `^L G^0 = Ĝ`. -/
  action : Γ →* CategoryTheory.Aut (HopfAlgebra.convPointsFunctor ℂ Hopf)
  /-- `action σ` is pinned, acting on `X^*(T^) = X_*(T)` by `μ σ` (transported by `dualEquiv`). -/
  isPinnedAut : ∀ σ, pinning.IsPinnedAut (action σ)
    ((Equiv.weightEquiv _ _ dualEquiv).toAddEquiv.trans
      ((Equiv.coweightEquiv P P (μ σ)).toAddEquiv.trans
        (Equiv.weightEquiv _ _ dualEquiv).symm.toAddEquiv))
  /-- `action σ` sends the simple root homomorphism `x_α` to `x_{μ σ α}`. -/
  action_rootPoint : ∀ σ (i : pinning.base.support), ∃ h : dualEquiv.indexEquiv.symm
      ((μ σ).indexEquiv (dualEquiv.indexEquiv i)) ∈ pinning.base.support,
    ∀ (R : CommAlgCat.{0} ℂ) (x : R), ((action σ).hom.app R).hom
      (HopfAlgebra.rootPoint (pinning.rootHom i) x) =
        HopfAlgebra.rootPoint (pinning.rootHom ⟨_, h⟩) x
  /-- The action has open kernel. -/ isOpen_ker : IsOpen (action.ker : Set Γ)

attribute [instance] LGroupDatum.commRing LGroupDatum.hopfAlgebra

variable {P : RootDatum ι X Y} {μ : Γ →* P.Aut}

/-- `^L G = Ĝ(ℂ) ⋊ Γ` (`LanglandsDual.SemidirectLGroup` at `ℂ`).
See more: milne-adt, §8, p.116 (pdf p.124), prose (The general conjecture).
Catalogue: nt-con-l-group-langlands-dual-group-of-a-reductive-group. -/
abbrev LGroupDatum.LGroup (D : LGroupDatum P μ) : Type _ :=
  LanglandsDual.SemidirectLGroup D.action (.of ℂ ℂ)

/-- `^L G` carries the coordinatewise (complex) topology on `Ĝ(ℂ)` times that of `Γ`.
See more: milne-adt, §8, p.116 (pdf p.124), prose (The general conjecture).
Catalogue: nt-con-l-group-langlands-dual-group-of-a-reductive-group. -/
instance (D : LGroupDatum P μ) : TopologicalSpace D.LGroup :=
  TopologicalSpace.induced (fun x : D.LGroup =>
    ((fun h : D.Hopf => ((show HopfAlgebra.Points ℂ D.Hopf ℂ from x.left) :
      WithConv (D.Hopf →ₐ[ℂ] ℂ)).ofConv h), x.right)) inferInstance

end RootPairing
