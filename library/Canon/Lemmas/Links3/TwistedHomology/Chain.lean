/-
Chains of a simplicial set with a group action, with twisted coefficients: the generators.
-/
import Canon.Published3.TwistedHomology.Chains

/-!
# Generators of the twisted chains

Let a group `G` act on a simplicial set `L` and let `A` be a representation of `G`.

* `Published3.TwistedHomology.twistedChain A L n x a` is the class of `x ⊗ a` in the chains of
  degree `n` of `L` with coefficients twisted by `A`.
* The class of `g x ⊗ g a` is the class of `x ⊗ a` (`twistedChain_smul`).
* The boundary of the class of `x ⊗ a` is the alternating sum of the classes of `d_i x ⊗ a`
  (`d_twistedChain`).
* Maps out of the twisted chains are determined by their values on these classes
  (`twistedChains_hom_ext`), and a family of linear maps `A → M` that is compatible with the
  action of `G` gives a map out of the twisted chains (`twistedChainsLift`).
-/

universe u

open CategoryTheory Opposite Simplicial TensorProduct

noncomputable section

namespace Published3.TwistedHomology

variable {k G : Type u} [CommRing k] [Group G]

section

variable (A : Rep.{u} k G) (L : SimplicialObject (Action (Type u) G))

/-- The class of `x ⊗ a` in the twisted chains of degree `n`, for an `n`-simplex `x` and an element
`a` of the coefficients. -/
def twistedChain (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) : A.V →ₗ[k] (twistedChains A L).X n :=
  (Rep.coinvariantsTensorMk A ((L ⋙ Rep.linearization k G).obj (op ⦋n⦌))).flip
    (MonoidAlgebra.single x 1)

end

variable {A : Rep.{u} k G} {L : SimplicialObject (Action (Type u) G)}

/-- The class of `g x ⊗ g a` is the class of `x ⊗ a`. -/
theorem twistedChain_smul {n : ℕ} (g : G) (x : (L.obj (op ⦋n⦌)).V) (a : A.V) :
    twistedChain A L n ((L.obj (op ⦋n⦌)).ρ g x) (A.ρ g a) = twistedChain A L n x a := by
  have h := Representation.Coinvariants.mk_self_apply
    (A.ρ.tprod (Representation.linearize k G (L.obj (op ⦋n⦌)))) g
    (a ⊗ₜ[k] MonoidAlgebra.single x 1)
  rw [Representation.tprod_apply, TensorProduct.map_tmul, Representation.linearize_single] at h
  exact h

/-- Two linear maps out of the twisted chains of degree `n` that agree on the classes of all
`x ⊗ a` are equal. -/
theorem twistedChains_lhom_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    {f g : (twistedChains A L).X n →ₗ[k] M}
    (h : ∀ x a, f (twistedChain A L n x a) = g (twistedChain A L n x a)) : f = g := by
  refine Representation.Coinvariants.hom_ext (TensorProduct.ext ?_)
  exact LinearMap.ext fun a => MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring (h x a)

/-- Two maps out of the twisted chains of degree `n` that agree on the classes of all `x ⊗ a` are
equal. -/
theorem twistedChains_hom_ext {n : ℕ} {M : ModuleCat.{u} k} {f g : (twistedChains A L).X n ⟶ M}
    (h : ∀ x a, f (twistedChain A L n x a) = g (twistedChain A L n x a)) : f = g :=
  ModuleCat.hom_ext (twistedChains_lhom_ext h)

/-- The linear map `A ⊗ k[L_n] → M` that sends `a ⊗ x` to `f x a`. -/
private def liftTensor {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (f : (L.obj (op ⦋n⦌)).V → A.V →ₗ[k] M) :
    A.V ⊗[k] MonoidAlgebra k (L.obj (op ⦋n⦌)).V →ₗ[k] M :=
  TensorProduct.lift ((Finsupp.lift _ k _ f).comp
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap).flip

private theorem liftTensor_tmul_single {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (f : (L.obj (op ⦋n⦌)).V → A.V →ₗ[k] M) (x : (L.obj (op ⦋n⦌)).V) (a : A.V) :
    liftTensor f (a ⊗ₜ[k] MonoidAlgebra.single x 1) = f x a := by
  simp [liftTensor]

/-- A map between the twisted chains of degree `n` of two simplicial sets is an isomorphism if a
linear map in the other direction inverts it on the classes of all `x ⊗ a`. -/
theorem isIso_of_twistedChain_inverse {H : Type u} [Group H] {B : Rep.{u} k H}
    {M : SimplicialObject (Action (Type u) H)} {n : ℕ}
    (f : (twistedChains A L).X n ⟶ (twistedChains B M).X n)
    (f' : (twistedChains B M).X n →ₗ[k] (twistedChains A L).X n)
    (h : ∀ x a, f' (f (twistedChain A L n x a)) = twistedChain A L n x a)
    (h' : ∀ x a, f (f' (twistedChain B M n x a)) = twistedChain B M n x a) : IsIso f :=
  ⟨ModuleCat.ofHom f', twistedChains_hom_ext h, twistedChains_hom_ext h'⟩

/-- A family of linear maps `f x : A → M`, one for each `n`-simplex `x`, with
`f (g x) (g a) = f x a` gives a linear map from the twisted chains of degree `n` to `M`. -/
def twistedChainsLift {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (f : (L.obj (op ⦋n⦌)).V → A.V →ₗ[k] M)
    (hf : ∀ (g : G) x a, f ((L.obj (op ⦋n⦌)).ρ g x) (A.ρ g a) = f x a) :
    (twistedChains A L).X n →ₗ[k] M :=
  Representation.Coinvariants.lift
    (A.ρ.tprod (Representation.linearize k G (L.obj (op ⦋n⦌)))) (liftTensor f) fun g => by
      refine TensorProduct.ext (LinearMap.ext fun a => MonoidAlgebra.lhom_ext' fun x =>
        LinearMap.ext_ring ?_)
      change liftTensor f (A.ρ.tprod (Representation.linearize k G (L.obj (op ⦋n⦌))) g
        (a ⊗ₜ[k] MonoidAlgebra.single x 1)) = liftTensor f (a ⊗ₜ[k] MonoidAlgebra.single x 1)
      rw [Representation.tprod_apply, TensorProduct.map_tmul, Representation.linearize_single,
        liftTensor_tmul_single, liftTensor_tmul_single, hf]

/-- The map of `twistedChainsLift` sends the class of `x ⊗ a` to `f x a`. -/
theorem twistedChainsLift_twistedChain {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (f : (L.obj (op ⦋n⦌)).V → A.V →ₗ[k] M)
    (hf : ∀ (g : G) x a, f ((L.obj (op ⦋n⦌)).ρ g x) (A.ρ g a) = f x a)
    (x : (L.obj (op ⦋n⦌)).V) (a : A.V) :
    twistedChainsLift f hf (twistedChain A L n x a) = f x a :=
  liftTensor_tmul_single f x a

set_option backward.isDefEq.respectTransparency false in
/-- The boundary of a simplex in the complex of representations of the chains of `L`. -/
private theorem d_single (n : ℕ) (x : (L.obj (op ⦋n + 1⦌)).V) :
    (((AlgebraicTopology.alternatingFaceMapComplex (Rep.{u} k G)).obj
      (L ⋙ Rep.linearization k G)).d (n + 1) n).hom (MonoidAlgebra.single x 1) =
      ∑ i : Fin (n + 2), MonoidAlgebra.single ((L.δ i).hom x) ((-1 : k) ^ (i : ℕ)) := by
  simp [SimplicialObject.δ, ← Int.cast_smul_eq_zsmul k ((-1) ^ _ : ℤ), ← Rep.ofHom_smul,
    ← Rep.ofHom_sum, Representation.IntertwiningMap.sum_apply,
    Representation.IntertwiningMap.smul_apply, (Representation.linearizeMap_single), smul_eq_mul]

/-- The boundary of the class of `x ⊗ a` is the alternating sum of the classes of `d_i x ⊗ a`. -/
theorem d_twistedChain (n : ℕ) (x : (L.obj (op ⦋n + 1⦌)).V) (a : A.V) :
    (twistedChains A L).d (n + 1) n (twistedChain A L (n + 1) x a) =
      ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) • twistedChain A L n ((L.δ i).hom x) a := by
  refine (congrArg (Rep.coinvariantsTensorMk A _ a) (d_single n x)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_one ((-1 : k) ^ (i : ℕ)), ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul,
    smul_eq_mul, mul_one]
  rfl

/-- A map of complexes out of the twisted chains: a family of linear maps `f n x : A → K_n`, one for
each `n`-simplex `x`, with `f n (g x) (g a) = f n x a` and with the boundary of `f (n + 1) x a`
equal to the alternating sum of the `f n (d_i x) a`, gives a map from the twisted chains of `L` to
the complex `K`. -/
def twistedChainsDesc {K : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : ∀ n : ℕ, (L.obj (op ⦋n⦌)).V → A.V →ₗ[k] K.X n)
    (hf : ∀ n (g : G) x a, f n ((L.obj (op ⦋n⦌)).ρ g x) (A.ρ g a) = f n x a)
    (hd : ∀ n x a, K.d (n + 1) n (f (n + 1) x a) =
      ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) • f n ((L.δ i).hom x) a) :
    twistedChains A L ⟶ K where
  f n := ModuleCat.ofHom (twistedChainsLift (f n) (hf n))
  comm' := by
    rintro _ n rfl
    refine twistedChains_hom_ext fun x a => ?_
    refine (congrArg (K.d (n + 1) n)
      (twistedChainsLift_twistedChain (f (n + 1)) (hf (n + 1)) x a)).trans ((hd n x a).trans ?_)
    refine Eq.trans ?_ (congrArg (twistedChainsLift (f n) (hf n)) (d_twistedChain n x a)).symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, twistedChainsLift_twistedChain]

/-- The map of `twistedChainsDesc` sends the class of `x ⊗ a` to `f n x a`. -/
theorem twistedChainsDesc_f_twistedChain {K : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : ∀ n : ℕ, (L.obj (op ⦋n⦌)).V → A.V →ₗ[k] K.X n)
    (hf : ∀ n (g : G) x a, f n ((L.obj (op ⦋n⦌)).ρ g x) (A.ρ g a) = f n x a)
    (hd : ∀ n x a, K.d (n + 1) n (f (n + 1) x a) =
      ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) • f n ((L.δ i).hom x) a)
    (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (a : A.V) :
    (twistedChainsDesc f hf hd).f n (twistedChain A L n x a) = f n x a :=
  twistedChainsLift_twistedChain (f n) (hf n) x a

end Published3.TwistedHomology

end
