/-
Equivariant modules on a torsor are extensions of scalars of their invariant elements.
-/
import Canon.CharacterStack.Torsor
import Canon.Lemmas.Published5.DiagonalCoaction
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.IsTensorProduct

/-!
# Descent along a torsor

Let `P = Spec B` be a torsor under `G = Spec H` over `Spec R`.  The isomorphism
`B ⊗[R] B ≃ B ⊗ H` turns a coaction of `H` on a `B`-module `N`, semilinear along the coaction on
`B`, into descent data for `N` along `R → B`, and `N` is the extension of scalars of the module of
the elements fixed by the coaction.

## Main results

* `Published5.isBaseChange_eqLocus`: flat descent of modules.
* `Published5.isBaseChange_of_faithfullyFlat`: extensions of scalars descend along faithfully flat
  maps.
* `Published5.isBaseChange_invariants`: equivariant modules are extensions of scalars of their
  invariant elements.
* `Published5.exists_linearEquiv_canonicalMap`: the torsor condition as an isomorphism of modules.
-/

open TensorProduct

noncomputable section

namespace Published5

universe u

section Flat

/-- A map with the universal property of the extension of scalars is an extension of scalars. -/
theorem isBaseChange_of_existsUnique {R B M N : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (j : M →ₗ[R] N) (h : ∀ (X : Type u) [AddCommGroup X] [Module B X] (g : M →+ X),
      (∀ (r : R) (m : M), g (r • m) = algebraMap R B r • g m) →
        ∃! h : N →ₗ[B] X, ∀ m, h (j m) = g m) : IsBaseChange B j := by
  refine IsBaseChange.of_lift_unique _ fun X _ _ _ _ g => ?_
  let : AddCommGroup X := Module.addCommMonoidToAddCommGroup B
  obtain ⟨l, hl, hu⟩ := h X g.toAddMonoidHom fun r m => by
    rw [algebraMap_smul]
    exact g.map_smul r m
  exact ⟨l, LinearMap.ext hl, fun l' hl' => hu l' (LinearMap.congr_fun hl')⟩

/-- An extension of scalars along the identity is bijective. -/
theorem bijective_of_isBaseChange {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {g : M →ₗ[R] N} (h : IsBaseChange R g) :
    Function.Bijective g := by
  have e : ⇑g = h.equiv ∘ (TensorProduct.lid R M).symm := funext fun m => by
    simp [h.equiv_tmul]
  rw [e]
  exact h.equiv.bijective.comp (TensorProduct.lid R M).symm.bijective

variable {R B N : Type*} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup N] [Module R N]
  [Module B N] [IsScalarTower R B N]

/-- **Flat descent of modules.**  Let `B` be a flat algebra over `R` and `N` a module over `B` with
a `B`-linear map `θ : N → B ⊗ N` which is a section of the action and whose values have the same
image under `id ⊗ θ` and under `b ⊗ n ↦ b ⊗ (1 ⊗ n)`.  Then `N` is the extension of scalars of the
module of the elements `n` with `θ n = 1 ⊗ n`. -/
theorem isBaseChange_eqLocus [Module.Flat R B] (θ : N →ₗ[B] B ⊗[R] N)
    (hθ : ∀ n, (LinearMap.id : N →ₗ[R] N).liftBaseChange B (θ n) = n)
    (hθ' : ∀ n, (θ.restrictScalars R).lTensor B (θ n) =
      (TensorProduct.mk R B N 1).lTensor B (θ n)) :
    IsBaseChange B
      (LinearMap.eqLocus (θ.restrictScalars R) (TensorProduct.mk R B N 1)).subtype := by
  let M := LinearMap.eqLocus (θ.restrictScalars R) (TensorProduct.mk R B N 1)
  let g : B ⊗[R] M →ₗ[B] N := M.subtype.liftBaseChange B
  have hg : ∀ x, θ (g x) = M.subtype.lTensor B x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      have hm : θ (m : N) = (1 : B) ⊗ₜ[R] (m : N) := m.2
      simp [g, hm, smul_tmul']
  have hinj : Function.Injective g := fun x y h =>
    Module.Flat.lTensor_preserves_injective_linearMap _ M.injective_subtype
      ((hg x).symm.trans ((congrArg θ h).trans (hg y)))
  have hsurj : Function.Surjective g := fun n => by
    have hn : θ n ∈ LinearMap.eqLocus (AlgebraTensorModule.lTensor B B (θ.restrictScalars R))
        (AlgebraTensorModule.lTensor B B (TensorProduct.mk R B N 1)) := hθ' n
    rw [Module.Flat.eqLocus_lTensor_eq] at hn
    obtain ⟨x, hx⟩ := hn
    refine ⟨x, ?_⟩
    rw [← hθ (g x), hg, ← hθ n]
    exact congrArg _ hx
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩) fun m => ?_
  exact (LinearMap.liftBaseChange_tmul ..).trans (one_smul B _)

/-- **Extensions of scalars descend along faithfully flat maps.**  Let `R → S → Q` be maps of rings,
the second one faithfully flat.  If the extension of scalars of an `S`-module `N` to `Q` is the
extension of scalars of an `R`-module `M`, along a map `M → N`, then `N` is the extension of scalars
of `M`. -/
theorem isBaseChange_of_faithfullyFlat {S Q M O : Type*} [CommRing S] [CommRing Q] [Algebra R S]
    [Algebra S Q] [Algebra R Q] [IsScalarTower R S Q] [Module.FaithfullyFlat S Q]
    [AddCommGroup M] [Module R M] [AddCommGroup O] [Module R O] [Module S O] [Module Q O]
    [IsScalarTower R S O] [IsScalarTower S Q O] [IsScalarTower R Q O] [Module S N]
    [IsScalarTower R S N] {g : M →ₗ[R] N} {v : N →ₗ[S] O} (hv : IsBaseChange Q v)
    (h : IsBaseChange Q (v.restrictScalars R ∘ₗ g)) : IsBaseChange S g := by
  let L : S ⊗[R] M →ₗ[S] N := g.liftBaseChange S
  have hL : ∀ m, L (1 ⊗ₜ m) = g m := fun m => by simp [L]
  have hvL : IsBaseChange Q (v ∘ₗ L) := by
    refine IsBaseChange.of_comp (TensorProduct.isBaseChange R M S) ?_
    convert h using 1
    exact LinearMap.ext fun m => congrArg v (hL m)
  have hbij : Function.Bijective (L.lTensor Q) := by
    have e : ⇑(L.lTensor Q) = hv.equiv.symm ∘ hvL.equiv := funext fun x => by
      rw [Function.comp_apply, LinearEquiv.eq_symm_apply]
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul q x => simp
    rw [e]
    exact hv.equiv.symm.bijective.comp hvL.equiv.bijective
  rw [Module.FaithfullyFlat.lTensor_bijective_iff_bijective] at hbij
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective L hbij) hL

end Flat

section Coaction

variable {k H R B : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing R] [Algebra k R]
  [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  (coact : B →ₐ[k] B ⊗[k] H) (e : B ⊗[R] B ≃ₗ[B] B ⊗[k] H)
  (M : Type*) [AddCommGroup M] [Module k M] [Module R M] [Module B M] [IsScalarTower k B M]
  [IsScalarTower R B M] [IsScalarTower k R M]

/-- The isomorphism `B ⊗[R] M ≃ M ⊗ H` induced by an isomorphism `B ⊗[R] B ≃ B ⊗ H` of modules
over the first factor. -/
def splitting : B ⊗[R] M ≃ₗ[k] M ⊗[k] H :=
  (TensorProduct.comm R B M).restrictScalars k ≪≫ₗ
    ((AlgebraTensorModule.cancelBaseChange R B B M B).symm ≪≫ₗ e.lTensor M ≪≫ₗ
      AlgebraTensorModule.cancelBaseChange k B B M H).restrictScalars k

variable {M}

/-- Its value on pure tensors. -/
theorem splitting_tmul (he : ∀ b, e (1 ⊗ₜ b) = coact b) (b : B) (m : M) :
    splitting e M (b ⊗ₜ m) = tensorSMul (coact b) (m ⊗ₜ[k] (1 : H)) := by
  change AlgebraTensorModule.cancelBaseChange k B B M H (m ⊗ₜ[B] e (1 ⊗ₜ b)) = _
  rw [he]
  induction coact b using TensorProduct.induction_on with
  | zero => simp
  | tmul c h => simp
  | add x y hx hy => rw [tmul_add, map_add, hx, hy, map_add, LinearMap.add_apply]

include e in
/-- The isomorphism is semilinear along the coaction. -/
theorem splitting_smul (he : ∀ b, e (1 ⊗ₜ b) = coact b) (b : B) (x : B ⊗[R] M) :
    splitting e M (b • x) = tensorSMul (coact b) (splitting e M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul c m =>
    rw [smul_tmul', splitting_tmul coact e he, splitting_tmul coact e he, smul_eq_mul, map_mul,
      tensorSMul_mul]

/-- The action of `B` on a module, read through the isomorphism. -/
theorem rid_counit_splitting (he : ∀ b, e (1 ⊗ₜ b) = coact b)
    (hB : ∀ b, (Coalgebra.counit (R := k) (A := H)).lTensor B (coact b) = b ⊗ₜ[k] (1 : k))
    (x : B ⊗[R] M) :
    TensorProduct.rid k M ((Coalgebra.counit (R := k) (A := H)).lTensor M (splitting e M x)) =
      (LinearMap.id : M →ₗ[R] M).liftBaseChange B x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m =>
    have h : ∀ t : B ⊗[k] H, (Coalgebra.counit (R := k) (A := H)).lTensor M
        (tensorSMul t (m ⊗ₜ[k] (1 : H))) = ((Algebra.lsmul k k M).toLinearMap.flip m).rTensor k
          ((Coalgebra.counit (R := k) (A := H)).lTensor B t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
      | tmul c h => simp
    rw [splitting_tmul coact e he, h, hB]
    simp

/-- **Equivariant modules descend.**  Let `H` coact on the flat `R`-algebra `B`, such that
`c ⊗ b ↦ (c ⊗ 1) * coact b` is an isomorphism `e` from `B ⊗[R] B` to `B ⊗ H`.  A `B`-module `N` with
a semilinear coaction `ρ` is the extension of scalars of the `R`-module of its invariant
elements. -/
theorem isBaseChange_invariants [Module.Flat R B] (he : ∀ b, e (1 ⊗ₜ b) = coact b)
    (hB : ∀ b, (Coalgebra.counit (R := k) (A := H)).lTensor B (coact b) = b ⊗ₜ[k] (1 : k))
    (hB' : ∀ b, TensorProduct.assoc k B H H (coact.toLinearMap.rTensor H (coact b)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor B (coact b))
    (ρ : M →ₗ[k] M ⊗[k] H) (hρ : ∀ b m, ρ (b • m) = tensorSMul (coact b) (ρ m))
    (hM : ∀ m, (Coalgebra.counit (R := k) (A := H)).lTensor M (ρ m) = m ⊗ₜ[k] (1 : k))
    (hM' : ∀ m, TensorProduct.assoc k M H H (ρ.rTensor H (ρ m)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor M (ρ m))
    (M₀ : Submodule R M) (hM₀ : ∀ m, m ∈ M₀ ↔ ρ m = m ⊗ₜ[k] (1 : H)) :
    IsBaseChange B M₀.subtype := by
  let c := splitting e M
  let θ : M →ₗ[B] B ⊗[R] M :=
    { toFun := fun m => c.symm (ρ m)
      map_add' := fun m m' => by rw [map_add, map_add]
      map_smul' := fun b m => c.injective (by
        rw [c.apply_symm_apply, RingHom.id_apply, hρ]
        exact ((splitting_smul coact e he b _).trans (congrArg _ (c.apply_symm_apply _))).symm) }
  have hθ : ∀ m, c (θ m) = ρ m := fun m => c.apply_symm_apply _
  have hι : ∀ m : M, c (1 ⊗ₜ m) = m ⊗ₜ[k] (1 : H) := fun m => by
    rw [splitting_tmul coact e he, map_one, tensorSMul_one]
  -- the isomorphism of the triple tensor products
  let Ψ : B ⊗[R] (B ⊗[R] M) ≃ₗ[k] (M ⊗[k] H) ⊗[k] H := splitting e (B ⊗[R] M) ≪≫ₗ c.rTensor H
  have hΨ : ∀ (b : B) (x : B ⊗[R] M), Ψ (b ⊗ₜ x) =
      c.toLinearMap.rTensor H (tensorSMul (coact b) (x ⊗ₜ[k] (1 : H))) := fun b x =>
    congrArg (c.toLinearMap.rTensor H) (splitting_tmul coact e he b x)
  have hΨθ : ∀ x, Ψ ((θ.restrictScalars R).lTensor B x) = ρ.rTensor H (c x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      rw [LinearMap.lTensor_tmul, hΨ, splitting_tmul coact e he]
      induction coact b using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
      | tmul a h =>
        simp only [tensorSMul_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, hρ]
        congr 1
        exact (splitting_smul coact e he a _).trans (congrArg _ (hθ m))
  have hΨι : ∀ x, Ψ ((TensorProduct.mk R B M 1).lTensor B x) =
      (TensorProduct.assoc k M H H).symm ((Coalgebra.comul (R := k) (A := H)).lTensor M (c x)) :=
    fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      let f : B →ₗ[k] M := (Algebra.lsmul k k M).toLinearMap.flip m
      have hf : ∀ t : B ⊗[k] H, tensorSMul t (m ⊗ₜ[k] (1 : H)) = f.rTensor H t := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
        | tmul a h => simp [f]
      have h₁ : ∀ t : B ⊗[k] H, c.toLinearMap.rTensor H (tensorSMul t ((1 ⊗ₜ m) ⊗ₜ[k] (1 : H))) =
          (f.rTensor H).rTensor H (coact.toLinearMap.rTensor H t) := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
        | tmul a h =>
          simp only [tensorSMul_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, mul_one,
            smul_tmul', smul_eq_mul, AlgHom.toLinearMap_apply, ← hf]
          exact congrArg (· ⊗ₜ[k] h) (splitting_tmul coact e he a m)
      have h₂ : ∀ t : B ⊗[k] H, (TensorProduct.assoc k M H H).symm
          ((Coalgebra.comul (R := k) (A := H)).lTensor M (f.rTensor H t)) =
            (f.rTensor H).rTensor H ((TensorProduct.assoc k B H H).symm
              ((Coalgebra.comul (R := k) (A := H)).lTensor B t)) := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t t' ht ht' => simp only [map_add, ht, ht']
        | tmul a h =>
          simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
          induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
          | zero => simp
          | add t t' ht ht' => simp only [tmul_add, map_add, ht, ht']
          | tmul g g' => simp
      rw [LinearMap.lTensor_tmul, hΨ, splitting_tmul coact e he, TensorProduct.mk_apply, h₁, hf, h₂,
        ← hB', LinearEquiv.symm_apply_apply]
  have hdescent : ∀ m, (θ.restrictScalars R).lTensor B (θ m) =
      (TensorProduct.mk R B M 1).lTensor B (θ m) := fun m => Ψ.injective (by
    rw [hΨθ, hΨι, hθ, ← hM', LinearEquiv.symm_apply_apply])
  have hsection : ∀ m, (LinearMap.id : M →ₗ[R] M).liftBaseChange B (θ m) = m := fun m => by
    rw [← rid_counit_splitting coact e he hB]
    exact (congrArg _ ((congrArg _ (hθ m)).trans (hM m))).trans (by simp)
  obtain rfl : M₀ = LinearMap.eqLocus (θ.restrictScalars R) (TensorProduct.mk R B M 1) :=
    Submodule.ext fun m => (hM₀ m).trans
      ⟨fun h => c.injective ((hθ m).trans (h.trans (hι m).symm)),
        fun h => (hθ m).symm.trans ((congrArg c h).trans (hι m))⟩
  exact isBaseChange_eqLocus θ hsection hdescent

end Coaction

section Torsor

open AffineGroup

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R]

/-- The torsor condition as an isomorphism of modules over the functions on the torsor. -/
theorem exists_linearEquiv_canonicalMap {B : Type u} [CommRing B] [Algebra k B] [Algebra R B]
    [IsScalarTower k R B] (coact : B →ₐ[k] B ⊗[k] H)
    (hstr : ∀ r : R, coact (algebraMap R B r) = algebraMap R B r ⊗ₜ[k] (1 : H))
    (hs : Function.Surjective (canonicalMap coact))
    (hk : RingHom.ker (canonicalMap coact) = Ideal.span
      (Set.range fun r : R => algebraMap R B r ⊗ₜ[k] (1 : B) - (1 : B) ⊗ₜ[k] algebraMap R B r)) :
    ∃ e : B ⊗[R] B ≃ₗ[B] B ⊗[k] H, ∀ b, e (1 ⊗ₜ b) = coact b := by
  let c : B →ₐ[R] B ⊗[k] H := { coact with commutes' := hstr }
  let f : B ⊗[R] B →ₐ[B] B ⊗[k] H :=
    Algebra.TensorProduct.lift (Algebra.ofId B (B ⊗[k] H)) c fun _ _ => Commute.all _ _
  have hf : ∀ b b' : B, f (b ⊗ₜ b') = canonicalMap coact (b ⊗ₜ b') := fun b b' => rfl
  let q : B ⊗[k] B →ₐ[k] B ⊗[R] B := Algebra.TensorProduct.mapOfCompatibleSMul R k k B B
  have hfq : ∀ x, f (q x) = canonicalMap coact x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b b' => exact hf b b'
  refine ⟨LinearEquiv.ofBijective f.toLinearMap ⟨(injective_iff_map_eq_zero f).2 fun x hx => ?_,
    fun y => ?_⟩, fun b => ?_⟩
  · obtain ⟨x, rfl⟩ := Algebra.TensorProduct.mapOfCompatibleSMul_surjective R k k B B x
    have hx' : x ∈ RingHom.ker (canonicalMap coact) := (hfq x).symm.trans hx
    rw [hk] at hx'
    change x ∈ RingHom.ker q
    refine Ideal.span_le.2 ?_ hx'
    rintro _ ⟨r, rfl⟩
    simp [q, Algebra.algebraMap_eq_smul_one, smul_tmul]
  · obtain ⟨x, rfl⟩ := hs y
    exact ⟨q x, hfq x⟩
  · exact (hf 1 b).trans (by simp [canonicalMap, ← Algebra.TensorProduct.one_def])

end Torsor

end Published5
