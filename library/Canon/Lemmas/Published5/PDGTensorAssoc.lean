/-
Associativity of the tensor product of p-DG bimodules.
-/
import Canon.Published5.PDGTensorBimodule

/-!
# Associativity of the tensor product of p-DG bimodules

Tensoring with the bimodule `X ⊗_B Y` is tensoring with `Y` and then with `X`
(`Published5.PDG.tensorTensorIso`).
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Published5.PDG

open _root_.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B C : Alg k p δ}

variable (X : Bimodule A B) (Y : Bimodule B C) (N : Mod C)

/-- The vector `x ⊗ y` of `X ⊗_B Y`. -/
def tmulBimodule : X.carrier →ₗ[k] Y.carrier →ₗ[k] (tensorBimodule X Y).carrier :=
  tmul X (left Y)

variable {X Y}

/-- The left action is on `x`. -/
theorem inl_smul_tmulBimodule (a : A.carrier) (x : X.carrier) (y : Y.carrier) :
    inl A (opposite C) a • tmulBimodule X Y x y =
      tmulBimodule X Y (inl A (opposite B) a • x) y :=
  congrArg (fun f => a • f (tmul X (left Y) x y)) (map_one (tensorRightAction X Y))

/-- The right action is on `y`. -/
theorem inr_smul_tmulBimodule (c : C.carrier) (x : X.carrier) (y : Y.carrier) :
    inr A (opposite C) (op c) • tmulBimodule X Y x y =
      tmulBimodule X Y x (inr B (opposite C) (op c) • y) :=
  one_smul A.carrier (tensorRightAction X Y (op c) (tmul X (left Y) x y))

/-- The differential of `x ⊗ y`. -/
theorem d_tmulBimodule (x : X.carrier) (y : Y.carrier) :
    (tensorBimodule X Y).d (tmulBimodule X Y x y) =
      tmulBimodule X Y (X.d x) y + tmulBimodule X Y x (Y.d y) :=
  rfl

/-- Linear maps out of `X ⊗_B Y` that agree on the vectors `x ⊗ y` agree. -/
theorem tensorBimodule_ext {V : Type*} [AddCommGroup V] [_root_.Module k V]
    {f g : (tensorBimodule X Y).carrier →ₗ[k] V}
    (h : ∀ x y, f (tmulBimodule X Y x y) = g (tmulBimodule X Y x y)) : f = g :=
  tensor_ext (X := X) (N := left Y) h

/-- A linear map that takes the vectors `x ⊗ y` of degree `i` into a submodule takes all vectors of
degree `i` into it. -/
theorem tensorBimodule_map_mem {V : Type*} [AddCommGroup V] [_root_.Module k V] {i : ℤ}
    {S : Submodule k V} (f : (tensorBimodule X Y).carrier →ₗ[k] V)
    (h : ∀ a b, a + b = i → ∀ x ∈ X.grading a, ∀ y ∈ Y.grading b, f (tmulBimodule X Y x y) ∈ S)
    {z : (tensorBimodule X Y).carrier} (hz : z ∈ (tensorBimodule X Y).grading i) : f z ∈ S :=
  tensor_map_mem (X := X) (N := left Y) f h hz

variable (X Y)

/-- The trilinear map `(x, y, n) ↦ x ⊗ (y ⊗ n)`, on `X ⊗_B Y`. -/
def assocPairing : (tensorBimodule X Y).carrier →ₗ[k] N.carrier →ₗ[k]
    (tensor X (tensor Y N)).carrier :=
  tensorLift (X := X) (N := left Y) ((LinearMap.llcomp k N.carrier (tensor Y N).carrier
    (tensor X (tensor Y N)).carrier ∘ₗ tmul X (tensor Y N)).compl₂ (tmul Y N))
    fun b x (y : Y.carrier) => LinearMap.ext fun n => (tmul_smul b x (tmul Y N y n)).symm

/-- Its values. -/
theorem assocPairing_tmul (x : X.carrier) (y : Y.carrier) (n : N.carrier) :
    assocPairing X Y N (tmulBimodule X Y x y) n = tmul X (tensor Y N) x (tmul Y N y n) :=
  rfl

/-- The morphism `(x ⊗ y) ⊗ n ↦ x ⊗ (y ⊗ n)`. -/
def assocHom : tensor (tensorBimodule X Y) N ⟶ tensor X (tensor Y N) :=
  tensorDesc (assocPairing X Y N)
    (fun c w n => LinearMap.congr_fun (tensorBimodule_ext
      (f := (assocPairing X Y N).flip n ∘ₗ
        Algebra.lsmul k k (tensorBimodule X Y).carrier (inr A (opposite C) (op c)))
      (g := (assocPairing X Y N).flip (c • n)) fun x y => by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, Algebra.lsmul_coe,
          inr_smul_tmulBimodule, assocPairing_tmul, tmul_smul]) w)
    (fun a w n => LinearMap.congr_fun (tensorBimodule_ext
      (f := (assocPairing X Y N).flip n ∘ₗ
        Algebra.lsmul k k (tensorBimodule X Y).carrier (inl A (opposite C) a))
      (g := Algebra.lsmul k k (tensor X (tensor Y N)).carrier a ∘ₗ (assocPairing X Y N).flip n)
        fun x y => by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, Algebra.lsmul_coe,
          inl_smul_tmulBimodule, assocPairing_tmul, smul_tmul]) w)
    (fun i j w hw n hn => tensorBimodule_map_mem ((assocPairing X Y N).flip n)
      (fun a b hab x hx y hy => by
        rw [← hab, add_assoc]
        exact tmul_mem hx (tmul_mem hy hn)) hw)
    fun w n => LinearMap.congr_fun (tensorBimodule_ext
      (f := (assocPairing X Y N).flip n ∘ₗ (tensorBimodule X Y).d +
        (assocPairing X Y N).flip (N.d n))
      (g := (tensor X (tensor Y N)).d ∘ₗ (assocPairing X Y N).flip n) fun x y => by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
          d_tmulBimodule, map_add, assocPairing_tmul, d_tmul, add_assoc]) w

/-- The trilinear map `(x, y, n) ↦ (x ⊗ y) ⊗ n`, on `Y ⊗_C N`. -/
def assocInvPairing : X.carrier →ₗ[k] (tensor Y N).carrier →ₗ[k]
    (tensor (tensorBimodule X Y) N).carrier :=
  (tensorLift (X := Y) (N := N) (((LinearMap.llcomp k X.carrier (tensorBimodule X Y).carrier
    (tensor (tensorBimodule X Y) N).carrier ∘ₗ (tmul (tensorBimodule X Y) N).flip).compl₂
      (tmulBimodule X Y).flip).flip) fun c y n => LinearMap.ext fun x =>
        ((tmul_smul c (tmulBimodule X Y x y) n).trans
          (congrArg (tmul (tensorBimodule X Y) N · n) (inr_smul_tmulBimodule c x y))).symm).flip

/-- Its values. -/
theorem assocInvPairing_tmul (x : X.carrier) (y : Y.carrier) (n : N.carrier) :
    assocInvPairing X Y N x (tmul Y N y n) =
      tmul (tensorBimodule X Y) N (tmulBimodule X Y x y) n :=
  rfl

/-- The morphism `x ⊗ (y ⊗ n) ↦ (x ⊗ y) ⊗ n`. -/
def assocInv : tensor X (tensor Y N) ⟶ tensor (tensorBimodule X Y) N :=
  tensorDesc (assocInvPairing X Y N)
    (fun b x => LinearMap.congr_fun (tensor_ext
      (f := assocInvPairing X Y N (inr A (opposite B) (op b) • x))
      (g := assocInvPairing X Y N x ∘ₗ Algebra.lsmul k k (tensor Y N).carrier b) fun y n =>
        congrArg (tmul (tensorBimodule X Y) N · n) (tmul_smul (N := left Y) b x y).symm))
    (fun a x => LinearMap.congr_fun (tensor_ext
      (f := assocInvPairing X Y N (inl A (opposite B) a • x))
      (g := Algebra.lsmul k k (tensor (tensorBimodule X Y) N).carrier a ∘ₗ
        assocInvPairing X Y N x) fun y n =>
        congrArg (tmul (tensorBimodule X Y) N · n) (inl_smul_tmulBimodule a x y).symm))
    (fun i j x hx z hz => tensor_map_mem (assocInvPairing X Y N x)
      (fun a b hab y hy n hn => by
        rw [← hab, ← add_assoc]
        exact tmul_mem (tmul_mem (X := X) (N := left Y) hx hy) hn) hz)
    fun x => LinearMap.congr_fun (tensor_ext
      (f := assocInvPairing X Y N (X.d x) + assocInvPairing X Y N x ∘ₗ (tensor Y N).d)
      (g := (tensor (tensorBimodule X Y) N).d ∘ₗ assocInvPairing X Y N x) fun y n => by
        simp only [LinearMap.add_apply, LinearMap.comp_apply, assocInvPairing_tmul, d_tmul,
          d_tmulBimodule, map_add, add_assoc])

variable {N} in
/-- Morphisms out of `(X ⊗_B Y) ⊗_C N` that agree on the vectors `(x ⊗ y) ⊗ n` agree. -/
theorem tensor_tensor_hom_ext {M : Mod A} {f g : tensor (tensorBimodule X Y) N ⟶ M}
    (h : ∀ x y n, f.toLinearMap (tmul (tensorBimodule X Y) N (tmulBimodule X Y x y) n) =
      g.toLinearMap (tmul (tensorBimodule X Y) N (tmulBimodule X Y x y) n)) : f = g :=
  tensor_hom_ext fun w n => LinearMap.congr_fun (tensorBimodule_ext
    (f := f.toLinearMap.restrictScalars k ∘ₗ (tmul (tensorBimodule X Y) N).flip n)
    (g := g.toLinearMap.restrictScalars k ∘ₗ (tmul (tensorBimodule X Y) N).flip n)
    fun x y => h x y n) w

/-- The tensor functor of `X ⊗_B Y` is that of `Y` followed by that of `X`: the natural isomorphism
`(X ⊗_B Y) ⊗_C N ≅ X ⊗_B (Y ⊗_C N)` takes `(x ⊗ y) ⊗ n` to `x ⊗ (y ⊗ n)`. -/
def tensorTensorIso : tensorFunctor.obj (tensorBimodule X Y) ≅
    tensorFunctor.obj Y ⋙ tensorFunctor.obj X :=
  NatIso.ofComponents (fun N =>
    { hom := assocHom X Y N
      inv := assocInv X Y N
      hom_inv_id := tensor_tensor_hom_ext X Y fun _ _ _ => rfl
      inv_hom_id := tensor_hom_ext fun x z => LinearMap.congr_fun (tensor_ext
        (f := (assocInv X Y N ≫ assocHom X Y N).toLinearMap.restrictScalars k ∘ₗ
          tmul X (tensor Y N) x) (g := tmul X (tensor Y N) x) fun _ _ => rfl) z })
    fun _ => tensor_tensor_hom_ext X Y fun _ _ _ => rfl

end Published5.PDG
