/-
Bimodules that are left orthogonal to the quasi-isomorphisms are flat.
-/
import Canon.Lemmas.PDG.Box.Functor
import Canon.Lemmas.PDG.Derived.QuasiIso
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.Published5.PDGTensorQuasiIso
import Canon.Published5.PDGTensorBimodule

/-!
# Flat bimodules

For a p-DG bimodule `P` over `A` and `B` and a p-DG module `N` over `B` the tensor product
`P ⊗_B N` is `(A ⊗ N) ⊗_E P` with `E = A ⊗ Bᵒᵖ`.  So if `P` is left orthogonal to the
quasi-isomorphisms, then `P ⊗_B -` preserves quasi-isomorphisms
(`Published5.PDG.isQuasiIso_tensorHom_of_leftOrthogonal`).
-/

noncomputable section

open CategoryTheory MulOpposite TensorProduct

namespace Published5.PDG

open _root_.PDG

universe u

section Actions

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A B : Alg k p δ}

/-- The left action of `A` on `A ⊗ N`. -/
def extendLeft (A : Alg k p δ) (N : Mod B) :
    A.carrier →ₐ[k] Module.End k (A.carrier ⊗[k] N.carrier) :=
  (Module.End.rTensorAlgHom k A.carrier N.carrier).comp (Algebra.lmul k A.carrier)

/-- The right action of `A ⊗ Bᵒᵖ` on `A ⊗ N`: `(c ⊗ n) · (a ⊗ b) = c a ⊗ b n`. -/
def extendRight (A : Alg k p δ) (N : Mod B) :
    (A.carrier ⊗[k] B.carrierᵐᵒᵖ)ᵐᵒᵖ →ₐ[k] Module.End k (A.carrier ⊗[k] N.carrier) :=
  AlgHom.opComm (Algebra.TensorProduct.lift
    (AlgHom.opComm.symm ((Module.End.rTensorAlgHom k A.carrier N.carrier).comp
      (Algebra.lsmul k k A.carrier : A.carrierᵐᵒᵖ →ₐ[k] Module.End k A.carrier)))
    (AlgHom.op ((Module.End.lTensorAlgHom k N.carrier A.carrier).comp
      (Algebra.lsmul k k N.carrier)))
    fun _ _ => unop_injective (TensorProduct.ext' fun _ _ => rfl))

/-- The right action as a linear map. -/
def extendRightLinear (A : Alg k p δ) (N : Mod B) :
    A.carrier ⊗[k] B.carrierᵐᵒᵖ →ₗ[k] Module.End k (A.carrier ⊗[k] N.carrier) :=
  (extendRight A N).toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap

/-- Its values. -/
theorem extendRightLinear_tmul (N : Mod B) (a c : A.carrier) (b : B.carrier) (n : N.carrier) :
    extendRightLinear A N (a ⊗ₜ[k] op b) (c ⊗ₜ[k] n) = (c * a) ⊗ₜ[k] (b • n) :=
  rfl

/-- The two actions commute. -/
theorem extendLeft_comp (N : Mod B) (a : A.carrier) (e : A.carrier ⊗[k] B.carrierᵐᵒᵖ) :
    extendLeft A N a ∘ₗ extendRightLinear A N e = extendRightLinear A N e ∘ₗ extendLeft A N a :=
  LinearMap.congr_fun (TensorProduct.ext'
    (g := LinearMap.mulLeft k (extendLeft A N a) ∘ₗ extendRightLinear A N)
    (h := LinearMap.mulRight k (extendLeft A N a) ∘ₗ extendRightLinear A N)
    fun c b => TensorProduct.ext' fun d n =>
      congrArg (· ⊗ₜ[k] (b.unop • n)) (mul_assoc a d c).symm) e

/-- The differential of `A ⊗ N`. -/
def extendD (A : Alg k p δ) (N : Mod B) : Module.End k (A.carrier ⊗[k] N.carrier) :=
  TensorProduct.map A.d LinearMap.id + TensorProduct.map LinearMap.id N.d

/-- The differential of `A ⊗ Bᵒᵖ`. -/
def extendAlgD (A B : Alg k p δ) : Module.End k (A.carrier ⊗[k] B.carrierᵐᵒᵖ) :=
  TensorProduct.map A.d LinearMap.id +
    TensorProduct.map LinearMap.id ((opLinearEquiv k).conjRingEquiv B.d)

/-- The Leibniz rule of the right action. -/
theorem extendD_comp (N : Mod B) (e : A.carrier ⊗[k] B.carrierᵐᵒᵖ) :
    extendD A N ∘ₗ extendRightLinear A N e =
      extendRightLinear A N (extendAlgD A B e) + extendRightLinear A N e ∘ₗ extendD A N :=
  LinearMap.congr_fun (TensorProduct.ext'
    (g := LinearMap.mulLeft k (extendD A N) ∘ₗ extendRightLinear A N)
    (h := extendRightLinear A N ∘ₗ extendAlgD A B +
      LinearMap.mulRight k (extendD A N) ∘ₗ extendRightLinear A N)
    fun a b => TensorProduct.ext' fun c n => by
      obtain ⟨b, rfl⟩ := op_surjective b
      have h : A.d (c * a) = A.d c * a + c * A.d a := A.isPDGAlgebra.leibniz c a
      have hb : (opLinearEquiv k).conjRingEquiv B.d (op b) = op (B.d b) := rfl
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, Module.End.mul_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        map_add, extendRightLinear_tmul, extendD, extendAlgD, h, hb, N.leibniz, add_tmul, tmul_add]
      abel) e

/-- Degrees add under the right action. -/
theorem extendRightLinear_mem (N : Mod B) {i j : ℤ} {e : A.carrier ⊗[k] B.carrierᵐᵒᵖ}
    {z : A.carrier ⊗[k] N.carrier}
    (he : e ∈ Submodule.tensorGrading A.grading (opposite B).grading i)
    (hz : z ∈ Submodule.tensorGrading A.grading N.grading j) :
    extendRightLinear A N e z ∈ Submodule.tensorGrading A.grading N.grading (i + j) := by
  have h : Submodule.tensorGrading A.grading (opposite B).grading i ≤
      (Submodule.tensorGrading A.grading N.grading (i + j)).comap
        (LinearMap.applyₗ z ∘ₗ extendRightLinear A N) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, t, rfl, a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    have h' : Submodule.tensorGrading A.grading N.grading j ≤
        (Submodule.tensorGrading A.grading N.grading (s + t + j)).comap
          (extendRightLinear A N (a ⊗ₜ[k] op b)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s', t', rfl, c, hc, n, hn, rfl⟩
      rw [add_add_add_comm, add_comm s s']
      exact Submodule.tmul_mem_tensorGrading (A.isPDGAlgebra.graded.mul_mem hc ha)
        (N.smul_mem hb hn)
    exact h' hz
  exact h he

end Actions

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- The left action on `A ⊗ N` is that of the left module. -/
theorem smul_extendLeft (N : Mod B) (a : A.carrier) (z : A.carrier ⊗[k] N.carrier) :
    a • (show (left (Mod.box (Mod.regular A) N)).carrier from z) = extendLeft A N a z :=
  LinearMap.congr_fun (TensorProduct.ext'
    (g := Algebra.lsmul k k (left (Mod.box (Mod.regular A) N)).carrier a) (h := extendLeft A N a)
    fun c n => congrArg (TensorProduct.mk k A.carrier N.carrier (a * (show A.carrier from c)))
      (one_smul B.carrier n)) z

/-- The module `A ⊗ N` as a bimodule over `A` and `A ⊗ Bᵒᵖ`. -/
def extend (A : Alg k p δ) (N : Mod B) : Bimodule A (Alg.tensor A (opposite B)) :=
  ofRightAction (left (Mod.box (Mod.regular A) N)) (extendRight A N)
    (fun a e z => (smul_extendLeft N a _).trans ((LinearMap.congr_fun
      (extendLeft_comp N a e.unop) z).trans
        (congrArg (extendRightLinear A N e.unop) (smul_extendLeft N a z).symm)))
    (fun _ _ _ ⟨_, he, h⟩ _ hz => h ▸ extendRightLinear_mem N he hz)
    fun e => LinearMap.congr_fun (extendD_comp N e.unop)

/-- An element `a ⊗ b` is the product of `a` and `b`. -/
theorem tmul_eq_inl_mul_inr (a : A.carrier) (b : B.carrier) :
    (show (Alg.tensor A B).carrier from a ⊗ₜ[k] b) = inl A B a * inr A B b := by
  change a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B.carrier)) * ((1 : A.carrier) ⊗ₜ[k] b)
  simp

/-- A linear map of modules over `A ⊗ B` that respects the actions of `A` and of `B` is linear over
`A ⊗ B`. -/
theorem map_smul_of_inl_inr {X Y : Mod (Alg.tensor A B)} (g : X.carrier →ₗ[k] Y.carrier)
    (hl : ∀ a x, g (inl A B a • x) = inl A B a • g x)
    (hr : ∀ b x, g (inr A B b • x) = inr A B b • g x) (e : (Alg.tensor A B).carrier)
    (x : X.carrier) : g (e • x) = e • g x := by
  let F : (Alg.tensor A B).carrier →ₗ[k] X.carrier →ₗ[k] X.carrier :=
    (Algebra.lsmul k k X.carrier).toLinearMap
  let G : (Alg.tensor A B).carrier →ₗ[k] Y.carrier →ₗ[k] Y.carrier :=
    (Algebra.lsmul k k Y.carrier).toLinearMap
  refine LinearMap.congr_fun (TensorProduct.ext' (g := g ∘ₗ F.flip x) (h := G.flip (g x))
    fun a b => ?_) e
  change g ((show (Alg.tensor A B).carrier from a ⊗ₜ[k] b) • x) =
    (show (Alg.tensor A B).carrier from a ⊗ₜ[k] b) • g x
  rw [tmul_eq_inl_mul_inr, mul_smul, mul_smul, hl, hr]

/-- The left action on `A ⊗ N`. -/
theorem inl_smul_extend (N : Mod B) (a : A.carrier) (z : A.carrier ⊗[k] N.carrier) :
    inl A (opposite (Alg.tensor A (opposite B))) a • (show (extend A N).carrier from z) =
      extendLeft A N a z :=
  (congrArg (fun g : Module.End k (A.carrier ⊗[k] N.carrier) =>
    a • (show (left (Mod.box (Mod.regular A) N)).carrier from g z))
    (map_one (extendRight A N))).trans (smul_extendLeft N a z)

/-- The right action on `A ⊗ N`. -/
theorem inr_smul_extend (N : Mod B) (e : A.carrier ⊗[k] B.carrierᵐᵒᵖ)
    (z : A.carrier ⊗[k] N.carrier) :
    inr A (opposite (Alg.tensor A (opposite B))) (op e) • (show (extend A N).carrier from z) =
      extendRightLinear A N e z :=
  one_smul A.carrier
    (show (left (Mod.box (Mod.regular A) N)).carrier from extendRightLinear A N e z)

omit [Fact p.Prime] [CharP k p] in
/-- The map `A ⊗ f` commutes with the right action. -/
theorem lTensor_extendRightLinear {N N' : Mod B} (f : N ⟶ N') (e : A.carrier ⊗[k] B.carrierᵐᵒᵖ) :
    (Mod.Hom.base f).lTensor A.carrier ∘ₗ extendRightLinear A N e =
      extendRightLinear A N' e ∘ₗ (Mod.Hom.base f).lTensor A.carrier :=
  LinearMap.congr_fun (TensorProduct.ext'
    (g := LinearMap.llcomp k _ _ _ ((Mod.Hom.base f).lTensor A.carrier) ∘ₗ extendRightLinear A N)
    (h := LinearMap.lcomp k _ ((Mod.Hom.base f).lTensor A.carrier) ∘ₗ extendRightLinear A N')
    fun c b => TensorProduct.ext' fun d n =>
      congrArg ((d * c) ⊗ₜ[k] ·) (f.toLinearMap.map_smul b.unop n)) e

/-- The map `A ⊗ f`. -/
def extendHom (A : Alg k p δ) {N N' : Mod B} (f : N ⟶ N') : extend A N ⟶ extend A N' where
  toLinearMap :=
    let g : (extend A N).carrier →ₗ[k] (extend A N').carrier :=
      (Mod.Hom.base f).lTensor A.carrier
    { toFun := g
      map_add' := g.map_add
      map_smul' := map_smul_of_inl_inr g
        (fun a z => (congrArg g (inl_smul_extend N a z)).trans ((LinearMap.congr_fun
          (TensorProduct.ext' (g := g ∘ₗ extendLeft A N a) (h := extendLeft A N' a ∘ₗ g)
            fun _ _ => rfl) z).trans (inl_smul_extend N' a (g z)).symm))
        fun e z => (congrArg g (inr_smul_extend N e.unop z)).trans ((LinearMap.congr_fun
          (lTensor_extendRightLinear f e.unop) z).trans (inr_smul_extend N' e.unop (g z)).symm) }
  map_mem := ((Mod.boxRight (Mod.regular A)).map f).map_mem
  map_d := ((Mod.boxRight (Mod.regular A)).map f).map_d

/-- The map `A ⊗ f` is a quasi-isomorphism if `f` is. -/
theorem isQuasiIso_extendHom {N N' : Mod B} {f : N ⟶ N'} (hf : IsQuasiIso f) :
    IsQuasiIso (extendHom A f) :=
  Mod.isQuasiIso_boxRight (M := Mod.regular A) hf

variable (P : Bimodule A B) (N : Mod B)

/-- The vector `a ⊗ n` of `A ⊗ N`. -/
def extendMk : A.carrier →ₗ[k] N.carrier →ₗ[k] (extend A N).carrier :=
  TensorProduct.mk k A.carrier N.carrier

/-- The pairing `(a ⊗ n, x) ↦ a x ⊗ n`. -/
def extendPairing : (extend A N).carrier →ₗ[k] P.carrier →ₗ[k] (tensor P N).carrier :=
  TensorProduct.lift ((LinearMap.llcomp k P.carrier P.carrier (tensor P N).carrier ∘ₗ
    (tmul P N).flip).flip ∘ₗ
      ((Algebra.lsmul k k P.carrier).comp (inl A (opposite B))).toLinearMap)

/-- Its values. -/
theorem extendPairing_tmul (a : A.carrier) (n : N.carrier) (x : P.carrier) :
    extendPairing P N (a ⊗ₜ[k] n) x = tmul P N (inl A (opposite B) a • x) n :=
  rfl

/-- The pairing is balanced over `A ⊗ Bᵒᵖ`. -/
theorem extendPairing_balanced (e : A.carrier ⊗[k] B.carrierᵐᵒᵖ) (z : A.carrier ⊗[k] N.carrier)
    (x : P.carrier) : extendPairing P N (extendRightLinear A N e z) x =
      extendPairing P N z ((show (Alg.tensor A (opposite B)).carrier from e) • x) := by
  let K : A.carrier ⊗[k] B.carrierᵐᵒᵖ →ₗ[k] P.carrier →ₗ[k] P.carrier :=
    (Algebra.lsmul k k (A := (Alg.tensor A (opposite B)).carrier) P.carrier).toLinearMap
  let f : A.carrier ⊗[k] N.carrier →ₗ[k] P.carrier →ₗ[k] (tensor P N).carrier := extendPairing P N
  refine LinearMap.congr_fun (LinearMap.congr_fun (TensorProduct.ext'
    (g := LinearMap.llcomp k _ _ _ (f.flip x) ∘ₗ extendRightLinear A N) (h := f.flip ∘ₗ K.flip x)
    fun c b => TensorProduct.ext' fun a n => ?_) e) z
  have h (b : (opposite B).carrier) : inr A (opposite B) b • inl A (opposite B) (a * c) • x =
      inl A (opposite B) a • (inl A (opposite B) c * inr A (opposite B) b) • x := by
    rw [smul_smul, smul_smul, ← inl_mul_inr, map_mul, mul_assoc]
  exact (tmul_smul b.unop (inl A (opposite B) (a * c) • x) n).trans (congrArg (tmul P N · n)
    ((h b).trans (congrArg (fun e => inl A (opposite B) a • e • x)
      (tmul_eq_inl_mul_inr (B := opposite B) c b).symm)))

/-- The morphism `(a ⊗ n) ⊗ x ↦ a x ⊗ n`. -/
def extendTensorHom : tensor (extend A N) P ⟶ tensor P N :=
  tensorDesc (extendPairing P N)
    (fun e z x => (congrArg (extendPairing P N · x) (inr_smul_extend N e z)).trans
      (extendPairing_balanced P N e z x))
    (fun a z x => (congrArg (extendPairing P N · x) (inl_smul_extend N a z)).trans
      (LinearMap.congr_fun (TensorProduct.ext'
        (g := (extendPairing P N).flip x ∘ₗ (extendLeft A N a : Module.End k (extend A N).carrier))
        (h := Algebra.lsmul k k (tensor P N).carrier a ∘ₗ (extendPairing P N).flip x) fun c n =>
          congrArg (tmul P N · n) ((congrArg (· • x) (map_mul (inl A (opposite B)) a c)).trans
            (mul_smul _ _ x))) z))
    (fun i j z hz x hx => by
      have h : Submodule.tensorGrading A.grading N.grading i ≤
          ((tensor P N).grading (i + j)).comap ((extendPairing P N).flip x) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨s, t, rfl, a, ha, n, hn, rfl⟩
        rw [add_right_comm]
        exact tmul_mem (P.smul_mem (inl_mem ha) hx) hn
      exact h hz)
    fun z x => LinearMap.congr_fun (TensorProduct.ext'
      (g := (extendPairing P N).flip x ∘ₗ (extend A N).d + (extendPairing P N).flip (P.d x))
      (h := (tensor P N).d ∘ₗ (extendPairing P N).flip x) fun (a : A.carrier) n => by
        have h : P.d (inl A (opposite B) a • x) =
            inl A (opposite B) (A.d a) • x + inl A (opposite B) a • P.d x :=
          (P.leibniz _ x).trans (congrArg (· • x + _) (d_inl (B := opposite B) a))
        change extendPairing P N (extendMk N (A.d a) n + extendMk N a (N.d n)) x +
            tmul P N (inl A (opposite B) a • P.d x) n =
          tmul P N (P.d (inl A (opposite B) a • x)) n + tmul P N (inl A (opposite B) a • x) (N.d n)
        rw [h, map_add (tmul P N), map_add (extendPairing P N)]
        exact add_right_comm (tmul P N (inl A (opposite B) (A.d a) • x) n)
          (tmul P N (inl A (opposite B) a • x) (N.d n)) _) z

/-- The morphism `x ⊗ n ↦ (1 ⊗ n) ⊗ x`. -/
def extendTensorInv : tensor P N ⟶ tensor (extend A N) P :=
  tensorDesc ((tmul (extend A N) P).comp (extendMk N 1)).flip
    (fun b x n => by
      let e : (Alg.tensor A (opposite B)).carrier := inr A (opposite B) (op b)
      have h : inr A (opposite (Alg.tensor A (opposite B))) (op e) • extendMk N 1 n =
          extendMk N 1 (b • n) :=
        (inr_smul_extend N e _).trans (congrArg (extendMk N · (b • n)) (one_mul 1))
      exact (tmul_smul (X := extend A N) (N := P) e (extendMk N 1 n) x).trans
        (congrArg (tmul (extend A N) P · x) h))
    (fun a x n => by
      let e : (Alg.tensor A (opposite B)).carrier := inl A (opposite B) a
      have h : inr A (opposite (Alg.tensor A (opposite B))) (op e) • extendMk N 1 n =
          inl A (opposite (Alg.tensor A (opposite B))) a • extendMk N 1 n :=
        (inr_smul_extend N e _).trans ((congrArg₂ (extendMk N · ·)
          ((one_mul a).trans (mul_one a).symm) (one_smul B.carrier n)).trans
            (inl_smul_extend N a (extendMk N 1 n)).symm)
      exact (tmul_smul (X := extend A N) (N := P) e (extendMk N 1 n) x).trans
        (congrArg (tmul (extend A N) P · x) h))
    (fun i j x hx n hn => by
      have h : extendMk N 1 n ∈ (extend A N).grading (0 + j) :=
        Submodule.tmul_mem_tensorGrading A.isPDGAlgebra.graded.one_mem hn
      rw [zero_add] at h
      rw [add_comm]
      exact tmul_mem h hx)
    fun x n => by
      have h : (extend A N).d (extendMk N 1 n) = extendMk N 1 (N.d n) := by
        change extendMk N (A.d 1) n + extendMk N 1 (N.d n) = _
        rw [d_one, map_zero, LinearMap.zero_apply, zero_add]
      have h' := d_tmul (X := extend A N) (N := P) (extendMk N 1 n) x
      rw [h] at h'
      exact (add_comm _ _).trans h'.symm

/-- The natural isomorphism `(A ⊗ N) ⊗_E P ≅ P ⊗_B N`. -/
def extendTensorIso : tensor (extend A N) P ≅ tensor P N where
  hom := extendTensorHom P N
  inv := extendTensorInv P N
  hom_inv_id := tensor_hom_ext fun z x => LinearMap.congr_fun (TensorProduct.ext'
    (g := (extendTensorHom P N ≫ extendTensorInv P N).toLinearMap.restrictScalars k ∘ₗ
      (tmul (extend A N) P).flip x) (h := (tmul (extend A N) P).flip x) fun (a : A.carrier) n => by
      let e : (Alg.tensor A (opposite B)).carrier := inl A (opposite B) a
      have h : inr A (opposite (Alg.tensor A (opposite B))) (op e) • extendMk N 1 n =
          extendMk N a n :=
        (inr_smul_extend N e _).trans
          (congrArg₂ (extendMk N · ·) (one_mul a) (one_smul B.carrier n))
      exact (tmul_smul (X := extend A N) (N := P) e (extendMk N 1 n) x).trans
        (congrArg (tmul (extend A N) P · x) h)) z
  inv_hom_id := tensor_hom_ext fun x n =>
    congrArg (tmul P N · n) ((congrArg (· • x) (map_one (inl A (opposite B)))).trans (one_smul _ x))

omit [Fact p.Prime] [CharP k p] in
/-- An isomorphism is a quasi-isomorphism. -/
theorem isQuasiIso_of_iso {M M' : Mod A} (e : M ≅ M') : IsQuasiIso e.hom :=
  ⟨Mod.Hom.base e.inv, e.inv.map_mem, e.inv.map_d,
    IsNullHomotopic.zero.congr fun m =>
      (sub_eq_zero.2 (congrArg (fun f => f.toLinearMap m) e.hom_inv_id)).symm,
    IsNullHomotopic.zero.congr fun m =>
      (sub_eq_zero.2 (congrArg (fun f => f.toLinearMap m) e.inv_hom_id)).symm⟩

variable {P} in
/-- **If a bimodule `P` is left orthogonal to the quasi-isomorphisms, then `P ⊗_B -` preserves
quasi-isomorphisms.** -/
theorem isQuasiIso_tensorHom_of_leftOrthogonal
    (hP : (quasiIso (Alg.tensor A (opposite B))).LeftOrthogonal ((toHomotopy _).obj P))
    {N N' : Mod B} {f : N ⟶ N'} (hf : IsQuasiIso f) : IsQuasiIso (tensorHom (𝟙 P) f) := by
  have h : tensorHom (𝟙 P) f =
      extendTensorInv P N ≫ tensorHom (extendHom A f) (𝟙 P) ≫ extendTensorHom P N' :=
    tensor_hom_ext fun x n => congrArg (tmul P N' · (f.toLinearMap n))
      ((congrArg (· • x) (map_one (inl A (opposite B)))).trans (one_smul _ x)).symm
  rw [h]
  exact IsQuasiIso.comp (isQuasiIso_of_iso (extendTensorIso P N).symm)
    (IsQuasiIso.comp (isQuasiIso_tensorHom (isQuasiIso_extendHom (A := A) hf) hP)
      (isQuasiIso_of_iso (extendTensorIso P N')))

end Published5.PDG
