import Canon.Other.Proofs.Algebra.MoritaBicategory.Context

/-!
# Contexts over opposite algebras and conjugate contexts

A bimodule can be read over the opposite algebras, and a bimodule between an algebra and its
opposite has a conjugate, with the two actions flipped; both constructions extend to Morita
contexts.
-/

open CategoryTheory Bicategory MulOpposite

universe u

namespace Canon.Alg2

variable {k : Type u} [CommRing k] {A B : Alg2 k}

/-- A bimodule read over the opposite algebras: the same module, the two actions exchanged. -/
noncomputable def opBimodule (M : A ⟶ B) : opp B ⟶ opp A :=
  ofActions k (opp B) (opp A) (space M) ((ract M).flip.comp (opLin A).symm.toLinearMap)
    ((lact M).flip.compl₂ (opLin B).symm.toLinearMap)
    (fun x => ract_one M x) (fun a a' x => ract_mul M x a'.unop a.unop)
    (fun x => lact_one M x) (fun x b b' => lact_mul M b'.unop b.unop x)
    (fun a x b => (ract_lact M b.unop x a.unop).symm)

/-- The conjugate of a bimodule from an algebra to its opposite: both actions flipped, giving
again a bimodule from the algebra to its opposite. -/
noncomputable def conjBimodule (M : A ⟶ opp A) : A ⟶ opp A :=
  ofActions k A (opp A) (space M) ((ract M).flip.comp (opLin A).symm.toLinearMap)
    ((lact M).flip.compl₂ (opLin A).toLinearMap)
    (fun x => ract_one M x) (fun a a' x => ract_mul M x a'.unop a.unop)
    (fun x => lact_one M x) (fun x a a' => lact_mul M (op a') (op a) x)
    (fun a' x a => (ract_lact M (op a) x a'.unop).symm)

/-- The conjugate of a bimodule from the opposite of an algebra to the algebra. -/
noncomputable def conjBimoduleInv (N : opp A ⟶ A) : opp A ⟶ A :=
  ofActions k (opp A) A (space N) ((ract N).flip.comp (opLin A).toLinearMap)
    ((lact N).flip.compl₂ (opLin A).symm.toLinearMap)
    (fun x => ract_one N x) (fun a a' x => ract_mul N x (op a') (op a))
    (fun x => lact_one N x) (fun x a a' => lact_mul N a'.unop a.unop x)
    (fun a x a' => (ract_lact N a'.unop x (op a)).symm)

section Op

variable {C : Alg2 k}

/-- An element of a bimodule as an element of the bimodule over the opposite algebras. -/
noncomputable def opElt (M : A ⟶ B) : space M ≃ₗ[k] space (opBimodule M) :=
  LinearEquiv.refl k (space M)

/-- The left action of a bimodule over the opposite algebras. -/
@[simp] lemma lact_opElt (M : A ⟶ B) (a : opp A) (x : space M) :
    lact (opBimodule M) a (opElt M x) = opElt M (ract M x ((opLin A).symm a)) := rfl

/-- The right action of a bimodule over the opposite algebras. -/
@[simp] lemma ract_opElt (M : A ⟶ B) (x : space M) (b : opp B) :
    ract (opBimodule M) (opElt M x) b = opElt M (lact M ((opLin B).symm b) x) := rfl

/-- A map of bimodules is a map of the bimodules over the opposite algebras. -/
noncomputable def opMap {M N : A ⟶ B} (φ : M ⟶ N) : opBimodule M ⟶ opBimodule N :=
  homMk ((opElt N).toLinearMap.comp ((app φ).comp (opElt M).symm.toLinearMap))
    (fun a x => by obtain ⟨x, rfl⟩ := (opElt M).surjective x; simp [app_ract])
    (fun x b => by obtain ⟨x, rfl⟩ := (opElt M).surjective x; simp [app_lact])

/-- A map over the opposite algebras has the same values. -/
@[simp] lemma app_opMap {M N : A ⟶ B} (φ : M ⟶ N) (x : space M) :
    app (opMap φ) (opElt M x) = opElt N (app φ x) := by simp [opMap]

/-- An isomorphism of bimodules is one of the bimodules over the opposite algebras. -/
@[simps]
noncomputable def opIso {M N : A ⟶ B} (φ : M ≅ N) : opBimodule M ≅ opBimodule N where
  hom := opMap φ.hom
  inv := opMap φ.inv
  hom_inv_id := hom₂_ext fun x => by
    obtain ⟨x, rfl⟩ := (opElt M).surjective x
    simp [app_comp, app_id, app_inv_app_hom]
  inv_hom_id := hom₂_ext fun x => by
    obtain ⟨x, rfl⟩ := (opElt N).surjective x
    simp [app_comp, app_id, app_hom_app_inv]

/-- An identity bimodule over the opposite algebras is an identity bimodule. -/
noncomputable def opId (A : Alg2 k) : opBimodule (𝟙 A) ≅ 𝟙 (opp A) :=
  isoMk (M := opBimodule (𝟙 A)) (N := 𝟙 (opp A))
    ((opElt (𝟙 A)).symm ≪≫ₗ opLin A)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Exchanging the factors, from a composite over the opposite algebras. -/
noncomputable def opCompHom (f : A ⟶ B) (g : B ⟶ C) :
    space (opBimodule g ≫ opBimodule f) →ₗ[k] space (f ≫ g) :=
  cdesc (((cmk f g).compl₁₂ (opElt g).symm.toLinearMap (opElt f).symm.toLinearMap).flip)
    fun m b n => by
      obtain ⟨m, rfl⟩ := (opElt f).surjective m
      obtain ⟨n, rfl⟩ := (opElt g).surjective n
      simp [cmk_ract]

/-- Exchanging the factors, to a composite over the opposite algebras. -/
noncomputable def opCompInv (f : A ⟶ B) (g : B ⟶ C) :
    space (f ≫ g) →ₗ[k] space (opBimodule g ≫ opBimodule f) :=
  cdesc (((cmk (opBimodule g) (opBimodule f)).compl₁₂ (opElt f).toLinearMap
    (opElt g).toLinearMap).flip) fun n b m => by
      simpa using (cmk_ract (opBimodule g) (opBimodule f) (opElt f m) (opLin B b) (opElt g n)).symm

/-- Exchanging the factors on a pure tensor. -/
@[simp] lemma opCompHom_cmk (f : A ⟶ B) (g : B ⟶ C) (m : space f) (n : space g) :
    opCompHom f g (cmk (opBimodule g) (opBimodule f) (opElt f m) (opElt g n)) = cmk f g n m := by
  simp [opCompHom]

/-- Exchanging the factors back on a pure tensor. -/
@[simp] lemma opCompInv_cmk (f : A ⟶ B) (g : B ⟶ C) (m : space f) (n : space g) :
    opCompInv f g (cmk f g n m) = cmk (opBimodule g) (opBimodule f) (opElt f m) (opElt g n) := by
  simp [opCompInv]

/-- A composite over the opposite algebras is the composite in the other order. -/
noncomputable def opComp (f : A ⟶ B) (g : B ⟶ C) :
    opBimodule g ≫ opBimodule f ≅ opBimodule (f ≫ g) :=
  isoMk
    (LinearEquiv.ofLinearMap (opCompHom f g) (opCompInv f g)
      (cmk_ext f g fun n m => by simp)
      (cmk_ext (opBimodule g) (opBimodule f) fun m n => by
        obtain ⟨m, rfl⟩ := (opElt f).surjective m
        obtain ⟨n, rfl⟩ := (opElt g).surjective n
        simp) ≪≫ₗ opElt (f ≫ g))
    (fun a x => by
      induction x using cmk_induction with
      | zero => simp
      | tmul m n =>
        obtain ⟨m, rfl⟩ := (opElt f).surjective m
        obtain ⟨n, rfl⟩ := (opElt g).surjective n
        simp
      | add x y hx hy => simp only [map_add, hx, hy])
    (fun x c => by
      induction x using cmk_induction with
      | zero => simp
      | tmul m n =>
        obtain ⟨m, rfl⟩ := (opElt f).surjective m
        obtain ⟨n, rfl⟩ := (opElt g).surjective n
        simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy])

/-- `opComp` exchanges the factors of a pure tensor. -/
@[simp] lemma app_opComp_hom_cmk (f : A ⟶ B) (g : B ⟶ C) (m : space f) (n : space g) :
    app (opComp f g).hom (cmk (opBimodule g) (opBimodule f) (opElt f m) (opElt g n)) =
      opElt (f ≫ g) (cmk f g n m) := by
  simp [opComp, isoMk]

/-- The inverse of `opComp` exchanges the factors of a pure tensor. -/
@[simp] lemma app_opComp_inv_cmk (f : A ⟶ B) (g : B ⟶ C) (m : space f) (n : space g) :
    app (opComp f g).inv (opElt (f ≫ g) (cmk f g n m)) =
      cmk (opBimodule g) (opBimodule f) (opElt f m) (opElt g n) := by
  rw [← app_opComp_hom_cmk, app_inv_app_hom]

/-- A Morita context read over the opposite algebras, with the same bimodules.

-/
noncomputable def opContext (e : A ≌ B) : opp B ≌ opp A :=
  mkContext (opBimodule e.hom) (opBimodule e.inv)
    ((opId B).symm ≪≫ opIso e.counit.symm ≪≫ (opComp e.inv e.hom).symm)
    (opComp e.hom e.inv ≪≫ opIso e.unit.symm ≪≫ opId A)
    fun m n m' => by
      obtain ⟨m, rfl⟩ := (opElt e.hom).surjective m
      obtain ⟨n, rfl⟩ := (opElt e.inv).surjective n
      obtain ⟨m', rfl⟩ := (opElt e.hom).surjective m'
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, opIso_hom, opIso_inv, Iso.symm_hom,
        app_comp, app_opComp_hom_cmk, app_opMap]
      exact (congrArg (opElt e.hom) (pairing_assoc e m' n m)).symm

/-- The counit pairing of a context over the opposite algebras. -/
lemma counitPairing_opContext (e : A ≌ B) (m : space e.hom) (n : space e.inv) :
    counitPairing (opContext e) (opElt e.hom m) (opElt e.inv n) = opLin A (unitPairing e n m) := by
  refine Eq.trans (congrArg (fun z => app (opId A).hom (app (opMap e.unit.inv) z))
    (app_opComp_hom_cmk e.hom e.inv m n)) ?_
  rw [app_opMap]
  rfl

/-- The unit pairing of a context over the opposite algebras. -/
lemma unitPairing_opContext (e : A ≌ B) (n : space e.inv) (m : space e.hom) :
    unitPairing (opContext e) (opElt e.inv n) (opElt e.hom m) = opLin B (counitPairing e m n) := by
  refine Eq.trans (congrArg (fun z => app (opId B).hom (app (opMap e.counit.hom) z))
    (app_opComp_hom_cmk e.inv e.hom n m)) ?_
  rw [app_opMap]
  rfl

end Op

section Conj

/-- An element of a bimodule as an element of its conjugate. -/
noncomputable def conjElt (M : A ⟶ opp A) : space M ≃ₗ[k] space (conjBimodule M) :=
  LinearEquiv.refl k (space M)

/-- An element of a bimodule in the other direction as an element of its conjugate. -/
noncomputable def conjEltInv (N : opp A ⟶ A) : space N ≃ₗ[k] space (conjBimoduleInv N) :=
  LinearEquiv.refl k (space N)

/-- The left action of a conjugate bimodule. -/
@[simp] lemma lact_conjElt (M : A ⟶ opp A) (a : opp A) (x : space M) :
    lact (conjBimodule M) a (conjElt M x) =
      conjElt M (ract M x ((opLin A).symm a)) := rfl

/-- The right action of a conjugate bimodule. -/
@[simp] lemma ract_conjElt (M : A ⟶ opp A) (x : space M) (a : A) :
    ract (conjBimodule M) (conjElt M x) a = conjElt M (lact M (opLin A a) x) := rfl

/-- The left action of a conjugate bimodule in the other direction. -/
@[simp] lemma lact_conjEltInv (N : opp A ⟶ A) (a : A) (x : space N) :
    lact (conjBimoduleInv N) a (conjEltInv N x) =
      conjEltInv N (ract N x (opLin A a)) := rfl

/-- The right action of a conjugate bimodule in the other direction. -/
@[simp] lemma ract_conjEltInv (N : opp A ⟶ A) (x : space N) (a : opp A) :
    ract (conjBimoduleInv N) (conjEltInv N x) a = conjEltInv N (lact N ((opLin A).symm a) x) := rfl

variable (M : A ⟶ opp A) (N : opp A ⟶ A)

/-- Exchanging the factors, from a composite of conjugates. -/
noncomputable def conjSwapHom :
    space (conjBimodule M ≫ conjBimoduleInv N) →ₗ[k] space (N ≫ M) :=
  cdesc (((cmk N M).compl₁₂ (conjElt M).symm.toLinearMap (conjEltInv N).symm.toLinearMap).flip)
    fun n a m => by
      obtain ⟨n, rfl⟩ := (conjEltInv N).surjective n
      obtain ⟨m, rfl⟩ := (conjElt M).surjective m
      simp [cmk_ract]

/-- Exchanging the factors, from the other composite of conjugates. -/
noncomputable def conjSwapInvHom :
    space (conjBimoduleInv N ≫ conjBimodule M) →ₗ[k] space (M ≫ N) :=
  cdesc (((cmk M N).compl₁₂ (conjEltInv N).symm.toLinearMap (conjElt M).symm.toLinearMap).flip)
    fun m a n => by
      obtain ⟨n, rfl⟩ := (conjEltInv N).surjective n
      obtain ⟨m, rfl⟩ := (conjElt M).surjective m
      simp [cmk_ract]

/-- `conjSwapHom` on a pure tensor. -/
@[simp] lemma conjSwapHom_cmk (n : space N) (m : space M) :
    conjSwapHom M N (cmk (conjBimodule M) (conjBimoduleInv N) (conjEltInv N n) (conjElt M m)) =
      cmk N M m n := by
  simp [conjSwapHom]

/-- `conjSwapInvHom` on a pure tensor. -/
@[simp] lemma conjSwapInvHom_cmk (m : space M) (n : space N) :
    conjSwapInvHom M N (cmk (conjBimoduleInv N) (conjBimodule M) (conjElt M m) (conjEltInv N n)) =
      cmk M N n m := by
  simp [conjSwapInvHom]

/-- Exchanging the factors identifies one composite of conjugates with the opposite composite of
the bimodules. -/
noncomputable def conjSwap : space (conjBimodule M ≫ conjBimoduleInv N) ≃ₗ[k] space (N ≫ M) :=
  LinearEquiv.ofLinearMap (conjSwapHom M N)
    (cdesc (((cmk (conjBimodule M) (conjBimoduleInv N)).compl₁₂ (conjEltInv N).toLinearMap
      (conjElt M).toLinearMap).flip) fun m a n => by
        simpa using
          (cmk_ract (conjBimodule M) (conjBimoduleInv N) (conjEltInv N n) (opLin A a)
              (conjElt M m)).symm)
    (cmk_ext N M fun m n => by simp)
    (cmk_ext (conjBimodule M) (conjBimoduleInv N) fun n m => by
      obtain ⟨n, rfl⟩ := (conjEltInv N).surjective n
      obtain ⟨m, rfl⟩ := (conjElt M).surjective m
      simp)

/-- Exchanging the factors identifies the other composite of conjugates with the opposite composite
of the bimodules. -/
noncomputable def conjSwapInv : space (conjBimoduleInv N ≫ conjBimodule M) ≃ₗ[k] space (M ≫ N) :=
  LinearEquiv.ofLinearMap (conjSwapInvHom M N)
    (cdesc (((cmk (conjBimoduleInv N) (conjBimodule M)).compl₁₂ (conjElt M).toLinearMap
      (conjEltInv N).toLinearMap).flip) fun n a m => by
        simpa using
          (cmk_ract (conjBimoduleInv N) (conjBimodule M) (conjElt M m) ((opLin A).symm a)
              (conjEltInv N n)).symm)
    (cmk_ext M N fun n m => by simp)
    (cmk_ext (conjBimoduleInv N) (conjBimodule M) fun m n => by
      obtain ⟨n, rfl⟩ := (conjEltInv N).surjective n
      obtain ⟨m, rfl⟩ := (conjElt M).surjective m
      simp)

/-- The linear equivalence underlying an isomorphism of bimodules. -/
noncomputable def appEquiv {P Q : A ⟶ B} (η : P ≅ Q) : space P ≃ₗ[k] space Q :=
  LinearEquiv.ofLinearMap (app η.hom) (app η.inv) (LinearMap.ext (app_hom_app_inv η))
    (LinearMap.ext (app_inv_app_hom η))

variable (s : A ≌ opp A)

/-- The exchanged pairing of conjugate bimodules into the algebra. -/
noncomputable def conjUnitEquiv :
    space (conjBimodule s.hom ≫ conjBimoduleInv s.inv) ≃ₗ[k] A :=
  conjSwap s.hom s.inv ≪≫ₗ appEquiv s.counit ≪≫ₗ (opLin A).symm

/-- The exchanged pairing of conjugate bimodules into the opposite algebra. -/
noncomputable def conjCounitEquiv :
    space (conjBimoduleInv s.inv ≫ conjBimodule s.hom) ≃ₗ[k] opp A :=
  conjSwapInv s.hom s.inv ≪≫ₗ appEquiv s.unit.symm ≪≫ₗ opLin A

/-- `conjUnitEquiv` on a pure tensor. -/
@[simp] lemma conjUnitEquiv_cmk (n : space s.inv) (m : space s.hom) :
    conjUnitEquiv s (cmk (conjBimodule s.hom) (conjBimoduleInv s.inv) (conjEltInv s.inv n)
      (conjElt s.hom m)) = (opLin A).symm (counitPairing s m n) :=
  congrArg (fun z => (opLin A).symm (app s.counit.hom z)) (conjSwapHom_cmk s.hom s.inv n m)

/-- `conjCounitEquiv` on a pure tensor. -/
@[simp] lemma conjCounitEquiv_cmk (m : space s.hom) (n : space s.inv) :
    conjCounitEquiv s (cmk (conjBimoduleInv s.inv) (conjBimodule s.hom) (conjElt s.hom m)
      (conjEltInv s.inv n)) = opLin A (unitPairing s n m) :=
  congrArg (fun z => opLin A (app s.unit.inv z)) (conjSwapInvHom_cmk s.hom s.inv m n)

/-- The exchanged pairing into the algebra commutes with the left actions. -/
lemma conjUnitEquiv_lact (a : A) (x : space (conjBimodule s.hom ≫ conjBimoduleInv s.inv)) :
    conjUnitEquiv s (lact (conjBimodule s.hom ≫ conjBimoduleInv s.inv) a x) =
      a * conjUnitEquiv s x := by
  induction x using cmk_induction with
  | zero => simp
  | tmul n m =>
    obtain ⟨n, rfl⟩ := (conjEltInv s.inv).surjective n
    obtain ⟨m, rfl⟩ := (conjElt s.hom).surjective m
    simp [counitPairing_ract, opLin_symm_mul]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- The exchanged pairing into the algebra commutes with the right actions. -/
lemma conjUnitEquiv_ract (x : space (conjBimodule s.hom ≫ conjBimoduleInv s.inv)) (a : A) :
    conjUnitEquiv s (ract (conjBimodule s.hom ≫ conjBimoduleInv s.inv) x a) =
      conjUnitEquiv s x * a := by
  induction x using cmk_induction with
  | zero => simp
  | tmul n m =>
    obtain ⟨n, rfl⟩ := (conjEltInv s.inv).surjective n
    obtain ⟨m, rfl⟩ := (conjElt s.hom).surjective m
    simp [counitPairing_lact, opLin_symm_mul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_mul, hx, hy]

/-- The exchanged pairing into the opposite algebra commutes with the left actions. -/
lemma conjCounitEquiv_lact (a : opp A)
    (x : space (conjBimoduleInv s.inv ≫ conjBimodule s.hom)) :
    conjCounitEquiv s (lact (conjBimoduleInv s.inv ≫ conjBimodule s.hom) a x) =
      a * conjCounitEquiv s x := by
  induction x using cmk_induction with
  | zero => simp
  | tmul m n =>
    obtain ⟨n, rfl⟩ := (conjEltInv s.inv).surjective n
    obtain ⟨m, rfl⟩ := (conjElt s.hom).surjective m
    simp [unitPairing_ract, opLin_mul]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- The exchanged pairing into the opposite algebra commutes with the right actions. -/
lemma conjCounitEquiv_ract (x : space (conjBimoduleInv s.inv ≫ conjBimodule s.hom))
    (a : opp A) : conjCounitEquiv s (ract (conjBimoduleInv s.inv ≫ conjBimodule s.hom) x a) =
      conjCounitEquiv s x * a := by
  induction x using cmk_induction with
  | zero => simp
  | tmul m n =>
    obtain ⟨n, rfl⟩ := (conjEltInv s.inv).surjective n
    obtain ⟨m, rfl⟩ := (conjElt s.hom).surjective m
    simp [unitPairing_lact, opLin_mul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_mul, hx, hy]

/-- The conjugate of a Morita context between an algebra and its opposite: the conjugate
bimodules, with the pairings exchanged.

-/
noncomputable def conjContext : A ≌ opp A :=
  mkContext (conjBimodule s.hom) (conjBimoduleInv s.inv)
    (isoMk (N := 𝟙 A) (conjUnitEquiv s) (conjUnitEquiv_lact s) (conjUnitEquiv_ract s)).symm
    (isoMk (N := 𝟙 (opp A)) (conjCounitEquiv s) (conjCounitEquiv_lact s)
      (conjCounitEquiv_ract s))
    fun m n m' => by
      obtain ⟨m, rfl⟩ := (conjElt s.hom).surjective m
      obtain ⟨n, rfl⟩ := (conjEltInv s.inv).surjective n
      obtain ⟨m', rfl⟩ := (conjElt s.hom).surjective m'
      refine (congrArg (fun z => lact (conjBimodule s.hom) z (conjElt s.hom m'))
        (conjCounitEquiv_cmk s m n)).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => ract (conjBimodule s.hom) (conjElt s.hom m) z)
        (conjUnitEquiv_cmk s n m').symm)
      exact (congrArg (conjElt s.hom) (pairing_assoc s m' n m)).symm

/-- The counit pairing of a conjugate context. -/
lemma counitPairing_conjContext (m : space s.hom) (n : space s.inv) :
    counitPairing (conjContext s) (conjElt s.hom m) (conjEltInv s.inv n) =
      opLin A (unitPairing s n m) :=
  conjCounitEquiv_cmk s m n

/-- The unit pairing of a conjugate context. -/
lemma unitPairing_conjContext (n : space s.inv) (m : space s.hom) :
    unitPairing (conjContext s) (conjEltInv s.inv n) (conjElt s.hom m) =
      (opLin A).symm (counitPairing s m n) :=
  conjUnitEquiv_cmk s n m

/-- The middle factor read in the conjugate context. -/
noncomputable def toConj : space s.hom ≃ₗ[k] space (conjContext s).hom := conjElt s.hom

/-- The middle factor of the inverse read in the conjugate context. -/
noncomputable def toConjInv : space s.inv ≃ₗ[k] space (conjContext s).inv := conjEltInv s.inv

/-- The left action on the middle factor of a conjugate. -/
lemma lact_toConj (a : opp A) (m : space s.hom) :
    lact (conjContext s).hom a (toConj s m) = toConj s (ract s.hom m ((opLin A).symm a)) := rfl

/-- The right action on the middle factor of a conjugate. -/
lemma ract_toConj (m : space s.hom) (a : A) :
    ract (conjContext s).hom (toConj s m) a = toConj s (lact s.hom (opLin A a) m) := rfl

/-- The left action on the middle factor of a conjugate inverse. -/
lemma lact_toConjInv (a : A) (n : space s.inv) :
    lact (conjContext s).inv a (toConjInv s n) = toConjInv s (ract s.inv n (opLin A a)) := rfl

/-- The right action on the middle factor of a conjugate inverse. -/
lemma ract_toConjInv (n : space s.inv) (a : opp A) :
    ract (conjContext s).inv (toConjInv s n) a = toConjInv s (lact s.inv ((opLin A).symm a) n) :=
  rfl

/-- The counit pairing of a conjugate in terms of its middle factors. -/
lemma counitPairing_toConj (m : space s.hom) (n : space s.inv) :
    counitPairing (conjContext s) (toConj s m) (toConjInv s n) = opLin A (unitPairing s n m) :=
  counitPairing_conjContext s m n

end Conj

end Canon.Alg2
