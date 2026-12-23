/-
The interchange of the two products of extension classes over a bialgebra.
-/
import Canon.Lemmas.Algebra.Homology.ExtClassSquare
import Canon.Lemmas.Algebra.Homology.ExtNaturality
import Canon.Lemmas.RingTheory.ExtAlgebra.TensorLeftMap

/-!
# The interchange law for `extAction`

For a bialgebra `H` over a field the classes `a ⊗ id_M` are graded-central: for `a` in
`Ext^i(k, k)` and `v` in `Ext^j(M, M')` one has `(a ⊗ M) v = (-1) ^ (i * j) v (a ⊗ M')`.  In
particular the cohomology algebra is graded-commutative.

## Main results

* `Bialgebra.mapExactFunctor_comp_extClass`: the interchange with the class of a short exact
  sequence.
* `Bialgebra.extAction_mul_of`: `extAction` is graded-central.
* `Bialgebra.of_mul_of_comm`: the cohomology algebra is graded-commutative.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits
open scoped ModuleCat

namespace Bialgebra

variable {k H : Type u} [Field k] [Ring H] [Bialgebra k H]

section Squares

variable {C : Type*} [Category C] [Abelian C] [Linear k C] [HasExt C]

/-- Two squares of classes anticommuting up to scalars compose to one. -/
theorem comp_square {A B B' D E E' : C} {i : ℕ} {d : Ext A B 1} {b : Ext B D i} {e : Ext D E 1}
    {f : Ext B B' 1} {b' : Ext B' E i} {g : Ext A E' 1} {d' : Ext E' B' 1} {r : k}
    (hb : b.comp e rfl = r • f.comp b' (add_comm 1 i))
    (hd : d.comp f (rfl : 1 + 1 = 2) = -g.comp d' (rfl : 1 + 1 = 2)) :
    (d.comp b (add_comm 1 i)).comp e rfl =
      (-r) • g.comp (d'.comp b' (add_comm 1 i)) (add_comm 1 (i + 1)) := by
  rw [Ext.comp_assoc (a₁ := 1) (a₂ := i) (a₃ := 1) (a₁₂ := i + 1) (a₂₃ := i + 1)
      (a := i + 1 + 1) _ _ _ (add_comm 1 i) rfl (by lia), hb, Ext.comp_smul,
    ← Ext.comp_assoc (a₁ := 1) (a₂ := 1) (a₃ := i) (a₁₂ := 2) (a₂₃ := i + 1)
      (a := i + 1 + 1) _ _ _ rfl (add_comm 1 i) (by lia), hd, Ext.neg_comp,
    Ext.comp_assoc (a₁ := 1) (a₂ := 1) (a₃ := i) (a₁₂ := 2) (a₂₃ := i + 1)
      (a := i + 1 + 1) _ _ _ rfl (add_comm 1 i) (by lia), smul_neg, neg_smul]

/-- An interchange transports along isomorphisms. -/
theorem conj_square {A B A' B' : C} {i : ℕ} (eA : A' ≅ A) (eB : B' ≅ B) {d : Ext A B 1}
    {d' : Ext A' B' 1} {p : Ext A' A' i} {q : Ext B' B' i} {r : k}
    (hd : d'.comp (Ext.mk₀ eB.hom) (add_zero 1) = (Ext.mk₀ eA.hom).comp d (zero_add 1))
    (h : p.comp d' rfl = r • d'.comp q (add_comm 1 i)) :
    ((Ext.mk₀ eA.inv).comp (p.comp (Ext.mk₀ eA.hom) (add_zero i)) (zero_add i)).comp d rfl =
      r • d.comp ((Ext.mk₀ eB.inv).comp (q.comp (Ext.mk₀ eB.hom) (add_zero i)) (zero_add i))
        (add_comm 1 i) := by
  have h₂ : (Ext.mk₀ eA.inv).comp d' (zero_add 1) = d.comp (Ext.mk₀ eB.inv) (add_zero 1) :=
    calc (Ext.mk₀ eA.inv).comp d' (zero_add 1)
        = ((Ext.mk₀ eA.inv).comp (d'.comp (Ext.mk₀ eB.hom) (add_zero 1)) (zero_add 1)).comp
            (Ext.mk₀ eB.inv) (add_zero 1) := by
          rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
            Iso.hom_inv_id, Ext.comp_mk₀_id]
      _ = _ := by rw [hd, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]
  rw [Ext.comp_assoc (a₁ := 0) (a₂ := i) (a₃ := 1) (a₁₂ := i) (a₂₃ := i + 1) (a := i + 1)
      _ _ _ (zero_add i) rfl (by lia),
    Ext.comp_assoc_of_second_deg_zero, ← hd, ← Ext.comp_assoc_of_third_deg_zero, h,
    Ext.smul_comp, Ext.comp_smul, Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc (a₁ := 0) (a₂ := 1) (a₃ := i) (a₁₂ := 1) (a₂₃ := i + 1) (a := i + 1)
      _ _ _ (zero_add 1) (add_comm 1 i) (by lia), h₂, Ext.comp_assoc_of_second_deg_zero]

end Squares

/-- A class tensored with a short exact sequence commutes with its connecting class up to the
sign of the degree. -/
theorem mapExactFunctor_comp_extClass {S : ShortComplex (ModuleCat.{u} H)} (hS : S.ShortExact)
    {i : ℕ} {X Y : ModuleCat.{u} H} (α : Ext X Y i) :
    (α.mapExactFunctor (tensorRightFunctor k S.X₃)).comp
        (shortExact_tensorLeftShortComplex (k := k) Y hS).extClass rfl =
      (-1 : k) ^ i • (shortExact_tensorLeftShortComplex (k := k) X hS).extClass.comp
        (α.mapExactFunctor (tensorRightFunctor k S.X₁)) (add_comm 1 i) := by
  induction i generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 α
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, pow_zero, one_smul]
    exact (ShortComplex.ShortExact.extClass_naturality
      (shortExact_tensorLeftShortComplex (k := k) X hS)
      (shortExact_tensorLeftShortComplex (k := k) Y hS)
      { τ₁ := (tensorRightFunctor k S.X₁).map f
        τ₂ := (tensorRightFunctor k S.X₂).map f
        τ₃ := (tensorRightFunctor k S.X₃).map f
        comm₁₂ := (tensorLeftNatTrans k S.f).naturality f
        comm₂₃ := (tensorLeftNatTrans k S.g).naturality f }).symm
  | succ i ih =>
    obtain ⟨L, P, f, g, w, hT, α', -, rfl⟩ := Ext.exists_extClass_comp α
    have key : ∀ {T : ShortComplex (ModuleCat.{u} H)} (hT : T.ShortExact) (β : Ext T.X₁ Y i),
        ((hT.extClass.comp β (add_comm 1 i)).mapExactFunctor (tensorRightFunctor k S.X₃)).comp
            (shortExact_tensorLeftShortComplex (k := k) Y hS).extClass rfl =
          (-1 : k) ^ (i + 1) •
            (shortExact_tensorLeftShortComplex (k := k) T.X₃ hS).extClass.comp
              ((hT.extClass.comp β (add_comm 1 i)).mapExactFunctor (tensorRightFunctor k S.X₁))
              (add_comm 1 (i + 1)) := by
      intro T hT β
      have hsq : (hT.extClass.mapExactFunctor (tensorRightFunctor k S.X₃)).comp
            (shortExact_tensorLeftShortComplex (k := k) T.X₁ hS).extClass (rfl : 1 + 1 = 2) =
          -(shortExact_tensorLeftShortComplex (k := k) T.X₃ hS).extClass.comp
            (hT.extClass.mapExactFunctor (tensorRightFunctor k S.X₁)) (rfl : 1 + 1 = 2) := by
        rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
        exact ShortComplex.ShortExact.extClass_comp_extClass_eq_neg
          (r₁ := tensorLeftShortComplex k T.X₁ S) (r₂ := tensorLeftShortComplex k T.X₂ S)
          (r₃ := tensorLeftShortComplex k T.X₃ S)
          { τ₁ := (tensorRightFunctor k S.X₁).map T.f
            τ₂ := (tensorRightFunctor k S.X₂).map T.f
            τ₃ := (tensorRightFunctor k S.X₃).map T.f
            comm₁₂ := (tensorLeftNatTrans k S.f).naturality T.f
            comm₂₃ := (tensorLeftNatTrans k S.g).naturality T.f }
          { τ₁ := (tensorRightFunctor k S.X₁).map T.g
            τ₂ := (tensorRightFunctor k S.X₂).map T.g
            τ₃ := (tensorRightFunctor k S.X₃).map T.g
            comm₁₂ := (tensorLeftNatTrans k S.f).naturality T.g
            comm₂₃ := (tensorLeftNatTrans k S.g).naturality T.g }
          (shortExact_tensorLeftShortComplex T.X₁ hS) (shortExact_tensorLeftShortComplex T.X₂ hS)
          (shortExact_tensorLeftShortComplex T.X₃ hS)
          (T.map (tensorRightFunctor k S.X₁)).zero (T.map (tensorRightFunctor k S.X₂)).zero
          (T.map (tensorRightFunctor k S.X₃)).zero
          (hT.map_of_exact (tensorRightFunctor k S.X₁))
          (hT.map_of_exact (tensorRightFunctor k S.X₃))
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, pow_succ, mul_neg, mul_one]
      exact comp_square (ih β) hsq
    exact key hT α'

/-- The component of `extAction` in degree `i`, on classes between two modules: **the classes
`a ⊗ id` are graded-central**. -/
theorem mapToComponent_comp_comm {i : ℕ} (a : Ext (trivialModule k H) (trivialModule k H) i)
    {j : ℕ} {M M' : ModuleCat.{u} H} (v : Ext M M' j) :
    (ExtAlgebra.mapToComponent k (tensorRightFunctor k M) (trivialTensorIso k M) i a).comp v rfl =
      (-1 : k) ^ (i * j) • v.comp
        (ExtAlgebra.mapToComponent k (tensorRightFunctor k M') (trivialTensorIso k M') i a)
        (add_comm j i) := by
  simp only [ExtAlgebra.mapToComponent_apply]
  induction j generalizing M with
  | zero =>
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective M M').2 v
    have hτ := Ext.mapExactFunctor_natTrans (tensorLeftNatTrans k g) a
    have he : (tensorLeftNatTrans k g).app (trivialModule k H) ≫ (trivialTensorIso k M').hom =
        (trivialTensorIso k M).hom ≫ g := tensorLeftMap_comp_trivialTensorIso g
    rw [mul_zero, pow_zero, one_smul, Ext.comp_assoc_of_third_deg_zero,
      Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← he, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc_of_second_deg_zero, hτ, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc]
    congr 2
  | succ j ih =>
    obtain ⟨L, P, f, g, w, hS, v', -, rfl⟩ := Ext.exists_extClass_comp v
    have key : ∀ {S : ShortComplex (ModuleCat.{u} H)} (hS : S.ShortExact) (β : Ext S.X₁ M' j),
        ((Ext.mk₀ (trivialTensorIso k S.X₃).inv).comp
              ((a.mapExactFunctor (tensorRightFunctor k S.X₃)).comp
                (Ext.mk₀ (trivialTensorIso k S.X₃).hom) (add_zero i)) (zero_add i)).comp
            (hS.extClass.comp β (add_comm 1 j)) rfl =
          (-1 : k) ^ (i * (j + 1)) • (hS.extClass.comp β (add_comm 1 j)).comp
            ((Ext.mk₀ (trivialTensorIso k M').inv).comp
              ((a.mapExactFunctor (tensorRightFunctor k M')).comp
                (Ext.mk₀ (trivialTensorIso k M').hom) (add_zero i)) (zero_add i))
            (add_comm (j + 1) i) := by
      intro S hS β
      let hkS := shortExact_tensorLeftShortComplex (k := k) (trivialModule k H) hS
      have h₁ : hkS.extClass.comp (Ext.mk₀ (trivialTensorIso k S.X₁).hom) (add_zero 1) =
          (Ext.mk₀ (trivialTensorIso k S.X₃).hom).comp hS.extClass (zero_add 1) :=
        ShortComplex.ShortExact.extClass_naturality hkS hS
          { τ₁ := (trivialTensorIso k S.X₁).hom
            τ₂ := (trivialTensorIso k S.X₂).hom
            τ₃ := (trivialTensorIso k S.X₃).hom
            comm₁₂ := (tensorLeftMap_comp_trivialTensorIso S.f).symm
            comm₂₃ := (tensorLeftMap_comp_trivialTensorIso S.g).symm }
      have h₃ : ((Ext.mk₀ (trivialTensorIso k S.X₃).inv).comp
              ((a.mapExactFunctor (tensorRightFunctor k S.X₃)).comp
                (Ext.mk₀ (trivialTensorIso k S.X₃).hom) (add_zero i)) (zero_add i)).comp
            hS.extClass rfl =
          (-1 : k) ^ i • hS.extClass.comp
            ((Ext.mk₀ (trivialTensorIso k S.X₁).inv).comp
              ((a.mapExactFunctor (tensorRightFunctor k S.X₁)).comp
                (Ext.mk₀ (trivialTensorIso k S.X₁).hom) (add_zero i)) (zero_add i))
            (add_comm 1 i) :=
        conj_square _ _ h₁ (mapExactFunctor_comp_extClass hS a)
      rw [← Ext.comp_assoc (a₁ := i) (a₂ := 1) (a₃ := j) (a₁₂ := i + 1) (a₂₃ := j + 1)
          (a := i + (j + 1)) _ _ _ rfl (add_comm 1 j) (by lia), h₃, Ext.smul_comp,
        Ext.comp_assoc (a₁ := 1) (a₂ := i) (a₃ := j) (a₁₂ := i + 1) (a₂₃ := i + j)
          (a := i + (j + 1)) _ _ _ (add_comm 1 i) rfl (by lia), ih β, Ext.comp_smul, smul_smul,
        ← pow_add, ← Ext.comp_assoc (a₁ := 1) (a₂ := j) (a₃ := i) (a₁₂ := j + 1)
          (a₂₃ := i + j) (a := i + (j + 1)) _ _ _ (add_comm 1 j) (add_comm j i) (by lia),
        Nat.mul_succ, add_comm i (i * j)]
    exact key hS v'

/-- Two names of the degree of a composite give the same element of the Yoneda algebra. -/
theorem of_comp_congr {X Z : ModuleCat.{u} H} {p q n n' : ℕ} (f : Ext X Z p) (g : Ext Z X q)
    (h : p + q = n) (h' : p + q = n') :
    ExtAlgebra.of n (f.comp g h) = ExtAlgebra.of n' (f.comp g h') := by
  subst h
  subst h'
  rfl

/-- The inclusion of a degree commutes with the scalars. -/
theorem of_smul {X : ModuleCat.{u} H} (n : ℕ) (r : k) (f : Ext X X n) :
    ExtAlgebra.of n (r • f) = r • ExtAlgebra.of n f :=
  DirectSum.of_smul k n r f

/-- **The image of the cohomology algebra in `Ext^•(M, M)` is graded-central.** -/
theorem extAction_mul_of (M : ModuleCat.{u} H) {i j : ℕ}
    (a : Ext (trivialModule k H) (trivialModule k H) i) (v : Ext M M j) :
    extAction M (ExtAlgebra.of i a) * ExtAlgebra.of j v =
      (-1 : k) ^ (i * j) • (ExtAlgebra.of j v * extAction M (ExtAlgebra.of i a)) := by
  rw [show extAction M (ExtAlgebra.of i a) = _ from ExtAlgebra.mapTo_of _ _ _ _ _,
    ← ExtAlgebra.mapToComponent_apply k, ExtAlgebra.of_mul_of, ExtAlgebra.of_mul_of,
    of_comp_congr _ _ (add_comm i j) rfl, mapToComponent_comp_comm, of_smul, smul_smul,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- `extAction` of the trivial module is the identity. -/
theorem mapToComponent_trivialModule {i : ℕ}
    (a : Ext (trivialModule k H) (trivialModule k H) i) :
    ExtAlgebra.mapToComponent k (tensorRightFunctor k (trivialModule k H))
      (trivialTensorIso k (trivialModule k H)) i a = a := by
  have h := Ext.mapExactFunctor_natTrans (tensorTrivialNatTrans k H) a
  rw [tensorTrivialNatTrans_app_trivialModule, Ext.mapExactFunctor_id] at h
  rw [ExtAlgebra.mapToComponent_apply, h, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id,
    Ext.mk₀_id_comp]

/-- **The cohomology algebra of a bialgebra is graded-commutative.** -/
theorem of_mul_of_comm {i j : ℕ} (a : Ext (trivialModule k H) (trivialModule k H) i)
    (b : Ext (trivialModule k H) (trivialModule k H) j) :
    ExtAlgebra.of i a * ExtAlgebra.of j b =
      (-1 : k) ^ (i * j) • (ExtAlgebra.of j b * ExtAlgebra.of i a) := by
  have h := extAction_mul_of (trivialModule k H) a b
  rwa [show extAction (trivialModule k H) (ExtAlgebra.of i a) = ExtAlgebra.of i a from
    (ExtAlgebra.mapTo_of _ _ _ _ _).trans (congrArg _ (mapToComponent_trivialModule a))] at h

end Bialgebra
