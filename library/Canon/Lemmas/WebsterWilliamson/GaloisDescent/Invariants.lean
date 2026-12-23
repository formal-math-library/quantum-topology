import Canon.Lemmas.WebsterWilliamson.GaloisDescent.ExtensionOfScalars
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Sections that the Frobenius automorphism fixes

Let `W` be a presheaf on the charts of a quotient stack over a finite field `k`. The sections over
the extension of scalars of a scheme `q` over `k` that the Frobenius automorphism fixes form a
presheaf on the schemes over `k`. They have a restriction to every chart over `q`.

## Main definitions

* `WebsterWilliamson.QuotientStack.invariants W m q`: the fixed sections.
* `WebsterWilliamson.QuotientStack.invariants.pull`: their restrictions.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

open LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

namespace LisseEtale

variable (F) (m : ℕ) (q : LisseEtale S k)

theorem level_extend_le : (q.extend F m).level ≤ m := le_rfl

/-- A power of the Frobenius automorphism on the extension of scalars of a scheme over `k`. -/
def extendFrobenius (i : ℤ) : q.extend F m ⟶ q.extend F m :=
  extendHom (extendProj m q) i (level_extend_le F m q)

@[simp]
theorem power_extendFrobenius (i : ℤ) : (extendFrobenius F m q i).power = i := rfl

@[reassoc (attr := simp)]
theorem extendFrobenius_comp_proj (i : ℤ) :
    (Chart.toAffine S F).map (extendFrobenius F m q i) ≫ extendProj m q = extendProj m q :=
  extendHom_comp_proj ..

theorem extendFrobenius_zero : extendFrobenius F m q 0 = 𝟙 _ :=
  extend_hom_ext rfl (by simp)

theorem extendFrobenius_add (i j : ℤ) :
    extendFrobenius F m q (i + j) = extendFrobenius F m q i ≫ extendFrobenius F m q j :=
  extend_hom_ext (by rw [Chart.power_comp]; rfl) (by simp)

variable {q} {r t : LisseEtale S k} (e : q ⟶ r)

/-- The map of the extensions of scalars for a map of schemes over `k`. -/
def extendMap : q.extend F m ⟶ r.extend F m :=
  extendHom (extendProj m q ≫ (toAffine S k).map e) 0 (level_extend_le F m q)

@[simp]
theorem power_extendMap : (extendMap F m e).power = 0 := rfl

@[reassoc (attr := simp)]
theorem extendMap_comp_proj : (Chart.toAffine S F).map (extendMap F m e) ≫ extendProj m r =
    extendProj m q ≫ (toAffine S k).map e :=
  extendHom_comp_proj ..

theorem extendMap_comp (e' : r ⟶ t) :
    extendMap F m (e ≫ e') = extendMap F m e ≫ extendMap F m e' :=
  extend_hom_ext (by rw [Chart.power_comp]; rfl) (by simp)

theorem extendFrobenius_comp_extendMap (i : ℤ) :
    extendFrobenius F m q i ≫ extendMap F m e = extendMap F m e ≫ extendFrobenius F m r i :=
  extend_hom_ext (by simp [Chart.power_comp]) (by simp)

end LisseEtale

variable {R : Type} [CommRing R] (W : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R)

variable {W} in
/-- If a power of the Frobenius automorphism fixes a section, then so do its powers. -/
theorem map_extendFrobenius_mul {m : ℕ} {q : LisseEtale S k} {s : W.obj (op (q.extend F m))} {n : ℤ}
    (h : W.map (extendFrobenius F m q n).op s = s) (i : ℤ) :
    W.map (extendFrobenius F m q (i * n)).op s = s := by
  have key (i : ℤ) : W.map (extendFrobenius F m q ((i + 1) * n)).op s =
      W.map (extendFrobenius F m q (i * n)).op s := by
    rw [add_mul, one_mul, extendFrobenius_add, op_comp, W.map_comp, ModuleCat.comp_apply, h]
  induction i with
  | zero => rw [zero_mul, extendFrobenius_zero, op_id, W.map_id, ModuleCat.id_apply]
  | succ i ih => rw [key, ih]
  | pred i ih => rw [← key, sub_add_cancel, ih]

/-- The sections over the extension of scalars of a scheme over `k` that the Frobenius automorphism
fixes. -/
def invariants (m : ℕ) (q : LisseEtale S k) : Submodule R (W.obj (op (q.extend F m))) where
  carrier := {s | ∀ i : ℤ, W.map (extendFrobenius F m q i).op s = s}
  add_mem' hs ht i := by rw [map_add, hs i, ht i]
  zero_mem' i := map_zero _
  smul_mem' c s hs i := by rw [map_smul, hs i]

namespace invariants

variable {W} {m n : ℕ} {q r : LisseEtale S k} {P Q : Chart S F}

theorem mem_iff {s : W.obj (op (q.extend F m))} :
    s ∈ invariants W m q ↔ W.map (extendFrobenius F m q 1).op s = s :=
  ⟨fun h ↦ h 1, fun h i ↦ mul_one i ▸ map_extendFrobenius_mul h i⟩

/-- The restriction of a fixed section to a chart depends only on the map of affine schemes. -/
theorem map_eq_map {s : W.obj (op (q.extend F m))} (hs : s ∈ invariants W m q)
    {f g : P ⟶ q.extend F m} (h : (Chart.toAffine S F).map f ≫ extendProj m q =
      (Chart.toAffine S F).map g ≫ extendProj m q) : W.map f.op s = W.map g.op s := by
  have e : g ≫ extendFrobenius F m q (f.power - g.power) = f := by
    refine extend_hom_ext ?_ ?_
    · rw [Chart.power_comp, power_extendFrobenius, add_sub_cancel]
    · rw [Functor.map_comp, Category.assoc, extendFrobenius_comp_proj, h]
  rw [← e, op_comp, W.map_comp, ModuleCat.comp_apply, hs]

/-- The restriction of a fixed section to a chart. -/
def pull (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q) (h : P.level ≤ m) :
    invariants W m q →ₗ[R] W.obj (op P) :=
  (W.map (extendHom a 0 h).op).hom ∘ₗ (invariants W m q).subtype

theorem pull_eq (f : P ⟶ q.extend F m) (h : P.level ≤ m) (s : invariants W m q) :
    pull ((Chart.toAffine S F).map f ≫ extendProj m q) h s = W.map f.op s.1 :=
  map_eq_map s.2 (extendHom_comp_proj ..)

theorem map_pull (f : Q ⟶ P) (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q)
    (h : P.level ≤ m) (s : invariants W m q) : W.map f.op (pull a h s) =
      pull ((Chart.toAffine S F).map f ≫ a) (f.level_le.trans h) s := by
  have e := pull_eq (f ≫ extendHom a 0 h) (f.level_le.trans h) s
  rw [Functor.map_comp, Category.assoc, extendHom_comp_proj] at e
  refine Eq.trans ?_ e.symm
  rw [op_comp, W.map_comp]
  rfl

theorem pull_proj (s : invariants W m q) :
    pull (extendProj m q) (level_extend_le F m q) s = s.1 :=
  s.2 0

variable (W) in
/-- The restriction of fixed sections along a map of schemes over `k`. -/
def map (e : q ⟶ r) (h : m ≤ n) : invariants W n r →ₗ[R] invariants W m q :=
  LinearMap.codRestrict _
    (pull (extendProj m q ≫ (toAffine S k).map e) ((level_extend_le F m q).trans h)) fun s i ↦ by
      rw [map_pull]
      congr 2
      rw [← Category.assoc, extendFrobenius_comp_proj]

theorem pull_map (a : (Chart.toAffine S F).obj P ⟶ (toAffine S k).obj q) (h : P.level ≤ m)
    (e : q ⟶ r) (h' : m ≤ n) (s : invariants W n r) :
    pull a h (map W e h' s) = pull (a ≫ (toAffine S k).map e) (h.trans h') s := by
  refine (map_pull (extendHom a 0 h) (extendProj m q ≫ (toAffine S k).map e) _ s).trans ?_
  congr 2
  rw [← Category.assoc, extendHom_comp_proj]

theorem ext_of_pull {s t : invariants W m q} (h : pull (extendProj m q) (level_extend_le F m q) s =
    pull (extendProj m q) (level_extend_le F m q) t) : s = t :=
  Subtype.ext ((pull_proj s).symm.trans (h.trans (pull_proj t)))

end invariants

end WebsterWilliamson.QuotientStack
