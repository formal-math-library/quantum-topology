import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.Homology.ExtExternalProduct
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTransport
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Detection of the pieces of a tensor product of classes

Products of classes followed by a product of test classes are, up to sign, products of the classes
followed by the tests. So where external products of extensions are injective, an element of the
tensor product of two families of classes whose product dies after a product of tests dies after
each pair of components of the tests. Over a field an element of a tensor product of two spaces
killed by the products of tests detecting pieces of the factors has none of those pieces.

## Main results

* `LanglandsSatake.pairing_comp_pairing`: products of classes compose up to sign.
* `LanglandsSatake.map_proj_eq_zero_of_productClasses_comp_eq_zero`: the components die.
* `LanglandsSatake.mem_iSup_map₂_of_detect`: the pieces of an element killed by tests.
-/

noncomputable section

universe t w v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits CategoryTheory.Abelian

open scoped TensorProduct DirectSum

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Products

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w} C₂] [EnoughInjectives C₂] {D : Type u₃} [Category.{v₃} D] [Abelian D]
  [Linear k D] [HasExt.{w} D] (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive]
  [∀ X, (B.obj X).Linear k] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, (B.flip.obj Y).Linear k] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]

/-- **Products of classes compose up to sign.** -/
theorem pairing_comp_pairing {X X' X'' : C₁} {Y Y' Y'' : C₂} {p q r s n m N : ℕ} (hn : p + q = n)
    (hm : r + s = m) (hN : n + m = N) (a : Ext.{w} X X' p) (b : Ext.{w} Y Y' q)
    (c : Ext.{w} X' X'' r) (d : Ext.{w} Y' Y'' s) :
    (ExtExternal.pairing (k := k) B hn a b).comp (ExtExternal.pairing (k := k) B hm c d) hN =
      (-1 : ℤ) ^ (r * q) • ExtExternal.pairing (k := k) B
        (show (p + r) + (q + s) = N by omega) (a.comp c rfl) (b.comp d rfl) := by
  have hi := ExtExternal.interchange B (rfl : r + q = r + q) c b
  have hi' : (b.mapExactFunctor (B.obj X')).comp (c.mapExactFunctor (B.flip.obj Y')) (add_comm q r)
      =
      (-1 : ℤ) ^ (r * q) •
        (c.mapExactFunctor (B.flip.obj Y)).comp (b.mapExactFunctor (B.obj X'')) rfl := by
    rw [hi, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  simp only [ExtExternal.pairing_apply, Ext.mapExactFunctor_comp]
  rw [← Ext.comp_assoc _ _ _ (show n + r = p + q + r by omega) hm (by omega),
    Ext.comp_assoc _ _ _ hn (add_comm q r) (by omega), hi', ExtExternal.comp_zsmul,
    ExtExternal.zsmul_comp]
  congr 1
  rw [← Ext.comp_assoc _ _ _ (rfl : p + r = p + r) rfl (by omega),
    Ext.comp_assoc _ _ _ (show p + r + q = p + q + r by omega) rfl (by omega)]

variable {X X' X'' : C₁} {Y Y' Y'' : C₂}

/-- **The components die**: where products of extensions are injective, an element of the tensor
product of two families whose product dies after a product of tests dies after each component. -/
theorem map_proj_eq_zero_of_productClasses_comp_eq_zero
    (z : (∀ n, Ext.{w} X X' n) ⊗[k] ∀ n, Ext.{w} Y Y' n) {r s m n N : ℕ} (hm : r + s = m)
    (hN : n + m = N) (c : Ext.{w} X' X'' r) (d : Ext.{w} Y' Y'' s)
    (hK : Function.Injective (ExtExternal.product (k := k) B X'' Y Y'' X N))
    (h : (TensorProduct.lift (productClasses k B X X' Y Y') z n).comp
      (ExtExternal.pairing (k := k) B hm c d) hN = 0) {i j : ℕ} (hij : i + j = n) :
    TensorProduct.map ((c.postcompOfLinear k X (rfl : i + r = i + r)) ∘ₗ LinearMap.proj i)
      ((d.postcompOfLinear k Y (rfl : j + s = j + s)) ∘ₗ LinearMap.proj j) z = 0 := by
  let idx : Finset.HasAntidiagonal.antidiagonal n → {pq : ℕ × ℕ // pq.1 + pq.2 = N} := fun pq =>
    ⟨(pq.1.1 + r, pq.1.2 + s), by have := Finset.HasAntidiagonal.mem_antidiagonal.1 pq.2; omega⟩
  let T (pq : Finset.HasAntidiagonal.antidiagonal n) :
      ((∀ n, Ext.{w} X X' n) ⊗[k] ∀ n, Ext.{w} Y Y' n) →ₗ[k]
        ExtExternal.Total (k := k) X'' Y Y'' X N :=
    (-1 : ℤ) ^ (r * pq.1.2) • (DirectSum.lof k _ (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = N} =>
      Ext.{w} X X'' pq.1.1 ⊗[k] Ext.{w} Y Y'' pq.1.2) (idx pq) ∘ₗ
        TensorProduct.map ((c.postcompOfLinear k X (rfl : pq.1.1 + r = _)) ∘ₗ LinearMap.proj pq.1.1)
          ((d.postcompOfLinear k Y (rfl : pq.1.2 + s = _)) ∘ₗ LinearMap.proj pq.1.2))
  have key : ∀ z, ExtExternal.product (k := k) B X'' Y Y'' X N ((∑ pq, T pq) z) =
      (TensorProduct.lift (productClasses k B X X' Y Y') z n).comp
        (ExtExternal.pairing (k := k) B hm c d) hN := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, Pi.add_apply, Ext.add_comp]
    | tmul a b =>
      rw [TensorProduct.lift.tmul]
      change _ = (gradedComp (gradedMap (B.flip.obj Y) a) (gradedMap (B.obj X') b) n).comp _ hN
      simp only [LinearMap.sum_apply, map_sum, gradedComp]
      rw [← Finset.univ_eq_attach]
      refine Eq.trans ?_ (map_sum ((Ext.bilinearComp _ _ _ n m N hN).flip _) _ _).symm
      refine Finset.sum_congr rfl fun pq _ => ?_
      simp only [T, LinearMap.smul_apply, map_zsmul, LinearMap.comp_apply, TensorProduct.map_tmul,
        ExtExternal.product_lof]
      exact (pairing_comp_pairing B (Finset.HasAntidiagonal.mem_antidiagonal.1 pq.2) hm hN _ _ c
          d).symm
  have h0 : (∑ pq, T pq) z = 0 := hK (by rw [key, h, map_zero])
  let pq₀ : Finset.HasAntidiagonal.antidiagonal n :=
      ⟨(i, j), Finset.HasAntidiagonal.mem_antidiagonal.2 hij⟩
  have h1 : (∑ pq, T pq) z (idx pq₀) = 0 := by rw [h0, DirectSum.zero_apply]
  rw [LinearMap.sum_apply, DirectSum.sum_apply, Finset.sum_eq_single pq₀] at h1
  · simp only [T, LinearMap.smul_apply, LinearMap.comp_apply] at h1
    rw [← (isUnit_neg_one.pow (r * j) : IsUnit ((-1 : ℤ) ^ (r * j))).smul_eq_zero]
    simpa [pq₀, DirectSum.lof_eq_of, DFinsupp.smul_apply, DirectSum.smul_apply] using h1
  · intro pq _ hne
    simp only [T, LinearMap.smul_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]
    rw [DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ fun e => hne (Subtype.ext ?_), smul_zero]
    have e1 := congrArg (fun x => x.1.1) e
    have e2 := congrArg (fun x => x.1.2) e
    simp only [idx, pq₀] at e1 e2
    exact Prod.ext (show pq.1.1 = i by omega) (show pq.1.2 = j by omega)
  · exact fun h => absurd (Finset.mem_univ _) h

end Products

variable {K : Type*} [Field K] {V W ι κ : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] {S : ι → Submodule K V} {T : κ → Submodule K W} {F : ι → Type*}
  [∀ l, AddCommGroup (F l)] [∀ l, Module K (F l)] {G : κ → Type*} [∀ m, AddCommGroup (G m)]
  [∀ m, Module K (G m)]

/-- **Pieces of a tensor product are detected by tests on the factors**: an element killed by the
products of the tests of the pairs of pieces off `P` lies in the products of the pairs in `P`. -/
theorem mem_iSup_map₂_of_detect (hS : ⨆ l, S l = ⊤) (hT : ⨆ m, T m = ⊤)
    (f : ∀ l, V →ₗ[K] F l) (hf : ∀ l, ∀ x ∈ S l, f l x = 0 → x = 0)
    (hf' : ∀ l l', l' ≠ l → ∀ x ∈ S l', f l x = 0) (g : ∀ m, W →ₗ[K] G m)
    (hg : ∀ m, ∀ y ∈ T m, g m y = 0 → y = 0)
    (hg' : ∀ m m', m' ≠ m → ∀ y ∈ T m', g m y = 0) (P : ι → κ → Prop) (z : V ⊗[K] W)
    (hz : ∀ l m, ¬ P l m → TensorProduct.map (f l) (g m) z = 0) :
    z ∈ ⨆ (l : ι) (m : κ) (_ : P l m), Submodule.map₂ (TensorProduct.mk K V W) (S l) (T m) := by
  classical
  let Q : ι × κ → Submodule K (V ⊗[K] W) := fun p =>
    Submodule.map₂ (TensorProduct.mk K V W) (S p.1) (T p.2)
  have htop : z ∈ ⨆ p, Q p := by
    have h := TensorProduct.map₂_mk_top_top_eq_top K V W
    rw [← hS, ← hT, Submodule.map₂_iSup_left] at h
    simp only [Submodule.map₂_iSup_right] at h
    rw [iSup_prod, h]
    exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp Q z).1 htop
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum] at hz ⊢
  simp only [LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype] at hz ⊢
  refine Submodule.sum_mem _ fun p hp => ?_
  by_cases hP : P p.1 p.2
  · exact Submodule.mem_iSup_of_mem p.1 (Submodule.mem_iSup_of_mem p.2
      (Submodule.mem_iSup_of_mem hP (c p).2))
  suffices h : (c p : V ⊗[K] W) = 0 by simp [h]
  have hker : ∀ q ≠ p, ∀ u ∈ Q q, TensorProduct.map (f p.1) (g p.2) u = 0 := fun q hq u hu => by
    refine (Submodule.map₂_le.2 (fun x hx y hy => ?_) :
      Q q ≤ LinearMap.ker (TensorProduct.map (f p.1) (g p.2))) hu
    rw [LinearMap.mem_ker, TensorProduct.mk_apply, TensorProduct.map_tmul]
    rcases ne_or_eq q.1 p.1 with h1 | h1
    · rw [hf' _ _ h1 x hx, TensorProduct.zero_tmul]
    · rw [hg' _ _ (fun h2 => hq (Prod.ext h1 h2)) y hy, TensorProduct.tmul_zero]
  have h0 : TensorProduct.map (f p.1) (g p.2) (c p : V ⊗[K] W) = 0 := by
    have h := hz p.1 p.2 hP
    rw [map_sum, Finset.sum_eq_single p (fun q _ hq => hker q hq _ (c q).2)
      (fun h => absurd hp h)] at h
    exact h
  obtain ⟨u, hu⟩ : (c p : V ⊗[K] W) ∈
      LinearMap.range (TensorProduct.mapIncl (S p.1) (T p.2)) :=
    (Submodule.map₂_le.2 (fun x hx y hy => ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, rfl⟩) :
      Q p ≤ LinearMap.range (TensorProduct.mapIncl (S p.1) (T p.2))) (c p).2
  have hinj : Function.Injective
      (TensorProduct.map ((f p.1).domRestrict (S p.1)) ((g p.2).domRestrict (T p.2))) :=
    TensorProduct.map_injective_of_flat_flat _ _
      ((injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (hf _ _ x.2 hx))
      ((injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext (hg _ _ y.2 hy))
  have : u = 0 := hinj (by
    rw [map_zero, ← h0, ← hu, TensorProduct.mapIncl, TensorProduct.map_map]
    rfl)
  rw [← hu, this, map_zero]

end SatakePackage.LanglandsSatake

end
