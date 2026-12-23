import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Tower
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Towers with invertible commutation give representations

At the level of bimodules the comparison `σ` of colours `i`, `j` is precomposition with
`b ⊗ q ↦ shift j b * cross j i * shift i q`, and for one colour the dotted units and counits are
precomposition with `b ⊗ q ↦ b * dot i ^ m * q` and `b ↦ shift i b * dot i ^ m`. `Tower.Commutes`
says, without naming the tensor product, that together these maps are bijective. Then the action
of the tower is a representation of the 2-Kac–Moody algebra.

## Main statements

* `Canon.TwoKacMoody.Tower.isRepresentation`: the action is a representation.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.TwoKacMoody.Tower

open SignedIndex

universe u v z

variable {k : Type z} [CommRing k] {B : Type v} [Ring B] [Algebra k B] {I : Type u} {X : Type*}
  [AddCommGroup X] {Ca : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum Ca X}
  {Q : I → I → MvPolynomial (Fin 2) k} {Y : Type*} (T : Tower k B R Q Y)

/-- A bilinear map that factors through the tensor product of `B e i` and `e j B` over `B` and
through the block `x`. -/
structure IsPairing (i j : I) (x : Y) {V : Type v} [AddCommGroup V] [Module k V]
    (β : B →ₗ[k] B →ₗ[k] V) : Prop where
  mul_e : ∀ b q, β (b * T.e i) q = β b q
  balanced : ∀ b c q, β (b * T.shift i c) q = β b (T.shift j c * q)
  block_mul : ∀ b q, β (T.block x * b) q = β b q

/-- The comparison of index `n` at the block `x` is bijective at the level of bimodules: a pairing
and `n₊` linear forms come from exactly one linear map on `e j B e i` and `(-n)₊` linear forms.

-/
def Commutes (i j : I) (x : Y) (n : ℤ) : Prop :=
  ∀ (V : Type v) [AddCommGroup V] [Module k V] (β : B →ₗ[k] B →ₗ[k] V), T.IsPairing i j x β →
    ∀ c : Fin n.toNat → (B →ₗ[k] V), (∀ m b, c m (T.block x * b) = c m b) →
      ∃! fd : (B →ₗ[k] V) × (Fin (-n).toNat → (B →ₗ[k] V)),
        (∀ p, fd.1 (T.shift j (T.block x) * p * T.e i) = fd.1 p) ∧
        (∀ m b, fd.2 m (T.block x * b) = fd.2 m b) ∧
        (∀ b q, fd.1 (T.shift j b * T.cross j i * T.shift i q) +
          ∑ m, fd.2 m (b * (T.e i * T.dot i ^ (m : ℕ)) * q) = β b q) ∧
        ∀ (m : Fin n.toNat) b, fd.1 (T.shift j b * T.dot i ^ (m : ℕ)) = c m b

variable {T} {M : ModuleCat.{v} B} {x : Y}

/-- The value of `σ` at a coinduced map. -/
lemma coe_sigma_apply (i j : I) (f : T.resSubgroup i ((T.coind j).obj M)) (q : B) :
    ((((T.action.sigma i j M).hom f : T.coindSubgroup j ((T.res i).obj M))).1 q :
      T.resSubgroup i M).1 = f.1.1 (T.cross j i * T.shift i q) := by
  show f.1.1 (T.e j * T.cross j i * T.shift i (T.e j * q)) = _
  rw [mul_assoc, f.1.2.1, map_mul (T.shift i), ← mul_assoc, cross_mul_shift_e]

/-- The value of a power of the dot. -/
lemma coe_dotPow_apply (i : I) (m : ℕ) (p : T.resSubgroup i M) :
    (((T.action.dotPow i m).app M).hom p : T.resSubgroup i M).1 = T.dot i ^ m • p.1 := by
  induction m with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ m ih =>
    rw [Action.dotPow_succ_app, pow_succ', mul_smul, ← ih]
    rfl

/-- The value of a dotted counit. -/
lemma dottedCounit_apply (i : I) (m : ℕ) (f : T.resSubgroup i ((T.coind i).obj M)) :
    (T.action.dottedCounit i m M).hom f = f.1.1 (T.e i * T.dot i ^ m) := by
  show (((T.action.dotPow i m).app ((T.coind i).obj M)).hom f :
    T.resSubgroup i ((T.coind i).obj M)).1.1 (T.e i) = _
  rw [coe_dotPow_apply]
  rfl

/-- The value of a dotted unit. -/
lemma coe_dottedUnit_apply (i : I) (m : ℕ) (w : M) (q : B) :
    ((((T.action.dottedUnit i m M).hom w : T.coindSubgroup i ((T.res i).obj M))).1 q :
      T.resSubgroup i M).1 = (T.e i * T.dot i ^ m * q) • w := by
  show (((T.action.dotPow i m).app M).hom
    (⟨(T.e i * q) • w, _⟩ : T.resSubgroup i M) : T.resSubgroup i M).1 = _
  rw [coe_dotPow_apply, smul_smul, ← mul_assoc, (T.e_mul_dot_pow i m).eq]

lemma block_smul (h : T.InBlock M x) (b : B) (m : M) : (T.block x * b) • m = b • m := by
  rw [mul_smul, h]

/-- A module coinduced along a strand of colour `j` sees only the block of its argument. -/
lemma apply_shift_block_mul (h : T.InBlock M x) {j : I} (f : T.coindSubgroup j M) (p : B) :
    f.1 (T.shift j (T.block x) * p) = f.1 p := by
  rw [f.2.2, h]

/-- Scalars act on the fixed part as on the module. -/
def resVal (i : I) (M : ModuleCat.{v} B) : ((T.res i).obj M : ModuleCat.{v} B) →ₗ[k] M where
  toFun m := (m : T.resSubgroup i M).1
  map_add' _ _ := rfl
  map_smul' r m := by
    show T.shift i (algebraMap k B r) • (m : T.resSubgroup i M).1 = algebraMap k B r • _
    rw [T.shift_algebraMap, Algebra.smul_def, mul_smul, (m : T.resSubgroup i M).2]

/-- Invertible commutation, read at a module of the block: each coinduced map into the fixed
part and `n₊` vectors come from exactly one map and `(-n)₊` vectors. -/
theorem existsUnique_preimage {i j : I} {n : ℤ} (hc : T.Commutes i j x n) (h : T.InBlock M x)
    (g : T.coindSubgroup j ((T.res i).obj M)) (w : Fin n.toNat → M) :
    ∃! fv : T.resSubgroup i ((T.coind j).obj M) × (Fin (-n).toNat → M),
      (∀ q, fv.1.1.1 (T.cross j i * T.shift i q) +
        ∑ m : Fin (-n).toNat, (T.e i * T.dot i ^ (m : ℕ) * q) • fv.2 m =
          (g.1 q : T.resSubgroup i M).1) ∧
      ∀ m : Fin n.toNat, fv.1.1.1 (T.e j * T.dot i ^ (m : ℕ)) = w m := by
  let gv : B →ₗ[k] M := resVal i M ∘ₗ g.1
  have hge : ∀ q, T.e i • gv q = gv q := fun q => (g.1 q : T.resSubgroup i M).2
  have hgs : ∀ c q, gv (T.shift j c * q) = T.shift i c • gv q := fun c q =>
    congrArg Subtype.val (g.2.2 c q)
  let β : B →ₗ[k] B →ₗ[k] M := LinearMap.mk₂ k (fun b q => b • gv q)
    (fun a b q => add_smul a b _) (fun r b q => smul_assoc r b _)
    (fun b p q => by simp only [map_add, smul_add]) (fun r b q => by
      simp only [map_smul, smul_comm b r])
  have hβ : T.IsPairing i j x β := ⟨fun b q => by
      show (b * T.e i) • gv q = b • gv q
      rw [mul_smul, hge], fun b c q => by
      show (b * T.shift i c) • gv q = b • gv (T.shift j c * q)
      rw [hgs, mul_smul], fun b q => block_smul h b _⟩
  let c : Fin n.toNat → (B →ₗ[k] M) := fun m =>
    (LinearMap.toSpanSingleton B M (w m)).restrictScalars k
  have hcw : ∀ m b, c m (T.block x * b) = c m b := fun m b => block_smul h b _
  obtain ⟨⟨f, d⟩, ⟨hf, hd, hfd, hfc⟩, huniq⟩ := hc M β hβ c hcw
  -- uniqueness makes the solution linear over `B`
  have hequi : ∀ a : B, (∀ p, f (T.shift j a * p) = a • f p) ∧
      ∀ m p, d m (a * p) = a • d m p := by
    intro a
    let aM : M →ₗ[k] M := DistribSMul.toLinearMap k M a
    have hβa : T.IsPairing i j x (β ∘ₗ LinearMap.mulLeft k a) :=
      ⟨fun b q => by simpa [mul_assoc] using hβ.mul_e (a * b) q,
        fun b c q => by simpa [mul_assoc] using hβ.balanced (a * b) c q,
        fun b q => by
          have := hβ.block_mul (a * b) q
          simpa [← mul_assoc, T.block_comm x a] using this⟩
    have hca : ∀ m b, (c m ∘ₗ LinearMap.mulLeft k a) (T.block x * b) =
        (c m ∘ₗ LinearMap.mulLeft k a) b := fun m b => by
      have := hcw m (a * b)
      simpa [← mul_assoc, T.block_comm x a] using this
    have heq := (hc M _ hβa (fun m => c m ∘ₗ LinearMap.mulLeft k a) hca).unique
      (y₁ := (f ∘ₗ LinearMap.mulLeft k (T.shift j a), fun m => d m ∘ₗ LinearMap.mulLeft k a))
      (y₂ := (aM ∘ₗ f, fun m => aM ∘ₗ d m)) ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨fun p => LinearMap.congr_fun (congrArg Prod.fst heq) p,
        fun m p => LinearMap.congr_fun (congrFun (congrArg Prod.snd heq) m) p⟩
    · intro p
      show f (T.shift j a * (T.shift j (T.block x) * p * T.e i)) = f (T.shift j a * p)
      rw [← hf (T.shift j a * p)]
      congr 1
      simp only [← mul_assoc]
      rw [← map_mul, ← map_mul, T.block_comm x a]
    · intro m b
      show d m (a * (T.block x * b)) = d m (a * b)
      rw [← mul_assoc, ← T.block_comm x a, mul_assoc, hd]
    · intro b q
      show f (T.shift j a * _) + ∑ m, d m (a * _) = β (a * b) q
      rw [← hfd, map_mul (T.shift j)]
      simp only [mul_assoc]
    · intro m b
      show f (T.shift j a * _) = c m (a * b)
      rw [← hfc, map_mul (T.shift j)]
      simp only [mul_assoc]
    · exact fun p => congrArg (a • ·) (hf p)
    · exact fun m b => congrArg (a • ·) (hd m b)
    · intro b q
      show a • f _ + ∑ m, a • d m _ = (a * b) • gv q
      rw [← Finset.smul_sum, ← smul_add, hfd, mul_smul]
      rfl
    · intro m b
      show a • f _ = (a * b) • w m
      rw [hfc, mul_smul]
      rfl
  have hfe : ∀ p, f (T.e j * p) = f p := fun p => by
    rw [e, (hequi 1).1, one_smul]
  have hfr : ∀ p, f (p * T.e i) = f p := fun p => by
    rw [← hf (p * T.e i), ← hf p]
    simp only [mul_assoc, e_mul_e]
  let F : T.coindSubgroup j M := ⟨f, hfe, fun c p => (hequi c).1 p⟩
  let F' : T.resSubgroup i ((T.coind j).obj M) := ⟨F, Subtype.ext (LinearMap.ext fun p => hfr p)⟩
  have hdm : ∀ m p, d m p = p • d m 1 := fun m p => by rw [← (hequi p).2, mul_one]
  refine ⟨(F', fun m => d m 1), ⟨fun q => ?_, fun m => ?_⟩, fun fv hfv => ?_⟩
  · have h1 := hfd (T.e i) q
    rw [show T.shift j (T.e i) * T.cross j i = T.cross j i from T.shift_one_mul_cross j i] at h1
    simp only [← mul_assoc, e_mul_e, hdm _ (T.e i * _ * q)] at h1
    exact h1.trans (hge q)
  · exact (hfc m 1).trans (one_smul B _)
  obtain ⟨F₂, v⟩ := fv
  obtain ⟨hq, hw⟩ := hfv
  have hmem : ∀ p, F₂.1.1 (p * T.e i) = F₂.1.1 p := fun p =>
    LinearMap.congr_fun (congrArg Subtype.val F₂.2) p
  have key := huniq (F₂.1.1,
    fun m => (LinearMap.toSpanSingleton B M (v m)).restrictScalars k) ⟨fun p => by
      show F₂.1.1 (T.shift j (T.block x) * p * T.e i) = _
      rw [hmem]
      exact (F₂.1.2.2 _ _).trans (h _),
    fun m b => block_smul h b _, fun b q => by
      show F₂.1.1 (T.shift j b * T.cross j i * T.shift i q) +
        ∑ m : Fin (-n).toNat, (b * (T.e i * T.dot i ^ (m : ℕ)) * q) • v m = b • gv q
      rw [mul_assoc, F₂.1.2.2]
      simp only [mul_assoc b, mul_smul b]
      rw [← Finset.smul_sum, ← smul_add]
      exact congrArg (b • ·) (hq q), fun m b => by
      show F₂.1.1 (T.shift j b * T.dot i ^ (m : ℕ)) = b • w m
      rw [← hw m, ← F₂.1.2.2, ← mul_assoc, shift_mul_e]⟩
  refine Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst key))) (funext fun m => ?_)
  have := LinearMap.congr_fun (congrFun (congrArg Prod.snd key) m) 1
  simpa using this

/-- Invertible commutation makes the comparison bijective at every module of the block. -/
theorem bijective_comparison {i : I} {n : ℤ} (hc : T.Commutes i i x n) (h : T.InBlock M x) :
    Function.Bijective fun p : T.resSubgroup i ((T.coind i).obj M) ×
        (Fin (-n).toNat → M) =>
      ((T.action.sigma i i M).hom p.1 + ∑ m : Fin (-n).toNat,
          (T.action.dottedUnit i m M).hom (p.2 m),
        fun m : Fin n.toNat => (T.action.dottedCounit i m M).hom p.1) := by
  refine Function.bijective_iff_existsUnique _ |>.2 fun gw => ?_
  obtain ⟨g, w⟩ := gw
  refine (existsUnique_congr fun fv => ?_).1 (existsUnique_preimage hc h g w)
  have hval : ∀ q, (((((T.action.sigma i i M).hom fv.1 + ∑ m : Fin (-n).toNat,
      (T.action.dottedUnit i m M).hom (fv.2 m) : T.coindSubgroup i ((T.res i).obj M))).1 q :
        T.resSubgroup i M)).1 = fv.1.1.1 (T.cross i i * T.shift i q) +
          ∑ m : Fin (-n).toNat, (T.e i * T.dot i ^ (m : ℕ) * q) • fv.2 m := by
    intro q
    simp only [← coe_sigma_apply, ← coe_dottedUnit_apply]
    let ev : T.coindSubgroup i ((T.res i).obj M) →+ M :=
      { toFun := fun u => ((u.1 q : T.resSubgroup i M)).1
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact (map_add ev _ _).trans (congrArg _ (map_sum ev _ _))
  constructor
  · rintro ⟨hq, hw⟩
    refine Prod.ext (Subtype.ext (LinearMap.ext fun q => Subtype.ext ((hval q).trans (hq q))))
      (funext fun m => (dottedCounit_apply i m fv.1).trans (hw m))
  · intro heq
    refine ⟨fun q => (hval q).symm.trans ?_, fun m => (dottedCounit_apply i m fv.1).symm.trans
      (congrFun (congrArg Prod.snd heq) m)⟩
    exact congrArg (fun u : T.coindSubgroup i ((T.res i).obj M) =>
      ((u.1 q : T.resSubgroup i M)).1) (congrArg Prod.fst heq)

/-- Invertible commutation of two colours makes `σ` bijective. -/
theorem bijective_sigma {i j : I} (hc : T.Commutes i j x 0) (h : T.InBlock M x) :
    Function.Bijective (T.action.sigma i j M).hom := by
  refine Function.bijective_iff_existsUnique _ |>.2 fun g => ?_
  have : IsEmpty (Fin (-(0 : ℤ)).toNat) := ⟨fun m => Nat.not_lt_zero _ m.2⟩
  obtain ⟨⟨f, v⟩, ⟨hq, -⟩, huniq⟩ := existsUnique_preimage hc h g fun m => m.elim0
  refine ⟨f, Subtype.ext (LinearMap.ext fun q => Subtype.ext ?_), fun f' hf' => ?_⟩
  · refine (coe_sigma_apply i j f q).trans ?_
    have h0 := hq q
    rw [Finset.sum_of_isEmpty, add_zero] at h0
    exact h0
  · have := huniq (f', v) ⟨fun q => ?_, fun m => m.elim0⟩
    · exact congrArg Prod.fst this
    · rw [Finset.sum_of_isEmpty, add_zero, ← hf']
      exact (coe_sigma_apply i j f' q).symm

variable (T) in
/-- A tower with invertible commutation at all blocks gives a representation. -/
theorem isRepresentation (hne : ∀ i j, i ≠ j → ∀ x, T.Commutes i j x 0)
    (hself : ∀ i x, T.Commutes i i x (R.coroot i (T.weight x))) :
    T.action.IsRepresentation R Q T.HasWeight where
  map_weight s {M _} := by
    rintro ⟨x, rfl, h⟩
    cases s with
    | pos i =>
      refine ⟨T.up i x, by rw [T.weight_up, GeneralizedRootDatum.signedRoot_pos], fun m => ?_⟩
      refine Subtype.ext ?_
      show T.shift i (T.block (T.up i x)) • (m : T.resSubgroup i M).1 = _
      rw [T.shift_block, mul_smul, h]
      exact (m : T.resSubgroup i M).2
    | neg i =>
      refine ⟨(T.up i).symm x, ?_, fun f => ?_⟩
      · rw [GeneralizedRootDatum.signedRoot_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq,
          ← T.weight_up, Equiv.apply_symm_apply]
      refine Subtype.ext (LinearMap.ext fun b => ?_)
      show (f : T.coindSubgroup i M).1 (b * T.block ((T.up i).symm x)) = _
      rw [← T.block_comm, ← (f : T.coindSubgroup i M).2.1, ← mul_assoc,
        ← show T.shift i 1 * T.block ((T.up i).symm x) = T.e i * _ from rfl,
        ← T.shift_block, Equiv.apply_symm_apply, (f : T.coindSubgroup i M).2.2, h]
  zigzag_pos i {M _} _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext ?_)
    show (T.e i * T.e i) • (m : T.resSubgroup i M).1 = _
    rw [e_mul_e]
    exact (m : T.resSubgroup i M).2
  zigzag_neg i {M _} _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun b => ?_))
    show (f : T.coindSubgroup i M).1 (T.e i * (T.e i * b)) = (f : T.coindSubgroup i M).1 b
    rw [← mul_assoc, e_mul_e, (f : T.coindSubgroup i M).2.1]
  nilHecke_left i {M _} _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (Subtype.ext ?_))
    let u : T.resSubgroup i ((T.res i).obj M) := m
    show T.cross i i • T.shift i (T.dot i) • u.1.1 - T.dot i • T.cross i i • u.1.1 = u.1.1
    rw [smul_smul, smul_smul, ← sub_smul, T.nilHecke_left]
    exact congrArg Subtype.val u.2
  nilHecke_right i {M _} _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (Subtype.ext ?_))
    let u : T.resSubgroup i ((T.res i).obj M) := m
    show T.shift i (T.dot i) • T.cross i i • u.1.1 - T.cross i i • T.dot i • u.1.1 = u.1.1
    rw [smul_smul, smul_smul, ← sub_smul, T.nilHecke_right]
    exact congrArg Subtype.val u.2
  dotSlide_left i j hij {M _} _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (Subtype.ext ?_))
    let u : T.resSubgroup i ((T.res j).obj M) := m
    show T.cross i j • T.shift j (T.dot i) • u.1.1 = T.dot i • T.cross i j • u.1.1
    rw [smul_smul, smul_smul, T.dotSlide_left i j hij]
  dotSlide_right i j hij {M _} _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (Subtype.ext ?_))
    let u : T.resSubgroup i ((T.res j).obj M) := m
    show T.cross i j • T.dot j • u.1.1 = T.shift i (T.dot j) • T.cross i j • u.1.1
    rw [smul_smul, smul_smul, T.dotSlide_right i j hij]
  cross_square i j {M _} _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (Subtype.ext ?_))
    let u : T.resSubgroup i ((T.res j).obj M) := m
    let V : ((T.res i).obj ((T.res j).obj M) : ModuleCat.{v} B) →ₗ[k] M :=
      resVal j M ∘ₗ resVal i ((T.res j).obj M)
    show T.cross j i • T.cross i j • u.1.1 = V ((T.action.evalTwo (Q i j) i j M).hom m)
    rw [smul_smul, T.cross_square, Finset.sum_smul]
    simp only [Action.evalTwo, ModuleCat.hom_sum, LinearMap.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) (map_sum V _ _).symm
    rw [ModuleCat.hom_smul, LinearMap.smul_apply, smul_assoc]
    refine Eq.trans (congrArg _ ?_) (map_smul V _ _).symm
    refine Eq.trans ?_ (coe_dotPow_apply (T := T) j (n 1) (_ : T.resSubgroup j M)).symm
    refine Eq.trans ?_ (congrArg (fun z : T.resSubgroup j M => T.dot j ^ n 1 • z.1)
      (coe_dotPow_apply (T := T) i (n 0) u)).symm
    show _ = T.dot j ^ n 1 • T.shift j (T.dot i ^ n 0) • u.1.1
    rw [smul_smul, show T.shift i 1 = T.e i from rfl, (T.e_mul_dot_pow i (n 0)).eq,
      map_mul (T.shift j), ← mul_assoc, mul_smul (_ * _)]
    exact congrArg _ (congrArg Subtype.val u.2)
  braid i j l hijl {M _} _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (Subtype.ext (Subtype.ext ?_)))
    let u : T.resSubgroup i ((T.res j).obj ((T.res l).obj M)) := m
    show T.shift i (T.cross j l) • T.cross i l • T.shift l (T.cross i j) • u.1.1.1 =
      T.cross i j • T.shift j (T.cross i l) • T.cross j l • u.1.1.1
    simp only [smul_smul, ← mul_assoc, T.braid i j l hijl]
  braid_difference i j hij {M _} _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m => Subtype.ext (Subtype.ext (Subtype.ext ?_)))
    let u : T.resSubgroup i ((T.res j).obj ((T.res i).obj M)) := m
    let V : ((T.res i).obj ((T.res j).obj ((T.res i).obj M)) : ModuleCat.{v} B) →ₗ[k] M :=
      resVal i M ∘ₗ resVal j ((T.res i).obj M) ∘ₗ resVal i ((T.res j).obj ((T.res i).obj M))
    show T.shift i (T.cross j i) • T.cross i i • T.shift i (T.cross i j) • u.1.1.1 -
      T.cross i j • T.shift j (T.cross i i) • T.cross j i • u.1.1.1 =
        V ((T.action.evalDiff (Q i j) i j M).hom m)
    rw [smul_smul, smul_smul, smul_smul, smul_smul, ← sub_smul,
      T.braid_difference i j hij, Finset.sum_smul]
    simp only [Action.evalDiff, ModuleCat.hom_sum, LinearMap.sum_apply]
    refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) (map_sum V _ _).symm
    rw [ModuleCat.hom_smul, LinearMap.smul_apply, smul_assoc, ModuleCat.hom_sum,
      LinearMap.sum_apply, Finset.sum_smul]
    refine Eq.trans (congrArg _ ?_) (map_smul V _ _).symm
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (map_sum V _ _).symm
    let u₁ : T.resSubgroup i ((T.res j).obj ((T.res i).obj M)) :=
      ((T.action.dotPow i p).app ((T.res j).obj ((T.res i).obj M))).hom u
    let u₂ : T.resSubgroup i M := ((T.action.dotPow i (n 0 - 1 - p)).app M).hom u₁.1.1
    refine Eq.trans ?_ (congrArg Subtype.val (coe_dotPow_apply (T := T) j (n 1)
      (⟨u₂, (((T.res j).map ((T.action.dotPow i (n 0 - 1 - p)).app M)).hom u₁.1 :
        T.resSubgroup j ((T.res i).obj M)).2⟩ : T.resSubgroup j ((T.res i).obj M)))).symm
    show _ = T.shift i (T.dot j ^ n 1) • u₂.1
    rw [show u₂.1 = T.dot i ^ (n 0 - 1 - p) • u₁.1.1.1 from coe_dotPow_apply _ _ _,
      show u₁.1.1.1 = T.shift i (T.shift j (T.dot i ^ p)) • u.1.1.1 from
        congrArg (fun z : T.resSubgroup j ((T.res i).obj M) => (z.1 : T.resSubgroup i M).1)
          (coe_dotPow_apply (T := T) (M := (T.res j).obj ((T.res i).obj M)) i p u)]
    have hu : T.shift i (T.shift j (T.e i)) • u.1.1.1 = u.1.1.1 :=
      congrArg (fun z : T.resSubgroup j ((T.res i).obj M) => (z.1 : T.resSubgroup i M).1) u.2
    conv_rhs => rw [← hu]
    rw [show T.shift i 1 = T.e i from rfl, show T.shift j 1 = T.e j from rfl,
      (T.e_mul_dot_pow i p).eq, (T.e_mul_dot_pow j (n 1)).eq, map_mul (T.shift i),
      mul_assoc (T.shift i (T.dot j ^ n 1)), ← T.dot_pow_comm i, mul_assoc, mul_assoc,
      ← map_mul (T.shift i), T.e_mul_shift j, map_mul (T.shift j), map_mul (T.shift i)]
    simp only [smul_smul]
  isIso_sigma i j hij {M _} := by
    rintro ⟨x, -, h⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_sigma (hne i j hij x) h
  exists_inverse i {M _} := by
    rintro ⟨x, rfl, h⟩
    exact Action.exists_isInverse_of_bijective T.action (R.coroot i (T.weight x)) i M
      (bijective_comparison (hself i x) h)

end Canon.TwoKacMoody.Tower

end
