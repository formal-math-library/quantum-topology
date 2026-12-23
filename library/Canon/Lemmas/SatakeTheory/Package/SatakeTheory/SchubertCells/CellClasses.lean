import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.CompactFinrankEq
import Canon.Lemmas.SatakeTheory.SchubertCells.EvenStrata
import Canon.Lemmas.SatakeTheory.SchubertCells.ParitySpan

/-!
# Strata with one class each

Let sheaves of modules `O_n` on a stratified space be such that the extensions of `O_n` by itself
with supports in the stratum `b` are a line in degree `2 m b` for `n = d b` and zero otherwise, as
for the cells of a paved variety.  This file counts the extensions with supports in closed unions of
strata and, when the Yoneda pairings of the `O_n` are perfect, the functionals on them.

## Main definitions

* `SatakeTheory.HasPerfectTrace`: the Yoneda pairing of an object with itself is perfect.
* `SatakeTheory.HasCellClasses`: the strata have one class each.

## Main results

* `SatakeTheory.HasCellClasses.finrank_ext`: the extensions with supports in a closed union.
* `SatakeTheory.HasCellClasses.finrank_pi`: the functionals on them.
* `SatakeTheory.HasCellClasses.eq_zero_of_forall_restr`: covering closed unions detect functionals.
-/

set_option maxSynthPendingDepth 3

universe w u s

open CategoryTheory Limits Abelian TopologicalSpace LanglandsStatement

noncomputable section

namespace SatakePackage.SatakeTheory

open SatakePackage

/-- The Yoneda pairing of `O` with itself is perfect for some functional in degree `N`. -/
def HasPerfectTrace (k : Type*) [Field k] {C : Type*} [Category C] [Abelian C] [Linear k C]
    [HasExt.{w} C] (O : C) (N : ℕ) : Prop :=
  ∃ τ : Ext.{w} O O N →ₗ[k] k,
    Function.Bijective ((yonedaMap k O N O N 0 (add_zero _)).compr₂ τ)

/-- Precomposition commutes with reading extensions in an integer degree. -/
theorem precomp_intExtEquiv_symm {R : Type*} [Field R] {C : Type*} [Category C] [Abelian C]
    [Linear R C] [HasExt.{w} C] {A A' Y : C} (f : A' ⟶ A) {i : ℤ} {q : ℕ} (h : (q : ℤ) = i)
    (y : Ext A Y q) :
    IntExt.precomp (k := R) f Y i ((intExtEquiv (k := R) A Y h).symm y) =
      (intExtEquiv (k := R) A' Y h).symm ((Ext.mk₀ f).comp y (zero_add q)) := by
  refine (intExtEquiv (k := R) A' Y h).injective
    (Eq.trans ?_ (LinearEquiv.apply_symm_apply _ _).symm)
  exact congrArg (fun z => (Ext.mk₀ f).comp z (zero_add q))
    ((intExtEquiv (k := R) A Y h).apply_symm_apply y)

/-- A product of spaces counted by the members of a finite set over each index. -/
theorem finrank_pi_of_card {k : Type*} [Field k] {Λ : Type*} [Finite Λ] {C : Set Λ} {d : Λ → ℕ}
    {p : Λ → Prop} {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module k (E n)]
    (hE : ∀ n, FiniteDimensional k (E n) ∧
      Module.finrank k (E n) = Nat.card {b // b ∈ C ∧ d b = n ∧ p b}) :
    FiniteDimensional k (∀ n, E n) ∧
      Module.finrank k (∀ n, E n) = Nat.card {b // b ∈ C ∧ p b} := by
  classical
  have := Fintype.ofFinite Λ
  let s := Finset.univ.image d
  have hzero : ∀ n, n ∉ s → Subsingleton (E n) := fun n hn => by
    have := (hE n).1
    refine Module.finrank_zero_iff.1 ((hE n).2.trans ?_)
    have : IsEmpty {b // b ∈ C ∧ d b = n ∧ p b} :=
      ⟨fun b => hn (Finset.mem_image.2 ⟨b.1, Finset.mem_univ _, b.2.2.1⟩)⟩
    exact Nat.card_of_isEmpty
  let res : (∀ n, E n) →ₗ[k] ∀ n : s, E n :=
    LinearMap.pi fun n => LinearMap.proj (R := k) (φ := E) n.1
  have hres : Function.Bijective res := by
    refine ⟨fun x y hxy => funext fun n => ?_, fun z =>
      ⟨fun n => if hn : n ∈ s then z ⟨n, hn⟩ else 0, funext fun n => dif_pos n.2⟩⟩
    by_cases hn : n ∈ s
    · exact congrFun hxy ⟨n, hn⟩
    · exact (hzero n hn).elim _ _
  let e : (∀ n, E n) ≃ₗ[k] ∀ n : s, E n := LinearEquiv.ofBijective res hres
  have := fun n : s => (hE n).1
  refine ⟨Module.Finite.equiv e.symm, (e.finrank_eq.trans (Module.finrank_pi_fintype k)).trans ?_⟩
  rw [Finset.sum_congr rfl fun n _ => (hE n.1).2, ← Nat.card_sigma]
  exact Nat.card_congr
    { toFun := fun b => ⟨b.2.1, b.2.2.1, b.2.2.2.2⟩
      invFun := fun b => ⟨⟨d b.1, Finset.mem_image.2 ⟨b.1, Finset.mem_univ _, rfl⟩⟩,
        ⟨b.1, b.2.1, rfl, b.2.2⟩⟩
      left_inv := fun ⟨n, b⟩ => Sigma.subtype_ext (Subtype.ext b.2.2.1) rfl
      right_inv := fun _ => rfl }

/-- The extensions of `O n` by itself with supports in the stratum `b` are a line in degree `2 m b`
for `n = d b` and zero otherwise. -/
structure HasCellClasses (k : Type u) [Field k] {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
    [HasExt.{u} (SheafOfModules.{u} R)] {Λ : Type s} [PartialOrder Λ] (S : Strata T Λ)
    (O : ℕ → SheafOfModules.{u} R) (m d : Λ → ℕ) : Prop where
  subsingleton_ext (b : Λ) (n q : ℕ) (h : ¬(d b = n ∧ q = 2 * m b)) :
    Subsingleton (Ext.{u} ((extendByZero (S.isLocallyClosed b)).obj (O n)) (O n) q)
  finite_ext (b : Λ) (n q : ℕ) :
    FiniteDimensional k (Ext.{u} ((extendByZero (S.isLocallyClosed b)).obj (O n)) (O n) q)
  finrank_ext_stratum (b : Λ) (n q : ℕ) :
    Module.finrank k (Ext.{u} ((extendByZero (S.isLocallyClosed b)).obj (O n)) (O n) q) =
      if d b = n ∧ q = 2 * m b then 1 else 0

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{u} (SheafOfModules.{u} R)] {Λ : Type s} [PartialOrder Λ]

namespace HasCellClasses

variable {S : Strata T Λ} {O : ℕ → SheafOfModules.{u} R} {m d : Λ → ℕ}
  (h : HasCellClasses k S O m d)

include h in
/-- The strata have extensions in even degrees only. -/
theorem subsingleton_stratum (n : ℕ) (b : Λ) (q : ℕ) (hq : q ≠ 2 * m b) :
    Subsingleton (Ext.{u} ((S.toExtStratification (O n)).stratumObj b) (O n) q) :=
  h.subsingleton_ext b n q fun e => hq e.2

variable [Finite Λ]

include h in
/-- The dimensions of the extensions with supports in a closed union. -/
theorem finrank_ext (n : ℕ) (C : LowerSet Λ) (q : ℕ) :
    FiniteDimensional k (Ext.{u}
      ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj (O n)) (O n) q) ∧
    Module.finrank k (Ext.{u}
      ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj (O n)) (O n) q) =
      Nat.card {b // b ∈ C ∧ d b = n ∧ q = 2 * m b} := by
  classical
  let T := S.toExtStratification (O n)
  have (b : Λ) (q : ℕ) : FiniteDimensional k (Ext.{u} (T.stratumObj b) (O n) q) :=
    h.finite_ext b n q
  obtain ⟨hfin, hdim⟩ := T.finrank_ext_eq_sum (k := k) (O n) (h.subsingleton_stratum n) C q
  refine ⟨hfin, hdim.trans ?_⟩
  refine (Finset.sum_congr rfl fun b _ => h.finrank_ext_stratum b n q).trans ?_
  rw [Finset.sum_boole, Nat.cast_id]
  exact (Nat.card_eq_finsetCard _).symm.trans
    (Nat.card_congr (Equiv.subtypeEquivRight fun b => by simp))

include h in
/-- The dimensions of the extensions with supports in a closed union, in integer degrees. -/
theorem finrank_intExt (C : LowerSet Λ) (a n : ℕ) :
    FiniteDimensional k (IntExt ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
      (O n)) (O n) ((n : ℤ) - ((a : ℤ) - n))) ∧
    Module.finrank k (IntExt ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
      (O n)) (O n) ((n : ℤ) - ((a : ℤ) - n))) =
      Nat.card {b // b ∈ C ∧ d b = n ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} := by
  by_cases hna : a ≤ 2 * n
  · obtain ⟨hf, hr⟩ := h.finrank_ext n C (2 * n - a)
    let e := intExtEquiv (k := k)
      ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj (O n)) (O n)
      (i := (n : ℤ) - ((a : ℤ) - n)) (m := 2 * n - a) (by omega)
    refine ⟨Module.Finite.equiv e.symm, (e.finrank_eq.trans hr).trans ?_⟩
    exact Nat.card_congr (Equiv.subtypeEquivRight fun b => by
      constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₁, h₂, by omega⟩)
  · have : Subsingleton (IntExt ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj
        (O n)) (O n) ((n : ℤ) - ((a : ℤ) - n))) :=
            ⟨fun _ _ => funext fun i => absurd i.2 (by omega)⟩
    refine ⟨inferInstance, Module.finrank_zero_of_subsingleton.trans ?_⟩
    have : IsEmpty {b // b ∈ C ∧ d b = n ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} :=
      ⟨fun b => by have := b.2.2.1; have := b.2.2.2; omega⟩
    exact (Nat.card_of_isEmpty).symm

section Functionals

variable (hO : ∀ n, HasPerfectTrace k (O n) (2 * n))

include h hO in
/-- The dimensions of the equivariant functionals of a closed union. -/
theorem finrank_equivariant (C : LowerSet Λ) (a n : ℕ) :
    FiniteDimensional k ((SupportDual.equivariantFunctor k (O n)
      (S.isClosed_closedUnion C).isLocallyClosed n ((a : ℤ) - n)).obj (O n)) ∧
    Module.finrank k ((SupportDual.equivariantFunctor k (O n)
      (S.isClosed_closedUnion C).isLocallyClosed n ((a : ℤ) - n)).obj (O n)) =
      Nat.card {b // b ∈ C ∧ d b = n ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} := by
  obtain ⟨τ, hτ⟩ := hO n
  obtain ⟨e, -⟩ := LanglandsSatake.exists_linearEquiv_equivariant_dual (M := O n)
    (S.isClosed_closedUnion C).isLocallyClosed ((a : ℤ) - n) τ hτ
  obtain ⟨hf, hr⟩ := h.finrank_intExt C a n
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (Subspace.dual_finrank_eq.trans hr)⟩

include h hO in
/-- The count of the functionals of a closed union. -/
theorem finrank_pi (C : LowerSet Λ) (a : ℕ) {V : ModuleCat.{u} k}
    (hV : V = ModuleCat.of k (∀ n : ℕ, (SupportDual.equivariantFunctor k (O n)
      (S.isClosed_closedUnion C).isLocallyClosed n ((a : ℤ) - n)).obj (O n))) :
    FiniteDimensional k V ∧
      Module.finrank k V = Nat.card {b // b ∈ C ∧ (a : ℤ) = 2 * ((d b : ℤ) - m b)} := by
  subst hV
  exact finrank_pi_of_card (h.finrank_equivariant hO C a)

end Functionals

include h in
/-- A map out of the extensions with supports in a closed union is zero if it vanishes on those
from closed unions that cover it. -/
theorem eq_zero_of_forall_restr (n : ℕ) {C : LowerSet Λ} {ι : Type*} (E : ι → LowerSet Λ)
    (hE : ∀ i, E i ≤ C) (hcov : ∀ b ∈ C, ∃ i, b ∈ E i) {q : ℕ} {W : Type*} [AddCommGroup W]
    (φ : Ext.{u} ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj (O n)) (O n) q →+ W)
    (hφ : ∀ i y, φ ((Ext.mk₀ (S.restr (O n) (hE i))).comp y (zero_add q)) = 0) : φ = 0 :=
  (S.toExtStratification (O n)).eq_zero_of_forall_restr (O n) 0 C
    (fun b _ => (S.toExtStratification (O n)).subsingleton_stratum_of_odd (O n)
      (h.subsingleton_stratum n) b) E hE hcov φ hφ

include h in
/-- Functionals of a closed union are detected on closed unions that cover it. -/
theorem eq_zero_of_equivariantMap {C : LowerSet Λ} {ι : Type*} (E : ι → LowerSet Λ)
    (hE : ∀ i, E i ≤ C) (hcov : ∀ b ∈ C, ∃ i, b ∈ E i)
    (η : ∀ i, extendByZero (R := R) (S.isClosed_closedUnion C).isLocallyClosed ⟶
      extendByZero (S.isClosed_closedUnion (E i)).isLocallyClosed)
    (hη : ∀ i n, IsCanonical ((η i).app (O n))) {a n : ℕ}
    (x : (SupportDual.equivariantFunctor k (O n)
      (S.isClosed_closedUnion C).isLocallyClosed n ((a : ℤ) - n)).obj (O n))
    (hx : ∀ i, ((SupportDual.equivariantMap (k := k) (O n) (η i) n ((a : ℤ) - n)).app
      (O n)).hom x = 0) : x = 0 := by
  refine Subtype.ext (LinearMap.ext fun b => ?_)
  by_cases hna : a ≤ 2 * n
  swap
  · obtain rfl : b = 0 := funext fun i => absurd i.2 (by omega)
    exact map_zero _
  have hq : ((2 * n - a : ℕ) : ℤ) = (n : ℤ) - ((a : ℤ) - n) := by omega
  let e := intExtEquiv (k := k)
    ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj (O n)) (O n) hq
  have hφ := h.eq_zero_of_forall_restr n E hE hcov
    (x.1.toAddMonoidHom.comp e.symm.toAddEquiv.toAddMonoidHom) fun i y => by
      have hr : (η i).app (O n) = S.restr (O n) (hE i) := (hη i n).eq (S.isCanonical_restr _ (hE i))
      have h := precomp_intExtEquiv_symm (R := k) ((η i).app (O n)) (Y := O n) hq y
      rw [hr] at h
      refine (congrArg x.1 h.symm).trans ?_
      rw [← hr]
      exact LinearMap.congr_fun (congrArg Subtype.val (hx i)) _
  have h := DFunLike.congr_fun hφ (e b)
  exact (congrArg x.1 (e.symm_apply_apply b)).symm.trans h

end HasCellClasses

end SatakePackage.SatakeTheory

end
