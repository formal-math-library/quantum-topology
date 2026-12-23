import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Actions of the multiplicative group on points of prestacks

The multiplicative group acts on a point of a prestack if units act on the maps out of the point,
compatibly with composition. Functions and lines at the point are then sums of parts of weights, and
the action passes to localisations and, after doubling the weights, to a square root of a line.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.Scaling`: the actions.
* `DerivedGeometry.ClassicalPrestack.Scaling.functionWeight`: the functions of a weight.
* `DerivedGeometry.ClassicalPrestack.Scaling.lineWeight`: the elements of a weight of a line.
* `DerivedGeometry.ClassicalPrestack.Scaling.Commutes`: actions that commute.

## Main results

* `DerivedGeometry.ClassicalPrestack.Scaling.iSup_functionWeight`,
  `DerivedGeometry.ClassicalPrestack.Scaling.iSup_lineWeight`: **sums of parts of weights**.
* `DerivedGeometry.ClassicalPrestack.Scaling.exists_mem_functionWeight_zero`: functions of weight
  zero separate stable ideals.
* `DerivedGeometry.ClassicalPrestack.Scaling.exists_localization`,
  `DerivedGeometry.ClassicalPrestack.Scaling.exists_ofRoot`: localisations and square roots.
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement TensorProduct
open scoped LaurentPolynomial

/-- If all values of a polynomial in units of an infinite field lie in a subspace, so do its
coefficients. -/
theorem Submodule.mem_of_sum_zpow_smul_mem {k V : Type*} [Field k] [Infinite k] [AddCommGroup V]
    [Module k V] (P : Submodule k V) {f : ℤ →₀ V}
    (h : ∀ a : kˣ, (f.sum fun n v => (↑(a ^ n) : k) • v) ∈ P) (n : ℤ) : f n ∈ P := by
  by_contra hn
  obtain ⟨φ, hφ, hP⟩ := P.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let p : k[T;T⁻¹] := .ofCoeff (f.mapRange φ (map_zero φ))
  have hp (a : kˣ) : LaurentPolynomial.eval₂ (RingHom.id k) a p = 0 := by
    rw [← p.sum_coeff_single, map_finsuppSum, Finsupp.sum_mapRange_index fun n => by simp]
    refine (Finsupp.sum_congr fun n _ => ?_).trans
      ((map_finsuppSum φ f fun n v => (↑(a ^ n) : k) • v).symm.trans
        ((Submodule.eq_bot_iff _).1 hP _ (Submodule.mem_map_of_mem (h a))))
    rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.eval₂_C_mul_T, map_smul, smul_eq_mul,
      mul_comm, RingHom.id_apply]
  obtain ⟨N, q, hq⟩ := p.exists_T_pow
  have hq0 : q = 0 := by
    refine q.eq_zero_of_infinite_isRoot ((Set.finite_singleton 0).infinite_compl.mono
      fun a ha => ?_)
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id k) (Units.mk0 a ha)) hq
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, hp, zero_mul] at h1
    exact h1
  have hp0 : p = 0 := by
    rw [hq0, map_zero] at hq
    exact ((LaurentPolynomial.isUnit_T _).mul_left_eq_zero.1 hq.symm)
  exact hφ (DFunLike.congr_fun (congrArg AddMonoidAlgebra.coeff hp0) n)

/-- Maps out of a square root of a line are determined by their value at a generator. -/
theorem LanglandsStatement.SquareRootPoint.hom_ext_of_span {k : Type u} [CommRing k]
    {X : DerivedGeometry.ClassicalPrestack k} {L : StackLine X} {P Q : SquareRootPoint L}
    {e : P.root} (he : Submodule.span (X.p.obj P.point) {e} = ⊤) {f g : P ⟶ Q}
    (h : f.point = g.point) (h' : f.root e = g.root e) : f = g := by
  refine SquareRootPoint.Hom.ext h (AddMonoidHom.ext fun x => ?_)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top (x := x))
  rw [f.root_smul, g.root_smul, h, h']

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- Over each point there is its product with the multiplicative group, and the elements of lines
there are Laurent polynomials. -/
theorem exists_laurent (y : X.obj) : ∃ (y' : X.obj) (j : y ⟶ y') (t : (X.p.obj y')ˣ),
    (∀ ⦃z : X.obj⦄ (a : (X.p.obj z)ˣ) (g : y ⟶ z), ∃ χ : y' ⟶ z,
      j ≫ χ = g ∧ (X.p.map χ).hom t = a) ∧
    ∀ L : StackLine X, Function.Bijective fun f : ℤ →₀ L.module y =>
      f.sum fun n x => (↑(t ^ n) : X.p.obj y') • L.map j x := by
  let A := X.p.obj y
  obtain ⟨y', j, e, hj⟩ := X.exists_lift_iso y (S := CommAlgCat.of k A[T;T⁻¹])
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A A[T;T⁻¹]))
  let E : A[T;T⁻¹] ≃ₐ[k] X.p.obj y' := CommAlgCat.algEquivOfIso e
  have hjE (r : A) : (X.p.map j).hom r = E (algebraMap A _ r) :=
    congrArg (fun f => f.hom r) hj
  let T : Multiplicative ℤ →* (X.p.obj y')ˣ :=
    ((E : A[T;T⁻¹] →* X.p.obj y').comp (AddMonoidAlgebra.of A ℤ)).toHomUnits
  refine ⟨y', j, T (.ofAdd 1), fun z a g => ?_, fun L => ?_⟩
  · let ev : A[T;T⁻¹] →ₐ[k] X.p.obj z :=
      { LaurentPolynomial.eval₂ (X.p.map g).hom.toRingHom a with
        commutes' := fun c => by
          refine (LaurentPolynomial.eval₂_C _ _ _).trans ?_
          exact (X.p.map g).hom.commutes c }
    obtain ⟨χ, hχ, h⟩ := X.exists_factor j g (e.inv ≫ CommAlgCat.ofHom ev) (by
      rw [hj, Category.assoc, e.hom_inv_id_assoc]
      ext r
      exact (LaurentPolynomial.eval₂_C _ _ _).symm)
    refine ⟨χ, h, ?_⟩
    rw [hχ]
    refine (congrArg ev (E.symm_apply_apply (LaurentPolynomial.T 1))).trans ?_
    refine (LaurentPolynomial.eval₂_T _ _ 1).trans ?_
    rw [zpow_one]
  · let σ : A →+* X.p.obj y' := (X.p.map j).hom.toRingHom
    let _ : Algebra A (X.p.obj y') := σ.toAlgebra
    let _ : Module A (L.module y') := Module.compHom _ σ
    have : IsScalarTower A (X.p.obj y') (L.module y') := .of_algebraMap_smul fun _ _ => rfl
    let l : L.module y →ₗ[A] L.module y' :=
      { toFun := L.map j, map_add' := (L.map j).map_add, map_smul' := L.map_smul j }
    have hl : Function.Bijective (l.liftBaseChange (X.p.obj y')) :=
      Module.Invertible.bijective_of_surjective (LinearMap.range_eq_top.1 (top_unique
        (L.span_range_map j ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun x =>
          ⟨1 ⊗ₜ x, by simp [l]⟩))))
    let b : Module.Basis ℤ A (X.p.obj y') := (AddMonoidAlgebra.basis ℤ A).map
      { E with
        map_smul' := fun r x => by
          change E (r • x) = (X.p.map j).hom r * E x
          rw [hjE, ← map_mul, Algebra.smul_def] }
    have hb (n : ℤ) : b n = ↑(T (.ofAdd 1) ^ n) := by
      rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
      rfl
    have h1 := hl.comp (equivFinsuppOfBasisLeft (N := L.module y) b).symm.bijective
    convert h1 using 2 with f
    simp [hb, map_finsuppSum, l]

/-- An action of the multiplicative group on the maps out of a point. -/
structure Scaling (w : X.obj) where
  /-- The action of a unit. -/
  smul : ∀ ⦃y : X.obj⦄, (X.p.obj y)ˣ → (w ⟶ y) → (w ⟶ y)
  protected one_smul : ∀ ⦃y : X.obj⦄ (g : w ⟶ y), smul 1 g = g
  protected mul_smul : ∀ ⦃y : X.obj⦄ (a b : (X.p.obj y)ˣ) (g : w ⟶ y),
    smul (a * b) g = smul a (smul b g)
  smul_comp : ∀ ⦃y z : X.obj⦄ (a : (X.p.obj y)ˣ) (g : w ⟶ y) (h : y ⟶ z),
    smul a g ≫ h = smul (Units.map (X.p.map h).hom a) (g ≫ h)

namespace Scaling

variable {w : X.obj} (s : Scaling w)

/-- The functions of a weight. -/
def functionWeight (n : ℤ) : Submodule k (X.p.obj w) where
  carrier := {r | ∀ ⦃y : X.obj⦄ (a : (X.p.obj y)ˣ) (g : w ⟶ y),
    (X.p.map (s.smul a g)).hom r = ↑(a ^ n) * (X.p.map g).hom r}
  add_mem' hr hr' _ a g := by rw [map_add, map_add, hr a g, hr' a g, mul_add]
  zero_mem' _ a g := by rw [map_zero, map_zero, mul_zero]
  smul_mem' c r hr _ a g := by rw [map_smul, map_smul, hr a g, mul_smul_comm]

/-- The elements of a weight of a line. -/
def lineWeight (L : StackLine X) (n : ℤ) : AddSubgroup (L.module w) where
  carrier := {l | ∀ ⦃y : X.obj⦄ (a : (X.p.obj y)ˣ) (g : w ⟶ y),
    L.map (s.smul a g) l = (↑(a ^ n) : X.p.obj y) • L.map g l}
  add_mem' hr hr' _ a g := by rw [map_add, map_add, hr a g, hr' a g, smul_add]
  zero_mem' _ a g := by rw [map_zero, map_zero, smul_zero]
  neg_mem' hr _ a g := by rw [map_neg, map_neg, hr a g, smul_neg]

/-- Elements of lines are sums of elements of weights. -/
theorem exists_sum_eq (L : StackLine X) (l : L.module w) : ∃ f : ℤ →₀ L.module w,
    (∀ n, f n ∈ s.lineWeight L n) ∧ (f.sum fun _ x => x) = l := by
  obtain ⟨b, m, τ, hb, hbL⟩ := X.exists_laurent w
  obtain ⟨f, hf⟩ := (hbL L).2 (L.map (s.smul τ m) l)
  have key ⦃y : X.obj⦄ (a : (X.p.obj y)ˣ) (g : w ⟶ y) :
      L.map (s.smul a g) l = f.sum fun n x => (↑(a ^ n) : X.p.obj y) • L.map g x := by
    obtain ⟨χ, rfl, h⟩ := hb a g
    obtain rfl : Units.map (X.p.map χ).hom τ = a := Units.ext h
    rw [← s.smul_comp, L.map_comp, ← hf, map_finsuppSum]
    refine Finsupp.sum_congr fun n _ => ?_
    rw [L.map_smul, L.map_comp, ← map_zpow]
    rfl
  refine ⟨f, fun n y a g => ?_, ?_⟩
  · obtain ⟨y', j, t, -, ht⟩ := X.exists_laurent y
    have h1 (φ : ℤ → L.module w →+ L.module y) : ∀ n, φ n (f n) ≠ 0 → n ∈ f.support :=
      fun n h => Finsupp.mem_support_iff.2 fun h0 => h (by rw [h0, map_zero])
    refine DFunLike.congr_fun ((ht L).1 (a₁ := .onFinset _ _ (h1 fun _ => L.map (s.smul a g)))
      (a₂ := .onFinset _ _ (h1 fun n =>
        (DistribSMul.toAddMonoidHom _ (↑(a ^ n) : X.p.obj y)).comp (L.map g))) ?_) n
    have h2 := (key t (s.smul a g ≫ j)).symm.trans <| (congrArg (L.map · l) <|
      (congrArg (s.smul t) (s.smul_comp a g j)).trans (s.mul_smul _ _ _).symm).trans (key _ _)
    simp only [Finsupp.sum, L.map_comp, mul_zpow, ← map_zpow] at h2
    simp only [smul_zero, map_zero, implies_true, Finsupp.onFinset_sum, AddMonoidHom.comp_apply,
      DistribSMul.toAddMonoidHom_apply, L.map_smul, smul_smul]
    exact h2
  · have h1 := key 1 (𝟙 w)
    rw [s.one_smul, L.map_id] at h1
    rw [h1]
    simp [L.map_id]

/-- **The elements of a line are sums of elements of weights.** -/
theorem iSup_lineWeight (L : StackLine X) : ⨆ n, s.lineWeight L n = ⊤ := by
  refine (AddSubgroup.eq_top_iff' _).2 fun l => ?_
  obtain ⟨f, hf, rfl⟩ := s.exists_sum_eq L l
  exact sum_mem fun n _ => AddSubgroup.mem_iSup_of_mem n (hf n)

/-- **Functions are sums of functions of weights.** -/
theorem iSup_functionWeight : ⨆ n, s.functionWeight n = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun r => ?_
  obtain ⟨f, hf, rfl⟩ := s.exists_sum_eq (.trivial X) r
  exact sum_mem fun n _ => Submodule.mem_iSup_of_mem n (hf n)

/-- The parts of weights are unique. -/
theorem eq_of_sum_eq {L : StackLine X} {f f' : ℤ →₀ L.module w} (hf : ∀ n, f n ∈ s.lineWeight L n)
    (hf' : ∀ n, f' n ∈ s.lineWeight L n) (h : (f.sum fun _ x => x) = f'.sum fun _ x => x) :
    f = f' := by
  obtain ⟨b, m, τ, -, hb⟩ := X.exists_laurent w
  refine (hb L).1 ?_
  have h1 := congrArg (L.map (s.smul τ m)) h
  rw [map_finsuppSum, map_finsuppSum] at h1
  refine (Finsupp.sum_congr fun n _ => ?_).trans (h1.trans (Finsupp.sum_congr fun n _ => ?_))
  exacts [(hf n τ m).symm, hf' n τ m]

/-- Two actions commute. -/
def Commutes (s s' : Scaling w) : Prop :=
  ∀ ⦃y : X.obj⦄ (a b : (X.p.obj y)ˣ) (g : w ⟶ y), s.smul a (s'.smul b g) = s'.smul b (s.smul a g)

/-- Actions of the multiplicative group commute with themselves. -/
theorem Commutes.refl : s.Commutes s := fun y a b g => by
  rw [← s.mul_smul, mul_comm, s.mul_smul]

/-- Actions commute if they are restrictions of such actions along an epimorphism. -/
theorem Commutes.of_epi {s t : Scaling w} (h : s.Commutes t) {w' : X.obj} {s' t' : Scaling w'}
    (m : w ⟶ w') [Epi m]
    (hs : ∀ ⦃y : X.obj⦄ (a : (X.p.obj y)ˣ) (g : w' ⟶ y), m ≫ s'.smul a g = s.smul a (m ≫ g))
    (ht : ∀ ⦃y : X.obj⦄ (a : (X.p.obj y)ˣ) (g : w' ⟶ y), m ≫ t'.smul a g = t.smul a (m ≫ g)) :
    s'.Commutes t' := fun y a b g => (cancel_epi m).1 <| by
  rw [hs, ht, ht, hs, h]

/-- The parts of an element of a line keep its weight for actions that commute. -/
theorem Commutes.mem_lineWeight {s s' : Scaling w} (h : s.Commutes s') {L : StackLine X}
    {f : ℤ →₀ L.module w} (hf : ∀ m, f m ∈ s.lineWeight L m) {n : ℤ}
    (hn : (f.sum fun _ x => x) ∈ s'.lineWeight L n) (m : ℤ) : f m ∈ s'.lineWeight L n := by
  intro y a g
  obtain ⟨y', j, t, -, ht⟩ := X.exists_laurent y
  have key (g' : w ⟶ y') : L.map (s.smul t g') (f.sum fun _ x => x) =
      f.sum fun m x => (↑(t ^ m) : X.p.obj y') • L.map g' x := by
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun m _ => hf m t g'
  have h1 (φ : L.module w →+ L.module y) (m : ℤ) (h : φ (f m) ≠ 0) : m ∈ f.support :=
    Finsupp.mem_support_iff.2 fun h0 => h (by rw [h0, map_zero])
  refine DFunLike.congr_fun ((ht L).1 (a₁ := .onFinset _ _ (h1 (L.map (s'.smul a g))))
    (a₂ := .onFinset _ _ (h1 ((DistribSMul.toAddMonoidHom _ (↑(a ^ n) : X.p.obj y)).comp
      (L.map g)))) ?_) m
  have h2 := (key (s'.smul a g ≫ j)).symm.trans <| (congrArg (L.map · _) <|
    (congrArg (s.smul t) (s'.smul_comp a g j)).trans (h _ _ _)).trans <| (hn _ _).trans
      (congrArg (_ • ·) (key _))
  simp only [Finsupp.sum, L.map_comp, ← map_zpow, Finset.smul_sum] at h2
  simp only [smul_zero, map_zero, implies_true, Finsupp.onFinset_sum, AddMonoidHom.comp_apply,
    DistribSMul.toAddMonoidHom_apply, L.map_smul]
  refine h2.trans (Finset.sum_congr rfl fun m _ => ?_)
  exact smul_comm _ _ _

/-- Ideals that are stable under the numbers contain the parts of weights of their elements: an
element of one that is one modulo the other may be replaced by its part of weight zero. -/
theorem exists_mem_functionWeight_zero [Infinite k] {J I : Ideal (X.p.obj w)}
    (hJ : ∀ a : kˣ, ∀ r ∈ J,
      (X.p.map (s.smul (Units.map (algebraMap k (X.p.obj w)) a) (𝟙 w))).hom r ∈ J)
    {S : Set (X.p.obj w)} (hS : ∀ r ∈ S, ∃ n, r ∈ s.functionWeight n) (hI : Ideal.span S = I)
    {r : X.p.obj w} (hr : r ∈ J) (hrI : r - 1 ∈ I) : ∃ f ∈ J, f ∈ s.functionWeight 0 ∧ f - 1 ∈ I ∧
      ∀ s' : Scaling w, s.Commutes s' → ∀ n, r ∈ s'.functionWeight n → f ∈ s'.functionWeight n := by
  have hmul {m n : ℤ} {x y : X.p.obj w} (hx : x ∈ s.functionWeight m)
      (hy : y ∈ s.functionWeight n) : x * y ∈ s.functionWeight (m + n) := fun z a g => by
    rw [map_mul, hx a g, hy a g, zpow_add, Units.val_mul, map_mul, mul_mul_mul_comm]
  have htop (r : X.p.obj w) : r ∈ ⨆ n, s.functionWeight n := s.iSup_functionWeight ▸ trivial
  have h1 : J.restrictScalars k ≤ ⨆ n, J.restrictScalars k ⊓ s.functionWeight n := fun r hr => by
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (htop r)
    refine sum_mem fun n _ => Submodule.mem_iSup_of_mem n
      ⟨(J.restrictScalars k).mem_of_sum_zpow_smul_mem (fun a => ?_) n, hf n⟩
    have h1 := hJ a _ hr
    rw [map_finsuppSum] at h1
    refine (congrArg (· ∈ J) (Finsupp.sum_congr fun n _ => ?_)).mp h1
    rw [hf n, X.p.map_id, Algebra.smul_def, ← map_zpow]
    rfl
  have h2 : I.restrictScalars k ≤ ⨆ n, I.restrictScalars k ⊓ s.functionWeight n := fun r hr => by
    subst hI
    induction (show r ∈ Ideal.span S from hr) using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, hn⟩ := hS x hx
      exact Submodule.mem_iSup_of_mem n ⟨Ideal.subset_span hx, hn⟩
    | zero => exact zero_mem _
    | add x y hx hy h h' => exact add_mem (h hx) (h' hy)
    | smul a x hx h =>
      refine Submodule.iSup_induction _ (motive := fun x => a • x ∈ _) (h hx) (fun n x hx => ?_)
        (by simp) fun x y hx hy => by rw [smul_add]; exact add_mem hx hy
      exact Submodule.iSup_induction _ (motive := fun a => a • x ∈ _) (htop a)
        (fun m a ha => Submodule.mem_iSup_of_mem (m + n)
          ⟨Ideal.mul_mem_left _ a hx.1, hmul ha hx.2⟩)
        (by simp) fun a b ha hb => by rw [add_smul]; exact add_mem ha hb
  obtain ⟨f, hf, hfr⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (h1 hr)
  obtain ⟨f', hf', hfr'⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (h2 hrI)
  have h3 (n : ℤ) : Finsupp.single 0 1 n ∈ s.functionWeight n := by
    obtain rfl | hn := eq_or_ne n 0
    · exact fun y a g => by simp
    · rw [Finsupp.single_eq_of_ne hn]
      exact zero_mem _
  have h4 : f = f' + Finsupp.single 0 1 := s.eq_of_sum_eq (L := .trivial X) (fun n => (hf n).2)
    (fun n => add_mem (hf' n).2 (h3 n)) <| hfr.trans <| (sub_add_cancel r 1).symm.trans <|
      (congrArg₂ (· + ·) hfr'.symm (Finsupp.sum_single_index (h := fun _ x => x) rfl).symm).trans
        (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).symm
  refine ⟨f 0, (hf 0).1, (hf 0).2, ?_, fun s' h n hn => h.mem_lineWeight (L := .trivial X)
    (fun m => (hf m).2) (by exact hfr ▸ hn) 0⟩
  have h5 : f 0 = f' 0 + 1 := (DFunLike.congr_fun h4 0).trans
    (congrArg (f' 0 + ·) Finsupp.single_eq_same)
  rw [h5, add_sub_cancel_right]
  exact (hf' 0).1

/-- **Functions of weight zero for several actions that commute** separate stable ideals. -/
theorem exists_forall_mem_functionWeight_zero [Infinite k] {ι : Type*} [Finite ι]
    {s : ι → Scaling w} (hs : ∀ i j, (s i).Commutes (s j)) {J I : Ideal (X.p.obj w)}
    (hJ : ∀ i, ∀ a : kˣ, ∀ r ∈ J,
      (X.p.map ((s i).smul (Units.map (algebraMap k (X.p.obj w)) a) (𝟙 w))).hom r ∈ J)
    {S : Set (X.p.obj w)} (hS : ∀ i, ∀ r ∈ S, ∃ n, r ∈ (s i).functionWeight n)
    (hI : Ideal.span S = I) {r : X.p.obj w} (hr : r ∈ J) (hrI : r - 1 ∈ I) :
    ∃ f ∈ J, (∀ i, f ∈ (s i).functionWeight 0) ∧ f - 1 ∈ I := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ t : Finset ι, ∃ f ∈ J, (∀ i ∈ t, f ∈ (s i).functionWeight 0) ∧ f - 1 ∈ I by
    simpa using h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨r, hr, by simp, hrI⟩
  | insert i t _ ih =>
    obtain ⟨f, hf, hft, hfI⟩ := ih
    obtain ⟨g, hg, hgi, hgI, h⟩ := (s i).exists_mem_functionWeight_zero (hJ i) (hS i) hI hf hfI
    exact ⟨g, hg, Finset.forall_mem_insert _ _ _ |>.2 ⟨hgi, fun j hj => h _ (hs i j) 0 (hft j hj)⟩,
      hgI⟩

/-- Restrictions to open sets where a function does not vanish are epimorphisms. -/
theorem epi_of_isLocalization {f : X.p.obj w} {w' : X.obj} (m : w ⟶ w')
    (hm : letI := (X.p.map m).hom.toRingHom.toAlgebra; IsLocalization.Away f (X.p.obj w')) :
    Epi m where
  left_cancellation {y} g g' h := by
    let _ := (X.p.map m).hom.toRingHom.toAlgebra
    refine X.hom_ext_of_factor m ?_ h
    ext r
    have h1 : ((X.p.map g).hom.toRingHom).comp (algebraMap (X.p.obj w) (X.p.obj w')) =
        ((X.p.map g').hom.toRingHom).comp (algebraMap (X.p.obj w) (X.p.obj w')) := by
      have h2 := congrArg X.p.map h
      rw [X.p.map_comp, X.p.map_comp] at h2
      exact congrArg (fun f => f.hom.toRingHom) h2
    exact congrArg (· r) (IsLocalization.ringHom_ext (Submonoid.powers f) h1)

/-- **The action passes to localisations** at functions of weight zero. -/
theorem exists_localization {f : X.p.obj w} (hf : f ∈ s.functionWeight 0) {w' : X.obj} (m : w ⟶ w')
    (hm : letI := (X.p.map m).hom.toRingHom.toAlgebra; IsLocalization.Away f (X.p.obj w')) :
    ∃ s' : Scaling w', ∀ ⦃y : X.obj⦄ (a : (X.p.obj y)ˣ) (g : w' ⟶ y),
      m ≫ s'.smul a g = s.smul a (m ≫ g) := by
  have : Epi m := epi_of_isLocalization m hm
  let _ := (X.p.map m).hom.toRingHom.toAlgebra
  have hex ⦃y : X.obj⦄ (a : (X.p.obj y)ˣ) (g : w' ⟶ y) : ∃ g', m ≫ g' = s.smul a (m ≫ g) := by
    have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
      .of_algebraMap_eq fun c => ((X.p.map m).hom.commutes c).symm
    have hu (r : Submonoid.powers f) : IsUnit ((X.p.map (s.smul a (m ≫ g))).hom r) := by
      obtain ⟨_, n, rfl⟩ := r
      rw [map_pow, hf, zpow_zero, Units.val_one, one_mul, X.p.map_comp]
      exact ((IsLocalization.Away.algebraMap_isUnit (S := X.p.obj w') f).map (X.p.map g).hom).pow n
    refine (X.exists_factor m (s.smul a (m ≫ g))
      (CommAlgCat.ofHom (IsLocalization.liftAlgHom hu)) ?_).imp fun _ h => h.2
    ext r
    exact (IsLocalization.lift_eq hu r).symm
  choose ρ hρ using hex
  refine ⟨⟨ρ, fun y g => (cancel_epi m).1 ?_, fun y a b g => (cancel_epi m).1 ?_,
    fun y z a g h => (cancel_epi m).1 ?_⟩, hρ⟩
  · rw [hρ, s.one_smul]
  · rw [hρ, hρ, hρ, s.mul_smul]
  · rw [hρ, ← Category.assoc, hρ, s.smul_comp, Category.assoc]

/-- Maps that commute with actions keep the weights of functions. -/
theorem map_mem_functionWeight {s : Scaling w} {w' : X.obj} {s' : Scaling w'} {m : w ⟶ w'}
    (h : ∀ ⦃y : X.obj⦄ (a : (X.p.obj y)ˣ) (g : w' ⟶ y), m ≫ s'.smul a g = s.smul a (m ≫ g)) {n : ℤ}
    {r : X.p.obj w} (hr : r ∈ s.functionWeight n) : (X.p.map m).hom r ∈ s'.functionWeight n := by
  intro y a g
  have h1 := hr a (m ≫ g)
  rw [← h, Functor.map_comp, Functor.map_comp] at h1
  exact h1

/-- **An action of the multiplicative group gives one on a square root of a line** by the squares of
numbers, if the root has a generator whose square has a weight. -/
theorem exists_ofRoot {L : StackLine X} {Q : SquareRootPoint L} (s : Scaling Q.point) {e : Q.root}
    (he : Submodule.span (X.p.obj Q.point) {e} = ⊤) {n : ℤ}
    (hn : Q.square e e ∈ s.lineWeight L n) :
    ∃ s' : Scaling (X := squareRootGerbe L) Q,
      ∀ ⦃y : SquareRootPoint L⦄ (a : (X.p.obj y.point)ˣ) (g : Q ⟶ y),
        SquareRootPoint.Hom.point (s'.smul a g) = s.smul (a ^ 2) g.point ∧
          SquareRootPoint.Hom.root (s'.smul a g) e = (↑(a ^ n) : X.p.obj y.point) • g.root e := by
  obtain ⟨E, hE⟩ : ∃ E : X.p.obj Q.point ≃ₗ[X.p.obj Q.point] Q.root, E 1 = e :=
    ⟨.ofBijective (LinearMap.toSpanSingleton (X.p.obj Q.point) Q.root e)
      (Module.Invertible.bijective_of_surjective
        (LinearMap.range_eq_top.1 (by rw [LinearMap.range_toSpanSingleton, he]))), one_smul _ e⟩
  have hc (x : Q.root) : E.symm x • e = x := by rw [← hE, ← map_smul]; simp
  have hroot ⦃y : SquareRootPoint L⦄ (g : Q ⟶ y) (x : Q.root) :
      g.root x = (X.p.map g.point).hom (E.symm x) • g.root e := by
    rw [← g.root_smul, hc]
  have hE' : E.symm e = 1 := by rw [← hE, E.symm_apply_apply]
  let ρ ⦃y : SquareRootPoint L⦄ (a : (X.p.obj y.point)ˣ) (g : Q ⟶ y) : Q ⟶ y :=
    { point := s.smul (a ^ 2) g.point
      root := .mk' (fun x => (X.p.map (s.smul (a ^ 2) g.point)).hom (E.symm x) •
        (↑(a ^ n) : X.p.obj y.point) • g.root e) fun x x' => by rw [map_add, map_add, add_smul]
      root_smul := fun r x => by
        simp only [AddMonoidHom.mk'_apply, map_smul, smul_eq_mul, map_mul, mul_smul]
      span_range_root := by
        refine top_unique (g.span_range_root ▸ Submodule.span_le.2 ?_)
        rintro _ ⟨x, rfl⟩
        refine (hroot g x).symm ▸ Submodule.smul_mem _ _ ?_
        refine (Submodule.smul_mem_iff_of_isUnit _ (a ^ n).isUnit).1 (Submodule.subset_span ⟨e, ?_⟩)
        simp only [AddMonoidHom.mk'_apply, hE', map_one, one_smul]
      map_square := fun x x' => by
        rw [← hc x, ← hc x']
        simp only [AddMonoidHom.mk'_apply, map_smul, LinearMap.smul_apply, L.map_smul,
          hn (a ^ 2) g.point, g.map_square, smul_smul, hE', smul_eq_mul, mul_one]
        rw [map_mul, pow_two, mul_zpow, Units.val_mul, mul_mul_mul_comm] }
  have hρ ⦃y : SquareRootPoint L⦄ (a : (X.p.obj y.point)ˣ) (g : Q ⟶ y) :
      (ρ a g).root e = (↑(a ^ n) : X.p.obj y.point) • g.root e := by
    simp only [ρ, AddMonoidHom.mk'_apply, hE', map_one, one_smul]
  have h1 (y : SquareRootPoint L) (g : Q ⟶ y) : ρ 1 g = g :=
    SquareRootPoint.hom_ext_of_span he
      ((congrArg (s.smul · g.point) (one_pow 2)).trans (s.one_smul g.point)) <| by
        rw [hρ, one_zpow, Units.val_one, one_smul]
  have h2 (y : SquareRootPoint L) (a b : (X.p.obj y.point)ˣ) (g : Q ⟶ y) :
      ρ (a * b) g = ρ a (ρ b g) :=
    SquareRootPoint.hom_ext_of_span he
      ((congrArg (s.smul · g.point) (mul_pow a b 2)).trans (s.mul_smul _ _ g.point)) <| by
        rw [hρ, hρ, hρ, smul_smul, ← Units.val_mul, ← mul_zpow]
  have h3 (y z : SquareRootPoint L) (a : (X.p.obj y.point)ˣ) (g : Q ⟶ y) (h : y ⟶ z) :
      ρ a g ≫ h = ρ (Units.map (X.p.map h.point).hom a) (g ≫ h) :=
    SquareRootPoint.hom_ext_of_span he ((s.smul_comp (a ^ 2) g.point h.point).trans
      (congrArg (s.smul · (g.point ≫ h.point)) (map_pow _ a 2))) <| by
        rw [hρ, SquareRootPoint.comp_root, SquareRootPoint.comp_root, hρ, h.root_smul, ← map_zpow]
        rfl
  exact ⟨⟨ρ, h1, h2, h3⟩, fun y a g => ⟨rfl, hρ a g⟩⟩

/-- Functions have twice the weight for an action on a square root by the squares of numbers. -/
theorem mem_functionWeight_two_mul {L : StackLine X} {Q : SquareRootPoint L} {s : Scaling Q.point}
    {s' : Scaling (X := squareRootGerbe L) Q}
    (h : ∀ ⦃y : SquareRootPoint L⦄ (a : (X.p.obj y.point)ˣ) (g : Q ⟶ y),
      SquareRootPoint.Hom.point (s'.smul a g) = s.smul (a ^ 2) g.point) {n : ℤ}
    {r : X.p.obj Q.point} (hr : r ∈ s.functionWeight n) : r ∈ s'.functionWeight (2 * n) := by
  intro y a g
  have h1 (v : (X.p.obj y.point)ˣ) : (v ^ 2) ^ n = v ^ (2 * n) := by rw [zpow_mul v, zpow_ofNat]
  exact (congrArg (fun p => (X.p.map p).hom r) (h a g)).trans ((hr (a ^ 2) g.point).trans
    (congrArg (fun v : (X.p.obj y.point)ˣ => v.1 * (X.p.map g.point).hom r) (h1 a)))

/-- A generator of a line that has a weight gives an action on the trivial square root. -/
theorem exists_ofGenerator {L : StackLine X} {n : ℤ} {l : L.module w} (hl : l ∈ s.lineWeight L n)
    (hspan : Submodule.span (X.p.obj w) {l} = ⊤) :
    ∃ s' : Scaling (X := squareRootGerbe L) (SquareRootPoint.ofGenerator w l hspan),
      ∀ ⦃y : SquareRootPoint L⦄ (a : (X.p.obj y.point)ˣ)
        (g : SquareRootPoint.ofGenerator w l hspan ⟶ y),
          (s'.smul a g).point = s.smul (a ^ 2) g.point := by
  obtain ⟨s', hs'⟩ := exists_ofRoot (Q := .ofGenerator w l hspan) s (e := (1 : X.p.obj w))
    Ideal.span_singleton_one (n := n) (Set.mem_of_eq_of_mem
      ((congrArg (· • l) (mul_one (1 : X.p.obj w))).trans (one_smul _ l)) hl)
  exact ⟨s', fun _ a g => (hs' a g).1⟩

end Scaling

end DerivedGeometry.ClassicalPrestack
