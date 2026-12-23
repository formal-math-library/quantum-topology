import Canon.Lemmas.ClassicalLanglands.Fourier.SpencerFrame
import Canon.Lemmas.SatakeTheory.VacuumChart.Scaling
import Mathlib.RingTheory.Prime

/-!
# Smooth charts around an affine space

An affine space maps to a prestack. A smooth chart of the prestack around it is a smooth point with
coordinates of integral weights; where the coordinates of weights that are not positive vanish the
chart is the affine space. The multiplicative group may act on the chart, for instance by multiples
of the weights.

A line has a generator of a weight near the affine space, as it has one there and the units of
Laurent polynomials are powers of the variable, up to constants. So the chart lifts to the gerbe of
square roots of the line, with the action.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.AffineSpaceChart`
* `DerivedGeometry.ClassicalPrestack.SliceChart`: charts on which the multiplicative group acts by
  multiples of the weights.

## Main results

* `DerivedGeometry.ClassicalPrestack.AffineSpaceChart.existsUnique_origin`: the origin.
* `DerivedGeometry.ClassicalPrestack.AffineSpaceChart.exists_of_away`: charts on open sets.
* `DerivedGeometry.ClassicalPrestack.AffineSpaceChart.exists_squareRootGerbe`: charts of the gerbe.
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement
open scoped LaurentPolynomial

/-- Units of Laurent polynomials over a domain are multiples of powers of the variable. -/
theorem LaurentPolynomial.exists_eq_C_mul_T_of_isUnit {R : Type*} [CommRing R] [IsDomain R]
    {p : R[T;T⁻¹]} (hp : IsUnit p) : ∃ (r : R) (n : ℤ), p = C r * T n := by
  obtain ⟨q, hq⟩ := hp.exists_right_inv
  obtain ⟨i, p', hp'⟩ := p.exists_T_pow
  obtain ⟨j, q', hq'⟩ := q.exists_T_pow
  have h : p' * q' = 1 * Polynomial.X ^ (i + j) := Polynomial.toLaurent_injective <| by
    rw [map_mul, hp', hq', one_mul, Polynomial.toLaurent_X_pow, mul_mul_mul_comm, hq, one_mul,
      ← T_add, Nat.cast_add]
  obtain ⟨i', j', b, c, -, hbc, rfl, -⟩ := mul_eq_mul_prime_pow Polynomial.prime_X h
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.1 (IsUnit.of_mul_eq_one c hbc.symm)
  refine ⟨r, i' - i, ?_⟩
  rw [Polynomial.toLaurent_C_mul_X_pow] at hp'
  rw [T_sub, ← mul_assoc, hp', mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]

namespace LanglandsStatement.StackLine

open DerivedGeometry

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} (L : StackLine X) {a b : X.obj}
  (g : a ⟶ b)

/-- Generators of lines stay generators. -/
theorem span_map {l : L.module a} (h : Submodule.span (X.p.obj a) {l} = ⊤) :
    Submodule.span (X.p.obj b) {L.map g l} = ⊤ := by
  refine top_unique (L.span_range_map g ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨z, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_top (x := z))
  rw [L.map_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Lines map onto their restrictions to closed subspaces. -/
theorem map_surjective (hg : Function.Surjective (X.p.map g).hom) :
    Function.Surjective (L.map g) := fun z => by
  have h : z ∈ Submodule.span (X.p.obj b) (Set.range (L.map g)) :=
    L.span_range_map g ▸ Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨r, rfl⟩ := hg r
    exact ⟨r • x, L.map_smul g r x⟩

end LanglandsStatement.StackLine

namespace DerivedGeometry.ClassicalPrestack.Scaling

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {w : X.obj} (s : Scaling w)

/-- An element of a line that generates it on a stable subspace has a part of a weight with the same
restriction. -/
theorem exists_mem_lineWeight_map_eq {L : StackLine X} {a : X.obj} [IsDomain (X.p.obj a)]
    (g : w ⟶ a) (hg : Function.Surjective (X.p.map g).hom)
    (hker : ∀ ⦃y : X.obj⦄ (u : (X.p.obj y)ˣ) (h : a ⟶ y) r, (X.p.map g).hom r = 0 →
      (X.p.map (s.smul u (g ≫ h))).hom r = 0)
    {l : L.module w} (h₀ : Submodule.span (X.p.obj a) {L.map g l} = ⊤) :
    ∃ n, ∃ l' ∈ s.lineWeight L n, L.map g l' = L.map g l ∧
      ∀ s' : Scaling w, s.Commutes s' → ∀ m, l ∈ s'.lineWeight L m → l' ∈ s'.lineWeight L m := by
  generalize hl : L.map g l = l₀ at h₀ ⊢
  obtain ⟨f, hf, rfl⟩ := s.exists_sum_eq L l
  let R := X.p.obj a
  obtain ⟨y, j, e, hj⟩ := X.exists_lift_iso a (S := CommAlgCat.of k R[T;T⁻¹])
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R R[T;T⁻¹]))
  let E : R[T;T⁻¹] ≃ₐ[k] X.p.obj y := CommAlgCat.algEquivOfIso e
  have hjE (r : R) : (X.p.map j).hom r = E (.C r) := congrArg (fun f => f.hom r) hj
  let τ : Multiplicative ℤ →* (X.p.obj y)ˣ :=
    ((E : R[T;T⁻¹] →* X.p.obj y).comp (AddMonoidAlgebra.of R ℤ)).toHomUnits
  let t := τ (.ofAdd 1)
  have ht (m : ℤ) : ↑(t ^ m) = E (.T m) := by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    rfl
  let α := AlgHom.liftOfSurjective (X.p.map g).hom hg (X.p.map (s.smul t (g ≫ j))).hom
    fun r hr => hker t j r hr
  obtain ⟨χ, -, hχ⟩ := X.exists_factor g (s.smul t (g ≫ j)) (CommAlgCat.ofHom α) (by
    ext r
    exact (AlgHom.liftOfSurjective_apply _ hg _ (fun r hr => hker t j r hr) r).symm)
  choose c hc using fun m => Submodule.mem_span_singleton.1
    (h₀ ▸ Submodule.mem_top (x := L.map g (f m)))
  let q : ℤ →₀ R := .onFinset f.support c fun m hm => by
    rw [Finsupp.mem_support_iff]
    intro h
    refine hm (smul_left_injective_of_span_eq_top h₀ ?_)
    rw [hc, h, map_zero, zero_smul]
  have hp : E (.ofCoeff q) • L.map j l₀ = L.map χ l₀ := by
    have h1 : L.map χ l₀ = L.map (s.smul t (g ≫ j)) (f.sum fun _ x => x) := by
      rw [← hχ, L.map_comp, hl]
    rw [h1, map_finsuppSum, ← AddMonoidAlgebra.sum_coeff_single (.ofCoeff q), map_finsuppSum,
      Finsupp.onFinset_sum _ fun _ => by simp, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Eq.trans ?_ (hf m t (g ≫ j)).symm
    rw [L.map_comp, ← hc, L.map_smul, smul_smul, hjE, ht, LaurentPolynomial.single_eq_C_mul_T,
      map_mul, mul_comm]
  have hu : IsUnit (AddMonoidAlgebra.ofCoeff q : R[T;T⁻¹]) := by
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1
      (L.span_map χ h₀ ▸ Submodule.mem_top (x := L.map j l₀))
    rw [← hp, smul_smul] at hd
    refine (MulEquiv.isUnit_map E).1 (IsUnit.of_mul_eq_one_right d
      (smul_left_injective_of_span_eq_top (L.span_map j h₀) ?_))
    rw [hd, one_smul]
  obtain ⟨r, n, hn⟩ := LaurentPolynomial.exists_eq_C_mul_T_of_isUnit hu
  have hq : q = .single n r := by
    rw [← LaurentPolynomial.single_eq_C_mul_T] at hn
    exact congrArg AddMonoidAlgebra.coeff hn
  refine ⟨n, f n, hf n, (hc n).symm.trans ?_, fun s' h m hm => h.mem_lineWeight hf hm n⟩
  have h1 : q.sum (fun _ r => r) • l₀ = l₀ := by
    conv_rhs => rw [← hl, map_finsuppSum]
    rw [Finsupp.onFinset_sum _ fun _ => rfl, Finset.sum_smul]
    exact Finset.sum_congr rfl fun m _ => hc m
  have h2 : c n = q.sum fun _ r => r := by
    rw [hq, Finsupp.sum_single_index rfl, ← Finsupp.single_eq_same (a := n) (b := r), ← hq]
    rfl
  rw [h2, h1]

/-- **Generators on stable subspaces** lift to elements of a weight. -/
theorem exists_mem_lineWeight_of_surjective {L : StackLine X} {a : X.obj} [IsDomain (X.p.obj a)]
    (g : w ⟶ a) (hg : Function.Surjective (X.p.map g).hom)
    (hker : ∀ ⦃y : X.obj⦄ (u : (X.p.obj y)ˣ) (h : a ⟶ y) r, (X.p.map g).hom r = 0 →
      (X.p.map (s.smul u (g ≫ h))).hom r = 0)
    {l₀ : L.module a} (h₀ : Submodule.span (X.p.obj a) {l₀} = ⊤) :
    ∃ n, ∃ l ∈ s.lineWeight L n, L.map g l = l₀ := by
  obtain ⟨l, rfl⟩ := L.map_surjective g hg l₀
  obtain ⟨n, l', hl', h, -⟩ := s.exists_mem_lineWeight_map_eq g hg hker h₀
  exact ⟨n, l', hl', h⟩

/-- Generators on stable subspaces lift to elements that have weights for several actions. -/
theorem exists_forall_mem_lineWeight {ι : Type*} [Finite ι] {s : ι → Scaling w}
    (hs : ∀ i j, (s i).Commutes (s j)) {L : StackLine X} {a : X.obj} [IsDomain (X.p.obj a)]
    (g : w ⟶ a) (hg : Function.Surjective (X.p.map g).hom)
    (hker : ∀ i ⦃y : X.obj⦄ (u : (X.p.obj y)ˣ) (h : a ⟶ y) r, (X.p.map g).hom r = 0 →
      (X.p.map ((s i).smul u (g ≫ h))).hom r = 0)
    {l₀ : L.module a} (h₀ : Submodule.span (X.p.obj a) {l₀} = ⊤) :
    ∃ l : L.module w, (∀ i, ∃ n, l ∈ (s i).lineWeight L n) ∧ L.map g l = l₀ := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ t : Finset ι, ∃ l : L.module w, (∀ i ∈ t, ∃ n, l ∈ (s i).lineWeight L n) ∧
      L.map g l = l₀ by simpa using h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact (L.map_surjective g hg l₀).imp fun l h => ⟨by simp, h⟩
  | insert i t _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    obtain ⟨n, l', hl', h, h'⟩ := (s i).exists_mem_lineWeight_map_eq g hg (hker i) h₀
    exact ⟨l', (Finset.forall_mem_insert _ _ _).2 ⟨⟨n, hl'⟩, fun j hj =>
      (hl j hj).imp (h' _ (hs i j))⟩, h⟩

/-- **An element with weights generates near a closed subspace** where it does: a form has weight
zero on it and the value one there. -/
theorem exists_dual_mem_functionWeight_zero [Infinite k] {ι : Type*} [Finite ι] {s : ι → Scaling w}
    (hs : ∀ i j, (s i).Commutes (s j)) {L : StackLine X} {l : L.module w}
    (hl : ∀ i, ∃ n, l ∈ (s i).lineWeight L n) {a : X.obj} (g : w ⟶ a)
    (hg : Function.Surjective (X.p.map g).hom)
    (h₀ : Submodule.span (X.p.obj a) {L.map g l} = ⊤) {S : Set (X.p.obj w)}
    (hS : ∀ i, ∀ r ∈ S, ∃ n, r ∈ (s i).functionWeight n)
    (hI : Ideal.span S = RingHom.ker (X.p.map g).hom) :
    ∃ φ : Module.Dual (X.p.obj w) (L.module w), (∀ i, φ l ∈ (s i).functionWeight 0) ∧
      (X.p.map g).hom (φ l) = 1 := by
  have hsemi {y : X.obj} (h : w ⟶ y) (φ : Module.Dual (X.p.obj w) (L.module w)) :
      ∃ ψ : Module.Dual (X.p.obj y) (L.module y), ∀ x, ψ (L.map h x) = (X.p.map h).hom (φ x) := by
    obtain ⟨ψ, ⟨h₁, h₂⟩, -⟩ := existsUnique_semilinear_factor (τ := RingHom.id (X.p.obj y))
      (L.map h) (L.map_smul h) (L.span_range_map h)
      ((X.p.map h).hom.toRingHom.toAddMonoidHom.comp φ.toAddMonoidHom) fun r x =>
        (congrArg (X.p.map h).hom (φ.map_smul r x)).trans (map_mul (X.p.map h).hom r (φ x))
    exact ⟨{ toFun := ψ, map_add' := ψ.map_add, map_smul' := h₁ }, h₂⟩
  let J : Ideal (X.p.obj w) :=
    LinearMap.range (LinearMap.applyₗ l : Module.Dual (X.p.obj w) (L.module w) →ₗ[_] _)
  have hJ (i) (v : (X.p.obj w)ˣ) (r) (hr : r ∈ J) : (X.p.map ((s i).smul v (𝟙 w))).hom r ∈ J := by
    obtain ⟨φ, rfl⟩ := hr
    obtain ⟨ψ, hψ⟩ := hsemi ((s i).smul v (𝟙 w)) φ
    obtain ⟨n, hn⟩ := hl i
    refine ⟨(↑(v ^ n) : X.p.obj w) • ψ, Eq.trans ?_ (hψ l)⟩
    rw [hn, L.map_id, ψ.map_smul]
    rfl
  have hJI : J ⊔ RingHom.ker (X.p.map g).hom = ⊤ := by
    obtain ⟨t, ht⟩ := (Module.Invertible.bijective (R := X.p.obj w) (M := L.module w)).2 1
    refine (Ideal.eq_top_iff_one _).2 (ht ▸ ?_)
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul φ x =>
      obtain ⟨ψ, hψ⟩ := hsemi g φ
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h₀ ▸ Submodule.mem_top (x := L.map g x))
      obtain ⟨r, rfl⟩ := hg r
      rw [contractLeft_apply, ← add_sub_cancel (r * φ l) (φ x)]
      refine add_mem (Ideal.mem_sup_left ⟨r • φ, rfl⟩) (Ideal.mem_sup_right ?_)
      rw [RingHom.mem_ker, map_sub, map_mul, ← hψ, ← hψ, ← hr, map_smul, smul_eq_mul, sub_self]
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  obtain ⟨r, hr, r', hr', h⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hJI)
  obtain ⟨_, ⟨φ, rfl⟩, hf, h1⟩ := exists_forall_mem_functionWeight_zero hs (fun i u => hJ i _) hS hI
    hr (by rw [← h, sub_add_cancel_left]; exact neg_mem hr')
  refine ⟨φ, hf, sub_eq_zero.1 ?_⟩
  rw [← map_one (X.p.map g).hom, ← map_sub]
  exact h1

end DerivedGeometry.ClassicalPrestack.Scaling

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k]

/-- A smooth chart of a prestack around an affine space that maps to it. -/
structure AffineSpaceChart (Y : ClassicalPrestack k) (a : Y.obj) (n : ℕ) where
  /-- The point of the chart. -/
  point : Y.obj
  smooth : Algebra.Smooth k (Y.p.obj point)
  hasInfinitesimalLifting : Y.HasInfinitesimalLifting point
  /-- The coordinates. -/
  coordinates : CoordinateSystem k (Y.p.obj point) (Fin n)
  /-- The weights of the coordinates. -/
  weight : Fin n → ℤ
  /-- The affine space in the chart. -/
  slice : point ⟶ a
  ker_slice : RingHom.ker (Y.p.map slice).hom = Ideal.span (coordinates.coord '' {i | weight i ≤ 0})
  bijective_aeval : Function.Bijective (MvPolynomial.aeval (R := k)
    fun i : {i // 0 < weight i} ↦ (Y.p.map slice).hom (coordinates.coord i))

/-- A smooth chart around an affine space with an action of the multiplicative group by multiples of
the weights. -/
structure SliceChart (Y : ClassicalPrestack k) (a : Y.obj) (n : ℕ) extends
    AffineSpaceChart Y a n where
  /-- The action of the multiplicative group. -/
  scaling : Scaling point
  /-- The action has multiples of the weights. -/
  scale : ℤ
  scale_pos : 0 < scale
  coord_mem : ∀ i, coordinates.coord i ∈ scaling.functionWeight (scale * weight i)

namespace AffineSpaceChart

variable {Y : ClassicalPrestack k} {n : ℕ}

/-- **The origin** of a chart is the only point where all coordinates vanish. -/
theorem existsUnique_origin {a : Y.obj} (S : AffineSpaceChart Y a n) :
    ∃! z : Y.p.obj S.point →ₐ[k] k, ∀ i, z (S.coordinates.coord i) = 0 := by
  let P : MvPolynomial {i // 0 < S.weight i} k ≃ₐ[k] Y.p.obj a :=
    AlgEquiv.ofBijective _ S.bijective_aeval
  have hker {i} (hi : S.weight i ≤ 0) : (Y.p.map S.slice).hom (S.coordinates.coord i) = 0 :=
    S.ker_slice.ge (Ideal.subset_span ⟨i, hi, rfl⟩)
  let z₀ : MvPolynomial {i // 0 < S.weight i} k →ₐ[k] k := MvPolynomial.aeval fun _ => 0
  have hz₀ (i) (hi : 0 < S.weight i) :
      P.symm ((Y.p.map S.slice).hom (S.coordinates.coord i)) = .X ⟨i, hi⟩ :=
    P.symm_apply_eq.2 (MvPolynomial.aeval_X (fun i : {i // 0 < S.weight i} =>
      (Y.p.map S.slice).hom (S.coordinates.coord i)) ⟨i, hi⟩).symm
  refine ⟨z₀.comp (P.symm.toAlgHom.comp (Y.p.map S.slice).hom), fun i => ?_,
    fun z hz => AlgHom.ext fun r => ?_⟩
  · show z₀ (P.symm ((Y.p.map S.slice).hom (S.coordinates.coord i))) = 0
    by_cases hi : 0 < S.weight i
    · rw [hz₀ i hi]
      exact MvPolynomial.aeval_X _ _
    · rw [hker (not_lt.1 hi), map_zero, map_zero]
  · show z r = z₀ (P.symm ((Y.p.map S.slice).hom r))
    obtain ⟨p, hp⟩ := P.surjective ((Y.p.map S.slice).hom r)
    let q := MvPolynomial.aeval (fun i : {i // 0 < S.weight i} => S.coordinates.coord i) p
    have h₁ : RingHom.ker (Y.p.map S.slice).hom ≤ RingHom.ker z := by
      rw [S.ker_slice, Ideal.span_le]
      rintro _ ⟨i, -, rfl⟩
      exact hz i
    have h₂ : z (r - q) = 0 := h₁ ((map_sub _ _ _).trans (sub_eq_zero.2 (hp.symm.trans
      (DFunLike.congr_fun (MvPolynomial.comp_aeval _ (Y.p.map S.slice).hom) p).symm)))
    rw [map_sub, sub_eq_zero] at h₂
    rw [← hp, P.symm_apply_apply, h₂]
    refine (DFunLike.congr_fun (MvPolynomial.comp_aeval _ z) p).trans ?_
    simp only [hz]
    rfl

/-- **Charts on open sets**: all but the lifting property of a chart is given, with a function that
is one on the affine space, and where it does not vanish the point lifts. Actions for which the
function has weight zero pass to the chart. -/
theorem exists_of_away {a w : Y.obj} (hw : Algebra.Smooth k (Y.p.obj w))
    (c : CoordinateSystem k (Y.p.obj w) (Fin n)) {weight : Fin n → ℤ} (g : w ⟶ a)
    (hker : RingHom.ker (Y.p.map g).hom = Ideal.span (c.coord '' {i | weight i ≤ 0}))
    (hbij : Function.Bijective (MvPolynomial.aeval (R := k)
      fun i : {i // 0 < weight i} ↦ (Y.p.map g).hom (c.coord i)))
    {f : Y.p.obj w} (hf₁ : (Y.p.map g).hom f = 1)
    (hlift : ∀ ⦃w' : Y.obj⦄ (m : w ⟶ w') (e : CommAlgCat.of k (Localization.Away f) ≅ Y.p.obj w'),
      Y.p.map m = CommAlgCat.ofHom (IsScalarTower.toAlgHom k (Y.p.obj w) (Localization.Away f)) ≫
        e.hom → Y.HasInfinitesimalLifting w') :
    ∃ (S : AffineSpaceChart Y a n) (m : w ⟶ S.point) (_ : Epi m), S.weight = weight ∧
      m ≫ S.slice = g ∧ IsUnit ((Y.p.map m).hom f) ∧
        (∀ i, (Y.p.map m).hom (c.coord i) = S.coordinates.coord i) ∧
        ∀ s : Scaling w, f ∈ s.functionWeight 0 → ∃ s' : Scaling S.point, ∀ ⦃y : Y.obj⦄
          (u : (Y.p.obj y)ˣ) (h : S.point ⟶ y), m ≫ s'.smul u h = s.smul u (m ≫ h) := by
  obtain ⟨w', m, e, hm⟩ := Y.exists_lift_iso w (CommAlgCat.ofHom
    (IsScalarTower.toAlgHom k (Y.p.obj w) (Localization.Away f)))
  let _ := (Y.p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (Y.p.obj w) (Y.p.obj w') :=
    .of_algebraMap_eq fun c => ((Y.p.map m).hom.commutes c).symm
  have hloc : IsLocalization.Away f (Y.p.obj w') :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers f)
      (AlgEquiv.ofRingEquiv (f := (CommAlgCat.algEquivOfIso e).toRingEquiv) fun r =>
        (congrArg (fun g => g.hom r) hm).symm)
  have : Algebra.Etale (Y.p.obj w) (Y.p.obj w') := Algebra.Etale.of_isLocalizationAway f
  have hu (r : Submonoid.powers f) : IsUnit ((Y.p.map g).hom r) := by
    obtain ⟨_, j, rfl⟩ := r
    rw [map_pow, hf₁, one_pow]
    exact isUnit_one
  obtain ⟨l, hl₀, hl⟩ := Y.exists_factor m g
    (CommAlgCat.ofHom (IsLocalization.liftAlgHom (S := Y.p.obj w') hu)) (by
      ext r
      exact (IsLocalization.lift_eq hu r).symm)
  have hlm (r : Y.p.obj w) : (Y.p.map l).hom ((Y.p.map m).hom r) = (Y.p.map g).hom r := by
    rw [← hl, Functor.map_comp]
    rfl
  refine ⟨{
    point := w'
    smooth := .comp k (Y.p.obj w) _
    hasInfinitesimalLifting := hlift m e hm
    coordinates := c.ofFormallyEtale _
    weight := weight
    slice := l
    ker_slice := ?_
    bijective_aeval := ?_ }, m, Scaling.epi_of_isLocalization m hloc, rfl, hl,
    IsLocalization.Away.algebraMap_isUnit f, fun i => rfl,
    fun s hf => s.exists_localization hf m hloc⟩
  · have himage : (c.ofFormallyEtale (Y.p.obj w')).coord '' {i | weight i ≤ 0} =
        algebraMap (Y.p.obj w) (Y.p.obj w') '' (c.coord '' {i | weight i ≤ 0}) :=
      Set.image_comp (algebraMap (Y.p.obj w) (Y.p.obj w')) c.coord _
    rw [himage, ← Ideal.map_span, ← hker]
    refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun r hr => (hlm r).trans hr)
    obtain ⟨⟨r, z⟩, hr⟩ := IsLocalization.surj (Submonoid.powers f) x
    refine (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units _ z)).1
      (hr ▸ Ideal.mem_map_of_mem _ ?_)
    refine (hlm r).symm.trans ((congrArg (Y.p.map l).hom hr).symm.trans ?_)
    rw [map_mul, show (Y.p.map l).hom x = 0 from hx, zero_mul]
  · exact (congrArg (fun f => Function.Bijective (MvPolynomial.aeval (R := k) f))
      (funext fun i => hlm _)).mpr hbij

/-- **Charts lift to the gerbe of square roots of a line**, with actions of the multiplicative group
that commute and for which the coordinates have weights. -/
theorem exists_squareRootGerbe [CharZero k] {L : StackLine Y} {a : SquareRootPoint L}
    (S : AffineSpaceChart Y a.point n) {ι : Type*} [Finite ι] {s : ι → Scaling S.point}
    (hs : ∀ i j, (s i).Commutes (s j)) {ν : ι → Fin n → ℤ}
    (hν : ∀ j i, S.coordinates.coord i ∈ (s j).functionWeight (ν j i)) :
    ∃ (S' : AffineSpaceChart (squareRootGerbe L) a n) (s' : ι → Scaling S'.point)
      (m : S.point ⟶ S'.point.point), S'.weight = S.weight ∧ m ≫ S'.slice.point = S.slice ∧
        (∀ i, (Y.p.map m).hom (S.coordinates.coord i) = S'.coordinates.coord i) ∧
          ∀ j i, S'.coordinates.coord i ∈ (s' j).functionWeight (2 * ν j i) := by
  let P : MvPolynomial {i // 0 < S.weight i} k ≃ₐ[k] Y.p.obj a.point :=
    AlgEquiv.ofBijective _ S.bijective_aeval
  have : IsDomain (Y.p.obj a.point) := P.symm.toMulEquiv.isDomain _
  have : UniqueFactorizationMonoid (Y.p.obj a.point) :=
    P.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hσ : Function.Surjective (Y.p.map S.slice).hom := fun r => by
    obtain ⟨p, rfl⟩ := S.bijective_aeval.2 r
    exact ⟨MvPolynomial.aeval (fun i : {i // 0 < S.weight i} => S.coordinates.coord i) p,
      DFunLike.congr_fun (MvPolynomial.comp_aeval _ _) p⟩
  have hker (j) ⦃y : Y.obj⦄ (u : (Y.p.obj y)ˣ) (h : a.point ⟶ y) (r : Y.p.obj S.point)
      (hr : (Y.p.map S.slice).hom r = 0) : (Y.p.map ((s j).smul u (S.slice ≫ h))).hom r = 0 := by
    have h1 : RingHom.ker (Y.p.map S.slice).hom ≤
        RingHom.ker (Y.p.map ((s j).smul u (S.slice ≫ h))).hom := by
      rw [S.ker_slice, Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have h2 : S.coordinates.coord i ∈ RingHom.ker (Y.p.map S.slice).hom :=
        S.ker_slice ▸ Ideal.subset_span ⟨i, hi, rfl⟩
      refine (hν j i u (S.slice ≫ h)).trans ?_
      rw [Functor.map_comp, CommAlgCat.hom_comp, AlgHom.comp_apply, show _ = _ from h2, map_zero,
        mul_zero]
    exact h1 hr
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free (Y.p.obj a.point) a.root)
  have hδ : Submodule.span (Y.p.obj a.point) {e.symm 1} = ⊤ :=
    Submodule.eq_top_iff'.2 fun x => Submodule.mem_span_singleton.2
      ⟨e x, by rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]⟩
  have h₀ : Submodule.span (Y.p.obj a.point) {a.square (e.symm 1) (e.symm 1)} = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    obtain ⟨t, rfl⟩ := a.square_surjective x
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul y z =>
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := y))
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := z))
      refine Submodule.mem_span_singleton.2 ⟨c * d, ?_⟩
      rw [TensorProduct.lift.tmul, LinearMap.map_smul₂, map_smul, smul_smul]
    | add y z hy hz => rw [map_add]; exact add_mem hy hz
  obtain ⟨l, hl, hl₀⟩ := Scaling.exists_forall_mem_lineWeight hs S.slice hσ hker h₀
  have : Infinite k := .of_injective _ (Nat.cast_injective (R := k))
  obtain ⟨φ, hf, hf₁⟩ := Scaling.exists_dual_mem_functionWeight_zero hs hl S.slice hσ (hl₀ ▸ h₀)
    (fun j => Set.forall_mem_image.2 fun i _ => ⟨_, hν j i⟩) S.ker_slice.symm
  obtain ⟨S', q, _, hw, hq, hu, hc, hsc⟩ := exists_of_away S.smooth S.coordinates S.slice
    S.ker_slice S.bijective_aeval hf₁ fun _ m e hm => S.hasInfinitesimalLifting.away m (φ l) e hm
  choose s₁ hs₁ using fun j => hsc (s j) (hf j)
  choose m hl using hl
  have hspan : Submodule.span (Y.p.obj S'.point) {L.map q l} = ⊤ :=
    span_singleton_eq_top (σ := (Y.p.map q).hom.toRingHom) (L.map q) (L.map_smul q)
      (L.span_range_map q) l φ hu
  have hl' (j) : L.map q l ∈ (s₁ j).lineWeight L (m j) := fun y u g => by
    rw [← L.map_comp, hs₁, hl j u (q ≫ g), L.map_comp]
  choose s' hs' using fun j => (s₁ j).exists_ofGenerator (hl' j) hspan
  obtain ⟨μ, hμ, -⟩ := SquareRootPoint.exists_hom_ofGenerator (he := hspan) a S'.slice (e.symm 1) hδ
    (by rw [← L.map_comp, hq, hl₀])
  refine ⟨{
    point := SquareRootPoint.ofGenerator S'.point (L.map q l) hspan
    smooth := S'.smooth
    hasInfinitesimalLifting := SquareRootPoint.hasInfinitesimalLifting_ofGenerator
      (IsUnit.mk0 _ two_ne_zero) hspan S'.hasInfinitesimalLifting
    coordinates := S'.coordinates
    weight := S'.weight
    slice := μ
    ker_slice := ?_
    bijective_aeval := ?_ }, s', q, hw, (congrArg (q ≫ ·) hμ).trans hq, hc,
    fun j i => Scaling.mem_functionWeight_two_mul (hs' j)
      (hc i ▸ Scaling.map_mem_functionWeight (hs₁ j) (hν j i))⟩
  · exact (congrArg (fun p => RingHom.ker (Y.p.map p).hom) hμ).trans S'.ker_slice
  · refine (congrArg (fun p => Function.Bijective (MvPolynomial.aeval (R := k)
      fun i : {i // 0 < S'.weight i} ↦ (Y.p.map p).hom (S'.coordinates.coord i))) hμ).mpr
        S'.bijective_aeval

end AffineSpaceChart

end DerivedGeometry.ClassicalPrestack
