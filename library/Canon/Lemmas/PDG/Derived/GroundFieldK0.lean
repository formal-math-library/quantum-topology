import Canon.Lemmas.PDG.Derived.ConeRetract
import Canon.Lemmas.PDG.Derived.GroundField
import Canon.Lemmas.PDG.Derived.K0
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Derived.TruncRelation
import Canon.Lemmas.PDG.EulerCharacteristic

/-!
# The Grothendieck group of a ground field

Over a p-DG algebra that is its ground field the graded dimension modulo
`1 + T^δ + ⋯ + T^((p-1)δ)` is invariant under isomorphisms of the derived category, additive on
exact triples, and gives an isomorphism of `K₀` with the quotient of `ℤ[T, T⁻¹]` by that sum
(`PDG.Ground.exists_eulerHom`). For the inverse the classes of the lines generate, by a
triangular basis (`PDG.Ground.lineSum_gradedDim`), and satisfy the relation of
`PDG.GrothendieckGroup.sum_of_shift_eq_zero`.
-/

noncomputable section

open CategoryTheory Limits Module LaurentPolynomial

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

namespace Mod

/-- A shift multiplies the graded dimension by a power of `T`. -/
theorem gradedDim_shift (M : Mod A) [FiniteDimensional k M.carrier] (t : ℤ) :
    PComplex.gradedDim (M.shift t).grading = T t * PComplex.gradedDim M.grading := by
  classical
  let dM := M.isInternal.chooseDecomposition
  let dS := (M.shift t).isInternal.chooseDecomposition
  obtain ⟨b, deg, hb⟩ := PComplex.exists_homogeneous_basis M.grading
  rw [PComplex.gradedDim_eq_sum b deg hb, PComplex.gradedDim_eq_sum (𝒜 := (M.shift t).grading) b
    (fun x => deg x + t) fun x => by
      change b x ∈ M.grading (deg x + t - t)
      rw [add_sub_cancel_right]
      exact hb x,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← T_add, add_comm t]

variable [Fact p.Prime] [CharP k p]

instance {M N : Mod A} (u : M ⟶ N) [FiniteDimensional k M.carrier] [FiniteDimensional k N.carrier] :
    FiniteDimensional k (cone u).carrier :=
  inferInstanceAs (FiniteDimensional k (N.carrier × (Fin (p - 1) → M.carrier)))

/-- The graded dimension of a cone. -/
theorem gradedDim_cone {M N : Mod A} (u : M ⟶ N) [FiniteDimensional k M.carrier]
    [FiniteDimensional k N.carrier] :
    PComplex.gradedDim (cone u).grading = PComplex.gradedDim N.grading +
      (∑ i : Fin (p - 1), T (-(((p : ℤ) - 1 - i) * δ))) * PComplex.gradedDim M.grading := by
  classical
  let dM := M.isInternal.chooseDecomposition
  let dN := N.isInternal.chooseDecomposition
  let dC := (cone u).isInternal.chooseDecomposition
  obtain ⟨b, deg, hb⟩ := PComplex.exists_homogeneous_basis M.grading
  obtain ⟨c, e, hc⟩ := PComplex.exists_homogeneous_basis N.grading
  let B : Basis (_ ⊕ (Σ _ : Fin (p - 1), Fin (finrank k M.carrier))) k
      (N.carrier × (Fin (p - 1) → M.carrier)) :=
    c.prod (Pi.basis fun _ => b)
  rw [PComplex.gradedDim_eq_sum b deg hb, PComplex.gradedDim_eq_sum c e hc,
    PComplex.gradedDim_eq_sum (𝒜 := (cone u).grading) B
      (Sum.elim e fun x => deg x.2 - ((p : ℤ) - 1 - (x.1 : ℕ)) * δ) ?_]
  · rw [Fintype.sum_sum_type, Finset.sum_mul, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, ← T_add, neg_add_eq_sub]
  · rintro (x | ⟨i, x⟩)
    · refine Submodule.mem_prod.2 ⟨?_, Submodule.mem_pi.2 fun l _ => ?_⟩
      · erw [show B (Sum.inl x) = ((c x, 0) : N.carrier × (Fin (p - 1) → M.carrier)) from
          Prod.ext (Basis.prod_apply_inl_fst ..) (Basis.prod_apply_inl_snd ..)]
        exact hc x
      · erw [show B (Sum.inl x) = ((c x, 0) : N.carrier × (Fin (p - 1) → M.carrier)) from
          Prod.ext (Basis.prod_apply_inl_fst ..) (Basis.prod_apply_inl_snd ..)]
        exact zero_mem _
    · refine Submodule.mem_prod.2 ⟨?_, Submodule.mem_pi.2 fun l _ => ?_⟩
      · erw [Basis.prod_apply_inr_fst]
        exact zero_mem _
      · erw [Basis.prod_apply_inr_snd, Pi.basis_apply]
        rcases eq_or_ne l i with rfl | hl
        · simpa using hb x
        · simp [hl]

end Mod

namespace Ground

/-- The multiples of `1 + T^δ + ⋯ + T^((p-1)δ)`. -/
abbrev eulerIdeal (p : ℕ) (δ : ℤ) : Ideal ℤ[T;T⁻¹] :=
  Ideal.span {∑ i ∈ Finset.range p, T ((i : ℤ) * δ)}

/-- The graded dimension of a module modulo `1 + T^δ + ⋯ + T^((p-1)δ)`. -/
def eulerClass (M : Mod A) : ℤ[T;T⁻¹] ⧸ eulerIdeal p δ :=
  Ideal.Quotient.mk _ (PComplex.gradedDim M.grading)

/-- The line in degree `n`. -/
abbrev line (A : Alg k p δ) (n : ℤ) : Mod A :=
  (Mod.regular A).shift n

/-- The additive map with given values at the powers of `T`. -/
def lineSum {G : Type*} [AddCommGroup G] (c : ℤ → G) : ℤ[T;T⁻¹] →+ G :=
  (Finsupp.liftAddHom fun n => zmultiplesHom G (c n)).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- The value at a monomial. -/
theorem lineSum_C_mul_T {G : Type*} [AddCommGroup G] (c : ℤ → G) (a n : ℤ) :
    lineSum c (C a * T n) = a • c n := by
  rw [← single_eq_C_mul_T]
  simp only [lineSum, AddMonoidHom.comp_apply, Finsupp.liftAddHom_apply]
  exact (Finsupp.sum_single_index (h := fun n => ⇑(zmultiplesHom G (c n))) (map_zero _)).trans
    (zmultiplesHom_apply _ _ _)

/-- The value at a power of `T`. -/
theorem lineSum_T {G : Type*} [AddCommGroup G] (c : ℤ → G) (n : ℤ) : lineSum c (T n) = c n := by
  simpa using lineSum_C_mul_T c 1 n

variable (hA : Function.Bijective (algebraMap k A.carrier))

include hA in
/-- The algebra is finite-dimensional. -/
theorem finite_regular (n : ℤ) : FiniteDimensional k (line A n).carrier :=
  Module.Finite.of_surjective (Algebra.linearMap k A.carrier) hA.2

include hA in
/-- The graded dimension of a line. -/
theorem gradedDim_line (n : ℤ) : PComplex.gradedDim (line A n).grading = T n := by
  classical
  let d := (line A n).isInternal.chooseDecomposition
  let b : Basis (Fin 1) k (line A n).carrier :=
    (Basis.singleton (Fin 1) k).map (LinearEquiv.ofBijective (Algebra.linearMap k A.carrier) hA)
  rw [PComplex.gradedDim_eq_sum b (fun _ => n) fun x => ?_, Fin.sum_univ_one]
  have : b x = (1 : A.carrier) := by
    change algebraMap k A.carrier (Basis.singleton (Fin 1) k x) = 1
    simp
  rw [this]
  change (1 : A.carrier) ∈ A.grading (n - n)
  rw [sub_self]
  exact A.isPDGAlgebra.graded.one_mem

variable [Fact p.Prime] [CharP k p]

include hA in
/-- A finite-dimensional module is compact in the derived category. -/
theorem isCompact_toDerived (M : Mod A) [hM : FiniteDimensional k M.carrier] :
    IsCompact.{u} (toDerived M) :=
  (isCompact_iff hA _).2 ⟨M, hM, ⟨Iso.refl _⟩⟩

include hA in
omit [Fact p.Prime] [CharP k p] in
/-- The Euler class is invariant under isomorphisms of the derived category. -/
theorem eulerClass_eq_of_iso {M N : Mod A} [FiniteDimensional k M.carrier]
    [FiniteDimensional k N.carrier] (e : toDerived M ≅ toDerived N) :
    eulerClass M = eulerClass N := by
  classical
  obtain ⟨φ⟩ := nonempty_iso_of_toDerived_iso hA e
  obtain ⟨f, hf⟩ := (toHomotopy A).map_surjective φ.hom
  obtain ⟨g, hg⟩ := (toHomotopy A).map_surjective φ.inv
  have key : ∀ {X Y : Mod A} (a : X ⟶ Y) (b : Y ⟶ X), (toHomotopy A).map (a ≫ b) = 𝟙 _ →
      ∃ h : X.carrier →ₗ[k] X.carrier, ∀ m, Mod.Hom.base b (Mod.Hom.base a m) - m =
        ∑ i ∈ Finset.range p, (X.d ^ (p - 1 - i)) (h ((X.d ^ i) m)) := by
    intro X Y a b hab
    rw [← (toHomotopy A).map_id, functor_map_eq_iff] at hab
    obtain ⟨h, -, hh⟩ := hab
    refine ⟨h.restrictScalars k, fun m => (hh m).trans
      ((Finset.sum_range_reflect _ p).symm.trans (Finset.sum_congr rfl fun i hi => ?_))⟩
    have := Finset.mem_range.1 hi
    rw [show p - 1 - (p - 1 - i) = i by omega]
    rfl
  obtain ⟨h, hh⟩ := key f g ((Functor.map_comp _ _ _).trans (hf ▸ hg ▸ φ.hom_inv_id))
  obtain ⟨h', hh'⟩ := key g f ((Functor.map_comp _ _ _).trans (hf ▸ hg ▸ φ.inv_hom_id))
  let dM := M.isInternal.chooseDecomposition
  let dN := N.isInternal.chooseDecomposition
  refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)
  exact PComplex.dvd_gradedDim_sub M.grading N.grading M.map_mem M.pow_eq_zero N.map_mem
    N.pow_eq_zero f.map_mem (LinearMap.ext fun m => (f.map_d m).symm) g.map_mem
    (LinearMap.ext fun m => (g.map_d m).symm) hh hh'

/-- The Euler class of a cone is the difference of those of the target and the source. -/
theorem eulerClass_cone {M N : Mod A} (u : M ⟶ N) [FiniteDimensional k M.carrier]
    [FiniteDimensional k N.carrier] :
    eulerClass (Mod.cone u) = eulerClass N - eulerClass M := by
  simp only [eulerClass, Mod.gradedDim_cone u]
  rw [← map_sub, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨T (-(((p : ℤ) - 1) * δ)) * PComplex.gradedDim M.grading, ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  subst hq
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => T (-((((q + 1 : ℕ) : ℤ) - 1 - i) * δ))),
    Nat.add_sub_cancel, Finset.sum_range_succ, add_mul, Finset.sum_mul (s := Finset.range q)
      (a := T (-((((q + 1 : ℕ) : ℤ) - 1) * δ)) * PComplex.gradedDim M.grading),
    Finset.sum_mul]
  rw [← mul_assoc (T ((q : ℤ) * δ)), ← T_add]
  have hq : ((q : ℤ) * δ) + -((((q + 1 : ℕ) : ℤ) - 1) * δ) = 0 := by push_cast; ring
  rw [hq, T_zero, one_mul, add_sub_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← T_add]
  congr 2
  ring

include hA in
/-- The classes of the lines satisfy the relation. -/
theorem lineSum_eq_zero {x : ℤ[T;T⁻¹]} (hx : x ∈ eulerIdeal p δ) :
    lineSum (fun n => GrothendieckGroup.of (toDerived (line A n))
      (have := finite_regular hA n; isCompact_toDerived hA _)) x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
  induction y using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [mul_add, map_add, ha (Ideal.mem_span_singleton.2 ⟨a, rfl⟩),
      hb (Ideal.mem_span_singleton.2 ⟨b, rfl⟩), add_zero]
  | C_mul_T n a =>
    rw [Finset.sum_mul, map_sum]
    refine (Finset.sum_congr rfl fun (i : ℕ) _ => show _ = a • GrothendieckGroup.of
        (toDerived (line A (n + i * δ)))
        (have := finite_regular hA (n + i * δ); isCompact_toDerived hA _) by
      rw [mul_left_comm, ← T_add, add_comm ((i : ℤ) * δ), lineSum_C_mul_T]).trans ?_
    rw [← Finset.smul_sum]
    have := finite_regular hA n
    have := hasCoproducts_derivedCategory (A := A)
    have hrel := GrothendieckGroup.sum_of_shift_eq_zero (M := line A n) (isCompact_toDerived hA _)
    refine (congrArg (a • ·) (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hrel)).trans
      (smul_zero a)
    exact GrothendieckGroup.of_eq_of_iso _ _
      (toDerivedIso (Mod.shiftShiftIso _ _ _ _ (add_comm _ _)).symm)

include hA in
/-- The class of a finite-dimensional module is the sum of the classes of its lines. -/
theorem lineSum_gradedDim (M : Mod A) [FiniteDimensional k M.carrier] :
    lineSum (fun n => GrothendieckGroup.of (toDerived (line A n))
      (have := finite_regular hA n; isCompact_toDerived hA _)) (PComplex.gradedDim M.grading) =
      GrothendieckGroup.of (toDerived M) (isCompact_toDerived hA M) := by
  classical
  induction hN : finrank k M.carrier using Nat.strong_induction_on generalizing M with
  | _ N ih =>
  let dM := M.isInternal.chooseDecomposition
  obtain ⟨b, deg, hb, hbd⟩ := PComplex.exists_triangular_basis M.grading M.map_mem M.pow_eq_zero
  rcases N with _ | N
  · rw [PComplex.gradedDim_eq_sum b deg hb]
    have : IsEmpty (Fin (finrank k M.carrier)) := by rw [hN]; infer_instance
    have : Subsingleton M.carrier := Module.finrank_zero_iff.1 hN
    rw [Finset.univ_eq_empty, Finset.sum_empty, map_zero,
      GrothendieckGroup.of_eq_zero_of_subsingleton]
  let l : Fin (finrank k M.carrier) := ⟨N, by omega⟩
  let e := LinearEquiv.ofBijective (Algebra.linearMap k A.carrier) hA
  have hcoord : ∀ i, ∀ m ∈ M.grading i, i ≠ deg l → b.coord l m = 0 := by
    intro i m hm hi
    rw [PComplex.piece_eq_span b deg hb i] at hm
    refine (Submodule.span_le (p := LinearMap.ker (b.coord l))).2 ?_ hm
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_of_ne]
    rintro rfl
    exact hi hy.symm
  let e₁ : k ≃ₗ[k] (line A (deg l)).carrier := e
  let v₀ : M.carrier →ₗ[k] (line A (deg l)).carrier := e₁.toLinearMap.comp (b.coord l)
  let v : M ⟶ line A (deg l) :=
    { toLinearMap := toLinear hA v₀
      map_mem := fun i m hm => by
        change algebraMap k A.carrier (b.coord l m) ∈ A.grading (i + -deg l)
        rcases eq_or_ne i (deg l) with rfl | hi
        · rw [add_neg_cancel, Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ _ A.isPDGAlgebra.graded.one_mem
        · rw [hcoord i m hm hi, map_zero]
          exact zero_mem _
      map_d := fun m => by
        change algebraMap k A.carrier (b.coord l (M.d m)) = A.d _
        refine Eq.trans ?_ (d_eq_zero hA _).symm
        suffices (b.coord l).comp M.d = 0 by
          rw [show b.coord l (M.d m) = 0 from LinearMap.congr_fun this m, map_zero]
        refine b.ext fun i => ?_
        refine LinearMap.mem_ker.1 (b.flag_le_ker_coord ?_ (hbd i))
        rw [Fin.le_def]
        have := i.isLt
        simp only [Fin.val_castSucc, l]
        omega }
  let σ₀ : (line A (deg l)).carrier →ₗ[k] M.carrier := e₁.symm.toLinearMap.smulRight (b l)
  have hvσ : ∀ a, v.toLinearMap (σ₀ a) = a := fun a => by
    change e₁ (b.coord l (e₁.symm a • b l)) = a
    rw [map_smul, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    exact e₁.apply_symm_apply a
  have hσ : ∀ i, ∀ a ∈ (line A (deg l)).grading i, σ₀ a ∈ M.grading i := by
    intro i a ha
    rcases eq_or_ne i (deg l) with rfl | hi
    · exact Submodule.smul_mem _ _ (hb l)
    · rw [show a = (0 : (line A (deg l)).carrier) from eq_zero_of_mem hA
          (show i + -deg l ≠ 0 by omega) ha,
        map_zero]
      exact zero_mem _
  let r : M.carrier →ₗ[A.carrier] (Mod.ker v).carrier :=
    (LinearMap.id - (toLinear hA σ₀).comp v.toLinearMap).codRestrict _ fun m => by
      change v.toLinearMap (m - σ₀ (v.toLinearMap m)) = 0
      rw [map_sub, hvσ, sub_self]
  obtain ⟨φ, -, hφ⟩ := Mod.exists_isIso_of_split (ι := Mod.kerι v) (v := v) (r := r)
    (σ := toLinear hA σ₀)
    (fun i m hm => sub_mem hm (hσ i _ (v.map_mem i m hm))) hσ
    (fun x => Subtype.ext (by
      change x.1 - σ₀ (v.toLinearMap x.1) = x.1
      rw [show v.toLinearMap x.1 = 0 from x.2, map_zero, sub_zero]))
    hvσ (fun m => sub_add_cancel m _)
  have := finite_regular hA (deg l)
  have : FiniteDimensional k (Mod.ker v).carrier :=
    FiniteDimensional.of_injective (Mod.Hom.base (Mod.kerι v)) (Mod.kerι_injective v)
  have hexact : Function.Exact (Mod.Hom.base (Mod.kerι v)) (Mod.Hom.base v) := fun m =>
    (Mod.exists_kerι_eq_iff v m).symm
  let dK := (Mod.ker v).isInternal.chooseDecomposition
  let dL := (line A (deg l)).isInternal.chooseDecomposition
  have hlt : finrank k (Mod.ker v).carrier < N + 1 := by
    have h := (Mod.Hom.base v).finrank_range_add_finrank_ker
    have hr : LinearMap.range (Mod.Hom.base (Mod.kerι v)) = LinearMap.ker (Mod.Hom.base v) :=
      hexact.linearMap_ker_eq.symm
    rw [← hr, LinearMap.finrank_range_of_inj (f := Mod.Hom.base (Mod.kerι v))
      (Mod.kerι_injective v),
      LinearMap.range_eq_top.2 (show Function.Surjective (Mod.Hom.base v) from
        fun a => ⟨σ₀ a, hvσ a⟩), finrank_top] at h
    have h1 : finrank k (line A (deg l)).carrier = 1 := by
      change finrank k A.carrier = 1
      rw [← e.finrank_eq, finrank_self]
    omega
  rw [PComplex.gradedDim_eq_add_of_exact (Mod.ker v).grading M.grading (line A (deg l)).grading
    (Mod.kerι v).map_mem v.map_mem (Mod.kerι_injective v) (fun a => ⟨σ₀ a, hvσ a⟩) hexact,
    map_add, ih _ hlt _ rfl, gradedDim_line hA, lineSum_T]
  exact (GrothendieckGroup.of_eq_add _ _ _ (exists_isExactTriple (Mod.kerι v) (Iso.refl _) (Iso.refl _)
    ((derivedQ A).mapIso (@asIso _ _ _ _ _ hφ)).symm)).symm

include hA in
/-- **The Grothendieck group of a ground field**: the Euler characteristic identifies it with the
quotient of `ℤ[T, T⁻¹]` by `1 + T^δ + ⋯ + T^((p-1)δ)`. -/
theorem exists_eulerHom :
    ∃ φ : GrothendieckGroup A →+ ℤ[T;T⁻¹] ⧸ eulerIdeal p δ, Function.Bijective φ ∧
      ∀ (M : Mod A) [FiniteDimensional k M.carrier] (h : IsCompact.{u} (toDerived M)),
        φ (GrothendieckGroup.of (toDerived M) h) = eulerClass M := by
  classical
  have hEq := isEquivalence_derivedQ hA
  choose model hfin hiso using fun (X : DerivedCategory A) (h : IsCompact.{u} X) =>
    (isCompact_iff hA X).1 h
  obtain ⟨φ, hφ⟩ := GrothendieckGroup.exists_lift (fun X h => eulerClass (model X h))
    (fun X Y hX hY ⟨e⟩ => have := hfin X hX; have := hfin Y hY
      eulerClass_eq_of_iso hA ((hiso X hX).some.symm ≪≫ e ≪≫ (hiso Y hY).some))
    (fun X Y Z hX hY hZ h => by
      obtain ⟨M, N, u, ⟨eX⟩, ⟨eY⟩, ⟨eZ⟩⟩ := exists_iso_of_isExactTriple h
      have := hasCoproducts_derivedCategory (A := A)
      have hc : ∀ W : Mod A, IsCompact.{u} (toDerived W) → IsCompact.{u} ((toHomotopy A).obj W) :=
        fun W hW => (hW.map (derivedQ A).asEquivalence.symm).of_iso
          ((derivedQ A).asEquivalence.unitIso.app _).symm
      have hp := (Fact.out : p.Prime).pos
      obtain ⟨M₀, rM, sM, hM₀, hM, hM'⟩ :=
        exists_finite_retract hA hp M (hc M (hX.of_iso eX))
      obtain ⟨N₀, rN, sN, hN₀, hN, hN'⟩ :=
        exists_finite_retract hA hp N (hc N (hY.of_iso eY))
      obtain ⟨c⟩ := Mod.nonempty_cone_iso_of_retract u hM hM' hN hN'
      have iso : ∀ {W W₀ : Mod A} (r : W ⟶ W₀) (s : W₀ ⟶ W), s ≫ r = 𝟙 W₀ →
          (toHomotopy A).map (r ≫ s) = 𝟙 _ → Nonempty (toDerived W ≅ toDerived W₀) :=
        fun r s h h' => ⟨(derivedQ A).mapIso ⟨(toHomotopy A).map r, (toHomotopy A).map s,
          ((toHomotopy A).map_comp r s).symm.trans h', ((toHomotopy A).map_comp s r).symm.trans
            ((congrArg _ h).trans ((toHomotopy A).map_id _))⟩⟩
      have := hfin X hX; have := hfin Y hY; have := hfin Z hZ
      rw [eulerClass_eq_of_iso hA ((hiso X hX).some.symm ≪≫ eX ≪≫ (iso rM sM hM hM').some),
        eulerClass_eq_of_iso hA ((hiso Y hY).some.symm ≪≫ eY ≪≫ (iso rN sN hN hN').some),
        eulerClass_eq_of_iso hA ((hiso Z hZ).some.symm ≪≫ eZ ≪≫ (derivedQ A).mapIso c),
        eulerClass_cone, add_sub_cancel])
  have hval : ∀ (M : Mod A) [FiniteDimensional k M.carrier] (h : IsCompact.{u} (toDerived M)),
      φ (GrothendieckGroup.of (toDerived M) h) = eulerClass M := fun M _ h => by
    have := hfin _ h
    exact (hφ _ h).trans (eulerClass_eq_of_iso hA (hiso _ h).some.symm)
  let ψ := lineSum fun n => GrothendieckGroup.of (toDerived (line A n))
    (have := finite_regular hA n; isCompact_toDerived hA _)
  have hψ : ∀ x y, Ideal.Quotient.mk (eulerIdeal p δ) x = Ideal.Quotient.mk _ y → ψ x = ψ y :=
    fun x y h => sub_eq_zero.1 (by
      rw [← map_sub]
      exact lineSum_eq_zero hA (Ideal.Quotient.eq.1 h))
  have hsect : ∀ x, φ (ψ x) = Ideal.Quotient.mk _ x := fun x => by
    induction x using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
    | C_mul_T n a =>
      have := finite_regular hA n
      rw [lineSum_C_mul_T, map_zsmul, hval, eulerClass, gradedDim_line hA, ← map_zsmul,
        zsmul_eq_mul, eq_intCast C a]
  have hgen : ∀ z, ∃ x, ψ x = z := fun z => by
    induction z using GrothendieckGroup.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of X h =>
      have := hfin X h
      exact ⟨_, (lineSum_gradedDim hA (model X h)).trans
        (GrothendieckGroup.of_eq_of_iso _ h (hiso X h).some.symm)⟩
    | neg X h hx => obtain ⟨x, hx⟩ := hx; exact ⟨-x, by rw [map_neg, hx]⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
  refine ⟨φ, ⟨fun z z' h => ?_, fun y => ?_⟩, hval⟩
  · obtain ⟨x, rfl⟩ := hgen z
    obtain ⟨x', rfl⟩ := hgen z'
    exact hψ _ _ (by rw [← hsect, ← hsect, h])
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨ψ x, hsect x⟩

end Ground

end PDG
