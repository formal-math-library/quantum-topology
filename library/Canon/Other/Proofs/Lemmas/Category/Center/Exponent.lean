import Canon.Other.Proofs.Lemmas.Category.Center.Induction.IndicatorFormula
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Modular
import Canon.Other.Proofs.Lemmas.Category.Center.Spherical
import Canon.Other.Proofs.Lemmas.Category.Center.SquaredDimension
import Canon.Other.Proofs.Lemmas.Category.Modular.Characters
import Canon.Other.Proofs.Lemmas.Category.Modular.FSExponent
import Canon.Other.Proofs.Lemmas.Category.Modular.Vafa

/-!
# The Frobenius–Schur exponent and the balancings of the centre

In a spherical fusion category the dimension of the category times the indicator `ν_n(V)` is the
sum over the simple objects `W` of the centre of `θ_W ^ n` times the dimension of `W` times the
dimension of the morphisms from `V` to `W`. The balancings being roots of unity and the dimensions
real, the exponent is the order of the balancing of the centre.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon.DrinfeldCenter

universe w v u

section General

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsSpherical C] [IsFusionCategory k C]

omit [IsAlgClosed k] [IsSpherical C] [IsFusionCategory k C] [Linear k C] [MonoidalLinear k C]
  [Abelian C] [MonoidalPreadditive C] in
/-- The powers of the balancing are natural. -/
theorem comp_balancing_pow {X Y : DrinfeldCenter C} (f : X ⟶ Y) (n : ℕ) :
    f ≫ ((End.of (balancing Y).hom ^ n : End Y) : Y ⟶ Y) =
      ((End.of (balancing X).hom ^ n : End X) : X ⟶ X) ≫ f := by
  induction n with
  | zero =>
    change f ≫ 𝟙 Y = 𝟙 X ≫ f
    simp
  | succ n ih =>
    simp only [pow_succ, End.mul_def]
    rw [← Category.assoc]
    refine (congrArg (fun t => t ≫ _) (balancing_naturality f)).trans ?_
    rw [Category.assoc, ih, ← Category.assoc]

variable [IsFusionCategory k (DrinfeldCenter C)]

omit [IsSpherical C] [IsFusionCategory k C] in
/-- On a simple object of the centre a power of the balancing is the power of its scalar. -/
theorem balancing_pow_eq_smul (W : DrinfeldCenter C) [Simple W] (n : ℕ) :
    ((End.of (balancing W).hom ^ n : End W) : W ⟶ W) =
      endScalar k (balancing W).hom ^ n • 𝟙 W := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_def]
    change (balancing W).hom ≫ _ = _
    rw [ih, Linear.comp_smul, Category.comp_id, mul_smul, endScalar_smul_id]

omit [IsSpherical C] [IsFusionCategory k C] in
/-- A power of the balancing on a sum over the simple objects of the centre. -/
theorem balancing_pow_eq_sum [Fintype (SimpleClass (DrinfeldCenter C))] (Y : DrinfeldCenter C)
    (n : ℕ) :
    ((End.of (balancing Y).hom ^ n : End Y) : Y ⟶ Y) =
      ∑ W : SimpleClass (DrinfeldCenter C), ∑ b,
        endScalar k (balancing W.rep).hom ^ n •
          ((isSplittingFamily_simpleRep k).proj Y W b ≫ (isSplittingFamily_simpleRep k).incl Y W b)
              := by
  conv_lhs => rw [← Category.id_comp (End.of (balancing Y).hom ^ n : End Y),
    ← (isSplittingFamily_simpleRep k).total Y]
  simp only [Preadditive.sum_comp, Category.assoc, comp_balancing_pow]
  refine Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun b _ => ?_
  rw [balancing_pow_eq_smul (k := k), Linear.smul_comp, Category.id_comp, Linear.comp_smul]

omit [IsSpherical C] [IsFusionCategory k C] in
/-- If the balancing of every simple object of the centre has `n`-th power one, so does that of
every object. -/
theorem balancing_pow_eq_one {n : ℕ}
    (ht : ∀ W : SimpleClass (DrinfeldCenter C), endScalar k (balancing W.rep).hom ^ n = 1)
    (Y : DrinfeldCenter C) : (End.of (balancing Y).hom ^ n : End Y) = 1 := by
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := DrinfeldCenter C)
  let := Fintype.ofFinite (SimpleClass (DrinfeldCenter C))
  refine (balancing_pow_eq_sum (k := k) Y n).trans ?_
  simp only [ht, one_smul]
  exact (isSplittingFamily_simpleRep k).total Y

omit [IsSpherical C] in
/-- The trace of a power of the balancing of an object of the centre. -/
theorem endScalar_catTrace_balancing_pow [Fintype (SimpleClass (DrinfeldCenter C))]
    (Y : DrinfeldCenter C) (n : ℕ) :
    endScalar k (catTrace ((End.of (balancing Y).hom ^ n : End Y) : Y ⟶ Y).f) =
      ∑ W : SimpleClass (DrinfeldCenter C), (finrank k (W.rep ⟶ Y) : k) *
        (endScalar k (balancing W.rep).hom ^ n * qdim k W.rep.1) := by
  have hZ := isSplittingFamily_simpleRep k (C := DrinfeldCenter C)
  have hf : ((End.of (balancing Y).hom ^ n : End Y) : Y ⟶ Y).f =
      ∑ W : SimpleClass (DrinfeldCenter C), ∑ b, (endScalar k (balancing W.rep).hom ^ n •
        (hZ.proj Y W b ≫ hZ.incl Y W b)).f := by
    rw [balancing_pow_eq_sum (k := k)]
    simp only [← forget_map, Functor.map_sum]
    rfl
  rw [hf]
  simp only [endScalar_catTrace_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  have hb : ∀ (c : k) b, endScalar k (catTrace (c • (hZ.proj Y W b ≫ hZ.incl Y W b)).f) =
      c * qdim k W.rep.1 := fun c b => by
    change endScalar k (catTrace (c • ((hZ.proj Y W b).f ≫ (hZ.incl Y W b).f))) = _
    rw [catTrace_smul, endScalar_smul, catTrace_comp_comm, ← comp_f, hZ.incl_proj, if_pos rfl,
      one_smul, id_f, catTrace_id, qdim]
  rw [Finset.sum_congr rfl (fun b _ => hb _ b)]
  simp

/-- The dimension of the category times an indicator, from the balancings and the dimensions of
the simple objects of the centre. -/
theorem globalDim_mul_fsIndicator [Fintype (SimpleClass (DrinfeldCenter C))] (V : C) (n : ℕ) :
    globalDim k C * fsIndicator k V (n + 1) = ∑ W : SimpleClass (DrinfeldCenter C),
      (finrank k (V ⟶ W.rep.1) : k) *
        (endScalar k (balancing W.rep).hom ^ (n + 1) * qdim k W.rep.1) := by
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := fun h =>
    (zero_ne_one : (0 : k) ≠ 1) ((HasScalarEnd_o.bijective_smul_id (X := 𝟙_ C)).1 (by simp [h]))
  obtain ⟨u, e, hu, hI⟩ := exists_isInduced_rep (k := k) (C := C)
  obtain ⟨Y, i, p, H⟩ := hI V
  have h := H.endScalar_catTrace_balancing_pow n
  rw [endScalar_catTrace_balancing_pow (k := k)] at h
  simp only [← sq, ← globalDim_eq_sum_qdim_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [GrothendieckRing.finrank_hom_comm k,
    (H.homEquiv h1 (fun j => rightQuantumTrace_pivotalIso_inv j.rep)
      (by rw [hu, one_smul]; exact (catDim_congr e).trans catDim_unit) W.rep).finrank_eq]

/-- If a positive power of every balancing of the centre is one, that indicator of every object
is its dimension. -/
theorem fsIndicator_eq_qdim {n : ℕ}
    (ht : ∀ W : SimpleClass (DrinfeldCenter C), endScalar k (balancing W.rep).hom ^ (n + 1) = 1)
    (V : C) : fsIndicator k V (n + 1) = qdim k V := by
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  obtain ⟨u, e, hu, hI⟩ := exists_isInduced_rep (k := k) (C := C)
  obtain ⟨Y, i, p, H⟩ := hI V
  have h := endScalar_catTrace_incl_balancing_pow_proj H.braiding n
  rw [balancing_pow_eq_one ht Y] at h
  rw [← h]
  change endScalar k (catTrace (i ≫ 𝟙 Y.1 ≫ p)) = _
  rw [Category.id_comp, H.incl_proj, catTrace_id, qdim]

end General

section Complex

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategory C]
  [IsSpherical C] [IsFusionCategory ℂ C] [IsFusionCategory ℂ (DrinfeldCenter C)]

/-- The balancing of a simple object of the centre is a root of unity. -/
theorem isOfFinOrder_endScalar_balancing (W : SimpleClass (DrinfeldCenter C)) :
    IsOfFinOrder (endScalar ℂ (balancing W.rep).hom) := by
  let R := ribbonCategory (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := DrinfeldCenter C)
  exact isOfFinOrder_twistScalar W

/-- The dimension of a simple object of the centre is real. -/
theorem re_qdim_fst (W : SimpleClass (DrinfeldCenter C)) :
    ((qdim ℂ W.rep.1).re : ℂ) = qdim ℂ W.rep.1 := by
  let R := ribbonCategory (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have hP := ribbonCategory_pivotalCategory
    (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := DrinfeldCenter C)
  refine Complex.conj_eq_iff_re.1 (map_qdim_conj (RingHom.id ℂ) (RingHom.id ℂ)
    (fun V : SimpleClass (DrinfeldCenter C) => qdim ℂ V.rep.1) (fun V => ?_) W)
  rw [RingHom.id_apply, hP]
  exact (qdim_center V.rep).symm

/-- The indicators at `n` are all the dimensions exactly when the `n`-th powers of the balancings
of the centre are one. -/
theorem forall_fsIndicator_eq_catDim_iff {n : ℕ} (hn : 0 < n) :
    (∀ X : C, Simple X → fsIndicator ℂ X n • 𝟙 (𝟙_ C) = catDim X) ↔
      ∀ W : SimpleClass (DrinfeldCenter C), endScalar ℂ (balancing W.rep).hom ^ n = 1 := by
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := DrinfeldCenter C)
  let := Fintype.ofFinite (SimpleClass (DrinfeldCenter C))
  have hcond : ∀ X : C,
      fsIndicator ℂ X n • 𝟙 (𝟙_ C) = catDim X ↔ fsIndicator ℂ X n = qdim ℂ X := fun X => by
    rw [qdim]
    exact ⟨fun h => (endScalar_eq_iff.2 h.symm).symm, fun h => by rw [h, endScalar_smul_id]⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  refine ⟨fun h W₀ => ?_, fun h X _ => (hcond X).2 (fsIndicator_eq_qdim h X)⟩
  set t := fun W : SimpleClass (DrinfeldCenter C) => endScalar ℂ (balancing W.rep).hom ^ (n + 1)
  have hsum : ∑ W, t W * qdim ℂ W.rep.1 ^ 2 =
      ∑ W : SimpleClass (DrinfeldCenter C), qdim ℂ W.rep.1 ^ 2 := by
    calc _ = ∑ W, ∑ j : SimpleClass C, (finrank ℂ (j.rep ⟶ W.rep.1) : ℂ) *
          (t W * qdim ℂ W.rep.1) * qdim ℂ j.rep := by
          refine Finset.sum_congr rfl fun W _ => ?_
          conv_lhs => rw [sq]; arg 2; arg 2
                      rw [(isSplittingFamily_simpleRep ℂ).qdim_eq_sum_finrank W.rep.1]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : SimpleClass C, globalDim ℂ C * qdim ℂ j.rep ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, ← globalDim_mul_fsIndicator, (hcond j.rep).1 (h _ inferInstance)]
          ring
      _ = globalDim ℂ (DrinfeldCenter C) := by
          rw [← Finset.mul_sum, ← globalDim_eq_sum_qdim_sq, globalDim_eq_sq, sq]
      _ = _ := (globalDim_eq_sum_qdim_sq (k := ℂ) (C := DrinfeldCenter C)).trans
          (Finset.sum_congr rfl fun W _ => congrArg (· ^ 2) (qdim_center W.rep))
  set d := fun W : SimpleClass (DrinfeldCenter C) => (qdim ℂ W.rep.1).re
  have hd : ∀ W, ((d W : ℝ) : ℂ) = qdim ℂ W.rep.1 := re_qdim_fst
  have hd0 : 0 < d W₀ ^ 2 := sq_pos_of_ne_zero fun h0 =>
    qdim_simple_ne_zero (k := ℂ) W₀.rep (by rw [qdim_center, ← hd, h0, Complex.ofReal_zero])
  have hnorm : ∀ W, ‖t W‖ = 1 := fun W => by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one (pow_orderOf_eq_one _)
      (isOfFinOrder_endScalar_balancing W).orderOf_pos.ne', one_pow]
  have hre : ∀ W, (t W).re ≤ 1 := fun W => (Complex.re_le_norm _).trans (hnorm W).le
  have hz : ∑ W, (1 - (t W).re) * d W ^ 2 = 0 := by
    have h' := congrArg Complex.re hsum
    simp only [← hd, ← Complex.ofReal_pow, Complex.re_sum, Complex.re_mul_ofReal,
      Complex.ofReal_re] at h'
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, h', sub_self]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun W _ =>
    mul_nonneg (sub_nonneg.2 (hre W)) (sq_nonneg _)).1 hz W₀ (Finset.mem_univ _)
  have h2 : (t W₀).re = 1 := (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hd0.ne')).symm
  have h3 : ‖t W₀‖ = (t W₀).re := (hnorm W₀).trans h2.symm
  exact Complex.ext (by simpa using h2)
    (by simpa using (Complex.re_eq_norm.1 h3.symm).2.symm)

/-- The Frobenius–Schur exponent is positive. -/
theorem fsExponent_pos : 0 < fsExponent ℂ C := by
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := DrinfeldCenter C)
  let := Fintype.ofFinite (SimpleClass (DrinfeldCenter C))
  have hpos : 0 < ∏ W : SimpleClass (DrinfeldCenter C),
      orderOf (endScalar ℂ (balancing W.rep).hom) :=
    Finset.prod_pos fun W _ => (isOfFinOrder_endScalar_balancing W).orderOf_pos
  exact (Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ ∀ X : C, Simple X →
    fsIndicator ℂ X n • 𝟙 (𝟙_ C) = catDim X}) ⟨_, hpos,
      (forall_fsIndicator_eq_catDim_iff hpos).2 fun W => orderOf_dvd_iff_pow_eq_one.1
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ W))⟩).1

/-- The balancing of every simple object of the centre is an `N`-th root of unity, `N` the
Frobenius–Schur exponent. -/
theorem endScalar_balancing_pow_fsExponent (W : SimpleClass (DrinfeldCenter C)) :
    endScalar ℂ (balancing W.rep).hom ^ fsExponent ℂ C = 1 :=
  (forall_fsIndicator_eq_catDim_iff fsExponent_pos).1
    (Nat.sInf_mem (Nat.nonempty_of_pos_sInf (fsExponent_pos (C := C)))).2 W

/-- The Frobenius–Schur exponent kills the balancing of every object of the centre. -/
theorem balancing_pow_fsExponent (Y : DrinfeldCenter C) :
    (End.of (balancing Y).hom ^ fsExponent ℂ C : End Y) = 1 :=
  balancing_pow_eq_one endScalar_balancing_pow_fsExponent Y

/-- The Frobenius–Schur exponent is the order of the T-matrix of the centre. -/
theorem orderOf_tMatrix_eq_fsExponent [Finite (SimpleClass (DrinfeldCenter C))] :
    letI := ribbonCategory (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
    orderOf (tMatrix ℂ (DrinfeldCenter C)) = fsExponent ℂ C := by
  let R := ribbonCategory (isNondegenerateSpherical_of_isFusionCategory ℂ (C := C))
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := DrinfeldCenter C)
  refine (orderOf_eq_iff fsExponent_pos).2
    ⟨(tMatrix_pow_eq_one_iff _).2 endScalar_balancing_pow_fsExponent, fun m hm hm0 h => ?_⟩
  exact (Nat.sInf_le (s := {n : ℕ | 0 < n ∧ ∀ X : C, Simple X →
    fsIndicator ℂ X n • 𝟙 (𝟙_ C) = catDim X}) ⟨hm0, (forall_fsIndicator_eq_catDim_iff hm0).2
      ((tMatrix_pow_eq_one_iff m).1 h)⟩).not_gt hm

end Complex

end Canon.DrinfeldCenter
