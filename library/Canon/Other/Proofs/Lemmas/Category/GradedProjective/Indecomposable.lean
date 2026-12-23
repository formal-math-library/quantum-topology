import Canon.Other.Proofs.Category.GradedProjective.Rank
import Canon.Other.Proofs.Lemmas.Category.LocalDecomposition
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Indecomposable graded projective modules

Over a field, when the homogeneous parts of the algebra are finite dimensional and bounded below,
every graded projective is a sum of ones with local endomorphism algebras, none of which is
isomorphic to a proper shift of itself. Those whose residue algebra is the ground field have
multiplicities, so the Grothendieck group is free on them when there are no others.

## Main statements

* `Canon.GradedProjective.IsAbsolutelyLocal`: endomorphisms are scalars plus nilpotents.
* `Canon.GradedProjective.linearIndependent_of`: their classes are independent.
* `Canon.GradedProjective.free_K0`: the Grothendieck group is free if all are absolutely local.
* `Canon.GradedProjective.eq_zero_of_multiplicity`: the multiplicities then determine a class.
-/

noncomputable section

namespace Canon.GradedProjective

open CategoryTheory Limits

section commRing

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜]

/-- The summand cut out by an idempotent endomorphism. -/
@[simps index deg idem]
def rangeObj (X : GradedProjective 𝒜) (e : X ⟶ X) (he : e ≫ e = e) : GradedProjective 𝒜 where
  index := X.index
  deg := X.deg
  idem := matrix e
  idem_mem := matrix_mem e
  idem_mul_idem := congrArg matrix he

instance : IsIdempotentComplete (GradedProjective 𝒜) where
  idempotents_split X p hp := by
    have h : matrix p * matrix p = matrix p := congrArg matrix hp
    exact ⟨rangeObj X p hp,
      homMk (X := rangeObj X p hp) (Y := X) (matrix (X := X) (Y := X) p) (matrix_mem p) h
        (matrix_mul_idem p),
      homMk (X := X) (Y := rangeObj X p hp) (matrix (X := X) (Y := X) p) (matrix_mem p)
        (idem_mul_matrix p) h,
      hom_ext h, hom_ext h⟩

end commRing

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜]

section nilpotent

variable {X : GradedProjective 𝒜}

/-- An endomorphism is absolutely local when it is a scalar up to a nilpotent one. -/
def IsAbsolutelyLocal (X : GradedProjective 𝒜) : Prop :=
  𝟙 X ≠ 0 ∧ ∀ f : End X, ∃ c : k, IsNilpotent (f - algebraMap k (End X) c)

lemma IsAbsolutelyLocal.isUnit_or_isNilpotent (h : IsAbsolutelyLocal X) (f : End X) :
    IsUnit f ∨ IsNilpotent f := by
  obtain ⟨c, hc⟩ := h.2 f
  rcases eq_or_ne c 0 with rfl | hc0
  · exact .inr (by simpa using hc)
  · refine .inl ?_
    have := (Commute.all c 1).eq
    rw [← add_sub_cancel (algebraMap k (End X) c) f]
    exact hc.isUnit_add_left_of_commute ((Ne.isUnit hc0).map _)
      (Algebra.commutes c _).symm

lemma IsAbsolutelyLocal.isLocalRing (h : IsAbsolutelyLocal X) : IsLocalRing (End X) := by
  have : Nontrivial (End X) := ⟨⟨1, 0, h.1⟩⟩
  exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f =>
    (h.isUnit_or_isNilpotent f).imp_right IsNilpotent.isUnit_one_sub

lemma not_isUnit_mul_of_isNilpotent {R : Type*} [Ring R] [Nontrivial R] {f : R}
    (h : IsNilpotent f) (g : R) : ¬IsUnit (g * f) := by
  rintro hu
  obtain ⟨n, hn⟩ := h
  induction n with
  | zero => simp at hn
  | succ n ih => exact ih (hu.mul_right_eq_zero.1 (by rw [mul_assoc, ← pow_succ', hn, mul_zero]))

end nilpotent

variable (hfin : ∀ n, (𝒜 n).FG) (hbdd : ∃ b, ∀ n < b, 𝒜 n = ⊥)

include hfin hbdd in
/-- A nonzero module is not isomorphic to a proper shift of itself. -/
lemma eq_zero_of_iso_shift {P : GradedProjective 𝒜} (hP : 𝟙 P ≠ 0) {n : ℤ}
    (e : (shift n).obj P ≅ P) : n = 0 := by
  have hm : ∀ m : ℤ, Nonempty ((shift (m * n)).obj P ≅ P) := fun m => by
    induction m using Int.induction_on with
    | zero => exact ⟨by rw [zero_mul]; exact shiftZeroIso P⟩
    | succ m ih =>
      obtain ⟨f⟩ := ih
      exact ⟨(shiftShiftIso P n (m * n) _ (by ring)).symm ≪≫ (shift _).mapIso e ≪≫ f⟩
    | pred m ih =>
      obtain ⟨f⟩ := ih
      exact ⟨(shift _).mapIso e.symm ≪≫
        shiftShiftIso P n ((-m - 1) * n) (-m * n) (by ring) ≪≫ f⟩
  obtain ⟨b, hb⟩ := bddBelow_support_finrank hbdd P P
  by_contra hn
  obtain ⟨m, hlt⟩ : ∃ m : ℤ, m * n < b := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨1 + |b|, by nlinarith [neg_abs_le b, abs_nonneg b]⟩
    · exact ⟨-1 - |b|, by nlinarith [neg_abs_le b, abs_nonneg b]⟩
  obtain ⟨f⟩ := hm m
  have := finiteDimensional_hom hfin ((shift (m * n)).obj P) P
  have h0 : f.hom = 0 := by
    have : Subsingleton ((shift (m * n)).obj P ⟶ P) :=
      Module.finrank_zero_iff.1 (hb _ hlt)
    exact Subsingleton.elim _ _
  exact hP (by rw [← f.inv_hom_id, h0, comp_zero])

include hfin in
/-- Every module is a sum of ones with local endomorphism algebras. -/
lemma exists_local_decomposition (X : GradedProjective 𝒜) :
    ∃ (n : ℕ) (Y : Fin n → GradedProjective 𝒜) (s : ∀ t, Y t ⟶ X) (r : ∀ t, X ⟶ Y t),
      (∀ t, s t ≫ r t = 𝟙 (Y t)) ∧ (∀ t t', t ≠ t' → s t ≫ r t' = 0) ∧
      ∑ t, r t ≫ s t = 𝟙 X ∧ (∀ t, IsLocalRing (End (Y t))) ∧
      K0.of X = ∑ t, K0.of (Y t) :=
  have := fun X : GradedProjective 𝒜 => finiteDimensional_hom hfin X X
  Canon.exists_local_decomposition k X

include hfin in
/-- A submodule holding the classes of all modules with local endomorphism algebras is
everything. -/
lemma span_local_eq_top (S : Submodule (LaurentPolynomial ℤ) (K0 𝒜))
    (h : ∀ Y : GradedProjective 𝒜, IsLocalRing (End Y) → K0.of Y ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 fun x hx => ?_
  clear hx
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction x using FreeAbelianGroup.induction_on with
  | zero => exact S.zero_mem
  | of X =>
    obtain ⟨n, Y, -, -, -, -, -, hY, hX⟩ := exists_local_decomposition hfin X
    exact (show K0.of X ∈ S from hX ▸ S.sum_mem fun t _ => h _ (hY t))
  | neg X hX => exact S.neg_mem hX
  | add a b ha hb => exact S.add_mem ha hb

section multiplicity

variable {P : GradedProjective 𝒜} (hP : IsAbsolutelyLocal P)

/-- The maps from `P` that no map back makes invertible. -/
def radHom (X : GradedProjective 𝒜) : Submodule k (P ⟶ X) where
  carrier := {f | ∀ g : X ⟶ P, ¬IsUnit (End.of (f ≫ g))}
  add_mem' {f f'} hf hf' g := by
    have := hP.isLocalRing
    rw [Preadditive.add_comp]
    exact IsLocalRing.nonunits_add (hf g) (hf' g)
  zero_mem' g := by
    have := hP.isLocalRing
    rw [zero_comp]
    exact not_isUnit_zero (M₀ := End P)
  smul_mem' c f hf g := by
    rw [Linear.smul_comp, ← Linear.comp_smul]
    exact hf (c • g)

include hfin in
lemma finrank_quotient_radHom_bicone {Y Y' : GradedProjective 𝒜} (b : BinaryBicone Y Y')
    (hb : b.IsBilimit) :
    Module.finrank k ((P ⟶ b.pt) ⧸ radHom hP b.pt) =
      Module.finrank k ((P ⟶ Y) ⧸ radHom hP Y) + Module.finrank k ((P ⟶ Y') ⧸ radHom hP Y') := by
  let φ : (P ⟶ b.pt) →ₗ[k] ((P ⟶ Y) ⧸ radHom hP Y) × ((P ⟶ Y') ⧸ radHom hP Y') :=
    ((radHom hP Y).mkQ.prodMap (radHom hP Y').mkQ) ∘ₗ
      (biconeHomEquiv' b hb P : (P ⟶ b.pt) ≃ₗ[k] _).toLinearMap
  have hφ : Function.Surjective φ :=
    ((Submodule.mkQ_surjective _).prodMap (Submodule.mkQ_surjective _)).comp
      (biconeHomEquiv' b hb P).surjective
  have hker : LinearMap.ker φ = radHom hP b.pt := by
    ext f
    have : f ∈ LinearMap.ker φ ↔ f ≫ b.fst ∈ radHom hP Y ∧ f ≫ b.snd ∈ radHom hP Y' := by
      simp [φ, biconeHomEquiv', Submodule.Quotient.mk_eq_zero]
    rw [this]
    refine ⟨fun h g => ?_, fun h => ⟨fun g => ?_, fun g => ?_⟩⟩
    · have := hP.isLocalRing
      rw [← Category.id_comp g, ← bicone_total b hb, Preadditive.add_comp, Preadditive.comp_add,
        Category.assoc, Category.assoc, ← Category.assoc f, ← Category.assoc f b.snd]
      exact IsLocalRing.nonunits_add (h.1 _) (h.2 _)
    · rw [Category.assoc]; exact h _
    · rw [Category.assoc]; exact h _
  have := finiteDimensional_hom hfin P Y
  have := finiteDimensional_hom hfin P Y'
  rw [← hker, (φ.quotKerEquivOfSurjective hφ).finrank_eq, Module.finrank_prod]

/-- The multiplicity of `P` as a summand, on the Grothendieck group. -/
def multiplicity : K0 𝒜 →+ ℤ :=
  SplitK0.lift (fun X => (Module.finrank k ((P ⟶ X) ⧸ radHom hP X) : ℤ))
    (fun X Y e => congrArg Nat.cast (LinearEquiv.finrank_eq
      (Submodule.Quotient.equiv (radHom hP X) (radHom hP Y)
        (Linear.homCongr k (Iso.refl P) e) (by
          ext f
          simp only [Submodule.mem_map, LinearEquiv.coe_coe]
          refine ⟨?_, fun h => ⟨f ≫ e.inv, fun g => ?_, by simp [Linear.homCongr]⟩⟩
          · rintro ⟨f, hf, rfl⟩ g
            simpa [Linear.homCongr] using hf (e.hom ≫ g)
          · rw [Category.assoc]; exact h _))))
    (fun X Y b hb => by exact_mod_cast finrank_quotient_radHom_bicone hfin hP b hb)

lemma multiplicity_of (X : GradedProjective 𝒜) :
    multiplicity hfin hP (K0.of X) = (Module.finrank k ((P ⟶ X) ⧸ radHom hP X) : ℤ) :=
  SplitK0.lift_of _ _ _ X

include hP in
lemma multiplicity_self {X : GradedProjective 𝒜} (e : P ≅ X) :
    multiplicity hfin hP (K0.of X) = 1 := by
  rw [← K0.of_eq_of_iso e, multiplicity_of, Nat.cast_eq_one]
  have := hP.isLocalRing
  refine finrank_eq_one (Submodule.Quotient.mk (𝟙 P)) (fun h => ?_) fun w => ?_
  · rw [Submodule.Quotient.mk_eq_zero] at h
    refine h (𝟙 P) ?_
    rw [Category.comp_id]
    exact isUnit_one
  · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨c, hc⟩ := hP.2 f
    refine ⟨c, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    intro g
    show ¬IsUnit (End.of g * End.of (c • 𝟙 P - f))
    rw [show End.of (c • 𝟙 P - f) = -(End.of f - algebraMap k (End P) c) by
      rw [neg_sub, Algebra.algebraMap_eq_smul_one]; rfl]
    exact not_isUnit_mul_of_isNilpotent hc.neg g

lemma multiplicity_eq_zero {Y : GradedProjective 𝒜} (hY : IsLocalRing (End Y))
    (h : IsEmpty (P ≅ Y)) : multiplicity hfin hP (K0.of Y) = 0 := by
  rw [multiplicity_of, Nat.cast_eq_zero]
  have : radHom hP Y = ⊤ := eq_top_iff.2 fun f _ g hu => by
    obtain ⟨u, hu⟩ := hu
    have h1 : f ≫ g ≫ (↑u⁻¹ : End P) = 𝟙 P := by
      rw [← Category.assoc]
      exact (congrArg (fun z : End P => ↑u⁻¹ * z) hu).symm.trans u.inv_mul
    exact h.false (nonempty_iso_of_retract _ _ h1 hP.1).some
  rw [this]
  have : Subsingleton ((P ⟶ Y) ⧸ (⊤ : Submodule k (P ⟶ Y))) :=
    Submodule.Quotient.subsingleton_iff.2 rfl
  exact Module.finrank_zero_of_subsingleton

end multiplicity

/-- Shifts of absolutely local modules are absolutely local. -/
lemma IsAbsolutelyLocal.shift {P : GradedProjective 𝒜} (hP : IsAbsolutelyLocal P) (n : ℤ) :
    IsAbsolutelyLocal ((GradedProjective.shift n).obj P) := by
  refine ⟨fun h => hP.1 (hom_ext (congrArg matrix h :)), fun f => ?_⟩
  let g : End P := homMk (X := P) (Y := P)
    (matrix (X := (GradedProjective.shift n).obj P) (Y := (GradedProjective.shift n).obj P) f)
    (fun i j => (add_sub_add_right_eq_sub (P.deg i) (P.deg j) n) ▸
      matrix_mem (X := (GradedProjective.shift n).obj P) (Y := (GradedProjective.shift n).obj P)
        f i j)
    (idem_mul_matrix (X := (GradedProjective.shift n).obj P) f)
    (matrix_mul_idem (Y := (GradedProjective.shift n).obj P) f)
  obtain ⟨c, m, hm⟩ := hP.2 g
  refine ⟨c, m, ?_⟩
  have e : f - algebraMap k (End ((GradedProjective.shift n).obj P)) c =
      (GradedProjective.shift n).mapEnd P (g - algebraMap k (End P) c) := hom_ext rfl
  rw [e, ← map_pow, hm]
  exact hom_ext rfl

include hfin hbdd in
open scoped Classical in
/-- The multiplicity of a shift of a member of a family of absolutely local modules, no two related
by a shift, reads off a coefficient. -/
lemma multiplicity_smul_of {ι : Type*} {Y : ι → GradedProjective 𝒜}
    (hY : ∀ a, IsAbsolutelyLocal (Y a))
    (hne : ∀ a b n, Nonempty ((GradedProjective.shift n).obj (Y a) ≅ Y b) → a = b) (a b : ι)
    (n : ℤ) (c : LaurentPolynomial ℤ) :
    multiplicity hfin ((hY b).shift n) (c • K0.of (Y a)) = if a = b then c.coeff n else 0 := by
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq]; split_ifs <;> simp
  | C_mul_T m r =>
    rw [eq_intCast LaurentPolynomial.C r, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul,
      K0.T_smul_of]
    have hc : (r : LaurentPolynomial ℤ) * LaurentPolynomial.T m =
      AddMonoidAlgebra.single m r := by
      rw [← eq_intCast LaurentPolynomial.C r, LaurentPolynomial.single_eq_C_mul_T]
    by_cases h : a = b ∧ m = n
    · obtain ⟨rfl, rfl⟩ := h
      rw [multiplicity_self hfin _ (Iso.refl _), hc]
      simp [-LaurentPolynomial.single_eq_C_mul_T]
    · rw [multiplicity_eq_zero hfin _ ((hY a).shift m).isLocalRing ⟨fun e => h ?_⟩]
      · split_ifs with hab
        · have hm : m ≠ n := fun hm => h ⟨hab, hm⟩
          rw [hc]
          simp [-LaurentPolynomial.single_eq_C_mul_T, hm]
        · simp
      · have e' := (shiftShiftIso (Y b) n (-m) (n - m) (by ring)).symm ≪≫
          (GradedProjective.shift (-m)).mapIso e ≪≫ shiftShiftIso (Y a) m (-m) 0 (by ring) ≪≫
          shiftZeroIso (Y a)
        obtain rfl := hne b a _ ⟨e'⟩
        have := eq_zero_of_iso_shift hfin hbdd (hY b).1 e'
        exact ⟨rfl, by omega⟩

include hfin hbdd in
/-- Classes of absolutely local modules, no two related by a shift, are independent over Laurent
polynomials. -/
theorem linearIndependent_of {ι : Type*} {Y : ι → GradedProjective 𝒜}
    (hY : ∀ a, IsAbsolutelyLocal (Y a))
    (hne : ∀ a b n, Nonempty ((GradedProjective.shift n).obj (Y a) ≅ Y b) → a = b) :
    LinearIndependent (LaurentPolynomial ℤ) fun a => K0.of (Y a) := by
  classical
  rw [linearIndependent_iff']
  intro s l hl b hb
  ext n
  have h := congrArg (multiplicity hfin ((hY b).shift n)) hl
  simp only [map_sum, multiplicity_smul_of hfin hbdd hY hne, map_zero, Finset.sum_ite_eq', hb,
    if_true] at h
  simpa using h

include hfin in
/-- There are modules with local endomorphism algebras, no two related by a shift, whose classes
span. -/
theorem exists_local_representatives :
    ∃ s : Set (GradedProjective 𝒜), (∀ a : s, IsLocalRing (End a.1)) ∧
      (∀ (a b : s) (n : ℤ), Nonempty ((GradedProjective.shift n).obj a.1 ≅ b.1) → a = b) ∧
      Submodule.span (LaurentPolynomial ℤ) (Set.range fun a : s => K0.of a.1) = ⊤ := by
  let L := {Y : GradedProjective 𝒜 // IsLocalRing (End Y)}
  let r : Setoid L :=
    { r := fun Y Z => ∃ n, Nonempty ((GradedProjective.shift n).obj Y.1 ≅ Z.1)
      iseqv :=
      { refl := fun Y => ⟨0, ⟨shiftZeroIso Y.1⟩⟩
        symm := fun {Y Z} ⟨n, ⟨e⟩⟩ => ⟨-n, ⟨(GradedProjective.shift (-n)).mapIso e.symm ≪≫
          shiftShiftIso Y.1 n (-n) 0 (by ring) ≪≫ shiftZeroIso Y.1⟩⟩
        trans := fun {X Y Z} ⟨m, ⟨e⟩⟩ ⟨n, ⟨e'⟩⟩ => ⟨m + n, ⟨(shiftShiftIso X.1 m n _ rfl).symm ≪≫
          (GradedProjective.shift n).mapIso e ≪≫ e'⟩⟩ } }
  refine ⟨Set.range fun a : Quotient r => a.out.1, fun ⟨_, a, ha⟩ => ha ▸ a.out.2,
    ?_, span_local_eq_top hfin _ fun Y hY => ?_⟩
  · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ n he
    obtain rfl : a = b := by
      rw [← Quotient.out_eq a, ← Quotient.out_eq b]
      exact Quotient.sound ⟨n, he⟩
    rfl
  obtain ⟨n, ⟨e⟩⟩ := Quotient.mk_out (s := r) ⟨Y, hY⟩
  rw [← K0.of_eq_of_iso e, ← K0.T_smul_of]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, _, rfl⟩, rfl⟩)

include hfin hbdd in
/-- If all modules with local endomorphism algebras are absolutely local, a class in which none of
them occurs is zero. -/
theorem eq_zero_of_multiplicity
    (hloc : ∀ Y : GradedProjective 𝒜, IsLocalRing (End Y) → IsAbsolutelyLocal Y) {x : K0 𝒜}
    (h : ∀ (Y : GradedProjective 𝒜) (hY : IsAbsolutelyLocal Y), multiplicity hfin hY x = 0) :
    x = 0 := by
  classical
  obtain ⟨s, hs, hne, hspan⟩ := exists_local_representatives hfin
  obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (hspan.ge (Submodule.mem_top (x := x)))
  refine Finset.sum_eq_zero fun b hb => absurd ?_ (Finsupp.mem_support_iff.1 hb)
  ext n
  have h' := h _ ((hloc _ (hs b)).shift n)
  rw [Finsupp.sum, map_sum] at h'
  simp only [multiplicity_smul_of hfin hbdd (fun a => hloc _ (hs a)) hne] at h'
  rw [Finset.sum_eq_single_of_mem b hb] at h'
  · simpa using h'
  · exact fun a _ ha => if_neg ha

include hfin hbdd in
/-- If all modules with local endomorphism algebras are absolutely local, the Grothendieck group
is free. -/
theorem free_K0 (h : ∀ Y : GradedProjective 𝒜, IsLocalRing (End Y) → IsAbsolutelyLocal Y) :
    Module.Free (LaurentPolynomial ℤ) (K0 𝒜) := by
  obtain ⟨s, hY, hne, hspan⟩ := exists_local_representatives hfin
  exact Module.Free.of_basis
    (Module.Basis.mk (linearIndependent_of hfin hbdd (fun a => h _ (hY a)) hne) hspan.ge)

end Canon.GradedProjective

end
