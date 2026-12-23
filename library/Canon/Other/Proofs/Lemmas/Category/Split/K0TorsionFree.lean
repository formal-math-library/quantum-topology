import Canon.Other.Proofs.Lemmas.Category.LocalDecomposition
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Torsion-free split Grothendieck groups of graded categories

In an idempotent complete linear category over a field with finite dimensional hom spaces the
classes of the objects with local endomorphism rings, one from each isomorphism class, form a
basis of the split Grothendieck group. A self-equivalence permutes them, so if no nonzero object
is periodic under it, the group has no torsion over Laurent polynomials acting through it.

## Main statements

* `Canon.SplitK0.localBasis`: the basis.
* `Canon.SplitK0.eq_zero_of_laurentAction_eq_zero`: there is no torsion.
-/

noncomputable section

namespace Canon

open CategoryTheory CategoryTheory.Limits

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The maps from an object with local endomorphism ring that no map back makes invertible. -/
def radicalHom (P : C) [IsLocalRing (End P)] (X : C) : Submodule k (P ⟶ X) where
  carrier := {f | ∀ g : X ⟶ P, ¬IsUnit (End.of (f ≫ g))}
  add_mem' {f f'} hf hf' g := by
    rw [Preadditive.add_comp]
    exact IsLocalRing.nonunits_add (hf g) (hf' g)
  zero_mem' g := by
    rw [zero_comp]
    exact not_isUnit_zero (M₀ := End P)
  smul_mem' c f hf g := by
    rw [Linear.smul_comp, ← Linear.comp_smul]
    exact hf (c • g)

namespace SplitK0

variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] (P : C) [IsLocalRing (End P)]

/-- The dimension of the maps from `P` to an object modulo the radical ones, on classes. -/
def localMultiplicity : SplitK0 C →+ ℤ :=
  lift (fun X => (Module.finrank k ((P ⟶ X) ⧸ radicalHom k P X) : ℤ))
    (fun X Y e => congrArg Nat.cast (LinearEquiv.finrank_eq
      (Submodule.Quotient.equiv (radicalHom k P X) (radicalHom k P Y)
        (Linear.homCongr k (Iso.refl P) e) (by
          ext f
          simp only [Submodule.mem_map, LinearEquiv.coe_coe]
          refine ⟨?_, fun h => ⟨f ≫ e.inv, fun g => ?_, by simp [Linear.homCongr]⟩⟩
          · rintro ⟨f, hf, rfl⟩ g
            simpa [Linear.homCongr] using hf (e.hom ≫ g)
          · rw [Category.assoc]; exact h _))))
    (fun X Y b hb => by
      let φ : (P ⟶ b.pt) →ₗ[k] ((P ⟶ X) ⧸ radicalHom k P X) × ((P ⟶ Y) ⧸ radicalHom k P Y) :=
        ((radicalHom k P X).mkQ.prodMap (radicalHom k P Y).mkQ) ∘ₗ
          (Linear.rightComp k P b.fst).prod (Linear.rightComp k P b.snd)
      have hφ : Function.Surjective φ := by
        refine ((Submodule.mkQ_surjective _).prodMap (Submodule.mkQ_surjective _)).comp ?_
        intro p
        exact ⟨p.1 ≫ b.inl + p.2 ≫ b.inr, by simp⟩
      have hker : LinearMap.ker φ = radicalHom k P b.pt := by
        ext f
        have : f ∈ LinearMap.ker φ ↔
            f ≫ b.fst ∈ radicalHom k P X ∧ f ≫ b.snd ∈ radicalHom k P Y := by
          simp [φ, Submodule.Quotient.mk_eq_zero]
        rw [this]
        refine ⟨fun h g => ?_, fun h => ⟨fun g => ?_, fun g => ?_⟩⟩
        · rw [← Category.id_comp g, ← IsBilimit.binary_total hb, Preadditive.add_comp,
              Preadditive.comp_add,
            Category.assoc, Category.assoc, ← Category.assoc f, ← Category.assoc f b.snd]
          exact IsLocalRing.nonunits_add (h.1 _) (h.2 _)
        · rw [Category.assoc]; exact h _
        · rw [Category.assoc]; exact h _
      rw [← hker, (φ.quotKerEquivOfSurjective hφ).finrank_eq, Module.finrank_prod]
      push_cast
      rfl)

lemma localMultiplicity_of (X : C) :
    localMultiplicity k P (of X) = (Module.finrank k ((P ⟶ X) ⧸ radicalHom k P X) : ℤ) :=
  lift_of _ _ _ X

lemma localMultiplicity_self : localMultiplicity k P (of P) ≠ 0 := by
  rw [localMultiplicity_of, Nat.cast_ne_zero]
  have : Nontrivial ((P ⟶ P) ⧸ radicalHom k P P) :=
    Submodule.Quotient.nontrivial_iff.2 fun h =>
      (h ▸ Submodule.mem_top : 𝟙 P ∈ radicalHom k P P) (𝟙 P)
        (by rw [Category.comp_id]; exact isUnit_one)
  exact (Module.finrank_pos).ne'

lemma localMultiplicity_eq_zero {Y : C} [IsLocalRing (End Y)] (h : IsEmpty (P ≅ Y)) :
    localMultiplicity k P (of Y) = 0 := by
  rw [localMultiplicity_of, Nat.cast_eq_zero]
  have hP : 𝟙 P ≠ 0 := fun hz => (one_ne_zero (α := End P)) hz
  have : radicalHom k P Y = ⊤ := eq_top_iff.2 fun f _ g hu => by
    obtain ⟨u, hu⟩ := hu
    have h1 : f ≫ g ≫ (↑u⁻¹ : End P) = 𝟙 P := by
      rw [← Category.assoc]
      exact (congrArg (fun z : End P => ↑u⁻¹ * z) hu).symm.trans u.inv_mul
    exact h.false (nonempty_iso_of_retract _ _ h1 hP).some
  have : Subsingleton ((P ⟶ Y) ⧸ radicalHom k P Y) := Submodule.Quotient.subsingleton_iff.2 this
  exact Module.finrank_zero_of_subsingleton

end SplitK0

variable (C) in
/-- The isomorphism relation on the objects with local endomorphism rings. -/
def localObjectSetoid : Setoid {Y : C // IsLocalRing (End Y)} where
  r Y Z := Nonempty (Y.1 ≅ Z.1)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩

variable (C) in
/-- The isomorphism classes of objects with local endomorphism rings. -/
abbrev LocalClass : Type u := Quotient (localObjectSetoid C)

namespace SplitK0

/-- The class in the group of an isomorphism class of objects. -/
def ofLocalClass : LocalClass C → SplitK0 C :=
  Quotient.lift (fun Y => of Y.1) fun _ _ ⟨e⟩ => of_eq_of_iso e

variable [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [IsIdempotentComplete C]

include k in
omit [IsIdempotentComplete C] in
lemma linearIndependent_ofLocalClass :
    LinearIndependent ℤ (ofLocalClass (C := C)) := by
  classical
  rw [linearIndependent_iff']
  intro s l hl q hq
  induction q using Quotient.inductionOn with
  | h P =>
    have := P.2
    have h := congrArg (localMultiplicity k P.1) hl
    rw [map_sum, map_zero, Finset.sum_eq_single (Quotient.mk _ P)] at h
    · rw [map_zsmul, smul_eq_mul, mul_eq_zero] at h
      exact h.resolve_right (localMultiplicity_self k P.1)
    · intro q _ hne
      induction q using Quotient.inductionOn with
      | h Y =>
        have := Y.2
        rw [map_zsmul, show localMultiplicity k P.1 (ofLocalClass (Quotient.mk _ Y)) = 0 from
          localMultiplicity_eq_zero k P.1 ⟨fun e => hne (Quotient.sound ⟨e.symm⟩)⟩, smul_zero]
    · exact fun h => absurd hq h

include k in
lemma span_ofLocalClass : ⊤ ≤ Submodule.span ℤ (Set.range (ofLocalClass (C := C))) := by
  intro x hx
  clear hx
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction x using FreeAbelianGroup.induction_on with
  | zero => exact zero_mem _
  | of X =>
    obtain ⟨n, Y, -, -, -, -, -, hY, hX⟩ := exists_local_decomposition k X
    show of X ∈ _
    rw [hX]
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.subset_span ⟨Quotient.mk _ ⟨Y t, hY t⟩, rfl⟩
  | neg X hX => exact neg_mem hX
  | add a b ha hb => exact add_mem ha hb

/-- The classes of the objects with local endomorphism rings form a basis. -/
def localBasis : Module.Basis (LocalClass C) ℤ (SplitK0 C) :=
  Module.Basis.mk (linearIndependent_ofLocalClass k) (span_ofLocalClass k)

lemma localBasis_apply (q : LocalClass C) : localBasis k (C := C) q = ofLocalClass q :=
  Module.Basis.mk_apply (linearIndependent_ofLocalClass k) (span_ofLocalClass k) q

omit [Linear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [IsIdempotentComplete C] in
lemma isLocalRing_end_obj (e : C ≌ C) [e.functor.Additive] {Y : C} (h : IsLocalRing (End Y)) :
    IsLocalRing (End (e.functor.obj Y)) := by
  let φ : End Y ≃+* End (e.functor.obj Y) :=
    { e.fullyFaithfulFunctor.mulEquivEnd Y with
      map_add' := fun f g => e.functor.map_add }
  have := φ.symm.toEquiv.nontrivial
  exact ⟨fun {a b} hab => by
    have hab' : φ.symm a + φ.symm b = 1 := by rw [← map_add, hab, map_one]
    exact (IsLocalRing.isUnit_or_isUnit_of_add_one hab').imp (fun hu => by simpa using hu.map φ)
      fun hu => by simpa using hu.map φ⟩

/-- A self-equivalence permutes the classes. -/
def mapLocalClass (e : C ≌ C) [e.functor.Additive] : LocalClass C → LocalClass C :=
  Quotient.map' (fun Y => ⟨e.functor.obj Y.1, isLocalRing_end_obj e Y.2⟩)
    fun _ _ ⟨i⟩ => ⟨e.functor.mapIso i⟩

omit [Linear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [IsIdempotentComplete C] in
lemma mapLocalClass_injective (e : C ≌ C) [e.functor.Additive] :
    Function.Injective (mapLocalClass e) := by
  intro a b
  induction a using Quotient.inductionOn with
  | h Y =>
    induction b using Quotient.inductionOn with
    | h Z =>
      intro h
      obtain ⟨i⟩ := Quotient.exact h
      exact Quotient.sound ⟨e.fullyFaithfulFunctor.preimageIso i⟩

omit [Linear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [IsIdempotentComplete C] in
lemma iterate_mapLocalClass_mk (e : C ≌ C) [e.functor.Additive] (m : ℕ)
    (Y : {Y : C // IsLocalRing (End Y)}) :
    ∃ h, (mapLocalClass e)^[m] (Quotient.mk _ Y) =
      Quotient.mk _ ⟨(e.functor.obj)^[m] Y.1, h⟩ := by
  induction m with
  | zero => exact ⟨Y.2, rfl⟩
  | succ m ih =>
    obtain ⟨h, hm⟩ := ih
    refine ⟨by rw [Function.iterate_succ_apply']; exact isLocalRing_end_obj e h, ?_⟩
    simp only [Function.iterate_succ_apply', hm]
    rfl

lemma repr_map (e : C ≌ C) [e.functor.Additive] (y : SplitK0 C) :
    (localBasis k (C := C)).repr (map e.functor y) =
      Finsupp.mapDomain (mapLocalClass e) ((localBasis k (C := C)).repr y) := by
  set b := localBasis k (C := C)
  have hlin : b.repr.toLinearMap ∘ₗ (map e.functor).toIntLinearMap =
      (Finsupp.lmapDomain ℤ ℤ (mapLocalClass e)) ∘ₗ b.repr.toLinearMap := b.ext fun q => by
    induction q using Quotient.inductionOn with
    | h Y =>
      have e₁ : b (Quotient.mk _ Y) = of Y.1 := localBasis_apply k _
      have e₂ : map e.functor (of Y.1) = b (mapLocalClass e (Quotient.mk _ Y)) :=
        (map_of e.functor Y.1).trans (localBasis_apply k (mapLocalClass e (Quotient.mk _ Y))).symm
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AddMonoidHom.coe_toIntLinearMap,
        Module.Basis.repr_self, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [e₁, e₂, Module.Basis.repr_self]
  exact LinearMap.congr_fun hlin y

lemma repr_laurentAction_T (e : C ≌ C) [e.functor.Additive] (m : ℕ) (y : SplitK0 C) :
    (localBasis k (C := C)).repr (laurentAction e (LaurentPolynomial.T (m : ℤ)) y) =
      Finsupp.mapDomain (mapLocalClass e)^[m] ((localBasis k (C := C)).repr y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ : laurentAction e (LaurentPolynomial.T ((m + 1 : ℕ) : ℤ)) y =
        map e.functor (laurentAction e (LaurentPolynomial.T (m : ℤ)) y) := by
      rw [Nat.cast_succ, add_comm, LaurentPolynomial.T_add, map_mul, laurentAction_T e 1, zpow_one]
      rfl
    rw [h₁, repr_map, ih, ← Finsupp.mapDomain_comp, Function.iterate_succ']

lemma repr_laurentAction_toLaurent (e : C ≌ C) [e.functor.Additive] (p : Polynomial ℤ)
    (y : SplitK0 C) :
    (localBasis k (C := C)).repr (laurentAction e (Polynomial.toLaurent p) y) =
      p.sum fun m r => r • Finsupp.mapDomain (mapLocalClass e)^[m]
        ((localBasis k (C := C)).repr y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.sum_add_index, ← hp, ← hq, ← map_add]
    · rw [map_add Polynomial.toLaurent, map_add (laurentAction e)]
      rfl
    · exact fun _ => zero_smul _ _
    · exact fun _ _ _ => add_smul _ _ _
  | monomial m r =>
    rw [Polynomial.sum_monomial_index, ← repr_laurentAction_T, ← map_zsmul]
    rotate_left
    · exact zero_smul _ _
    congr 1
    rw [Polynomial.toLaurent_C_mul_T, eq_intCast LaurentPolynomial.C, ← zsmul_eq_mul,
      map_zsmul]
    rfl

include k in
/-- If no nonzero object is periodic under a self-equivalence, Laurent polynomials acting
through it have no torsion in the split Grothendieck group. -/
theorem eq_zero_of_laurentAction_eq_zero (e : C ≌ C) [e.functor.Additive]
    (h : ∀ Y : C, 𝟙 Y ≠ 0 → ∀ m : ℕ, 0 < m → IsEmpty ((e.functor.obj)^[m] Y ≅ Y))
    {c : LaurentPolynomial ℤ} (hc : c ≠ 0) {x : SplitK0 C}
    (hx : laurentAction e c x = 0) : x = 0 := by
  classical
  set π := mapLocalClass e
  have hπ : ∀ (m : ℕ) q, 0 < m → π^[m] q ≠ q := fun m q hm => by
    induction q using Quotient.inductionOn with
    | h Y =>
      obtain ⟨hY, hq⟩ := iterate_mapLocalClass_mk e m Y
      rw [hq]
      intro he
      obtain ⟨i⟩ := Quotient.exact he
      have := Y.2
      exact (h Y.1 (fun hz => (one_ne_zero (α := End Y.1)) hz) m hm).false i
  set b := localBasis k (C := C)
  obtain ⟨N, p, hp⟩ := c.exists_T_pow
  have hp0 : p ≠ 0 := fun hz => hc ((LaurentPolynomial.isUnit_T (N : ℤ)).mul_left_eq_zero.1
    (by rw [← hp, hz, map_zero]))
  have hsum : ∑ m ∈ p.support,
      p.coeff m • Finsupp.mapDomain π^[m] (b.repr x) = 0 := by
    refine (repr_laurentAction_toLaurent k e p x).symm.trans ?_
    rw [hp, mul_comm, map_mul]
    show b.repr (laurentAction e (LaurentPolynomial.T (N : ℤ)) (laurentAction e c x)) = 0
    rw [hx, map_zero, map_zero]
  by_contra hx0
  have hv : b.repr x ≠ 0 := by simpa using hx0
  set v := b.repr x
  let r : v.support → v.support → Prop := fun a a' => ∃ i, 0 < i ∧ π^[i] a.1 = a'.1
  have : IsTrans v.support r := ⟨fun a a' a'' ⟨i, hi, hi'⟩ ⟨j, _, hj'⟩ =>
    ⟨j + i, by omega, by rw [Function.iterate_add_apply, hi', hj']⟩⟩
  have : Std.Irrefl r := ⟨fun a ⟨i, hi, hi'⟩ => hπ i a.1 hi hi'⟩
  obtain ⟨⟨q, hq⟩, -, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
    ⟨⟨_, (Finsupp.support_nonempty_iff.2 hv).choose_spec⟩, trivial⟩
  set m₀ := p.natTrailingDegree
  have hval : ∀ m ∈ p.support,
      Finsupp.mapDomain (π^[m]) v (π^[m₀] q) = if m = m₀ then v q else 0 := by
    intro m hm
    have hinj := (mapLocalClass_injective e).iterate m
    have hle : m₀ ≤ m := Polynomial.natTrailingDegree_le_of_mem_supp m hm
    split_ifs with heq
    · subst heq
      exact Finsupp.mapDomain_apply hinj v q
    rw [← Finsupp.notMem_support_iff, Finsupp.mapDomain_support_of_injective hinj]
    simp only [Finset.mem_image, not_exists, not_and]
    intro q' hq' he
    refine hmin ⟨q', hq'⟩ trivial ⟨m - m₀, by omega, (mapLocalClass_injective e).iterate m₀ ?_⟩
    rwa [← Function.iterate_add_apply, Nat.add_sub_cancel' hle]
  have h₃ := DFunLike.congr_fun hsum (π^[m₀] q)
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h₃
  rw [Finset.sum_congr rfl fun m hm => by rw [hval m hm]] at h₃
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq'] at h₃
  rw [if_pos (Polynomial.natTrailingDegree_mem_support_of_nonzero hp0)] at h₃
  exact mul_ne_zero (Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp0)
    (Finsupp.mem_support_iff.1 hq) h₃

end SplitK0

end Canon

end
