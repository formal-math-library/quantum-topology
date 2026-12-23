import Canon.Other.Proofs.Category.Center.Abelian
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Fusion
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.LoopsEquivalence
import Canon.Other.Proofs.Lemmas.Category.Fusion.GlobalDimPositive

/-!
# Loops in a spherical fusion category

In a spherical fusion category in characteristic zero the weights of induction are the dimensions,
along every finite splitting family: every object has an induced object and the dimension of the
category is nonzero. So a category whose morphisms are loop components, in which every object is
stood for, is completed to the Drinfeld centre.

## Main statements

* `Canon.DrinfeldCenter.exists_equivalence_of_loops_fusion`: the equivalence with the centre.
-/

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory Limits

noncomputable section

namespace Canon

universe w v u r

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] [IsFusionCategory k C] {ι : Type r} [Fintype ι] {s : ι → C}

/-- In a spherical fusion category in characteristic zero the squared dimensions along a splitting
family do not sum to zero. -/
theorem IsSplittingFamily.sum_qdim_sq_ne_zero [CharZero k] [IsSpherical C]
    (hs : IsSplittingFamily k s) : ∑ l, qdim k (s l) * qdim k (s l) ≠ 0 := by
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  have := simple_unit k (C := C)
  choose f hf using fun c : SimpleClass C => hs.exists_iso_of_simple c.rep
  have hbij : Function.Bijective f := by
    refine ⟨fun c c' hcc => ?_, fun l => ?_⟩
    · rw [← SimpleClass.mk_rep c, ← SimpleClass.mk_rep c', SimpleClass.mk_eq_mk_iff]
      exact ⟨(hf c).some ≪≫ eqToIso (congrArg s hcc) ≪≫ (hf c').some.symm⟩
    · have := hs.simple l
      exact ⟨SimpleClass.mk (s l),
        hs.eq_of_iso ((hf _).some.symm ≪≫ (SimpleClass.rep_mk (s l)).some)⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective f hbij) fun l => qdim k (s l) * qdim k (s l)]
  refine ne_of_eq_of_ne ?_ (globalDim_ne_zero_of_charZero k (C := C))
  rw [globalDim_eq_sum_qdim_sq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sq, Equiv.ofBijective_apply,
    show qdim k (s (f c)) = qdim k c.rep by rw [qdim, qdim, catDim_congr (hf c).some]]

namespace DrinfeldCenter

variable {u : ι} (e : s u ≅ 𝟙_ C)

include e in
omit [Fintype ι] in
/-- The member isomorphic to the unit has dimension one. -/
theorem qdim_eq_one_of_iso_unit : qdim k (s u) = 1 := by
  have := simple_unit k (C := C)
  rw [qdim, catDim_congr e, catDim_unit, endScalar_id]

include k in
/-- The identity of the unit of a fusion category is not zero. -/
theorem id_unit_ne_zero : 𝟙 (𝟙_ C) ≠ 0 :=
  haveI := simple_unit k (C := C)
  id_nonzero _

include e in
omit [Fintype ι] in
/-- The weight of the unit member closes a loop to the identity. -/
theorem qdim_smul_leftQuantumTrace_unit :
    qdim k (s u) • leftQuantumTrace (PivotalCategory.pivotalIso (s u)).hom = 𝟙 (𝟙_ C) := by
  rw [qdim_eq_one_of_iso_unit e, one_smul]
  exact (catDim_congr e).trans catDim_unit

variable (hs : IsSplittingFamily k s)

include hs in
omit [Fintype ι] in
/-- The members have nonzero dimension. -/
theorem qdim_member_ne_zero (l : ι) : qdim k (s l) ≠ 0 :=
  haveI := hs.simple l
  qdim_simple_ne_zero _

variable [IsSpherical C]

/-- Along a finite splitting family every object has an induced object. -/
theorem exists_isInduced_fusion (X : C) :
    ∃ Y i p, IsInduced hs e (fun l => PivotalCategory.pivotalIso (s l))
      (fun l => qdim k (s l)) X Y i p :=
  haveI := CategoryTheory.Abelian.hasFiniteBiproducts (C := C)
  exists_isInduced hs e (id_unit_ne_zero (k := k))
    (fun l => rightQuantumTrace_pivotalIso_inv (s l)) (qdim_member_ne_zero hs)
    (qdim_smul_leftQuantumTrace_unit e) X

attribute [local instance] karoubiLinear Mat_.linear

variable {D : Type*} [Category* D] [Preadditive D] [Linear k D] {P : D → C}
  {Y : D → DrinfeldCenter C} {i : ∀ V, P V ⟶ (Y V).1} {p : ∀ V, (Y V).1 ⟶ P V}
  (H : ∀ V, IsInduced hs e (fun l => PivotalCategory.pivotalIso (s l)) (fun l => qdim k (s l))
    (P V) (Y V) (i V) (p V))
  (θ : ∀ V W : D, (V ⟶ W) ≃ₗ[k] Loops s (P V) (P W))
  (hθ : ∀ (U V W : D) (f : U ⟶ V) (g : V ⟶ W),
    θ U W (f ≫ g) = loopsComp hs (θ U V f) (θ V W g))

/-- The functor to the induced objects, weighted by the dimensions. -/
abbrev fusionLoopsFunctor : D ⥤ DrinfeldCenter C :=
  loopsFunctor hs e (fun l => qdim k (s l)) (id_unit_ne_zero (k := k))
    (fun l => rightQuantumTrace_pivotalIso_inv (s l)) (qdim_member_ne_zero hs)
    (qdim_smul_leftQuantumTrace_unit e) H θ hθ

/-- In characteristic zero a category of loops in which every object is stood for is completed to
the centre, by an equivalence that extends the functor to the induced objects. -/
theorem exists_equivalence_of_loops_fusion [CharZero k] (hP : ∀ X : C, ∃ V, Nonempty (P V ≅ X)) :
    ∃ E : Karoubi (Mat_ D) ≌ DrinfeldCenter C, (E.functor.Additive ∧ E.functor.Linear k) ∧
      Nonempty ((Mat_.embedding D ⋙ toKaroubi _) ⋙ E.functor ≅
        fusionLoopsFunctor e hs H θ hθ) :=
  haveI := CategoryTheory.Abelian.hasFiniteBiproducts (C := DrinfeldCenter C)
  exists_equivalence_of_loops hs e _ _ _ _ _ H θ hθ (fun l => qdim k (s l))
    (fun l => (endScalar_smul_id _).symm) hs.sum_qdim_sq_ne_zero hP

end DrinfeldCenter

end Canon
