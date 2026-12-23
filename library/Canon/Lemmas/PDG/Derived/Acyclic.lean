import Canon.Lemmas.PDG.Derived.TruncRelation
import Canon.Lemmas.PDG.Homotopy

/-!
# p-DG algebras with zero derived category

If the algebra has an element `b` of degree `-δ` with `∂ b = 1`, multiplication by `b` makes
every module contractible over the ground ring (`PDG.isNullHomotopic_id_of_d_eq_one`), so every
object of the derived category is zero (`PDG.isZero_of_d_eq_one`), the Grothendieck group vanishes
(`PDG.GrothendieckGroup.subsingleton_of_d_eq_one`) and a functor out of such a category that
takes zero values has a left adjoint (`PDG.isRightAdjoint_of_isZero`).
-/

noncomputable section

open CategoryTheory Limits

namespace PDG

universe u v v' w w'

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {b : A.carrier}

/-- If `∂ b = 1` in the algebra, the identity of every module is null-homotopic over `k`. -/
theorem isNullHomotopic_id_of_d_eq_one (hb : b ∈ A.grading (-δ)) (hb1 : A.d b = 1) (M : Mod A) :
    IsNullHomotopic k (M := M) (N := M) fun m => m := by
  let L : Module.End k M.carrier :=
    { toFun := fun m => b • m
      map_add' := smul_add b
      map_smul' := fun c m => smul_comm b c m }
  have hL : M.d * L - L * M.d = 1 := LinearMap.ext fun m => by
    change M.d (b • m) - b • M.d m = m
    rw [M.leibniz, hb1, one_smul, add_sub_cancel_right]
  have hpow : ∀ (n : ℕ) (i : ℤ), ∀ m ∈ M.grading i, (L ^ n) m ∈ M.grading (i - n * δ) := by
    intro n
    induction n with
    | zero => intro i m hm; simpa using hm
    | succ n ih =>
      intro i m hm
      rw [pow_succ', Module.End.mul_apply, show i - ((n + 1 : ℕ) : ℤ) * δ = -δ + (i - n * δ) by
        push_cast; ring]
      exact M.smul_mem hb (ih i m hm)
  refine ⟨-L ^ (p - 1), fun i m hm => neg_mem ?_, fun m => ?_⟩
  · have := hpow (p - 1) i m hm
    rwa [Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one] at this
  · have := (LinearMap.sum_apply _ _ m).symm.trans (LinearMap.congr_fun
      (PComplex.sum_homotopy_of_commutator_eq_one Fact.out (CharP.cast_eq_zero k p) M.d hL) m)
    rw [← Finset.sum_range_reflect] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i hi => ?_)
    rw [show p - 1 - (p - 1 - i) = i by have := Finset.mem_range.mp hi; omega]
    rfl

variable [(quasiIso A).HasLeftCalculusOfFractions]

/-- If `∂ b = 1` in the algebra, every object of the derived category is zero. -/
theorem isZero_of_d_eq_one (hb : b ∈ A.grading (-δ)) (hb1 : A.d b = 1) (X : DerivedCategory A) :
    IsZero X := by
  have := Localization.essSurj (derivedQ A) (quasiIso A)
  refine IsZero.of_iso ?_ ((derivedQ A).objObjPreimageIso X).symm
  obtain ⟨M, hM⟩ : ∃ M, (toHomotopy A).obj M = (derivedQ A).objPreimage X :=
    ⟨((derivedQ A).objPreimage X).as, rfl⟩
  rw [← hM]
  have hq : IsQuasiIso (0 : M ⟶ M) :=
    ⟨0, fun _ _ _ => zero_mem _, fun _ => (map_zero M.d).symm,
      (isNullHomotopic_id_of_d_eq_one hb hb1 M).neg.congr fun m => by simp,
      (isNullHomotopic_id_of_d_eq_one hb hb1 M).neg.congr fun m => by simp⟩
  have : IsIso ((derivedQ A).map ((toHomotopy A).map (0 : M ⟶ M))) :=
    Localization.inverts (derivedQ A) (quasiIso A) _ ⟨0, hq, rfl⟩
  rw [Functor.map_zero, Functor.map_zero] at this
  exact (IsZero.iff_id_eq_zero _).2 (isIsoZeroSelfEquiv _ this)

/-- If `∂ b = 1` in the algebra, the Grothendieck group is trivial. -/
theorem GrothendieckGroup.subsingleton_of_d_eq_one (hb : b ∈ A.grading (-δ)) (hb1 : A.d b = 1) :
    Subsingleton (GrothendieckGroup A) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using GrothendieckGroup.induction_on with
  | zero => rfl
  | of X hX =>
    have := Localization.essSurj (derivedQ A) (quasiIso A)
    obtain ⟨M, ⟨e⟩⟩ : ∃ M : Mod A, Nonempty (X ≅ toDerived M) :=
      ⟨((derivedQ A).objPreimage X).as, ⟨((derivedQ A).objObjPreimageIso X).symm⟩⟩
    let e' : X ≅ toDerived (M.trunc 0 p.zero_le) :=
      (isZero_of_d_eq_one hb hb1 X).iso (isZero_of_d_eq_one hb hb1 _)
    rw [of_eq_of_iso hX (hX.of_iso e') e', of_eq_zero_of_subsingleton]
  | neg X hX h => rw [h, neg_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- A functor between categories with zero morphisms whose source has only zero objects and whose
values are zero has a left adjoint. -/
theorem isRightAdjoint_of_isZero {C : Type v} [Category.{w} C] {D : Type v'} [Category.{w'} D]
    (X₀ : C) (R : C ⥤ D) (hC : ∀ X : C, IsZero X) (hR : ∀ X : C, IsZero (R.obj X)) :
    R.IsRightAdjoint := by
  let L : D ⥤ C := (Functor.const D).obj X₀
  exact ⟨L, ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun Y X =>
        { toFun := fun _ => (hR X).from_ Y
          invFun := fun _ => (hC _).to_ X
          left_inv := fun f => (hC _).eq_of_src _ _
          right_inv := fun f => (hR X).eq_of_tgt _ _ }
      homEquiv_naturality_left_symm := fun _ _ => (hC _).eq_of_src _ _
      homEquiv_naturality_right := fun _ _ => (hR _).eq_of_tgt _ _ }⟩⟩

end PDG
