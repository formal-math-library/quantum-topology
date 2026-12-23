import Canon.Other.Proofs.Lemmas.Category.Center.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Rigidity.DualBases
import Canon.Other.Proofs.Lemmas.Category.FSIndicator.Rotation
import Canon.Other.Proofs.Lemmas.Category.Strand
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Traces of the rotations behind the generalized indicators

A trace of rotations is additive over the simple constituents in the centre of the object that is
rotated around. A step on the morphisms to the unit loops a strand around that object; loops add
up over the constituents of the strand, so the traces of their powers are algebraic integers.
-/

open CategoryTheory MonoidalCategory Module Polynomial

namespace Canon

universe w v u

/-- The trace of an endomorphism that is integral over `ℤ` is an algebraic integer. -/
theorem isIntegral_trace_of_isIntegral {k : Type*} [Field k] [IsAlgClosed k] {W : Type*}
    [AddCommGroup W] [Module k W] [Module.Finite k W] {f : Module.End k W} (hf : IsIntegral ℤ f) :
    IsIntegral ℤ (LinearMap.trace k W f) := by
  obtain ⟨p, hp, hpf⟩ := hf
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine IsIntegral.multiset_sum fun μ hμ => ⟨p, hp, ?_⟩
  have hev := (Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).2 (mem_roots'.1 hμ).2
  obtain ⟨x, hx⟩ := hev.exists_hasEigenvector
  have h := Module.End.aeval_apply_of_hasEigenvector (p := p.map (algebraMap ℤ k)) hx
  rw [aeval_map_algebraMap, aeval_def, hpf, eval_map] at h
  exact (smul_eq_zero.1 h.symm).resolve_right hx.2

/-- For endomorphisms of the spaces of morphisms `F X ⟶ W`, natural in `X`, the trace at `X` is
the sum of the traces at the members of a splitting family, each taken with its multiplicity. -/
theorem trace_eq_sum_of_natural {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {D : Type*} [Category D] [Preadditive D] [Linear k D]
    (F : D ⥤ C) [F.Additive] {ι : Type*} [Fintype ι] {s : ι → D} (hs : IsSplittingFamily k s)
    (W : C) [∀ X, Module.Finite k (F.obj X ⟶ W)] (R : ∀ X, Module.End k (F.obj X ⟶ W))
    (hR : ∀ {X Y : D} (f : X ⟶ Y) (g : F.obj Y ⟶ W), R X (F.map f ≫ g) = F.map f ≫ R Y g)
    (X : D) : LinearMap.trace k _ (R X) =
      ∑ i, (finrank k (s i ⟶ X) : k) * LinearMap.trace k _ (R (s i)) := by
  classical
  let P := fun i b => Linear.leftComp k W (F.map (hs.proj X i b))
  let J := fun i b => Linear.leftComp k W (F.map (hs.incl X i b))
  have hX : R X = ∑ i, ∑ b, (P i b).comp ((R (s i)).comp (J i b)) := LinearMap.ext fun g => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, P, J, Linear.leftComp_apply, ← hR]
    rw [Finset.sum_congr rfl fun i _ => (map_sum (R X) _ _).symm, ← map_sum]
    congr 1
    simp only [← Category.assoc, ← F.map_comp, ← Preadditive.sum_comp, ← F.map_sum]
    rw [hs.total, F.map_id, Category.id_comp]
  rw [hX, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_congr rfl fun b _ => ?_, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc,
    show (J i b).comp (P i b) = LinearMap.id from LinearMap.ext fun g => by
      simp [P, J, ← Category.assoc, ← F.map_comp, hs.incl_proj]]
  rfl

namespace FSRotation

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- A forward step is natural in the object of the centre. -/
theorem rotateForward_naturality {X Y : DrinfeldCenter C} (f : X ⟶ Y) (V : C) (n : ℕ)
    (g : Y.1 ⟶ tensorPow V n) :
    rotateForward k X V n (f.f ≫ g) = f.f ≫ rotateForward k Y V n g := by
  have hb : (X.2.β V).inv ≫ f.f ▷ V = V ◁ f.f ≫ (Y.2.β V).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact f.comm V
  change leftPartialTrace V _ = f.f ≫ leftPartialTrace V _
  refine Eq.trans (congrArg (leftPartialTrace V) ?_) ((leftPartialTrace_naturality f.f
    ((Y.2.β V).inv ≫ g ▷ V ≫ (tensorPowSuccIso V n).hom) (𝟙 _)).trans
      (congrArg (f.f ≫ ·) (Category.comp_id _)))
  erw [comp_whiskerRight_assoc, reassoc_of% hb]
  simp

/-- A backward step is natural in the object of the centre. -/
theorem rotateBackward_naturality {X Y : DrinfeldCenter C} (f : X ⟶ Y) (V : C) (n : ℕ)
    (g : Y.1 ⟶ tensorPow V n) :
    rotateBackward k X V n (f.f ≫ g) = f.f ≫ rotateBackward k Y V n g := by
  change rightPartialTrace V _ = f.f ≫ rightPartialTrace V _
  refine Eq.trans (congrArg (rightPartialTrace V) ?_) ((rightPartialTrace_naturality f.f
    ((Y.2.β V).hom ≫ V ◁ g ≫ (tensorPowSuccIso V n).inv) (𝟙 _)).trans
      (congrArg (f.f ≫ ·) (Category.comp_id _)))
  erw [MonoidalCategory.whiskerLeft_comp_assoc, ← reassoc_of% (f.comm V)]
  simp

/-- A rotation by any number of steps is natural in the object of the centre. -/
theorem rotationPow_naturality {X Y : DrinfeldCenter C} (f : X ⟶ Y) (V : C) (n : ℕ) (l : ℤ)
    (g : Y.1 ⟶ tensorPow V n) :
    rotationPow k X V n l (f.f ≫ g) = f.f ≫ rotationPow k Y V n l g := by
  rcases l with j | j
  · simp only [rotationPow]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      exact rotateForward_naturality k f V n _
  · simp only [rotationPow]
    induction j with
    | zero => simpa using rotateBackward_naturality k f V n g
    | succ j ih =>
      rw [pow_succ', pow_succ' (rotateBackward k Y V n), Module.End.mul_apply,
        Module.End.mul_apply, ih]
      exact rotateBackward_naturality k f V n _

/-- The loop of the strand `U` around `Y` on the morphisms from `Y` to the unit. -/
def unitLoop (Y : DrinfeldCenter C) (U : C) : Module.End k (Y.1 ⟶ 𝟙_ C) :=
  DrinfeldCenter.blockForward k Y ((λ_ U).hom ≫ (ρ_ U).inv)

/-- `l` forward steps on the morphisms to the unit are the loop of the `l`-th tensor power. -/
theorem rotateForward_zero_pow (Y : DrinfeldCenter C) (V : C) (l : ℕ) :
    rotateForward k Y V 0 ^ l = unitLoop k Y (tensorPow V l) := by
  rw [rotateForward_pow_eq_blockForward, shiftIso_eq V 0 l (c := l) (Nat.zero_add l),
    mergeIso_zero_left]
  rw [show mergeIso V l 0 (c := l) (Nat.add_zero l) = ρ_ (tensorPow V l) from
    Iso.ext (mergeIso_zero_right V l (Nat.add_zero l))]
  rfl

variable {k}

/-- The loop of a strand is the sum of the loops of its constituents. -/
theorem unitLoop_eq_sum {ι : Type*} [Fintype ι] {s : ι → C} (hs : IsSplittingFamily k s)
    (Y : DrinfeldCenter C) (U : C) :
    unitLoop k Y U = ∑ i, finrank k (s i ⟶ U) • unitLoop k Y (s i) := by
  classical
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  change leftPartialTrace U ((Y.2.β U).inv ≫ f ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv) =
    ∑ i, finrank k (s i ⟶ U) •
      leftPartialTrace (s i) ((Y.2.β (s i)).inv ≫ f ▷ s i ≫ (λ_ (s i)).hom ≫ (ρ_ (s i)).inv)
  have h : (Y.2.β U).inv ≫ f ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv = ∑ i, ∑ b,
      ((Y.2.β U).inv ≫ f ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv ≫ hs.proj U i b ▷ 𝟙_ C) ≫
        hs.incl U i b ▷ 𝟙_ C := by
    simp only [Category.assoc, ← comp_whiskerRight, ← Preadditive.comp_sum, ← sum_whiskerRight,
      hs.total, id_whiskerRight, Category.comp_id]
  rw [h, leftPartialTrace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leftPartialTrace_sum, Finset.sum_congr rfl fun b _ => ?_, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [leftPartialTrace_slide, reassoc_of% (inv_naturality Y.2 (hs.incl U i b)),
    whisker_exchange_assoc, leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc,
    ← comp_whiskerRight, hs.incl_proj, if_pos rfl, one_smul, id_whiskerRight, Category.comp_id]

/-- The loops of a strand are integral over `ℤ`. -/
theorem isIntegral_rotateForward_zero {ι : Type*} [Fintype ι] {s : ι → C}
    (hs : IsSplittingFamily k s) (Y : DrinfeldCenter C) (V : C) :
    IsIntegral ℤ (rotateForward k Y V 0) := by
  let A : Module.End k (Y.1 ⟶ 𝟙_ C) := rotateForward k Y V 0
  let S : Submodule ℤ (Module.End k (Y.1 ⟶ 𝟙_ C)) :=
    Submodule.span ℤ (Set.range fun i => unitLoop k Y (s i))
  have hle : Subalgebra.toSubmodule (Algebra.adjoin ℤ {A}) ≤ S := by
    rw [Algebra.adjoin_eq_span]
    refine Submodule.span_le.2 ?_
    rintro _ hx
    obtain ⟨l, rfl⟩ := Submonoid.mem_closure_singleton.1 hx
    rw [show A ^ l = unitLoop k Y (tensorPow V l) from rotateForward_zero_pow k Y V l,
      unitLoop_eq_sum hs]
    exact sum_mem fun i _ => nsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  exact IsIntegral.of_mem_of_fg (Algebra.adjoin ℤ {A})
    (Submodule.FG.of_le (Submodule.fg_span (Set.finite_range _)) hle) A
    (Algebra.self_mem_adjoin_singleton ℤ A)

/-- The traces of the forward rotations of the morphisms to the unit are algebraic integers. -/
theorem isIntegral_trace_rotationPow_zero [IsAlgClosed k] {ι : Type*} [Fintype ι] {s : ι → C}
    (hs : IsSplittingFamily k s) (Y : DrinfeldCenter C) (V : C)
        [Module.Finite k (Y.1 ⟶ tensorPow V 0)]
    (l : ℕ) : IsIntegral ℤ (LinearMap.trace k _ (rotationPow k Y V 0 (l : ℤ))) :=
  isIntegral_trace_of_isIntegral (f := rotateForward k Y V 0 ^ l)
    ((isIntegral_rotateForward_zero hs Y V).pow l)

end FSRotation

end Canon
