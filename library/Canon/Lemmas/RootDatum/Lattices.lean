/-
Root data of quotients and covers of a reductive group.
-/
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-!
# Root data with other lattices

The roots and coroots of a finite root datum also give root data for other lattices: we can take a
sublattice of the characters that contains the roots, and dually for the cocharacters.

## Main definitions

* `RootPairing.restrictRoots`: the root datum of a sublattice of the characters.

## Main results

* `RootPairing.Base.exists_semisimple`: the characters with a multiple in the root lattice.
* `RootPairing.Base.exists_simplyConnected`: the cocharacters in the span of the coroots.
* `RootPairing.Base.exists_transpose`: the map of cocharacters of a map of root data.
-/

open Module Set

noncomputable section

universe u

namespace RootPairing

variable {ι : Type*} {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι X Y}

/-- A combination of coroots that vanishes on the roots is zero. -/
theorem eq_zero_of_forall_root' {y : Y} (hy : y ∈ Submodule.span ℤ (range R.coroot))
    (h : ∀ i, R.root' i y = 0) : y = 0 := by
  have := Fintype.ofFinite ι
  by_contra hy0
  obtain ⟨i, hi⟩ := R.flip.exists_coroot_ne ℤ (x := ⟨y, hy⟩) fun h => hy0 (congrArg Subtype.val h)
  exact hi ((R.flip.algebraMap_coroot'In_apply ℤ i ⟨y, hy⟩).trans (h i))

section Restrict

variable [Module.Free ℤ X] [Module.Finite ℤ X] (S : Submodule ℤ X) (hS : ∀ i, R.root i ∈ S)

variable (R) in
/-- The root datum of a sublattice of the characters that contains the roots. -/
def restrictRoots : RootDatum ι S (Dual ℤ S) where
  toLinearMap := Dual.eval ℤ S
  root := ⟨fun i => ⟨R.root i, hS i⟩, fun i j h => R.root.injective (congrArg Subtype.val h)⟩
  coroot := ⟨fun i => R.coroot' i ∘ₗ S.subtype, fun i j h => by
    have := IsAddTorsionFree.of_isTorsionFree ℤ X
    refine R.coroot.injective (R.injOn_dualMap_subtype_span_root_coroot (mem_range_self i)
      (mem_range_self j) ?_)
    ext ⟨x, hx⟩
    exact DFunLike.congr_fun h ⟨x, Submodule.span_le.2 (range_subset_iff.2 hS) hx⟩⟩
  root_coroot_two i := R.root_coroot_two i
  reflectionPerm := R.reflectionPerm
  reflectionPerm_root i j := Subtype.ext (R.reflectionPerm_root i j)
  reflectionPerm_coroot i j := by
    ext x
    have h := congrArg (R.toLinearMap x) (R.reflectionPerm_coroot i j)
    rw [map_sub, map_smul] at h
    exact h

instance isReduced_restrictRoots [R.IsReduced] : (R.restrictRoots S hS).IsReduced where
  eq_or_eq_neg i j h := by
    have h1 : ¬LinearIndependent ℤ ![R.root i, R.root j] := fun h1 => h <| by
      have h2 : S.subtype ∘ ![(R.restrictRoots S hS).root i, (R.restrictRoots S hS).root j] =
          ![R.root i, R.root j] := by
        ext k
        fin_cases k <;> rfl
      exact .of_comp S.subtype (h2 ▸ h1)
    exact (IsReduced.eq_or_eq_neg i j h1).imp Subtype.ext Subtype.ext

/-- The same simple roots. -/
def Base.restrictRoots (b : R.Base) : (R.restrictRoots S hS).Base where
  support := b.support
  linearIndepOn_root := LinearIndependent.of_comp S.subtype b.linearIndepOn_root
  linearIndepOn_coroot := by
    refine ((S.subtype.dualMap ∘ₗ R.toLinearMap.flip).linearIndepOn_iff_of_injOn ?_).2
      b.linearIndepOn_coroot
    refine (LinearMap.injOn_of_disjoint_ker (Submodule.span_mono (image_subset_range _ _)) ?_)
    refine Submodule.disjoint_def.2 fun y hy h => eq_zero_of_forall_root' hy fun i => ?_
    exact DFunLike.congr_fun h ⟨R.root i, hS i⟩
  root_mem_or_neg_mem i := by
    have h (x : S) (hx : (x : X) ∈ AddSubmonoid.closure (R.root '' b.support)) :
        x ∈ AddSubmonoid.closure ((R.restrictRoots S hS).root '' b.support) := by
      have h1 : R.root '' b.support =
          S.subtype.toAddMonoidHom '' ((R.restrictRoots S hS).root '' b.support) := by
        rw [image_image]
        rfl
      rw [h1, ← AddMonoidHom.map_mclosure] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      exact Subtype.ext hyx ▸ hy
    exact (b.root_mem_or_neg_mem i).imp (h _) (h (-_))
  coroot_mem_or_neg_mem i := by
    set L := S.subtype.dualMap ∘ₗ R.toLinearMap.flip
    have h (y : Y) (hy : y ∈ AddSubmonoid.closure (R.coroot '' b.support)) :
        L y ∈ AddSubmonoid.closure ((R.restrictRoots S hS).coroot '' b.support) := by
      have h1 : (R.restrictRoots S hS).coroot '' b.support =
          L.toAddMonoidHom '' (R.coroot '' b.support) := by
        rw [image_image]
        rfl
      rw [h1, ← AddMonoidHom.map_mclosure]
      exact ⟨y, hy, rfl⟩
    exact (b.coroot_mem_or_neg_mem i).imp (h _) fun h1 => map_neg L _ ▸ h _ h1

end Restrict

namespace Base

variable (b : R.Base)

/-- **The root datum of the quotient by the connected centre**: the characters are those with a
multiple in the root lattice. -/
theorem exists_semisimple [Module.Free ℤ X] [Module.Finite ℤ X] :
    ∃ (X₁ Y₁ : Type u) (_ : AddCommGroup X₁) (_ : AddCommGroup Y₁) (_ : Module.Free ℤ X₁)
      (_ : Module.Finite ℤ X₁) (R₁ : RootDatum ι X₁ Y₁) (b₁ : R₁.Base) (f : X₁ →+ X),
      (R.IsReduced → R₁.IsReduced) ∧ b₁.support = b.support ∧ Function.Injective f ∧
        (∀ i, f (R₁.root i) = R.root i) ∧ (∀ i x, R.coroot' i (f x) = R₁.coroot' i x) ∧
          ∀ x, x ∈ f.range ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Submodule.span ℤ (range R.root) := by
  set Q := Submodule.span ℤ (range R.root)
  set S := (Submodule.torsion ℤ (X ⧸ Q)).comap Q.mkQ with hS
  have h (x : X) : x ∈ S ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ Q := by
    rw [hS, Submodule.mem_comap, Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, nonZeroDivisors.coe_ne_zero n, (Submodule.Quotient.mk_eq_zero Q).1 hn⟩
    · rintro ⟨n, hn, hx⟩
      exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, (Submodule.Quotient.mk_eq_zero Q).2 hx⟩
  have hR (i : ι) : R.root i ∈ S := (h _).2 ⟨1, one_ne_zero, by
    rw [one_smul]
    exact Submodule.subset_span (mem_range_self i)⟩
  refine ⟨S, Dual ℤ S, inferInstance, inferInstance, inferInstance, inferInstance,
    R.restrictRoots S hR, b.restrictRoots S hR, S.subtype.toAddMonoidHom, fun _ => inferInstance,
    rfl, Subtype.val_injective, fun _ => rfl, fun _ _ => rfl, fun x => ?_⟩
  rw [← h]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- **The root datum of the simply connected group**: the coroots span the cocharacters. -/
theorem exists_simplyConnected [Module.Free ℤ X] [Module.Finite ℤ X] :
    ∃ (X₁ Y₁ : Type u) (_ : AddCommGroup X₁) (_ : AddCommGroup Y₁) (_ : Module.Free ℤ X₁)
      (_ : Module.Finite ℤ X₁) (R₁ : RootDatum ι X₁ Y₁) (b₁ : R₁.Base) (f : X →+ X₁),
      (R.IsReduced → R₁.IsReduced) ∧ b₁.support = b.support ∧
        (∀ i, f (R.root i) = R₁.root i) ∧ (∀ i x, R₁.coroot' i (f x) = R.coroot' i x) ∧
          Submodule.span ℤ (range R₁.coroot) = ⊤ ∧
            (∀ y : X₁, ∃ n : ℤ, n ≠ 0 ∧ n • y ∈ f.range) ∧
              ∀ x, f x = 0 ↔ ∀ i, R.coroot' i x = 0 := by
  have : Module.Free ℤ Y := .of_equiv R.flip.toPerfPair.symm
  have : Module.Finite ℤ Y := .equiv R.flip.toPerfPair.symm
  set T := Submodule.span ℤ (range R.coroot)
  have hT (i : ι) : R.flip.root i ∈ T := Submodule.subset_span (mem_range_self i)
  set R₁ := (R.flip.restrictRoots T hT).flip
  set f := T.subtype.dualMap ∘ₗ R.toLinearMap
  have h1 : Submodule.span ℤ (range R₁.coroot) = ⊤ := by
    refine Submodule.map_injective_of_injective T.injective_subtype ?_
    rw [Submodule.map_span, ← range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  refine ⟨Dual ℤ T, T, inferInstance, inferInstance, inferInstance, inferInstance, R₁,
    (b.flip.restrictRoots T hT).flip, f.toAddMonoidHom, fun _ => inferInstance, rfl, fun _ => rfl,
    fun _ _ => rfl, h1, fun y => ?_, fun x => ⟨fun h i => DFunLike.congr_fun h ⟨_, hT i⟩,
      fun h => LinearMap.ext fun y => ?_⟩⟩
  · have := Fintype.ofFinite ι
    have h2 := R₁.finrank_corootSpan_eq'
    rw [corootSpan, h1, finrank_top, ← finrank_of_isPerfPair R₁.toLinearMap] at h2
    have := Submodule.finiteQuotientOfFreeOfRankEq _ h2.symm
    refine ⟨Nat.card (Dual ℤ T ⧸ R₁.rootSpan ℤ), Nat.cast_ne_zero.2 Nat.card_pos.ne', ?_⟩
    have h3 : R₁.rootSpan ℤ ≤ LinearMap.range f :=
      Submodule.span_le.2 (range_subset_iff.2 fun i => ⟨R.root i, rfl⟩)
    refine h3 ((Submodule.Quotient.mk_eq_zero _).1 ?_)
    rw [Submodule.Quotient.mk_smul, natCast_zsmul, card_nsmul_eq_zero']
  · have h2 : T ≤ LinearMap.ker (R.toLinearMap x) :=
      Submodule.span_le.2 (range_subset_iff.2 h)
    exact h2 y.2

omit [Finite ι] in
/-- **The map of cocharacters** of a map of root data with the same simple roots. -/
theorem exists_transpose {ι' : Type*} {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {R' : RootDatum ι' X' Y'} {b' : R'.Base} (f : X' →+ X) (σ : b'.support ≃ b.support)
    (hroot : ∀ i : b'.support, f (R'.root i) = R.root (σ i))
    (hcoroot : ∀ (i : b'.support) x, R.coroot' (σ i) (f x) = R'.coroot' i x) :
    ∃ g : Y →+ Y', (∀ x y, R'.toLinearMap x (g y) = R.toLinearMap (f x) y) ∧
      (∀ i : b.support, g (R.flip.root i) = R'.flip.root (σ.symm i)) ∧
        ∀ (i : b.support) y, R'.flip.coroot' (σ.symm i) (g y) = R.flip.coroot' i y := by
  set g := R'.flip.toPerfPair.symm.toLinearMap ∘ₗ f.toIntLinearMap.dualMap ∘ₗ R.toLinearMap.flip
  have h (x : X') (y : Y) : R'.toLinearMap x (g y) = R.toLinearMap (f x) y :=
    R'.toLinearMap.apply_toPerfPair_flip _ x
  refine ⟨g.toAddMonoidHom, h, fun i => R'.flip.toPerfPair.injective (LinearMap.ext fun x => ?_),
    fun i y => ?_⟩
  · have h1 := hcoroot (σ.symm i) x
    rw [σ.apply_symm_apply] at h1
    exact (h x _).trans h1
  · have h1 := hroot (σ.symm i)
    rw [σ.apply_symm_apply] at h1
    exact (h _ y).trans (h1 ▸ rfl)

end Base

end RootPairing
