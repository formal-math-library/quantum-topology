import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace

universe u

namespace KZeroIdempotents

open CategoryTheory Matrix

/-- An idempotent square matrix over `R`, of any size. -/
structure Idem (R : Type u) [Ring R] : Type u where
  /-- The size. -/
  n : ℕ
  /-- The matrix. -/
  E : Matrix (Fin n) (Fin n) R
  /-- `E² = E`. -/
  idem : E * E = E

/-- The block sum `E ⊕ F` of two square matrices, indexed by `Fin (n + m)`. -/
def blockSum {R : Type u} [Ring R] {n m : ℕ} (E : Matrix (Fin n) (Fin n) R)
    (F : Matrix (Fin m) (Fin m) R) : Matrix (Fin (n + m)) (Fin (n + m)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks E 0 0 F)

/-- A block sum of idempotents is idempotent. -/
theorem blockSum_idem {R : Type u} [Ring R] {n m : ℕ} (E : Matrix (Fin n) (Fin n) R)
    (F : Matrix (Fin m) (Fin m) R) (hE : E * E = E) (hF : F * F = F) :
    blockSum E F * blockSum E F = blockSum E F := by
  have h := map_mul (reindexRingEquiv R finSumFinEquiv) (fromBlocks E 0 0 F)
    (fromBlocks E 0 0 F)
  simp only [coe_reindexRingEquiv] at h
  unfold blockSum
  rw [← h, fromBlocks_multiply]
  simp [hE, hF]

/-- The idempotent `E ⊕ F`. -/
def Idem.add {R : Type u} [Ring R] (x y : Idem R) : Idem R :=
  ⟨x.n + y.n, blockSum x.E y.E, blockSum_idem _ _ x.idem y.idem⟩

/-- The relations: `[E] - [F]` for `E = AB`, `F = BA`, and `[E ⊕ F] - [E] - [F]`. -/
def relations (R : Type u) [Ring R] : Set (FreeAbelianGroup (Idem R)) :=
  {g | (∃ (x y : Idem R) (A : Matrix (Fin x.n) (Fin y.n) R) (B : Matrix (Fin y.n) (Fin x.n) R),
      A * B = x.E ∧ B * A = y.E ∧ g = FreeAbelianGroup.of x - FreeAbelianGroup.of y) ∨
    ∃ x y : Idem R,
      g = FreeAbelianGroup.of (x.add y) - FreeAbelianGroup.of x - FreeAbelianGroup.of y}

/-- `K₀(R)`: the Grothendieck group of the idempotent matrices over `R`. -/
abbrev K₀ (R : Type u) [Ring R] : Type u :=
  FreeAbelianGroup (Idem R) ⧸ AddSubgroup.closure (relations R)

/-- The class `[E] ∈ K₀(R)` of an idempotent. -/
def cls {R : Type u} [Ring R] (x : Idem R) : K₀ R :=
  QuotientAddGroup.mk (FreeAbelianGroup.of x)

/-- The `1 × 1` identity matrix, the idempotent of the free module `R`. -/
def one (R : Type u) [Ring R] : Idem R :=
  ⟨1, 1, mul_one 1⟩

/-- An idempotent with its entries mapped along a ring map. -/
def Idem.map {R S : Type u} [Ring R] [Ring S] (f : R →+* S) (x : Idem R) : Idem S :=
  ⟨x.n, x.E.map f, by rw [← Matrix.map_mul, x.idem]⟩

/-- Mapping entries commutes with block sums. -/
theorem blockSum_map {R S : Type u} [Ring R] [Ring S] (f : R →+* S) {n m : ℕ}
    (E : Matrix (Fin n) (Fin n) R) (F : Matrix (Fin m) (Fin m) R) :
    (blockSum E F).map f = blockSum (E.map f) (F.map f) := by
  ext i j
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective j
  rcases a with a | a <;> rcases b with b | b <;> simp [blockSum]

/-- Mapping entries commutes with `⊕`. -/
theorem Idem.map_add {R S : Type u} [Ring R] [Ring S] (f : R →+* S) (x y : Idem R) :
    (x.add y).map f = (x.map f).add (y.map f) := by
  simp only [Idem.map, Idem.add, blockSum_map]

/-- A ring map sends relations to relations. -/
theorem map_relations {R S : Type u} [Ring R] [Ring S] (f : R →+* S) :
    AddSubgroup.closure (relations R) ≤
      (AddSubgroup.closure (relations S)).comap (FreeAbelianGroup.map (Idem.map f)) := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro g (⟨x, y, A, B, hAB, hBA, rfl⟩ | ⟨x, y, rfl⟩)
  · refine AddSubgroup.subset_closure (Or.inl ⟨x.map f, y.map f, A.map f, B.map f, ?_, ?_, ?_⟩)
    · change A.map f * B.map f = x.E.map f
      rw [← Matrix.map_mul, hAB]
    · change B.map f * A.map f = y.E.map f
      rw [← Matrix.map_mul, hBA]
    · simp [FreeAbelianGroup.map_of_apply]
  · refine AddSubgroup.subset_closure (Or.inr ⟨x.map f, y.map f, ?_⟩)
    simp [FreeAbelianGroup.map_of_apply, Idem.map_add]

/-- `K₀` on a ring map: apply the map to the entries. -/
def K₀.map {R S : Type u} [Ring R] [Ring S] (f : R →+* S) : K₀ R →+ K₀ S :=
  QuotientAddGroup.map _ _ (FreeAbelianGroup.map (Idem.map f)) (map_relations f)

/-- `K₀.map f [E] = [f(E)]`. -/
theorem K₀.map_cls {R S : Type u} [Ring R] [Ring S] (f : R →+* S) (x : Idem R) :
    K₀.map f (cls x) = cls (x.map f) := by
  simp [K₀.map, cls, FreeAbelianGroup.map_of_apply]

/-- The identity ring map fixes every idempotent. -/
theorem Idem.map_id {R : Type u} [Ring R] (x : Idem R) : x.map (RingHom.id R) = x := by
  cases x; simp [Idem.map]

/-- Mapping entries along a composite is mapping twice. -/
theorem Idem.map_comp {R S T : Type u} [Ring R] [Ring S] [Ring T] (f : R →+* S)
    (g : S →+* T) (x : Idem R) : x.map (g.comp f) = (x.map f).map g := by
  cases x; simp [Idem.map, Matrix.map_map]

/-- Homomorphisms out of `K₀(R)` agree if they agree on classes of idempotents. -/
theorem K₀.hom_ext {R : Type u} [Ring R] {A : Type*} [AddCommGroup A] {φ ψ : K₀ R →+ A}
    (h : ∀ x, φ (cls x) = ψ (cls x)) : φ = ψ :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

/-- The functor `K₀ : Ring → Ab`. -/
def k₀Functor : RingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj R := AddCommGrpCat.of (K₀ R)
  map f := AddCommGrpCat.ofHom (K₀.map f.hom)
  map_id R := by
    ext1
    refine K₀.hom_ext fun x => ?_
    simp [K₀.map_cls, Idem.map_id]
  map_comp f g := by
    ext1
    refine K₀.hom_ext fun x => ?_
    simp [K₀.map_cls, Idem.map_comp]

/-- The trace of a block sum is the sum of the traces. -/
theorem trace_blockSum {R : Type u} [CommRing R] {n m : ℕ} (E : Matrix (Fin n) (Fin n) R)
    (F : Matrix (Fin m) (Fin m) R) : (blockSum E F).trace = E.trace + F.trace := by
  unfold blockSum Matrix.trace
  simp only [reindex_apply, submatrix_apply, diag_apply]
  rw [finSumFinEquiv.symm.sum_comp (fun k => fromBlocks E 0 0 F k k)]
  simp

/-- The trace `K₀(R) → R`, `[E] ↦ tr E`, over a commutative ring (Hattori–Stallings). -/
def trace (R : Type u) [CommRing R] : K₀ R →+ R :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun x : Idem R => x.E.trace) <| by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro g (⟨x, y, A, B, hAB, hBA, rfl⟩ | ⟨x, y, rfl⟩)
    · simp [← hAB, ← hBA, Matrix.trace_mul_comm A B]
    · simp [FreeAbelianGroup.lift_apply_of, Idem.add, trace_blockSum]

/-- `tr [E] = tr E`. -/
theorem trace_cls {R : Type u} [CommRing R] (x : Idem R) : trace R (cls x) = x.E.trace := by
  simp [trace, cls]

/-- `[ℤ] ∈ K₀(ℤ)` has infinite order: `k • [ℤ] ≠ 0` for `k ≠ 0`. -/
theorem zsmul_cls_one_ne_zero {k : ℤ} (hk : k ≠ 0) : k • cls (one ℤ) ≠ 0 := by
  intro h
  have h' := congrArg (trace ℤ) h
  have h1 : (one ℤ).E.trace = 1 := by
    show Matrix.trace (1 : Matrix (Fin 1) (Fin 1) ℤ) = 1
    simp [Matrix.trace]
  rw [map_zsmul, trace_cls, map_zero, h1] at h'
  have : k = 0 := by simpa using h'
  exact hk this

/-- `K₀(ℤ)` is not the zero group. -/
theorem nontrivial_K₀_int : Nontrivial (K₀ ℤ) :=
  ⟨⟨cls (one ℤ), 0, by simpa using zsmul_cls_one_ne_zero (k := 1) one_ne_zero⟩⟩

/-- A ring map sends the idempotent `1` of size one to the idempotent `1` of size one. -/
theorem one_map {R S : Type u} [Ring R] [Ring S] (f : R →+* S) : (one R).map f = one S := by
  simp [one, Idem.map]

/-- If `R` maps to `ℤ`, then `[R] ≠ 0` in `K₀(R)`. -/
theorem cls_one_ne_zero_of_hom {R : Type} [Ring R] (f : R →+* ℤ) : cls (one R) ≠ 0 := by
  intro h
  have := congrArg (K₀.map f) h
  rw [K₀.map_cls, one_map, map_zero] at this
  have h1 : cls (one ℤ) ≠ 0 := by simpa using zsmul_cls_one_ne_zero (k := 1) one_ne_zero
  exact h1 this

/-- The idempotent of size `0`, that of the zero module. -/
def zero (R : Type u) [Ring R] : Idem R :=
  ⟨0, 0, mul_zero 0⟩

/-- Idempotents `E = AB` and `F = BA` have the same class. -/
theorem cls_eq_of_mul {R : Type u} [Ring R] (x y : Idem R) (A : Matrix (Fin x.n) (Fin y.n) R)
    (B : Matrix (Fin y.n) (Fin x.n) R) (hAB : A * B = x.E) (hBA : B * A = y.E) :
    cls x = cls y := by
  unfold cls
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact AddSubgroup.subset_closure (Or.inl ⟨x, y, A, B, hAB, hBA, rfl⟩)

/-- `[E ⊕ F] = [E] + [F]`. -/
theorem cls_add {R : Type u} [Ring R] (x y : Idem R) : cls (x.add y) = cls x + cls y := by
  have h : FreeAbelianGroup.of (x.add y) - FreeAbelianGroup.of x - FreeAbelianGroup.of y ∈
      AddSubgroup.closure (relations R) :=
    AddSubgroup.subset_closure (Or.inr ⟨x, y, rfl⟩)
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub] at h
  unfold cls
  rw [← sub_eq_zero, sub_add_eq_sub_sub]
  exact h

/-- The idempotent of size `0` has class `0`. -/
theorem cls_zero (R : Type u) [Ring R] : cls (zero R) = 0 := by
  have h : cls ((zero R).add (zero R)) = cls (zero R) :=
    cls_eq_of_mul _ _ 0 0 (by ext i; exact i.elim0) (by ext i; exact i.elim0)
  rw [cls_add] at h
  calc cls (zero R) = cls (zero R) + cls (zero R) - cls (zero R) := by abel
    _ = 0 := by rw [h, sub_self]

/-- Over the zero ring every idempotent has class `0`. -/
theorem cls_eq_zero_of_subsingleton {R : Type u} [Ring R] [Subsingleton R] (x : Idem R) :
    cls x = 0 := by
  rw [cls_eq_of_mul x (zero R) 0 0 (by ext i j; exact Subsingleton.elim _ _)
    (by ext i; exact i.elim0), cls_zero]

/-- `K₀` of the zero ring is the zero group. -/
theorem subsingleton_K₀ (R : Type u) [Ring R] [Subsingleton R] : Subsingleton (K₀ R) := by
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ c : K₀ R, c = 0 by rw [h a, h b]
  intro c
  induction c using QuotientAddGroup.induction_on with | H g =>
  induction g using FreeAbelianGroup.induction_on with
  | zero => exact QuotientAddGroup.mk_zero _
  | of x => exact cls_eq_zero_of_subsingleton x
  | neg x hx => rw [QuotientAddGroup.mk_neg, hx, neg_zero]
  | add x y hx hy => rw [QuotientAddGroup.mk_add, hx, hy, add_zero]

/-- The integral group ring functor `π ↦ ℤπ` from groups to rings. -/
noncomputable def groupRing : GrpCat.{u} ⥤ RingCat.{u} where
  obj π := RingCat.of (MonoidAlgebra ℤ π)
  map φ := RingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℤ φ.hom)
  map_id π := by
    ext1
    refine MonoidAlgebra.ringHom_ext (fun r => ?_) (fun g => ?_) <;>
      simp
  map_comp φ ψ := by
    ext1
    refine MonoidAlgebra.ringHom_ext (fun r => ?_) (fun g => ?_) <;>
      simp

/-- The augmentation `ℤπ → ℤ`, `Σ nᵍ g ↦ Σ nᵍ`. -/
noncomputable def augmentation (π : Type) [Group π] : MonoidAlgebra ℤ π →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ π 1).toRingHom

/-- `[ℤπ] ≠ 0` in `K₀(ℤπ)` for every group `π`. -/
theorem cls_one_groupRing_ne_zero (π : Type) [Group π] :
    cls (one (MonoidAlgebra ℤ π)) ≠ 0 :=
  cls_one_ne_zero_of_hom (augmentation π)

end KZeroIdempotents
