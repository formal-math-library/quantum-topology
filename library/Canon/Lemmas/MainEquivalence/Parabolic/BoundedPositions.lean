import Canon.Lemmas.AffineGroup.Torsor.Modification
import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints

/-!
# Positions of torsors that become the same over a larger base

Let `V` and `V'` be torsors over `S` that become the same torsor `W` over `K ⊇ S`. After a
faithfully flat change of `S` they have frames, which differ over `K` by a point of the group. The
matrix of a representation at this point is integral exactly if the sections of the associated
bundle of `V` are sections for `V'`.

## Main results

* `MainEquivalence.pointHom_mem_range_of_rowsImage_le`: contained sections have integral positions.
* `MainEquivalence.rowsImage_le_of_pointHom_mem_range`: the converse.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra TensorProduct

namespace MainEquivalence

variable {k L S K : Type u} [Field k] [CommRing L] [HopfAlgebra k L] [CommRing S] [Algebra k S]
  [CommRing K] [Algebra k K] {V V' : AffineTorsor k L S} {W : AffineTorsor k L K} {n : ℕ}
  {d : Fin n → Fin n → L}

/-- The sections of an associated bundle at a moved frame. -/
theorem act_map_row {χ : S →ₐ[k] K} (ψ : AffineTorsor.Hom χ V W) {C : Type u} [CommRing C]
    [Algebra k C] (y : W.A →ₐ[k] C) (m : Points k L C) {v : Fin n → V.A} (hv : v ∈ V.rows d)
    (b : Fin n) : W.act y m (ψ.toAlgHom (v b)) =
      ∑ a, y (ψ.toAlgHom (v a)) * pointHom m (d a b) := by
  rw [AffineTorsor.act, RightComodule.IsAlgebraCoaction.act_apply,
    ← AlgHom.toLinearMap_apply ψ.toAlgHom, ← ψ.isEquivariant.apply,
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hv b]
  simp

variable [Algebra S K] [IsScalarTower k S K] [Algebra S W] [IsScalarTower S K W]
  {ψ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V W}
  {ψ' : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V' W}

/-- Two torsors one of which is bounded by the other for a matrix, up to functions on the base, have
a bounded position in terms of frames. -/
theorem exists_mul_eq_mul_pointHom (hd : FDComod.IsComatrix (k := k) d) {s s' : S}
    (h : ∀ w ∈ ψ.rowsImage d, ∃ w' ∈ ψ'.rowsImage d, s' • w' = s • w) {B C : Type u} [CommRing B]
    [Algebra k B] [CommRing C] [Algebra k C] {j : B →ₐ[k] C} {e : V.A →ₐ[k] B} {e' : V'.A →ₐ[k] B}
    {f f' : W.A →ₐ[k] C} (he : f.comp ψ.toAlgHom = j.comp e) (he' : f'.comp ψ'.toAlgHom = j.comp e')
    {p : Points k L C} (hp : W.act f p = f') (a b : Fin n) :
    ∃ c, j (e' (algebraMap S V'.A s') * c) = j (e (algebraMap S V.A s)) * pointHom p (d a b) := by
  let R : V.A ⊗[S] V.rows d →ₗ[V.A] Fin n → V.A := V.isTorsor.rowsMap d
  have key (z : V.A ⊗[S] V.rows d) : ∃ c, j (e' (algebraMap S V'.A s') * c) =
      j (e (algebraMap S V.A s)) * ∑ a, f (ψ.toAlgHom (R z a)) * pointHom p (d a b) := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add z z' h h' =>
      obtain ⟨c, h⟩ := h
      obtain ⟨c', h'⟩ := h'
      refine ⟨c + c', ?_⟩
      rw [mul_add, map_add, h, h', ← mul_add, ← Finset.sum_add_distrib]
      simp only [map_add, Pi.add_apply, add_mul]
    | tmul v w =>
      obtain ⟨_, ⟨w', hw', rfl⟩, h'⟩ := h _ ⟨_, w.2, rfl⟩
      refine ⟨e v * e' (w' b), ?_⟩
      have h1 : ψ'.toAlgHom (s' • w' b) = ψ.toAlgHom (s • (w : Fin n → V.A) b) :=
        (map_smul ψ'.toBaseAlgHom s' _).trans
          ((congrFun h' b).trans (map_smul ψ.toBaseAlgHom s _).symm)
      have h2 (v : V.A) : j (e v) = f (ψ.toAlgHom v) := (DFunLike.congr_fun he v).symm
      have h3 : j (e' (s' • w' b)) =
          ∑ a, f (ψ.toAlgHom (s • (w : Fin n → V.A) a)) * pointHom p (d a b) := by
        refine (DFunLike.congr_fun he' _).symm.trans ?_
        rw [AlgHom.comp_apply, h1, ← hp]
        exact act_map_row ψ f p ((V.rows d).smul_mem s w.2) b
      rw [mul_left_comm, ← map_mul, ← Algebra.smul_def, map_mul, h3, h2, h2, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [show R (v ⊗ₜ w) = v • (w : Fin n → V.A) from V.isTorsor.rowsMap_tmul v w, Pi.smul_apply,
        smul_eq_mul, Algebra.smul_def, map_mul, map_mul, map_mul, map_mul]
      ring
  obtain ⟨z, hz⟩ := (V.isTorsor.bijective_rowsMap hd).2 (Pi.single a 1)
  have h1 := key z
  rw [show R z = Pi.single a 1 from hz] at h1
  simpa [Pi.single_apply] using h1

/-- Two torsors one of which is bounded by the other for a matrix have a bounded position in terms
of frames. -/
theorem pointHom_mem_range_of_rowsImage_le (hd : FDComod.IsComatrix (k := k) d)
    (h : ψ.rowsImage d ≤ ψ'.rowsImage d) {B C : Type u} [CommRing B] [Algebra k B] [CommRing C]
    [Algebra k C] {j : B →ₐ[k] C} {e : V.A →ₐ[k] B} {e' : V'.A →ₐ[k] B} {f f' : W.A →ₐ[k] C}
    (he : f.comp ψ.toAlgHom = j.comp e) (he' : f'.comp ψ'.toAlgHom = j.comp e')
    {p : Points k L C} (hp : W.act f p = f') (a b : Fin n) : pointHom p (d a b) ∈ j.range := by
  obtain ⟨c, hc⟩ := exists_mul_eq_mul_pointHom hd (s := 1) (s' := 1)
    (fun w hw ↦ ⟨w, h hw, rfl⟩) he he' hp a b
  exact ⟨c, by simpa using hc⟩

/-- Sections over the larger base are sections for a torsor over the smaller one as soon as their
entries are regular. -/
theorem mem_rowsImage_of_mem_rows (hSK : Function.Injective (algebraMap S K)) {w : Fin n → W.A}
    (hw : w ∈ W.rows d) (h : ∀ b, w b ∈ ψ'.toAlgHom.range) : w ∈ ψ'.rowsImage d := by
  choose v' hv' using h
  refine ⟨v', (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun b ↦ ?_,
    funext hv'⟩
  refine Module.Flat.rTensor_preserves_injective_linearMap (M := L) ψ'.toAlgHom.toLinearMap
    (ψ'.injective_toAlgHom hSK) ?_
  rw [ψ'.isEquivariant.apply]
  refine (congrArg _ (hv' b)).trans ?_
  refine ((RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hw b).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [LinearMap.rTensor_tmul]
  exact congrArg (· ⊗ₜ d a b) (hv' a).symm

/-- Sections for one torsor are sections for the other as soon as their entries are regular. -/
theorem mem_rowsImage_of_forall_mem_range (hSK : Function.Injective (algebraMap S K))
    {w : Fin n → W.A} (hw : w ∈ ψ.rowsImage d) (h : ∀ b, w b ∈ ψ'.toAlgHom.range) :
    w ∈ ψ'.rowsImage d := by
  obtain ⟨v, hv, rfl⟩ := hw
  exact mem_rowsImage_of_mem_rows hSK (ψ.comp_mem_rows hv) h

omit [Algebra S W] [IsScalarTower S K W] in
/-- The functions on a torsor over the larger base as an algebra over the smaller one. -/
theorem isScalarTower_torsor [Algebra S W] [IsScalarTower S K W] : IsScalarTower k S W.A :=
  .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply S K W.A, ← IsScalarTower.algebraMap_apply k S K,
      ← IsScalarTower.algebraMap_apply k K W.A]

variable [IsScalarTower k S W.A] {T : Type u} [CommRing T] [Algebra k T] [Algebra S T]
  [IsScalarTower k S T]

/-- A frame of a torsor over a base `T` and the universal frame over the larger base differ by a
point of the group. -/
theorem exists_act_eq_includeRight (ψ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V W)
    (x : V.A →ₐ[S] T) : ∃ (y : W.A →ₐ[k] T ⊗[S] W.A) (m : Points k L (T ⊗[S] W.A)),
      (∀ v, y (ψ.toAlgHom v) = x v ⊗ₜ 1) ∧
        W.act y m = (Algebra.TensorProduct.includeRight (R := S) (A := T)).restrictScalars k := by
  let y' : W.A →ₐ[k] T ⊗[S] W.A :=
    (Algebra.TensorProduct.includeRight (R := S) (A := T)).restrictScalars k
  obtain ⟨y, ⟨hy, hyK⟩, -⟩ := ψ.existsUnique_algHom
    (((Algebra.TensorProduct.includeLeft (S := S)).comp x).restrictScalars k)
    (y'.comp (IsScalarTower.toAlgHom k K W.A)) fun s ↦ by
      change (x (algebraMap S V.A s) ⊗ₜ[S] 1 : T ⊗[S] W.A) =
        1 ⊗ₜ[S] algebraMap K W.A (algebraMap S K s)
      rw [x.commutes, Algebra.algebraMap_eq_smul_one, smul_tmul,
        ← IsScalarTower.algebraMap_apply S K, Algebra.algebraMap_eq_smul_one]
  obtain ⟨m, hm, -⟩ := W.existsUnique_act_eq y y' fun b ↦ DFunLike.congr_fun hyK b
  exact ⟨y, m, DFunLike.congr_fun hy, hm⟩

variable [Module.FaithfullyFlat S T]

omit [IsScalarTower k S K] [IsScalarTower k S W.A] [Algebra k T] [IsScalarTower k S T] in
/-- A function on a torsor over the larger base is regular as soon as it is so after a faithfully
flat change of the smaller one. -/
theorem mem_range_of_tmul_eq [IsScalarTower k S K]
    (ψ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V W) {a : W.A} {t : T ⊗[S] V.A}
    (h : 1 ⊗ₜ a = Algebra.TensorProduct.map (AlgHom.id S T) ψ.toBaseAlgHom t) :
    a ∈ ψ.toAlgHom.range := by
  let f : V.A →ₗ[S] W.A := ψ.toBaseAlgHom.toLinearMap
  have h3 : (1 : T) ⊗ₜ[S] a = f.lTensor T t := h
  have h4 := congrArg ((LinearMap.range f).mkQ.lTensor T) h3
  rw [← LinearMap.lTensor_comp_apply, LinearMap.range_mkQ_comp, LinearMap.lTensor_zero,
    LinearMap.zero_apply, LinearMap.lTensor_tmul] at h4
  exact (Submodule.Quotient.mk_eq_zero _).1
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := S) (B := T) _
      (h4.trans (map_zero _).symm))

/-- **Torsors with a bounded position** for a matrix, in terms of frames, are bounded by each other
for this matrix. -/
theorem rowsImage_le_of_pointHom_mem_range (hSK : Function.Injective (algebraMap S K))
    {x : V.A →ₐ[S] T} {y : W.A →ₐ[k] T ⊗[S] W.A} {m : Points k L (T ⊗[S] W.A)}
    (hy : ∀ v, y (ψ.toAlgHom v) = x v ⊗ₜ 1)
    (hm : W.act y m = (Algebra.TensorProduct.includeRight (R := S) (A := T)).restrictScalars k)
    (h : ∀ a b, pointHom m (d a b) ∈
      ((Algebra.TensorProduct.map (AlgHom.id S T) ψ'.toBaseAlgHom).restrictScalars k).range) :
    ψ.rowsImage d ≤ ψ'.rowsImage d := by
  choose t ht using h
  rintro _ ⟨v, hv, rfl⟩
  refine mem_rowsImage_of_forall_mem_range hSK ⟨v, hv, rfl⟩ fun b ↦ ?_
  refine mem_range_of_tmul_eq (T := T) ψ' (t := ∑ a, x (v a) ⊗ₜ 1 * t a b) ?_
  refine (DFunLike.congr_fun hm (ψ.toAlgHom (v b))).symm.trans ?_
  rw [act_map_row ψ y m hv, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, hy, ← ht]
  simp

end MainEquivalence
