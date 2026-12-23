/-
Coordinates of elements of determinant lines.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.DetLine

/-!
# Coordinates in determinant lines

## Main statements

* `StatementNotions.OpenModuli.linePower.exists_coordEquiv`: elements of the line of free groups of
  finite rank are the same as their coordinates at one pair of bases.
-/

open Module

universe v w

namespace StatementNotions.OpenModuli

variable {K : Type v} [CommRing K] {d : ℤ} {V W : Type w} [AddCommGroup V] [AddCommGroup W]

theorem unit_det_mul {n : ℕ} (b b' b'' : Basis (Fin n) ℤ V) : (b.isUnit_det b'').unit =
    (b'.isUnit_det b'').unit * (b.isUnit_det b').unit := by
  refine Units.ext ?_
  rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, IsUnit.unit_spec, mul_comm,
    Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_mul,
    Basis.toMatrix_mul_toMatrix]

theorem unit_det_self {n : ℕ} (b : Basis (Fin n) ℤ V) : (b.isUnit_det b).unit = 1 :=
  Units.ext b.det_self

theorem unit_det_prod {m n : ℕ} (b b' : Basis (Fin m) ℤ V) (c c' : Basis (Fin n) ℤ W) :
    (((b.prod c).reindex finSumFinEquiv).isUnit_det ((b'.prod c').reindex finSumFinEquiv)).unit =
      (b.isUnit_det b').unit * (c.isUnit_det c').unit := by
  refine Units.ext ?_
  rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, IsUnit.unit_spec, Basis.det_reindex,
    Basis.coe_reindex, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
    Basis.det_apply, Basis.det_apply, Basis.det_apply, show (b.prod c).toMatrix (b'.prod c') =
      Matrix.fromBlocks (b.toMatrix b') 0 0 (c.toMatrix c') from ?_, Matrix.det_fromBlocks_zero₂₁]
  ext (i | i) (j | j) <;> simp [Basis.toMatrix_apply]

namespace linePower

/-- The line of free groups of finite rank has elements with every coordinate. -/
theorem exists_apply_eq {m n : ℕ} (b : Basis (Fin m) ℤ V) (c : Basis (Fin n) ℤ W) (r : K) :
    ∃ s : linePower K d V W, s.1 m n b c = r := by
  have hb : ∀ {m'} (b' : Basis (Fin m') ℤ V), m' = m := fun b' =>
    Fin.equiv_iff_eq.1 ⟨b'.indexEquiv b⟩
  have hc : ∀ {n'} (c' : Basis (Fin n') ℤ W), n' = n := fun c' =>
    Fin.equiv_iff_eq.1 ⟨c'.indexEquiv c⟩
  refine ⟨⟨fun m' n' b' c' => ((b.isUnit_det (b'.reindex (finCongr (hb b')))).unit *
    (c.isUnit_det (c'.reindex (finCongr (hc c')))).unit) ^ d • r,
      fun m' n' b' b'' c' c'' => ?_⟩, ?_⟩
  · obtain rfl := hb b'
    obtain rfl := hc c'
    simp only [finCongr_refl, Basis.reindex_refl]
    rw [smul_smul, ← mul_zpow, unit_det_mul b b', unit_det_mul c c', mul_mul_mul_comm]
  · simp only [finCongr_refl, Basis.reindex_refl]
    rw [unit_det_self, unit_det_self, one_mul, one_zpow, one_smul]

variable (K d) in
/-- The coordinate of the elements of a line at two bases. -/
theorem exists_coordEquiv {m n : ℕ} (b : Basis (Fin m) ℤ V) (c : Basis (Fin n) ℤ W) :
    ∃ e : linePower K d V W ≃ₗ[K] K, ∀ s, e s = s.1 m n b c :=
  let f : linePower K d V W →ₗ[K] K :=
    { toFun s := s.1 m n b c, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  ⟨.ofBijective f ⟨fun _ _ h => ext_apply b c h, exists_apply_eq b c⟩, fun _ => rfl⟩

end linePower

end StatementNotions.OpenModuli
