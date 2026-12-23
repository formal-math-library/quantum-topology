import Canon.Lemmas.AffineGroup.Torsor.Modification
import Canon.Lemmas.MainEquivalence.Levi.DegreeFiltration

/-!
# Sections of the bundles of torsors under a contracted group

Let a one-parameter group contract an affine group `P` to its fixed points `M`, and let `c` be the
matrix of a representation of `P` in a basis of eigenvectors. For a torsor under `P`, the leading
terms of the sections of the bundle of `c` are sections of the bundle of `c` for the torsor under
`M`, and all sections of the latter arise in this way over an affine scheme.

## Main results

* `SatakeTheory.Parabolic.IsContraction.exists_leadingRow`: the leading terms of a section.
* `SatakeTheory.Parabolic.IsContraction.smul_mem_rowsImage`: functions that multiply the sections for
  one torsor into those for another do so for the torsors under `M`.
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra PositiveGradedBialgebra LanglandsSpectral

namespace SatakeTheory.Parabolic.IsContraction

variable {k P M X S : Type u} [Field k] [CommRing P] [HopfAlgebra k P] [CommRing M]
  [HopfAlgebra k M] [AddCommGroup X] [CommRing S] [Algebra k S] {T : CharacterAction k P X}
  {l : X →+ ℤ} {r : M →ₐc[k] P} {i : P →ₐc[k] M} (h : IsContraction T l r i) {n : ℕ}
  {c : Fin n → Fin n → P} {y : Fin n → X} (hc : FDComod.IsComatrix (k := k) c)
  (hy : ∀ a b, c a b ∈ T.grading (y a - y b))

section Rows

variable {V : AffineTorsor k M S} {E : AffineTorsor k P S} (p : HomAlong r (AlgHom.id k S) V E)
  {z : Fin n → E.A} (hz : z ∈ E.rows c)

include h hy

theorem apply_eq_zero_of_ne {a b : Fin n} (hab : l (y a) ≠ l (y b)) : i (c a b) = 0 := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · rw [h.eq_zero_of_neg (by simpa using hab) (hy a b), map_zero]
  · exact h.apply_eq_zero_of_pos (by simpa using hab) (hy a b)

/-- The parts of the sections of given weight for a torsor under the fixed points are sections. -/
theorem ite_mem_rows {v : Fin n → V.A} (hv : v ∈ V.rows fun a b ↦ i (c a b)) (a : ℤ) :
    (fun j ↦ if l (y j) = a then v j else 0) ∈ V.rows fun a b ↦ i (c a b) := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
  have hj (b : Fin n) : (if l (y b) = a then v b else 0) ⊗ₜ[k] i (c b j) =
      if l (y j) = a then v b ⊗ₜ i (c b j) else 0 := by
    by_cases hb : l (y b) = l (y j)
    · rw [hb]
      split_ifs
      · rfl
      · exact zero_tmul _ _
    · simp [h.apply_eq_zero_of_ne hy hb]
  simp only [hj]
  split_ifs
  · exact (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hv j
  · simp

include hc hz

/-- The leading terms of a section are a section for the torsor under the fixed points. -/
theorem exists_leadingRow {a : ℤ} (ha : ∀ j, a < l (y j) → z j = 0) :
    ∃ v ∈ V.rows fun a b ↦ i (c a b), ∀ j, p.toAlgHom (v j) = if l (y j) = a then z j else 0 := by
  have hz' : (fun j ↦ if l (y j) = a then z j else 0) ∈ E.rows fun a b ↦ r (i (c a b)) := by
    refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
    split_ifs with hj
    · rw [(RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hz j]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs with hb
      · rw [h.apply_apply_of_eq_zero (by simp [hb, hj]) (hy b j)]
      · rcases lt_or_gt_of_ne hb with hb | hb
        · rw [h.eq_zero_of_neg (by simpa [hj] using hb) (hy b j), tmul_zero, zero_tmul]
        · rw [ha b hb, zero_tmul, zero_tmul]
    · rw [map_zero]
      refine (Finset.sum_eq_zero fun b _ ↦ ?_).symm
      split_ifs with hb
      · rw [h.apply_eq_zero_of_ne hy fun h ↦ hj (h.symm.trans hb), map_zero, tmul_zero]
      · exact zero_tmul _ _
  obtain ⟨v, hv⟩ := (p.bijective_mapRows (isComatrix_comp i hc)).2 ⟨_, hz'⟩
  exact ⟨v, v.2, fun j ↦ congrFun (congrArg Subtype.val hv) j⟩

/-- Sections whose parts of large weight vanish on the torsor under the fixed points have no such
parts. -/
theorem eq_zero_of_section (σ : HomAlong i (AlgHom.id k S) E V)
    (hσ : σ.toAlgHom.comp p.toAlgHom = AlgHom.id k V.A) {a : ℤ}
    (ha : ∀ j, a < l (y j) → σ.toAlgHom (z j) = 0) (j : Fin n) (hj : a < l (y j)) : z j = 0 := by
  classical
  by_contra hne
  obtain ⟨m, hm, hmax⟩ := ({j | a < l (y j) ∧ z j ≠ 0} : Finset (Fin n)).exists_max_image
    (fun j ↦ l (y j)) ⟨j, by simp [hj, hne]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hmax
  obtain ⟨v, -, hv⟩ := h.exists_leadingRow hc hy p hz (a := l (y m)) fun b hb ↦ by
    by_contra hb'
    exact (hmax b ⟨hm.1.trans hb, hb'⟩).not_gt hb
  have h₁ := hv m
  rw [if_pos rfl] at h₁
  refine hm.2 ?_
  rw [← h₁, ← AlgHom.id_apply (R := k) (v m), ← hσ, AlgHom.comp_apply, h₁, ha m hm.1, map_zero]

end Rows

variable {K : Type u} [CommRing K] [Algebra k K] [Algebra S K] [IsScalarTower k S K]
  {E₀ E : AffineTorsor k P S} {V₀ V : AffineTorsor k M S} {F : AffineTorsor k P K}
  {W : AffineTorsor k M K} [Algebra S F] [IsScalarTower S K F] [Algebra S W] [IsScalarTower S K W]
  {φ₀ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) E₀ F}
  {φ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) E F}
  {ψ₀ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V₀ W}
  {ψ : AffineTorsor.Hom (IsScalarTower.toAlgHom k S K) V W}
  {p₀ : HomAlong r (AlgHom.id k S) V₀ E₀} {p : HomAlong r (AlgHom.id k S) V E}
  {q : HomAlong r (AlgHom.id k K) W F}

include h hc hy

/-- **Multipliers of sections** for torsors under the contracted group are those for the torsors
under the fixed points. -/
theorem smul_mem_rowsImage (hSK : Function.Injective (algebraMap S K))
    (h₀ : q.toAlgHom.comp ψ₀.toAlgHom = φ₀.toAlgHom.comp p₀.toAlgHom)
    (h₁ : q.toAlgHom.comp ψ.toAlgHom = φ.toAlgHom.comp p.toAlgHom)
    {σ₀ : HomAlong i (AlgHom.id k S) E₀ V₀} (hσ₀ : σ₀.toAlgHom.comp p₀.toAlgHom = AlgHom.id k V₀.A)
    {b : K} (hb : ∀ w ∈ φ₀.rowsImage c, b • w ∈ φ.rowsImage c) {w : Fin n → W.A}
    (hw : w ∈ ψ₀.rowsImage fun a b ↦ i (c a b)) :
    b • w ∈ ψ.rowsImage fun a b ↦ i (c a b) := by
  classical
  obtain ⟨σ, hσ, -⟩ := HomAlong.existsUnique_extend φ₀ (χ := AlgHom.id k K) (fun _ ↦ rfl)
    (σ₀.homComp ψ₀ (χ := IsScalarTower.toAlgHom k S K) fun _ ↦ rfl)
  change σ.toAlgHom.comp φ₀.toAlgHom = ψ₀.toAlgHom.comp σ₀.toAlgHom at hσ
  have hσq : σ.toAlgHom.comp q.toAlgHom = AlgHom.id k W.A := by
    refine algHom_ext_of_hom ψ₀ (fun b ↦ by simp [HomAlong.map_algebraMap]) ?_
    rw [AlgHom.comp_assoc, h₀, ← AlgHom.comp_assoc, hσ, AlgHom.comp_assoc, hσ₀, AlgHom.comp_id,
      AlgHom.id_comp]
  obtain ⟨u, hu, rfl⟩ := hw
  let u' (a : ℤ) (j : Fin n) : V₀.A := if l (y j) = a then u j else 0
  have key (a : ℤ) : b • (ψ₀.toAlgHom ∘ u' a) ∈ ψ.rowsImage fun a b ↦ i (c a b) := by
    obtain ⟨⟨v, hv⟩, hvu⟩ := (σ₀.bijective_mapRows hc).2 ⟨u' a, h.ite_mem_rows hy hu a⟩
    obtain ⟨z, hz, hzv⟩ := hb _ ⟨v, hv, rfl⟩
    have hσz (j : Fin n) : σ.toAlgHom (φ.toAlgHom (z j)) = b • ψ₀.toAlgHom (u' a j) := by
      have h₂ : φ.toAlgHom (z j) = b • φ₀.toAlgHom (v j) := congrFun hzv j
      have h₃ : σ₀.toAlgHom (v j) = u' a j := congrFun (congrArg Subtype.val hvu) j
      rw [h₂, Algebra.smul_def, map_mul, σ.map_algebraMap, AlgHom.id_apply, ← Algebra.smul_def,
        ← h₃]
      exact congrArg (b • ·) (DFunLike.congr_fun hσ (v j))
    have hz₀ (j : Fin n) (hj : a < l (y j)) : z j = 0 := by
      refine φ.injective_toAlgHom hSK ?_
      rw [map_zero]
      refine h.eq_zero_of_section hc hy q (φ.comp_mem_rows hz) σ hσq (fun j hj ↦ ?_) j hj
      exact (hσz j).trans (by simp [u', hj.ne'])
    obtain ⟨t, ht, htz⟩ := h.exists_leadingRow hc hy p hz hz₀
    refine ⟨t, ht, funext fun j ↦ ?_⟩
    change ψ.toAlgHom (t j) = b • ψ₀.toAlgHom (u' a j)
    have h₂ : ψ.toAlgHom (t j) = σ.toAlgHom (φ.toAlgHom (p.toAlgHom (t j))) :=
      (DFunLike.congr_fun hσq _).symm.trans (congrArg σ.toAlgHom (DFunLike.congr_fun h₁ (t j)))
    rw [h₂, htz]
    split_ifs with hj
    · exact hσz j
    · simp [u', hj]
  have hsum : b • (ψ₀.toAlgHom ∘ u) = ∑ a ∈ Finset.univ.image fun j ↦ l (y j),
      b • (ψ₀.toAlgHom ∘ u' a) := by
    funext j
    change b • ψ₀.toAlgHom (u j) = _
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, u']
    exact ((Finset.sum_eq_single (l (y j)) (fun a _ ha ↦ by simp [ha.symm]) (by simp)).trans
      (by rw [if_pos rfl])).symm
  exact (congrArg (· ∈ _) hsum).mpr (sum_mem fun a _ ↦ key a)

end SatakeTheory.Parabolic.IsContraction
