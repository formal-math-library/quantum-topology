/-
The rank of the reflection equation algebra over quantum Frobenius and the dimension of the small
quantum group of GL_N.
-/
import Canon.Lemmas.FurtherNotions.LensSeries.TypeA
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Lemmas.ShortProofs.QuiverFinite.BlockSpan
import Canon.Lemmas.ShortProofs.QuiverFinite.InverseEntries
import Canon.Lemmas.ShortProofs.QuiverReduction.MomentSquare
import Canon.Lemmas.StatementNotions.SmallHopf.HomogeneousBasis

/-!
# Two ranks of type `A`

Let `q` be a primitive root of unity of odd order `ℓ > 1`.  The reflection equation algebra of
`GL_N` is spanned over the image of quantum Frobenius by `ℓ ^ (N ^ 2)` elements, and this is the
dimension of the small quantum group of `GL_N`.

* `QuantumGroup.ReflectionCoend.exists_span_reflectionAlgebra`: the spanning family.
* `QuantumGroup.CartanDatum.IsLongestWord.two_mul_length_typeA`: the length of a longest word.
* `QuantumGroup.ReflectionCoend.finrank_smallHopf_gl`: the dimension.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Module.GeneralLinearBasis QuantumGroup.CartanDatum QuantumGroup.QuiverFrobenius
  QuantumGroup.ReductiveDatum ShortProofs.QuiverFinite StatementNotions StatementNotions.SmallHopf

namespace QuantumGroup.ReflectionCoend

/-- **The reflection equation algebra** is spanned by `ℓ ^ (N ^ 2)` elements over the image of
quantum Frobenius. -/
theorem exists_span_reflectionAlgebra {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) (N : ℕ) :
    ∃ s : (Fin N × Fin N → Fin ℓ) → ReflectionAlgebra q N, ∀ a,
      ∃ z : (Fin N × Fin N → Fin ℓ) → CoordRing ℂ N,
        a = ∑ e, reflectionFrobenius hℓ hℓ1 hq N (z e) * s e := by
  let φ := reflectionFrobenius hℓ hℓ1 hq N
  let _ : Algebra (CoordRing ℂ N) (ReflectionAlgebra q N) :=
    φ.toRingHom.toAlgebra' fun c x =>
      (Subalgebra.mem_center_iff.1 (reflectionFrobenius_mem_center c) x).symm
  have := IsScalarTower.of_algebraMap_eq (R := ℂ) (S := CoordRing ℂ N) (A := ReflectionAlgebra q N)
    fun r => (φ.commutes r).symm
  have hφ : ∀ i j, AlgHom.id ℂ _ (reflectionCoeff q N ℓ i j) =
      algebraMap (CoordRing ℂ N) (ReflectionAlgebra q N) (glGen N i j) := fun i j =>
    congrFun (congrFun ((isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq N).eq_reflectionCoeff
      hℓ1) i) j |>.symm
  obtain ⟨s, hs⟩ := exists_span_reflection (CoordRing ℂ N) hq hℓ hℓ1 rfl rfl (reflGen q N)
    (AlgHom.id ℂ _) rfl fun i j => ⟨_, hφ i j⟩
  refine ⟨s, fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin (CoordRing ℂ N)
      (Set.range fun u : Fin N × Fin N => reflGen q N u.1 u.2) := by
    have hgen : ∀ i j, reflGen q N i j ∈ Algebra.adjoin (CoordRing ℂ N)
        (Set.range fun u : Fin N × Fin N => reflGen q N u.1 u.2) := fun i j =>
      Algebra.subset_adjoin ⟨(i, j), rfl⟩
    have hinv := inverse_mem_subalgebra _ hq hℓ hℓ1 (AlgHom.id ℂ _) hgen
      (points ℂ N (CoordRing ℂ N) (AlgHom.id ℂ _)).isUnit hφ
    exact reflection_induction (S := (Algebra.adjoin (CoordRing ℂ N) _).restrictScalars ℂ) hgen
      hinv a
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hs ha)
  exact ⟨z, hz.symm.trans (Finset.sum_congr rfl fun e _ => Algebra.smul_def _ _)⟩

/-- A longest word of type `A_m` has `m (m + 1) / 2` letters. -/
theorem _root_.QuantumGroup.CartanDatum.IsLongestWord.two_mul_length_typeA {m : ℕ}
    {w : List (Fin m)} (hw : (typeA m).IsLongestWord w) : 2 * w.length = m * (m + 1) := by
  have h := congrArg Multiplicative.toAdd (FurtherNotions.LensSeries.prod_positiveRoots_typeA m
    (M := Multiplicative ℕ) fun _ => Multiplicative.ofAdd 1)
  simp only [Finset.prod_const, toAdd_ofAdd, toAdd_prod, toAdd_pow, smul_eq_mul, mul_one] at h
  have h' := hw.length_eq_encard_positiveRoots
  rw [(isFiniteType_typeA m).finite_positiveRoots.encard_eq_coe_toFinset_card, Nat.cast_inj] at h'
  have h₁ := Finset.sum_range_reflect (fun i => i) (m + 1)
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, add_zero] at h₁
  rw [h', h, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.sub_add_eq, Nat.add_sub_cancel]
  rw [h₁, mul_comm, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]

/-- **The dimension of the small quantum group** of `GL_N`. -/
theorem finrank_smallHopf_gl {N : ℕ} {q : ℂˣ} (hodd : Odd (orderOf q)) (h1 : 1 < orderOf q) :
    Module.finrank ℂ (SmallHopf (gl N) q) = orderOf q ^ (N ^ 2) := by
  have : Fact ((gl N).IsFrobeniusOrder q) := ⟨h1, hodd, fun _ => Nat.coprime_one_right _⟩
  obtain ⟨w, hw⟩ := (gl N).isFiniteType.exists_isLongestWord
  obtain ⟨B, -⟩ := exists_basis (q := q) hw
  have h := IsLongestWord.two_mul_length_typeA hw
  rw [Module.finrank_eq_card_basis B]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ, Module.finrank_fin_fun, ← pow_add]
  congr 1
  cases N with
  | zero => simpa using h
  | succ n =>
    simp only [Nat.add_sub_cancel] at h
    linarith

end QuantumGroup.ReflectionCoend

end
