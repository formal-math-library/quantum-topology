/-
A fusion subcategory and its centralizer generate what centralizes their intersection.
-/
import Canon.Lemmas.SphericalCover.Simples
import Canon.Lemmas.SquaredNorm.DoubleCentralizer
import Canon.Lemmas.Pivotal.NormalizedLoop
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.FusionSubcategory

/-!
# A fusion subcategory and its centralizer generate

Let `K` be a fusion subcategory of a braided fusion category over an algebraically closed field of
characteristic zero and `K'` its centralizer.

* `TensorCat.exists_hom_tensor_ne_zero_of_centralizer`: a simple object that centralizes
  `K ∩ K'` receives a non-zero morphism from `a ⊗ b` for a simple object `a` of `K` and a simple
  object `b` of `K'`.

Neither non-degeneracy of `K` nor a spherical structure is assumed: the proof is the killing
identity for a normalised frame.  If no constituent of `y ⊗ z` with `y` in `K` centralized `K`,
the Verlinde identity summed over `K` with the weights of the killing identity would give
`∑ d_i² = 0` over `K ∩ K'`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace SquaredNorm.IsNormalizedFrame

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
variable {I : Type*} {X Y : I → C} [∀ i, ExactPairing (X i) (Y i)]
  [∀ i, ExactPairing (Y i) (X i)] {d : I → k} (h : IsNormalizedFrame X Y d)
  (one : I) (e1 : X one ≅ 𝟙_ C) (dual : I → I) (hdual : ∀ i, Nonempty (Y i ≅ X (dual i)))

include h e1 hdual in
/-- In a normalised frame let `K` be a closed set of members and let `X z` centralize the members
of `K` that centralize `K`.  If the squared dimensions of these members do not sum to zero, some
constituent of some `X y ⊗ X z` with `y` in `K` centralizes `K`. -/
theorem exists_constituent_centralize (K : Finset I) (hone : one ∈ K)
    (hKdual : ∀ i ∈ K, dual i ∈ K)
    (hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ D : Decomposition X (X y ⊗ X z), ∀ j, D.idx j ∈ K)
    (hne : ∑ i ∈ K, d i ^ 2 ≠ 0) (hne' : ∀ R ⊆ K, R.Nonempty → ∑ i ∈ R, d i ^ 2 ≠ 0) (z : I)
    (hz : ∀ i ∈ K, (∀ l ∈ K, TensorCat.Centralize (X i) (X l)) →
      TensorCat.Centralize (X z) (X i))
    (D : ∀ y, Decomposition X (X y ⊗ X z)) :
    ∃ y ∈ K, ∃ j, ∀ i ∈ K, TensorCat.Centralize (X ((D y).idx j)) (X i) := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := h.splitUnit.id_ne_zero
  let lam : I → I → k := fun v i => coeff k (Pivotal.encircle (X i) (Y i) (X v))
  have hlam : ∀ v i, Pivotal.encircle (X i) (Y i) (X v) = lam v i • 𝟙 (X v) := fun v i =>
    (h.frame.split v).eq_smul _
  choose τ hτ using fun y j => h.splitUnit.exists_smul
    (Pivotal.leftTrace (X y ⊗ X z) (Y z ⊗ Y y) ((D y).π j ≫ (D y).ι j))
  -- the Verlinde identity, summed over the colours in `K` with the weights of the killing identity
  have hvan : ∀ y ∈ K, ∑ i ∈ K, lam y i * d y * (lam z i * d z) = 0 := by
    intro y hy
    have hterm : ∀ i, lam y i * d y * (lam z i * d z) =
        ∑ j, τ y j * (d i * lam ((D y).idx j) i) := by
      intro i
      rw [Pivotal.encircle_mul_encircle_eq_sum_of_decomposition (X i) (Y i) (X y) (Y y) (X z)
        (Y z) h1 (h.frame.split i).exists_smul (h.rightTrace_id i) (h.leftTrace_id y)
        (h.leftTrace_id z) (hlam y i) (hlam z i) (D y) (fun j => lam ((D y).idx j) i) (τ y)
        (fun j => hlam _ i) (hτ y), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, h.sum_mul_coeff_encircle one e1 dual hdual K hone hKdual hKdec,
      if_neg fun hj => (hcon y hy j).elim fun i hi => hi.2 (hj i hi.1), mul_zero]
  -- summed over `y`, only the colours that centralize `K` remain
  have hsum : ∑ i ∈ K, lam z i * d z * (d i * ∑ y ∈ K, d y * lam i y) = 0 := by
    calc ∑ i ∈ K, lam z i * d z * (d i * ∑ y ∈ K, d y * lam i y)
        = ∑ i ∈ K, ∑ y ∈ K, d y * (lam y i * d y * (lam z i * d z)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hsymm : d y * lam y i = d i * lam i y := h.mul_coeff_encircle_comm y i
          calc lam z i * d z * (d i * (d y * lam i y))
              = d y * (lam z i * d z) * (d i * lam i y) := by ring
            _ = _ := by rw [← hsymm]; ring
      _ = ∑ y ∈ K, d y * ∑ i ∈ K, lam y i * d y * (lam z i * d z) := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun y hy => by rw [hvan y hy, mul_zero]
  let R := K.filter fun i => ∀ l ∈ K, TensorCat.Centralize (X i) (X l)
  have hR : one ∈ R := Finset.mem_filter.2
    ⟨hone, fun l _ => (TensorCat.centralize_unit_left (X l)).of_iso_left e1.symm⟩
  apply mul_ne_zero (mul_ne_zero (h.ne_zero z) hne)
    (hne' R (Finset.filter_subset _ _) ⟨one, hR⟩)
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hsum
  rw [h.sum_mul_coeff_encircle one e1 dual hdual K hone hKdual hKdec]
  split_ifs with hc
  · have hzi : lam z i = d i := by
      have h2 : Pivotal.encircle (X i) (Y i) (X z) = d i • 𝟙 (X z) :=
        Pivotal.encircle_eq_smul_of_monodromy_eq_id_of_rightTrace (X i) (Y i) (hz i hi hc)
          (h.rightTrace_id i)
      change coeff k (Pivotal.encircle (X i) (Y i) (X z)) = d i
      rw [h2, (h.frame.split z).coeff_smul_id]
    rw [hzi]
    ring
  · ring

end SquaredNorm.IsNormalizedFrame

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

include k in
/-- **Generation by a fusion subcategory and its centralizer.**  A simple object that centralizes
the intersection of a fusion subcategory `K` with its centralizer receives a non-zero morphism
from a tensor product of a simple object of `K` and a simple object of the centralizer. -/
theorem exists_hom_tensor_ne_zero_of_centralizer (K : ObjectProperty C) [IsThickMonoidal K]
    (Z : C) [Simple Z] (hZ : ∀ X, K X → centralizer K X → Centralize Z X) :
    ∃ (a b : C) (f : a ⊗ b ⟶ Z), Simple a ∧ Simple b ∧ K a ∧ centralizer K b ∧ f ≠ 0 := by
  classical
  obtain ⟨hr⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨q, d, hN⟩ := SphericalCover.exists_isNormalizedFrame_out k (C := C)
  let X : SimpleClass C → C := fun a => a.out
  let Y : SimpleClass C → C := fun a => (a.outᘁ : C)
  let _ : ∀ a, ExactPairing (Y a) (X a) := q
  obtain ⟨dual, hdual'⟩ := SimpleClass.exists_dual_of_split k
    (IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)) Y
  have hdual : ∀ i, Nonempty (Y i ≅ X (dual i)) := fun i => ⟨(hdual' i).some.symm⟩
  have := simple_unit_of_isSemisimple k (C := C)
  obtain ⟨e1⟩ : Nonempty (X (SimpleClass.mk (𝟙_ C)) ≅ 𝟙_ C) :=
    SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  let Kf : Finset (SimpleClass C) := Finset.univ.filter fun a => K a.out
  have hKf : ∀ a, a ∈ Kf ↔ K a.out := fun a => by simp [Kf]
  have hcent : ∀ w : SimpleClass C, (∀ i ∈ Kf, Centralize w.out i.out) → centralizer K w.out :=
    fun w hw => (centralizer_iff_forall_simpleClass k K w.out).2 fun a ha => hw a ((hKf a).2 ha)
  obtain ⟨iz⟩ := SimpleClass.nonempty_out_mk_iso Z
  let Dec : ∀ y, Decomposition X (X y ⊗ X (SimpleClass.mk Z)) := fun y =>
    (nonempty_decomposition_out k _).some
  obtain ⟨y, hy, j, hj⟩ := hN.exists_constituent_centralize (SimpleClass.mk (𝟙_ C)) e1 dual hdual
    Kf ((hKf _).2 (IsThickMonoidal.prop_of_iso K e1.symm K.prop_unit))
    (fun i hi => (hKf _).2 (IsThickMonoidal.prop_of_iso K (hdual i).some
      (IsThickMonoidal.prop_rightDual k K ((hKf i).1 hi))))
    (fun y hy z hz => ⟨(nonempty_decomposition_out k (y.out ⊗ z.out)).some, fun j => (hKf _).2
      (K.prop_of_retract ⟨_, _, (nonempty_decomposition_out k (y.out ⊗ z.out)).some.ι_π j⟩
        (K.prop_tensor ((hKf y).1 hy) ((hKf z).1 hz)))⟩)
    (hN.sum_sq_ne_zero (SphericalCover.nonempty_decomp_out k) Kf
      ⟨_, (hKf _).2 (IsThickMonoidal.prop_of_iso K e1.symm K.prop_unit)⟩)
    (fun R _ hR => hN.sum_sq_ne_zero (SphericalCover.nonempty_decomp_out k) R hR)
    (SimpleClass.mk Z)
    (fun i hi hc => (hZ _ ((hKf i).1 hi) (hcent i hc)).of_iso_left iz.symm)
    Dec
  let D := Dec y
  let g := (tensorLeftHomEquiv (D.idx j).out y.out (y.outᘁ : C) (SimpleClass.mk Z).out).symm (D.ι j)
  refine ⟨(y.outᘁ : C), (D.idx j).out, g ≫ iz.hom, IsMultitensor.simple_of_exactPairing k y.out _,
    inferInstance, IsThickMonoidal.prop_rightDual k K ((hKf y).1 hy), hcent _ hj, fun h0 => ?_⟩
  have hg : g = 0 := (cancel_mono iz.hom).1 (h0.trans Limits.zero_comp.symm)
  have h1 : D.ι j = 0 := by
    rw [← (tensorLeftHomEquiv (D.idx j).out y.out (y.outᘁ : C)
      (SimpleClass.mk Z).out).apply_symm_apply (D.ι j)]
    change (tensorLeftHomEquiv (D.idx j).out y.out (y.outᘁ : C) _) g = 0
    rw [hg]
    simp [tensorLeftHomEquiv]
  apply SimpleClass.id_out_ne_zero (D.idx j)
  rw [← D.ι_π j, h1, Limits.zero_comp]

end TensorCat
