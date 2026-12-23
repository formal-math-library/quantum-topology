/-
Müger's Lemma 2.13 for a fusion subcategory of a pre-modular category, in terms of the S-matrix.
-/
import Canon.Lemmas.TensorCat.CentralizerModular

/-!
# The sum of a column of the S-matrix over a fusion subcategory

Let `C` be a pre-modular category over a field `k` with ribbon structure `θ`, whose simple
objects have only scalar endomorphisms, and let `D` be a fusion subcategory of `C` that contains
the dual of each of its objects.  The sum of `d(i) s_{w,i}` over the classes `i` of the simple
objects of `D` is `d(w) ∑ d(i)²` if the simple object `w` centralizes `D`, and `0` otherwise
(Müger, *On the structure of modular categories*, Lemma 2.13).  This is
`Pivotal.sum_trace_mul_trace_monodromy` for the chosen representatives of the classes of simple
objects, with the scalar trace of `TensorCat.exists_cyclicTrace_of_isPremodular`.

## Main statements

* `TensorCat.IsPremodular.sum_ribbonScalarDim_mul_sMatrix_eq`: the lemma.
-/

open CategoryTheory MonoidalCategory BraidedCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- Müger's Lemma 2.13 in terms of the S-matrix.  Let `D` be a fusion subcategory, closed under
duals, of a pre-modular category with split simple objects, and `K` the set of the classes of
its simple objects.  For a class `w` of simple objects, the sum of `d(i) s_{w,i}` over `i` in
`K` is `d(w) ∑ i ∈ K, d(i)²` if `w` centralizes `D`, and `0` otherwise. -/
theorem IsPremodular.sum_ribbonScalarDim_mul_sMatrix_eq {θ : 𝟭 C ≅ 𝟭 C}
    (hpre : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) [IsThickMonoidal D] (hD : ∀ X : C, D X → D Xᘁ)
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (K : Finset (SimpleClass C))
    (hK : ∀ a, a ∈ K ↔ D a.out) (w : SimpleClass C) [Decidable (centralizer D w.out)] :
    ∑ i ∈ K, ribbonScalarDim k θ i.out * sMatrix k θ w i =
      if centralizer D w.out then
        ribbonScalarDim k θ w.out * ∑ i ∈ K, ribbonScalarDim k θ i.out ^ 2
      else 0 := by
  classical
  have hF := hpre.1
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hsplit' : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX =>
    exists_eq_smul_id_of_surjective_algebraMap (hsplit X hX).2
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  let X : SimpleClass C → C := fun a => a.out
  let X' : SimpleClass C → C := fun a => (a.out)ᘁ
  let _ : ∀ a, ExactPairing (X' a) (X a) := fun a => twistedPairing θ a.out
  obtain ⟨tr, htr, hcyc, hptr', hunit, hleft'⟩ := exists_cyclicTrace_of_isPremodular k θ hpre
  have hptr : ∀ (i : SimpleClass C) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (Pivotal.rightPartialTrace (X i) (X' i) h) := fun i => hptr' (X i)
  have hleft : ∀ i, Pivotal.leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C) :=
    fun i => hleft' (X i)
  obtain ⟨dual, hdual'⟩ := SimpleClass.exists_dual_of_split k hsplit' X'
  have hdual : ∀ i, Nonempty (X' i ≅ X (dual i)) := fun i => ⟨(hdual' i).some.symm⟩
  let one : SimpleClass C := SimpleClass.mk (𝟙_ C)
  obtain ⟨e1⟩ : Nonempty (X one ≅ 𝟙_ C) := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  have hS : ∀ i j : SimpleClass C,
      tr (X i ⊗ X j) (Pivotal.monodromy (X i) (X j)) = sMatrix k θ i j := fun i j => htr _ _
  have hd : ∀ i : SimpleClass C, tr (X i) (𝟙 (X i)) = ribbonScalarDim k θ i.out := fun i =>
    htr _ _
  let K' : Finset (SimpleClass C) := Finset.univ.filter fun a => centralizer D a.out
  have hK'0 : ∀ a, a ∈ K' ↔ centralizer D a.out := fun a => by simp [K']
  have hone : one ∈ K := (hK one).mpr (IsThickMonoidal.prop_of_iso D e1.symm D.prop_unit)
  have hKdual : ∀ i ∈ K, dual i ∈ K := fun i hi =>
    (hK _).mpr (IsThickMonoidal.prop_of_iso D (hdual i).some (hD _ ((hK i).mp hi)))
  have hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ Dec : Decomposition X (X y ⊗ X z), ∀ j, Dec.idx j ∈ K := by
    intro y hy z hz
    obtain ⟨Dec⟩ := nonempty_decomposition_out k (y.out ⊗ z.out)
    exact ⟨Dec, fun j => (hK _).mpr (D.prop_of_retract ⟨Dec.ι j, Dec.π j, Dec.ι_π j⟩
      (D.prop_tensor ((hK y).mp hy) ((hK z).mp hz)))⟩
  have hK' : ∀ w, w ∈ K' ↔ ∀ i ∈ K, Pivotal.monodromy (X w) (X i) = 𝟙 (X w ⊗ X i) := by
    intro w
    rw [hK'0, centralizer_iff_forall_simpleClass k]
    exact ⟨fun h i hi => h i ((hK i).mp hi), fun h i hi => h i ((hK i).mpr hi)⟩
  have key := Pivotal.sum_trace_mul_trace_monodromy X X' tr hcyc hptr hunit hleft
    SimpleClass.homOrthogonal_out (fun a => hsplit' a.out inferInstance)
    SimpleClass.id_out_ne_zero one e1 dual hdual K K' hone hKdual hKdec hK' w
  simp only [hS, hd] at key
  rw [key]
  by_cases hw : centralizer D w.out
  · rw [if_pos hw, if_pos ((hK'0 w).mpr hw)]
  · rw [if_neg hw, if_neg fun h => hw ((hK'0 w).mp h)]

end TensorCat
