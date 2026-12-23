import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.GroupConnection
import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.SpokeGraph
import Canon.Lemmas.SmallIndexSubfactors.Foundations.PrincipalGraphOfTable
import Canon.Lemmas.Subfactor.EvenFrobeniusClass
import Canon.Lemmas.Subfactor.HaagerupDual

/-!
# The spoke graph as the principal graph of a near group

Let `N` be a subalgebra of `M` with the algebraic data of a subfactor of finite index. If
bimodules over `N` satisfy the bounds of a near group with respect to `M`, in the images of a
Frobenius class, then they give even bimodules with the two tables of products, which make the
spoke graph of the group the principal graph.

## Main statements

* `FarTopology.Subfactor.GroupBounds.exists_evenObjects`
* `FarTopology.Subfactor.IsGroupObjects.isPrincipalGraph_spokeGraph`
-/

open CategoryTheory MonoidalCategory Limits TensorProduct MulOpposite Module Subfactor
open SmallIndexSubfactors (isPrincipalGraph_of_table)

universe u

namespace FarTopology.Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}
  {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x) (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n)
  {κ : Type*} [Fintype κ] (b bs : κ → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)
  {ι : Type} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]
  {K' : ObjectProperty (BimodCatB ℂ ↥N)}

omit [Fintype κ] in
/-- A bimodule of a near group is even, being a summand of a power of `M`. -/
theorem GroupBounds.isEvenBimodule {S : ι → BimodCatB ℂ ↥N}
    (h : GroupBounds ι (inclusionBimodule N) S)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N)) (hS : ∀ a, K' (S a)) (a : ι) :
    IsEvenBimodule N (S a) := by
  by_cases ha : a = 0
  · obtain ⟨u⟩ := h.unit
    subst ha
    exact (isEvenBimodule_unit N).of_retract (Retract.ofIso u)
  have hG := hK'.prop_gen
  obtain ⟨Z, -, ⟨e⟩⟩ := hK'.exists_iso_biprod (hS a)
    (hK'.prop_tensor (hK'.prop_tensor hG hG) hG) (h.finrank_end hK' a)
    (by rw [← hK'.finrank_tensorRight (hS a) (hK'.prop_tensor hG hG)]
        exact h.finrank_left_ne_zero hK' hS ha)
  exact (((isEvenBimodule_inclusionBimodule N).tensor (isEvenBimodule_inclusionBimodule N)).tensor
    (isEvenBimodule_inclusionBimodule N)).of_retract
      ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩

omit [Fintype κ] in
/-- The objects with the tables are even. -/
theorem IsGroupObjects.isEvenBimodule {T : ι ⊕ ι → BimodCatB ℂ ↥N}
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsGroupObjects K' (inclusionBimodule N) T) (a : ι ⊕ ι) : IsEvenBimodule N (T a) := by
  have step : ∀ a b, rightTable a b ≠ 0 → IsEvenBimodule N (T a) → IsEvenBimodule N (T b) := by
    intro a b hab ha
    obtain ⟨Z, -, ⟨e⟩⟩ := hK'.exists_iso_biprod (hT.prop b) (hT.right a).1
      (by rw [hT.orth, if_pos rfl])
      (by rw [(hT.right a).finrank_hom_left hK'.toIsSchurClass hT.prop hT.orth b]; exact hab)
    exact (ha.tensor (isEvenBimodule_inclusionBimodule N)).of_retract
      ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩
  have h0 : IsEvenBimodule N (T (.inl 0)) := by
    obtain ⟨i⟩ := hT.unit
    exact (isEvenBimodule_unit N).of_retract (Retract.ofIso i)
  have h1 : ∀ k, IsEvenBimodule N (T (.inr k)) := fun k =>
    step (.inr 0) _ (by simp only [rightTable]; split_ifs <;> omega)
      (step (.inl 0) _ (by simp [rightTable]) h0)
  rcases a with k | k
  exacts [step (.inr k) _ (by simp [rightTable]) (h1 k), h1 k]

include hEN hEl hEr hb hbs

/-- **The even bimodules of a near group.** -/
theorem GroupBounds.exists_evenObjects [Nontrivial ι] [Nontrivial M] {S : ι → BimodCatB ℂ ↥N}
    (h : GroupBounds ι (inclusionBimodule N) S)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N)) (hS : ∀ a, K' (S a))
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hTN : TensorPowerSucc.IsSchurSemisimple N ⊤ N) :
    ∃ T, IsGroupObjects (ι := ι) (IsEvenBimodule N) (inclusionBimodule N) T :=
  h.exists_isGroupObjects (isFrobeniusClass_isEvenBimodule hEN hEl hEr b bs hb hbs hNN fun z hz =>
      (exists_eq_smul_one_of_finrank_unit_hom h.hom_unit_G (z : M) fun a ha =>
        congrArg Subtype.val (hz ⟨a, ha⟩)).imp fun _ hw => Subtype.ext hw)
    (h.isEvenBimodule hK' hS) (isInduction_inductionTop hTN)

/-- **The spoke graph as the principal graph of the even bimodules.** -/
theorem IsGroupObjects.isPrincipalGraph_spokeGraph {T : ι ⊕ ι → BimodCatB ℂ ↥N}
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hNT : TensorPowerSucc.IsSchurSemisimple N N ⊤)
    (hK' : K'.IsFrobeniusClass ℂ (inclusionBimodule N))
    (hT : IsGroupObjects K' (inclusionBimodule N) T) :
    IsPrincipalGraph N (spokeGraph ι) := by
  refine isPrincipalGraph_of_table hEN hEl hEr b bs hb hbs hNN hNT hK' (spokeGraph ι)
    (fun w => spokeEven w = true) rfl spokeEvenEquiv (hT.isEvenBimodule hK') hT.orth ?_
    (fun a => ?_) spokeGraph_bipartite spokeGraph_rigid
  · have h0 : spokeEvenEquiv.symm ⟨(spokeGraph ι).base, rfl⟩ = Sum.inl (0 : ι) :=
      (Equiv.symm_apply_eq _).2 rfl
    rw [h0]
    exact hT.unit
  · simp only [spokeGraph_even_paths]
    exact hT.right a

end FarTopology.Subfactor
