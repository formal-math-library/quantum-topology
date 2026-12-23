import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Module
import Mathlib.Data.Fintype.BigOperators

/-!
# Growth of standard exponents

The rank of a set of generators is the rank of the lattice they span. The members of their monoid
with bounded entries are at most a power of the bound, the exponent the rank, and the monoid has
`N ^ rank` members with coefficients below `N` in pairwise distinct classes modulo `N` times the
lattice. Consequently standard elements of bounded weight grow with exponent at most the dimension.
-/

open Submodule Finset

namespace Canon.StandardFaces.Shape

variable {ι : Type*}

/-- An exponent vector as an integer vector. -/
def intVec : (ι → ℕ) →+ (ι → ℤ) :=
  (Nat.castAddMonoidHom ℤ).compLeft ι

/-- A coordinate of an exponent vector as an integer vector. -/
@[simp] lemma intVec_apply (s : ι → ℕ) (i : ι) : intVec s i = s i := rfl

/-- The exponent vectors embed in the integer vectors. -/
lemma intVec_injective : Function.Injective (intVec : (ι → ℕ) → ι → ℤ) :=
  fun _ _ h => funext fun i => by simpa using congrFun h i

/-- The lattice spanned by a finite set of exponent vectors. -/
def lattice (F : Finset (ι → ℕ)) : Submodule ℤ (ι → ℤ) :=
  span ℤ (intVec '' (F : Set (ι → ℕ)))

/-- The monoid of a set of generators lies in its lattice. -/
lemma intVec_mem_lattice {F : Finset (ι → ℕ)} {s : ι → ℕ}
    (hs : s ∈ AddSubmonoid.closure (F : Set (ι → ℕ))) : intVec s ∈ lattice F :=
  (AddSubmonoid.closure_le (S := (lattice F).toAddSubmonoid.comap intVec)).2
    (fun g hg => show intVec g ∈ lattice F from subset_span ⟨g, hg, rfl⟩) hs

variable [Finite ι]

/-- The rank over `ℚ` of a set of generators is the rank of its lattice. -/
theorem rank_eq_finrank_lattice (F : Finset (ι → ℕ)) :
    rank F = Module.finrank ℤ (lattice F) := by
  let e := Module.finBasis ℤ (lattice F)
  let cast : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) := (Algebra.linearMap ℤ ℚ).compLeft ι
  have hinj : Function.Injective cast := fun x y h =>
    funext fun i => by simpa [cast] using congrFun h i
  have hind : LinearIndependent ℚ fun j => cast (e j) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1
      ((e.linearIndependent.map' (lattice F).subtype (ker_subtype _)).map' cast
        (LinearMap.ker_eq_bot.2 hinj))
  have hcast : ∀ s, cast (intVec s) = ratVec s := fun s => funext fun i => by simp [cast, ratVec]
  have hspan : span ℚ (Set.range fun j => cast (e j)) = ratSpan F := by
    refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      refine (span_le.2 ?_ : lattice F ≤ ((ratSpan F).restrictScalars ℤ).comap cast) (e j).2
      rintro _ ⟨g, hg, rfl⟩
      show cast (intVec g) ∈ ratSpan F
      exact hcast g ▸ subset_span ⟨g, hg, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      have h := congrArg (fun v : lattice F => cast v)
        (e.sum_repr ⟨intVec g, subset_span ⟨g, hg, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_zsmul, hcast] at h
      exact h ▸ sum_mem fun j _ => zsmul_mem (subset_span (Set.mem_range_self j)) _
  rw [rank, ← hspan, finrank_span_eq_card hind, Fintype.card_fin]

/-- As many coordinates as the rank separate the lattice. -/
theorem exists_separating_coordinates (F : Finset (ι → ℕ)) :
    ∃ J : Finset ι, J.card ≤ rank F ∧ ∀ v ∈ lattice F, (∀ j ∈ J, v j = 0) → v = 0 := by
  classical
  let φ : ι → Module.Dual ℤ (lattice F) := fun i => (LinearMap.proj i).comp (lattice F).subtype
  obtain ⟨J, hJ, hmax⟩ := exists_maximal_linearIndepOn ℤ φ
  have := Fintype.ofFinite ι
  refine ⟨J.toFinset, ?_, fun v hv h0 => funext fun i => ?_⟩
  · rw [Set.toFinset_card, rank_eq_finrank_lattice]
    refine hJ.fintype_card_le_finrank.trans_eq ?_
    exact ((Module.finBasis ℤ (lattice F)).toDualEquiv).finrank_eq.symm
  by_cases hi : i ∈ J
  · exact h0 i (Set.mem_toFinset.2 hi)
  obtain ⟨a, ha, hmem⟩ := hmax i hi
  have hker : span ℤ (φ '' J) ≤ LinearMap.ker (Module.Dual.eval ℤ (lattice F) ⟨v, hv⟩) :=
    span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact h0 j (Set.mem_toFinset.2 hj))
  exact (mul_eq_zero.1 (show a * v i = 0 from hker hmem)).resolve_left ha

/-- Members of a monoid with bounded entries are at most a power of the bound, the exponent the
rank. -/
theorem card_le_pow_rank {F T : Finset (ι → ℕ)} {W : ℕ}
    (hT : ∀ s ∈ T, s ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) ∧ ∀ i, s i ≤ W) :
    T.card ≤ (W + 1) ^ rank F := by
  classical
  obtain ⟨J, hJ, hsep⟩ := exists_separating_coordinates F
  refine le_trans ?_ (Nat.pow_le_pow_right W.succ_pos hJ)
  have hcard : (Fintype.piFinset fun _ : J => range (W + 1)).card = (W + 1) ^ J.card := by simp
  rw [← hcard]
  refine card_le_card_of_injOn (fun s j => s j.1)
    (fun s hs => Fintype.mem_piFinset.2 fun j =>
      mem_range.2 (Nat.lt_succ_of_le ((hT s hs).2 j)))
    fun s hs t ht h => intVec_injective (sub_eq_zero.1 (hsep _ ?_ fun j hj => ?_))
  · exact sub_mem (intVec_mem_lattice (hT s hs).1) (intVec_mem_lattice (hT t ht).1)
  · simpa [sub_eq_zero] using congrFun h ⟨j, hj⟩

/-- The monoid of `F` has `N ^ rank F` members with coefficients below `N` in distinct classes
modulo `N` times the lattice. -/
theorem exists_residues (F : Finset (ι → ℕ)) (N : ℕ) [NeZero N] :
    ∃ r : (Fin (rank F) → Fin N) → ι → ℕ,
      (∀ a, r a ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) ∧ r a ≤ (N - 1) • ∑ g ∈ F, g) ∧
      ∀ a b, ∀ s ∈ AddSubmonoid.closure (F : Set (ι → ℕ)),
        ∀ t ∈ AddSubmonoid.closure (F : Set (ι → ℕ)), N • s + r a = N • t + r b → a = b := by
  classical
  let e : Module.Basis (Fin (rank F)) ℤ (lattice F) :=
    Module.finBasisOfFinrankEq ℤ (lattice F) (rank_eq_finrank_lattice F).symm
  have hz : ∀ j, ∃ z : (ι → ℕ) → ℤ, ∑ g ∈ F, z g • intVec g = (e j : ι → ℤ) :=
    fun j => (Submodule.mem_span_image_finset_iff_exists_fun' ℤ).1 (e j).2
  choose z hz using hz
  let m : (Fin (rank F) → Fin N) → (ι → ℕ) → ℕ := fun a g =>
    ((∑ j, ((a j : ℕ) : ℤ) * z j g) % N).toNat
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hm : ∀ a g, (m a g : ℤ) = (∑ j, ((a j : ℕ) : ℤ) * z j g) % N := fun a g =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne')
  have hlt : ∀ a g, m a g ≤ N - 1 := fun a g => by
    have h := Int.emod_lt_of_pos (∑ j, ((a j : ℕ) : ℤ) * z j g) hN
    rw [← hm] at h
    omega
  refine ⟨fun a => ∑ g ∈ F, m a g • g, fun a => ⟨sum_mem fun g hg =>
    nsmul_mem (AddSubmonoid.subset_closure (mem_coe.2 hg)) _, fun i => ?_⟩, ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_le_sum fun g _ => Nat.mul_le_mul_right _ (hlt a g)
  -- each residue is its class up to `N` times the lattice
  have hcls : ∀ a, ∃ v ∈ lattice F, intVec (∑ g ∈ F, m a g • g) =
      ∑ j, ((a j : ℕ) : ℤ) • (e j : ι → ℤ) + (N : ℤ) • v := fun a => by
    refine ⟨∑ g ∈ F, (-((∑ j, ((a j : ℕ) : ℤ) * z j g) / (N : ℤ))) • intVec g,
      sum_mem fun g hg => smul_mem _ _ (subset_span ⟨g, hg, rfl⟩), ?_⟩
    simp only [map_sum, map_nsmul, ← hz, smul_sum, smul_smul]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [← natCast_zsmul, hm, ← sum_smul, ← add_smul, Int.emod_def]
    ring_nf
  intro a b s hs t ht hst
  obtain ⟨v, hvm, hv⟩ := hcls a
  obtain ⟨v', hvm', hv'⟩ := hcls b
  have heq : (N : ℤ) • (⟨_, intVec_mem_lattice hs⟩ : lattice F) +
      (∑ j, ((a j : ℕ) : ℤ) • e j + (N : ℤ) • ⟨v, hvm⟩) =
      (N : ℤ) • ⟨_, intVec_mem_lattice ht⟩ +
        (∑ j, ((b j : ℕ) : ℤ) • e j + (N : ℤ) • ⟨v', hvm'⟩) := by
    refine Subtype.ext ?_
    have h := congrArg intVec hst
    simp only [map_add, map_nsmul, hv, hv'] at h
    simpa [natCast_zsmul] using h
  funext j
  have h := congrArg (fun x => e.repr x j) heq
  simp only [map_add, map_zsmul, map_sum, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply, e.repr_self, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h
  refine Fin.ext (Nat.ModEq.eq_of_lt_of_lt ?_ (a j).isLt (b j).isLt)
  rw [Nat.modEq_iff_dvd]
  exact Dvd.intro (e.repr (⟨_, intVec_mem_lattice hs⟩ : lattice F) j -
    e.repr ⟨_, intVec_mem_lattice ht⟩ j + e.repr ⟨v, hvm⟩ j - e.repr ⟨v', hvm'⟩ j) (by linarith)

omit [Finite ι] in
/-- The weight is monotone. -/
lemma weight_mono (S : Shape ι) {s t : ι → ℕ} (h : s ≤ t) : S.weight s ≤ S.weight t := by
  rw [show t = s + fun i => t i - s i from funext fun i => (Nat.add_sub_of_le (h i)).symm, map_add]
  exact Nat.le_add_right _ _

/-- The monoid of a standard set has a power of `n + 1` members, the exponent its rank, of weight
at most `n` times that of the sum of the set. -/
theorem IsStandard.exists_finset_weight_le {S : Shape ι} {F : Finset (ι → ℕ)}
    (hF : S.IsStandard F) (n : ℕ) : ∃ T : Finset S.L, T.card = (n + 1) ^ rank F ∧
      ∀ s ∈ T, (s : ι → ℕ) ∈ AddSubmonoid.closure (F : Set (ι → ℕ)) ∧
        S.weight s ≤ n * S.weight (∑ g ∈ F, g) := by
  classical
  obtain ⟨r, hr, hinj⟩ := exists_residues F (n + 1)
  refine ⟨univ.image fun a => ⟨r a, hF.mem (hr a).1⟩, ?_, fun s hs => ?_⟩
  · rw [card_image_of_injective _ fun a b h => hinj a b 0 (zero_mem _) 0 (zero_mem _)
      (congrArg (fun x : ι → ℕ => (n + 1) • 0 + x) (congrArg Subtype.val h))]
    simp
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hs
    refine ⟨(hr a).1, ?_⟩
    exact (S.weight_mono (hr a).2).trans_eq (by rw [map_nsmul, Nat.add_sub_cancel, smul_eq_mul])

/-- Standard elements of bounded weight are at most a multiple of a power of the bound, the
exponent the dimension. -/
theorem exists_card_le_pow_dim (S : Shape ι) :
    ∃ C : ℕ, ∀ W, ∃ T : Finset S.L, T.card ≤ C * (W + 1) ^ S.dim ∧
      ∀ s : S.L, S.weight s ≤ W → s ∈ T := by
  classical
  have := Fintype.ofFinite ι
  let M : ℕ := S.gens.sup fun g => univ.sup g
  have hM : ∀ s ∈ S.monoid, ∀ i, s i ≤ M * S.weight s := fun s hs i => by
    induction hs using AddSubmonoid.closure_induction with
    | mem g hg =>
      exact ((Finset.le_sup (f := g) (mem_univ i)).trans
        (Finset.le_sup (f := fun g : ι → ℕ => univ.sup g) (mem_coe.1 hg))).trans
        (Nat.le_mul_of_pos_right M (S.weight_pos g hg))
    | zero => simp
    | add x y _ _ hx hy => simpa [map_add, mul_add] using Nat.add_le_add hx hy
  set 𝒮 := S.gens.powerset.filter S.IsStandard with h𝒮
  refine ⟨𝒮.card * (M + 1) ^ S.dim, fun W => ?_⟩
  let B : Finset (ι → ℕ) := Fintype.piFinset fun _ => range (M * W + 1)
  refine ⟨(B.filter fun s => S.weight s ≤ W).subtype (· ∈ S.L), ?_, fun s hs => ?_⟩
  · rw [card_subtype, mul_assoc, ← mul_pow]
    let f : Finset (ι → ℕ) → Finset (ι → ℕ) := fun F =>
      B.filter fun s => s ∈ AddSubmonoid.closure (F : Set (ι → ℕ))
    refine (card_le_card (t := 𝒮.biUnion f) fun s hs => ?_).trans (card_biUnion_le.trans
      (sum_le_card_nsmul _ _ _ fun F hF => ?_))
    · obtain ⟨hB, hL⟩ := mem_filter.1 hs
      obtain ⟨F, hF, hsF⟩ := exists_isStandard_mem hL
      exact mem_biUnion.2 ⟨F, mem_filter.2 ⟨mem_powerset.2 hF.1, hF⟩,
        mem_filter.2 ⟨(mem_filter.1 hB).1, hsF⟩⟩
    · refine (card_le_pow_rank (F := F) (W := M * W) fun s hs => ?_).trans ?_
      · obtain ⟨hB, hsF⟩ := mem_filter.1 hs
        exact ⟨hsF, fun i => Nat.lt_succ_iff.1 (mem_range.1 (Fintype.mem_piFinset.1 hB i))⟩
      · exact (Nat.pow_le_pow_left (by nlinarith) _).trans
          (Nat.pow_le_pow_right (Nat.mul_pos M.succ_pos W.succ_pos) (mem_filter.1 hF).2.rank_le)
  · refine mem_subtype.2 (mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 ?_, hs⟩)
    exact Nat.lt_succ_of_le ((hM _ (S.subset_closure s.2) i).trans (Nat.mul_le_mul_left _ hs))

end Canon.StandardFaces.Shape
