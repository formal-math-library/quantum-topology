/-
The value of a chord set with numbered end points.
-/
import Canon.Lemmas.StrandChord.Substitution.Glue
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# The value of a chord set with numbered end points

When the `2 n` end points of a chord set are numbered and so are its `n` chords, the value of the
chord set under the substitution is a product of `n` cablings of the element on `2 n` short
strands, glued with all short strands turned (`StrandChord.substRaw_numbered`).  A term of such a
product is the sum over the ways of sharing the degree among the factors
(`GradedCompletion.component_ofFn_prod`).
-/

noncomputable section

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

/-- A term of a product of series: the sum over the ways of sharing the degree. -/
theorem component_ofFn_prod {n : ℕ} (x : Fin n → GradedCompletion 𝒜) (N : ℕ) :
    component 𝒜 N (List.ofFn x).prod =
      ∑ d ∈ Finset.Nat.antidiagonalTuple n N,
        (List.ofFn fun i => component 𝒜 (d i) (x i)).prod := by
  induction n generalizing N with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, component_one]
    rcases N with _ | N
    · simp
    · simp [Finset.Nat.antidiagonalTuple_zero_succ]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, component_mul]
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => Fin.cons p.1.1 p.2)
      (fun d _ => (⟨(d 0, N - d 0), Fin.tail d⟩ : (_ : ℕ × ℕ) × (Fin n → ℕ))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨i, j⟩, t⟩ h
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.Nat.mem_antidiagonalTuple] at h
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, h.2, h.1]
    · intro d hd
      rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hd
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.Nat.mem_antidiagonalTuple, Fin.tail]
      omega
    · rintro ⟨⟨i, j⟩, t⟩ h
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
      simp only [Fin.cons_zero, Fin.tail_cons, show N - i = j by omega]
    · intro d _
      exact Fin.cons_self_tail d
    · rintro ⟨⟨i, j⟩, t⟩ _
      rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ]

end GradedCompletion

namespace StrandChord

open CompletedChordAlgebra

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
  {a : CompletedChordAlgebra R (Fin 2)}

/-- **The value of a chord set with numbered end points.** -/
theorem substRaw_numbered (h : IsChordValue a) {n : ℕ} (e : Fin n → Fin 2 → Fin (2 * n))
    (he : Function.Bijective fun x : Fin n × Fin 2 => e x.1 x.2) {pos : Fin (2 * n) → ι × ℕ}
    (hpos : Function.Injective pos) :
    substRaw a (Finset.univ.image fun i => s(pos (e i 0), pos (e i 1))) =
      glue R pos (fun _ => true)
        (List.ofFn fun i => pull R (pairOn (e i 0) (e i 1)) a).prod := by
  set chord : Fin n → Sym2 (Fin (2 * n) × ℕ) := fun i => s((e i 0, 0), (e i 1, 0)) with hchord
  set S := Finset.univ.image chord with hSdef
  have hmemc : ∀ {i : Fin n} {z : Fin (2 * n) × ℕ}, z ∈ chord i ↔ ∃ j, z = (e i j, 0) := by
    intro i z
    rw [hchord, Sym2.mem_iff, Fin.exists_fin_two]
  have hinj : ∀ {i i' : Fin n} {j j' : Fin 2}, e i j = e i' j' → i = i' ∧ j = j' := fun h' =>
    Prod.mk.inj (he.1 (a₁ := (_, _)) (a₂ := (_, _)) h')
  have hchord_inj : Function.Injective chord := fun i i' hii => by
    obtain ⟨j, hj⟩ := hmemc.mp (hii ▸ hmemc.mpr ⟨0, rfl⟩ : (e i 0, 0) ∈ chord i')
    exact (hinj (Prod.mk.inj hj).1).1
  have hdisj : ∀ {i i'}, i ≠ i' → Disjoint (chord i).toFinset (chord i').toFinset :=
    fun {i i'} hne => Finset.disjoint_left.mpr fun z hz hz' => by
      obtain ⟨j, rfl⟩ := hmemc.mp (Sym2.mem_toFinset.mp hz)
      obtain ⟨j', hj⟩ := hmemc.mp (Sym2.mem_toFinset.mp hz')
      exact hne (hinj (Prod.mk.inj hj).1).1
  have hS : Raw.IsValid S := by
    refine ⟨fun c hc => ?_, fun c hc c' hc' hne => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
      exact fun hd => absurd (hinj (Prod.mk.inj (Sym2.mk_isDiag_iff.mp hd)).1).2 (by decide)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hc'
      exact hdisj fun h' => hne (h' ▸ rfl)
  have hmem : ∀ p : Fin (2 * n), (p, 0) ∈ Raw.points S := fun p => by
    obtain ⟨⟨i, j⟩, rfl⟩ := he.2 p
    exact Raw.mem_points.mpr
      ⟨chord i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hmemc.mpr ⟨j, rfl⟩⟩
  have hzero : ∀ z ∈ Raw.points S, z.2 = 0 := fun z hz => by
    obtain ⟨c, hc, hzc⟩ := Raw.mem_points.mp hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j, rfl⟩ := hmemc.mp hzc
    rfl
  let E : Fin (2 * n) → ↥(Raw.points S) := fun p => ⟨(p, 0), hmem p⟩
  have hf : ∀ (w : ↥(Raw.points S)) (p : Fin (2 * n)),
      (fun z : ↥(Raw.points S) => some z.1.1) w = some p ↔ E p = w := fun w p => by
    constructor
    · intro hp
      exact Subtype.ext (Prod.ext (Option.some.inj hp).symm (hzero _ w.2).symm)
    · rintro rfl
      rfl
  have hφ : Set.InjOn (fun z : Fin (2 * n) × ℕ => pos z.1) (Raw.points S : Set (Fin (2 * n) × ℕ)) :=
    fun u hu v hv huv => Prod.ext (hpos huv) ((hzero u hu).trans (hzero v hv).symm)
  have hp : Function.Injective fun z : ↥(Raw.points S) => pos z.1.1 :=
    fun u v huv => Subtype.ext (hφ u.2 v.2 huv)
  have hprod : substProd a (Raw.points S) S =
      pull R (fun z : ↥(Raw.points S) => some z.1.1)
        (List.ofFn fun i => pull R (pairOn (e i 0) (e i 1)) a).prod := by
    have hplace : ∀ i, pull R (fun z : ↥(Raw.points S) => some z.1.1)
        (pull R (pairOn (e i 0) (e i 1)) a) = place a (Raw.points S) (chord i) := fun i => by
      rw [pull_pull, hchord, place_mk h]
      refine congrArg (fun g => pull R g a) (funext fun z => ?_)
      simp [pairOn, Prod.ext_iff, hzero _ z.2]
    rw [map_list_prod, List.map_ofFn]
    have hperm : (List.ofFn chord).Perm S.toList :=
      (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hchord_inj) (Finset.nodup_toList _)).mpr
        fun c => by simp [hSdef, List.mem_ofFn, eq_comm]
    unfold substProd
    rw [← (hperm.map (place a (Raw.points S))).prod_eq' ?_, List.map_ofFn]
    · exact congrArg (fun l => (List.ofFn l).prod) (funext fun i => (hplace i).symm)
    · rw [List.pairwise_map, List.pairwise_ofFn]
      exact fun i i' hii => commute_place _ (hdisj (ne_of_lt hii))
  have hcard : (Raw.points S).card = 2 * n := by
    rw [← Fintype.card_coe, Fintype.card_congr (Equiv.ofBijective E
      ⟨fun p q hpq => (Prod.mk.inj (congrArg Subtype.val hpq)).1,
        fun w => ⟨w.1.1, ((hf w w.1.1).mp rfl)⟩⟩).symm, Fintype.card_fin]
  have himg : (Finset.univ.image fun i => s(pos (e i 0), pos (e i 1))) =
      S.image (Sym2.map fun z => pos z.1) := by
    rw [hSdef, Finset.image_image]
    rfl
  rw [himg, substRaw_image_eq_glue h hS hφ]
  have hturn := glue_turn_substProd h (Raw.points S) (fun _ => true) hS Finset.Subset.rfl
  rw [Finset.filter_true_of_mem (fun _ _ => rfl), hcard, pow_mul, neg_one_sq, one_pow,
    one_smul] at hturn
  conv_lhs => rw [← hturn]
  rw [← glue_eq_glue_turn hp, hprod, glue_pull_of_injective hf hp]

end StrandChord
