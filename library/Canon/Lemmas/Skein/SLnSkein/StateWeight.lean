/-
The weight of the states of a web and the automorphisms that it gives.
-/
import Canon.Lemmas.Skein.SLnSkein.StackRelators
import Canon.Lemmas.Skein.SLnSkein.VertexCount
import Canon.Lemmas.SLnSkein.Deformation
import Canon.Lemmas.SLnSkein.InteriorStates
import Canon.Lemmas.SLnSkein.WebCurve
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The weight of the states of a web

For `η : Fin n → Rˣ` the weight of a web is the product of `η k` over its ends, `k` the state of
the end.  It is an invariant of isotopy and is multiplicative in stacks.  If the product of all
`η k` is `1` and `η k * η (rev k) = 1` then it is the same for all webs of a relator, so
multiplying each web by its weight is an automorphism of the stated skein algebra: the marking
automorphism of the whole boundary.

## Main results

* `Skein.StatedSLnSkein.exists_markingAut`: the automorphism.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.FramedWeb

open WebPicture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {R : Type*} [CommRing R]

/-- A web has finitely many end points with each state. -/
theorem finite_states (W : FramedWeb I S n) (k : Fin n) : (W.states k).Finite := by
  obtain ⟨nC, nE, c, e, s, -, -, -, hs⟩ := W.exists_param
  refine (Set.finite_range fun x => (endFrame e x).proj).subset ?_
  rw [hs]
  rintro p ⟨-, x, hx, -⟩
  exact ⟨x, hx⟩

/-- One isotopy step keeps the number of end points with each state. -/
theorem Deformation.ncard_states_eq [T2Space S] (hn : 2 ≤ n) (hb : _root_.IsClosed (I.boundary S))
    {W W' : FramedWeb I S n} (h : W.Deformation W') (k : Fin n) :
    (W.states k).ncard = (W'.states k).ncard := by
  obtain ⟨nC, nE, c, e, s, -, he, hw, -, -, hs, -, -, hs'⟩ := h
  have key : ∀ u ∈ Icc (0 : ℝ) 1, (webStates (e u) s k).ncard =
      {x : Fin nE × Bool | (endFrame (e 0) x).proj.1 ∈ I.boundary S ∧ s x.1 x.2 = k}.ncard := by
    intro u hu
    have hx := fun x => boundary_iff_of_family hn (fun j => (he j).1) hw hb x hu
    refine (congrArg ncard ?_).trans (InjOn.ncard_image (f := fun x => (endFrame (e u) x).proj) ?_)
    · ext p
      constructor
      · rintro ⟨hp, x, rfl, hk⟩
        exact ⟨x, ⟨(hx x).2 hp, hk⟩, rfl⟩
      · rintro ⟨x, ⟨hp, hk⟩, rfl⟩
        exact ⟨(hx x).1 hp, x, rfl, hk⟩
    · exact fun x hx' y hy hxy => (hw u hu).eq_of_boundary ((hx y).1 hy.1) hxy
  rw [hs, hs', key 0 ⟨le_rfl, zero_le_one⟩, key 1 ⟨zero_le_one, le_rfl⟩]

/-- Isotopic webs have equally many end points with each state. -/
theorem Isotopic.ncard_states_eq [T2Space S] (hn : 2 ≤ n) (hb : _root_.IsClosed (I.boundary S))
    {W W' : FramedWeb I S n} (h : W.Isotopic W') (k : Fin n) :
    (W.states k).ncard = (W'.states k).ncard := by
  induction h with
  | rel _ _ h => exact h.ncard_states_eq hn hb k
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The weight of the states of a web. -/
def stateWeight (η : Fin n → Rˣ) (W : FramedWeb I S n) : Rˣ :=
  ∏ k, η k ^ (W.states k).ncard

/-- Isotopic webs have the same weight. -/
theorem Isotopic.stateWeight_eq [T2Space S] (hn : 2 ≤ n) (hb : _root_.IsClosed (I.boundary S))
    (η : Fin n → Rˣ) {W W' : FramedWeb I S n} (h : W.Isotopic W') :
    stateWeight η W = stateWeight η W' :=
  Finset.prod_congr rfl fun k _ => by rw [h.ncard_states_eq hn hb k]

/-- The weight of a stack is the product of the weights. -/
theorem IsStack.stateWeight_eq [T2Space S] (hn : 2 ≤ n) (hb : _root_.IsClosed (I.boundary S))
    (η : Fin n → Rˣ) {W₁ W₂ W : FramedWeb I S n} (h : IsStack W₁ W₂ W) :
    stateWeight η W = stateWeight η W₁ * stateWeight η W₂ := by
  obtain ⟨U₁, U₂, h₁, h₂, hpos, hneg, -, -, hs⟩ := h
  rw [h₁.stateWeight_eq hn hb η, h₂.stateWeight_eq hn hb η]
  simp only [stateWeight, ← Finset.prod_mul_distrib, ← pow_add]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hs k, ncard_union_eq (Set.disjoint_left.2 fun z hz₁ hz₂ => lt_asymm
    (hpos z (U₁.states_subset_carrier k hz₁)) (hneg z (U₂.states_subset_carrier k hz₂)))
    (U₁.finite_states k) (U₂.finite_states k)]

variable {o : Manifold.Orientation I S}

/-- The end points of a picture with given states at the wall, counted with weights. -/
theorem prod_pow_ncard_wallStates {m : ℕ} (η : Fin n → Rˣ) (s : Fin m → Fin n) :
    ∏ k, η k ^ (wallStates s k ∩ standardHalfBall).ncard = ∏ i, η (s i) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ s fun i => η (s i)]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hinj : Function.Injective fun i => wallPoint (strandPos m i) := fun i j h => by
    have h' := congrArg Prod.snd h
    have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos i
    simp only [wallPoint, strandPos, div_left_inj' hm.ne'] at h'
    exact Fin.ext (by exact_mod_cast (by linarith : (i : ℝ) = (j : ℝ)))
  have hset : wallStates s k ∩ standardHalfBall =
      (fun i => wallPoint (strandPos m i)) '' {i | s i = k} := by
    ext p
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, -⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos i
      have h1 : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
      have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have hb : |strandPos m i| ≤ 3 := by
        rw [strandPos, abs_le, le_div_iff₀ hm, div_le_iff₀ hm]
        constructor <;> linarith
      refine ⟨⟨i, hi, rfl⟩, fun l => ?_, abs_le.1 hb⟩
      show |(halfPoint 0 (strandPos m i)).1 l| ≤ 3
      rw [coe_halfPoint le_rfl]
      fin_cases l
      · simp
      · simpa using hb
  rw [hset, ncard_image_of_injective _ hinj, ncard_eq_toFinset_card']
  rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.prod_const]
  congr 2
  ext i
  simp

/-- In a move at a wall two webs have the same weight if their pictures have. -/
theorem IsWallMove.stateWeight_eq (η : Fin n → Rˣ) {ι : Type*} {W : ι → FramedWeb I S n}
    {A : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : ι → Set (EuclideanHalfSpace 2 × ℝ)} {T : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (h : IsWallMove o W A V T) (i j : ι)
    (hij : ∏ k, η k ^ (T i k ∩ standardHalfBall).ncard =
      ∏ k, η k ^ (T j k ∩ standardHalfBall).ncard) :
    stateWeight η (W i) = stateWeight η (W j) := by
  obtain ⟨ψ, f, ⟨-, -, hψ, -⟩, ⟨-, hf⟩, hp, ha, -⟩ := h
  have hinj : InjOn (Prod.map ψ f) standardHalfBall := fun x hx y hy hxy =>
    Prod.ext (hψ hx.1 hy.1 (congrArg Prod.fst hxy))
      ((strictMono_of_deriv_pos hf).injective (congrArg Prod.snd hxy))
  have key : ∀ l, stateWeight η (W l) =
      (∏ k, η k ^ (T l k ∩ standardHalfBall).ncard) *
        ∏ k, η k ^ ((W l).states k \ Prod.map ψ f '' standardHalfBall).ncard := fun l => by
    rw [stateWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← pow_add, ← ncard_inter_add_ncard_sdiff_eq_ncard ((W l).states k)
      (Prod.map ψ f '' standardHalfBall) ((W l).finite_states k), (hp l).2.2 k,
      (hinj.mono inter_subset_right).ncard_image]
  rw [key i, key j, hij]
  simp only [(ha i j).2.2]

end Skein.FramedWeb

namespace Skein

open WebPicture FramedWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {n : ℕ} {o : Manifold.Orientation I S} {R : Type*} [CommRing R]

/-- All webs of a relator have the same weight. -/
theorem FramedWeb.stateWeight_eq_of_mem_support (η : Fin n → Rˣ) (h1 : ∏ k, η k = 1)
    (hη : ∀ k, η k * η (Fin.rev k) = 1) (v : Rˣ) {c : FramedWeb I S n →₀ R}
    (hc : c ∈ interiorRelators n o (v ^ 2) ∪ wallRelators n o v) :
    ∃ a : Rˣ, ∀ W ∈ c.support, stateWeight η W = a := by
  classical
  have mem : ∀ {U W : FramedWeb I S n} {r : R}, W ∈ (Finsupp.single U r).support → W = U :=
    fun h => Finset.mem_singleton.1 (Finsupp.support_single_subset h)
  have sub : ∀ {x y : FramedWeb I S n →₀ R} {W : FramedWeb I S n}, W ∈ (x - y).support →
      W ∈ x.support ∨ W ∈ y.support := fun h => Finset.mem_union.1 (Finsupp.support_sub h)
  have zero : ∏ k, η k ^ ((∅ : Set (EuclideanHalfSpace 2 × ℝ)) ∩ standardHalfBall).ncard = 1 := by
    simp
  rcases hc with hc | (((⟨b, W₀, W, hW, rfl⟩ | ⟨b, i, j, W, hW, rfl⟩) | ⟨b, W₀, W, hW, rfl⟩) |
    ⟨b, i, j, W, hW, rfl⟩)
  · obtain ⟨W₀, h⟩ := interiorRelators_states_eq hc
    exact ⟨stateWeight η W₀, fun W hW => Finset.prod_congr rfl fun k _ => by rw [h W hW]⟩
  · refine ⟨stateWeight η W₀, fun U hU => ?_⟩
    rcases sub hU with h | h
    · rw [mem h]
    · obtain ⟨σ, -, hσ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
      rw [mem hσ]
      refine hW.stateWeight_eq η (some σ) none (.trans ?_ zero.symm)
      refine (prod_pow_ncard_wallStates η fun k => σ (Fin.rev k)).trans ?_
      exact (Equiv.prod_comp (Fin.revPerm.trans σ) η).trans h1
  · refine ⟨stateWeight η (W 0), fun U hU => ?_⟩
    rcases sub hU with h | h
    · rw [mem h]
    · rw [mem h]
      by_cases hij : i = Fin.rev j
      · refine hW.stateWeight_eq η 1 0 (zero.trans ?_)
        refine ((prod_pow_ncard_wallStates η ![i, j]).trans ?_).symm
        rw [Fin.prod_univ_two]
        show η i * η j = 1
        rw [hij, mul_comm]
        exact hη j
      · simp [hij] at h
  · refine ⟨stateWeight η W₀, fun U hU => ?_⟩
    rcases sub hU with h | h
    · rw [mem h]
    · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
      rw [mem hk]
      refine hW.stateWeight_eq η (some k) none (.trans ?_ zero.symm)
      refine (prod_pow_ncard_wallStates η ![k, Fin.rev k]).trans ?_
      rw [Fin.prod_univ_two]
      exact hη k
  · refine ⟨stateWeight η (W 0), fun U hU => ?_⟩
    rcases sub hU with h | h
    · rcases sub h with h | h
      · rw [mem h]
      · rw [mem h]
        exact hW.stateWeight_eq η 1 0 rfl
    · rw [mem h]
      refine hW.stateWeight_eq η 2 0 ((prod_pow_ncard_wallStates η ![j, i]).trans ?_)
      refine (Eq.trans ?_ (prod_pow_ncard_wallStates η ![i, j]).symm)
      simp [Fin.prod_univ_two, mul_comm]

/-- **The marking automorphism of the whole boundary**: for `η` with `∏ η k = 1` and
`η k * η (rev k) = 1`, multiplying every web by the weight of its states is an automorphism of the
stated skein algebra. -/
theorem StatedSLnSkein.exists_markingAut [T2Space S] (hn : 2 ≤ n) (v : Rˣ) (η : Fin n → Rˣ)
    (h1 : ∏ k, η k = 1) (hη : ∀ k, η k * η (Fin.rev k) = 1) :
    ∃ φ : StatedSLnSkein n o R v →ₐ[R] StatedSLnSkein n o R v,
      ∀ W, φ (mk o R v W) = ((∏ k, η k ^ (W.states k).ncard : Rˣ) : R) • mk o R v W := by
  classical
  have hb : _root_.IsClosed (I.boundary S) := I.isClosed_boundary (n := ∞) (by simp)
  let g : FreeAlgebra R (FramedWeb I S n) →ₐ[R] StatedSLnSkein n o R v :=
    FreeAlgebra.lift R fun W => (stateWeight η W : R) • mk o R v W
  have hg : ∀ W, g (FreeAlgebra.ι R W) = (stateWeight η W : R) • mk o R v W :=
    fun W => FreeAlgebra.lift_ι_apply _ _
  refine ⟨RingQuot.liftAlgHom R ⟨g, fun {x y} h => ?_⟩,
    fun W => (RingQuot.liftAlgHom_mkAlgHom_apply R g _ _).trans (hg W)⟩
  have hxy := RingQuot.mkAlgHom_rel (S := R) h
  rcases h with ⟨W, W', hW, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨W₁, W₂, W, hW, rfl, rfl⟩
  · rw [hg, hg, hW.stateWeight_eq hn hb η]
    exact congrArg _ hxy
  · obtain ⟨a, ha⟩ := FramedWeb.stateWeight_eq_of_mem_support η h1 hη v hc
    rw [map_zero] at hxy ⊢
    rw [Finsupp.linearCombination_apply, map_finsuppSum] at hxy ⊢
    calc (c.sum fun W r => g (r • FreeAlgebra.ι R W))
        = (a : R) • c.sum fun W r => RingQuot.mkAlgHom R (statedSLnSkeinRel n o R v)
            (r • FreeAlgebra.ι R W) := by
          rw [Finsupp.smul_sum]
          refine Finsupp.sum_congr fun W hW => ?_
          rw [map_smul, map_smul, hg, ha W hW, smul_comm]
          rfl
      _ = 0 := by rw [hxy, smul_zero]
  · have hw : stateWeight η (∅ : FramedWeb I S n) = 1 :=
      Finset.prod_eq_one fun k _ => by
        rw [show (∅ : FramedWeb I S n).states k = ∅ from rfl, ncard_empty, pow_zero]
    rw [hg, hw, map_one, Units.val_one, one_smul]
    exact hxy.trans (map_one _)
  · rw [map_mul, hg, hg, hg, hW.stateWeight_eq hn hb η, Units.val_mul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul]
    congr 1
    rw [map_mul] at hxy
    exact hxy

end Skein

end
