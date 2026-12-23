import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.TriangleLink
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing
import Canon.Other.Proofs.Manifold.EulerCharacteristic
import Mathlib.Analysis.Convex.Contractible

/-!
# The Euler characteristic of a combinatorial 4-manifold

The open stars of the vertices of a finite complex cover its realisation, and those of some
vertices meet in a contractible set when the vertices span a face and else in none. So the Euler
characteristic is the alternating count of the faces; for a combinatorial 4-manifold these are
the simplices of dimension at most four.

## Main results

* `Canon.eulerCharacteristic_geometricRealization`
* `Canon.OrientedCombinatorialFourManifold.eulerCharacteristic_eq`
-/

noncomputable section

open scoped Classical

namespace Canon

open Set PLSmoothing

variable {V : Type} [Fintype V] {K : AbstractSimplicialComplex V}

/-- Where given vertices, and one of some others, have positive weight. -/
private def starUnion (K : AbstractSimplicialComplex V) (S T : Finset V) : Set (V → ℝ) :=
  {x ∈ geometricRealization K | (∀ v ∈ T, 0 < x v) ∧ ∃ v ∈ S, 0 < x v}

/-- The alternating count of the faces over given vertices with some of some others. -/
private def starCount (K : AbstractSimplicialComplex V) (S T : Finset V) : ℤ :=
  ∑ A ∈ S.powerset, if A.Nonempty ∧ A ∪ T ∈ K.faces then (-1) ^ (A.card + 1) else 0

/-- Where given vertices have positive weight there is a contractible set or none. -/
private theorem hasEulerChar_star {T : Finset V} (hT : T.Nonempty) :
    HasEulerChar {x ∈ geometricRealization K | ∀ v ∈ T, 0 < x v}
      (if T ∈ K.faces then 1 else 0) := by
  split_ifs with hTK
  · have hpos : (0 : ℝ) < T.card := Nat.cast_pos.2 hT.card_pos
    set c : V → ℝ := fun v => if v ∈ T then (T.card : ℝ)⁻¹ else 0 with hc
    have hc0 : ∀ v, 0 ≤ c v := fun v => by
      simp only [hc]
      split_ifs
      exacts [(inv_pos.2 hpos).le, le_rfl]
    have hc1 : ∑ v, c v = 1 := by
      simp [hc, Finset.sum_ite_mem, mul_inv_cancel₀ hpos.ne']
    have hcT : c ∈ {x ∈ geometricRealization K | ∀ v ∈ T, 0 < x v} :=
      ⟨mem_geometricRealization hTK hc0 hc1 fun v hv => by simp [hc, hv],
        fun v hv => by simp [hc, hv, hT.card_pos]⟩
    have hstar : StarConvex ℝ c {x ∈ geometricRealization K | ∀ v ∈ T, 0 < x v} := by
      rintro y ⟨hy, hyT⟩ p q hp hq hpq
      refine ⟨mem_geometricRealization (positiveSupport_mem_faces hy)
        (fun v => add_nonneg (mul_nonneg hp (hc0 v)) (mul_nonneg hq (nonneg_of_mem hy v))) ?_
        fun v hv => ?_, fun v hv => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hc1, sum_eq_one_of_mem hy]
        linarith
      · have hvT : v ∉ T := fun h => hv (mem_positiveSupport.2 (hyT v h))
        simp [hc, hvT, eq_zero_of_notMem_positiveSupport hy hv]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases hp.eq_or_lt with rfl | hp'
        · rw [zero_add] at hpq
          subst hpq
          simpa using hyT v hv
        · exact add_pos_of_pos_of_nonneg (mul_pos hp' (hcT.2 v hv))
            (mul_nonneg hq (nonneg_of_mem hy v))
    have := hstar.contractibleSpace ⟨c, hcT⟩
    exact hasEulerChar_of_contractible
  · have : IsEmpty {x ∈ geometricRealization K | ∀ v ∈ T, 0 < x v} := by
      refine ⟨fun x => hTK ((K.isRelLowerSet_faces (positiveSupport_mem_faces x.2.1)).2
        (fun v hv => mem_positiveSupport.2 (x.2.2 v hv)) hT)⟩
    exact hasEulerChar_of_isEmpty

/-- The stars of some vertices, seen where given others have positive weight, have the alternating
count as Euler characteristic. -/
private theorem hasEulerChar_starUnion (S : Finset V) :
    ∀ T, HasEulerChar (starUnion K S T) (starCount K S T) := by
  induction S using Finset.induction with
  | empty =>
    intro T
    have : IsEmpty (starUnion K ∅ T) := ⟨fun x => by simpa using x.2.2.2⟩
    simpa [starCount] using hasEulerChar_of_isEmpty (X := starUnion K ∅ T)
  | insert a S ha ih =>
    intro T
    set A := starUnion K (insert a S) T
    let U : Set A := {x | ∃ v ∈ S, 0 < x.1 v}
    let W : Set A := {x | 0 < x.1 a}
    have hU : IsOpen U := by
      have : U = ⋃ v ∈ S, {x : A | 0 < x.1 v} := by ext x; simp [U]
      rw [this]
      exact isOpen_biUnion fun v _ =>
        isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
    have hW : IsOpen W :=
      isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)
    have hcov : U ∪ W = univ := eq_univ_of_forall fun x => by
      obtain ⟨v, hv, hpos⟩ := x.2.2.2
      rcases Finset.mem_insert.1 hv with rfl | hv
      exacts [Or.inr hpos, Or.inl ⟨v, hv, hpos⟩]
    have hu : HasEulerChar U (starCount K S T) := by
      have hsub : starUnion K S T ⊆ A := fun x ⟨hx, hT, v, hv, hp⟩ =>
        ⟨hx, hT, v, Finset.mem_insert_of_mem hv, hp⟩
      refine ((ih T).of_homeomorph (subsetHomeomorph hsub)).of_homeomorph (Homeomorph.setCongr ?_)
      ext x
      exact ⟨fun h => h.2.2, fun h => ⟨x.2.1, x.2.2.1, h⟩⟩
    have hw : HasEulerChar W (if insert a T ∈ K.faces then 1 else 0) := by
      have hsub : {x ∈ geometricRealization K | ∀ v ∈ insert a T, 0 < x v} ⊆ A := fun x hx =>
        ⟨hx.1, fun v hv => hx.2 v (Finset.mem_insert_of_mem hv), a, Finset.mem_insert_self _ _,
          hx.2 a (Finset.mem_insert_self _ _)⟩
      refine ((hasEulerChar_star (Finset.insert_nonempty a T)).of_homeomorph
        (subsetHomeomorph hsub)).of_homeomorph (Homeomorph.setCongr ?_)
      ext x
      exact ⟨fun h => h.2 a (Finset.mem_insert_self _ _), fun h => ⟨x.2.1, fun v hv =>
        (Finset.mem_insert.1 hv).elim (fun e => e ▸ h) (x.2.2.1 v)⟩⟩
    have hi : HasEulerChar ↥(U ∩ W) (starCount K S (insert a T)) := by
      have hsub : starUnion K S (insert a T) ⊆ A := fun x ⟨hx, hT, v, hv, hp⟩ =>
        ⟨hx, fun u hu => hT u (Finset.mem_insert_of_mem hu), v, Finset.mem_insert_of_mem hv, hp⟩
      refine ((ih _).of_homeomorph (subsetHomeomorph hsub)).of_homeomorph (Homeomorph.setCongr ?_)
      ext x
      exact ⟨fun h => ⟨h.2.2, h.2.1 a (Finset.mem_insert_self _ _)⟩, fun h => ⟨x.2.1,
        fun v hv => (Finset.mem_insert.1 hv).elim (fun e => e ▸ h.2) (x.2.2.1 v), h.1⟩⟩
    convert hu.of_cover hU hW hcov hw hi using 1
    simp only [starCount, Finset.sum_powerset_insert ha]
    have hterm : ∀ B ∈ S.powerset,
        (if (insert a B).Nonempty ∧ insert a B ∪ T ∈ K.faces then
          (-1 : ℤ) ^ ((insert a B).card + 1) else 0) =
        (if B = ∅ then (if insert a T ∈ K.faces then 1 else 0) else 0) -
          if B.Nonempty ∧ B ∪ insert a T ∈ K.faces then (-1) ^ (B.card + 1) else 0 := by
      intro B hB
      have haB : a ∉ B := fun h => ha (Finset.mem_powerset.1 hB h)
      rcases B.eq_empty_or_nonempty with rfl | hne
      · simp
      · rw [Finset.card_insert_of_notMem haB, Finset.insert_union, ← Finset.union_insert,
          if_neg hne.ne_empty, zero_sub]
        simp [hne, pow_succ]
        split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
    ring

/-- The Euler characteristic of a finite complex is the alternating count of its faces. -/
theorem eulerCharacteristic_geometricRealization (K : AbstractSimplicialComplex V) :
    eulerCharacteristic (geometricRealization K) =
      ∑ s ∈ Finset.univ.filter (· ∈ K.faces), (-1 : ℤ) ^ (s.card + 1) := by
  have hall : starUnion K Finset.univ ∅ = geometricRealization K := by
    refine Set.ext fun x => ⟨fun h => h.1, fun hx => ⟨hx, by simp, ?_⟩⟩
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (positiveSupport_mem_faces hx)).1
    exact ⟨v, Finset.mem_univ v, mem_positiveSupport.1 hv⟩
  have h := (hasEulerChar_starUnion (K := K) Finset.univ ∅).of_homeomorph (Homeomorph.setCongr hall)
  rw [h.eulerCharacteristic_eq, starCount, Finset.powerset_univ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.union_empty]
  exact if_congr ⟨And.right, fun h => ⟨(K.isRelLowerSet_faces h).1, h⟩⟩ rfl rfl

namespace OrientedCombinatorialFourManifold

variable {V : Type} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)

/-- The simplices of a dimension are the faces with one vertex more. -/
theorem card_simplex_eq (n : ℕ) :
    Fintype.card (W.Simplex n) =
      ((Finset.univ.filter (· ∈ W.faces)).filter fun s => s.card = n + 1).card := by
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun t _ => t.vertices) (fun t _ => ?_)
    (fun t _ t' _ h => OrderedSimplicialComplex.Simplex.eq_of_vertices_eq h) fun s hs => ?_
  · rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, t.2.2⟩, t.card_vertices⟩
  · rw [Finset.mem_filter, Finset.mem_filter] at hs
    obtain ⟨t, ht⟩ := OrderedSimplicialComplex.exists_simplex hs.1.2 hs.2
    exact ⟨t, Finset.mem_univ _, ht⟩

/-- The Euler characteristic is the alternating count of the simplices. -/
theorem eulerCharacteristic_eq :
    eulerCharacteristic (geometricRealization W.toAbstractSimplicialComplex) =
      (Fintype.card (W.Simplex 0) : ℤ) - Fintype.card (W.Simplex 1) + Fintype.card (W.Simplex 2) -
        Fintype.card (W.Simplex 3) + Fintype.card (W.Simplex 4) := by
  rw [eulerCharacteristic_geometricRealization,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 5) (g := Finset.card) fun s hs => by
      have hs' := (Finset.mem_filter.1 hs).2
      exact Finset.mem_Icc.2 ⟨(W.isRelLowerSet_faces hs').1.card_pos, W.card_le_five hs'⟩]
  have hk : ∀ n, ∑ s ∈ (Finset.univ.filter (· ∈ W.faces)).filter (fun s => s.card = n + 1),
      (-1 : ℤ) ^ (s.card + 1) = (-1) ^ n * (Fintype.card (W.Simplex n) : ℤ) := fun n => by
    rw [W.card_simplex_eq n, Finset.sum_congr rfl (fun s hs => by
      rw [(Finset.mem_filter.1 hs).2]), Finset.sum_const, nsmul_eq_mul]
    simp [pow_succ, mul_comm]
  rw [show Finset.Icc 1 5 = ({0 + 1, 1 + 1, 2 + 1, 3 + 1, 4 + 1} : Finset ℕ) from by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    add_left_inj, zero_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, hk]
  ring

end OrientedCombinatorialFourManifold

end Canon

end
