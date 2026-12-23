import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.GrassmannianModel.Elementary

/-!
# Strands in the Grassmannian model

The relations without bubbles hold in the model: biadjointness, cyclicity of dots and crossings,
and the nilHecke relations for divided differences.

## Main statements

* `zigzagLeft_rel`, `crossCyclicRight_rel`, `nilHecke_rel`, `braid_rel`
-/

noncomputable section

namespace Canon

namespace CategorifiedQuantumGroup

namespace GrassmannianModel

open Generator SignedIndex ResidueSums
open GradedTwoQuiver hiding degree source target

variable {N : ℕ} {K : Type*} [Field K] {x : Fin N → K} {k : Type*} [CommRing k] [Algebra k K]
  {S : Finset (Fin N)} {P : KLRParameters (CartanDatum.typeA 1) k}

lemma parameters_t (P : KLRParameters (CartanDatum.typeA 1) k) (i j : Fin 1) : P.t i j = 1 := by
  obtain rfl : i = j := Subsingleton.elim _ _
  exact P.t_self i

/-- A slice with nothing outside the window. -/
lemma sliceMap_window (l r : SignedSequence (Fin 1)) (g : Generator (Fin 1))
    {p m q c : List (Fin N)} (hp : p.length = l.length) (hm : m.length = g.source.length)
    (hc : p ++ m ++ q = c) :
    sliceMap x S ⟨l, g, r⟩ (Finsupp.single c 1) = place p q (genValue x (region S r q) g m) := by
  rw [← hc, sliceMap_single x l r g q hp hm, one_smul]

variable (hx : Function.Injective x)

include hx

lemma zigzagLeft_rel (s : SignedIndex (Fin 1)) {c : List (Fin N)} (h : IsState S [s] c) :
    act x S ((quiver sl2RootDatum).slice k [] (cup s) [s] *
        (quiver sl2RootDatum).slice k [s] (cap s.swap) []) (Finsupp.single c 1) =
      Finsupp.single c 1 := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h.length_eq
  rw [act_mul, act_slice, act_slice,
    sliceMap_window [] [s] (cup s) (p := []) (m := []) (q := [a]) (c := [a]) rfl rfl rfl]
  rcases s with i | i <;>
    simp only [genValue, region, step, swap_pos, swap_neg, map_sum, place_single,
      List.cons_append, List.nil_append]
  · have ha : a ∉ S := h.2
    refine (Finset.sum_eq_single a (fun b _ hba => ?_) (by simp)).trans ?_
    · rw [← Finsupp.smul_single_one, map_smul,
        sliceMap_window [pos i] [] (cap (neg i)) (p := [b]) (m := [b, a]) (q := [])
            (c := [b, b, a]) rfl rfl rfl]
      simp [genValue, hba]
    · rw [← Finsupp.smul_single_one, map_smul,
        sliceMap_window [pos i] [] (cap (neg i)) (p := [a]) (m := [a, a]) (q := [])
            (c := [a, a, a]) rfl rfl rfl]
      simp [genValue, region, place_single, Finset.erase_insert ha, edgeWeight_ne_zero hx ha]
  · have ha : a ∈ S := h.2
    refine (Finset.sum_eq_single a (fun b _ hba => ?_) (by simp [ha])).trans ?_
    · rw [sliceMap_window [neg i] [] (cap (pos i)) (p := [b]) (m := [b, a]) (q := [])
          (c := [b, b, a]) rfl rfl rfl]
      simp [genValue, hba]
    · rw [sliceMap_window [neg i] [] (cap (pos i)) (p := [a]) (m := [a, a]) (q := [])
          (c := [a, a, a]) rfl rfl rfl]
      simp [genValue, place_single]

lemma zigzagRight_rel (s : SignedIndex (Fin 1)) {c : List (Fin N)} (h : IsState S [s] c) :
    act x S ((quiver sl2RootDatum).slice k [s] (cup s.swap) [] *
        (quiver sl2RootDatum).slice k [] (cap s) [s]) (Finsupp.single c 1) =
      Finsupp.single c 1 := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h.length_eq
  rw [act_mul, act_slice, act_slice,
    sliceMap_window [s] [] (cup s.swap) (p := [a]) (m := []) (q := []) (c := [a]) rfl rfl rfl]
  rcases s with i | i <;>
    simp only [genValue, region, swap_pos, swap_neg, map_sum, place_single, List.cons_append,
        List.nil_append, List.append_nil]
  · have ha : a ∉ S := h.2
    refine (Finset.sum_eq_single a (fun b _ hba => ?_) (by simp [ha])).trans ?_
    · rw [sliceMap_window [] [pos i] (cap (pos i)) (p := []) (m := [a, b]) (q := [b])
          (c := [a, b, b]) rfl rfl rfl]
      simp [genValue, Ne.symm hba]
    · rw [sliceMap_window [] [pos i] (cap (pos i)) (p := []) (m := [a, a]) (q := [a])
          (c := [a, a, a]) rfl rfl rfl]
      simp [genValue, place_single]
  · have ha : a ∈ S := h.2
    refine (Finset.sum_eq_single a (fun b _ hba => ?_) (by simp [ha])).trans ?_
    · rw [← Finsupp.smul_single_one, map_smul,
        sliceMap_window [] [neg i] (cap (neg i)) (p := []) (m := [a, b]) (q := [b])
            (c := [a, b, b]) rfl rfl rfl]
      simp [genValue, Ne.symm hba]
    · rw [← Finsupp.smul_single_one, map_smul,
        sliceMap_window [] [neg i] (cap (neg i)) (p := []) (m := [a, a]) (q := [a])
            (c := [a, a, a]) rfl rfl rfl]
      simp [genValue, region, step, place_single, edgeWeight_ne_zero hx (S := S.erase a)]

omit hx in
lemma dotCyclicLeft_rel (i : Fin 1) {c : List (Fin N)} (h : IsState S [neg i] c) :
    act x S ((quiver sl2RootDatum).slice k [] (cup (neg i)) [neg i] *
        dotAt k sl2RootDatum [neg i] (pos i) [neg i] *
        (quiver sl2RootDatum).slice k [neg i] (cap (pos i)) []) (Finsupp.single c 1) =
      act x S (dotAt k sl2RootDatum [] (neg i) []) (Finsupp.single c 1) := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h.length_eq
  have ha : a ∈ S := h.2
  rw [dotAt, dotAt, act_mul, act_mul, act_slice, act_slice, act_slice, act_slice,
    sliceMap_window [] [neg i] (cup (neg i)) (p := []) (m := []) (q := [a]) (c := [a]) rfl rfl rfl,
    sliceMap_window [] [] (dot (neg i)) (p := []) (m := [a]) (q := []) (c := [a]) rfl rfl rfl]
  simp only [genValue, region, step, map_sum, place_single, List.cons_append, List.nil_append,
      List.append_nil]
  refine (Finset.sum_eq_single a (fun b _ hba => ?_) (by simp [ha])).trans ?_
  · rw [sliceMap_window [neg i] [neg i] (dot (pos i)) (p := [b]) (m := [b]) (q := [a])
        (c := [b, b, a]) rfl rfl rfl]
    simp only [genValue, place_single, List.cons_append, List.nil_append]
    rw [← Finsupp.smul_single_one, map_smul,
      sliceMap_window [neg i] [] (cap (pos i)) (p := [b]) (m := [b, a]) (q := [])
          (c := [b, b, a]) rfl rfl rfl]
    simp [genValue, hba]
  · rw [sliceMap_window [neg i] [neg i] (dot (pos i)) (p := [a]) (m := [a]) (q := [a])
        (c := [a, a, a]) rfl rfl rfl]
    simp only [genValue, place_single, List.cons_append, List.nil_append]
    rw [← Finsupp.smul_single_one, map_smul,
      sliceMap_window [neg i] [] (cap (pos i)) (p := [a]) (m := [a, a]) (q := [])
          (c := [a, a, a]) rfl rfl rfl]
    simp [genValue, place_single]

lemma dotCyclicRight_rel (i : Fin 1) {c : List (Fin N)} (h : IsState S [neg i] c) :
    act x S ((quiver sl2RootDatum).slice k [neg i] (cup (pos i)) [] *
        dotAt k sl2RootDatum [neg i] (pos i) [neg i] *
        (quiver sl2RootDatum).slice k [] (cap (neg i)) [neg i]) (Finsupp.single c 1) =
      act x S (dotAt k sl2RootDatum [] (neg i) []) (Finsupp.single c 1) := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h.length_eq
  have ha : a ∈ S := h.2
  rw [dotAt, dotAt, act_mul, act_mul, act_slice, act_slice, act_slice, act_slice,
    sliceMap_window [neg i] [] (cup (pos i)) (p := [a]) (m := []) (q := []) (c := [a]) rfl rfl rfl,
    sliceMap_window [] [] (dot (neg i)) (p := []) (m := [a]) (q := []) (c := [a]) rfl rfl rfl]
  simp only [genValue, region, map_sum, place_single, List.cons_append, List.nil_append,
      List.append_nil]
  refine (Finset.sum_eq_single a (fun b _ hba => ?_) (by simp [ha])).trans ?_
  · rw [← Finsupp.smul_single_one, map_smul,
      sliceMap_window [neg i] [neg i] (dot (pos i)) (p := [a]) (m := [b]) (q := [b])
          (c := [a, b, b]) rfl rfl rfl]
    simp only [genValue, place_single, List.cons_append, List.nil_append]
    rw [← Finsupp.smul_single_one, map_smul, map_smul,
      sliceMap_window [] [neg i] (cap (neg i)) (p := []) (m := [a, b]) (q := [b])
          (c := [a, b, b]) rfl rfl rfl]
    simp [genValue, Ne.symm hba]
  · rw [← Finsupp.smul_single_one, map_smul,
      sliceMap_window [neg i] [neg i] (dot (pos i)) (p := [a]) (m := [a]) (q := [a])
          (c := [a, a, a]) rfl rfl rfl]
    simp only [genValue, place_single, List.cons_append, List.nil_append]
    rw [← Finsupp.smul_single_one, map_smul, map_smul,
      sliceMap_window [] [neg i] (cap (neg i)) (p := []) (m := [a, a]) (q := [a])
          (c := [a, a, a]) rfl rfl rfl]
    simp [genValue, region, step, place_single, mul_left_comm _ (x a),
      edgeWeight_ne_zero hx (S := S.erase a)]

omit hx

lemma nilHecke_rel (i : Fin 1) (hx : Function.Injective x) {c : List (Fin N)}
    (h : IsState S [pos i, pos i] c) :
    act x S (dotAt k sl2RootDatum [] (pos i) [pos i] *
          (quiver sl2RootDatum).slice k [] (crossUp i i) [] -
        (quiver sl2RootDatum).slice k [] (crossUp i i) [] *
          dotAt k sl2RootDatum [pos i] (pos i) []) (Finsupp.single c 1) = Finsupp.single c 1 ∧
    act x S ((quiver sl2RootDatum).slice k [] (crossUp i i) [] *
          dotAt k sl2RootDatum [] (pos i) [pos i] -
        dotAt k sl2RootDatum [pos i] (pos i) [] *
          (quiver sl2RootDatum).slice k [] (crossUp i i) []) (Finsupp.single c 1) =
      Finsupp.single c 1 := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h.length_eq
  have hab : a ≠ b := fun e => h.2 (by simp [region, step, e])
  have hne : x a - x b ≠ 0 := sub_ne_zero.2 fun e => hab (hx e)
  have hL : ∀ u v : Fin N, sliceMap x S ⟨[], dot (pos i), [pos i]⟩ (Finsupp.single [u, v] 1) =
      Finsupp.single [u, v] (x u) := fun u v => by
    rw [sliceMap_window [] [pos i] (dot (pos i)) (p := []) (m := [u]) (q := [v])
        (c := [u, v]) rfl rfl rfl]
    simp [genValue, place_single]
  have hR : ∀ u v : Fin N, sliceMap x S ⟨[pos i], dot (pos i), []⟩ (Finsupp.single [u, v] 1) =
      Finsupp.single [u, v] (x v) := fun u v => by
    rw [sliceMap_window [pos i] [] (dot (pos i)) (p := [u]) (m := [v]) (q := [])
        (c := [u, v]) rfl rfl rfl]
    simp [genValue, place_single, List.cons_append, List.nil_append, List.append_nil]
  have hX : sliceMap x S ⟨[], crossUp i i, []⟩ (Finsupp.single [a, b] 1) =
      (x a - x b)⁻¹ • Finsupp.single [a, b] 1 + (x a - x b)⁻¹ • Finsupp.single [b, a] 1 := by
    rw [sliceMap_window [] [] (crossUp i i) (p := []) (m := [a, b]) (q := [])
        (c := [a, b]) rfl rfl rfl]
    simp [genValue, place_single]
  simp only [dotAt, act_sub, LinearMap.sub_apply, act_mul, act_slice, hL, hR, hX]
  simp only [← Finsupp.smul_single_one [a, b] (x _), map_smul, map_add, hX, hL, hR]
  simp only [Finsupp.smul_single, smul_eq_mul, smul_add, mul_one]
  constructor
  · rw [add_sub_add_comm, ← Finsupp.single_sub, ← Finsupp.single_sub,
      show x a * (x a - x b)⁻¹ - (x a - x b)⁻¹ * x b = 1 by field_simp,
      show x a * (x a - x b)⁻¹ - (x a - x b)⁻¹ * x a = 0 by ring, Finsupp.single_zero, add_zero]
  · rw [add_sub_add_comm, ← Finsupp.single_sub, ← Finsupp.single_sub,
      show (x a - x b)⁻¹ * x a - x b * (x a - x b)⁻¹ = 1 by field_simp,
      show (x a - x b)⁻¹ * x b - x b * (x a - x b)⁻¹ = 0 by ring, Finsupp.single_zero, add_zero]

lemma crossSquare_rel (i j : Fin 1) {c : List (Fin N)} (h : IsState S [pos i, pos j] c) :
    act x S ((quiver sl2RootDatum).slice k [] (crossUp i j) [] *
        (quiver sl2RootDatum).slice k [] (crossUp j i) []) (Finsupp.single c 1) = 0 := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h.length_eq
  rw [act_mul, act_slice, act_slice,
    sliceMap_window [] [] (crossUp i j) (p := []) (m := [a, b]) (q := []) (c := [a, b]) rfl rfl rfl]
  simp only [genValue, map_add, place_single, List.nil_append, List.append_nil]
  simp only [← Finsupp.smul_single_one _ ((x a - x b)⁻¹), map_smul]
  rw [sliceMap_window [] [] (crossUp j i) (p := []) (m := [a, b]) (q := [])
      (c := [a, b]) rfl rfl rfl,
    sliceMap_window [] [] (crossUp j i) (p := []) (m := [b, a]) (q := []) (c := [b, a]) rfl rfl rfl]
  simp only [genValue, map_add, place_single, List.nil_append, List.append_nil,
    Finsupp.smul_single, smul_eq_mul, smul_add]
  rw [add_comm (Finsupp.single [b, a] _) (Finsupp.single [a, b] _), add_add_add_comm,
    ← Finsupp.single_add, ← Finsupp.single_add, ← mul_add,
    show x b - x a = -(x a - x b) by ring, inv_neg, add_neg_cancel, mul_zero]
  simp

include hx

lemma braid_rel (i j l : Fin 1) {c : List (Fin N)}
    (h : IsState S [pos i, pos j, pos l] c) :
    act x S ((quiver sl2RootDatum).slice k [] (crossUp i j) [pos l] *
          (quiver sl2RootDatum).slice k [pos j] (crossUp i l) [] *
          (quiver sl2RootDatum).slice k [] (crossUp j l) [pos i]) (Finsupp.single c 1) =
      act x S ((quiver sl2RootDatum).slice k [pos i] (crossUp j l) [] *
          (quiver sl2RootDatum).slice k [] (crossUp i l) [pos j] *
          (quiver sl2RootDatum).slice k [pos l] (crossUp i j) []) (Finsupp.single c 1) := by
  obtain ⟨a, b, e, rfl⟩ := List.length_eq_three.1 h.length_eq
  obtain ⟨⟨⟨-, he⟩, hb⟩, ha⟩ := h
  simp only [region, step, CanStep, Finset.mem_insert, not_or] at ha hb he
  have hl : ∀ (u v w : Fin N) (i j l : Fin 1),
      sliceMap x S ⟨[], crossUp i j, [pos l]⟩ (Finsupp.single [u, v, w] 1) =
        (x u - x v)⁻¹ • Finsupp.single [u, v, w] 1 +
          (x u - x v)⁻¹ • Finsupp.single [v, u, w] 1 := fun u v w i j l => by
    rw [sliceMap_window [] [pos l] (crossUp i j) (p := []) (m := [u, v]) (q := [w])
        (c := [u, v, w]) rfl rfl rfl]
    simp [genValue, place_single]
  have hr : ∀ (u v w : Fin N) (i j l : Fin 1),
      sliceMap x S ⟨[pos l], crossUp i j, []⟩ (Finsupp.single [u, v, w] 1) =
        (x v - x w)⁻¹ • Finsupp.single [u, v, w] 1 +
          (x v - x w)⁻¹ • Finsupp.single [u, w, v] 1 := fun u v w i j l => by
    rw [sliceMap_window [pos l] [] (crossUp i j) (p := [u]) (m := [v, w]) (q := [])
        (c := [u, v, w]) rfl rfl rfl]
    simp [genValue, place_single, List.cons_append, List.nil_append, List.append_nil]
  simp only [act_mul, act_slice, hl, hr, map_add, map_smul]
  have h1 : x a - x b ≠ 0 := sub_ne_zero.2 fun t => ha.1 (hx t)
  have h2 : x a - x e ≠ 0 := sub_ne_zero.2 fun t => ha.2.1 (hx t)
  have h3 : x b - x e ≠ 0 := sub_ne_zero.2 fun t => hb.1 (hx t)
  have h4 : x b - x a ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
  have h5 : x e - x a ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
  have h6 : x e - x b ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
  match_scalars <;> field_simp <;> ring

lemma crossCyclicRight_rel (i j : Fin 1) {c : List (Fin N)}
    (h : IsState S [neg i, neg j] c) :
    act x S ((quiver sl2RootDatum).slice k [neg i, neg j] (cup (pos i)) [] *
          (quiver sl2RootDatum).slice k [neg i, neg j, pos i] (cup (pos j)) [neg i] *
          (quiver sl2RootDatum).slice k [neg i, neg j] (crossUp i j) [neg j, neg i] *
          (quiver sl2RootDatum).slice k [neg i] (cap (neg j)) [pos i, neg j, neg i] *
          (quiver sl2RootDatum).slice k [] (cap (neg i)) [neg j, neg i]) (Finsupp.single c 1) =
      act x S ((quiver sl2RootDatum).slice k [] (crossDown i j) []) (Finsupp.single c 1) := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h.length_eq
  obtain ⟨⟨-, hb⟩, ha⟩ := h
  simp only [region, step, CanStep, Finset.mem_erase] at ha hb
  obtain ⟨hab, ha⟩ := ha
  have hterm : ∀ u ∈ S, ∀ v ∈ S.erase u,
      sliceMap x S ⟨[], cap (neg i), [neg j, neg i]⟩
        (sliceMap x S ⟨[neg i], cap (neg j), [pos i, neg j, neg i]⟩
          (sliceMap x S ⟨[neg i, neg j], crossUp i j, [neg j, neg i]⟩
            (Finsupp.single [a, b, u, v, v, u] 1))) =
      ((x u - x v)⁻¹ * (edgeWeight x (S.erase b) b)⁻¹ *
          (edgeWeight x ((S.erase b).erase a) a)⁻¹) •
        ((if u = b ∧ v = a then Finsupp.single [v, u] 1 else 0) +
          if v = b ∧ u = a then Finsupp.single [v, u] 1 else 0) := by
    intro u hu v hv
    obtain ⟨hvu, hv⟩ := Finset.mem_erase.1 hv
    have huv : u ≠ v := Ne.symm hvu
    rw [sliceMap_window [neg i, neg j] [neg j, neg i] (crossUp i j) (p := [a, b]) (m := [u, v])
      (q := [v, u]) (c := [a, b, u, v, v, u]) rfl rfl rfl]
    simp only [genValue, map_add, place_single, ← Finsupp.smul_single_one _ ((x u - x v)⁻¹),
      map_smul, List.cons_append, List.nil_append]
    rw [sliceMap_window [neg i] [pos i, neg j, neg i] (cap (neg j)) (p := [a]) (m := [b, u])
        (q := [v, v, u]) (c := [a, b, u, v, v, u]) rfl rfl rfl,
      sliceMap_window [neg i] [pos i, neg j, neg i] (cap (neg j)) (p := [a]) (m := [b, v])
        (q := [u, v, u]) (c := [a, b, v, u, v, u]) rfl rfl rfl]
    simp only [genValue, region, step]
    have e₁ : insert v ((S.erase u).erase v) = S.erase u :=
      Finset.insert_erase (Finset.mem_erase.2 ⟨hvu, hv⟩)
    have e₂ : insert u ((S.erase u).erase v) = S.erase v := by
      rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.2 ⟨huv, hu⟩)]
    rw [e₁, e₂]
    by_cases hub : u = b
    · subst hub
      rw [if_pos rfl, if_neg (Ne.symm hvu)]
      simp only [place_single, ← Finsupp.smul_single_one _ ((edgeWeight x (S.erase u) u)⁻¹),
        map_smul, map_zero, smul_zero, add_zero, List.cons_append, List.nil_append]
      rw [sliceMap_window [] [neg j, neg i] (cap (neg i)) (p := []) (m := [a, v]) (q := [v, u])
        (c := [a, v, v, u]) rfl rfl rfl]
      simp only [genValue, region, step]
      by_cases hva : v = a
      · subst hva
        simp [place_single, hvu, huv, mul_assoc]
      · simp [hva, Ne.symm hva, hvu]
    · rw [if_neg (Ne.symm hub)]
      by_cases hvb : v = b
      · subst hvb
        rw [if_pos rfl]
        simp only [place_single, ← Finsupp.smul_single_one _ ((edgeWeight x (S.erase v) v)⁻¹),
          map_smul, map_zero, smul_zero, zero_add, List.cons_append, List.nil_append]
        rw [sliceMap_window [] [neg j, neg i] (cap (neg i)) (p := []) (m := [a, u]) (q := [v, u])
          (c := [a, u, v, u]) rfl rfl rfl]
        simp only [genValue, region, step]
        by_cases hua : u = a
        · subst hua
          simp [place_single, huv, mul_assoc, Finset.erase_right_comm (a := u) (b := v)]
        · simp [hua, Ne.symm hua, huv]
      · simp [hub, hvb, Ne.symm hvb]
  rw [act_mul, act_mul, act_mul, act_mul, act_slice, act_slice, act_slice, act_slice, act_slice,
    act_slice,
    sliceMap_window [neg i, neg j] [] (cup (pos i)) (p := [a, b]) (m := []) (q := [])
      (c := [a, b]) rfl rfl rfl,
    sliceMap_window [] [] (crossDown i j) (p := []) (m := [a, b]) (q := [])
      (c := [a, b]) rfl rfl rfl]
  simp only [genValue, region, map_sum, place_single, List.cons_append, List.nil_append,
    List.append_nil]
  have hcup : ∀ u ∈ S,
      sliceMap x S ⟨[neg i, neg j, pos i], cup (pos j), [neg i]⟩
          (Finsupp.single [a, b, u, u] (edgeWeight x (S.erase u) u)) =
        ∑ v ∈ S.erase u, (edgeWeight x (S.erase u) u * edgeWeight x ((S.erase u).erase v) v) •
          Finsupp.single [a, b, u, v, v, u] 1 := fun u _ => by
    rw [← Finsupp.smul_single_one, map_smul,
      sliceMap_window [neg i, neg j, pos i] [neg i] (cup (pos j)) (p := [a, b, u]) (m := [])
        (q := [u]) (c := [a, b, u, u]) rfl rfl rfl]
    simp [genValue, region, step, map_sum, place_single, Finset.smul_sum]
  refine (Finset.sum_congr rfl fun u hu => ?_).trans (b := ∑ u ∈ S, ∑ v ∈ S.erase u,
    (edgeWeight x (S.erase u) u * edgeWeight x ((S.erase u).erase v) v) •
      ((x u - x v)⁻¹ * (edgeWeight x (S.erase b) b)⁻¹ *
        (edgeWeight x ((S.erase b).erase a) a)⁻¹) •
        ((if u = b ∧ v = a then Finsupp.single [v, u] 1 else 0) +
          if v = b ∧ u = a then Finsupp.single [v, u] 1 else 0)) ?_
  · rw [hcup u hu]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun v hv => by rw [hterm u hu v hv]
  simp only [smul_add, Finset.sum_add_distrib, ite_and, smul_ite, smul_zero]
  rw [show Finsupp.single [a, b] (x b - x a)⁻¹ = (x b - x a)⁻¹ • Finsupp.single [a, b] (1 : K) by
    simp, show Finsupp.single [b, a] (x a - x b)⁻¹ = (x a - x b)⁻¹ • Finsupp.single [b, a] (1 : K) by
    simp]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_erase,
    if_pos (And.intro hab ha), if_pos hb]
  rw [Finset.sum_eq_single a (fun u _ hu => by simp [hu]) (fun h => absurd ha h),
    if_pos (And.intro (Ne.symm hab) hb), if_pos rfl, smul_smul, smul_smul]
  set R := (S.erase b).erase a with hR
  have hR' : (S.erase a).erase b = R := Finset.erase_right_comm
  have hSa : S.erase a = insert b R := by
    rw [← hR', Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩)]
  have hSb : S.erase b = insert a R := by
    rw [hR, Finset.insert_erase (Finset.mem_erase.2 ⟨hab, ha⟩)]
  have haR : a ∉ R := Finset.notMem_erase _ _
  have hbR : b ∉ R := hR' ▸ Finset.notMem_erase _ _
  rw [hR', hSa, hSb, edgeWeight_insert hx hab haR, edgeWeight_insert hx (Ne.symm hab) hbR]
  have h₁ := edgeWeight_ne_zero hx haR
  have h₂ := edgeWeight_ne_zero hx hbR
  have h₃ : x a - x b ≠ 0 := sub_ne_zero.2 fun e => hab (hx e)
  have h₄ : x b - x a ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
  rw [place_nil_nil]
  match_scalars <;> field_simp; ring

omit hx in
lemma crossCyclicLeft_rel (i j : Fin 1) {c : List (Fin N)}
    (h : IsState S [neg i, neg j] c) :
    act x S ((quiver sl2RootDatum).slice k [] (cup (neg j)) [neg i, neg j] *
          (quiver sl2RootDatum).slice k [neg j] (cup (neg i)) [pos j, neg i, neg j] *
          (quiver sl2RootDatum).slice k [neg j, neg i] (crossUp i j) [neg i, neg j] *
          (quiver sl2RootDatum).slice k [neg j, neg i, pos j] (cap (pos i)) [neg j] *
          (quiver sl2RootDatum).slice k [neg j, neg i] (cap (pos j)) []) (Finsupp.single c 1) =
      act x S ((quiver sl2RootDatum).slice k [] (crossDown i j) []) (Finsupp.single c 1) := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h.length_eq
  obtain ⟨⟨-, hb⟩, ha⟩ := h
  simp only [region, step, CanStep, Finset.mem_erase] at ha hb
  obtain ⟨hab, ha⟩ := ha
  set R := (S.erase b).erase a with hR
  have haR : a ∈ Rᶜ := by simp [hR]
  have hbR : b ∈ (insert a R)ᶜ := by simp [hR, Ne.symm hab]
  have hbR' : b ∈ Rᶜ := by simp [hR]
  have haR' : a ∈ (insert b R)ᶜ := by simp [hR, hab]
  rw [act_mul, act_mul, act_mul, act_mul, act_slice, act_slice, act_slice, act_slice, act_slice,
    act_slice,
    sliceMap_window [] [neg i, neg j] (cup (neg j)) (p := []) (m := []) (q := [a, b])
      (c := [a, b]) rfl rfl rfl,
    sliceMap_window [] [] (crossDown i j) (p := []) (m := [a, b]) (q := [])
      (c := [a, b]) rfl rfl rfl]
  simp only [genValue, region, step, map_sum, place_single, List.cons_append, List.nil_append,
    ← hR]
  have hterm : ∀ u : Fin N, ∀ v : Fin N,
      sliceMap x S ⟨[neg j, neg i], cap (pos j), []⟩
        (sliceMap x S ⟨[neg j, neg i, pos j], cap (pos i), [neg j]⟩
          (sliceMap x S ⟨[neg j, neg i], crossUp i j, [neg i, neg j]⟩
            (Finsupp.single [u, v, v, u, a, b] 1))) =
        (x v - x u)⁻¹ • ((if u = a ∧ v = b then Finsupp.single [u, v] 1 else 0) +
          if v = a ∧ u = b then Finsupp.single [u, v] 1 else 0) := by
    intro u v
    rw [sliceMap_window [neg j, neg i] [neg i, neg j] (crossUp i j) (p := [u, v]) (m := [v, u])
      (q := [a, b]) (c := [u, v, v, u, a, b]) rfl rfl rfl]
    simp only [genValue, map_add, place_single, ← Finsupp.smul_single_one _ ((x v - x u)⁻¹),
      map_smul, List.cons_append, List.nil_append, smul_add]
    rw [sliceMap_window [neg j, neg i, pos j] [neg j] (cap (pos i)) (p := [u, v, v]) (m := [u, a])
        (q := [b]) (c := [u, v, v, u, a, b]) rfl rfl rfl,
      sliceMap_window [neg j, neg i, pos j] [neg j] (cap (pos i)) (p := [u, v, u]) (m := [v, a])
        (q := [b]) (c := [u, v, u, v, a, b]) rfl rfl rfl]
    simp only [genValue]
    congr 1 <;> congr 1
    · by_cases hua : u = a
      · rw [if_pos hua, place_single]
        simp only [List.cons_append, List.nil_append]
        rw [
          sliceMap_window [neg j, neg i] [] (cap (pos j)) (p := [u, v]) (m := [v, b]) (q := [])
            (c := [u, v, v, b]) rfl rfl rfl]
        by_cases hvb : v = b <;> simp [genValue, hua, hvb, place_single]
      · simp [hua]
    · by_cases hva : v = a
      · rw [if_pos hva, place_single]
        simp only [List.cons_append, List.nil_append]
        rw [
          sliceMap_window [neg j, neg i] [] (cap (pos j)) (p := [u, v]) (m := [u, b]) (q := [])
            (c := [u, v, u, b]) rfl rfl rfl]
        by_cases hub : u = b <;> simp [genValue, hva, hub, place_single]
      · simp [hva]
  refine (Finset.sum_congr rfl fun u hu => ?_).trans (b := ∑ u ∈ Rᶜ, ∑ v ∈ (insert u R)ᶜ,
    (x v - x u)⁻¹ • ((if u = a ∧ v = b then Finsupp.single [u, v] 1 else 0) +
      if v = a ∧ u = b then Finsupp.single [u, v] 1 else 0)) ?_
  · rw [sliceMap_window [neg j] [pos j, neg i, neg j] (cup (neg i)) (p := [u]) (m := [])
        (q := [u, a, b]) (c := [u, u, a, b]) rfl rfl rfl]
    simp only [genValue, region, step, map_sum, place_single, List.cons_append, List.nil_append,
      ← hR]
    exact Finset.sum_congr rfl fun v _ => hterm u v
  simp only [smul_add, Finset.sum_add_distrib, ite_and, smul_ite, smul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', if_pos haR,
    if_pos hbR]
  rw [Finset.sum_eq_single b (fun u _ hu => by simp [hu]) (fun h => absurd hbR' h),
    if_pos haR', if_pos rfl, place_nil_nil]
  simp

omit hx

end GrassmannianModel

end CategorifiedQuantumGroup

end Canon
