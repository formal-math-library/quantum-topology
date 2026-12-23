import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.GrassmannianModel.Cyclicity

/-!
# Curls and decompositions in the Grassmannian model

The curl and decomposition relations hold in the model: both sides are sums of residues of the
quotient of the products over a subset and its complement, divided by one or two further factors.
-/

noncomputable section

namespace Canon

namespace CategorifiedQuantumGroup

namespace GrassmannianModel

open Generator SignedIndex ResidueSums
open GradedTwoQuiver hiding degree source target

variable {N : ℕ} {K : Type*} [Field K] {x : Fin N → K} {k : Type*} [CommRing k] [Algebra k K]
  {S : Finset (Fin N)} (hx : Function.Injective x)

include hx

lemma curlRight_rel (i : Fin 1) {c : List (Fin N)} (h : IsState S [pos i] c) :
    act x S ((quiver sl2RootDatum).slice k [pos i] (cup (pos i)) [] *
          (quiver sl2RootDatum).slice k [] (crossUp i i) [neg i] *
          (quiver sl2RootDatum).slice k [pos i] (cap (pos i)) []) (Finsupp.single c 1) =
      act x S (-∑ f ∈ Finset.range (1 - sl2RootDatum.coroot i (weight S)).toNat,
        dotAt k sl2RootDatum [] (pos i) [] ^ f * (quiver sl2RootDatum).whisker k [pos i] []
          (clockwiseBubble k sl2RootDatum i (weight S)
            ((-sl2RootDatum.coroot i (weight S)).toNat - f))) (Finsupp.single c 1) := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h.length_eq
  have ha : a ∉ S := h.2
  have hL : act x S ((quiver sl2RootDatum).slice k [pos i] (cup (pos i)) [] *
        (quiver sl2RootDatum).slice k [] (crossUp i i) [neg i] *
        (quiver sl2RootDatum).slice k [pos i] (cap (pos i)) []) (Finsupp.single [a] 1) =
      -coeffInt (geometric (x a) * ratioSeries x Sᶜ S) (-weight S) • Finsupp.single [a] 1 := by
    rw [act_mul, act_mul, act_slice, act_slice, act_slice,
      sliceMap_window [pos i] [] (cup (pos i)) (p := [a]) (m := []) (q := [])
          (c := [a]) rfl rfl rfl]
    simp only [genValue, region, map_sum, place_single, List.cons_append, List.nil_append]
    rw [← card_compl_sub_card, ← sum_residue_div hx disjoint_compl_right
      (Finset.mem_compl.2 ha), ← Finset.sum_neg_distrib, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := fun e => ha (e ▸ hb)
    rw [← Finsupp.smul_single_one, map_smul, map_smul,
      sliceMap_window [] [neg i] (crossUp i i) (p := []) (m := [a, b]) (q := [b]) (c := [a, b, b])
        rfl rfl rfl]
    simp only [genValue, map_add, place_single, ← Finsupp.smul_single_one _ ((x a - x b)⁻¹),
      map_smul, List.cons_append, List.nil_append]
    rw [sliceMap_window [pos i] [] (cap (pos i)) (p := [a]) (m := [b, b]) (q := [])
        (c := [a, b, b]) rfl rfl rfl,
      sliceMap_window [pos i] [] (cap (pos i)) (p := [b]) (m := [a, b]) (q := [])
        (c := [b, a, b]) rfl rfl rfl]
    simp only [genValue, if_neg hab, if_pos, map_zero, smul_zero, add_zero, place_single,
      List.cons_append, List.nil_append, Finsupp.smul_single, smul_eq_mul, mul_one,
      edgeWeight_erase hb]
    congr 1
    rw [show x a - x b = -(x b - x a) by ring, inv_neg, mul_neg, div_eq_mul_inv _ (x b - x a)]
  rw [hL, act_neg, act_sum, LinearMap.neg_apply, LinearMap.sum_apply, neg_smul,
    coeffInt_geometric_mul, Finset.sum_smul, coroot_apply, show -weight S + 1 = 1 - weight S by ring]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  have hd := act_dotAt_pow (x := x) (k := k) (S := S) [] [] (pos i) (p := []) a [] rfl f
  rw [List.nil_append, List.append_nil] at hd
  rw [act_mul, act_pow, hd, map_smul,
    show Finsupp.single [a] (1 : K) = place [a] [] (Finsupp.single [] 1) from by
      rw [place_single]; rfl,
    act_whisker x (clockwiseBubble_mem_diagrams i (weight S) _) rfl
      (single_mem_space (show IsState S [] [] from trivial) 1)]
  simp only [region]
  rw [act_clockwiseBubble hx, map_smul, smul_smul]

lemma curlLeft_rel (i : Fin 1) {c : List (Fin N)} (h : IsState S [pos i] c) :
    act x S ((quiver sl2RootDatum).slice k [] (cup (neg i)) [pos i] *
          (quiver sl2RootDatum).slice k [neg i] (crossUp i i) [] *
          (quiver sl2RootDatum).slice k [] (cap (neg i)) [pos i]) (Finsupp.single c 1) =
      act x S (∑ f ∈ Finset.range
          (sl2RootDatum.coroot i (weight S + sl2RootDatum.root i) + 1).toNat,
        dotAt k sl2RootDatum [] (pos i) [] ^ f * (quiver sl2RootDatum).whisker k [] [pos i]
          (counterclockwiseBubble k sl2RootDatum i (weight S + sl2RootDatum.root i)
            ((sl2RootDatum.coroot i (weight S + sl2RootDatum.root i)).toNat - f)))
        (Finsupp.single c 1) := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h.length_eq
  have ha : a ∉ S := h.2
  set T := insert a S with hT
  have hw : weight S + sl2RootDatum.root i = weight T := by
    simp only [weight, hT, Finset.card_insert_of_notMem ha, root_apply]
    push_cast
    ring
  have hL : act x S ((quiver sl2RootDatum).slice k [] (cup (neg i)) [pos i] *
        (quiver sl2RootDatum).slice k [neg i] (crossUp i i) [] *
        (quiver sl2RootDatum).slice k [] (cap (neg i)) [pos i]) (Finsupp.single [a] 1) =
      coeffInt (geometric (x a) * ratioSeries x T Tᶜ) (weight T) • Finsupp.single [a] 1 := by
    rw [act_mul, act_mul, act_slice, act_slice, act_slice,
      sliceMap_window [] [pos i] (cup (neg i)) (p := []) (m := []) (q := [a])
          (c := [a]) rfl rfl rfl]
    simp only [genValue, region, step, map_sum, place_single, List.cons_append, List.nil_append,
      ← hT]
    have hcard := sum_residue_div hx (s := Tᶜ) (t := T) disjoint_compl_left
      (show a ∈ T from Finset.mem_insert_self _ _)
    have hwt := card_compl_sub_card T
    rw [show (T.card : ℤ) - (Tᶜ).card = weight T by omega] at hcard
    rw [← hcard, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : b ≠ a := fun e => by simp [e, hT] at hb
    rw [sliceMap_window [neg i] [] (crossUp i i) (p := [b]) (m := [b, a]) (q := [])
        (c := [b, b, a]) rfl rfl rfl]
    simp only [genValue, map_add, place_single, ← Finsupp.smul_single_one _ ((x b - x a)⁻¹),
      map_smul, List.cons_append, List.nil_append]
    rw [sliceMap_window [] [pos i] (cap (neg i)) (p := []) (m := [b, b]) (q := [a])
        (c := [b, b, a]) rfl rfl rfl,
      sliceMap_window [] [pos i] (cap (neg i)) (p := []) (m := [b, a]) (q := [b])
        (c := [b, a, b]) rfl rfl rfl]
    simp only [genValue, if_neg hab, if_pos, map_zero, smul_zero, add_zero, place_single,
      List.nil_append, Finsupp.smul_single, smul_eq_mul, mul_one, region, step,
      ← hT, inv_edgeWeight]
    congr 1
    rw [mul_comm, div_eq_mul_inv _ (x b - x a)]
  rw [hw, hL, coroot_apply, act_sum, LinearMap.sum_apply, coeffInt_geometric_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hd := act_dotAt_pow (x := x) (k := k) (S := S) [] [] (pos i) (p := []) a [] rfl f
  rw [List.nil_append, List.append_nil] at hd
  rw [act_mul, act_pow, hd, map_smul,
    show Finsupp.single [a] (1 : K) = place [] [a] (Finsupp.single [] 1) from by
      rw [place_single]; rfl,
    act_whisker x (counterclockwiseBubble_mem_diagrams i (weight T) _) rfl
      (single_mem_space (show IsState (region S [pos i] [a]) [] [] from trivial) 1)]
  simp only [region, step, ← hT]
  rw [act_counterclockwiseBubble hx, map_smul, smul_smul]

lemma decomposeEF_rel (i : Fin 1) {c : List (Fin N)} (h : IsState S [pos i, neg i] c) :
    Finsupp.single c (1 : K) = act x S (-(crossEF k sl2RootDatum i i * crossFE k sl2RootDatum i i) +
        ∑ A ∈ Finset.range (sl2RootDatum.coroot i (weight S)).toNat,
          ∑ B ∈ Finset.range ((sl2RootDatum.coroot i (weight S)).toNat - A),
            dotAt k sl2RootDatum [] (pos i) [neg i] ^ A *
              (quiver sl2RootDatum).slice k [] (cap (pos i)) [] *
              counterclockwiseBubble k sl2RootDatum i (weight S)
                ((sl2RootDatum.coroot i (weight S)).toNat - 1 - A - B) *
              (quiver sl2RootDatum).slice k [] (cup (pos i)) [] *
              dotAt k sl2RootDatum [] (pos i) [neg i] ^ B) (Finsupp.single c 1) := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h.length_eq
  have h' := h
  obtain ⟨⟨-, hb⟩, ha⟩ := h
  simp only [region, step, CanStep] at ha hb
  have hterm : ∀ A B n : ℕ, act x S (dotAt k sl2RootDatum [] (pos i) [neg i] ^ A *
      (quiver sl2RootDatum).slice k [] (cap (pos i)) [] *
      counterclockwiseBubble k sl2RootDatum i (weight S) n *
      (quiver sl2RootDatum).slice k [] (cup (pos i)) [] *
      dotAt k sl2RootDatum [] (pos i) [neg i] ^ B) (Finsupp.single [a, b] 1) =
      if a = b then ∑ e ∈ S, (edgeWeight x (S.erase e) e *
        (x a ^ A * x e ^ B * PowerSeries.coeff n (ratioSeries x S Sᶜ))) • Finsupp.single [e, e] 1
      else 0 := by
    intro A B n
    have hd := act_dotAt_pow (x := x) (k := k) (S := S) [] [neg i] (pos i) (p := []) a [b] rfl A
    simp only [List.nil_append, List.cons_append] at hd
    rw [act_mul, act_mul, act_mul, act_mul, act_pow, act_pow, hd, act_slice, act_slice, map_smul,
      sliceMap_window [] [] (cap (pos i)) (p := []) (m := [a, b]) (q := []) (c := [a, b])
        rfl rfl rfl]
    simp only [genValue]
    split_ifs
    · rw [place_nil_nil, map_smul, act_counterclockwiseBubble hx, map_smul, map_smul, map_smul,
        sliceMap_window [] [] (cup (pos i)) (p := []) (m := []) (q := []) (c := []) rfl rfl rfl]
      simp only [genValue, region, map_sum, map_smul, place_nil_nil, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hd' := act_dotAt_pow (x := x) (k := k) (S := S) [] [neg i] (pos i) (p := []) e [e] rfl B
      simp only [List.nil_append, List.cons_append] at hd'
      rw [← Finsupp.smul_single_one, map_smul, hd', smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    · simp
  rw [coroot_apply, act_add, act_neg, LinearMap.add_apply, LinearMap.neg_apply, act_mul,
    act_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun A _ => by rw [act_sum, LinearMap.sum_apply],
    Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => hterm A B _,
    act_crossEF x i i h']
  by_cases hab : a = b
  · subst hab
    have haS : a ∈ S := hb
    simp only [if_true]
    rw [map_sum]
    have hFE : ∀ c ∈ Sᶜ, act x S (crossFE k sl2RootDatum i i)
        (Finsupp.single [c, c] (x c - x a)⁻¹) = ∑ e ∈ S, (edgeWeight x (S.erase e) e *
          ((x c - x e)⁻¹ * (x c - x a)⁻¹ * (edgeWeight x S c)⁻¹)) • Finsupp.single [e, e] 1 := by
      intro c hc
      have hc' : c ∉ S := Finset.mem_compl.1 hc
      rw [← Finsupp.smul_single_one, map_smul,
        act_crossFE x i i (show IsState S [neg i, pos i] [c, c] from
          ⟨⟨trivial, hc'⟩, Finset.mem_insert_self _ _⟩), if_pos rfl, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      congr 1
      ring
    rw [Finset.sum_congr rfl hFE, Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun A _ => Finset.sum_comm, Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine (Finset.sum_eq_single (s := S) (f := fun e => (if a = e then (1 : K) else 0) •
      Finsupp.single [e, e] (1 : K)) a (fun e _ he => by simp [Ne.symm he])
      (fun hn => absurd haS hn)).symm.trans (Finset.sum_congr rfl fun e he => ?_) |> fun t =>
        (by simpa using t)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, ← Finsupp.single_neg, ← Finsupp.single_add]
    congr 1
    rw [← mul_neg, ← mul_add, ← coeffInt_geometric_mul_geometric_mul]
    have hres := sum_residue_div_div hx (s := Sᶜ) (t := S) disjoint_compl_left haS he
    have hwt := card_compl_sub_card S
    rw [show (S.card : ℤ) - (Sᶜ).card - 1 = weight S - 1 by omega] at hres
    rw [← hres, show ∑ c ∈ Sᶜ, (x c - x e)⁻¹ * (x c - x a)⁻¹ * (edgeWeight x S c)⁻¹ =
        ∑ c ∈ Sᶜ, ((∏ i ∈ S, (x c - x i)) / ∏ i ∈ Sᶜ.erase c, (x c - x i)) /
          ((x c - x a) * (x c - x e)) from Finset.sum_congr rfl fun c _ => by
      rw [inv_edgeWeight]
      simp only [div_eq_mul_inv, mul_inv]
      ring, neg_add_cancel_left]
    split_ifs with hae
    · subst hae
      have h₁ : ∏ i ∈ S.erase a, (x a - x i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t ht =>
        sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase ht) (hx e).symm
      have h₂ : ∏ i ∈ Sᶜ, (x a - x i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun t ht =>
        sub_ne_zero.2 fun e => Finset.mem_compl.1 ht (hx e ▸ haS)
      rw [edgeWeight_erase he]
      field_simp
    · rw [mul_zero]
  · have haS : a ∉ S := fun e => ha (Finset.mem_erase.2 ⟨hab, e⟩)
    rw [if_neg hab, show Finsupp.single [b, a] (x b - x a)⁻¹ =
        (x b - x a)⁻¹ • Finsupp.single [b, a] (1 : K) by simp, map_smul,
      act_crossFE x i i (show IsState S [neg i, pos i] [b, a] from
        ⟨⟨trivial, haS⟩, Finset.mem_insert_of_mem hb⟩), if_neg hab]
    simp only [if_neg hab, Finset.sum_const_zero, add_zero, Finsupp.smul_single, smul_eq_mul,
      ← Finsupp.single_neg]
    have haR : a ∉ S.erase b := fun e => haS (Finset.mem_of_mem_erase e)
    rw [edgeWeight_insert hx hab haR]
    have h₁ := edgeWeight_ne_zero hx (Finset.notMem_erase b S)
    have h₂ : x a - x b ≠ 0 := sub_ne_zero.2 fun e => hab (hx e)
    have h₃ : x b - x a ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
    congr 1
    field_simp
    ring

lemma decomposeFE_rel (i : Fin 1) {c : List (Fin N)} (h : IsState S [neg i, pos i] c) :
    Finsupp.single c (1 : K) = act x S (-(crossFE k sl2RootDatum i i * crossEF k sl2RootDatum i i) +
        ∑ A ∈ Finset.range (-sl2RootDatum.coroot i (weight S)).toNat,
          ∑ B ∈ Finset.range ((-sl2RootDatum.coroot i (weight S)).toNat - A),
            dotAt k sl2RootDatum [neg i] (pos i) [] ^ A *
              (quiver sl2RootDatum).slice k [] (cap (neg i)) [] *
              clockwiseBubble k sl2RootDatum i (weight S)
                ((-sl2RootDatum.coroot i (weight S)).toNat - 1 - A - B) *
              (quiver sl2RootDatum).slice k [] (cup (neg i)) [] *
              dotAt k sl2RootDatum [neg i] (pos i) [] ^ B) (Finsupp.single c 1) := by
  obtain ⟨b, a, rfl⟩ := List.length_eq_two.1 h.length_eq
  have h' := h
  obtain ⟨⟨-, ha⟩, hb⟩ := h
  simp only [region, step, CanStep] at ha hb
  have hterm : ∀ A B n : ℕ, act x S (dotAt k sl2RootDatum [neg i] (pos i) [] ^ A *
      (quiver sl2RootDatum).slice k [] (cap (neg i)) [] *
      clockwiseBubble k sl2RootDatum i (weight S) n *
      (quiver sl2RootDatum).slice k [] (cup (neg i)) [] *
      dotAt k sl2RootDatum [neg i] (pos i) [] ^ B) (Finsupp.single [b, a] 1) =
      if b = a then ∑ e ∈ Sᶜ, ((edgeWeight x S b)⁻¹ *
        (x a ^ A * x e ^ B * PowerSeries.coeff n (ratioSeries x Sᶜ S))) • Finsupp.single [e, e] 1
      else 0 := by
    intro A B n
    have hd := act_dotAt_pow (x := x) (k := k) (S := S) [neg i] [] (pos i) (p := [b]) a [] rfl A
    simp only [List.nil_append, List.cons_append] at hd
    rw [act_mul, act_mul, act_mul, act_mul, act_pow, act_pow, hd, act_slice, act_slice, map_smul,
      sliceMap_window [] [] (cap (neg i)) (p := []) (m := [b, a]) (q := []) (c := [b, a])
        rfl rfl rfl]
    simp only [genValue, region]
    split_ifs
    · rw [place_nil_nil, show Finsupp.single ([] : List (Fin N)) (edgeWeight x S b)⁻¹ =
          (edgeWeight x S b)⁻¹ • Finsupp.single [] (1 : K) by simp, smul_smul, map_smul,
        act_clockwiseBubble hx, smul_smul, map_smul, map_smul,
        sliceMap_window [] [] (cup (neg i)) (p := []) (m := []) (q := []) (c := []) rfl rfl rfl]
      simp only [genValue, region, map_sum, place_nil_nil, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hd' := act_dotAt_pow (x := x) (k := k) (S := S) [neg i] [] (pos i) (p := [e]) e [] rfl B
      simp only [List.nil_append, List.cons_append] at hd'
      rw [hd', smul_smul]
      congr 1
      ring
    · simp
  rw [coroot_apply, act_add, act_neg, LinearMap.add_apply, LinearMap.neg_apply, act_mul,
    act_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun A _ => by rw [act_sum, LinearMap.sum_apply],
    Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => hterm A B _,
    act_crossFE x i i h']
  by_cases hab : a = b
  · subst hab
    have haS : a ∈ Sᶜ := Finset.mem_compl.2 ha
    simp only [if_true]
    rw [map_sum]
    have hEF : ∀ c ∈ S, act x S (crossEF k sl2RootDatum i i) (Finsupp.single [c, c]
        (edgeWeight x (S.erase c) c * (x a - x c)⁻¹ * (edgeWeight x S a)⁻¹)) =
        ∑ e ∈ Sᶜ, ((edgeWeight x S a)⁻¹ *
          (edgeWeight x (S.erase c) c * (x a - x c)⁻¹ * (x e - x c)⁻¹)) •
            Finsupp.single [e, e] 1 := by
      intro c hc
      rw [← Finsupp.smul_single_one, map_smul,
        act_crossEF x i i (show IsState S [pos i, neg i] [c, c] from
          ⟨⟨trivial, hc⟩, Finset.notMem_erase c S⟩), if_pos rfl, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      congr 1
      ring
    rw [Finset.sum_congr rfl hEF, Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun A _ => Finset.sum_comm, Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine (Finset.sum_eq_single (s := Sᶜ) (f := fun e => (if a = e then (1 : K) else 0) •
      Finsupp.single [e, e] (1 : K)) a (fun e _ he => by simp [Ne.symm he])
      (fun hn => absurd haS hn)).symm.trans (Finset.sum_congr rfl fun e he => ?_) |> fun t =>
        (by simpa using t)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, ← Finsupp.single_neg, ← Finsupp.single_add]
    congr 1
    rw [← mul_neg, ← mul_add, ← coeffInt_geometric_mul_geometric_mul]
    have hres := sum_residue_div_div hx (s := S) (t := Sᶜ) disjoint_compl_right haS he
    rw [show ((Sᶜ).card : ℤ) - S.card - 1 = -weight S - 1 by rw [card_compl_sub_card]] at hres
    rw [← hres, show ∑ c ∈ S, edgeWeight x (S.erase c) c * (x a - x c)⁻¹ * (x e - x c)⁻¹ =
        ∑ c ∈ S, ((∏ i ∈ Sᶜ, (x c - x i)) / ∏ i ∈ S.erase c, (x c - x i)) /
          ((x c - x a) * (x c - x e)) from Finset.sum_congr rfl fun c hc => by
      rw [edgeWeight_erase hc, show x a - x c = -(x c - x a) by ring,
        show x e - x c = -(x c - x e) by ring, inv_neg, inv_neg]
      simp only [div_eq_mul_inv, mul_inv]
      ring, neg_add_cancel_left]
    split_ifs with hae
    · subst hae
      rw [show (∏ i ∈ Sᶜ.erase a, (x a - x i)) / ∏ i ∈ S, (x a - x i) = edgeWeight x S a by
        rw [edgeWeight, Finset.compl_insert], inv_mul_cancel₀ (edgeWeight_ne_zero hx ha)]
    · rw [mul_zero]
  · have hbS : b ∈ S := (Finset.mem_insert.1 hb).resolve_left (Ne.symm hab)
    have haR : a ∉ S.erase b := fun e => ha (Finset.mem_of_mem_erase e)
    rw [if_neg hab, edgeWeight_insert hx hab haR,
      show ∀ t : K, Finsupp.single [a, b] t = t • Finsupp.single [a, b] (1 : K) from fun t => by simp,
      map_smul, act_crossEF x i i (show IsState S [pos i, neg i] [a, b] from
        ⟨⟨trivial, hbS⟩, haR⟩), if_neg hab]
    simp only [if_neg (Ne.symm hab), Finset.sum_const_zero, add_zero, Finsupp.smul_single,
      smul_eq_mul, ← Finsupp.single_neg]
    have h₁ := edgeWeight_ne_zero hx (Finset.notMem_erase b S)
    have h₂ : x a - x b ≠ 0 := sub_ne_zero.2 fun e => hab (hx e)
    have h₃ : x b - x a ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
    congr 1
    field_simp
    ring

end GrassmannianModel

end CategorifiedQuantumGroup

end Canon
