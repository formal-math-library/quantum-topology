import Canon.Lemmas.Plumbing.PoleOrder

/-!
# Sums over the colourings of a tree

The vertices of a finite tree carry colours from a finite set with an involution, a weight and a
function of the colour and of variables, and the edges a kernel unchanged when both colours are
inverted. If the function at a vertex has, at a fixed colour, pole order at least `2 - deg` and,
at another, differs from a constant of parity `(-1) ^ deg` by order one, the sum over all
colourings differs by order one from the sum of the constants over the colourings without fixed
colours. This is the vanishing of the principal parts, proved by removing leaves.

## Main statements

* `Plumbing.poleOrderGE_treeSum_sub`: the theorem.
-/

open Finset

namespace Plumbing

variable {V R W : Type*} [Fintype V] [Fintype W] [DecidableEq W]

/-- The product of a symmetric kernel over the edges of a coloured graph. -/
def edgeProd (G : SimpleGraph W) [DecidableRel G.Adj] (K : R → R → ℂ)
    (hK : ∀ a b, K a b = K b a) (μ : W → R) : ℂ :=
  ∏ e ∈ G.edgeFinset, Sym2.lift ⟨K, hK⟩ (e.map μ)

omit [Fintype V] in
/-- The edges of a graph with a vertex `i` of only neighbour `v` are the edge `vi` and the edges
without `i`. -/
theorem edgeProd_eq_mul_of_leaf (G : SimpleGraph W) [DecidableRel G.Adj] {i v : W}
    (hadj : G.Adj i v) (huniq : ∀ u, G.Adj i u → u = v) (K : R → R → ℂ)
    (hK : ∀ a b, K a b = K b a) (μ : W → R)
    [DecidableRel (G.induce {x | x ≠ i}).Adj] :
    edgeProd G K hK μ =
      K (μ v) (μ i) * edgeProd (G.induce {x | x ≠ i}) K hK (fun x => μ x) := by
  have hmap : ((G.induce {x | x ≠ i}).edgeFinset).image (Sym2.map Subtype.val) =
      G.edgeFinset.erase s(i, v) := by
    ext e
    induction e with
    | _ a b =>
      simp only [Finset.mem_image, Finset.mem_erase, SimpleGraph.mem_edgeFinset, ne_eq]
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' with
        | _ x y =>
          rw [Sym2.map_mk, ] at heq
          rw [← heq]
          refine ⟨fun h => ?_, he'⟩
          rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨-, h1⟩
          · exact x.2 h1
          · exact y.2 h1
      · rintro ⟨hne, hab⟩
        have hab' : G.Adj a b := hab
        have ha : a ≠ i := by
          rintro rfl; exact hne (by rw [huniq b hab'])
        have hb : b ≠ i := by
          rintro rfl; exact hne (by rw [huniq a hab'.symm, Sym2.eq_swap])
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab', rfl⟩
  have hmem : s(i, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 hadj
  rw [edgeProd, ← Finset.mul_prod_erase _ _ hmem, ← hmap, Finset.prod_image
    (Sym2.map.injective Subtype.val_injective).injOn, edgeProd]
  congr 1
  · simp [hK]
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [Sym2.map_map]
    rfl

/-- Removing a vertex of only neighbour `v` lowers the degree of `v` alone, by one. -/
theorem degree_induce_leaf (G : SimpleGraph W) [DecidableRel G.Adj] {i v : W}
    (hadj : G.Adj i v) (huniq : ∀ u, G.Adj i u → u = v)
    [DecidableRel (G.induce {x | x ≠ i}).Adj] (u : {x // x ≠ i}) :
    G.degree u = (G.induce {x | x ≠ i}).degree u + if (u : W) = v then 1 else 0 := by
  classical
  have h : ((G.induce {x | x ≠ i}).neighborFinset u).image Subtype.val =
      (G.neighborFinset u).erase i := by
    ext x
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩, fun ⟨hx, hux⟩ => ⟨⟨x, hx⟩, hux, rfl⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective, h]
  split_ifs with huv
  · rw [Finset.card_erase_add_one]
    rw [SimpleGraph.mem_neighborFinset, huv]; exact hadj.symm
  · rw [Finset.erase_eq_of_notMem, add_zero]
    rw [SimpleGraph.mem_neighborFinset]
    exact fun h => huv (huniq _ h.symm)

variable [Fintype R] [DecidableEq R] [InvolutiveNeg R]

/-- The hypotheses of the theorem at every vertex of the graph. -/
structure IsAdmissible (G : SimpleGraph W) [DecidableRel G.Adj]
    (A : W → R → (V → ℂ) → ℂ) (L : W → R → ℂ) : Prop where
  /-- The constants have parity `(-1) ^ deg`. -/
  neg : ∀ v a, L v (-a) = (-1) ^ G.degree v * L v a
  /-- Away from the fixed colours, the constant is the value at the origin. -/
  generic : ∀ v a, -a ≠ a → PoleOrderGE 1 fun x => A v a x - L v a
  /-- At a fixed colour, the order is at least `2 - deg`. -/
  special : ∀ v a, -a = a → PoleOrderGE (2 - (G.degree v : ℤ)) (A v a)

/-- The colours that are not fixed by the involution. -/
def nonFixed (R : Type*) [Fintype R] [DecidableEq R] [InvolutiveNeg R] : Finset R :=
  Finset.univ.filter fun a => -a ≠ a

/-- Membership among the colours that are not fixed. -/
theorem mem_nonFixed {a : R} : a ∈ nonFixed R ↔ -a ≠ a := by simp [nonFixed]

/-- A function that is close to constants off the fixed colours and of positive order on them:
its sum is close to the sum of the constants off the fixed colours. -/
theorem poleOrderGE_colourSum_sub (c : R → ℂ) (A : R → (V → ℂ) → ℂ) (L : R → ℂ)
    (hgen : ∀ a, -a ≠ a → PoleOrderGE 1 fun x => A a x - L a)
    (hsp : ∀ a, -a = a → PoleOrderGE 1 (A a)) :
    PoleOrderGE 1 fun x => (∑ a, c a * A a x) - ∑ a ∈ nonFixed R, c a * L a := by
  have h : (fun x => (∑ a, c a * A a x) - ∑ a ∈ nonFixed R, c a * L a) =
      fun x => ∑ a, c a * (A a x - if -a ≠ a then L a else 0) := by
    funext x
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [nonFixed, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [h]
  refine PoleOrderGE.finsetSum _ fun a _ => PoleOrderGE.const_mul _ ?_
  by_cases ha : -a = a
  · simpa [ha] using hsp a ha
  · simpa [ha] using hgen a ha

/-- The function and the constant that a leaf adds to its neighbour. -/
theorem leafFactor (q : R → ℂ) (K : R → R → ℂ) (hq : ∀ a, q (-a) = q a)
    (hKneg : ∀ a b, K (-a) (-b) = K a b) (A : R → (V → ℂ) → ℂ) (L : R → ℂ)
    (hneg : ∀ a, L (-a) = -L a)
    (hgen : ∀ a, -a ≠ a → PoleOrderGE 1 fun x => A a x - L a)
    (hsp : ∀ a, -a = a → PoleOrderGE 1 (A a)) :
    (∀ a, (∑ b ∈ nonFixed R, q b * K (-a) b * L b) =
        -∑ b ∈ nonFixed R, q b * K a b * L b) ∧
      (∀ a, PoleOrderGE 1 fun x =>
        (∑ b, q b * K a b * A b x) - ∑ b ∈ nonFixed R, q b * K a b * L b) ∧
      ∀ a, -a = a → PoleOrderGE 1 fun x => ∑ b, q b * K a b * A b x := by
  have hodd : ∀ a, (∑ b ∈ nonFixed R, q b * K (-a) b * L b) =
      -∑ b ∈ nonFixed R, q b * K a b * L b := by
    intro a
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun b => -b) (fun b => -b) ?_ ?_ (fun b _ => neg_neg b)
      (fun b _ => neg_neg b) ?_
    · exact fun b hb => by simpa [mem_nonFixed, eq_comm] using mem_nonFixed.1 hb
    · exact fun b hb => by simpa [mem_nonFixed, eq_comm] using mem_nonFixed.1 hb
    · intro b _
      rw [hq, hneg, ← hKneg (-a) b, neg_neg]
      ring
  have hmain := fun a => poleOrderGE_colourSum_sub (fun b => q b * K a b) A L hgen hsp
  refine ⟨hodd, hmain, fun a ha => ?_⟩
  have hz : (∑ b ∈ nonFixed R, q b * K a b * L b) = 0 := by
    have h := hodd a
    rw [ha] at h
    linear_combination h / 2
  have h := hmain a
  simpa only [hz, sub_zero] using h

omit [DecidableEq W] in
/-- The theorem on a tree with `n` vertices. -/
theorem poleOrderGE_treeSum_sub_of_card (n : ℕ) : ∀ {W : Type*} [Fintype W] [DecidableEq W],
    Fintype.card W = n → ∀ (G : SimpleGraph W) [DecidableRel G.Adj], G.IsTree →
    ∀ (q : W → R → ℂ), (∀ v a, q v (-a) = q v a) →
    ∀ (K : R → R → ℂ) (hK : ∀ a b, K a b = K b a), (∀ a b, K (-a) (-b) = K a b) →
    ∀ (A : W → R → (V → ℂ) → ℂ) (L : W → R → ℂ), IsAdmissible G A L →
      PoleOrderGE 1 fun x =>
        (∑ μ : W → R, (∏ v, q v (μ v)) * edgeProd G K hK μ * ∏ v, A v (μ v) x) -
          ∑ μ ∈ Fintype.piFinset fun _ => nonFixed R,
            (∏ v, q v (μ v)) * edgeProd G K hK μ * ∏ v, L v (μ v) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro W _ _ hcard G _ hG q hq K hK hKneg A L hA
  classical
  rcases subsingleton_or_nontrivial W with hW | hW
  · have : Nonempty W := hG.connected.nonempty
    obtain ⟨r⟩ : Nonempty W := inferInstance
    have : Unique W := ⟨⟨r⟩, fun a => Subsingleton.elim a r⟩
    have hdeg : G.degree r = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      exact fun x hx => ((SimpleGraph.mem_neighborFinset _ _ _).1 hx).ne (Subsingleton.elim r x)
    have hE : G.edgeFinset = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.2 fun e he => ?_
      induction e with
      | _ a b => exact (SimpleGraph.mem_edgeFinset.1 he : G.Adj a b).ne (Subsingleton.elim a b)
    have h := poleOrderGE_colourSum_sub (fun a => q r a) (A r) (L r)
      (fun a ha => hA.generic r a ha)
      (fun a ha => (hA.special r a ha).mono (by rw [hdeg]; norm_num))
    convert h using 2 with x
    have hdef : (default : W) = r := Subsingleton.elim _ _
    congr 1
    · refine Fintype.sum_equiv (Equiv.funUnique W R) _ _ fun μ => ?_
      simp [edgeProd, hE, hdef, Equiv.funUnique]
    · refine Finset.sum_nbij' (fun μ => μ r) (fun a _ => a) ?_ ?_ ?_ ?_ ?_
      · exact fun μ hμ => Fintype.mem_piFinset.1 hμ r
      · exact fun a ha => Fintype.mem_piFinset.2 fun _ => ha
      · exact fun μ _ => funext fun x => congrArg μ (Subsingleton.elim r x)
      · exact fun a _ => rfl
      · exact fun μ _ => by simp [edgeProd, hE, hdef]
  obtain ⟨i, hi⟩ := hG.exists_vert_degree_one_of_nontrivial
  obtain ⟨v, hadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hi
  have hT : (G.induce {x | x ≠ i}).IsTree :=
    ⟨by simpa [Set.compl_singleton_eq] using
        hG.connected.induce_compl_singleton_of_degree_eq_one hi,
      hG.isAcyclic.induce _⟩
  have hcard' : Fintype.card {x // x ≠ i} < n := hcard ▸ Fintype.card_subtype_lt (x := i) (by simp)
  obtain ⟨hodd, hgenG, hspG⟩ := leafFactor (q i) K (hq i) hKneg (A i) (L i)
    (fun a => by rw [hA.neg, hi]; ring) (fun a ha => hA.generic i a ha)
    (fun a ha => (hA.special i a ha).mono (by rw [hi]; norm_num))
  set G₁ : R → (V → ℂ) → ℂ := fun a x => ∑ b, q i b * K a b * A i b x with hG₁
  set L₁ : R → ℂ := fun a => ∑ b ∈ nonFixed R, q i b * K a b * L i b with hL₁
  let A' : {x // x ≠ i} → R → (V → ℂ) → ℂ :=
    fun u a x => A u a x * if (u : W) = v then G₁ a x else 1
  let L' : {x // x ≠ i} → R → ℂ := fun u a => L u a * if (u : W) = v then L₁ a else 1
  have hdeg := fun u => degree_induce_leaf G hadj huniq u
  have hA' : IsAdmissible (G.induce {x | x ≠ i}) A' L' := by
    refine ⟨fun u a => ?_, fun u a ha => ?_, fun u a ha => ?_⟩
    · have hd := hdeg u
      simp only [L', hA.neg]
      split_ifs with huv
      · rw [if_pos huv] at hd
        rw [hd, hL₁]
        simp only [hodd]
        ring
      · rw [if_neg huv, add_zero] at hd
        rw [hd]; ring
    · simp only [A', L']
      by_cases huv : (u : W) = v
      · simp only [if_pos huv]
        have h0 : PoleOrderGE 0 fun x => G₁ a x := by
          convert ((hgenG a).mono zero_le_one).add (PoleOrderGE.const (L₁ a)) using 2 with x
          simp only [hG₁, hL₁]; ring
        have h := ((hA.generic u a ha).mul h0).add ((hgenG a).const_mul (L u a))
        simp only [add_zero] at h
        convert h using 2 with x
        simp only [hG₁, hL₁]; ring
      · simpa only [if_neg huv, mul_one] using hA.generic u a ha
    · have hd := hdeg u
      simp only [A']
      by_cases huv : (u : W) = v
      · rw [if_pos huv] at hd
        simp only [if_pos huv]
        refine ((hA.special u a ha).mul (hspG a ha)).mono ?_
        rw [hd]; push_cast; omega
      · rw [if_neg huv, add_zero] at hd
        simp only [if_neg huv, mul_one]
        rw [← hd]; exact hA.special u a ha
  have h := IH _ hcard' rfl (G.induce {x | x ≠ i}) hT (fun u a => q u a) (fun u a => hq u a) K hK hKneg A' L' hA'
  have hv : v ≠ i := hadj.ne'
  have hprod : ∀ f : W → ℂ, ∏ u, f u = f i * ∏ u : {x // x ≠ i}, f u := fun f => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Finset.prod_subtype (Finset.univ.erase i) (p := fun x => x ≠ i) (by simp)]
  have hone : ∀ g : R → ℂ, ∀ μ : {x // x ≠ i} → R,
      (∏ u : {x // x ≠ i}, if (u : W) = v then g (μ u) else 1) = g (μ ⟨v, hv⟩) := fun g μ => by
    rw [Finset.prod_eq_single ⟨v, hv⟩
      (fun u _ hu => if_neg fun h => hu (Subtype.ext h)) (by simp), if_pos rfl]
  let E := Equiv.funSplitAt i R
  have hEi : ∀ b μ, E.symm (b, μ) i = b := fun b μ => by simp [E, Equiv.funSplitAt]
  have hEu : ∀ b μ (u : {x // x ≠ i}), E.symm (b, μ) u = μ u := fun b μ u => by
    simp [E, Equiv.funSplitAt, u.2]
  have step : ∀ b μ, ∀ B : W → R → ℂ,
      (∏ u, q u (E.symm (b, μ) u)) * edgeProd G K hK (E.symm (b, μ)) *
          ∏ u, B u (E.symm (b, μ) u) =
        (∏ u : {x // x ≠ i}, q u (μ u)) * edgeProd (G.induce {x | x ≠ i}) K hK μ *
          (∏ u : {x // x ≠ i}, B u (μ u)) * (q i b * K (μ ⟨v, hv⟩) b * B i b) := by
    intro b μ B
    rw [edgeProd_eq_mul_of_leaf G hadj huniq, hprod, hprod fun u => B u _]
    simp only [hEi, hEu, hEu b μ ⟨v, hv⟩]
    ring
  convert h using 2 with x
  congr 1
  · rw [← E.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [step _ μ fun u a => A u a x, ← Finset.mul_sum, A', Finset.prod_mul_distrib,
      hone fun a => G₁ a x]
    simp only [hG₁]
    ring
  · have hsum : (Fintype.piFinset fun _ : W => nonFixed R).map E.toEmbedding =
        nonFixed R ×ˢ Fintype.piFinset fun _ : {x // x ≠ i} => nonFixed R := by
      ext ⟨b, μ⟩
      simp only [Finset.mem_map_equiv, Fintype.mem_piFinset, Finset.mem_product]
      refine ⟨fun h => ⟨hEi b μ ▸ h i, fun u => hEu b μ u ▸ h u⟩, fun h w => ?_⟩
      by_cases hw : w = i
      · subst hw; rw [hEi]; exact h.1
      · rw [hEu b μ ⟨w, hw⟩]; exact h.2 _
    calc _ = ∑ p ∈ (Fintype.piFinset fun _ : W => nonFixed R).map E.toEmbedding,
          (∏ u, q u (E.symm p u)) * edgeProd G K hK (E.symm p) *
            ∏ u, L u (E.symm p u) := by simp [Finset.sum_map]
      _ = _ := by
        rw [hsum, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun μ _ => ?_
        simp only [step _ μ L, ← Finset.mul_sum, L', Finset.prod_mul_distrib, hone L₁]
        simp only [hL₁]
        ring

/-- **Vanishing of principal parts on a tree**: the sum over all colourings, less the sum of the
constants over the colourings without fixed colours, has order at least one. -/
theorem poleOrderGE_treeSum_sub (G : SimpleGraph W) [DecidableRel G.Adj] (hG : G.IsTree)
    (q : W → R → ℂ) (hq : ∀ v a, q v (-a) = q v a) (K : R → R → ℂ) (hK : ∀ a b, K a b = K b a)
    (hKneg : ∀ a b, K (-a) (-b) = K a b) (A : W → R → (V → ℂ) → ℂ) (L : W → R → ℂ)
    (hA : IsAdmissible G A L) :
    PoleOrderGE 1 fun x =>
      (∑ μ : W → R, (∏ v, q v (μ v)) * edgeProd G K hK μ * ∏ v, A v (μ v) x) -
        ∑ μ ∈ Fintype.piFinset fun _ => nonFixed R,
          (∏ v, q v (μ v)) * edgeProd G K hK μ * ∏ v, L v (μ v) :=
  poleOrderGE_treeSum_sub_of_card _ rfl G hG q hq K hK hKneg A L hA

end Plumbing
