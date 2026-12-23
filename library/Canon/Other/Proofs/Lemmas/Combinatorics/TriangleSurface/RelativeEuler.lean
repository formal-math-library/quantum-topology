import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Euler

/-!
# The Euler characteristic of triangles relative to a graph

A nonempty graph of edges cuts a connected set of triangles, no edge in more than two of them,
into regions. The Euler characteristic of the whole is at most that of the graph plus the number
of regions, as each region has characteristic at most one relative to the graph.

## Main results

* `Canon.TriangleSurface.eulerChar_le_graph_add_card`
* `Canon.TriangleSurface.two_mul_card_vertices_sub_card`: the Euler characteristic of a graph
  from the numbers of edges at its vertices.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {T Z : Finset (Finset α)}

/-- An edge lies in two distinct triangles and no third: a chain without coboundary on it takes
the same value on both. -/
theorem eq_of_coboundary_apply_eq_zero (hd : ∀ e ∈ edges T, degree T e ≤ 2)
    {R : Finset α → ZMod 2} {e s t : Finset α} (he : e ∈ edges T) (hR : coboundary T R e = 0)
    (hs : s ∈ T) (ht : t ∈ T) (hes : e ⊆ s) (het : e ⊆ t) : R s = R t := by
  rcases eq_or_ne s t with rfl | hne
  · rfl
  have hsub : ({s, t} : Finset (Finset α)) ⊆ T.filter (e ⊆ ·) := by
    simp [insert_subset_iff, hs, ht, hes, het]
  have heq := eq_of_subset_of_card_le hsub ((hd e he).trans (card_pair hne).ge)
  rw [coboundary, ← heq, sum_pair hne] at hR
  exact CharTwo.add_eq_zero.1 hR

/-- **The Euler bound relative to a graph.** If `Z` is a nonempty graph of edges in a
connected set of triangles, and every triangle is reached from one of the triangles `col i`
without crossing `Z`, then the Euler characteristic is at most that of `Z` plus the
number of indices. -/
theorem eulerChar_le_graph_add_card (h3 : ∀ t ∈ T, t.card = 3)
    (hd : ∀ e ∈ edges T, degree T e ≤ 2) (hT : IsConnected T)
    (hZT : Z ⊆ edges T) (hne : Z.Nonempty) {ι : Type*} [Fintype ι] (col : ι → Finset α)
    (hcol : ∀ t ∈ T, ∃ i, Relation.ReflTransGen (Adj T (· ∉ Z)) (col i) t) :
    eulerChar T ≤ ((vertices Z).card : ℤ) - Z.card + Fintype.card ι := by
  classical
  set E := edges T \ Z
  set W := vertices T \ vertices Z
  let d₂ : (T → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
    { toFun := fun R e => ∑ t : T, if e.1 ⊆ t.1 then R t else 0
      map_add' := fun R S => by ext e; simp [← sum_add_distrib, ite_add_ite]
      map_smul' := fun c R => by ext e; simp [mul_sum] }
  let d₁ : (E → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2) :=
    { toFun := fun z v => ∑ e : E, if v.1 ∈ e.1 then z e else 0
      map_add' := fun R S => by ext v; simp [← sum_add_distrib, ite_add_ite]
      map_smul' := fun c R => by ext v; simp [mul_sum] }
  have hd₂ : ∀ (R : Finset α → ZMod 2) (e : E), d₂ (fun t => R t.1) e = coboundary T R e.1 := by
    intro R e
    simp only [d₂, LinearMap.coe_mk, AddHom.coe_mk, coboundary, sum_filter]
    exact (sum_subtype T (fun _ => Iff.rfl) (fun t => if e.1 ⊆ t then R t else 0)).symm
  have hext : ∀ R : T → ZMod 2, ∃ R' : Finset α → ZMod 2, R = fun t => R' t.1 := fun R =>
    ⟨fun t => if h : t ∈ T then R ⟨t, h⟩ else 0, funext fun t => by simp [t.2]⟩
  -- a function without coboundary off the graph is read from its values at the given triangles
  let at' : LinearMap.ker d₂ →ₗ[ZMod 2] (ι → ZMod 2) :=
    { toFun := fun R i => if h : col i ∈ T then R.1 ⟨col i, h⟩ else 0
      map_add' := fun R S => by ext i; dsimp only [Pi.add_apply]; split <;> simp
      map_smul' := fun c R => by ext i; dsimp only [Pi.smul_apply]; split <;> simp }
  have hker : Module.finrank (ZMod 2) (LinearMap.ker d₂) ≤ Fintype.card ι := by
    refine (LinearMap.finrank_le_finrank_of_injective (f := at') ?_).trans (by simp)
    rw [injective_iff_map_eq_zero]
    intro R hR
    obtain ⟨R', hR'⟩ := hext R.1
    refine Subtype.ext (funext fun t => ?_)
    obtain ⟨i, hi⟩ := hcol t.1 t.2
    have key : ∀ u, Relation.ReflTransGen (Adj T (· ∉ Z)) (col i) u → R' (col i) = R' u := by
      intro u hu
      induction hu with
      | refl => rfl
      | @tail u u' _ huu ih =>
        obtain ⟨hu, hu', e, he, heZ, heu, heu'⟩ := huu
        refine ih.trans (eq_of_coboundary_apply_eq_zero hd he ?_ hu hu' heu heu')
        rw [← hd₂ R' ⟨e, mem_sdiff.2 ⟨he, heZ⟩⟩, ← hR', LinearMap.mem_ker.1 R.2]
        rfl
    have hmem : col i ∈ T := by
      rcases hi.cases_head with h | ⟨u, hu, -⟩
      · exact h ▸ t.2
      · exact hu.1
    have h0 := congrFun hR i
    simp only [at', LinearMap.coe_mk, AddHom.coe_mk, dif_pos hmem, Pi.zero_apply] at h0
    rw [hR'] at h0 ⊢
    exact ((key t.1 hi).symm.trans h0 :)
  -- coboundaries are cycles relative to the graph
  have hle : LinearMap.range d₂ ≤ LinearMap.ker d₁ := by
    rintro _ ⟨R, rfl⟩
    obtain ⟨R', rfl⟩ := hext R
    rw [LinearMap.mem_ker]
    ext v
    have h := edgeSum_coboundary h3 R' v.1
    simp only [d₁, LinearMap.coe_mk, AddHom.coe_mk, hd₂, Pi.zero_apply]
    refine Eq.trans ?_ h
    rw [edgeSum]
    refine ((sum_subtype E (fun _ => Iff.rfl)
      fun e => if v.1 ∈ e then coboundary T R' e else 0).symm).trans ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [E, mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1,
      fun he => (mem_sdiff.1 v.2).2 (mem_vertices.2 ⟨e, he, h.2⟩)⟩, h.2⟩⟩
  -- every vertex off the graph is joined to the graph
  have hsurj : LinearMap.range d₁ = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun (ZMod 2) W).span_eq, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    let ind : α → W → ZMod 2 := fun a u => if u.1 = a then 1 else 0
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨z₀, hz₀⟩ : e₀.Nonempty := card_pos.1 (by rw [(mem_edges.1 (hZT he₀)).1]; norm_num)
    have hzero : ∀ a ∈ vertices Z, ind a = 0 := fun a ha => funext fun u =>
      if_neg fun (h : u.1 = a) => (mem_sdiff.1 u.2).2 (h ▸ ha)
    have hz : z₀ ∈ vertices T :=
      vertices_edges_subset (mem_vertices.2 ⟨e₀, hZT he₀, hz₀⟩)
    have h : ind v.1 ∈ LinearMap.range d₁ := by
      refine vertex_induction hT (P := fun a => ind a ∈ LinearMap.range d₁) ?_ hz
        (by rw [hzero z₀ (mem_vertices.2 ⟨e₀, he₀, hz₀⟩)]; exact zero_mem _) (mem_sdiff.1 v.2).1
      intro e he a ha c hc hPa
      rcases eq_or_ne a c with rfl | hac
      · exact hPa
      by_cases heZ : e ∈ Z
      · rw [hzero c (mem_vertices.2 ⟨e, heZ, hc⟩)]
        exact zero_mem _
      have hpair : e = {a, c} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hc])
        (by rw [(mem_edges.1 he).1, card_pair hac])).symm
      have hval : d₁ (Pi.single ⟨e, mem_sdiff.2 ⟨he, heZ⟩⟩ 1) = ind a + ind c := by
        funext u
        simp only [d₁, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ← ite_and,
          ind, Pi.add_apply]
        rw [sum_eq_single ⟨e, mem_sdiff.2 ⟨he, heZ⟩⟩ (fun b _ hb => by simp [hb]) (by simp)]
        rcases eq_or_ne u.1 a with h | h
        · rw [h]
          simp [ha, hac]
        · rcases eq_or_ne u.1 c with h' | h'
          · rw [h']
            simp [hc, hac.symm]
          · have : u.1 ∉ e := by rw [hpair]; simp [h, h']
            simp [this, h, h']
      have hadd : ind c = d₁ (Pi.single ⟨e, mem_sdiff.2 ⟨he, heZ⟩⟩ 1) + ind a := by
        rw [hval, add_right_comm, ZModModule.add_self, zero_add]
      rw [hadd]
      exact add_mem ⟨_, rfl⟩ hPa
    rwa [Pi.basisFun_apply, SetLike.mem_coe,
      show (Pi.single v 1 : W → ZMod 2) = ind v.1 from funext fun u => by
        simp only [ind, Pi.single_apply, Subtype.ext_iff]]
  have h1 := d₂.finrank_range_add_finrank_ker
  have h2 := d₁.finrank_range_add_finrank_ker
  have h4 := Submodule.finrank_mono hle
  rw [hsurj, finrank_top] at h2
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1 h2
  have hE : E.card + Z.card = (edges T).card := card_sdiff_add_card_eq_card hZT
  have hW : W.card + (vertices Z).card = (vertices T).card :=
    card_sdiff_add_card_eq_card ((biUnion_subset_biUnion_of_subset_left _ hZT).trans
      vertices_edges_subset)
  rw [eulerChar]
  omega

/-- Twice the Euler characteristic of a graph is the sum over its vertices of two less the number
of edges there. -/
theorem two_mul_card_vertices_sub_card (h : ∀ e ∈ Z, e.card = 2) :
    2 * (((vertices Z).card : ℤ) - Z.card) =
      ∑ v ∈ vertices Z, (2 - ((Z.filter (v ∈ ·)).card : ℤ)) := by
  have hsum : ∑ v ∈ vertices Z, (Z.filter (v ∈ ·)).card = 2 * Z.card := by
    simp only [card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    rw [sum_boole, ← h e he, Nat.cast_id]
    congr 1
    ext w
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hw => mem_vertices.2 ⟨e, he, hw⟩
  rw [sum_sub_distrib, ← Nat.cast_sum, hsum, sum_const, nsmul_eq_mul]
  push_cast
  ring

end Canon.TriangleSurface
