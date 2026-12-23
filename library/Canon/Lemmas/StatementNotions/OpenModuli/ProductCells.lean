/-
Products of cells of posets.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.GluedCells

/-!
# Products of cells

A cell over `b` is a chain all of whose simplices begin with `b`, while those of its boundary do
not. So the product of a cell over `b` and a cell over `b'` is a cell over `(b, b')`.

## Main definitions

* `StatementNotions.OpenModuli.nervePairing`: the pairing of the nerves of two posets by a monotone
  map of pairs.
* `StatementNotions.OpenModuli.startPart`: the simplices of a chain with a given first vertex.

## Main results

* `StatementNotions.OpenModuli.isCell_iff`: cells in terms of first vertices.
* `StatementNotions.OpenModuli.IsCell.cross`: products of cells.
-/

open CategoryTheory Simplicial ChainFactorization Opposite Set

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet Finsupp EilenbergZilber

variable {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-- The pairing of the nerves of two posets by a monotone map of pairs. -/
def nervePairing (f : P × Q →o R) :
    OrientedPairing (ofSSet (nerve P)) (ofSSet (nerve Q)) (ofSSet (nerve R)) where
  toFun _ σ τ := (f.monotone.comp (σ.monotone.prodMk τ.monotone)).functor
  map_toFun _ _ _ := rfl
  reverse_left _ _ _ := rfl
  reverse_right _ _ _ := rfl
  degree_toFun _ _ _ := rfl

variable {K : Type u} [Field K]

variable (K) in
/-- The part of a chain that consists of the simplices with first vertex `a`. -/
def startPart (a : P) : (ofSSet (nerve P)).Chains K 0 →ₗ[K] (ofSSet (nerve P)).Chains K 0 :=
  open Classical in
  lift (fun n σ => if σ.obj 0 = a then chain K 0 (X := ofSSet (nerve P)) σ else 0)
    (fun n σ => by rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul])
    fun n σ h => by rw [chain_degenerate h, ite_self]

open Classical in
/-- A simplex with or without the given first vertex. -/
theorem startPart_chain (a : P) {n : ℕ} (σ : (nerve P) _⦋n⦌) :
    startPart K a (chain K 0 (X := ofSSet (nerve P)) σ) =
      if σ.obj 0 = a then chain K 0 (X := ofSSet (nerve P)) σ else 0 := by
  rw [startPart, lift_chain]

/-- The lists that begin with `a`. -/
theorem toLists_startPart (a : P) (x : (ofSSet (nerve P)).Chains K 0) :
    toLists K (startPart K a x) = listCone K a (listTail K a (toLists K x)) := by
  refine LinearMap.congr_fun (f := toLists K ∘ₗ startPart K a)
    (g := listCone K a ∘ₗ listTail K a ∘ₗ toLists K) ((chainBasis K (nerve P)).ext fun s => ?_) x
  obtain ⟨n, σ, hσ⟩ := s
  rw [chainBasis_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    startPart_chain, toLists_chain K hσ, List.ofFn_succ, ← listCone_single]
  split_ifs with h
  · rw [h, listTail_listCone, ← h, listCone_single, toLists_chain K hσ, List.ofFn_succ]
  · rw [listTail_listCone_of_ne h, map_zero, map_zero]

variable {f : P × Q →o R}

open Classical in
/-- The first vertex of a term of the product of two simplices. -/
theorem startPart_term (hf : Function.Injective f) (a : P) (a' : Q) {p q n : ℕ}
    (σ : (nerve P) _⦋p⦌) (τ : (nerve Q) _⦋q⦌) (S : Finset ℕ) :
    startPart K (f (a, a')) (chain K 0 ((nervePairing f).term n σ τ S)) =
      if σ.obj 0 = a ∧ τ.obj 0 = a' then chain K 0 ((nervePairing f).term n σ τ S) else 0 := by
  have h : ((nervePairing f).term n σ τ S : (nerve R) _⦋n⦌).obj 0 = f (σ.obj 0, τ.obj 0) := by
    refine congrArg f (Prod.ext (congrArg σ.obj (Fin.ext ?_)) (congrArg τ.obj (Fin.ext ?_)))
    · exact (congrArg (min · p) (Nat.le_zero.1 (EZ.lv_le S 0))).trans (Nat.zero_min p)
    · exact (congrArg (min · q) (Nat.zero_sub _)).trans (Nat.zero_min q)
  refine (startPart_chain _ _).trans (if_congr ?_ rfl rfl)
  rw [h, hf.eq_iff, Prod.mk.injEq]

/-- The first vertices of a product. -/
theorem startPart_cross (hf : Function.Injective f) (a : P) (a' : Q)
    (x : (ofSSet (nerve P)).Chains K 0) (x' : (ofSSet (nerve Q)).Chains K 0) :
    startPart K (f (a, a')) ((nervePairing f).cross K 0 x x') =
      (nervePairing f).cross K 0 (startPart K a x) (startPart K a' x') := by
  refine LinearMap.congr_fun (f := startPart K (f (a, a')) ∘ₗ (nervePairing f).cross K 0 x)
    (g := (nervePairing f).cross K 0 (startPart K a x) ∘ₗ startPart K a')
    (chains_ext fun {q} τ => ?_) x'
  refine LinearMap.congr_fun
    (f := startPart K (f (a, a')) ∘ₗ ((nervePairing f).cross K 0).flip (chain K 0 τ))
    (g := ((nervePairing f).cross K 0).flip (startPart K a' (chain K 0 τ)) ∘ₗ startPart K a)
    (chains_ext fun {p} σ => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [startPart_chain, startPart_chain, OrientedPairing.cross_chain, OrientedPairing.shuffle,
    map_smul, map_sum]
  simp only [map_smul, startPart_term hf]
  by_cases h1 : σ.obj 0 = a
  · by_cases h2 : τ.obj 0 = a'
    · simp only [h1, h2, and_self, if_true]
      rw [OrientedPairing.cross_chain, OrientedPairing.shuffle]
    · simp [h2]
  · simp [h1]

/-- The lists of homogeneous chains. -/
theorem toLists_mem_supported {n : ℕ} {x : (ofSSet (nerve P)).Chains K 0}
    (hx : x ∈ (ofSSet (nerve P)).ofDegree K 0 n) :
    toLists K x ∈ supported K K {σ | σ.length = n + 1} :=
  mem_of_mem_ofDegree _ _ (fun m σ h => by
    obtain rfl : m = n := by simpa using h
    by_cases hσ : σ ∈ (nerve P).degenerate m
    · rw [chain_degenerate hσ, map_zero]
      exact zero_mem _
    · rw [toLists_chain K hσ]
      exact single_mem_supported K _ List.length_ofFn) hx

/-- Homogeneous chains are recognised by their lists. -/
theorem mem_ofDegree_of_toLists {n : ℕ} {x : (ofSSet (nerve P)).Chains K 0}
    (hx : toLists K x ∈ supported K K {σ | σ.length = n + 1}) :
    x ∈ (ofSSet (nerve P)).ofDegree K 0 n := by
  rw [← (chainBasis K (nerve P)).linearCombination_repr x, linearCombination_apply]
  refine sum_mem fun s hs => Submodule.smul_mem _ _ ?_
  have h0 : toLists K x (vertices s) ≠ 0 := by
    rw [toLists_vertices]
    exact mem_support_iff.1 hs
  have h : (vertices s).length = n + 1 := (mem_supported K _).1 hx (mem_support_iff.2 h0)
  obtain ⟨m, σ⟩ := s
  obtain rfl : m = n := Nat.succ_injective (List.length_ofFn.symm.trans h)
  have h1 := chain_mem (K := K) (d := 0) (X := ofSSet (nerve P)) σ.1
  rw [zero_mul, add_zero] at h1
  rw [chainBasis_apply]
  exact h1

/-- Simplices have one first vertex: the same one. -/
theorem startPart_startPart (a : P) (x : (ofSSet (nerve P)).Chains K 0) :
    startPart K a (startPart K a x) = startPart K a x := toLists_injective K (by
  rw [toLists_startPart, toLists_startPart, listTail_listCone])

/-- Simplices have one first vertex: different ones. -/
theorem startPart_startPart_of_ne {a b : P} (h : a ≠ b) (x : (ofSSet (nerve P)).Chains K 0) :
    startPart K a (startPart K b x) = 0 := toLists_injective K (by
  rw [toLists_startPart, toLists_startPart, listTail_listCone_of_ne h.symm, map_zero, map_zero])

/-- A chain with simplices that begin with `b` has a list that does. -/
theorem exists_toLists_cons_ne_zero {b : P} {x : (ofSSet (nerve P)).Chains K 0}
    (h : startPart K b x ≠ 0) : ∃ τ, toLists K x (b :: τ) ≠ 0 := by
  by_contra! h'
  refine h (toLists_injective K ?_)
  rw [toLists_startPart, show listTail K b (toLists K x) = 0 from Finsupp.ext h', map_zero,
    map_zero]

/-- The simplices with a given first vertex of a homogeneous chain. -/
theorem startPart_mem {a : P} {m : ℤ} {x : (ofSSet (nerve P)).Chains K 0}
    (hx : x ∈ (ofSSet (nerve P)).ofDegree K 0 m) :
    startPart K a x ∈ (ofSSet (nerve P)).ofDegree K 0 m :=
  mem_of_mem_ofDegree _ _ (fun n σ hm => by
    rw [startPart_chain]
    split_ifs
    exacts [hm ▸ chain_mem σ, zero_mem _]) hx

/-- A product with a vertex. -/
theorem nervePairing_cross_vertex (b : P) (x' : (ofSSet (nerve Q)).Chains K 0) :
    (nervePairing f).cross K 0 (chain K 0 (X := ofSSet (nerve P)) (n := 0)
        (ComposableArrows.mk₀ b)) x' =
      (homOfSSet (nerveMap (f.monotone.comp (monotone_const (c := b).prodMk
        monotone_id)).functor)).mapChains K 0 x' := by
  refine LinearMap.congr_fun (chains_ext fun {q} τ => ?_) x'
  rw [Hom.mapChains_chain]
  exact (nervePairing f).cross_vertex_left _ rfl τ (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0)

/-- Products of chains that begin with one vertex are not zero. -/
theorem cross_ne_zero (hf : ∀ a b, f a ≤ f b → a ≤ b) {b : P} {b' : Q} {n : ℕ}
    {x : (ofSSet (nerve P)).Chains K 0} {x' : (ofSSet (nerve Q)).Chains K 0}
    (hn : x ∈ (ofSSet (nerve P)).ofDegree K 0 n) (hb : startPart K b x = x) (h0 : x ≠ 0)
    (hb' : startPart K b' x' = x') (h0' : x' ≠ 0) : (nervePairing f).cross K 0 x x' ≠ 0 := by
  have hf' : Function.Injective f := fun a b h => (hf _ _ h.le).antisymm (hf _ _ h.ge)
  induction n generalizing b x with
  | zero =>
    obtain ⟨k, hk⟩ : ∃ k : K, listTail K b (toLists K x) = single [] k := by
      refine ⟨_, support_subset_singleton.1 fun τ hτ => Finset.mem_singleton.2 ?_⟩
      rw [mem_support_iff, listTail_apply, ← mem_support_iff] at hτ
      exact List.length_eq_zero_iff.1 (Nat.succ_injective
        ((mem_supported K _).1 (toLists_mem_supported hn) hτ))
    obtain rfl : x = k • chain K 0 (X := ofSSet (nerve P)) (n := 0) (ComposableArrows.mk₀ b) :=
      toLists_injective K (by
        have h1 := toLists_chain K (σ := (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌))
          (SSet.nondegenerate_zero _ ▸ trivial)
        rw [← hb, toLists_startPart, hk, listCone_single, map_smul, h1, smul_single, smul_eq_mul,
          mul_one]
        rfl)
    rw [map_smul, LinearMap.smul_apply, nervePairing_cross_vertex]
    refine smul_ne_zero (fun h => h0 (by rw [h, zero_smul])) fun h => h0' (toLists_injective K ?_)
    have hg : Function.Injective fun q : Q => f (b, q) := fun q q' h => congrArg Prod.snd (hf' h)
    have h1 := toLists_mapChains (K := K) (f := fun q : Q => f (b, q)) (fun q q' h =>
      (f.monotone (Prod.mk_le_mk.2 ⟨le_rfl, h.le⟩)).lt_of_ne (hg.ne h.ne)) x'
    rw [map_zero]
    refine mapDomain_injective (List.map_injective_iff.2 hg) ?_
    rw [← lmapDomain_apply K K, ← h1, mapDomain_zero]
    exact (congrArg _ h).trans (map_zero _)
  | succ n ih =>
    obtain ⟨τ, hτ⟩ := exists_toLists_cons_ne_zero (hb.symm ▸ h0)
    obtain ⟨c, τ, rfl⟩ : ∃ c σ, τ = c :: σ := List.exists_cons_of_length_eq_add_one
      (Nat.succ_injective ((mem_supported K _).1 (toLists_mem_supported hn) (mem_support_iff.2 hτ)))
    have hbc : b ≠ c := ((List.pairwise_cons.1 ((mem_supported K _).1 (toLists_mem K x)
      (mem_support_iff.2 hτ)).1).1 c List.mem_cons_self).ne
    have h1 : startPart K c (boundary K 0 _ x) ≠ 0 := fun h => hτ (by
      have h2 := congrArg (listTail K c) (listBoundary_toLists K x)
      rw [map_add, listTail_single_nil, add_zero, ← listTail_listCone c (listTail K c (toLists K
        (boundary K 0 _ x))), ← toLists_startPart, h, map_zero, map_zero, ← hb, toLists_startPart,
        listBoundary_listCone, map_sub, listTail_listCone_of_ne hbc, sub_zero] at h2
      exact DFunLike.congr_fun h2 τ)
    intro h
    have h2 := (nervePairing f).boundary_cross hn x'
    rw [h, map_zero] at h2
    have h3 := congrArg (startPart K (f (c, b'))) h2
    rw [map_zero, map_add, map_smul, startPart_cross hf', startPart_cross hf', ← hb,
      startPart_startPart_of_ne hbc.symm, map_zero, LinearMap.zero_apply, smul_zero, add_zero, hb,
      hb'] at h3
    have h4 := startPart_mem (a := c) (boundary_mem hn)
    rw [Nat.cast_succ, add_sub_cancel_right] at h4
    exact ih h4 (startPart_startPart c _) h1 h3.symm

variable {dim : P → ℕ} {dim' : Q → ℕ} {dimR : R → ℕ}

/-- **Cells in terms of chains**: all simplices begin with `b`, and none of the boundary does. -/
theorem isCell_iff {b : P} {x : (ofSSet (nerve P)).Chains K 0} : IsCell dim b x ↔
    x ≠ 0 ∧ startPart K b x = x ∧ startPart K b (boundary K 0 _ x) = 0 ∧
      x ∈ (ofSSet (nerve P)).ofDegree K 0 (dim b) := by
  have hb {y : List P →₀ K} (hy : y ∈ chainsOn K (Ioi b)) : listTail K b y = 0 :=
    listTail_eq_zero hy (lt_irrefl b)
  have h := congrArg (listTail K b) (listBoundary_toLists K x)
  rw [map_add, listTail_single_nil, add_zero] at h
  refine and_congr_right fun h0 => ⟨fun ⟨y, hy, hxy⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := mem_linkCycles.1 hy
    rw [hxy, listBoundary_listCone, h3, map_zero, sub_zero, hb h1] at h
    refine ⟨toLists_injective K ?_, toLists_injective K ?_, mem_ofDegree_of_toLists ?_⟩
    · rw [toLists_startPart, hxy, listTail_listCone]
    · rw [toLists_startPart, ← h, map_zero, map_zero]
    · rw [hxy]
      exact listCone_mem_supported (p := fun n => n = dim b) (q := fun n => n = dim b + 1)
        (fun n hn => congrArg (· + 1) hn) b h2
  · have hx := (toLists_startPart b x).symm.trans (congrArg _ h1)
    have hy {τ} (hτ : τ ∈ (listTail K b (toLists K x)).support) :
        b :: τ ∈ (toLists K x).support := by
      rwa [mem_support_iff, listTail_apply, ← mem_support_iff] at hτ
    have hy' : listTail K b (toLists K x) ∈ chainsOn K (Ioi b) := (mem_supported K _).2 fun τ hτ =>
      (List.pairwise_cons.1 ((mem_supported K _).1 (toLists_mem K x) (hy hτ)).1).symm
    refine ⟨_, mem_linkCycles.2 ⟨hy', (mem_supported K _).2 fun τ hτ => Nat.succ_injective
      ((mem_supported K _).1 (toLists_mem_supported h3) (hy hτ)), ?_⟩, hx.symm⟩
    have h4 := toLists_startPart b (boundary K 0 _ x)
    rw [h2, map_zero, ← h, ← hx, listBoundary_listCone, map_sub, listTail_listCone, hb hy',
      zero_sub, map_neg] at h4
    rw [← listTail_listCone b (listBoundary K _), neg_eq_zero.1 h4.symm, map_zero]

/-- Chains of pairs are not longer than the sum of the dimensions. -/
theorem HasSphericalLinks.length_le_add (h : HasSphericalLinks K dim)
    (h' : HasSphericalLinks K dim') {σ : List (P × Q)} (hσ : σ.Pairwise (· < ·)) {b : P × Q}
    (hb : ∀ x ∈ σ, b < x) : σ.length ≤ dim b.1 + dim' b.2 := by
  induction σ generalizing b with
  | nil => exact Nat.zero_le _
  | cons x σ ih =>
    rw [List.pairwise_cons] at hσ
    refine (ih hσ.2 hσ.1).trans_lt ?_
    rcases Prod.lt_iff.1 (hb x List.mem_cons_self) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact add_lt_add_of_lt_of_le (h.dim_lt h1) (h2.eq_or_lt.elim (fun e => e ▸ le_rfl)
        fun h2 => (h'.dim_lt h2).le)
    · exact add_lt_add_of_le_of_lt (h1.eq_or_lt.elim (fun e => e ▸ le_rfl)
        fun h1 => (h.dim_lt h1).le) (h'.dim_lt h2)

/-- **The product of a cell over `b` and a cell over `b'`** is a cell over `(b, b')`. -/
theorem IsCell.cross (h : HasSphericalLinks K dim) (h' : HasSphericalLinks K dim')
    (hR : HasSphericalLinks K dimR) (hf : ∀ a b, f a ≤ f b → a ≤ b) (hf' : IsUpperSet (range f))
    {b : P} {b' : Q} {x : (ofSSet (nerve P)).Chains K 0} {x' : (ofSSet (nerve Q)).Chains K 0}
    (hx : IsCell dim b x) (hx' : IsCell dim' b' x') :
    IsCell dimR (f (b, b')) ((nervePairing f).cross K 0 x x') := by
  obtain ⟨h0, h1, h2, h3⟩ := isCell_iff.1 hx
  obtain ⟨h0', h1', h2', h3'⟩ := isCell_iff.1 hx'
  have hf1 : Function.Injective f := fun a b h => (hf _ _ h.le).antisymm (hf _ _ h.ge)
  have hne := cross_ne_zero hf h3 h1 h0 h1' h0'
  have hs : startPart K (f (b, b')) ((nervePairing f).cross K 0 x x') =
      (nervePairing f).cross K 0 x x' := by
    rw [startPart_cross hf1, h1, h1']
  have hd := (nervePairing f).cross_mem h3 h3'
  refine isCell_iff.2 ⟨hne, hs, ?_, ?_⟩
  · rw [(nervePairing f).boundary_cross h3, map_add, map_smul, startPart_cross hf1,
      startPart_cross hf1, h2, h2', map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  · rw [← Nat.cast_add] at hd
    suffices e : dimR (f (b, b')) = dim b + dim' b' from e ▸ hd
    refine le_antisymm ?_ ?_
    · obtain ⟨σ, h4, h5, h6⟩ := hR.exists_length_eq (f (b, b'))
      obtain ⟨σ, rfl⟩ : σ ∈ range (List.map f) := by
        rw [range_list_map]
        exact fun x hx => hf' (h5 x hx).le ⟨_, rfl⟩
      have hf2 : ∀ {a b}, f a < f b → a < b := fun {a b} h =>
        (hf _ _ h.le).lt_of_ne fun e => h.ne (congrArg f e)
      rw [← h6, List.length_map]
      exact h.length_le_add h' ((List.pairwise_map.1 h4).imp hf2) fun x hx =>
        hf2 (h5 _ (List.mem_map_of_mem hx))
    · obtain ⟨τ, hτ⟩ := exists_toLists_cons_ne_zero (hs.symm ▸ hne)
      have h4 := List.pairwise_cons.1 ((mem_supported K _).1 (toLists_mem K _)
        (mem_support_iff.2 hτ)).1
      have h5 := (mem_supported K _).1 (toLists_mem_supported hd) (mem_support_iff.2 hτ)
      exact (Nat.succ_injective h5).ge.trans (hR.length_le h4.2 h4.1)

end StatementNotions.OpenModuli
