/-
The integrand of a graph with an edge cut into the coordinates of two representatives.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PairList

/-!
# An edge cut into two forms of total degree of a propagator

If the forms of `r` and `r'` have together the degree of a propagator, then the integrand of a
graph with one edge cut into these two coordinates is, up to the sign of the degree of the first
form, that of the graph with the propagator on this edge replaced by the product of the two forms.

## Main definitions

* `QuantisationTheory.BVBFV.pairTerm`: the graph with the product of the two forms on one edge.

## Main results

* `QuantisationTheory.BVBFV.graphIntegrand_pairGraph`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ} {τ : Fin k → V.Monomial}
  {l : List (G.variables ι).Point} {j : ι} {r r' : G.Res}
  {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} {g g' : HalfEdge V G τ l}

/-- The product of the factors of a graph with the product of the forms of `r` and `r'` in place
of the factor at the slot `i` of the edge from `g` to `g'`, with the sign of the graph and that of
the first form. -/
def pairTerm (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (i : Fin (graphSlots V G τ l P).length) (g g' : HalfEdge V G τ l) (r r' : G.Res)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) : ℂ :=
  (((graphSign P * ((G.deg r : ℤ) + 1).negOnePow : ℤˣ) : ℤ) : ℂ) *
    (wedgeValue (((graphSlots V G τ l P).map (slotHom P x y)).set i
      ⟨n, wedgeForm n [cutFormA x y g r, cutFormB x y g' r']⟩) w : ℂ)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The slots in two steps. -/
theorem slotTransport_cutSlot (s : GraphSlot V G τ l) :
    slotTransport V (boundaryPositions_cutToPair (r' := r')) block_cutToPair τ (cutSlot V j r s) =
      pairSlot V j r r' s := by
  rcases s with (v | b) | h
  · rfl
  · rfl
  · exact congrArg Sum.inr (relabel_cutRelabel h)

variable (hP : IsGraph V G τ l P) (hg : P g = Sum.inl g') (hgA : g.field = Sum.inl j)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hP hg hgA in
/-- **The integrand with an edge cut into two forms.** -/
theorem graphIntegrand_pairGraph (hdeg : ∀ r, G.deg r ≤ n + 1) (hr : G.deg r' = G.deg r + 1)
    (i : Fin (graphSlots V G τ l P).length) (hi : (graphSlots V G τ l P).get i = Sum.inr g)
    (x : Fin k → M) (y : Fin (boundaryCount G (pairList l j r r')) → N)
    (w : Fin (k * (n + 1) + boundaryCount G (pairList l j r r') * n) →
      ConfigurationVector n k (boundaryCount G (pairList l j r r'))) :
    graphIntegrand V G τ (pairList l j r r') (pairGraph P g g' j r r') x y w =
      pairTerm P i g g' r r' x
        (y ∘ Fin.cast (boundaryCount_relabel boundaryPositions_pairList).symm)
        (configurationCast n k (boundaryCount_relabel boundaryPositions_pairList) ∘ w ∘
          Fin.cast (by rw [boundaryCount_relabel boundaryPositions_pairList])) := by
  obtain ⟨hg', hfg', hne⟩ := cut_partner hP hg hgA
  obtain ⟨hap₁, hap₀, hap⟩ := pairGraph_apply (j := j) (r := r) (r' := r') (P := P) hne
  set hc := boundaryCount_relabel
    (boundaryPositions_pairList (G := G) (l := l) (j := j) (r := r) (r' := r'))
  set P' := pairGraph P g g' j r r' with hP'def
  have hP' : IsGraph V G τ (pairList l j r r') P' :=
    isGraph_pairGraph (isCuttable_of_isGraph hP hg hgA)
  set pre := (graphSlots V G τ l P).take i.1 with hpre
  set post := (graphSlots V G τ l P).drop (i.1 + 1) with hpost
  have hsplit : graphSlots V G τ l P = pre ++ Sum.inr g :: post := by
    rw [← hi, hpre, hpost, List.get_eq_getElem, ← List.drop_eq_getElem_cons i.2,
      List.take_append_drop]
  have hs' : ∀ s ∈ pre ++ post, ∀ h, s = Sum.inr h →
      P' (pairRelabel V j r r' h) = Sum.map (pairRelabel V j r r')
        (fun a => (a.succ.succ : Fin (pairList l j r r').length)) (P h) :=
    fun s hs h he => hap h
      (fun e => (ne_of_mem_cut hP hg hgA hsplit hs).1 (he.trans (congrArg Sum.inr e)))
      fun e => (ne_of_mem_cut hP hg hgA hsplit hs).2 (he.trans (congrArg Sum.inr e))
  set L := pre.map (pairSlot V j r r') ++ pairSlot V j r r' (Sum.inr g) ::
    pairSlot V j r r' (Sum.inr g') :: post.map (pairSlot V j r r') with hL
  -- the order of the factors
  set T := slotTransport V (boundaryPositions_cutToPair (l := l) (j := j) (r := r) (r' := r'))
    block_cutToPair τ
  have hLT : L = (pre.map (cutSlot V j r) ++ cutSlot V j r (Sum.inr g) ::
      cutSlot V j r (Sum.inr g') :: post.map (cutSlot V j r)).map T := by
    simp only [L, T, List.map_append, List.map_cons, List.map_map, Function.comp_def,
      slotTransport_cutSlot]
  set key := slotKey fun h => HalfEdge.rank P ((pairRelabel V j r r').symm h) with hkey
  have hperm : L.Perm (graphSlots V G τ (pairList l j r r') P') := by
    rw [hLT, hP'def, pairGraph, cutToPair, graphSlots_graphTransport]
    exact (cutSlots_perm hP hg hgA hsplit).map _
  have hkeyT : ∀ s, key (T s) = cutKey P j r s := fun s => by
    rcases s with (v | b) | h
    · rfl
    · rfl
    · obtain ⟨h, rfl⟩ := (cutRelabel V j r).surjective h
      show HalfEdge.rank P ((pairRelabel V j r r').symm (relabel V _ _ τ (cutRelabel V j r h))) =
        HalfEdge.rank P ((cutRelabel V j r).symm (cutRelabel V j r h))
      rw [relabel_cutRelabel, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hpair : (L.flatMap (slotBlock P')).Pairwise fun s s' => key s < key s' := by
    have hblk : ∀ s, slotBlock P' (T s) = (slotBlock (cutGraph P g g' j r) s).map T := fun s =>
      slotBlock_slotTransport boundaryPositions_cutToPair block_cutToPair s
        fun h _ => graphTransport_apply _ _ (cutGraph P g g' j r) h
    rw [hLT, List.flatMap_map, List.flatMap_congr fun s _ => hblk s, ← List.map_flatMap,
      List.pairwise_map]
    simp only [hkeyT]
    exact pairwise_cutSlots hP hg hgA hsplit
  have hsort : sortingSign (keyed slotItemDegree key (actionSlots V G τ (pairList l j r r'))) =
      sortingSign (actionOrder V G τ l (HalfEdge.rank P)) := by
    rw [hkey, ← actionOrder_eq_keyed,
      actionOrder_relabel boundaryPositions_pairList block_pairList]
    congr 2
    funext h
    exact congrArg (HalfEdge.rank P) ((pairRelabel V j r r').symm_apply_apply h)
  -- the data of the two products
  let φ : ℤ × Option (ℤ × ℕ) → ℤ × Option (ℤ × ℕ) :=
    fun d => (d.1, d.2.map fun p => (p.1, p.2 + 2))
  have hdata : ∀ s ∈ pre ++ post, slotData P' (pairSlot V j r r' s) = φ (slotData P s) :=
    fun s hs => by
      rw [slotData_relabel _ _ s (hs' s hs) fun a _ => rfl]
      simp [φ, slotData, Function.comp_def]
  have hdata₁ : slotData P' (pairSlot V j r r' (Sum.inr g)) =
      ((G.deg r : ℤ), some (1 - (G.deg r : ℤ), 1)) := by
    simp only [slotData, pairSlot, slotTransport, Sum.map_inr, slotDegree, slotPosition]
    rw [hap₁]
    rfl
  have hdata₀ : slotData P' (pairSlot V j r r' (Sum.inr g')) =
      (((n + 1 - G.deg r' : ℕ) : ℤ), some ((G.deg r' : ℤ) - 2, 0)) := by
    simp only [slotData, pairSlot, slotTransport, Sum.map_inr, slotDegree, slotPosition]
    rw [hap₀]
    rfl
  have hdataP : slotData P (Sum.inr g) = ((n : ℤ), none) := by
    simp [slotData, slotDegree, slotPosition, hg, insertionDegree]
  set D := configurationDimension n k (boundaryCount G l)
  have hdim : k * (n + 1) + boundaryCount G (pairList l j r r') * n = D := by rw [hc]
  have hle := hdeg r'
  have hsign : parameterSign (L.map (slotFactor P' x y))
      (k * (n + 1) + boundaryCount G (pairList l j r r') * n) =
      ((G.deg r : ℤ) + 1).negOnePow * dataSign D ((graphSlots V G τ l P).map (slotData P)) := by
    rw [parameterSign_eq_dataSign, hdim, hsplit, List.map_map,
      show factorData ∘ slotFactor P' x y = slotData P' from rfl]
    simp only [hL, List.map_append, List.map_cons, List.map_map]
    rw [List.map_congr_left (l := pre) (f := slotData P' ∘ pairSlot V j r r')
        fun s hs => hdata s (List.mem_append_left _ hs),
      List.map_congr_left (l := post) (f := slotData P' ∘ pairSlot V j r r')
        fun s hs => hdata s (List.mem_append_right _ hs), hdata₁, hdata₀, hdataP,
      dataSign_insert_pair _ _ _ _ _ _ _ ?_]
    · have hmerge : dataSign D ((pre.map fun s => φ (slotData P s)) ++
          ((G.deg r : ℤ) + ((n + 1 - G.deg r' : ℕ) : ℤ), none) ::
            post.map fun s => φ (slotData P s)) =
            dataSign D (pre.map (slotData P) ++ ((n : ℤ), none) :: post.map (slotData P)) := by
        rw [← dataSign_map_key (D : ℤ) (· + 2) (fun a b h => Nat.add_lt_add_right h 2)
          (pre.map (slotData P) ++ ((n : ℤ), none) :: post.map (slotData P))]
        congr 1
        simp [φ, hr, Function.comp_def]
        omega
      rw [hmerge]
      congr 1
      refine (Int.negOnePow_eq_iff _ _).mpr ?_
      rw [hr]
      push_cast
      exact ⟨-1, by ring⟩
    · intro p hp
      obtain ⟨d, hd, hdp⟩ := List.mem_filterMap.mp hp
      rw [← List.map_append] at hd
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hd
      simp only [φ] at hdp
      obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hdp
      exact Nat.le_add_left 2 _
  -- the two products
  set y₀ := y ∘ Fin.cast hc.symm
  have hforms : (L.map (slotFactor P' x y)).map Prod.fst =
      (pre.map fun s => (slotHom P x y₀ s).comp (configurationCast n k hc)) ++
        (cutFormA x y₀ g r).comp (configurationCast n k hc) ::
        (cutFormB x y₀ g' r').comp (configurationCast n k hc) ::
        post.map fun s => (slotHom P x y₀ s).comp (configurationCast n k hc) := by
    rw [List.map_map, show Prod.fst ∘ slotFactor P' x y = slotHom P' x y from rfl]
    simp only [hL, List.map_append, List.map_cons, List.map_map]
    congr 1
    · exact List.map_congr_left fun s hs => slotHom_relabel _ _ (block_eq_none_of_isGraph hP) s
        (hs' s (List.mem_append_left _ hs)) (fun a _ => rfl) x y
    congr 1
    · rw [show pairSlot V j r r' (Sum.inr g) = Sum.inr (pairRelabel V j r r' g) from rfl,
        slotHom_leaf (P := P') hap₁ rfl,
        residualForm_congr (l := cutList l j r) (l' := pairList l j r r') (a := Fin.succ 0)
          (a' := Fin.succ 0) rfl,
        residualForm_cutList_one]
      rcases g with q | q <;> rfl
    congr 1
    · rw [show pairSlot V j r r' (Sum.inr g') = Sum.inr (pairRelabel V j r r' g') from rfl,
        slotHom_leaf (P := P') hap₀ rfl,
        residualForm_congr (l := cutList l j r') (l' := pairList l j r r')
            (a := ⟨0, Nat.succ_pos _⟩)
          (a' := 0) rfl]
      refine (congrArg (fun a : HomForm _ => a.comp _) (residualForm_cutList_zero j r' _)).trans ?_
      rcases g' with q | q <;> rfl
    · exact List.map_congr_left fun s hs => slotHom_relabel _ _ (block_eq_none_of_isGraph hP) s
        (hs' s (List.mem_append_right _ hs)) (fun a _ => rfl) x y
  have hQ : (cutFormA x y₀ g r).1 + (cutFormB x y₀ g' r').1 = n := by
    show G.deg r + (n + 1 - G.deg r') = n
    omega
  have hwedge : wedgeValue ((L.map (slotFactor P' x y)).map Prod.fst) w =
      wedgeValue (((graphSlots V G τ l P).map (slotHom P x y₀)).set i
        ⟨n, wedgeForm n [cutFormA x y₀ g r, cutFormB x y₀ g' r']⟩)
        (configurationCast n k hc ∘ w ∘ Fin.cast (by rw [hc])) := by
    have hlist : ((graphSlots V G τ l P).map (slotHom P x y₀)).set i.1
        ⟨n, wedgeForm n [cutFormA x y₀ g r, cutFormB x y₀ g' r']⟩ =
        pre.map (slotHom P x y₀) ++
          ⟨n, wedgeForm n [cutFormA x y₀ g r, cutFormB x y₀ g' r']⟩ ::
            post.map (slotHom P x y₀) := by
      refine (congrArg (fun T => (List.map (slotHom P x y₀) T).set i.1
        ⟨n, wedgeForm n [cutFormA x y₀ g r, cutFormB x y₀ g' r']⟩) hsplit).trans ?_
      rw [List.map_append, List.map_cons, List.set_append, if_neg (by simp [pre]),
        List.length_map, show i.1 - pre.length = 0 by simp [pre], List.set_cons_zero]
    rw [hforms, hlist, ← wedgeValue_merge _ _ _ _ hQ,
      wedgeValue_congr_cast _ (show k * (n + 1) + boundaryCount G l * n =
        k * (n + 1) + boundaryCount G (pairList l j r r') * n by rw [hc]) w,
      ← wedgeValue_map_comp, List.map_append, List.map_cons, List.map_cons, List.map_map,
      List.map_map]
    rfl
  rw [graphIntegrand_eq_ofReal,
    graphIntegrand_eq_signedProduct hP' hdeg key hperm hpair x y w _, hsort, signedProduct,
    hsign, hwedge, pairTerm]
  simp only [signValue, graphSign, Units.val_mul, Int.cast_mul, Complex.ofReal_mul,
    Complex.ofReal_intCast]
  ring

end QuantisationTheory.BVBFV
