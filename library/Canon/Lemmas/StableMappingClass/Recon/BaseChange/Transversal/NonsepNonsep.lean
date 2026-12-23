/-
The corners of the fibre product of non-separating gluing with itself.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Smooth
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.SplitPieces
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.BaseChange
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.FamilyAtlases
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Nodes
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetLifts

/-!
# The corners of non-separating gluing

Besides the diagonal and the graph of the exchange of the two points, the fibre product of
non-separating gluing with itself consists of the curves with two nodes: one family for each genus
of the curve without them if it is connected, two for each split if it is not, as the second cut
has either order of its branches.

## Main definitions

* `StableMappingClass.Recon.CornerIndex`, `CornerSpace`: the families.
* `StableMappingClass.Recon.cornerFst`, `cornerSnd`: their two maps.
* `StableMappingClass.Recon.FamilyAtlases.cornerChart`: their atlases.
* `StableMappingClass.Recon.CornerTests M`: test germs in every open part of every family.

## Main results

* `exists_corner_of_glueNonsep_eq`: the families cover, beside the two graphs.
* `glueNonsep_cornerSnd`: the two ways round agree.
* `corner_eq_or_fixed`: over two nodes a point of the families is met twice only at a fixed point
  of the exchange.
-/

open Function Set Topology AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {g g' n : ℕ}

/-- The families of curves with two nodes: a loop, or a split with either order. -/
abbrev CornerIndex (g' n : ℕ) : Type :=
  {z : Fin g' // (z : ℕ) + 1 = g'} ⊕ LegSplit g' n 1 1 × Bool

variable (M : ModuliIntersectionData.{1})

/-- The exchange of the last two points. -/
abbrev exchangeLast (g' n : ℕ) : C(M.space g' (n + 2), M.space g' (n + 2)) :=
  (M.relabel (g := g') (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom

/-- Exchanging twice does nothing. -/
theorem exchangeLast_exchangeLast (x : M.space g' (n + 2)) :
    exchangeLast M g' n (exchangeLast M g' n x) = x := by
  have h := (M.relabel_mul g' (n + 2) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))
    (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).symm
  rw [Equiv.swap_mul_self, M.relabel_one] at h
  exact congrArg (fun f => f.hom x) h

/-- The space of a family. -/
def CornerSpace (g' n : ℕ) : CornerIndex g' n → Type 1
  | .inl z => M.space (z.1 : ℕ) (n + 2 + 2)
  | .inr (t, _) =>
    M.space t.genusFst (t.legs.card + 1 + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)

instance (i : CornerIndex g' n) : TopologicalSpace (CornerSpace M g' n i) :=
  match i with
  | .inl z => inferInstanceAs (TopologicalSpace (M.space (z.1 : ℕ) (n + 2 + 2)))
  | .inr (t, _) => inferInstanceAs (TopologicalSpace
      (M.space t.genusFst (t.legs.card + 1 + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)))

instance [∀ g n, T2Space (M.space g n)] (i : CornerIndex g' n) :
    T2Space (CornerSpace M g' n i) :=
  match i with
  | .inl z => inferInstanceAs (T2Space (M.space (z.1 : ℕ) (n + 2 + 2)))
  | .inr (t, _) => inferInstanceAs (T2Space
      (M.space t.genusFst (t.legs.card + 1 + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)))

instance [∀ g n, CompactSpace (M.space g n)] (i : CornerIndex g' n) :
    CompactSpace (CornerSpace M g' n i) :=
  match i with
  | .inl z => inferInstanceAs (CompactSpace (M.space (z.1 : ℕ) (n + 2 + 2)))
  | .inr (t, _) => inferInstanceAs (CompactSpace
      (M.space t.genusFst (t.legs.card + 1 + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)))

/-- The first cut of a point of a family. -/
def cornerFst (g' n : ℕ) : ∀ i, C(CornerSpace M g' n i, M.space g' (n + 2))
  | .inl z => (M.glueNonsep (n := n + 2) z.2).hom
  | .inr (t, _) => labelGlue M t.genus_eq (splitPair t.label)

/-- The second cut. -/
def cornerSnd (g' n : ℕ) : ∀ i, C(CornerSpace M g' n i, M.space g' (n + 2))
  | .inl z => (M.glueNonsep (n := n + 2) z.2).hom.comp
      (M.relabel (g := (z.1 : ℕ)) (pairExchange n)).hom
  | .inr (t, b) => (if b then exchangeLast M g' n else ContinuousMap.id _).comp
      ((labelGlue M t.genus_eq (splitPair t.label)).comp
        ((M.relabel (g := t.genusFst)
            (Equiv.swap (Fin.last t.legs.card).castSucc (Fin.last (t.legs.card + 1)))).hom.prodMap
          (M.relabel (g := t.genusSnd)
            (Equiv.swap (Fin.last t.legsᶜ.card).castSucc
              (Fin.last (t.legsᶜ.card + 1)))).hom))

variable {M} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (he : IsGluingHomeomorph M e)
include he

/-- The ends of the node may be exchanged. -/
theorem IsGluingHomeomorph.glueNonsep_exchangeLast (h : g' + 1 = g) (x : M.space g' (n + 2)) :
    M.glueNonsep (n := n) h (exchangeLast M g' n x) = M.glueNonsep (n := n) h x := by
  obtain ⟨C, hC⟩ := exists_isPresentedIn (M := M) (e := e) x
  refine ((he.presentedIn_glueNonsep (he.presentedIn_relabel hC _) h).congr ?_ (fun j => ?_)
    rfl).eq (he.presentedIn_glueNonsep hC h)
  · simp [Sym2.eq_swap]
  · simp [swap_last_castSucc]

/-- **The families cover the fibre product beside the two graphs.** -/
theorem exists_corner_of_glueNonsep_eq (h : g' + 1 = g) {x y : M.space g' (n + 2)}
    (hxy : M.glueNonsep (n := n) h x = M.glueNonsep (n := n) h y) :
    y = x ∨ y = exchangeLast M g' n x ∨
      ∃ i w, cornerSnd M g' n i w = y ∧ cornerFst M g' n i w = x := by
  rcases he.exists_of_glueNonsep_eq_glueNonsep h hxy with
    h' | h' | ⟨z, w, hx, hy⟩ | ⟨t, w, hx, hy | hy⟩
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr ⟨.inl z, w, hy, hx⟩)
  · exact .inr (.inr ⟨.inr (t, false), w, hy, hx⟩)
  · refine .inr (.inr ⟨.inr (t, true), w, ?_, hx⟩)
    show exchangeLast M g' n (labelGlue M _ _ _) = y
    exact (congrArg _ hy).trans (exchangeLast_exchangeLast M y)

/-- **The two ways round a family agree.** -/
theorem glueNonsep_cornerSnd (h : g' + 1 = g) (i : CornerIndex g' n)
    (w : CornerSpace M g' n i) :
    M.glueNonsep (n := n) h (cornerFst M g' n i w) =
      M.glueNonsep (n := n) h (cornerSnd M g' n i w) := by
  rcases i with z | ⟨t, b⟩
  · obtain ⟨C, hw⟩ := exists_isPresentedIn (M := M) (e := e) w
    show M.glueNonsep (n := n) h (M.glueNonsep (n := n + 2) z.2 w) =
      M.glueNonsep (n := n) h
        (M.glueNonsep (n := n + 2) z.2 (M.relabel (pairExchange n) w))
    refine (he.presentedIn_glueNonsep (he.presentedIn_glueNonsep hw z.2) h).eq
      ((he.presentedIn_glueNonsep (he.presentedIn_glueNonsep
        (he.presentedIn_relabel hw _) z.2) h).congr ?_ (fun j => ?_) rfl)
    · simp [pairExchange_symm_zero, pairExchange_symm_one, pairExchange_symm_two,
        pairExchange_symm_three, union_comm]
    · simp [pairExchange_symm_apply]
  · obtain ⟨w₁, w₂⟩ := w
    obtain ⟨C, hx⟩ := exists_isPresentedIn (M := M) (e := e)
      (labelGlue M t.genus_eq (splitPair t.label) (w₁, w₂))
    obtain ⟨a, b', V, hs⟩ := he.exists_isSplitAt_of_labelGlue hx
    have hy := he.presentedIn_labelGlue (he.presentedIn_relabel hs.fst
        (Equiv.swap (Fin.last t.legs.card).castSucc (Fin.last (t.legs.card + 1))))
      (he.presentedIn_relabel hs.snd
        (Equiv.swap (Fin.last t.legsᶜ.card).castSucc (Fin.last (t.legsᶜ.card + 1))))
      disjoint_sdiff_right t.genus_eq (splitPair t.label)
    have key : M.glueNonsep (n := n) h (cornerSnd M g' n (.inr (t, false)) (w₁, w₂)) =
        M.glueNonsep (n := n) h (cornerFst M g' n (.inr (t, false)) (w₁, w₂)) := by
      refine ((he.presentedIn_glueNonsep hy h).congr ?_ (fun j => ?_)
        (union_sdiff_cancel hs.subset)).eq (he.presentedIn_glueNonsep hx h)
      · rw [← inter_union_distrib_left, inter_eq_left.2 hs.cover]
        have hfl := splitPair_inl_last t.label
        have hfr := splitPair_inr_last t.label
        simp only [(splitPair t.label).symm_apply_eq.2 hfl.symm,
          (splitPair t.label).symm_apply_eq.2 hfr.symm]
        simp [Equiv.symm_swap, splitPair_inl_last, splitPair_inr_last]
        rw [insert_comm, insert_sdiff_singleton, insert_eq_of_mem hs.pair_mem]
      · obtain ⟨k | k, hk⟩ := t.label.surjective j <;> subst hk
        · rw [← splitPair_inl_castSucc t.label, Equiv.symm_apply_apply]
          simp [Equiv.symm_swap, swap_last_castSucc, splitPair_inl_castSucc]
        · rw [← splitPair_inr_castSucc t.label, Equiv.symm_apply_apply]
          simp [Equiv.symm_swap, swap_last_castSucc, splitPair_inr_castSucc]
    cases b
    · exact key.symm
    · exact key.symm.trans (he.glueNonsep_exchangeLast h _).symm

/-- The two curves of a point of a family over two nodes are smooth. -/
theorem notMem_boundary_of_moduliNodes_lt (h : g' + 1 = g) {i : CornerIndex g' n}
    {w : CornerSpace M g' n i}
    (hw : moduliNodes (e g n (M.glueNonsep (n := n) h (cornerFst M g' n i w))) < 3) :
    match i, w with
    | .inl z, w => w ∉ M.toModularGluingData.boundary (z.1 : ℕ) (n + 2 + 2)
    | .inr (t, _), w =>
      w.1 ∉ M.toModularGluingData.boundary t.genusFst (t.legs.card + 1 + 1) ∧
        w.2 ∉ M.toModularGluingData.boundary t.genusSnd (t.legsᶜ.card + 1 + 1) := by
  rw [he.moduliNodes_glueNonsep] at hw
  rcases i with z | ⟨t, b⟩
  · have := he.moduliNodes_glueNonsep (n := n + 2) z.2 w
    change moduliNodes (e g' (n + 2) (M.glueNonsep (n := n + 2) z.2 w)) + 1 < 3 at hw
    exact he.moduliNodes_eq_zero_iff.1 (by omega)
  · have := he.moduliNodes_labelGlue t.genus_eq (splitPair t.label) w
    change moduliNodes (e g' (n + 2) (labelGlue M t.genus_eq (splitPair t.label) w)) + 1 < 3 at hw
    exact ⟨he.moduliNodes_eq_zero_iff.1 (by omega), he.moduliNodes_eq_zero_iff.1 (by omega)⟩

omit he in
/-- The labels of the first side, with the branch. -/
theorem legs_splitPair (t : LegSplit g' n 1 1)
    (w : M.space t.genusFst (t.legs.card + 1 + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)) :
    (⟨_, _, _, _, t.genus_eq, splitPair t.label, w.1, w.2⟩ : NodeSplit M g' (n + 2)).legs =
      insert (Fin.last n).castSucc (t.legs.map ⟨fun j => j.castSucc.castSucc,
        (Fin.castSucc_injective _).comp (Fin.castSucc_injective _)⟩) := by
  have hL : ∀ j, j ∈ t.legs ↔ ∃ k, t.label (Sum.inl k) = j := fun j => by
    obtain ⟨k | k, rfl⟩ := t.label.surjective j
    · exact iff_of_true (Finset.orderEmbOfFin_mem t.legs rfl k) ⟨k, rfl⟩
    · exact iff_of_false (Finset.mem_compl.1 (Finset.orderEmbOfFin_mem t.legsᶜ rfl k))
        fun ⟨l, hl⟩ => Sum.inl_ne_inr (t.label.injective hl)
  ext j
  simp only [NodeSplit.legs, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Fin.lastCases with
    | last => exact .inl (splitPair_inl_last t.label)
    | cast k => exact .inr ⟨_, (hL _).2 ⟨k, rfl⟩, (splitPair_inl_castSucc t.label k).symm⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨Fin.last _, splitPair_inl_last t.label⟩
    · obtain ⟨k, rfl⟩ := (hL j).1 hj
      exact ⟨k.castSucc, splitPair_inl_castSucc t.label k⟩

/-- Gluings of smooth curves with one value have the same sides or exchanged sides. -/
theorem IsGluingHomeomorph.legs_eq_or_of_point_eq {r r' : NodeSplit M g' n}
    (h₁ : r.fst ∉ M.toModularGluingData.boundary _ _)
    (h₂ : r.snd ∉ M.toModularGluingData.boundary _ _) (h : r.point = r'.point) :
    r'.legs = r.legs ∧ r'.genusFst = r.genusFst ∨ r'.legs = r.legsᶜ := by
  rcases he.exists_of_point_eq (s := r) (s' := r') h with
    ⟨σ₁, σ₂, hσ | hσ⟩ | ⟨t, w₁, w₂, hw, -⟩ | ⟨t, w₁, w₂, hw, -⟩
  · subst hσ
    exact .inl ⟨r.legs_relabel σ₁ σ₂, rfl⟩
  · refine .inr ?_
    rw [← NodeSplit.legs_relabel r σ₁ σ₂, ← hσ, NodeSplit.legs_swap, compl_compl]
  · exact (h₁ (mem_of_eq_of_mem hw.symm (labelGlue_mem_boundary _ _ _))).elim
  · exact (h₂ (mem_of_eq_of_mem hw.symm (labelGlue_mem_boundary _ _ _))).elim

/-- A smooth loop is no split. -/
theorem cornerFst_loop_ne_split (z : {z : Fin g' // (z : ℕ) + 1 = g'})
    (p : LegSplit g' n 1 1 × Bool)
    (w : CornerSpace M g' n (.inl z)) {w' : CornerSpace M g' n (.inr p)}
    (h₁ : w'.1 ∉ M.toModularGluingData.boundary _ _)
    (h₂ : w'.2 ∉ M.toModularGluingData.boundary _ _) :
    cornerFst M g' n (.inl z) w ≠ cornerFst M g' n (.inr p) w' := fun heq => by
  rcases he.exists_of_glueNonsep_eq_labelGlue z.2 heq with
    ⟨_, _, v, -, hy⟩ | ⟨_, _, v, -, hy⟩
  · exact h₁ (hy ▸ glueNonsepNew_mem_boundary _ _)
  · exact h₂ (hy ▸ glueNonsepNew_mem_boundary _ _)

omit he in
/-- The exchange of the last pair, moved to the pair before it. -/
theorem pairExchange_mul_swap_mul (n : ℕ) :
    pairExchange n * (Equiv.swap (Fin.last (n + 2)).castSucc (Fin.last (n + 3)) * pairExchange n) =
      finSumFinEquiv.permCongr ((Equiv.swap (Fin.last n).castSucc
        (Fin.last (n + 1))).sumCongr (1 : Equiv.Perm (Fin 2))) := by
  rw [← mul_assoc, Equiv.mul_swap_eq_swap_mul, mul_assoc, pairExchange_mul_self, mul_one,
    Equiv.Perm.sumCongr_swap_one, Equiv.permCongr_def, Equiv.symm_trans_swap_trans]
  congr 1 <;> simp [pairExchange, Equiv.swap_apply_def, Fin.ext_iff]

/-- Two smooth loops with the same two cuts. -/
theorem loop_eq_or_fixed {k : ℕ} (hk : k + 1 = g') (w w' : M.space k (n + 2 + 2))
    (hs : w ∉ M.toModularGluingData.boundary k (n + 2 + 2))
    (hη : M.glueNonsep (n := n + 2) hk (M.relabel (pairExchange n) w') =
      M.glueNonsep (n := n + 2) hk (M.relabel (pairExchange n) w))
    (hq : M.glueNonsep (n := n + 2) hk w' = M.glueNonsep (n := n + 2) hk w) :
    w' = w ∨ exchangeLast M g' n (M.glueNonsep (n := n + 2) hk w) =
      M.glueNonsep (n := n + 2) hk w := by
  rcases he.glueNonsep_eq_of_notMem_boundary hk hs hq.symm with h' | h'
  · exact .inl h'
  have hs' : M.relabel (pairExchange n) w ∉ M.toModularGluingData.boundary k (n + 2 + 2) :=
    fun hb => hs (relabel_inv_apply (pairExchange n) w ▸ relabel_mem_boundary hb _)
  rcases he.glueNonsep_eq_of_notMem_boundary hk hs' hη.symm with h'' | h''
  · refine .inl ?_
    rw [← relabel_inv_apply (pairExchange n) w', h'', relabel_inv_apply]
  right
  have hσ : w' = M.relabel (g := k) (pairExchange n *
      (Equiv.swap (Fin.last (n + 2)).castSucc (Fin.last (n + 2 + 1)) * pairExchange n)) w :=
    (relabel_inv_apply (pairExchange n) w').symm.trans <| by
      rw [inv_eq_of_mul_eq_one_right (pairExchange_mul_self n), h'']
      exact (congrArg _ (relabel_relabel _ (pairExchange n) w)).trans (relabel_relabel _ _ w)
  rw [pairExchange_mul_swap_mul] at hσ
  refine (glueNonsep_relabel_apply hk _ w).symm.trans ?_
  exact (congrArg (M.glueNonsep (n := n + 2) hk) hσ.symm).trans hq

/-- **Over two nodes a point of the families is met twice only where the exchange fixes it.** -/
theorem corner_eq_or_fixed (h : g' + 1 = g) (hn : 1 ≤ n) (i j : CornerIndex g' n)
    (w : CornerSpace M g' n i) (w' : CornerSpace M g' n j)
    (hw : moduliNodes (e g n (M.glueNonsep (n := n) h (cornerFst M g' n i w))) < 3)
    (hη : cornerSnd M g' n j w' = cornerSnd M g' n i w)
    (hq : cornerFst M g' n j w' = cornerFst M g' n i w) :
    (⟨j, w'⟩ : Σ i, CornerSpace M g' n i) = ⟨i, w⟩ ∨
      exchangeLast M g' n (cornerFst M g' n i w) = cornerFst M g' n i w := by
  have hs := notMem_boundary_of_moduliNodes_lt he h hw
  have hs' := notMem_boundary_of_moduliNodes_lt he h (i := j) (w := w') (by rwa [hq])
  rcases i with z | ⟨t, b⟩ <;> rcases j with z' | ⟨t', b'⟩
  · obtain rfl : z' = z := Subtype.ext (Fin.ext (by have := z.2; have := z'.2; omega))
    rcases loop_eq_or_fixed he z'.2 w w' hs hη hq with rfl | hf
    · exact .inl rfl
    · exact .inr hf
  · exact (cornerFst_loop_ne_split he z (t', b') w hs'.1 hs'.2 hq.symm).elim
  · exact (cornerFst_loop_ne_split he z' (t, b) w' hs.1 hs.2 hq).elim
  let r : NodeSplit M g' (n + 2) := ⟨_, _, _, _, t.genus_eq, splitPair t.label, w.1, w.2⟩
  let r' : NodeSplit M g' (n + 2) := ⟨_, _, _, _, t'.genus_eq, splitPair t'.label, w'.1, w'.2⟩
  obtain ⟨hlegs, hg₁⟩ : r'.legs = r.legs ∧ r'.genusFst = r.genusFst := by
    refine (he.legs_eq_or_of_point_eq (r := r) (r' := r') hs.1 hs.2 hq.symm).resolve_right
      fun hc => ?_
    have := congrArg (fun F : Finset (Fin (n + 2)) => (Fin.last n).castSucc ∈ F) hc
    rw [show r.legs = _ from legs_splitPair t w, show r'.legs = _ from legs_splitPair t' w'] at this
    simp [Fin.ext_iff] at this
  obtain rfl : t' = t := by
    refine LegSplit.ext hg₁ (by have := t.genus_eq; have := t'.genus_eq; simp [r, r'] at hg₁; omega)
      ?_
    rw [show r.legs = _ from legs_splitPair t w,
      show r'.legs = _ from legs_splitPair t' w'] at hlegs
    ext k
    have := congrArg (fun F : Finset (Fin (n + 2)) => k.castSucc.castSucc ∈ F) hlegs
    simpa [Fin.ext_iff, k.2.ne] using this
  obtain rfl : w' = w :=
    he.labelGlue_eq_of_notMem_boundary (.inl (by omega)) hs.1 hs.2 hq.symm
  left
  by_contra hb
  have hne : b' ≠ b := fun hb' => hb (by rw [hb'])
  let u : M.space t'.genusFst (t'.legs.card + 1 + 1) ×
      M.space t'.genusSnd (t'.legsᶜ.card + 1 + 1) :=
    (M.relabel (Equiv.swap (Fin.last t'.legs.card).castSucc (Fin.last (t'.legs.card + 1))) w'.1,
     M.relabel (Equiv.swap (Fin.last t'.legsᶜ.card).castSucc (Fin.last (t'.legsᶜ.card + 1))) w'.2)
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  have hfix : labelGlue M t'.genus_eq ((splitPair t'.label).trans σ) u =
      labelGlue M t'.genus_eq (splitPair t'.label) u := by
    rw [← relabel_comp_labelGlue M t'.genus_eq (splitPair t'.label) σ]
    cases b <;> cases b' <;>
      first | exact absurd rfl hne | exact hη | exact hη.symm
  have hu : u.1 ∉ M.toModularGluingData.boundary _ _ ∧
      u.2 ∉ M.toModularGluingData.boundary _ _ := by
    constructor <;> intro hb'
    · have := relabel_mem_boundary hb'
        (Equiv.swap (Fin.last t'.legs.card).castSucc (Fin.last (t'.legs.card + 1)))
      simp only [u, relabel_relabel, Equiv.swap_mul_self, relabel_one_apply] at this
      exact hs.1 this
    · have := relabel_mem_boundary hb'
        (Equiv.swap (Fin.last t'.legsᶜ.card).castSucc (Fin.last (t'.legsᶜ.card + 1)))
      simp only [u, relabel_relabel, Equiv.swap_mul_self, relabel_one_apply] at this
      exact hs.2 this
  let p : NodeSplit M g' (n + 2) := ⟨_, _, _, _, t'.genus_eq, splitPair t'.label, u.1, u.2⟩
  let p' : NodeSplit M g' (n + 2) :=
    ⟨_, _, _, _, t'.genus_eq, (splitPair t'.label).trans σ, u.1, u.2⟩
  have hmap : p'.legs = p.legs.map σ.toEmbedding := by
    simp only [p, p', NodeSplit.legs, Finset.map_map]
    rfl
  have hι : ∀ j : Fin n, σ j.castSucc.castSucc = j.castSucc.castSucc := swap_last_castSucc
  have hσmap : (insert (Fin.last n).castSucc (t'.legs.map ⟨fun j : Fin n => j.castSucc.castSucc,
      (Fin.castSucc_injective _).comp (Fin.castSucc_injective _)⟩)).map σ.toEmbedding =
      insert (Fin.last (n + 1)) (t'.legs.map ⟨fun j : Fin n => j.castSucc.castSucc,
        (Fin.castSucc_injective _).comp (Fin.castSucc_injective _)⟩) := by
    rw [Finset.map_insert, Finset.map_map]
    refine congrArg₂ insert (Equiv.swap_apply_left _ _) (congrArg (fun f => Finset.map f _) ?_)
    exact Function.Embedding.ext hι
  rcases he.legs_eq_or_of_point_eq (r := p) (r' := p') hu.1 hu.2 hfix.symm with ⟨hl, -⟩ | hl <;>
    rw [hmap, show p.legs = _ from legs_splitPair t' u, hσmap] at hl
  · have := congrArg (fun F : Finset (Fin (n + 2)) => (Fin.last n).castSucc ∈ F) hl
    simp [Fin.ext_iff] at this
    obtain ⟨k, -, hk⟩ := this
    omega
  · have := congrArg (fun F : Finset (Fin (n + 2)) =>
      (⟨0, hn⟩ : Fin n).castSucc.castSucc ∈ F) hl
    simp [Fin.ext_iff] at this
    grind

omit he

section Atlases

variable [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] (A : FamilyAtlases M e)

/-- The dimension of the families. -/
theorem cornerIndex_dim (i : CornerIndex g' n) :
    match i with
    | .inl z => 3 * (z.1 : ℕ) + (n + 2 + 2) - 3 + 2 = 3 * g' + n
    | .inr (t, _) => 3 * t.genusFst + (t.legs.card + 1 + 1) - 3 +
        (3 * t.genusSnd + (t.legsᶜ.card + 1 + 1) - 3) + 2 = 3 * g' + n := by
  rcases i with z | ⟨t, _⟩
  · have := z.2
    omega
  · have := t.genus_eq
    have := t.stable_fst
    have := t.stable_snd
    have := Finset.card_add_card_compl t.legs
    simp only [Fintype.card_fin] at this
    omega

variable {m : ℕ} (hm : m + 2 = 3 * g' + n)

namespace FamilyAtlases

/-- The weight of a family. -/
def cornerWeight (g' n : ℕ) : ∀ i, CornerSpace M g' n i → ℕ
  | .inl z => A.weight (z.1 : ℕ) (n + 2 + 2)
  | .inr (t, _) => A.pairWeight t.genusFst (t.legs.card + 1 + 1) t.genusSnd (t.legsᶜ.card + 1 + 1)

/-- The charts of a family. -/
def cornerChart : ∀ i, CornerSpace M g' n i → OrbifoldChart m (CornerSpace M g' n i)
  | .inl z => fun w =>
    (show 3 * (z.1 : ℕ) + (n + 2 + 2) - 3 = m by have := z.2; omega) ▸
      A.chart (z.1 : ℕ) (n + 2 + 2) w
  | .inr (t, b) =>
    A.pairChart (show 3 * t.genusFst + (t.legs.card + 1 + 1) - 3 +
        (3 * t.genusSnd + (t.legsᶜ.card + 1 + 1) - 3) = m by
      have := cornerIndex_dim (n := n) (.inr (t, b)); dsimp only at this; omega)

/-- They are atlases. -/
theorem isAtlas_cornerChart (i : CornerIndex g' n) :
    IsOrbifoldAtlas (A.cornerWeight g' n i) (A.cornerChart hm i) := by
  rcases i with z | ⟨t, b⟩
  · have he : 3 * (z.1 : ℕ) + (n + 2 + 2) - 3 = m := by have := z.2; omega
    subst he
    exact A.isAtlas _ _
  · exact A.isAtlas_pairChart _

end FamilyAtlases

end Atlases

/-- The maps of the families into the product: the first cut, then the second. -/
abbrev cornerPair (M : ModuliIntersectionData.{1}) (g' n : ℕ) (i : CornerIndex g' n) :
    C(CornerSpace M g' n i, M.space g' (n + 2) × M.space g' (n + 2)) :=
  (cornerFst M g' n i).prodMk (cornerSnd M g' n i)

/-- **Tests in every open part of every family**, seen by that family alone, with three marks or
more, so that no family lies in the two graphs. -/
def CornerTests (M : ModuliIntersectionData.{1}) : Prop :=
  ∀ [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)]
    (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n), IsGluingHomeomorph M e →
  ∀ (A : FamilyAtlases M e) g g' n (h : g' + 1 = g), 3 ≤ n → 2 < 2 * g' + (n + 2) →
  ∀ (m : ℕ) (hm : m + 2 = 3 * g' + n) (i : CornerIndex g' n) (O : Set (CornerSpace M g' n i)),
  IsOpen O → O.Nonempty → ∃ w ∈ O, ∀ S₁, IsClosed S₁ → cornerPair M g' n i w ∉ S₁ →
    HasUnitTest (A.isAtlas g' (n + 2)) (A.isAtlas g n) (A.isAtlas g' (n + 2))
      (A.isAtlas_cornerChart hm) (M.glueNonsep (n := n) h).hom (M.glueNonsep (n := n) h).hom
      (cornerPair M g' n) S₁ i

end StableMappingClass.Recon
