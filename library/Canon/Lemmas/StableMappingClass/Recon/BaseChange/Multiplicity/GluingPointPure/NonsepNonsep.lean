/-
Transversal points of two non-separating nodes.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Connected
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPointGeneral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingWeights
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.RelabelGeneral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.NonsepNonsep
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmoothLocus

/-!
# Transversal points of two non-separating nodes

Gluing twice without separating meets itself where the curve has two loops, and where it has two
nodes which disconnect together.  Such a piece has general points in each of its nonempty open
sets: over them the curve has two nodes, relabellings move the curve cut at both, so that the two
branches of the fibre product differ, and the point is transversal.

## Main results

* `StableMappingClass.Recon.exists_transversalPoint_loops`: at two loops.
* `StableMappingClass.Recon.exists_transversalPoint_splitPair`: at two nodes between two curves,
  in both orders of the branches.
-/

open Set Function Topology Filter
open AlgebraicTopology StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} [∀ g n, T2Space (M.space g n)]
  [∀ g n, CompactSpace (M.space g n)] {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (he : IsGluingHomeomorph M e) (A : FamilyAtlases M e) {g g' g'' n g₁ g₂ n₁ n₂ : ℕ}

include he

omit [∀ g n, CompactSpace (M.space g n)] in
/-- Near two different branches of a non-separating node curves with one value have two nodes. -/
private theorem eventually_two_le_moduliNodes (h : g' + 1 = g) {x y : M.space g' (n + 2)}
    (hne : y ≠ x) (hne' : y ≠ M.relabel (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) x) :
    ∀ᶠ w : M.space g' (n + 2) × M.space g' (n + 2) in 𝓝 (x, y),
      M.glueNonsep (n := n) h w.1 = M.glueNonsep (n := n) h w.2 →
        2 ≤ moduliNodes (e g n (M.glueNonsep (n := n) h w.1)) := by
  have ho : IsOpen {w : M.space g' (n + 2) × M.space g' (n + 2) | w.2 ≠ w.1 ∧
      w.2 ≠ M.relabel (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) w.1} :=
    (isOpen_ne_fun continuous_snd continuous_fst).inter
      (isOpen_ne_fun continuous_snd ((M.relabel _).hom.continuous.comp continuous_fst))
  filter_upwards [ho.mem_nhds (show (x, y) ∈ _ from ⟨hne, hne'⟩)] with w ⟨hw, hw'⟩ hxy
  rw [he.moduliNodes_glueNonsep]
  rcases he.exists_of_glueNonsep_eq_glueNonsep h hxy with
    h' | h' | ⟨z, v, hv, -⟩ | ⟨t, v, hv, -⟩
  · exact absurd h' hw
  · exact absurd h' hw'
  · rw [← hv, he.moduliNodes_glueNonsep]
    omega
  · rw [← hv, he.moduliNodes_labelGlue]
    omega

omit [∀ g n, CompactSpace (M.space g n)] in
/-- The classes moved by a relabelling of the points of a space, open and dense. -/
private theorem isOpen_and_dense_relabel_ne {S : Set (Equiv.Perm (Fin n))} (hS : S.Finite)
    (hd : ∀ σ ∈ S, Dense {z : StableNodalCurve.Moduli g n | relabelMap g σ z ≠ z}) :
    IsOpen {z : M.space g n | ∀ σ ∈ S, M.relabel σ z ≠ z} ∧
      Dense {z : M.space g n | ∀ σ ∈ S, M.relabel σ z ≠ z} := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simp
  | @insert σ S _ _ ih =>
    obtain ⟨ho, hd'⟩ := ih fun τ hτ => hd τ (mem_insert_of_mem _ hτ)
    have hσo : IsOpen {z : M.space g n | M.relabel σ z ≠ z} :=
      isOpen_ne_fun (M.relabel σ).hom.continuous continuous_id
    have hσd : Dense {z : M.space g n | M.relabel σ z ≠ z} := by
      refine ((hd σ (mem_insert _ _)).preimage (e g n).isOpenMap).mono
        fun z (hz : relabelMap g σ (e g n z) ≠ e g n z) h => hz ?_
      rw [← relabel_eq_relabelMap he.relabel, h]
    simp only [forall_mem_insert, ofPred_and]
    exact ⟨hσo.inter ho, hσd.inter_of_isOpen_left hd' hσo⟩

omit [∀ g n, CompactSpace (M.space g n)] in
/-- The smooth curves with four points which relabellings of those points move. -/
private theorem exists_general_loops {U : Set (M.space g (n + 2 + 2))} (hU : IsOpen U)
    (hne : U.Nonempty) (h : 2 < 2 * g + (n + 2)) {d : ℕ} {Y : Type 1} [TopologicalSpace Y]
    {wY : Y → ℕ} {cY : Y → OrbifoldChart d Y} (hY : IsOrbifoldAtlas wY cY)
    (r : C(M.space g (n + 2 + 2), Y)) :
    ∃ z ∈ U, moduliNodes (e g (n + 2 + 2) z) = 0 ∧
      (∀ a b : Equiv.Perm (Fin (n + 2 + 2)), a ≠ b → M.relabel a z ≠ M.relabel b z) ∧
      ∀ᶠ z' in 𝓝 z, wY (r z') = wY (r z) := by
  obtain ⟨ho, hd⟩ := isOpen_and_dense_relabel_ne he (g := g) (n := n + 2 + 2) (toFinite
      {σ : Equiv.Perm (Fin (n + 2 + 2)) | σ ≠ 1}) fun σ hσ => dense_relabelMap_ne h hσ
  obtain ⟨z, ⟨hzU, hz0, hz⟩, hc⟩ := exists_general_mem hY r hU hne
    ((isOpen_smoothLocus M e g _).inter ho)
    ((dense_smoothLocus M e g _).inter_of_isOpen_left hd (isOpen_smoothLocus M e g _))
  refine ⟨z, hzU, hz0, fun a b hab he' => hz (b⁻¹ * a) ?_ ?_, hc⟩
  · exact fun h' => hab (inv_mul_eq_one.1 h').symm
  · show (M.relabel (g := g) (b⁻¹ * a)).hom z = z
    rw [← relabel_relabel,
      show (M.relabel (g := g) a).hom z = (M.relabel (g := g) b).hom z from he',
      relabel_relabel, inv_mul_cancel, M.relabel_one]
    rfl

omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] he in
/-- Exchanging the first two of four points before gluing the last two. -/
private theorem relabel_glueNonsep_swap (h' : g'' + 1 = g') (z : M.space g'' (n + 2 + 2)) :
    M.relabel (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) (M.glueNonsep h' z) =
      M.glueNonsep (n := n + 2) h' (M.relabel (g := g'')
        (Equiv.swap (Fin.last n).castSucc.castSucc.castSucc (Fin.last (n + 1)).castSucc.castSucc)
        z) := by
  refine (glueNonsep_relabel_apply h' (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))
    z).symm.trans (congrArg (fun σ => M.glueNonsep (n := n + 2) h' (M.relabel (g := g'') σ z)) ?_)
  rw [Equiv.permCongr_def, show (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))).sumCongr
    (1 : Equiv.Perm (Fin 2)) = Equiv.swap (Sum.inl (Fin.last n).castSucc)
      (Sum.inl (Fin.last (n + 1))) from Equiv.Perm.sumCongr_swap_one _ _,
    Equiv.symm_trans_swap_trans]
  rfl

include A in
/-- **Two loops are glued along two joins.** -/
theorem exists_gluingPresentation_loops (h : g' + 1 = g) (h' : g'' + 1 = g')
    (hs : 2 < 2 * g'' + (n + 2 + 2)) (f : C(M.space g'' (n + 2 + 2), M.space g n))
    (hf : ∀ z, f z = M.glueNonsep (n := n) h (M.glueNonsep (n := n + 2) h' z)) :
    ∃ Q : GluingPresentation (e g n) (A.weight g'' (n + 2 + 2)) (A.chart g'' (n + 2 + 2)) f,
      Q.joins.ncard = 2 := by
  refine ⟨.comp (Equiv.sigmaPUnit Unit) (isGluingPattern_nonsep h)
    (fun _ => isGluingPattern_nonsep h') (A.classProduct hs) fun w => ?_, ?_⟩
  · refine (congrArg (e g n) (hf _)).trans (Eq.trans (congrArg (fun x => e g n (M.glueNonsep h x))
      ((e g' (n + 2)).eq_symm_apply.2 (he.glueNonsep_eq_glueMap h' w))) ?_)
    exact he.glueNonsep_eq_glueMap h fun _ => glueMap (isGluingPattern_nonsep h') w
  · refine (ncard_compJoins (Equiv.sigmaPUnit Unit) (gs := fun _ => g'') fun _ =>
      isGluingPattern_nonsep h').trans ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, ncard_singleton]

/-- **Transversal points at two loops** lie in every nonempty open set. -/
theorem exists_transversalPoint_loops (hn : 1 ≤ n) (h : g' + 1 = g) (h' : g'' + 1 = g')
    {U : Set (M.space g'' (n + 2 + 2))} (hU : IsOpen U) (hne : U.Nonempty) :
    let q := (M.glueNonsep (n := n + 2) h').hom
    let η := q.comp (M.relabel (g := g'') (pairExchange n)).hom
    ∃ z ∈ U, moduliNodes (e g n (M.glueNonsep (n := n) h (q z))) = 2 ∧
      exchangeLast M g' n (q z) ≠ q z ∧
      Nonempty (TransversalPoint (A.weight g' (n + 2)) (A.chart g' (n + 2)) (A.weight g n)
        (A.chart g n) (A.weight g' (n + 2)) (A.chart g' (n + 2)) (A.weight g'' (n + 2 + 2))
        (A.chart g'' (n + 2 + 2)) (M.glueNonsep (n := n) h).hom (M.glueNonsep (n := n) h).hom
        q η z) := by
  intro q η
  have hg : 2 < 2 * g + n := by omega
  have hq : ∀ x : M.space g'' (n + 2 + 2),
      moduliNodes (e g n (M.glueNonsep (n := n) h (q x))) =
        moduliNodes (e g'' (n + 2 + 2) x) + 2 := fun x => by
    rw [he.moduliNodes_glueNonsep]
    erw [he.moduliNodes_glueNonsep]
  have hcomm : ∀ x, M.glueNonsep (n := n) h (η x) = M.glueNonsep (n := n) h (q x) := fun x =>
    (glueNonsep_cornerSnd he h (.inl ⟨⟨g'', by omega⟩, h'⟩) x).symm
  obtain ⟨z, hzU, hz0, hmove, hconst⟩ := exists_general_loops he hU hne (by omega)
    (A.isAtlas g n) ((M.glueNonsep (n := n) h).hom.comp q)
  have h2 : moduliNodes (e g n (M.glueNonsep (n := n) h (q z))) = 2 := by rw [hq, hz0]
  have hz := he.moduliNodes_eq_zero_iff.1 hz0
  -- the last of the four points under the relabellings
  have ne_of_last : ∀ a b : Equiv.Perm (Fin (n + 2 + 2)),
      a (Fin.last (n + 3)) ≠ b (Fin.last (n + 3)) → a ≠ b := fun _ _ hab he' => hab (by rw [he'])
  have hpe : pairExchange n (Fin.last (n + 3)) = (Fin.last (n + 1)).castSucc.castSucc :=
    (Equiv.eq_symm_apply _).1 (pairExchange_symm_one n).symm
  have hne₁ : η z ≠ q z := fun he' => by
    rcases he.glueNonsep_eq_of_notMem_boundary h' hz he'.symm with h'' | h''
    · refine hmove (pairExchange n) 1 (ne_of_last _ _ ?_) (h''.trans (by rw [M.relabel_one]; rfl))
      rw [hpe]
      exact Fin.ne_of_val_ne (by simp)
    · refine hmove _ _ (ne_of_last _ _ ?_) h''
      rw [hpe, Equiv.swap_apply_right]
      exact Fin.ne_of_val_ne (by simp)
  have hne₂ : η z ≠ M.relabel (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) (q z) :=
    fun he' => by
    rw [relabel_glueNonsep_swap h'] at he'
    rcases he.glueNonsep_eq_of_notMem_boundary h' (relabel_notMem_boundary _ hz) he'.symm
      with h'' | h''
    · refine hmove _ _ (ne_of_last _ _ ?_) h''
      rw [hpe, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp))
        (Fin.ne_of_val_ne (by simp))]
      exact Fin.ne_of_val_ne (by simp)
    · refine hmove _ _ (ne_of_last _ _ ?_)
        (h''.trans (relabel_relabel _ _ _))
      rw [hpe, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (a := (Fin.last n).castSucc
        |>.castSucc |>.castSucc) (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp)),
        Equiv.swap_apply_right]
      exact Fin.ne_of_val_ne (by simp)
  have hfix : M.relabel (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) (q z) ≠ q z :=
    fun he' => by
    rw [relabel_glueNonsep_swap h'] at he'
    rcases he.glueNonsep_eq_of_notMem_boundary h' hz he'.symm with h'' | h''
    · refine hmove _ 1 (fun h₁ => ?_) (h''.trans (by rw [M.relabel_one]; rfl))
      simpa [Fin.ext_iff] using DFunLike.congr_fun h₁ (Fin.last n).castSucc.castSucc.castSucc
    · refine hmove _ _ (ne_of_last _ _ ?_) h''
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp))
        (Fin.ne_of_val_ne (by simp)), Equiv.swap_apply_right]
      exact Fin.ne_of_val_ne (by simp)
  have heq : ∀ z', q z' = q z → η z' = η z → z' = z := fun z' hqz hηz =>
    (loop_eq_or_fixed he h' z z' hz hηz hqz).resolve_right hfix
  refine ⟨z, hzU, h2, hfix, ?_⟩
  obtain ⟨Q, hQ⟩ := exists_gluingPresentation_loops he A h h' (by omega)
    ((M.glueNonsep (n := n) h).hom.comp q) fun _ => rfl
  let F := A.nonsepPresentation he h (show 2 < 2 * g' + (n + 2) by omega)
  have hfib := eventually_two_le_moduliNodes he h hne₁ hne₂
  exact exists_transversalPoint_of_gluingPresentations hg (by omega) (by omega) (by omega)
    (A.isChartOf g n hg) F F Q (ncard_singleton _) (ncard_singleton _) hQ hcomm h2 hconst hfib heq
    (weight_mul_weight_eq_of_loop he hg h h' (A.isChartOf g n hg) F Q (ncard_singleton _)
      hQ (η := η) (fun _ => rfl) hcomm h2 hfib heq)

/-- The exchange of the last two points on both sides. -/
private abbrev sideExchange (M : ModuliIntersectionData.{1}) (g₁ n₁ g₂ n₂ : ℕ) :
    C(M.space g₁ (n₁ + 1 + 1) × M.space g₂ (n₂ + 1 + 1),
      M.space g₁ (n₁ + 1 + 1) × M.space g₂ (n₂ + 1 + 1)) :=
  (M.relabel (g := g₁) (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom.prodMap
    (M.relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom

omit [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)] in
/-- The labels of the two branches do not change sides at a smooth curve. -/
private theorem relabel_labelGlue_ne (hn : n ≠ 0) (hg : g₁ + g₂ = g')
    (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {z w : M.space g₁ (n₁ + 1 + 1) × M.space g₂ (n₂ + 1 + 1)}
    (hz₁ : z.1 ∉ M.toModularGluingData.boundary g₁ (n₁ + 1 + 1))
    (hz₂ : z.2 ∉ M.toModularGluingData.boundary g₂ (n₂ + 1 + 1)) :
    labelGlue M hg (splitPair l) z ≠ M.relabel (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))
      (labelGlue M hg (splitPair l) w) := by
  intro hzw
  set σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))
  let r : NodeSplit M g' (n + 2) := ⟨g₁, n₁ + 1, g₂, n₂ + 1, hg, splitPair l, z.1, z.2⟩
  let r' : NodeSplit M g' (n + 2) :=
    ⟨g₁, n₁ + 1, g₂, n₂ + 1, hg, (splitPair l).trans σ, w.1, w.2⟩
  have hr : r.point = r'.point := by
    refine hzw.trans ?_
    show (M.relabel (g := g') σ).hom ((M.relabel (g := g') (labelPerm (splitPair l))).hom
      (M.glueSep hg (card_labels (splitPair l)) w)) = _
    rw [relabel_relabel]
    rfl
  have hfst : (Fin.last n).castSucc ∈ r.legs ∧ (Fin.last n).castSucc ∉ r'.legs := by
    constructor
    · exact Finset.mem_map.2 ⟨Fin.last n₁, Finset.mem_univ _, splitPair_inl_last l⟩
    · intro h'
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h'
      refine Sum.inl_ne_inr (a := i) (b := Fin.last n₂) ((splitPair l).injective (σ.injective
        (hi.trans ?_)))
      rw [splitPair_inr_last, Equiv.swap_apply_right]
  have hold : ∀ k : Fin n, k.castSucc.castSucc ∈ r.legs ↔ k.castSucc.castSucc ∈ r'.legs := by
    intro k
    simp only [NodeSplit.legs, Finset.mem_map, r, r']
    refine exists_congr fun i => and_congr_right fun _ => ?_
    show splitPair l (Sum.inl i) = _ ↔ σ (splitPair l (Sum.inl i)) = _
    rw [← σ.eq_symm_apply (y := splitPair l (Sum.inl i)), Equiv.symm_swap, swap_last_castSucc]
  rcases he.legs_eq_or_of_point_eq hz₁ hz₂ hr with ⟨hl, -⟩ | hl
  · exact hfst.2 (hl ▸ hfst.1)
  · have hk := hold ⟨0, Nat.pos_of_ne_zero hn⟩
    rw [hl, Finset.mem_compl] at hk
    tauto

include A in
/-- **Two nodes between two curves are glued along two joins**, between different curves. -/
theorem exists_gluingPresentation_splitPair (h : g' + 1 = g) (hg : g₁ + g₂ = g')
    (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1 + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1 + 1)) {m : ℕ}
    (hm : 3 * g₁ + (n₁ + 1 + 1) - 3 + (3 * g₂ + (n₂ + 1 + 1) - 3) = m)
    (f : C(M.space g₁ (n₁ + 1 + 1) × M.space g₂ (n₂ + 1 + 1), M.space g n))
    (hf : ∀ z, f z = M.glueNonsep (n := n) h (labelGlue M hg (splitPair l) z)) :
    ∃ Q : GluingPresentation (e g n) (A.pairWeight g₁ (n₁ + 1 + 1) g₂ (n₂ + 1 + 1))
      (A.pairChart hm) f,
      Q.joins.ncard = 2 ∧ (∀ a b, s(a, b) ∈ Q.joins → a.1 ≠ b.1) ∧ Nat.card Q.ι = 2 := by
  let β : (Σ _ : Unit, Bool) ≃ Bool :=
    (Equiv.sigmaEquivProd Unit Bool).trans (Equiv.punitProd Bool)
  have hin := (isGluingPattern_sep (fun b => cond b g₂ g₁) (fun b => cond b (n₂ + 1) (n₁ + 1)) hg
    (card_labels (splitPair l))).permLeg (labelPerm (splitPair l))
  refine ⟨.comp β (isGluingPattern_nonsep h) (fun _ => hin)
    (A.classProduct_pair (gs := fun b => cond b g₂ g₁)
      (ns := fun b => cond b (n₂ + 1) (n₁ + 1) + 1) (fun b => by cases b <;> assumption) hm)
    fun w => ?_, ?_, ?_, show Nat.card Bool = 2 by simp⟩
  · refine (congrArg (e g n) (hf _)).trans (Eq.trans (congrArg (fun x => e g n (M.glueNonsep h x))
      ((e g' (n + 2)).eq_symm_apply.2 (he.labelGlue_eq_glueMap hg (splitPair l) w))) ?_)
    exact he.glueNonsep_eq_glueMap h fun _ => glueMap hin w
  · refine (ncard_compJoins β (gs := fun b => cond b g₂ g₁)
      (ns := fun b => cond b (n₂ + 1) (n₁ + 1) + 1) fun _ => hin).trans ?_
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact congrArg₂ (· + ·) (ncard_singleton _) (ncard_singleton _)
  · intro a b hab
    have hsym : ∀ {x y : Σ b : Bool, Fin (cond b (n₂ + 1) (n₁ + 1) + 1)},
        s(a, b) = s(x, y) → x.1 ≠ y.1 → a.1 ≠ b.1 := by
      rintro x y hxy hne
      rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hne, hne.symm]
    rcases hab with hab | hab
    · obtain ⟨k, y, rfl, hy⟩ := mem_iUnion.1 hab
      exact hsym hy.symm Bool.false_ne_true
    · obtain ⟨y, rfl, hy⟩ := hab
      refine hsym hy.symm ?_
      simp only [stageLabel, liftLabel]
      rw [← splitPair_inl_last l, ← splitPair_inr_last l]
      simp [labelPerm, β, sepLeg_fst]

/-- **Transversal points at two nodes between two curves** lie in every nonempty open set, in both
orders of the branches. -/
theorem exists_transversalPoint_splitPair (hn : 3 ≤ n) (h : g' + 1 = g) (t : LegSplit g' n 1 1)
    {m : ℕ} (hm : 3 * t.genusFst + (t.legs.card + 1 + 1) - 3 +
      (3 * t.genusSnd + (t.legsᶜ.card + 1 + 1) - 3) = m)
    {U : Set (M.space t.genusFst (t.legs.card + 1 + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1))}
    (hU : IsOpen U) (hne : U.Nonempty) :
    let q := labelGlue M t.genus_eq (splitPair t.label)
    let η := q.comp ((M.relabel (g := t.genusFst)
        (Equiv.swap (Fin.last t.legs.card).castSucc (Fin.last (t.legs.card + 1)))).hom.prodMap
      (M.relabel (g := t.genusSnd)
        (Equiv.swap (Fin.last t.legsᶜ.card).castSucc (Fin.last (t.legsᶜ.card + 1)))).hom)
    ∃ z ∈ U, moduliNodes (e g n (M.glueNonsep (n := n) h (q z))) = 2 ∧
      exchangeLast M g' n (q z) ≠ q z ∧
      ∀ η', η' = η ∨ η' = (exchangeLast M g' n).comp η →
        Nonempty (TransversalPoint (A.weight g' (n + 2)) (A.chart g' (n + 2)) (A.weight g n)
          (A.chart g n) (A.weight g' (n + 2)) (A.chart g' (n + 2))
          (A.pairWeight t.genusFst (t.legs.card + 1 + 1) t.genusSnd (t.legsᶜ.card + 1 + 1))
          (A.pairChart hm) (M.glueNonsep (n := n) h).hom (M.glueNonsep (n := n) h).hom q η' z) := by
  intro q η
  have hg := t.genus_eq
  have h₁ := t.stable_fst
  have h₂ := t.stable_snd
  let σ := exchangeLast M g' n
  let τ := sideExchange M t.genusFst t.legs.card t.genusSnd t.legsᶜ.card
  have hgn : 2 < 2 * g + n := by omega
  have hcard := card_labels t.label
  have hq : ∀ x, moduliNodes (e g n (M.glueNonsep (n := n) h (q x))) =
      moduliNodes (e _ _ x.1) + moduliNodes (e _ _ x.2) + 2 := fun x => by
    rw [he.moduliNodes_glueNonsep]
    erw [he.moduliNodes_labelGlue]
  have hσ : ∀ x, σ (σ x) = x := exchangeLast_exchangeLast M
  -- general points of a side which the exchange moves
  have hd : Dense {x | τ x ≠ x} := by
    rcases le_or_gt 2 t.legs.card with hn₁ | hn₁
    · have := (isOpen_and_dense_relabel_ne he (finite_singleton
        (Equiv.swap (Fin.last t.legs.card).castSucc (Fin.last (t.legs.card + 1)))) fun τ hτ => by
          rw [mem_singleton_iff.1 hτ]
          exact dense_relabelMap_swap (g := t.genusFst) (by omega)).2
      exact (this.prod dense_univ).mono fun x hx he' => hx.1 _ rfl (congrArg Prod.fst he')
    · have := (isOpen_and_dense_relabel_ne he (finite_singleton
        (Equiv.swap (Fin.last t.legsᶜ.card).castSucc (Fin.last (t.legsᶜ.card + 1)))) fun τ hτ => by
          rw [mem_singleton_iff.1 hτ]
          exact dense_relabelMap_swap (g := t.genusSnd) (by omega)).2
      exact (dense_univ.prod this).mono fun x hx he' => hx.2 _ rfl (congrArg Prod.snd he')
  have ho : IsOpen {x | τ x ≠ x} :=
    isOpen_ne_fun (τ).continuous continuous_id
  obtain ⟨z, ⟨hzU, ⟨hz₁, hz₂⟩, hmove⟩, hconst⟩ := exists_general_mem (A.isAtlas g n)
    ((M.glueNonsep (n := n) h).hom.comp q) hU hne
    (((isOpen_smoothLocus M e t.genusFst (t.legs.card + 1 + 1)).prod
      (isOpen_smoothLocus M e t.genusSnd (t.legsᶜ.card + 1 + 1))).inter ho)
    (((dense_smoothLocus M e t.genusFst _).prod
      (dense_smoothLocus M e t.genusSnd _)).inter_of_isOpen_left hd
      ((isOpen_smoothLocus M e t.genusFst _).prod (isOpen_smoothLocus M e t.genusSnd _)))
  simp only [smoothLocus, mem_ofPred_eq] at hz₁ hz₂ hmove
  have h2' : moduliNodes (e g n (M.glueNonsep (n := n) h (q z))) = 2 := by rw [hq, hz₁, hz₂]
  have hb₁ := he.moduliNodes_eq_zero_iff.1 hz₁
  have hb₂ := he.moduliNodes_eq_zero_iff.1 hz₂
  have hinj : ∀ z', q z' = q z → z' = z := fun z' hz' =>
    he.labelGlue_eq_of_notMem_boundary (Or.inl (by omega)) hb₁ hb₂ hz'.symm
  have hne₁ : η z ≠ q z := fun he' => hmove (hinj _ he')
  have hne₂ : η z ≠ σ (q z) := fun he' =>
    relabel_labelGlue_ne he (by omega) t.genus_eq t.label hb₁ hb₂ (w := τ z)
      ((hσ (q z)).symm.trans (congrArg σ he').symm)
  refine ⟨z, hzU, h2', fun he' => relabel_labelGlue_ne he (by omega) t.genus_eq t.label hb₁ hb₂
    (w := z) he'.symm, fun η' hη' => ?_⟩
  have hcomm : ∀ x, M.glueNonsep (n := n) h (η' x) = M.glueNonsep (n := n) h (q x) := fun x => by
    rcases hη' with rfl | rfl
    exacts [(glueNonsep_cornerSnd he h (.inr (t, false)) x).symm,
      (glueNonsep_cornerSnd he h (.inr (t, true)) x).symm]
  have hfib := eventually_two_le_moduliNodes he h (x := q z) (y := η' z) ?_ ?_
  rotate_left
  · rcases hη' with rfl | rfl
    exacts [hne₁, fun he' => hne₂ ((hσ _).symm.trans (congrArg σ he'))]
  · rcases hη' with rfl | rfl
    exacts [hne₂, fun he' => hne₁ ((hσ _).symm.trans ((congrArg σ he').trans (hσ _)))]
  obtain ⟨Q, hQ, hcross, htwo⟩ := exists_gluingPresentation_splitPair he A h t.genus_eq t.label
    h₁ h₂ hm ((M.glueNonsep (n := n) h).hom.comp q) fun _ => rfl
  let F := A.nonsepPresentation he h (show 2 < 2 * g' + (n + 2) by omega)
  exact exists_transversalPoint_of_gluingPresentations hgn (by omega) (by omega) (by omega)
    (A.isChartOf g n hgn) F F Q (ncard_singleton _) (ncard_singleton _) hQ hcomm h2' hconst hfib
    (fun z' h' _ => hinj z' h')
    (weight_mul_weight_eq_of_cross hgn (A.isChartOf g n hgn) (F := F) (G := F) (Q := Q)
      (ncard_singleton _) (ncard_singleton _) hQ hcomm h2' hfib hcross htwo (by omega))

end StableMappingClass.Recon
