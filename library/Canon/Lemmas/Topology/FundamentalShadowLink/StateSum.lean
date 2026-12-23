/-
The state sum on the shadow of a fundamental shadow link has at most one state.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Fibres

/-!
# States on the shadow of a fundamental shadow link

Each region of the shadow has one component of the link on its boundary, and different regions
have different components.  So a colouring of the link extends to the regions in one way, and the
state sum has one term or none.

## Main results

* `FundamentalShadowLink.regionComponent_bijective`: regions correspond to components.
* `FundamentalShadowLink.isState_iff`: the only possible state.
* `FundamentalShadowLink.coloredJones_eq`: the state sum as a product.
-/

noncomputable section

open Set QuantumGroup

namespace QuantumGroup

/-- An admissible triple stays admissible with its first two entries exchanged. -/
theorem IsAdmissibleSpinTriple.swap_left {a b c : ℚ} (h : IsAdmissibleSpinTriple a b c) :
    IsAdmissibleSpinTriple b a c := by
  obtain ⟨⟨p, q, r, hp, hq, hr⟩, h1, h2, h3, n, hn⟩ := h
  exact ⟨⟨q, p, r, hq, hp, hr⟩, by linarith, by linarith, by linarith, n, by linarith⟩

/-- An admissible triple stays admissible with its entries moved round. -/
theorem IsAdmissibleSpinTriple.rotate {a b c : ℚ} (h : IsAdmissibleSpinTriple a b c) :
    IsAdmissibleSpinTriple b c a := by
  obtain ⟨⟨p, q, r, hp, hq, hr⟩, h1, h2, h3, n, hn⟩ := h
  exact ⟨⟨q, r, p, hq, hr, hp⟩, by linarith, by linarith, by linarith, n, by linarith⟩

end QuantumGroup

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The component of the link on the boundary of a region. -/
def regionComponent : D.Region → ConnectedComponents D.link :=
  Quot.lift (fun x => D.strand x.1 x.2) fun x y => by
    rintro ⟨e, k, hk, rfl, rfl⟩
    exact (D.strand_strandBetween_gluing e hk.symm).symm

instance : Finite D.Region := Quot.finite _

/-- The strand does not depend on the order of its corners. -/
theorem strandBetween_comm : ∀ i k : Fin 4, strandBetween i k = strandBetween k i := by
  decide

/-- The two corners of a point of an edge are those with a coordinate other than `0`. -/
theorem exists_corners {q : Block} {a c : Fin 4} (hac : a ≠ c) (ha : q.1 a = 0) (hc : q.1 c = 0) :
    ∃ i k, i ≠ k ∧ q.1 i ≠ 0 ∧ q.1 k ≠ 0 ∧ ∀ m, m ≠ i → m ≠ k → q.1 m = 0 := by
  obtain ⟨i, k, hik, hi, hk, hother⟩ :
      ∃ i k, i ≠ k ∧ (i ≠ a ∧ i ≠ c) ∧ (k ≠ a ∧ k ≠ c) ∧ ∀ m, m ≠ i → m ≠ k → m = a ∨ m = c := by
    clear ha hc
    revert hac a c
    decide
  have hz : ∀ m, m ≠ i → m ≠ k → q.1 m = 0 := fun m h1 h2 => by
    rcases hother m h1 h2 with rfl | rfl <;> assumption
  have hsum : q.1 i + q.1 k = 1 := by
    rw [← Finset.sum_pair hik, Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_, q.2.2]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact hz m hm.1 hm.2
  exact ⟨i, k, hik, by linarith [(q.2.1 k).2], by linarith [(q.2.1 i).2], hz⟩

/-- The points of the tetrahedra that lie on the wing of a region. -/
def regionPoints (r : D.Region) : Set (Fin g × Block × Bool) :=
  {x | ∃ i k, i ≠ k ∧ (∀ m, m ≠ i → m ≠ k → x.2.1.1 m = 0) ∧
    D.regionAt x.1 (strandBetween i k) = r}

/-- A point of an edge lies on the wing of one region only. -/
theorem regionAt_eq_of_mem {x : Fin g × Block × Bool} {r : D.Region} (hx : x ∈ D.regionPoints r)
    {i k : Fin 4} (hik : i ≠ k) (hi : x.2.1.1 i ≠ 0) (hk : x.2.1.1 k ≠ 0) :
    D.regionAt x.1 (strandBetween i k) = r := by
  obtain ⟨i', k', hik', hz, rfl⟩ := hx
  have hi' : i = i' ∨ i = k' := by
    by_contra h
    push Not at h
    exact hi (hz i h.1 h.2)
  have hk' : k = i' ∨ k = k' := by
    by_contra h
    push Not at h
    exact hk (hz k h.1 h.2)
  rcases hi' with rfl | rfl <;> rcases hk' with rfl | rfl
  · exact absurd rfl hik
  · rfl
  · rw [strandBetween_comm]
  · exact absurd rfl hik

/-- Points glued to a point of a region lie on the same region. -/
theorem mem_regionPoints_of_mk_eq {x y : Fin g × Block × Bool} {r : D.Region}
    (hx : x ∈ D.regionPoints r) (h : Quot.mk D.Glued x = Quot.mk D.Glued y) :
    y ∈ D.regionPoints r := by
  rcases D.mk_eq_mk_iff.1 h with h | ⟨l, hl, h⟩
  · obtain ⟨i, k, hik, hz, rfl⟩ := hx
    exact ⟨i, k, hik, by rw [← h.2.1]; exact hz, by rw [h.1]⟩
  · have hlne : x.2.1.1 l ≠ 0 := by rw [hl]; norm_num
    obtain ⟨i, k, hik, hz, hr⟩ := hx
    obtain ⟨k', hlk, hz'⟩ : ∃ k', l ≠ k' ∧ ∀ m, m ≠ l → m ≠ k' → x.2.1.1 m = 0 := by
      by_cases hli : l = i
      · exact ⟨k, hli ▸ hik, fun m h1 h2 => hz m (hli ▸ h1) h2⟩
      · by_cases hlk : l = k
        · exact ⟨i, hlk ▸ hik.symm, fun m h1 h2 => hz m h2 (hlk ▸ h1)⟩
        · exact absurd (hz l hli hlk) hlne
    have hk' : x.2.1.1 k' ≠ 0 := fun h0 => by
      have := x.2.1.2.2
      rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l) fun m _ hm => ?_, hl] at this
      · norm_num at this
      · by_cases hmk : m = k'
        · rw [hmk, h0]
        · exact hz' m hm hmk
    have hr' := D.regionAt_eq_of_mem ⟨i, k, hik, hz, hr⟩ hlk hlne hk'
    have hl2 : D.gluing (x.1, l) l = (D.partner (x.1, l)).2 := D.gluing_apply (x.1, l)
    refine ⟨D.gluing (x.1, l) l, D.gluing (x.1, l) k', (D.gluing (x.1, l)).injective.ne hlk, ?_, ?_⟩
    · intro m h1 h2
      rw [← h.2.1]
      exact hz' _ (fun e => h1 ((Equiv.apply_symm_apply _ m).symm.trans (congrArg _ e)))
        fun e => h2 ((Equiv.apply_symm_apply _ m).symm.trans (congrArg _ e))
    · rw [← h.1, ← hr', hl2]
      exact (Quot.sound ⟨(x.1, l), k', hlk.symm, rfl, rfl⟩).symm

/-- The wing of a region meets the link in a closed set of the space. -/
theorem isClosed_image_regionPoints (r : D.Region) :
    IsClosed (Quot.mk D.Glued '' D.regionPoints r) := by
  rw [← isOpen_compl_iff]
  change IsOpen (Quot.mk D.Glued ⁻¹' (Quot.mk D.Glued '' D.regionPoints r)ᶜ)
  rw [preimage_compl, isOpen_compl_iff]
  have : Quot.mk D.Glued ⁻¹' (Quot.mk D.Glued '' D.regionPoints r) = D.regionPoints r := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨x, hx, hxy⟩
    exact D.mem_regionPoints_of_mk_eq hx hxy
  rw [this]
  have e : D.regionPoints r = ⋃ v, ⋃ i, ⋃ k, ⋃ (_ : i ≠ k ∧ D.regionAt v (strandBetween i k) = r),
      {x | x.1 = v} ∩ ⋂ m, ⋂ (_ : m ≠ i ∧ m ≠ k), {x | x.2.1.1 m = 0} := by
    ext ⟨v, q, b⟩
    simp [regionPoints]
    tauto
  rw [e]
  refine isClosed_iUnion_of_finite fun v => isClosed_iUnion_of_finite fun i =>
    isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => ?_
  refine IsClosed.inter (isClosed_eq continuous_fst continuous_const)
    (isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const)
  exact (continuous_apply m).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))

/-- **Regions correspond one to one to the components of the link.** -/
theorem regionComponent_bijective : Function.Bijective D.regionComponent := by
  classical
  have hcover : ∀ p : D.link, ∃! r, p.1 ∈ Quot.mk D.Glued '' D.regionPoints r := by
    rintro ⟨_, x, ⟨a, c, hac, ha, hc⟩, rfl⟩
    obtain ⟨i, k, hik, hi, hk, hz⟩ := exists_corners hac ha hc
    refine ⟨_, ⟨x, ⟨i, k, hik, hz, rfl⟩, rfl⟩, ?_⟩
    rintro r ⟨y, hy, hyx⟩
    exact (D.regionAt_eq_of_mem (D.mem_regionPoints_of_mk_eq hy hyx) hik hi hk).symm
  choose f hf huniq using hcover
  have hlc : IsLocallyConstant f := by
    refine IsLocallyConstant.iff_isOpen_fiber.2 fun r => ?_
    have e : f ⁻¹' {r} = (⋃ s ∈ ({r}ᶜ : Set D.Region),
        Subtype.val ⁻¹' (Quot.mk D.Glued '' D.regionPoints s))ᶜ := by
      ext p
      refine ⟨fun hp hmem => ?_, fun h => ?_⟩
      · obtain ⟨s, hs, hps⟩ := Set.mem_iUnion₂.1 hmem
        exact hs ((huniq p s hps).trans hp)
      · by_contra hne
        exact h (Set.mem_iUnion₂.2 ⟨f p, hne, hf p⟩)
    rw [e]
    exact isOpen_compl_iff.2 ((Set.toFinite _).isClosed_biUnion fun s _ =>
      (D.isClosed_image_regionPoints s).preimage continuous_subtype_val)
  have hmid : ∀ v j (p : D.link), p.1 = Quot.mk D.Glued (v, edgeMiddle j, false) →
      f p = D.regionAt v j := fun v j p hp => by
    refine (huniq _ _ ⟨(v, edgeMiddle j, false), ?_, hp.symm⟩).symm
    refine ⟨(strandEnds j).1, (strandEnds j).2, ?_, fun m h1 h2 => ?_, ?_⟩
    · exact (by decide : ∀ j : Fin 6, (strandEnds j).1 ≠ (strandEnds j).2) j
    · simp [edgeMiddle, h1, h2]
    · rw [(by decide : ∀ j : Fin 6, strandBetween (strandEnds j).1 (strandEnds j).2 = j) j]
  refine ⟨fun r s => ?_, fun C => ?_⟩
  · refine Quot.induction_on₂ r s fun x y h => ?_
    have e := hlc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.1 h) mem_connectedComponent
    rwa [hmid x.1 x.2 _ rfl, hmid y.1 y.2 _ rfl] at e
  · obtain ⟨⟨p, x, ⟨a, c, hac, ha, hc⟩, rfl⟩, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨i, k, hik, -, -, hz⟩ := exists_corners hac ha hc
    obtain ⟨v, q, b⟩ := x
    exact ⟨D.regionAt v (strandBetween i k),
      (D.component_of_eq_zero v q b hik hz _).symm⟩

/-- The sides of the wings in a region: twice as many as the wings, one at each of their two
corners, and paired by the gluings. -/
theorem ncard_sides (Y : D.Region) :
    {x : (Fin g × Fin 4) × Fin 4 | x.2 ≠ x.1.2 ∧ D.regionAt x.1.1 (strandBetween x.1.2 x.2) = Y}.ncard
      = 2 * {x : Fin g × Fin 6 | D.regionAt x.1 x.2 = Y}.ncard := by
  classical
  have hfib : ∀ j : Fin 6, (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      p.2 ≠ p.1 ∧ strandBetween p.1 p.2 = j).card = 2 := by decide
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x : (Fin g × Fin 4) × Fin 4 => (x.1.1, strandBetween x.1.2 x.2))
    (t := Finset.univ.filter fun x : Fin g × Fin 6 => D.regionAt x.1 x.2 = Y) (fun x hx => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      exact hx.2), Finset.sum_const_nat (m := 2) fun w hw => ?_, mul_comm]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  rw [← hfib w.2]
  refine Finset.card_bij' (fun x _ => (x.1.2, x.2)) (fun p _ => ((w.1, p.1), p.2)) ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · rintro x ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, congrArg Prod.snd h2⟩
  · rintro p ⟨h1, h2⟩
    exact ⟨⟨h1, by rw [h2]; exact hw⟩, by rw [h2]⟩
  · rintro ⟨⟨v, i⟩, k⟩ ⟨-, h2⟩
    simp [← congrArg Prod.fst h2]
  · intros; first | rfl | trivial

/-- **A region has Euler characteristic zero.** -/
theorem regionEulerChar_eq_zero (Y : D.Region) : D.regionEulerChar Y = 0 := by
  classical
  set φ : (Fin g × Fin 4) × Fin 4 → (Fin g × Fin 4) × Fin 4 :=
    fun x => (D.partner x.1, D.gluing x.1 x.2) with hφ
  set E := {x : (Fin g × Fin 4) × Fin 4 |
    x.2 ≠ x.1.2 ∧ D.regionAt x.1.1 (strandBetween x.1.2 x.2) = Y} with hE
  have hinv : ∀ x, φ (φ x) = x := fun x => by
    simp [hφ, D.partner_partner, D.gluing_partner]
  have hmem : ∀ x ∈ E, φ x ∈ E := by
    rintro x ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · show D.gluing x.1 x.2 ≠ (D.partner x.1).2
      rw [← D.gluing_apply]
      exact (D.gluing x.1).injective.ne h1
    · rw [← h2]
      exact (Quot.sound ⟨x.1, x.2, h1, rfl, rfl⟩).symm
  set A := {x ∈ E | toLex x.1 < toLex (D.partner x.1)} with hA
  set B := {x ∈ E | toLex (D.partner x.1) < toLex x.1} with hB
  have hU : E = A ∪ B := by
    ext x
    have hne : toLex x.1 ≠ toLex (D.partner x.1) := fun h =>
      D.partner_ne x.1 (toLex.injective h).symm
    simp only [hA, hB, Set.mem_union, Set.mem_ofPred_eq]
    rcases lt_or_gt_of_ne hne with h | h <;> tauto
  have hd : Disjoint A B := Set.disjoint_left.2 fun x h h' => lt_asymm h.2 h'.2
  have hcard : A.ncard = B.ncard := by
    refine Set.ncard_congr (fun x _ => φ x) (fun x hx => ⟨hmem x hx.1, ?_⟩)
      (fun x y _ _ h => by simpa only [hinv] using congrArg φ h)
      fun y hy => ⟨φ y, ⟨hmem y hy.1, ?_⟩, hinv y⟩
    · simpa [hφ, D.partner_partner] using hx.2
    · simpa [hφ, D.partner_partner] using hy.2
  have h2 := D.ncard_sides Y
  rw [← hE, hU, Set.ncard_union_eq hd, ← hcard] at h2
  have hA' : {x : (Fin g × Fin 4) × Fin 4 | x.2 ≠ x.1.2 ∧ toLex x.1 < toLex (D.partner x.1) ∧
      D.regionAt x.1.1 (strandBetween x.1.2 x.2) = Y} = A := by
    ext x
    simp only [hA, hE, Set.mem_ofPred_eq]
    tauto
  rw [regionEulerChar, hA']
  omega

/-- Three doubled colours are an admissible triple if their sum is even and at least twice each. -/
theorem isAdmissibleSpinTriple_iff_multiset {a b c : ℕ} {M : Multiset ℕ}
    (h : M = {a, b, c}) : IsAdmissibleSpinTriple ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) ↔
      Even M.sum ∧ ∀ x ∈ M, 2 * x ≤ M.sum := by
  subst h
  simp only [IsAdmissibleSpinTriple, Multiset.insert_eq_cons, Multiset.sum_cons,
    Multiset.sum_singleton, Multiset.mem_cons, Multiset.mem_singleton, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨-, h1, h2, h3, n, hn⟩
    rw [← add_div, ← add_div, div_eq_iff two_ne_zero] at hn
    have hn' : a + b + c = n * 2 := by exact_mod_cast hn
    rw [← add_div, div_le_div_iff_of_pos_right two_pos] at h1 h2 h3
    norm_cast at h1 h2 h3
    exact ⟨⟨n, by omega⟩, by omega, by omega, by omega⟩
  · rintro ⟨⟨n, hn⟩, h1, h2, h3⟩
    refine ⟨⟨a, b, c, by ring, by ring, by ring⟩, ?_, ?_, ?_, n, ?_⟩
    · rw [← add_div]; gcongr; norm_cast; omega
    · rw [← add_div]; gcongr; norm_cast; omega
    · rw [← add_div]; gcongr; norm_cast; omega
    · rw [← add_div, ← add_div, div_eq_iff two_ne_zero]; norm_cast; omega

variable {c : ConnectedComponents D.link → ℕ}

/-- **The only possible stable state** colours a region as its component of the link. -/
theorem isStableState_iff {s : D.Region → ℕ} : ShadowSum.IsStableState D.Adjoins D.edgeRegions c s ↔
    s = c ∘ D.regionComponent ∧
      ∀ v, IsAdmissibleSpinTuple fun j => (c (D.strand v j) : ℚ) / 2 := by
  constructor
  · intro h
    obtain ⟨r, -, hb, he⟩ := h.exists
    have h1 : ∀ v j, s (D.regionAt v j) = c (D.strand v j) := fun v j =>
      hb _ _ ⟨v, j, rfl, rfl⟩
    refine ⟨funext fun Y => Quot.inductionOn Y fun x => h1 x.1 x.2, fun v => ?_⟩
    have hrep : ∀ e, toLex e < toLex (D.partner e) →
        Even ((D.endComponents e).map c).sum ∧ ∀ x ∈ (D.endComponents e).map c,
          2 * x ≤ ((D.endComponents e).map c).sum := fun e hlt => by
      obtain ⟨-, -, -, h3, h4, h5, ⟨n, hn⟩, -⟩ := he ⟨e, hlt⟩
      simp only [edgeRegions, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, h1] at h3 h4 h5 hn
      simp only [D.endComponents_eq, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.mem_cons,
        Multiset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨n, by omega⟩, by omega, by omega, by omega⟩
    have h : ∀ i, IsAdmissibleSpinTriple ((c (D.strand v (cornerStrands i).1) : ℚ) / 2)
        ((c (D.strand v (cornerStrands i).2.1) : ℚ) / 2)
        ((c (D.strand v (cornerStrands i).2.2) : ℚ) / 2) := fun i => by
      refine (isAdmissibleSpinTriple_iff_multiset
        (M := (D.endComponents (v, i)).map c) (by simp [D.endComponents_eq])).2 ?_
      rcases lt_or_gt_of_ne fun h => D.partner_ne (v, i) (toLex.injective h).symm with hlt | hlt
      · exact hrep _ hlt
      · rw [← D.endComponents_partner]
        exact hrep _ (by rwa [D.partner_partner])
    exact ⟨h 0, h 1, (h 2).swap_left, (h 3).rotate⟩
  · rintro ⟨rfl, h⟩
    obtain ⟨M, hM⟩ := (Finset.univ.image fun x : Fin g × Fin 6 => c (D.strand x.1 x.2)).bddAbove
    have hle : ∀ v j, c (D.strand v j) ≤ M := fun v j =>
      hM (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(v, j), Finset.mem_univ _, rfl⟩))
    refine Filter.eventually_atTop.2 ⟨3 * M + 3, fun r hr => ⟨fun Y => ?_, ?_, ?_⟩⟩
    · refine Quot.inductionOn Y fun x => ?_
      have := hle x.1 x.2
      show c (D.strand x.1 x.2) ∈ levelColors r
      simp only [levelColors, Finset.mem_range]
      omega
    · rintro Y l ⟨v, j, rfl, rfl⟩
      rfl
    · rintro ⟨⟨v, i⟩, -⟩
      obtain ⟨h0, h1, h2, h3⟩ := h v
      have h' : IsAdmissibleSpinTriple ((c (D.strand v (cornerStrands i).1) : ℚ) / 2)
          ((c (D.strand v (cornerStrands i).2.1) : ℚ) / 2)
          ((c (D.strand v (cornerStrands i).2.2) : ℚ) / 2) := by
        fin_cases i
        exacts [h0, h1, h2.swap_left, h3.rotate.rotate]
      obtain ⟨⟨n, hn⟩, h4⟩ := (isAdmissibleSpinTriple_iff_multiset rfl).1 h'
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
        Multiset.mem_cons, Multiset.mem_singleton, forall_eq_or_imp, forall_eq] at hn h4
      have := hle v (cornerStrands i).1; have := hle v (cornerStrands i).2.1
      have := hle v (cornerStrands i).2.2
      show IsAdmissibleColorTriple r (c (D.strand v (cornerStrands i).1))
        (c (D.strand v (cornerStrands i).2.1)) (c (D.strand v (cornerStrands i).2.2))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨n, by omega⟩, ?_⟩ <;>
        (try simp only [levelColors, Finset.mem_range]) <;> omega

/-- A fourth root of `t` raised to the fourth power. -/
theorem fourthRoot_pow (t : ℂ) : (t ^ (1 / 4 : ℂ)) ^ 4 = t := by
  rw [one_div]
  exact Complex.cpow_nat_inv_pow t (by norm_num)

/-- The weight of a state on this shadow has factors at vertices and edges alone. -/
theorem stateWeight_eq (u : ℂˣ) (s : D.Region → ℕ) :
    ShadowSum.stateWeight D.regionAt D.edgeRegions D.regionEulerChar (fun _ => 1) (fun _ => 0) u s =
      (∏ v, tetrahedralCoefficient (u ^ 4) (s (D.regionAt v 0)) (s (D.regionAt v 1))
          (s (D.regionAt v 2)) (s (D.regionAt v 3)) (s (D.regionAt v 4)) (s (D.regionAt v 5))) *
        ∏ e ∈ Finset.univ.filter fun e => toLex e < toLex (D.partner e),
          (trihedralCoefficient (u ^ 4) (s (D.regionAt e.1 (cornerStrands e.2).1))
            (s (D.regionAt e.1 (cornerStrands e.2).2.1))
            (s (D.regionAt e.1 (cornerStrands e.2).2.2)))⁻¹ := by
  have h1 : (∏ᶠ Y, colorWeight (u ^ 4) (s Y) ^ D.regionEulerChar Y *
      LinkShadow.regionTwist u (s Y) 0) = 1 := by
    simp [D.regionEulerChar_eq_zero, LinkShadow.regionTwist, finprod_one]
  unfold ShadowSum.stateWeight
  simp only [edgeRegions]
  rw [h1, one_mul, finprod_eq_prod_of_fintype (α := Fin g),
    finprod_eq_prod_of_fintype (α := {e : Fin g × Fin 4 // toLex e < toLex (D.partner e)}),
    Finset.prod_subtype (Finset.univ.filter fun e : Fin g × Fin 4 => toLex e < toLex (D.partner e))
      (p := fun e => toLex e < toLex (D.partner e)) (F := Subtype.fintype _) (fun e => by simp)]
  simp [Matrix.cons_val_two]

/-- **The invariant of admissible colours** is the weight of the one state. -/
theorem coloredJones_eq {t : ℂ} (ht : t ≠ 0)
    (hc : ∀ v, IsAdmissibleSpinTuple fun j => (c (D.strand v j) : ℚ) / 2) :
    D.coloredJones c t =
      (∏ v, tetrahedralCoefficient (Units.mk0 t ht) (c (D.strand v 0)) (c (D.strand v 1))
          (c (D.strand v 2)) (c (D.strand v 3)) (c (D.strand v 4)) (c (D.strand v 5))) *
        ∏ e ∈ Finset.univ.filter fun e => toLex e < toLex (D.partner e),
          (trihedralCoefficient (Units.mk0 t ht) (c (D.strand e.1 (cornerStrands e.2).1))
            (c (D.strand e.1 (cornerStrands e.2).2.1))
            (c (D.strand e.1 (cornerStrands e.2).2.2)))⁻¹ := by
  have h : {s | ShadowSum.IsStableState D.Adjoins D.edgeRegions c s} = {c ∘ D.regionComponent} := by
    ext s
    exact ⟨fun h => (D.isStableState_iff.1 h).1, fun h => D.isStableState_iff.2 ⟨h, hc⟩⟩
  have hu : ∀ h, (Units.mk0 (t ^ (1 / 4 : ℂ)) h) ^ 4 = Units.mk0 t ht := fun _ =>
    Units.ext (fourthRoot_pow t)
  rw [coloredJones, dif_neg ht, shadowStateSum, ShadowSum.stableStateSum, h]
  refine finsum_mem_singleton.trans ((D.stateWeight_eq _ _).trans ?_)
  rw [hu]
  rfl

/-- Colours that are not admissible at some vertex have no state. -/
theorem coloredJones_eq_zero (t : ℂ)
    (hc : ¬∀ v, IsAdmissibleSpinTuple fun j => (c (D.strand v j) : ℚ) / 2) :
    D.coloredJones c t = 0 := by
  have h : {s | ShadowSum.IsStableState D.Adjoins D.edgeRegions c s} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun s hs => hc (D.isStableState_iff.1 hs).2
  rw [coloredJones]
  split_ifs
  · rfl
  · rw [shadowStateSum, ShadowSum.stableStateSum, h]
    exact finsum_mem_empty

end FundamentalShadowLink
