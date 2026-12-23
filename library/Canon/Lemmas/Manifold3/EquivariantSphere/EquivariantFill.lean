/-
Fills which are equivariant under a free group of translations.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.CellCone
import Canon.Lemmas.Manifold3.EquivariantSphere.TraceCurves
import Canon.Lemmas.Manifold3.EquivariantSphere.Translate
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Equivariant fills

A group of translations acts freely on the tetrahedra and carries a trace to disjoint or equal
traces.  Markers off all translates, moved along with the tetrahedra, and depths which grow
strictly as the regions shrink and tell the curves of all translates apart give fill data for the
trace whose fill is carried to itself or off itself.

## Main results

* `EquivariantSphere.exists_fillData_translate`
-/

open Set Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*} {T : Set (Finset V)} {τ : Set (V → ℝ)} {s s' : Finset V}

/-! ### The rim of a tetrahedron -/

/-- A point of the rim lies on a face. -/
theorem exists_mem_cell_erase [DecidableEq V] {p : V → ℝ} (hp : p ∈ rim s) :
    ∃ v ∈ s, p ∈ cell (s.erase v) := by
  obtain ⟨hc, v, hv, h0⟩ := hp
  refine ⟨v, hv, mem_cell_of_subset hc (Finset.erase_subset v s) fun u hu => ?_⟩
  by_cases huv : u = v
  · rw [huv, h0]
  · exact hc.1 u fun hus => hu (Finset.mem_erase.2 ⟨huv, hus⟩)

/-- A face lies on the rim. -/
theorem cell_erase_subset_rim [DecidableEq V] {v : V} (hv : v ∈ s) :
    cell (s.erase v) ⊆ rim s := fun _ hp =>
  ⟨cell_mono (Finset.erase_subset v s) hp, v, hv, hp.1 v (Finset.notMem_erase v s)⟩

/-- A simplex is convex. -/
theorem convex_cell (s : Finset V) : Convex ℝ (cell s) := fun p hp q hq a b ha hb hab =>
  ⟨fun v hv => by simp [hp.1 v hv, hq.1 v hv],
    fun v => by
      have := hp.2.1 v
      have := hq.2.1 v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity,
    by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2.2, hq.2.2, hab]⟩

/-- The rim of a tetrahedron is connected. -/
theorem isPreconnected_rim (hs : s.card = 4) : IsPreconnected (rim s) := by
  classical
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  obtain ⟨v, hv, hpv⟩ := exists_mem_cell_erase hp
  obtain ⟨w, hw, hqw⟩ := exists_mem_cell_erase hq
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (show 0 < ((s.erase v).erase w).card by
    have h₁ := Finset.card_erase_of_mem hv
    have h₂ := Finset.pred_card_le_card_erase (a := w) (s := s.erase v)
    omega)
  have hc : ∀ z, u ∈ s.erase z → centre {u} ∈ cell (s.erase z) := fun z hz =>
    cell_mono (Finset.singleton_subset_iff.2 hz) (centre_mem_cell (Finset.singleton_nonempty u))
  refine ⟨cell (s.erase v) ∪ cell (s.erase w),
    union_subset (cell_erase_subset_rim hv) (cell_erase_subset_rim hw), Or.inl hpv, Or.inr hqw,
    (convex_cell _).isPreconnected.union (centre {u})
      (hc v (Finset.mem_of_mem_erase hu)) (hc w ?_) (convex_cell _).isPreconnected⟩
  exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hu,
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)⟩

/-- The rim of a simplex is locally connected, as a retract of the simplex without its centre. -/
theorem locallyConnectedSpace_rim (s : Finset V) : LocallyConnectedSpace (rim s) := by
  have := (convex_cell s).locallyPathConnectedSpace
  have hU : IsOpen {w : cell s | radius s (w : V → ℝ) ≠ 0} :=
    isOpen_ne_fun ((continuous_radius s).comp continuous_subtype_val) continuous_const
  have := hU.locallyPathConnectedSpace
  let π : {w : cell s | radius s (w : V → ℝ) ≠ 0} → rim s :=
    fun w => ⟨rimPoint s w.1.1, rimPoint_mem_rim w.1.2 w.2⟩
  let i : rim s → {w : cell s | radius s (w : V → ℝ) ≠ 0} :=
    fun z => ⟨⟨z, z.2.1⟩, show radius s (z : V → ℝ) ≠ 0 by simp [radius_eq_one_of_mem_rim z.2]⟩
  have hr : Continuous fun w : {w : cell s | radius s (w : V → ℝ) ≠ 0} => radius s w.1.1 :=
    (continuous_radius s).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hπ : Continuous π := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.add ((hr.inv₀ fun w => w.2).smul
      ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const))
  have hi : Continuous i := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.subtype_mk _
  have : LocallyPathConnectedSpace (rim s) := (IsQuotientMap.of_inverse hi hπ fun z =>
    Subtype.ext (by simp [π, i, rimPoint, radius_eq_one_of_mem_rim z.2])).locallyPathConnectedSpace
  infer_instance

/-- Of two disjoint closed connected sets on the rim, one meeting the region cut off by the other
has a smaller region. -/
theorem region_ssubset (hs : s.card = 4) {c d : Set (V → ℝ)} {q x : V → ℝ}
    (hc : IsPreconnected c) (hd : IsPreconnected d) (hcc : IsClosed c) (hdc : IsClosed d)
    (hcs : c ⊆ rim s) (hds : d ⊆ rim s) (hdisj : Disjoint c d) (hdn : d.Nonempty)
    (hq : q ∈ rim s) (hqc : q ∉ c) (hqd : q ∉ d) (hxc : x ∈ c) (hxd : x ∈ region s d q) :
    region s c q ⊂ region s d q := by
  set Cc := connectedComponentIn (rim s \ c) q with hCc
  set Cd := connectedComponentIn (rim s \ d) q with hCd
  -- a set off `e` meeting the region of `e` stays in it
  have key : ∀ e e' : Set (V → ℝ), IsPreconnected e' → e' ⊆ rim s → Disjoint e' e →
      (e' ∩ region s e q).Nonempty → Disjoint (connectedComponentIn (rim s \ e) q) e' :=
    fun e e' he' hes hee ⟨y, hy, hyr⟩ => disjoint_left.2 fun z hz hze => hyr.2 <| by
      rw [connectedComponentIn_eq hz]
      exact he'.subset_connectedComponentIn hze
        (subset_sdiff.2 ⟨hes, hee⟩) hy
  have h₁ : Disjoint Cd c := key d c hc hcs hdisj ⟨x, hxc, hxd⟩
  have hsub : Cd ⊆ Cc := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨hq, hqd⟩)
    (subset_sdiff.2 ⟨(connectedComponentIn_subset _ _).trans sdiff_subset, h₁⟩)
  refine ssubset_iff_subset_ne.2 ⟨sdiff_subset_sdiff_right hsub, fun heq => ?_⟩
  -- equal regions would make the component of the marker open and closed
  obtain ⟨y, hy⟩ := hdn
  have hyd : y ∈ region s d q := ⟨hds hy, fun h => (connectedComponentIn_subset _ _ h).2 hy⟩
  have h₂ : Disjoint Cc d := key c d hd hds hdisj.symm ⟨y, hy, heq ▸ hyd⟩
  have hsub' : Cc ⊆ Cd := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨hq, hqc⟩)
    (subset_sdiff.2 ⟨(connectedComponentIn_subset _ _).trans sdiff_subset, h₂⟩)
  have := locallyConnectedSpace_rim s
  have : PreconnectedSpace (rim s) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_rim hs)
  have hopen : ∀ e : Set (V → ℝ), IsClosed e → q ∉ e →
      IsOpen (Subtype.val ⁻¹' connectedComponentIn (rim s \ e) q : Set (rim s)) := by
    intro e he hqe
    have h : (Subtype.val ⁻¹' connectedComponentIn (rim s \ e) q : Set (rim s)) =
        connectedComponentIn ((Subtype.val ⁻¹' e)ᶜ) ⟨q, hq⟩ := by
      rw [← (show Function.Injective (Subtype.val : rim s → V → ℝ) from
        Subtype.val_injective).preimage_image (connectedComponentIn ((Subtype.val ⁻¹' e)ᶜ) _)]
      congr 1
      refine Subset.antisymm ?_ ?_
      · intro z hz
        refine ⟨⟨z, (connectedComponentIn_subset _ _ hz).1⟩, ?_, rfl⟩
        have hpre : IsPreconnected
            (Subtype.val ⁻¹' connectedComponentIn (rim s \ e) q : Set (rim s)) := by
          rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset]
          · exact isPreconnected_connectedComponentIn
          · rw [Subtype.range_coe]
            exact (connectedComponentIn_subset _ _).trans sdiff_subset
        have hz' : (⟨z, (connectedComponentIn_subset _ _ hz).1⟩ : rim s) ∈
            Subtype.val ⁻¹' connectedComponentIn (rim s \ e) q := hz
        exact hpre.subset_connectedComponentIn (x := ⟨q, hq⟩)
          (show q ∈ connectedComponentIn (rim s \ e) q from
            mem_connectedComponentIn ((mem_sdiff q).2 ⟨hq, hqe⟩))
          (fun w hw => (connectedComponentIn_subset _ _ hw).2) hz'
      · refine (isPreconnected_connectedComponentIn.image _
          continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨⟨q, hq⟩, mem_connectedComponentIn
            (show (⟨q, hq⟩ : rim s) ∈ (Subtype.val ⁻¹' e)ᶜ from hqe), rfl⟩ ?_
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨w.2, fun hwe => connectedComponentIn_subset _ _ hw hwe⟩
    rw [h]
    exact ((he.preimage continuous_subtype_val).isOpen_compl).connectedComponentIn
  have hCeq : Cc = Cd := hsub'.antisymm hsub
  have hclosed : IsClosed (Subtype.val ⁻¹' Cc : Set (rim s)) := by
    refine closure_subset_iff_isClosed.1 fun z hz => ?_
    by_contra hzC
    -- a point of the closure off `e` belongs to the component
    have key' : ∀ e : Set (V → ℝ), IsClosed e → q ∉ e → (z : V → ℝ) ∉ e →
        (Subtype.val ⁻¹' connectedComponentIn (rim s \ e) q : Set (rim s)) =
          Subtype.val ⁻¹' Cc → False := by
      intro e he hqe hze h
      have ho : IsOpen (connectedComponentIn ((Subtype.val ⁻¹' e : Set (rim s))ᶜ) z) :=
        (he.preimage continuous_subtype_val).isOpen_compl.connectedComponentIn
      obtain ⟨w, hwz, hwC⟩ := mem_closure_iff.1 hz _ ho (mem_connectedComponentIn hze)
      rw [← h] at hwC hzC
      refine hzC ?_
      have hw' : (w : V → ℝ) ∈ connectedComponentIn (rim s \ e) z :=
        (isPreconnected_connectedComponentIn.image _
          continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨z, mem_connectedComponentIn hze, rfl⟩
          (by
            rintro _ ⟨u, hu, rfl⟩
            exact ⟨u.2, fun hue => connectedComponentIn_subset _ _ hu hue⟩)
          ⟨w, hwz, rfl⟩
      show (z : V → ℝ) ∈ connectedComponentIn (rim s \ e) q
      rw [connectedComponentIn_eq hwC, ← connectedComponentIn_eq hw']
      exact mem_connectedComponentIn ⟨z.2, hze⟩
    by_cases hzc : (z : V → ℝ) ∈ c
    · exact key' d hdc hqd (disjoint_left.1 hdisj hzc) (by rw [hCeq, hCd])
    · exact key' c hcc hqc hzc rfl
  have huniv := (IsClopen.eq_univ ⟨hclosed, hopen c hcc hqc⟩
    ⟨⟨q, hq⟩, mem_connectedComponentIn (x := q) ⟨hq, hqc⟩⟩).ge (mem_univ ⟨x, hcs hxc⟩)
  exact (connectedComponentIn_subset _ _ huniv).2 hxc

/-! ### Curves and translates -/

/-- A piece of a trace is connected. -/
theorem IsTrace.isPreconnected_piece {F : Finset V} {A : Set (V → ℝ)}
    (hA : IsArcPiece F A ∨ IsCirclePiece F A) : IsPreconnected A := by
  rcases hA with ⟨γ, hγ, -, rfl, -⟩ | ⟨f, hf, rfl, -⟩
  · exact isPreconnected_Icc.image γ hγ
  · exact isPreconnected_range hf.continuous

/-- Depths which tell the members of a finite family apart and are deeper for larger regions. -/
theorem exists_depth {α β : Type*} {𝒞 : Set α} (h : 𝒞.Finite) (R : α → Set β) :
    ∃ r : α → ℝ, (∀ c, r c ∈ Ioo (0 : ℝ) 1) ∧ InjOn r 𝒞 ∧
      ∀ c ∈ 𝒞, ∀ d ∈ 𝒞, R c ⊂ R d → r d < r c := by
  classical
  let C := h.toFinset
  let idx : α → ℕ := fun c => if hc : c ∈ C then C.equivFin ⟨c, hc⟩ else 0
  have hidx : ∀ c, idx c < C.card + 1 := fun c => by
    simp only [idx]
    split <;> omega
  let key : α → ℕ := fun c => (C.filter fun e => R c ⊂ R e).card * (C.card + 1) + idx c
  have hlt : ∀ a b : ℕ, a < b → 1 - ((a : ℝ) + 2)⁻¹ < 1 - ((b : ℝ) + 2)⁻¹ := fun a b hab => by
    have : ((b : ℝ) + 2)⁻¹ < ((a : ℝ) + 2)⁻¹ :=
      inv_strictAnti₀ (by positivity) (by exact_mod_cast Nat.add_lt_add_right hab 2)
    linarith
  refine ⟨fun c => 1 - ((key c : ℝ) + 2)⁻¹, fun c => ?_, fun c hc d hd he => ?_,
    fun c hc d hd hcd => hlt _ _ ?_⟩
  · have h₂ : ((key c : ℝ) + 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [(key c).cast_nonneg (α := ℝ)])
    exact ⟨by linarith, sub_lt_self _ (by positivity)⟩
  · have hk : key c = key d := by
      rcases lt_trichotomy (key c) (key d) with h' | h' | h'
      · exact absurd he (hlt _ _ h').ne
      · exact h'
      · exact absurd he (hlt _ _ h').ne'
    have hm := congrArg (· % (C.card + 1)) hk
    simp only [key, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hidx _)] at hm
    simp only [idx, show c ∈ C from h.mem_toFinset.2 hc, show d ∈ C from h.mem_toFinset.2 hd,
      dite_true] at hm
    exact congrArg Subtype.val (C.equivFin.injective (Fin.ext hm))
  · have hcard : (C.filter fun e => R d ⊂ R e).card < (C.filter fun e => R c ⊂ R e).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨d, ?_, ?_⟩)
      · exact fun e he => by
          simp only [Finset.mem_filter] at he ⊢
          exact ⟨he.1, hcd.trans he.2⟩
      · exact Finset.mem_filter.2 ⟨h.mem_toFinset.2 hd, hcd⟩
      · exact fun he => lt_irrefl _ (Finset.mem_filter.1 he).2
    have := hidx c
    have := hidx d
    simp only [key]
    nlinarith

variable {G : Subgroup (Equiv.Perm V)}

/-- Translations compose on finite sets. -/
theorem finsetCongr_mul (g h : Equiv.Perm V) (s : Finset V) :
    (g * h).finsetCongr s = g.finsetCongr (h.finsetCongr s) := by
  simp only [Equiv.finsetCongr_apply, Finset.map_map]
  rfl

/-- The identity keeps every finite set. -/
@[simp] theorem finsetCongr_one (s : Finset V) : (1 : Equiv.Perm V).finsetCongr s = s := by
  simp [Equiv.Perm.one_def]

/-- A translation which keeps every point keeps a tetrahedron only if it is trivial. -/
theorem eq_one_of_finsetCongr_eq {G : Subgroup (Equiv.Perm V)} (hcard : ∀ s ∈ T, s.card = 4)
    (hfree : ∀ g ∈ G, g ≠ 1 → ∀ p ∈ polyhedron T, translate g p ≠ p) {g : Equiv.Perm V}
    (hg : g ∈ G) (hs : s ∈ T) (h : g.finsetCongr s = s) : g = 1 := by
  by_contra hne
  refine hfree g hg hne (centre s)
    (mem_biUnion hs (centre_mem_cell (Finset.card_pos.1 (by rw [hcard s hs]; omega)))) ?_
  rw [translate_centre, h]

/-- Only finitely many translates of a trace meet a simplex. -/
theorem IsTrace.finite_translates (hτ : IsTrace T τ) (hcard : ∀ s ∈ T, s.card = 4)
    (hfin : ∀ v, {s ∈ T | v ∈ s}.Finite)
    (hG : ∀ g ∈ G, ∀ s ∈ T, g.finsetCongr s ∈ T)
    (hfree : ∀ g ∈ G, g ≠ 1 → ∀ p ∈ polyhedron T, translate g p ≠ p) (hs : s ∈ T) :
    {g ∈ G | (translate g '' τ ∩ cell s).Nonempty}.Finite := by
  obtain ⟨W, hW⟩ := hτ.isCompact.elim_finite_subcover (fun v : V => {p : V → ℝ | p v ≠ 0})
    (fun v => isOpen_ne_fun (continuous_apply v) continuous_const) fun p hp => by
      obtain ⟨F, -, -, hF⟩ := hτ.subset_skeleton hp
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ v ∈ F, p v ≠ 0 by rw [hF.2.2]; exact one_ne_zero)
      exact mem_iUnion.2 ⟨v, hv⟩
  refine Set.Finite.of_finite_image ((W.finite_toSet.biUnion fun v _ => hfin v).subset ?_)
    (f := fun g : Equiv.Perm V => g⁻¹.finsetCongr s) fun g hg g' hg' he => ?_
  · rintro _ ⟨g, ⟨hg, _, ⟨p, hp, rfl⟩, hps⟩, rfl⟩
    obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.1 (hW hp)
    refine mem_biUnion hv ⟨hG _ (inv_mem hg) s hs, ?_⟩
    have hp' : p ∈ cell (g⁻¹.finsetCongr s) := by
      rw [← translate_mem_cell_iff (f := g), ← finsetCongr_mul, mul_inv_cancel, finsetCongr_one]
      exact hps
    by_contra h
    exact hpv (hp'.1 v h)
  · have h1 : g⁻¹.finsetCongr s ∈ T := hG _ (inv_mem hg.1) s hs
    refine (inv_mul_eq_one.1 (eq_one_of_finsetCongr_eq hcard hfree
      (mul_mem (inv_mem hg'.1) hg.1) h1 ?_)).symm
    have hh : g.finsetCongr (g⁻¹.finsetCongr s) = s := by
      rw [← finsetCongr_mul, mul_inv_cancel, finsetCongr_one]
    rw [finsetCongr_mul, hh]
    exact he.symm

/-- Every tetrahedron has a point of its rim off all translates of a trace. -/
theorem IsTrace.exists_free_marker (hτ : IsTrace T τ) (hcard : ∀ s ∈ T, s.card = 4)
    (hfin : ∀ v, {s ∈ T | v ∈ s}.Finite)
    (hG : ∀ g ∈ G, ∀ s ∈ T, g.finsetCongr s ∈ T)
    (hfree : ∀ g ∈ G, g ≠ 1 → ∀ p ∈ polyhedron T, translate g p ≠ p) (hs : s ∈ T) :
    ∃ q ∈ rim s, ∀ g ∈ G, q ∉ translate g '' τ := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < s.card by rw [hcard s hs]; omega)
  let e : ℝ → V → ℝ := fun t => t • centre {a} + (1 - t) • centre {b}
  have he : ∀ t ∈ Icc (0 : ℝ) 1, e t ∈ cell {a, b} := fun t ht => convex_cell _
    (cell_mono (by simp) (centre_mem_cell (Finset.singleton_nonempty a)))
    (cell_mono (by simp) (centre_mem_cell (Finset.singleton_nonempty b))) ht.1 (by linarith [ht.2])
    (by ring)
  have hinj : Function.Injective e := fun t u htu => by
    simpa [e, centre, hab, Ne.symm hab] using congrFun htu a
  have hfin' : (⋃ g ∈ {g ∈ G | (translate g '' τ ∩ cell s).Nonempty},
      translate g '' (τ ∩ skeleton T 2)).Finite :=
    (hτ.finite_translates hcard hfin hG hfree hs).biUnion fun g _ =>
      hτ.finite_edge_points.image _
  obtain ⟨_, ⟨t, ht, rfl⟩, hne⟩ :=
    (((Icc_infinite (zero_lt_one' ℝ)).image hinj.injOn).sdiff hfin').nonempty
  have hsub : ({a, b} : Finset V) ⊆ s := by
    simp [Finset.insert_subset_iff, ha, hb]
  obtain ⟨c, hc, hcab⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a, b} : Finset V).card < s.card by
      rw [Finset.card_pair hab, hcard s hs]; omega)
  refine ⟨e t, ⟨cell_mono hsub (he t ht), c, hc, (he t ht).1 c hcab⟩, ?_⟩
  rintro g hg ⟨p, hp, hpe⟩
  refine hne (mem_biUnion ⟨hg, e t, ⟨p, hp, hpe⟩, cell_mono hsub (he t ht)⟩ ⟨p, ⟨hp, ?_⟩, hpe⟩)
  refine ⟨g⁻¹.finsetCongr {a, b}, ?_, ⟨_, hG _ (inv_mem hg) s hs, Finset.map_subset_map.2 hsub⟩, ?_⟩
  · rw [Equiv.finsetCongr_apply, Finset.card_map]
    exact Finset.card_le_two
  · rw [← translate_mem_cell_iff (f := g), ← finsetCongr_mul, mul_inv_cancel, hpe, finsetCongr_one]
    exact he t ht

/-- A point of a ray tells its tetrahedron, share and end unless the share is one. -/
theorem radial_eq_radial (hs : s.card = 4) (hs' : s'.card = 4) {t t' : ℝ} {y y' : V → ℝ}
    (hy : y ∈ rim s) (hy' : y' ∈ rim s') (ht : t ∈ Ioc (0 : ℝ) 1) (ht' : t' ∈ Ioc (0 : ℝ) 1)
    (h : radial s t y = radial s' t' y') :
    (t = 1 ∧ t' = 1 ∧ y = y') ∨ (s = s' ∧ t = t' ∧ y = y') := by
  -- a share below one puts the point inside
  have hint : ∀ {a a' : Finset V} {u u' : ℝ} {z z' : V → ℝ}, a.card = 4 → a'.card = 4 →
      z ∈ rim a → z' ∈ rim a' → u ∈ Ioc (0 : ℝ) 1 → u' ∈ Ioc (0 : ℝ) 1 →
      radial a u z = radial a' u' z' → u < 1 → a = a' := by
    intro a a' u u' z z' ha ha' hz hz' hu hu' he hu1
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (ha'.trans ha.symm).le
    by_contra hv'
    have h0 := congrFun he v
    have h1 := hz.1.2.1 v
    rw [(radial_mem_cell hz'.1 hu'.1.le hu'.2).1 v hv'] at h0
    simp only [radial, Pi.add_apply, Pi.smul_apply, smul_eq_mul, centre_of_mem hv, ha] at h0
    push_cast at h0
    nlinarith [mul_nonneg hu.1.le h1]
  have hsame : s = s' → t = t' ∧ y = y' := by
    rintro rfl
    have hne := nonempty_of_mem_cell hy.1
    refine ⟨?_, ?_⟩
    · simpa [radius_radial hne ht.1.le, radius_radial hne ht'.1.le, radius_eq_one_of_mem_rim hy,
        radius_eq_one_of_mem_rim hy'] using congrArg (radius s) h
    · simpa [rimPoint_radial hy ht.1, rimPoint_radial hy' ht'.1] using congrArg (rimPoint s) h
  rcases ht.2.lt_or_eq with h1 | h1
  · have := hint hs hs' hy hy' ht ht' h h1
    exact Or.inr ⟨this, hsame this⟩
  rcases ht'.2.lt_or_eq with h1' | h1'
  · have := hint hs' hs hy' hy ht' ht h.symm h1'
    exact Or.inr ⟨this.symm, hsame this.symm⟩
  subst h1 h1'
  exact Or.inl ⟨rfl, rfl, by simpa [radial] using h⟩

/-- A point of a fill lies on a wall or on a cap. -/
theorem mem_fill {q : Finset V → V → ℝ} {r : Finset V → Set (V → ℝ) → ℝ} {p : V → ℝ} :
    p ∈ fill T τ q r ↔ ∃ s ∈ T, ∃ x ∈ τ ∩ rim s, ∃ t y, radial s t y = p ∧
      ((y ∈ curveAt τ s x ∧ t ∈ Icc (r s (curveAt τ s x)) 1) ∨
        (y ∈ region s (curveAt τ s x) (q s) ∧ t = r s (curveAt τ s x))) := by
  simp only [fill, mem_iUnion, mem_union, mem_image2, mem_image, exists_prop]
  constructor
  · rintro ⟨s, hs, x, hx, ⟨t, ht, y, hy, rfl⟩ | ⟨y, hy, rfl⟩⟩
    · exact ⟨s, hs, x, hx, t, y, rfl, Or.inl ⟨hy, ht⟩⟩
    · exact ⟨s, hs, x, hx, _, y, rfl, Or.inr ⟨hy, rfl⟩⟩
  · rintro ⟨s, hs, x, hx, t, y, rfl, ⟨hy, ht⟩ | ⟨hy, rfl⟩⟩
    · exact ⟨s, hs, x, hx, Or.inl ⟨t, ht, y, hy, rfl⟩⟩
    · exact ⟨s, hs, x, hx, Or.inr ⟨y, hy, rfl⟩⟩

/-- A curve moved with the trace. -/
theorem translate_image_curveAt {σ : Set (V → ℝ)} {x : V → ℝ} (hx : x ∈ σ ∩ rim s)
    (g : Equiv.Perm V) :
    translate g '' curveAt σ s x =
      curveAt (translate g '' σ) (g.finsetCongr s) (translate g x) := by
  rw [curveAt, (translate g).image_connectedComponentIn hx, image_inter (translate g).injective,
    translate_image_rim, curveAt]

/-- A curve of a closed set is closed. -/
theorem isClosed_curveAt {σ : Set (V → ℝ)} (h : IsClosed (σ ∩ rim s)) (x : V → ℝ) :
    IsClosed (curveAt σ s x) := by
  by_cases hx : x ∈ σ ∩ rim s
  · rw [curveAt, connectedComponentIn_eq_image hx]
    exact h.isClosedMap_subtype_val _ isClosed_connectedComponent
  · rw [curveAt, connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- **Equivariant fill data**: the fill is carried to itself with the trace and off itself with
it. -/
theorem exists_fillData_translate (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hG : ∀ g ∈ G, ∀ s ∈ T, g.finsetCongr s ∈ T)
    (hfree : ∀ g ∈ G, g ≠ 1 → ∀ p ∈ polyhedron T, translate g p ≠ p)
    (hτG : ∀ g ∈ G, translate g '' τ = τ ∨ Disjoint τ (translate g '' τ)) :
    ∃ q r, IsFillData T τ q r ∧ ∀ g ∈ G,
      translate g '' fill T τ q r = fill T τ q r ∨
        Disjoint (fill T τ q r) (translate g '' fill T τ q r) := by
  classical
  -- representatives of the orbits of tetrahedra
  let st : Setoid (Finset V) :=
    ⟨fun a b => ∃ g ∈ G, g.finsetCongr a = b, fun a => ⟨1, one_mem G, finsetCongr_one a⟩,
      fun {a b} ⟨g, hg, h⟩ => ⟨g⁻¹, inv_mem hg, by
        rw [← h, ← finsetCongr_mul, inv_mul_cancel, finsetCongr_one]⟩,
      fun {a b c} ⟨g, hg, h⟩ ⟨g', hg', h'⟩ => ⟨g' * g, mul_mem hg' hg, by
        rw [finsetCongr_mul, h, h']⟩⟩
  let rep : Finset V → Finset V := fun s => (Quotient.mk st s).out
  have hrep : ∀ g ∈ G, ∀ s, rep (g.finsetCongr s) = rep s := fun g hg s =>
    congrArg Quotient.out (Quotient.sound (s := st) ⟨g, hg, rfl⟩).symm
  have hex : ∀ s, ∃ g ∈ G, g.finsetCongr (rep s) = s := fun s => Quotient.mk_out (s := st) s
  choose σ hσG hσ using hex
  have hrepT : ∀ s ∈ T, rep s ∈ T := fun s hs => by
    have h := hG _ (inv_mem (hσG s)) s hs
    nth_rw 2 [← hσ s] at h
    rwa [← finsetCongr_mul, inv_mul_cancel, finsetCongr_one] at h
  have hσmul : ∀ g ∈ G, ∀ s ∈ T, σ (g.finsetCongr s) = g * σ s := fun g hg s hs => by
    refine (inv_mul_eq_one.1 (eq_one_of_finsetCongr_eq hT.card_eq hfree
      (mul_mem (inv_mem (mul_mem hg (hσG s))) (hσG _)) (hrepT s hs) ?_)).symm
    have h := hσ (g.finsetCongr s)
    rw [hrep g hg s] at h
    rw [finsetCongr_mul, h, ← eq_comm]
    rw [← (g * σ s).finsetCongr.injective.eq_iff, ← finsetCongr_mul, mul_inv_cancel,
      finsetCongr_one, finsetCongr_mul, hσ s]
  -- markers
  have hq₀ : ∀ s, ∃ q : V → ℝ, s ∈ T → q ∈ rim s ∧ ∀ g ∈ G, q ∉ translate g '' τ := fun s => by
    by_cases hs : s ∈ T
    · obtain ⟨q, h⟩ := hτ.exists_free_marker hT.card_eq hT.finite_star hG hfree hs
      exact ⟨q, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose q₀ hq₀ using hq₀
  let q : Finset V → V → ℝ := fun s => translate (σ s) (q₀ (rep s))
  have hq : ∀ s ∈ T, q s ∈ rim s ∧ ∀ g ∈ G, q s ∉ translate g '' τ := fun s hs => by
    obtain ⟨h₁, h₂⟩ := hq₀ _ (hrepT s hs)
    refine ⟨by simpa only [q, hσ s] using translate_mem_rim_iff (f := σ s).2 h₁, ?_⟩
    rintro g hg ⟨p, hp, hpe⟩
    refine h₂ _ (mul_mem (inv_mem (hσG s)) hg) ⟨p, hp, (translate (σ s)).injective ?_⟩
    rw [← translate_mul, mul_inv_cancel_left, hpe]
  have hqmul : ∀ g ∈ G, ∀ s ∈ T, q (g.finsetCongr s) = translate g (q s) := fun g hg s hs => by
    simp only [q, hσmul g hg s hs, hrep g hg s, translate_mul]
  -- the curves of all translates
  let 𝒞 : Finset V → Set (Set (V → ℝ)) := fun s =>
    ⋃ g ∈ {g | g ∈ G}, curveAt (translate g '' τ) s '' (translate g '' τ ∩ rim s)
  have hmem : ∀ g ∈ G, ∀ s, ∀ x ∈ τ ∩ rim s,
      translate g '' curveAt τ s x ∈ 𝒞 (g.finsetCongr s) := fun g hg s x hx =>
    mem_biUnion hg ⟨translate g x,
      ⟨mem_image_of_mem _ hx.1, translate_mem_rim_iff.2 hx.2⟩, (translate_image_curveAt hx g).symm⟩
  have h𝒞fin : ∀ s ∈ T, (𝒞 s).Finite := fun s hs => by
    refine ((hτ.finite_translates hT.card_eq hT.finite_star hG hfree hs).biUnion fun g hg =>
      (hτ.finite_curves hT (hG _ (inv_mem hg.1) s hs)).image (translate g '' ·)).subset ?_
    intro c hc
    obtain ⟨g, hg, x, hx, rfl⟩ := mem_iUnion₂.1 hc
    obtain ⟨y, hy, rfl⟩ := hx.1
    have hy' : y ∈ τ ∩ rim (g⁻¹.finsetCongr s) := ⟨hy, by
      rw [← translate_mem_rim_iff (f := g), ← finsetCongr_mul, mul_inv_cancel, finsetCongr_one]
      exact hx.2⟩
    refine mem_biUnion ⟨hg, _, hx.1, hx.2.1⟩ ⟨_, ⟨y, hy', rfl⟩, ?_⟩
    show translate g '' curveAt τ (g⁻¹.finsetCongr s) y = _
    rw [translate_image_curveAt hy' g, ← finsetCongr_mul, mul_inv_cancel, finsetCongr_one]
  have hprop : ∀ s ∈ T, ∀ c ∈ 𝒞 s, IsPreconnected c ∧ IsClosed c ∧ c ⊆ rim s ∧ c.Nonempty ∧
      q s ∉ c := by
    intro s hs c hc
    obtain ⟨g, hg, x, hx, rfl⟩ := mem_iUnion₂.1 hc
    have hcl : IsClosed (translate g '' τ ∩ rim s) := by
      refine ((hτ.isCompact.image (translate g).continuous).isClosed).inter ?_
      have h : rim s = ⋃ v ∈ (s : Set V), cell (s.erase v) := by
        ext p
        simp only [mem_iUnion, Finset.mem_coe, exists_prop]
        exact ⟨exists_mem_cell_erase, fun ⟨v, hv, hp⟩ => cell_erase_subset_rim hv hp⟩
      rw [h]
      exact s.finite_toSet.isClosed_biUnion fun v _ => isClosed_cell _
    exact ⟨isPreconnected_connectedComponentIn, isClosed_curveAt hcl x,
      (connectedComponentIn_subset _ _).trans inter_subset_right,
      ⟨x, mem_connectedComponentIn hx⟩, fun h =>
        (hq s hs).2 g hg (connectedComponentIn_subset _ _ h).1⟩
  -- depths
  have hr₀ : ∀ s, ∃ r : Set (V → ℝ) → ℝ, s ∈ T → (∀ c, r c ∈ Ioo (0 : ℝ) 1) ∧
      InjOn r (𝒞 s) ∧ ∀ c ∈ 𝒞 s, ∀ d ∈ 𝒞 s, region s c (q s) ⊂ region s d (q s) → r d < r c :=
    fun s => by
      by_cases hs : s ∈ T
      · obtain ⟨r, hr⟩ := exists_depth (h𝒞fin s hs) fun c => region s c (q s)
        exact ⟨r, fun _ => hr⟩
      · exact ⟨0, fun h => absurd h hs⟩
  choose r₀ hr₀ using hr₀
  let r : Finset V → Set (V → ℝ) → ℝ := fun s c => r₀ (rep s) (translate (σ s)⁻¹ '' c)
  have hrmul : ∀ g ∈ G, ∀ s ∈ T, ∀ c, r (g.finsetCongr s) (translate g '' c) = r s c :=
    fun g hg s hs c => by
      simp only [r, hσmul g hg s hs, hrep g hg s, image_image, ← translate_mul, mul_inv_rev,
        inv_mul_cancel_right]
  -- curves of a tetrahedron moved to the representative
  have hback : ∀ s ∈ T, ∀ c ∈ 𝒞 s, translate (σ s)⁻¹ '' c ∈ 𝒞 (rep s) := by
    intro s hs c hc
    obtain ⟨g, hg, x, hx, rfl⟩ := mem_iUnion₂.1 hc
    have hrs : (σ s)⁻¹.finsetCongr s = rep s := by
      rw [← (σ s).finsetCongr.injective.eq_iff, ← finsetCongr_mul, mul_inv_cancel, finsetCongr_one,
        hσ s]
    refine mem_biUnion (show (σ s)⁻¹ * g ∈ G from mul_mem (inv_mem (hσG s)) hg)
      ⟨translate (σ s)⁻¹ x, ?_, ?_⟩
    · obtain ⟨⟨y, hy, rfl⟩, hys⟩ := hx
      exact ⟨⟨y, hy, translate_mul⟩, hrs ▸ translate_mem_rim_iff.2 hys⟩
    · rw [translate_image_curveAt hx, hrs, image_image]
      simp only [translate_mul]
  have hrord : ∀ s ∈ T, ∀ c ∈ 𝒞 s, ∀ d ∈ 𝒞 s,
      region s c (q s) ⊂ region s d (q s) → r s d < r s c := by
    intro s hs c hc d hd hcd
    have hrs : (σ s)⁻¹.finsetCongr s = rep s := by
      rw [← (σ s).finsetCongr.injective.eq_iff, ← finsetCongr_mul, mul_inv_cancel, finsetCongr_one,
        hσ s]
    have hqr : translate (σ s)⁻¹ (q s) = q (rep s) := by
      rw [← hqmul _ (inv_mem (hσG s)) s hs, hrs]
    refine (hr₀ _ (hrepT s hs)).2.2 _ (hback s hs c hc) _ (hback s hs d hd) ?_
    rw [← hqr, ← hrs, ← translate_image_region (hq s hs).1 (hprop s hs c hc).2.2.2.2,
      ← translate_image_region (hq s hs).1 (hprop s hs d hd).2.2.2.2]
    exact ((translate _).injective.injOn.image_ssubset_image_iff (subset_univ _)
      (subset_univ _)).2 hcd
  have hrinj : ∀ s ∈ T, InjOn (r s) (𝒞 s) := fun s hs c hc d hd he =>
    (image_eq_image (translate _).injective).1
      ((hr₀ _ (hrepT s hs)).2.1 (hback s hs c hc) (hback s hs d hd) he)
  have hτ1 : translate (1 : Equiv.Perm V) '' τ = τ := by simp [translate_one]
  have hcur : ∀ s ∈ T, ∀ x ∈ τ ∩ rim s, curveAt τ s x ∈ 𝒞 s := fun s _ x hx => by
    simpa only [finsetCongr_one, translate_one, image_id'] using hmem 1 (one_mem G) s x hx
  have hdata : IsFillData T τ q r :=
    ⟨fun s hs => ⟨(hq s hs).1, fun h => (hq s hs).2 1 (one_mem G) (hτ1.symm ▸ h)⟩,
      fun s hs x _ => (hr₀ _ (hrepT s hs)).1 _,
      fun s hs x hx y hy h => hrord s hs _ (hcur s hs x hx) _ (hcur s hs y hy) h⟩
  refine ⟨q, r, hdata, fun g hg => ?_⟩
  -- the moved fill
  have hmove : ∀ {p}, p ∈ fill T τ q r → ∃ s ∈ T, ∃ x ∈ τ ∩ rim (g⁻¹.finsetCongr s), ∃ t y,
      radial s t y = translate g p ∧
      ((y ∈ translate g '' curveAt τ (g⁻¹.finsetCongr s) x ∧
          t ∈ Icc (r s (translate g '' curveAt τ (g⁻¹.finsetCongr s) x)) 1) ∨
        (y ∈ region s (translate g '' curveAt τ (g⁻¹.finsetCongr s) x) (q s) ∧
          t = r s (translate g '' curveAt τ (g⁻¹.finsetCongr s) x))) := by
    intro p hp
    obtain ⟨s, hs, x, hx, t, y, rfl, h⟩ := mem_fill.1 hp
    have hinv : g⁻¹.finsetCongr (g.finsetCongr s) = s := by
      rw [← finsetCongr_mul, inv_mul_cancel, finsetCongr_one]
    refine ⟨g.finsetCongr s, hG g hg s hs, x, by rwa [hinv], t, translate g y,
      translate_radial.symm, ?_⟩
    rw [hinv, hrmul g hg s hs, hqmul g hg s hs,
      ← translate_image_region (hq s hs).1 fun hh => hdata.marker_mem s hs |>.2
        (connectedComponentIn_subset _ _ hh).1]
    exact h.imp (And.imp_left (mem_image_of_mem _)) (And.imp_left (mem_image_of_mem _))
  rcases hτG g hg with heq | hdisj
  · left
    -- a translation keeping the trace keeps the fill
    have key : ∀ h ∈ G, translate h '' τ = τ → translate h '' fill T τ q r ⊆ fill T τ q r := by
      rintro h hh heqh _ ⟨p, hp, rfl⟩
      obtain ⟨s, hs, x, hx, t, y, rfl, hty⟩ := mem_fill.1 hp
      refine mem_fill.2 ⟨h.finsetCongr s, hG h hh s hs, translate h x,
        ⟨heqh ▸ mem_image_of_mem _ hx.1, translate_mem_rim_iff.2 hx.2⟩, t, translate h y,
        translate_radial.symm, ?_⟩
      have hc := translate_image_curveAt hx h
      rw [heqh] at hc
      rw [← hc, hrmul h hh s hs, hqmul h hh s hs,
        ← translate_image_region (hq s hs).1 fun hh' => (hdata.marker_mem s hs).2
          (connectedComponentIn_subset _ _ hh').1]
      exact hty.imp (And.imp_left (mem_image_of_mem _)) (And.imp_left (mem_image_of_mem _))
    refine (key g hg heq).antisymm ?_
    have hτi : translate g⁻¹ '' τ = τ := by
      conv_lhs => rw [← heq, image_image]
      simp [← translate_mul, translate_one]
    have h := image_mono (f := translate g) (key g⁻¹ (inv_mem hg) hτi)
    simpa [image_image, ← translate_mul, translate_one] using h
  · right
    rw [disjoint_left]
    rintro _ hp ⟨p, hp', rfl⟩
    obtain ⟨s, hs, x, hx, t, y, he, h⟩ := mem_fill.1 hp
    obtain ⟨s', hs', x', hx', t', y', he', h'⟩ := hmove hp'
    set c := curveAt τ s x with hc
    set c' := translate g '' curveAt τ (g⁻¹.finsetCongr s') x' with hc'
    have hcC : c ∈ 𝒞 s := hcur s hs x hx
    have hcC' : c' ∈ 𝒞 s' := by
      have h0 := hmem g hg _ x' hx'
      rwa [← finsetCongr_mul, mul_inv_cancel, finsetCongr_one] at h0
    have hcτ : c ⊆ τ := (connectedComponentIn_subset _ _).trans inter_subset_left
    have hcτ' : c' ⊆ translate g '' τ :=
      image_mono ((connectedComponentIn_subset _ _).trans inter_subset_left)
    have hcd : Disjoint c c' := hdisj.mono hcτ hcτ'
    obtain ⟨hr0, hr1⟩ := (hr₀ _ (hrepT s hs)).1 (translate (σ s)⁻¹ '' c)
    obtain ⟨hr0', hr1'⟩ := (hr₀ _ (hrepT s' hs')).1 (translate (σ s')⁻¹ '' c')
    change 0 < r s c at hr0
    change r s c < 1 at hr1
    change 0 < r s' c' at hr0'
    change r s' c' < 1 at hr1'
    obtain ⟨hpc, hclc, hcs, hcn, hqc⟩ := hprop s hs c hcC
    obtain ⟨hpc', hclc', hcs', hcn', hqc'⟩ := hprop s' hs' c' hcC'
    have hy : y ∈ rim s := h.elim (fun h => hcs h.1) fun h => h.1.1
    have hy' : y' ∈ rim s' := h'.elim (fun h => hcs' h.1) fun h => h.1.1
    have ht : t ∈ Ioc (0 : ℝ) 1 :=
      h.elim (fun h => ⟨hr0.trans_le h.2.1, h.2.2⟩) fun h => ⟨h.2 ▸ hr0, h.2 ▸ hr1.le⟩
    have ht' : t' ∈ Ioc (0 : ℝ) 1 :=
      h'.elim (fun h => ⟨hr0'.trans_le h.2.1, h.2.2⟩) fun h => ⟨h.2 ▸ hr0', h.2 ▸ hr1'.le⟩
    rcases radial_eq_radial (hT.card_eq s hs) (hT.card_eq s' hs') hy hy' ht ht'
      (he.trans he'.symm) with ⟨h1, h1', rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases h with h | h
      · rcases h' with h' | h'
        · exact disjoint_left.1 hcd h.1 h'.1
        · exact hr1'.ne (h'.2.symm.trans h1')
      · exact hr1.ne (h.2.symm.trans h1)
    · rcases h with h | h <;> rcases h' with h' | h'
      · exact disjoint_left.1 hcd h.1 h'.1
      · exact not_lt.2 (h'.2 ▸ h.2.1) (hrord s hs c hcC c' hcC' (region_ssubset (hT.card_eq s hs)
          hpc hpc' hclc hclc' hcs hcs' hcd hcn' (hq s hs).1 hqc hqc' h.1 h'.1))
      · exact not_lt.2 (h.2 ▸ h'.2.1) (hrord s hs c' hcC' c hcC (region_ssubset (hT.card_eq s hs)
          hpc' hpc hclc' hclc hcs' hcs hcd.symm hcn (hq s hs).1 hqc' hqc h'.1 h.1))
      · exact (disjoint_left.1 hcd hcn.some_mem)
          (hrinj s hs hcC hcC' (h.2.symm.trans h'.2) ▸ hcn.some_mem)

end EquivariantSphere

end
