/-
The curves of a trace on the rim of a tetrahedron.
-/
import Canon.Lemmas.Jordan.ArcCycles
import Canon.Lemmas.Jordan.InnermostCurve
import Canon.Lemmas.Jordan.PuncturedSphere
import Canon.Lemmas.Manifold3.EquivariantSphere.RimChart
import Canon.Lemmas.Manifold3.EquivariantSphere.Setting
import Canon.Lemmas.Topology.FiniteClosedPieces

/-!
# Curves of a trace

On the rim of a tetrahedron a trace is a finite disjoint union of Jordan curves: in each triangle
it is arcs and circles, and an end of an arc lies inside one edge, where the arc of the other
triangle at that edge goes on.  Each curve has a product neighbourhood in the rim and cuts off
from any marker a closed disc; the discs of two curves are nested or disjoint.

## Main results

* `EquivariantSphere.IsTrace.exists_curves`: the curves.
* `EquivariantSphere.IsTrace.exists_region_disc`: regions are discs.
* `EquivariantSphere.IsTrace.region_cases`: regions are nested or disjoint.
* `EquivariantSphere.IsTrace.exists_chart`: the product neighbourhoods.
-/

open Set Metric Topology Jordan

noncomputable section

namespace EquivariantSphere

variable {V : Type*} {T : Set (Finset V)} {τ : Set (V → ℝ)} {s : Finset V} {x y q : V → ℝ}

/-- A point of a simplex with a vanishing coordinate lies on the opposite face. -/
theorem mem_cell_erase_iff [DecidableEq V] (hx : x ∈ cell s) {v : V} :
    x ∈ cell (s.erase v) ↔ x v = 0 := by
  refine ⟨fun h => h.1 v (Finset.notMem_erase v s), fun h =>
    mem_cell_of_subset hx (Finset.erase_subset v s) fun u hu => ?_⟩
  by_cases huv : u = v
  · rw [huv, h]
  · exact hx.1 u fun hus => hu (Finset.mem_erase.2 ⟨huv, hus⟩)

/-- A point of a trace in a tetrahedron has at most two vanishing coordinates there. -/
theorem IsTrace.eq_or_eq_of_eq_zero (hτ : IsTrace T τ) (hs : s.card = 4) (hx : x ∈ τ)
    (hxs : x ∈ cell s) {u v w : V} (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) (huv : u ≠ v)
    (hxu : x u = 0) (hxv : x v = 0) (hxw : x w = 0) : w = u ∨ w = v := by
  classical
  by_contra h
  push Not at h
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (((s.erase u).erase v).erase w).card = 1 by
    rw [Finset.card_erase_of_mem (by simp [h.1, h.2, hw]),
      Finset.card_erase_of_mem (by simp [huv.symm, hv]), Finset.card_erase_of_mem hu, hs])
  have hzs : z ∈ s ∧ z ≠ u ∧ z ≠ v ∧ z ≠ w := by
    have : z ∈ ((s.erase u).erase v).erase w := by simp [hz]
    simp only [Finset.mem_erase] at this
    tauto
  refine hτ.avoids_vertices x hx z ?_
  rw [← hxs.2.2]
  refine (Finset.sum_eq_single_of_mem z hzs.1 fun b hb hbz => ?_).symm
  by_cases hbu : b = u
  · rw [hbu, hxu]
  by_cases hbv : b = v
  · rw [hbv, hxv]
  by_cases hbw : b = w
  · rw [hbw, hxw]
  have : b ∈ ((s.erase u).erase v).erase w := by simp [hbu, hbv, hbw, hb]
  exact absurd (Finset.mem_singleton.1 (hz ▸ this)) hbz

/-- **The curves of a trace** on a rim are finitely many disjoint Jordan curves. -/
theorem IsTrace.exists_curves (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hs : s ∈ T) :
    ∃ 𝒞 : Set (Set (V → ℝ)), 𝒞.Finite ∧ (∀ C ∈ 𝒞, IsJordanCurve C) ∧ 𝒞.PairwiseDisjoint id ∧
      ⋃₀ 𝒞 = τ ∩ rim s := by
  classical
  have hs4 := hT.card_eq s hs
  have hcard : ∀ v ∈ s, (s.erase v).card = 3 := fun v hv => by
    rw [Finset.card_erase_of_mem hv, hs4]
  choose S hSfin hSpc hSdis hSeq using fun v : s =>
    hτ.exists_pieces (s.erase (v : V)) (hcard v v.2) ⟨s, hs, Finset.erase_subset _ _⟩
  have hfinS : Finite (Σ v : s, S v) := by
    have := fun v : s => (hSfin v).to_subtype
    infer_instance
  have := Fintype.ofFinite (Σ v : s, S v)
  let I : Finset (Σ v : s, S v) :=
    Finset.univ.filter fun i => IsArcPiece (s.erase (i.1 : V)) i.2.1
  have hI : ∀ i, i ∈ I ↔ IsArcPiece (s.erase (i.1 : V)) i.2.1 := fun i => by simp [I]
  have hγ' : ∀ i : Σ v : s, S v, ∃ γ : ℝ → V → ℝ, IsArcPiece (s.erase (i.1 : V)) i.2.1 →
      ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = i.2.1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ rim (s.erase (i.1 : V)) ↔ t = 0 ∨ t = 1 := fun i => by
    by_cases h : IsArcPiece (s.erase (i.1 : V)) i.2.1
    · obtain ⟨γ, h1, h2, h3, -, h4⟩ := id h
      exact ⟨γ, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose γ hγ using hγ'
  -- the pieces and their ends
  have hsub : ∀ i : Σ v : s, S v, i.2.1 ⊆ τ ∩ cell (s.erase (i.1 : V)) := fun i =>
    hSeq i.1 ▸ subset_sUnion_of_mem i.2.2
  have hend : ∀ i ∈ I, ∀ x, x ∈ i.2.1 ∧ x ∈ rim (s.erase (i.1 : V)) ↔
      x = γ i 0 ∨ x = γ i 1 := fun i hi x => by
    obtain ⟨-, -, himg, hr⟩ := hγ i ((hI i).1 hi)
    rw [← himg]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hxr⟩
      rcases (hr t ht).1 hxr with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨mem_image_of_mem _ (by simp), (hr 0 (by simp)).2 (Or.inl rfl)⟩,
        ⟨mem_image_of_mem _ (by simp), (hr 1 (by simp)).2 (Or.inr rfl)⟩]
  -- the pieces at a point: one in each triangle
  have hone : ∀ i j : Σ v : s, S v, i.1 = j.1 → ∀ x, x ∈ i.2.1 → x ∈ j.2.1 → i = j := by
    rintro ⟨v, A, hA⟩ ⟨w, B, hB⟩ rfl x hxA hxB
    have hAB : A = B := by
      by_contra hne
      exact disjoint_left.1 (show Disjoint A B from hSdis v hA hB hne) hxA hxB
    subst hAB
    rfl
  have hrim : ∀ i j : Σ v : s, S v, i.1 ≠ j.1 → ∀ x, x ∈ i.2.1 → x ∈ j.2.1 →
      x ∈ rim (s.erase (i.1 : V)) := fun i j hne x hxi hxj =>
    ⟨(hsub i hxi).2, j.1, Finset.mem_erase.2 ⟨fun e => hne (Subtype.ext e.symm), j.1.2⟩,
      (hsub j hxj).2.1 _ (Finset.notMem_erase _ _)⟩
  obtain ⟨𝒜, hAfin, hAcur, hAdis, hAun⟩ := Jordan.exists_curves_of_arc_cycles (I := I)
    (A := fun i => i.2.1) (a := fun i => γ i 0) (b := fun i => γ i 1)
    (fun i hi => by
      obtain ⟨hc, hinj, himg, -⟩ := hγ i ((hI i).1 hi)
      exact ⟨γ i, hc, hinj, himg, rfl, rfl⟩)
    (fun i hi j _ hij x hx => (hend i hi x).1 ⟨hx.1, hrim i j
      (fun e => hij (hone i j e x hx.1 hx.2)) x hx.1 hx.2⟩)
    fun i hi x hx => by
      obtain ⟨hxi, hxr⟩ := (hend i hi x).2 hx
      obtain ⟨hxc, w, hw, hxw⟩ := hxr
      obtain ⟨hwv, hws⟩ := Finset.mem_erase.1 hw
      have hxs : x ∈ cell s := cell_mono (Finset.erase_subset _ _) hxc
      have hxτ := (hsub i hxi).1
      have hxv : x (i.1 : V) = 0 := hxc.1 _ (Finset.notMem_erase _ _)
      obtain ⟨B, hB, hxB⟩ : x ∈ ⋃₀ S ⟨w, hws⟩ :=
        (hSeq ⟨w, hws⟩).ge ⟨hxτ, (mem_cell_erase_iff hxs).2 hxw⟩
      set j : Σ v : s, S v := ⟨⟨w, hws⟩, B, hB⟩ with hj
      have hxjr : x ∈ rim (s.erase w) := ⟨(mem_cell_erase_iff hxs).2 hxw, i.1,
        Finset.mem_erase.2 ⟨fun e => hwv e.symm, i.1.2⟩, hxv⟩
      have hjI : j ∈ I := (hI j).2 ((hSpc _ B hB).resolve_right fun ⟨f, _, _, hfr⟩ =>
        (hfr hxB).2 hxjr)
      refine ⟨j, ⟨hjI, fun e => hwv (congrArg (fun k : Σ v : s, S v => (k.1 : V)) e),
        (hend j hjI x).1 ⟨hxB, hxjr⟩⟩, fun k ⟨hk, hki, hxk⟩ => ?_⟩
      obtain ⟨hxk', -⟩ := (hend k hk x).2 hxk
      have hne : (k.1 : V) ≠ i.1 := fun e => hki (hone k i (Subtype.ext e) x hxk' hxi)
      rcases hτ.eq_or_eq_of_eq_zero hs4 hxτ hxs i.1.2 hws k.1.2 (Ne.symm hwv) hxv hxw
        ((hsub k hxk').2.1 _ (Finset.notMem_erase _ _)) with h | h
      · exact absurd h hne
      · exact hone k j (Subtype.ext h) x hxk' hxB
  -- circles inside triangles
  set 𝒪 : Set (Set (V → ℝ)) := (fun i : Σ v : s, S v => i.2.1) '' {i | i ∉ I} with h𝒪
  have hcirc : ∀ i : Σ v : s, S v, i ∉ I → IsCirclePiece (s.erase (i.1 : V)) i.2.1 :=
    fun i hi => (hSpc i.1 i.2.1 i.2.2).resolve_left fun h => hi ((hI i).2 h)
  have hsep : ∀ i : Σ v : s, S v, i ∉ I → ∀ j, ∀ x ∈ i.2.1, x ∈ j.2.1 → i = j :=
    fun i hi j x hxi hxj => by
      by_cases h : i.1 = j.1
      · exact hone i j h x hxi hxj
      · obtain ⟨f, -, -, hfr⟩ := hcirc i hi
        exact absurd (hrim i j h x hxi hxj) (hfr hxi).2
  refine ⟨𝒜 ∪ 𝒪, hAfin.union (toFinite _), ?_, ?_, ?_⟩
  · rintro C (hC | ⟨i, hi, rfl⟩)
    · exact hAcur C hC
    · obtain ⟨f, hf, hfr, -⟩ := hcirc i hi
      exact ⟨f, hf.continuous, hf.injective, hfr⟩
  · rintro C (hC | ⟨i, hi, rfl⟩) D (hD | ⟨j, hj, rfl⟩) hne
    · exact hAdis hC hD hne
    · refine disjoint_left.2 fun x hxC hxj => ?_
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (hAun.le (mem_sUnion_of_mem hxC hC))
      exact hj ((hsep j hj k x hxj hxk).symm ▸ hk)
    · refine disjoint_left.2 fun x hxi hxD => ?_
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (hAun.le (mem_sUnion_of_mem hxD hD))
      exact hi ((hsep i hi k x hxi hxk).symm ▸ hk)
    · exact disjoint_left.2 fun x hxi hxj =>
        hne (congrArg (fun k : Σ v : s, S v => (k.2.1 : Set (V → ℝ))) (hsep i hi j x hxi hxj))
  · ext x
    rw [sUnion_union, hAun]
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ : ∃ i : Σ v : s, S v, x ∈ i.2.1 := by
        rcases hx with hx | ⟨_, ⟨i, -, rfl⟩, hx⟩
        · obtain ⟨i, -, hx⟩ := mem_iUnion₂.1 hx
          exact ⟨i, hx⟩
        · exact ⟨i, hx⟩
      obtain ⟨hxτ, hxc⟩ := hsub i hxi
      exact ⟨hxτ, cell_mono (Finset.erase_subset _ _) hxc, i.1, i.1.2,
        hxc.1 _ (Finset.notMem_erase _ _)⟩
    · rintro ⟨hxτ, hxc, v, hv, hxv⟩
      obtain ⟨A, hA, hxA⟩ := (hSeq ⟨v, hv⟩).ge ⟨hxτ, (mem_cell_erase_iff hxc).2 hxv⟩
      by_cases h : (⟨⟨v, hv⟩, A, hA⟩ : Σ v : s, S v) ∈ I
      · exact Or.inl (mem_iUnion₂.2 ⟨_, h, hxA⟩)
      · exact Or.inr ⟨A, ⟨_, h, rfl⟩, hxA⟩

/-- A Jordan curve is compact. -/
theorem isCompact_of_isJordanCurve {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsJordanCurve C) : IsCompact C := by
  obtain ⟨γ, hγ, -, rfl⟩ := hC
  exact isCompact_range hγ

/-- The curve through a point is one of the curves. -/
theorem curveAt_eq_of_mem {𝒞 : Set (Set (V → ℝ))} (hfin : 𝒞.Finite)
    (hcur : ∀ C ∈ 𝒞, IsJordanCurve C) (hdis : 𝒞.PairwiseDisjoint id) (hun : ⋃₀ 𝒞 = τ ∩ rim s)
    {C : Set (V → ℝ)} (hC : C ∈ 𝒞) (hx : x ∈ C) : curveAt τ s x = C := by
  rw [curveAt, ← hun]
  exact hfin.connectedComponentIn_sUnion
    (fun D hD => (isCompact_of_isJordanCurve (hcur D hD)).isClosed)
    (fun D hD => (hcur D hD).isPreconnected) hdis hC hx

/-- A rim has only finitely many curves. -/
theorem IsTrace.finite_curves (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hs : s ∈ T) :
    {c | ∃ x ∈ τ ∩ rim s, curveAt τ s x = c}.Finite := by
  obtain ⟨𝒞, hfin, hcur, hdis, hun⟩ := hτ.exists_curves hT hs
  refine hfin.subset ?_
  rintro c ⟨x, hx, rfl⟩
  obtain ⟨C, hC, hxC⟩ := hun.ge hx
  rwa [curveAt_eq_of_mem hfin hcur hdis hun hC hxC]

/-- The curve through a point of a trace on a rim is a Jordan curve. -/
theorem IsTrace.isJordanCurve_curveAt (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hs : s ∈ T)
    (hx : x ∈ τ ∩ rim s) : IsJordanCurve (curveAt τ s x) := by
  obtain ⟨𝒞, hfin, hcur, hdis, hun⟩ := hτ.exists_curves hT hs
  obtain ⟨C, hC, hxC⟩ := hun.ge hx
  rw [curveAt_eq_of_mem hfin hcur hdis hun hC hxC]
  exact hcur C hC

/-- A curve lies in the trace and on the rim. -/
theorem curveAt_subset (τ : Set (V → ℝ)) (s : Finset V) (x : V → ℝ) :
    curveAt τ s x ⊆ τ ∩ rim s :=
  connectedComponentIn_subset _ _

/-- A point lies on its curve. -/
theorem mem_curveAt (hx : x ∈ τ ∩ rim s) : x ∈ curveAt τ s x :=
  mem_connectedComponentIn hx

/-- Two curves are equal or disjoint. -/
theorem curveAt_eq_or_disjoint (τ : Set (V → ℝ)) (s : Finset V) (x y : V → ℝ) :
    curveAt τ s x = curveAt τ s y ∨ Disjoint (curveAt τ s x) (curveAt τ s y) := by
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨z, hzx, hzy⟩ := not_disjoint_iff.1 h
  exact (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm

/-- A set with finitely many points on the edges leaves a point of each rim free. -/
theorem exists_notMem_rim (hT : IsManifoldComplex T) (hs : s ∈ T) {A : Set (V → ℝ)}
    (hA : (A ∩ skeleton T 2).Finite) : ∃ q, q ∈ rim s \ A := by
  classical
  by_contra! h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 
    (show 1 < s.card by rw [hT.card_eq s hs]; norm_num)
  let p : ℝ → V → ℝ := fun t => Pi.single a t + Pi.single b (1 - t)
  have hpa : ∀ t, p t a = t := fun t => by simp [p, hab]
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, p t ∈ cell ({a, b} : Finset V) := fun t ht => by
    refine ⟨fun v hv => ?_, fun v => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [p, hv.1, hv.2]
    · simp only [p, Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith [ht.1, ht.2]
    · rw [Finset.sum_pair hab, hpa]
      simp [p, hab.symm]
  refine ((Ioo_infinite (zero_lt_one (α := ℝ))).image (f := p) (fun t _ t' _ he => ?_)).mono ?_
    hA
  · exact (hpa t).symm.trans ((congrFun he a).trans (hpa t'))
  rintro _ ⟨t, ht, rfl⟩
  have hsub : ({a, b} : Finset V) ⊆ s := by simp [Finset.insert_subset_iff, ha, hb]
  obtain ⟨c, hc, hcab⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a, b} : Finset V).card < s.card by rw [Finset.card_pair hab, hT.card_eq s hs]; norm_num)
  exact ⟨by_contra fun hn => h _ ⟨⟨cell_mono hsub (hmem t ht), c, hc, (hmem t ht).1 c hcab⟩, hn⟩,
    {a, b}, Finset.card_le_two, ⟨s, hs, hsub⟩, hmem t ht⟩

/-- A trace leaves a point of each rim free. -/
theorem IsTrace.exists_marker (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hs : s ∈ T) :
    ∃ q, q ∈ rim s \ τ :=
  exists_notMem_rim hT hs hτ.finite_edge_points

/-- A curve read in the plane of a punctured rim. -/
theorem exists_eq_image {ψ : ℂ → V → ℝ} (hψ : IsEmbedding ψ) {C : Set (V → ℝ)}
    (hC : IsJordanCurve C) (hsub : C ⊆ range ψ) : ∃ J, IsJordanCurve J ∧ ψ '' J = C := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hC
  choose δ hδ using fun ζ => hsub (mem_range_self ζ)
  refine ⟨range δ, ⟨δ, hψ.continuous_iff.2 ?_, fun a b h => ?_, rfl⟩, ?_⟩
  · exact hγ.congr fun ζ => (hδ ζ).symm
  · exact hinj ((hδ a).symm.trans ((congrArg ψ h).trans (hδ b)))
  · rw [← range_comp]
    exact congrArg range (funext hδ)

/-- The curve and its region in the plane of the rim punctured at the marker. -/
theorem IsTrace.exists_plane (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hs : s ∈ T)
    (hq : q ∈ rim s \ τ) :
    ∃ ψ : ℂ → V → ℝ, IsEmbedding ψ ∧ range ψ = rim s \ {q} ∧ ∀ x ∈ τ ∩ rim s,
      ∃ J, IsJordanCurve J ∧ ψ '' J = curveAt τ s x ∧
        region s (curveAt τ s x) q = ψ '' Jordan.cell J ∧
        rim s \ region s (curveAt τ s x) q = insert q (ψ '' outside J) := by
  obtain ⟨ψ, hψ, hrange, hins⟩ := exists_rim_chart (hT.card_eq s hs) hq.1
  refine ⟨ψ, hψ, hrange, fun x hx => ?_⟩
  obtain ⟨J, hJ, hJc⟩ := exists_eq_image hψ (hτ.isJordanCurve_curveAt hT hs hx)
    fun y hy => by
      rw [hrange]
      exact ⟨(curveAt_subset _ _ _ hy).2, fun h => hq.2 (h ▸ (curveAt_subset _ _ _ hy).1)⟩
  have hqn : q ∉ range ψ := by simp [hrange]
  have h := hJ.punctured_sdiff_component hψ hqn (hins ▸ isCompact_rim s)
  rw [hins, hJc] at h
  refine ⟨J, hJ, hJc, h.2, ?_⟩
  rw [region, sdiff_sdiff_cancel_left
    ((connectedComponentIn_subset _ _).trans sdiff_subset), h.1]

/-- **Regions are discs.** -/
theorem IsTrace.exists_region_disc (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hs : s ∈ T)
    (hx : x ∈ τ ∩ rim s) (hq : q ∈ rim s \ τ) :
    ∃ d : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → V → ℝ, IsEmbedding d ∧
      range d = region s (curveAt τ s x) q ∧
      d '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} = curveAt τ s x := by
  obtain ⟨ψ, hψ, -, hpl⟩ := hτ.exists_plane hT hs hq
  obtain ⟨J, hJ, hJc, hreg, -⟩ := hpl x hx
  obtain ⟨d, hd, hdr, hdS⟩ := hJ.exists_isEmbedding_disc
  exact ⟨ψ ∘ d, hψ.comp hd, by rw [range_comp, hdr, hreg], by rw [image_comp, hdS, hJc]⟩

/-- A curve borders the side of its marker. -/
theorem IsTrace.curveAt_subset_closure (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hs : s ∈ T)
    (hx : x ∈ τ ∩ rim s) (hq : q ∈ rim s \ τ) :
    curveAt τ s x ⊆ closure (rim s \ region s (curveAt τ s x) q) := by
  obtain ⟨ψ, hψ, -, hpl⟩ := hτ.exists_plane hT hs hq
  obtain ⟨J, hJ, hJc, -, hout⟩ := hpl x hx
  rw [hout, ← hJc]
  rintro _ ⟨z, hz, rfl⟩
  refine closure_mono (subset_insert _ _) (image_closure_subset_closure_image hψ.continuous
    (mem_image_of_mem ψ ?_))
  rw [hJ.closure_outside]
  exact Or.inr hz

/-- A curve lies in its region. -/
theorem curveAt_subset_region (τ : Set (V → ℝ)) (s : Finset V) (x q : V → ℝ) :
    curveAt τ s x ⊆ region s (curveAt τ s x) q := fun _ hy =>
  ⟨(curveAt_subset τ s x hy).2, fun h => (connectedComponentIn_subset _ _ h).2 hy⟩

/-- **Regions are nested or disjoint.** -/
theorem IsTrace.region_cases (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hs : s ∈ T)
    (hx : x ∈ τ ∩ rim s) (hy : y ∈ τ ∩ rim s) (hq : q ∈ rim s \ τ) :
    curveAt τ s x = curveAt τ s y ∨
      region s (curveAt τ s x) q ⊆ region s (curveAt τ s y) q \ curveAt τ s y ∨
      region s (curveAt τ s y) q ⊆ region s (curveAt τ s x) q \ curveAt τ s x ∨
      Disjoint (region s (curveAt τ s x) q) (region s (curveAt τ s y) q) := by
  obtain ⟨ψ, hψ, -, hpl⟩ := hτ.exists_plane hT hs hq
  obtain ⟨J, hJ, hJc, hJr, -⟩ := hpl x hx
  obtain ⟨K, hK, hKc, hKr, -⟩ := hpl y hy
  refine (curveAt_eq_or_disjoint τ s x y).imp_right fun hd => ?_
  rw [hJr, hKr, ← hJc, ← hKc] at *
  rw [← image_sdiff hψ.injective, ← image_sdiff hψ.injective, image_subset_image_iff hψ.injective,
    image_subset_image_iff hψ.injective, disjoint_image_iff hψ.injective]
  rw [disjoint_image_iff hψ.injective] at hd
  have hins : ∀ A : Set ℂ, Jordan.cell A \ A = inside A := fun A => by
    rw [Jordan.cell, union_sdiff_right, (disjoint_inside A).sdiff_eq_left]
  rw [hins, hins]
  by_cases h1 : ∃ z ∈ J, z ∈ Jordan.cell K
  · obtain ⟨z, hz, hzc⟩ := h1
    exact Or.inl (hK.cell_subset_inside_of_mem hJ hd hz hzc)
  by_cases h2 : ∃ z ∈ K, z ∈ Jordan.cell J
  · obtain ⟨z, hz, hzc⟩ := h2
    exact Or.inr (Or.inl (hJ.cell_subset_inside_of_mem hK hd.symm hz hzc))
  push Not at h1 h2
  have hout : ∀ A B : Set ℂ, (∀ z ∈ A, z ∉ Jordan.cell B) → A ⊆ outside B := fun A B h z hz =>
    (mem_inside_or_mem_outside fun hB => h z hz (Or.inr hB)).resolve_left
      fun hB => h z hz (Or.inl hB)
  exact Or.inr (Or.inr ((disjoint_cell_outside K).symm.mono_left
    (hJ.cell_subset_outside (hout J K h1) (hout K J h2))))

/-- **The product neighbourhood** of a point of a trace on a rim. -/
theorem IsTrace.exists_chart (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hs : s ∈ T)
    (hx : x ∈ τ ∩ rim s) :
    ∃ φ : ℝ × ℝ → rim s, IsOpenEmbedding φ ∧ (φ 0 : V → ℝ) = x ∧
      ∀ p, (φ p : V → ℝ) ∈ τ ↔ p.2 = 0 := by
  obtain ⟨q, hq⟩ := hτ.exists_marker hT hs
  obtain ⟨ψ, hψ, hrange, hpl⟩ := hτ.exists_plane hT hs hq
  obtain ⟨J, hJ, hJc, -, -⟩ := hpl x hx
  obtain ⟨𝒞, hfin, hcur, hdis, hun⟩ := hτ.exists_curves hT hs
  obtain ⟨C, hC, hxC⟩ := hun.ge hx
  rw [curveAt_eq_of_mem hfin hcur hdis hun hC hxC] at hJc
  obtain ⟨z, hz, rfl⟩ := hJc.ge hxC
  have hcl : IsClosed (⋃₀ (𝒞 \ {C})) := by
    rw [sUnion_eq_biUnion]
    exact (hfin.subset sdiff_subset).isClosed_biUnion fun D hD =>
      (isCompact_of_isJordanCurve (hcur D hD.1)).isClosed
  obtain ⟨φ, hφ, hφ0, hφU, hφJ⟩ := hJ.exists_product_chart hz
    (hcl.isOpen_compl.preimage hψ.continuous) fun ⟨D, hD, hzD⟩ =>
      disjoint_left.1 (hdis hC hD.1 fun e => hD.2 e.symm) hxC hzD
  have hmem : ∀ w, ψ w ∈ rim s := fun w => ((hrange.le (mem_range_self w))).1
  have hopen : IsOpenEmbedding fun w => (⟨ψ w, hmem w⟩ : rim s) := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val hψ, ?_⟩
    have : range (fun w => (⟨ψ w, hmem w⟩ : rim s)) = {⟨q, hq.1⟩}ᶜ := by
      ext w
      have hw : (w : V → ℝ) ∈ range ψ ↔ (w : V → ℝ) ≠ q := by simp [hrange, w.2]
      simp only [mem_range, Subtype.ext_iff, mem_compl_iff, mem_singleton_iff] at hw ⊢
      exact hw
    rw [this]
    exact isOpen_compl_singleton
  refine ⟨fun p => ⟨ψ (φ p), hmem _⟩, hopen.comp hφ, by simp [hφ0], fun p => ?_⟩
  constructor
  · intro h
    obtain ⟨D, hD, hpD⟩ := hun.ge ⟨h, hmem _⟩
    by_cases hDC : D = C
    · rw [hDC, ← hJc, hψ.injective.mem_set_image] at hpD
      exact (hφJ p).1 hpD
    · exact absurd ⟨D, ⟨hD, hDC⟩, hpD⟩ (hφU (mem_range_self p))
  · intro h
    exact (hun.le ⟨C, hC, hJc ▸ mem_image_of_mem ψ ((hφJ p).2 h)⟩).1

end EquivariantSphere

end
