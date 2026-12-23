import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Bands
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Region
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents

/-!
# Parts that cap to a sphere

Parts of the edge that close up along their sutures that are not filled, minimally, make a
component of the edge off the filled sutures. When each caps to a disc or an annulus and together
they have two sides of such sutures fewer than twice their number, it caps to a sphere.

## Main results

* `Canon.Sutured.Piece.hasFilledSphere_of_parts`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

/-- The Euler characteristic of a finite disjoint union of compact sets is the sum of theirs. -/
theorem HasEulerChar.biUnion_of_isCompact {T : Type} [TopologicalSpace T] [T2Space T] {ι : Type*}
    (s : Finset ι) {A : ι → Set T} {χ : ι → ℤ} (hA : ∀ i ∈ s, IsCompact (A i))
    (hd : (s : Set ι).PairwiseDisjoint A) (h : ∀ i ∈ s, HasEulerChar (A i) (χ i)) :
    HasEulerChar ↥(⋃ i ∈ s, A i) (∑ i ∈ s, χ i) := by
  classical
  set U := ⋃ i ∈ s, A i
  let B : ι → Set U := fun i => if i ∈ s then Subtype.val ⁻¹' A i else ∅
  have hB : ∀ i, IsOpen (B i) := fun i => by
    by_cases hi : i ∈ s
    · rw [← isClosed_compl_iff, show (B i)ᶜ = ⋃ j ∈ (s.erase i : Set ι),
        Subtype.val ⁻¹' A j from ?_]
      · exact (s.erase i).finite_toSet.isClosed_biUnion fun j hj =>
          (hA j (Finset.mem_of_mem_erase hj)).isClosed.preimage continuous_subtype_val
      ext ⟨y, hy⟩
      simp only [B, if_pos hi, mem_compl_iff, mem_preimage, mem_iUnion, exists_prop,
        Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun hyi => ?_, fun ⟨j, ⟨hne, hj⟩, hyj⟩ hyi =>
        disjoint_left.1 (hd hj hi hne) hyj hyi⟩
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
      exact ⟨j, ⟨fun e => hyi (e ▸ hyj), hj⟩, hyj⟩
    · simp only [B, if_neg hi, isOpen_empty]
  have hBs : ∀ i ∈ s, B i = Subtype.val ⁻¹' A i := fun i hi => if_pos hi
  have hu := HasEulerChar.iUnion_sum B hB s
    (fun i hi j hj hne => by
      show Disjoint (B i) (B j)
      rw [hBs i hi, hBs j hj]
      exact (hd hi hj hne).preimage _) χ fun i hi => by
      rw [hBs i hi]
      exact (h i hi).of_homeomorph (subsetHomeomorph (subset_biUnion_of_mem (u := A) hi))
  refine hu.of_homeomorph ((Homeomorph.setCongr (eq_univ_of_forall fun x => ?_)).trans
    (Homeomorph.Set.univ _))
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 x.2
  exact mem_iUnion₂.2 ⟨i, hi, (hBs i hi).superset hx⟩

/-- A compact locally connected set has finitely many components. -/
theorem finite_image_connectedComponentIn_of_locallyConnected {T : Type*} [TopologicalSpace T]
    {A : Set T} [LocallyConnectedSpace A] (hA : IsCompact A) :
    (connectedComponentIn A '' A).Finite := by
  have := isCompact_iff_compactSpace.1 hA
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : A => connectedComponent x)
    (fun x => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  refine (t.finite_toSet.image fun x => connectedComponentIn A x.1).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ ⟨x, hx⟩))
  refine ⟨y, hy, connectedComponentIn_eq ?_⟩
  rw [connectedComponentIn_eq_image y.2]
  exact ⟨⟨x, hx⟩, hxy, rfl⟩

namespace Sutured.Piece

/-- A sum over pairs splits at their first entry. -/
private theorem sum_eq_sum_false_add_true {ι : Type*} {f : Bool × ι → ℤ} (S : Finset (Bool × ι)) :
    ∑ v ∈ S, f v = (∑ v ∈ S.filter (fun v => v.1 = false), f v) +
      ∑ v ∈ S.filter (fun v => v.1 = true), f v := by
  classical
  rw [← Finset.sum_union (Finset.disjoint_filter.2 fun v _ h h' => by simp [h] at h')]
  exact Finset.sum_congr (Finset.ext fun v => by cases hv : v.1 <;> simp [hv]) fun _ _ => rfl

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N}

/-- The part of the edge of a sign. -/
def part (P : Piece N) : Bool → Set N
  | true => P.rPlus
  | false => P.rMinus

/-- The sutures that are not filled in a set, as circles. -/
def freeCircles (P : Piece N) (K : Set N) : Set (Set N) :=
  connectedComponentIn P.sutures '' (K ∩ (P.sutures \ P.filled))

theorem part_eq (b : Bool) : P.part b = P.rPlus ∨ P.part b = P.rMinus := by
  cases b
  exacts [Or.inr rfl, Or.inl rfl]

theorem part_subset_edge (b : Bool) : P.part b ⊆ P.edge := by
  cases b <;> exact fun _ h => h.1

theorem sutures_subset_part (b : Bool) : P.sutures ⊆ P.part b := by
  intro z hz
  cases b
  exacts [⟨hz.1, hz.2.le⟩, ⟨hz.1, hz.2.ge⟩]

/-- Points of both parts are on the sutures. -/
theorem mem_sutures_of_part {z : N} {b b' : Bool} (hne : b ≠ b') (h : z ∈ P.part b)
    (h' : z ∈ P.part b') : z ∈ P.sutures := by
  cases b <;> cases b' <;> first | exact absurd rfl hne | skip
  · exact ⟨h.1, h.2.antisymm h'.2⟩
  · exact ⟨h.1, h'.2.antisymm h.2⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [SigmaCompactSpace N] [T2Space N] in
/-- There are finitely many circles of sutures that are not filled in a set. -/
theorem finite_freeCircles (K : Set N) : (P.freeCircles K).Finite := by
  refine P.finite_sutures_components.subset ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hz.2.1, rfl⟩

/-- Each part is compact with finitely many components, each of them closed. -/
theorem finite_parts (b : Bool) :
    (connectedComponentIn (P.part b) '' P.part b).Finite ∧
      ∀ x ∈ P.part b, IsClosed (connectedComponentIn (P.part b) x) := by
  obtain ⟨hc, hl⟩ : IsCompact (P.part b) ∧ LocallyPathConnectedSpace (P.part b) := by
    cases b
    exacts [⟨P.isCompact_rMinus,
      P.isTopologicalManifoldWithBoundary_rMinus.1.locallyPathConnectedSpace⟩,
      ⟨P.isCompact_rPlus, P.isTopologicalManifoldWithBoundary_rPlus.1.locallyPathConnectedSpace⟩]
  exact ⟨finite_image_connectedComponentIn_of_locallyConnected hc, fun x hx =>
    isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (hc.isClosed.closure_subset_iff.2 (connectedComponentIn_subset _ _)))⟩

/-- The count at a part that caps to a disc or an annulus. -/
theorem eulerCharacteristic_part_add (hN : IsOrientableManifold 3 N) {b : Bool} {x : N}
    (hx : x ∈ P.part b) (hne : (P.freeCircles (connectedComponentIn (P.part b) x)).Nonempty)
    (hcap : 0 ≤ eulerCharacteristic (connectedComponentIn (P.part b) x) +
      (connectedComponentIn P.filled '' (P.filled ∩ connectedComponentIn (P.part b) x)).ncard) :
    eulerCharacteristic (connectedComponentIn (P.part b) x) +
      (connectedComponentIn P.filled '' (P.filled ∩ connectedComponentIn (P.part b) x)).ncard =
      2 - (P.freeCircles (connectedComponentIn (P.part b) x)).ncard := by
  set K := connectedComponentIn (P.part b) x
  obtain ⟨g, hg⟩ := exists_genus_part hN (part_eq b) hx
  have hsplit : connectedComponentIn P.sutures '' (P.sutures ∩ K) =
      P.freeCircles K ∪ connectedComponentIn P.filled '' (P.filled ∩ K) := by
    ext c
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases hf : z ∈ P.filled
      · exact Or.inr ⟨z, ⟨hf, hz.2⟩, connectedComponentIn_filled hf⟩
      · exact Or.inl ⟨z, ⟨hz.2, hz.1, hf⟩, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨z, ⟨hz.2.1, hz.1⟩, rfl⟩
      · exact ⟨z, ⟨P.filled_subset hz.1, hz.2⟩, (connectedComponentIn_filled hz.1).symm⟩
  have hfin : (connectedComponentIn P.filled '' (P.filled ∩ K)).Finite :=
    P.finite_filledCircles.subset (image_mono inter_subset_left)
  have hdisj : Disjoint (P.freeCircles K) (connectedComponentIn P.filled '' (P.filled ∩ K)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    exact hz.2.2 (connectedComponentIn_subset _ _ (he ▸ mem_connectedComponentIn hz.2.1 :
      z ∈ connectedComponentIn P.filled w))
  rw [hsplit, ncard_union_eq hdisj (P.finite_freeCircles K) hfin] at hg
  have hpos := (ncard_pos (P.finite_freeCircles K)).2 hne
  rw [hg] at hcap ⊢
  push_cast at hcap ⊢
  have hg0 : g = 0 := by omega
  subst hg0
  ring

/-- Components of parts lie in them, are the components of their points, and are closed. -/
private theorem parts_facts (S : Finset (Bool × Set N))
    (hS : ∀ v ∈ S, v.2 ∈ connectedComponentIn (P.part v.1) '' P.part v.1) :
    (∀ v ∈ S, v.2 ⊆ P.part v.1) ∧
      (∀ v ∈ S, ∀ z ∈ v.2, connectedComponentIn (P.part v.1) z = v.2) ∧
      ∀ v ∈ S, IsClosed v.2 := by
  have hvA : ∀ v ∈ S, v.2 ⊆ P.part v.1 := fun v hv => by
    obtain ⟨x, -, hxv⟩ := hS v hv
    exact hxv ▸ connectedComponentIn_subset _ _
  have hveq : ∀ v ∈ S, ∀ z ∈ v.2, connectedComponentIn (P.part v.1) z = v.2 := fun v hv z hz => by
    obtain ⟨x, -, hxv⟩ := hS v hv
    rw [← hxv] at hz ⊢
    exact (connectedComponentIn_eq hz).symm
  have hvc : ∀ v ∈ S, IsClosed v.2 := fun v hv => by
    obtain ⟨x, hx, hxv⟩ := hS v hv
    exact hxv ▸ (P.finite_parts v.1).2 x hx
  exact ⟨hvA, hveq, hvc⟩

/-- Parts that close up minimally along their sutures that are not filled make up the component
off the filled sutures of a point of such a suture in them. -/
private theorem offFilled_eq_iUnion (S : Finset (Bool × Set N))
    (hS : ∀ v ∈ S, v.2 ∈ connectedComponentIn (P.part v.1) '' P.part v.1)
    (hclosed : ∀ v ∈ S, ∀ z ∈ v.2 ∩ (P.sutures \ P.filled), ∀ b, ∃ w ∈ S, w.1 = b ∧ z ∈ w.2)
    (hmin : ∀ T ⊆ S, T.Nonempty → (∀ v ∈ S, ∀ w ∈ T,
      (v.2 ∩ w.2 ∩ (P.sutures \ P.filled)).Nonempty → v ∈ T) → T = S)
    {v₀ : Bool × Set N} (hv₀ : v₀ ∈ S) {y : N} (hy : y ∈ v₀.2) (hyf : y ∈ P.sutures \ P.filled) :
    P.offFilled y = ⋃ v ∈ S, v.2 \ P.filled := by
  classical
  obtain ⟨hvA, hveq, hvc⟩ := parts_facts S hS
  set Z := P.edge \ P.filled
  set W := ⋃ v ∈ S, v.2 \ P.filled
  refine Subset.antisymm (fun z hz => ?_) ?_
  · set R : Set N := ⋃ b, ⋃ w ∈ connectedComponentIn (P.part b) '' P.part b \
      {w | (b, w) ∈ S}, w
    have hWR : ∀ u ∈ Z, u ∈ (⋃ v ∈ S, v.2) ∨ u ∈ R := fun u hu => by
      obtain ⟨b', hb'⟩ : ∃ b', u ∈ P.part b' := by
        rcases le_total 0 (P.sign u) with h | h
        exacts [⟨true, hu.1, h⟩, ⟨false, hu.1, h⟩]
      by_cases hin : (b', connectedComponentIn (P.part b') u) ∈ S
      · exact Or.inl (mem_iUnion₂.2 ⟨_, hin, mem_connectedComponentIn hb'⟩)
      · exact Or.inr (mem_iUnion.2 ⟨b', mem_iUnion₂.2 ⟨_, ⟨mem_image_of_mem _ hb', hin⟩,
          mem_connectedComponentIn hb'⟩⟩)
    have hRc : IsClosed R := isClosed_iUnion_of_finite fun b' =>
      ((P.finite_parts b').1.subset sdiff_subset).isClosed_biUnion fun w hw => by
        obtain ⟨x, hx, rfl⟩ := hw.1
        exact (P.finite_parts b').2 x hx
    have hSc : IsClosed (⋃ v ∈ S, v.2) := S.finite_toSet.isClosed_biUnion hvc
    have hdis : Z ∩ ((⋃ v ∈ S, v.2) ∩ R) = ∅ := by
      refine eq_empty_of_forall_notMem fun u ⟨huZ, huS, huR⟩ => ?_
      obtain ⟨v, hv, huv⟩ := mem_iUnion₂.1 huS
      obtain ⟨b', huR⟩ := mem_iUnion.1 huR
      obtain ⟨w, ⟨⟨x, hx, rfl⟩, hw⟩, huw⟩ := mem_iUnion₂.1 huR
      obtain ⟨v', hv', rfl, huv'⟩ : ∃ v' ∈ S, v'.1 = b' ∧ u ∈ v'.2 := by
        by_cases hbb : v.1 = b'
        · exact ⟨v, hv, hbb, huv⟩
        · exact hclosed v hv u ⟨huv, mem_sutures_of_part hbb (hvA v hv huv)
            (connectedComponentIn_subset _ _ huw), huZ.2⟩ b'
      refine hw ?_
      rw [mem_ofPred_eq, connectedComponentIn_eq huw, hveq v' hv' u huv']
      exact hv'
    have hKZ : P.offFilled y ⊆ Z := connectedComponentIn_subset _ _
    have hyS : y ∈ ⋃ v ∈ S, v.2 := mem_iUnion₂.2 ⟨v₀, hv₀, hy⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
      _ R hSc hRc (fun u hu => hWR u (hKZ hu))
      (subset_empty_iff.1 ((inter_subset_inter_left _ hKZ).trans_eq hdis)) with h | h
    · obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 (h hz)
      exact mem_iUnion₂.2 ⟨v, hv, hzv, (hKZ hz).2⟩
    · have hyZ : y ∈ Z := ⟨hyf.1.1, hyf.2⟩
      exact absurd ⟨hyZ, hyS, h (mem_connectedComponentIn hyZ)⟩
        (eq_empty_iff_forall_notMem.1 hdis y)
  · set T := S.filter fun v => ((v.2 \ P.filled) ∩ P.offFilled y).Nonempty
    have hTsub : ∀ v ∈ T, v.2 \ P.filled ⊆ P.offFilled y := fun v hv => by
      obtain ⟨hvS, z, hzv, hzK⟩ := Finset.mem_filter.1 hv
      obtain ⟨x, hx, hxv⟩ := hS v hvS
      have hp : IsPreconnected (v.2 \ P.filled) :=
        hxv ▸ isPreconnected_part_sdiff (part_eq _) hx P.filled_subset
      rw [offFilled, connectedComponentIn_eq hzK]
      exact hp.subset_connectedComponentIn hzv
        fun u hu => ⟨part_subset_edge _ (hvA v hvS hu.1), hu.2⟩
    have hyZ : y ∈ Z := ⟨hyf.1.1, hyf.2⟩
    have hv₀T : v₀ ∈ T := Finset.mem_filter.2
      ⟨hv₀, y, ⟨hy, hyf.2⟩, mem_connectedComponentIn hyZ⟩
    have hT : T = S := hmin T (Finset.filter_subset _ _) ⟨v₀, hv₀T⟩
      fun v hv w hw ⟨z, ⟨hzv, hzw⟩, hz⟩ => Finset.mem_filter.2
        ⟨hv, z, ⟨hzv, hz.2⟩, hTsub w hw ⟨hzw, hz.2⟩⟩
    exact iUnion₂_subset fun v hv => hTsub v (hT.symm ▸ hv)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The interiors of the bands are the points off the ends over the filled sutures. -/
private theorem mem_bandInterior_iff {b : P.filledCircles → Circle × ℝ → N} (hb : P.IsBands b)
    (hsign : ∀ C z, ∀ t ∈ Icc (-1 : ℝ) 1, P.sign (b C (z, t)) = t)
    (hfB : P.filledBand 1 = ⋃ C, b C '' (univ ×ˢ Icc (-1) 1))
    {m : ℝ} {e : P.sutures × Ioo (-1 : ℝ) 1 → P.edge} (hm : 1 < m) (he : IsOpenEmbedding e)
    (hes : ∀ p, P.sign (e p).1 = m * p.2.1)
    (her : ∀ y : P.edge, |P.sign y.1| < m → y ∈ range e)
    (he0 : ∀ a, (e (a, ⟨0, by norm_num⟩)).1 = a.1)
    (hFo : IsClopen (Subtype.val ⁻¹' P.filled : Set P.sutures)) {z : N} (hz : z ∈ P.edge) :
    z ∈ (⋃ C, b C '' (univ ×ˢ Ioo (-1) 1)) ↔ z ∈ (Subtype.val ''
      (e '' (Subtype.val ⁻¹' P.filled : Set P.sutures) ×ˢ univ)) ∧ |P.sign z| < 1 := by
  have hm0 : 0 < m := by linarith
  set F : Set P.sutures := Subtype.val ⁻¹' P.filled
  set U : Set N := Subtype.val '' (e '' F ×ˢ univ)
  have hmemU : ∀ p, (e p).1 ∈ U ↔ p.1 ∈ F := fun p => by
    simp only [U, Subtype.val_injective.mem_set_image, he.injective.mem_set_image, mem_prod,
      mem_univ, and_true]
  constructor
  · intro h
    obtain ⟨C, ⟨c, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 h
    have hts : |P.sign (b C (c, t))| < 1 := by
      rw [hsign C c t (Ioo_subset_Icc_self ht)]; exact abs_lt.2 ht
    refine ⟨?_, hts⟩
    -- the segment to the middle lies in the range of the band
    have hseg : ∀ u ∈ Icc (-1 : ℝ) 1, ∃ hu : b C (c, u) ∈ P.edge,
        (⟨_, hu⟩ : P.edge) ∈ range e := fun u hu => by
      have hmem := hb.mapsTo C (show ((c, u) : Circle × ℝ) ∈ univ ×ˢ Icc (-1) 1 from ⟨trivial, hu⟩)
      exact ⟨hmem, her _ (by rw [hsign C c u hu]; exact (abs_le.2 hu).trans_lt hm)⟩
    choose hmem p hp using hseg
    have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    let q : Icc (-1 : ℝ) 1 → P.sutures × Ioo (-1 : ℝ) 1 := fun u => p u.1 u.2
    have hq : Continuous q := by
      rw [he.isEmbedding.continuous_iff, show e ∘ q = fun u : Icc (-1 : ℝ) 1 =>
        (⟨b C (c, u.1), hmem u.1 u.2⟩ : P.edge) from funext fun u => hp u.1 u.2]
      exact ((hb.continuousOn C).comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun u => ⟨trivial, u.2⟩).subtype_mk _
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have hfil : b C (c, 0) ∈ P.filled :=
      filledCircle_subset C (hb.zero C ▸ ⟨(c, 0), ⟨trivial, rfl⟩, rfl⟩)
    have hq0 : (q ⟨0, h0⟩).1 ∈ F := by
      have h1 := congrArg Subtype.val (hp 0 h0)
      have h2 : m * (q ⟨0, h0⟩).2.1 = 0 := by
        rw [← hes, h1, hsign C c 0 h0]
      have h3 : (q ⟨0, h0⟩).2 = ⟨0, by norm_num⟩ :=
        Subtype.ext ((mul_eq_zero.1 h2).resolve_left hm0.ne')
      show ((q ⟨0, h0⟩).1 : N) ∈ P.filled
      rw [← he0 (q ⟨0, h0⟩).1, ← h3, Prod.mk.eta, h1]
      exact hfil
    have hall := (isPreconnected_range (continuous_fst.comp hq)).subset_isClopen hFo
      ⟨_, ⟨⟨0, h0⟩, rfl⟩, hq0⟩ ⟨⟨t, Ioo_subset_Icc_self ht⟩, rfl⟩
    have h1 : (e (p t (Ioo_subset_Icc_self ht))).1 = b C (c, t) :=
      congrArg Subtype.val (hp t (Ioo_subset_Icc_self ht))
    rw [← h1]
    exact (hmemU _).2 hall
  · rintro ⟨⟨_, ⟨⟨a, s⟩, ⟨ha, -⟩, rfl⟩, rfl⟩, hs⟩
    have hzB : (e (a, s)).1 ∈ P.filledBand 1 := by
      refine ⟨a.1, ha, ?_⟩
      let line : Ioo (-1 : ℝ) 1 → N := fun u => (e (a, u)).1
      have hlc : Continuous line :=
        continuous_subtype_val.comp (he.continuous.comp (continuous_const.prodMk continuous_id))
      refine ((isPreconnected_Icc.preimage_of_isOpenMap Subtype.val_injective
        isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap ?_).image line hlc.continuousOn
        ).subset_connectedComponentIn (s := line '' (Subtype.val ⁻¹' Icc (-(1 / m)) (1 / m)))
        ⟨⟨0, by norm_num⟩, ⟨by simp [hm0.le], by simp [hm0.le]⟩, he0 a⟩ ?_ ⟨s, ?_, rfl⟩
      · rw [Subtype.range_coe]
        have h1 : 1 / m < 1 := by rw [div_lt_one hm0]; exact hm
        exact Icc_subset_Ioo (by linarith) h1
      · rintro _ ⟨u, hu, rfl⟩
        refine ⟨(e (a, u)).2, ?_⟩
        rw [hes, abs_mul, abs_of_pos hm0, ← le_div_iff₀' hm0]
        exact abs_le.2 hu
      · rw [hes, abs_mul, abs_of_pos hm0, ← lt_div_iff₀' hm0] at hs
        exact ⟨(abs_lt.1 hs).1.le, (abs_lt.1 hs).2.le⟩
    obtain ⟨C, ⟨c, t⟩, ⟨-, ht⟩, hct⟩ := mem_iUnion.1 (hfB.subset hzB)
    refine mem_iUnion.2 ⟨C, (c, t), ⟨trivial, ?_⟩, hct⟩
    rw [← hsign C c t ht, hct]
    exact abs_lt.1 hs

/-- The sides of filled sutures towards a component made of parts are their filled circles. -/
private theorem ncard_bandSides (S : Finset (Bool × Set N))
    (hS : ∀ v ∈ S, v.2 ∈ connectedComponentIn (P.part v.1) '' P.part v.1)
    {b : P.filledCircles → Circle × ℝ → N} (hb : P.IsBands b)
    (hsign : ∀ C z, ∀ t ∈ Icc (-1 : ℝ) 1, P.sign (b C (z, t)) = t) {y : N}
    (hKW : P.offFilled y = ⋃ v ∈ S, v.2 \ P.filled) :
    (P.bandSides b y).ncard =
      ∑ v ∈ S, (connectedComponentIn P.filled '' (P.filled ∩ v.2)).ncard := by
  classical
  obtain ⟨hvA, hveq, -⟩ := parts_facts S hS
  have := P.finite_filledCircles.to_subtype
  have hhalf : ∀ (C : P.filledCircles) (σ : Bool),
      b C (1, sideSign σ) ∈ connectedComponentIn (P.part σ) (b C (1, 0)) ∧
        b C (1, 0) ∈ P.filled ∧ P.sign (b C (1, sideSign σ)) = sideSign σ := fun C σ => by
    have h0 : b C (1, 0) ∈ P.filled :=
      filledCircle_subset C (hb.zero C ▸ ⟨((1 : Circle), (0 : ℝ)), ⟨trivial, rfl⟩, rfl⟩)
    refine ⟨?_, h0, hsign C 1 _ (sideSign_mem σ)⟩
    have hcont : ContinuousOn (fun t : ℝ => b C (1, sideSign σ * t)) (Icc 0 1) :=
      (hb.continuousOn C).comp (by fun_prop) fun t ht => ⟨trivial, side_mem ht⟩
    refine (isPreconnected_Icc.image _ hcont).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩ ?_ ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩
    rintro _ ⟨t, ht, rfl⟩
    have hs := hsign C 1 _ (side_mem (σ := σ) ht)
    have he' := hb.mapsTo C (show ((1, sideSign σ * t) : Circle × ℝ) ∈ univ ×ˢ Icc (-1) 1 from
      ⟨trivial, side_mem ht⟩)
    cases σ
    · exact ⟨he', by rw [hs]; simp only [sideSign]; linarith [ht.1]⟩
    · exact ⟨he', by rw [hs]; simp only [sideSign]; linarith [ht.1]⟩
  have hcirc : ∀ (C : P.filledCircles), connectedComponentIn P.filled (b C (1, 0)) = C.1 :=
    fun C => by
      obtain ⟨r, hr, hrC⟩ := C.2
      have h : b C (1, 0) ∈ (C : Set N) :=
        hb.zero C ▸ ⟨((1 : Circle), (0 : ℝ)), ⟨trivial, rfl⟩, rfl⟩
      rw [← hrC] at h ⊢
      exact (connectedComponentIn_eq h).symm
  let Fc : Bool × Set N → Set (Set N) := fun v =>
    connectedComponentIn P.filled '' (P.filled ∩ v.2)
  have hFc : ∀ v, Fc v ⊆ P.filledCircles := fun v => image_mono inter_subset_left
  have hiff : ∀ p : P.filledCircles × Bool,
      p ∈ P.bandSides b y ↔ ∃ v ∈ S, v.1 = p.2 ∧ p.1.1 ∈ Fc v := by
    rintro ⟨C, σ⟩
    obtain ⟨hpath, h0, hsσ⟩ := hhalf C σ
    show b C (1, sideSign σ) ∈ P.offFilled y ↔ _
    constructor
    · intro h
      rw [hKW] at h
      obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 h
      have hvσ : v.1 = σ := by_contra fun hne => by
        have := (mem_sutures_of_part hne (hvA v hv hzv.1) (connectedComponentIn_subset _ _ hpath)).2
        rw [hsσ] at this
        cases σ <;> simp [sideSign] at this
      refine ⟨v, hv, hvσ, b C (1, 0), ⟨h0, ?_⟩, hcirc C⟩
      rw [← hveq v hv _ hzv.1, hvσ, ← connectedComponentIn_eq hpath]
      exact mem_connectedComponentIn (sutures_subset_part σ (P.filled_subset h0))
    · rintro ⟨v, hv, rfl, z, ⟨hzf, hzv⟩, hzC⟩
      rw [hKW]
      refine mem_iUnion₂.2 ⟨v, hv, ?_, fun hf => ?_⟩
      · rw [← hveq v hv z hzv]
        have hCz : b C (1, 0) ∈ connectedComponentIn (P.part v.1) z := by
          have hz2 : connectedComponentIn P.filled z ⊆ connectedComponentIn (P.part v.1) z :=
            connectedComponentIn_mono z (P.filled_subset.trans (sutures_subset_part v.1))
          refine hz2 ?_
          rw [hzC, ← hcirc C]
          exact mem_connectedComponentIn h0
        rw [connectedComponentIn_eq hCz]
        exact hpath
      · have := (P.filled_subset hf).2
        rw [hsσ] at this
        cases hv' : v.1 <;> simp [hv', sideSign] at this
  let ψ : (Σ v : S, ↥(Fc v.1)) → P.bandSides b y := fun q =>
    ⟨(⟨q.2.1, hFc _ q.2.2⟩, q.1.1.1), (hiff _).2 ⟨q.1.1, q.1.2, rfl, q.2.2⟩⟩
  have hψ : Bijective ψ := by
    refine ⟨?_, fun ⟨p, hp⟩ => ?_⟩
    · rintro ⟨⟨v, hv⟩, C, hC⟩ ⟨⟨w, hw⟩, D, hD⟩ h
      have h' := congrArg Subtype.val h
      simp only [ψ, Prod.mk.injEq, Subtype.mk.injEq] at h'
      obtain ⟨rfl, hvw⟩ := h'
      obtain ⟨z, hz, rfl⟩ := hC
      obtain ⟨u, hu, huz⟩ := hD
      obtain rfl : v = w := by
        refine Prod.ext hvw ?_
        have hsub : connectedComponentIn P.filled u ⊆ connectedComponentIn (P.part v.1) u :=
          connectedComponentIn_mono u (P.filled_subset.trans (sutures_subset_part v.1))
        have hzu : z ∈ connectedComponentIn (P.part v.1) u :=
          hsub (huz ▸ mem_connectedComponentIn hz.1)
        rw [← hveq v hv z hz.2, ← hveq w hw u hu.2, ← hvw, connectedComponentIn_eq hzu]
      rfl
    · obtain ⟨v, hv, hvσ, hC⟩ := (hiff p).1 hp
      exact ⟨⟨⟨v, hv⟩, p.1.1, hC⟩, Subtype.ext (Prod.ext rfl hvσ)⟩
  have : ∀ v : S, Finite ↥(Fc v.1) := fun v => (P.finite_filledCircles.subset (hFc v.1)).to_subtype
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_of_bijective ψ hψ, Nat.card_sigma,
    ← Finset.sum_coe_sort S fun v => (connectedComponentIn P.filled '' (P.filled ∩ v.2)).ncard]
  exact Finset.sum_congr rfl fun v _ => Nat.card_coe_set_eq _

/-- Parts that close up minimally along their sutures that are not filled, each capping to a disc
or an annulus, with two sides of these sutures fewer than twice their number, cap to a sphere. -/
theorem hasFilledSphere_of_parts (hN : IsOrientableManifold 3 N) (S : Finset (Bool × Set N))
    (hne : S.Nonempty) (hS : ∀ v ∈ S, v.2 ∈ connectedComponentIn (P.part v.1) '' P.part v.1)
    (hfree : ∀ v ∈ S, (P.freeCircles v.2).Nonempty)
    (hcap : ∀ v ∈ S, 0 ≤ eulerCharacteristic v.2 +
      (connectedComponentIn P.filled '' (P.filled ∩ v.2)).ncard)
    (hclosed : ∀ v ∈ S, ∀ z ∈ v.2 ∩ (P.sutures \ P.filled), ∀ b, ∃ w ∈ S, w.1 = b ∧ z ∈ w.2)
    (hsum : ∑ v ∈ S, (P.freeCircles v.2).ncard + 2 = 2 * S.card)
    (hmin : ∀ T ⊆ S, T.Nonempty → (∀ v ∈ S, ∀ w ∈ T,
      (v.2 ∩ w.2 ∩ (P.sutures \ P.filled)).Nonempty → v ∈ T) → T = S) :
    P.HasFilledSphere := by
  classical
  obtain ⟨hvA, hveq, hvc⟩ := parts_facts S hS
  obtain ⟨b, hb, hsign, hfB, -⟩ := P.exists_isBands_sign
  have := P.finite_filledCircles.to_subtype
  have : CompactSpace P.sutures := isCompact_iff_compactSpace.1 P.isCompact_sutures
  have := P.hasArcs_sutures.locallyConnectedSpace
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨_, y, ⟨hy, hyf⟩, rfl⟩ := hfree v₀ hv₀
  set W := ⋃ v ∈ S, v.2 \ P.filled
  -- the component of the edge off the filled sutures is made of these parts
  set Z := P.edge \ P.filled
  have hWZ : W ⊆ Z := iUnion₂_subset fun v hv z hz =>
    ⟨part_subset_edge _ (hvA v hv hz.1), hz.2⟩
  have hKW : P.offFilled y = W := offFilled_eq_iUnion S hS hclosed hmin hv₀ hy hyf
  -- the interiors of the bands are the band of height one about the filled sutures
  obtain ⟨m, e, hm, he, hes, her, he0⟩ := P.exists_openBand
  have hm0 : 0 < m := by linarith
  set F : Set P.sutures := Subtype.val ⁻¹' P.filled
  have hFo : IsClopen F := by
    have key : ∀ a a' : P.sutures, a' ∈ connectedComponent a → a ∈ F → a' ∈ F :=
      fun a a' ha' haF => P.filled_components a.1 haF (by
        show a'.1 ∈ connectedComponentIn P.sutures a.1
        rw [connectedComponentIn_eq_image a.2]
        exact ⟨a', ha', rfl⟩)
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun a ha => ?_),
      isOpen_iff_mem_nhds.2 fun a ha => ?_⟩
    · exact mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
        fun a' ha' hF => ha (key a' a (connectedComponent_eq ha' ▸ mem_connectedComponent) hF)
    · exact mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
        fun a' ha' => key a a' ha' ha
  set U : Set N := Subtype.val '' (e '' F ×ˢ univ)
  have hmemU : ∀ p, (e p).1 ∈ U ↔ p.1 ∈ F := fun p => by
    simp only [U, Subtype.val_injective.mem_set_image, he.injective.mem_set_image, mem_prod,
      mem_univ, and_true]
  have hband : ∀ z ∈ P.edge, z ∈ (⋃ C, b C '' (univ ×ˢ Ioo (-1) 1)) ↔ z ∈ U ∧ |P.sign z| < 1 :=
    fun z hz => mem_bandInterior_iff hb hsign hfB hm he hes her he0 hFo hz
  set τ : N → ℝ := U.indicator 1
  have hτI : ∀ z, τ z ∈ Icc (0 : ℝ) 1 := fun z => by
    by_cases hz : z ∈ U <;> simp [τ, hz]
  have hτloc : ∀ z ∈ P.edge, |P.sign z| ≤ 1 → ∀ᶠ u in 𝓝[P.edge] z, τ u = τ z := by
    intro z hz hzs
    obtain ⟨⟨a, s⟩, hp⟩ := her ⟨z, hz⟩ (hzs.trans_lt hm)
    obtain rfl : (e (a, s)).1 = z := congrArg Subtype.val hp
    rw [eventually_nhdsWithin_iff]
    set G : Set P.sutures := if a ∈ F then F else Fᶜ
    have hG : IsOpen G ∧ a ∈ G ∧ ∀ a' ∈ G, (a' ∈ F ↔ a ∈ F) := by
      by_cases ha : a ∈ F
      · simp only [G, if_pos ha]
        exact ⟨hFo.isOpen, ha, fun a' ha' => iff_of_true ha' ha⟩
      · simp only [G, if_neg ha]
        exact ⟨hFo.compl.isOpen, ha, fun a' ha' => iff_of_false ha' ha⟩
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (he.isOpenMap _ (hG.1.prod isOpen_univ))
    filter_upwards [hO.mem_nhds (hOe.ge ⟨(a, s), ⟨hG.2.1, trivial⟩, rfl⟩)] with u hu huE
    obtain ⟨⟨a', s'⟩, ⟨ha', -⟩, hae⟩ :=
      hOe.le (show (⟨u, huE⟩ : P.edge) ∈ Subtype.val ⁻¹' O from hu)
    obtain rfl : (e (a', s')).1 = u := congrArg Subtype.val hae
    by_cases hF : a ∈ F <;> simp [τ, hmemU, hG.2.2 a' ha', hF]
  have hcore : ∀ z ∈ P.edge, z ∈ P.bandCore b ↔ τ z ≤ |P.sign z| := fun z hz => by
    refine ⟨fun h => ?_, fun h => ⟨hz, fun h' => ?_⟩⟩
    · by_cases hU : z ∈ U
      · rw [show τ z = 1 from indicator_of_mem hU _]
        exact not_lt.1 fun hlt => h.2 ((hband z hz).2 ⟨hU, hlt⟩)
      · rw [show τ z = 0 from indicator_of_notMem hU _]
        exact abs_nonneg _
    · obtain ⟨hU, hlt⟩ := (hband z hz).1 h'
      rw [show τ z = 1 from indicator_of_mem hU _] at h
      exact absurd hlt (not_lt.2 h)
  have hfilU : ∀ z ∈ P.filled, z ∈ U := fun z hz => by
    have h := (hmemU (⟨z, P.filled_subset hz⟩, ⟨0, by norm_num⟩)).2
      (show (⟨z, P.filled_subset hz⟩ : P.sutures) ∈ F from hz)
    rwa [he0] at h
  -- the core of the component in the two signs
  set X := P.offFilled y ∩ P.bandCore b
  have hXW : ∀ z, z ∈ X ↔ z ∈ W ∧ τ z ≤ |P.sign z| := fun z => by
    rw [show X = W ∩ P.bandCore b from by rw [← hKW]]
    exact ⟨fun h => ⟨h.1, (hcore z (hWZ h.1).1).1 h.2⟩,
      fun h => ⟨h.1, (hcore z (hWZ h.1).1).2 h.2⟩⟩
  have hside : ∀ σ, HasEulerChar ↥(X ∩ P.part σ)
      (∑ v ∈ S.filter (fun v => v.1 = σ), eulerCharacteristic v.2) := fun σ => by
    set Sσ := S.filter fun v => v.1 = σ
    rw [show X ∩ P.part σ = ⋃ v ∈ Sσ, {z | z ∈ v.2 ∧ τ z ≤ |P.sign z|} from Set.ext fun z => by
      constructor
      · rintro ⟨hz, hzσ⟩
        obtain ⟨hzW, hzτ⟩ := (hXW z).1 hz
        obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hzW
        obtain ⟨v, hv, hvσ, hzv⟩ : ∃ v ∈ S, v.1 = σ ∧ z ∈ v.2 := by
          by_cases hws : w.1 = σ
          · exact ⟨w, hw, hws, hzw.1⟩
          · exact hclosed w hw z
              ⟨hzw.1, mem_sutures_of_part hws (hvA w hw hzw.1) hzσ, hzw.2⟩ σ
        exact mem_iUnion₂.2 ⟨v, Finset.mem_filter.2 ⟨hv, hvσ⟩, hzv, hzτ⟩
      · intro h
        obtain ⟨v, hv, hzv, hzτ⟩ := mem_iUnion₂.1 h
        obtain ⟨hvS, rfl⟩ := Finset.mem_filter.1 hv
        refine ⟨(hXW z).2 ⟨mem_iUnion₂.2 ⟨v, hvS, hzv, fun hf => ?_⟩, hzτ⟩, hvA v hvS hzv⟩
        rw [show τ z = 1 from indicator_of_mem (hfilU z hf) _,
          (P.filled_subset hf).2, abs_zero] at hzτ
        exact absurd hzτ (by norm_num)]
    have hsub : ∀ v ∈ Sσ, v ∈ S ∧ v.1 = σ := fun v hv => Finset.mem_filter.1 hv
    refine HasEulerChar.biUnion_of_isCompact Sσ (fun v hv => ?_) (fun v hv w hw hne => ?_)
      fun v hv => ?_
    · have hvS := (hsub v hv).1
      rw [show {z | z ∈ v.2 ∧ τ z ≤ |P.sign z|} = P.bandCore b ∩ v.2 from Set.ext fun z =>
        ⟨fun h => ⟨(hcore z (part_subset_edge _ (hvA v hvS h.1))).2 h.2, h.1⟩,
          fun h => ⟨h.2, (hcore z h.1.1).1 h.1⟩⟩]
      exact hb.isCompact_core.inter_right (hvc v hvS)
    · refine disjoint_left.2 fun z hz hz' => hne ?_
      obtain ⟨hvS, hvσ⟩ := hsub v hv
      obtain ⟨hwS, hwσ⟩ := hsub w hw
      refine Prod.ext (hvσ.trans hwσ.symm) ?_
      rw [← hveq v hvS z hz.1, ← hveq w hwS z hz'.1, hvσ, hwσ]
    · obtain ⟨hvS, hvσ⟩ := hsub v hv
      obtain ⟨x, hx, hxv⟩ := hS v hvS
      rw [← hxv]
      exact hasEulerChar_raised hN (part_eq _) hx hτI hτloc
  -- glue the two signs along the sutures that are not filled
  have hXK : X ⊆ P.edge := fun z hz => hz.2.1
  set Ya : Set P.sutures := {a | a.1 ∈ W}
  have hWc : IsClopen Ya := by
    refine ⟨?_, ?_⟩
    · rw [show Ya = Subtype.val ⁻¹' (⋃ v ∈ S, v.2) ∩ Fᶜ from Set.ext fun a => ⟨fun ha => ?_,
        fun ⟨ha, hF⟩ => ?_⟩]
      · exact ((S.finite_toSet.isClosed_biUnion hvc).preimage continuous_subtype_val).inter
          hFo.compl.isClosed
      · obtain ⟨v, hv, hav⟩ := mem_iUnion₂.1 ha
        exact ⟨mem_iUnion₂.2 ⟨v, hv, hav.1⟩, hav.2⟩
      · obtain ⟨v, hv, hav⟩ := mem_iUnion₂.1 ha
        exact mem_iUnion₂.2 ⟨v, hv, hav, hF⟩
    · obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hb.isOpen_offFilled (y := y))
      rw [show Ya = Subtype.val ⁻¹' O from Set.ext fun a => ?_]
      · exact hO.preimage continuous_subtype_val
      rw [mem_ofPred_eq, ← hKW]
      exact (Set.ext_iff.1 hOe ⟨a.1, a.2.1⟩).symm
  have : CompactSpace Ya := isCompact_iff_compactSpace.1 hWc.isClosed.isCompact
  have hYχ : HasEulerChar Ya 0 := (P.hasArcs_sutures.of_isOpen hWc.isOpen).hasEulerChar
  -- short lines across them stay in the core
  let c : ℝ → Ioo (-1 : ℝ) 1 := fun t => ⟨Real.arctan t / (4 * m), by
    have h2 : |Real.arctan t| < 4 * m := (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan t,
      Real.arctan_lt_pi_div_two t⟩).trans (by linarith [Real.pi_lt_four])
    rw [abs_lt] at h2
    exact ⟨by rw [lt_div_iff₀ (by linarith)]; linarith, by
      rw [div_lt_one (by linarith)]; exact h2.2⟩⟩
  have hc : IsOpenEmbedding c := by
    refine IsOpenEmbedding.of_comp c isOpen_Ioo.isOpenEmbedding_subtypeVal ?_
    exact (Homeomorph.mulRight₀ (4 * m)⁻¹ (by positivity)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding)
  have hc0 : ∀ t, (c t).1 = Real.arctan t / (4 * m) := fun _ => rfl
  have hline : ∀ (a : Ya) (t : ℝ), (e (a.1, c t)).1 ∈ X := fun a t => by
    have haF : a.1 ∉ F := fun h => (hWZ a.2).2 h
    let ℓ : ℝ → N := fun t => (e (a.1, c t)).1
    have hℓ : Continuous ℓ :=
      continuous_subtype_val.comp (he.continuous.comp (continuous_const.prodMk hc.continuous))
    have hℓ0 : ℓ 0 = a.1.1 := by
      show (e (a.1, c 0)).1 = a.1.1
      rw [show c 0 = ⟨0, by norm_num⟩ from Subtype.ext (by simp [c])]
      exact he0 _
    have hU : ∀ t, ℓ t ∉ U := fun t h => haF ((hmemU _).1 h)
    refine (hXW _).2 ⟨?_, ?_⟩
    · rw [← hKW]
      show ℓ t ∈ P.offFilled y
      rw [offFilled, connectedComponentIn_eq (show a.1.1 ∈ P.offFilled y from hKW ▸ a.2)]
      refine (isPreconnected_range hℓ).subset_connectedComponentIn ⟨0, hℓ0⟩ ?_ ⟨t, rfl⟩
      rintro _ ⟨u, rfl⟩
      exact ⟨(e (a.1, c u)).2, fun h => hU u (hfilU _ h)⟩
    · rw [show τ (e (a.1, c t)).1 = 0 from indicator_of_notMem (hU t) _]
      exact abs_nonneg _
  let g : Ya × ℝ → X := fun p => ⟨(e (p.1.1, c p.2)).1, hline p.1 p.2⟩
  have hg : IsOpenEmbedding g := by
    have h1 : IsOpenEmbedding fun p : Ya × ℝ => e (p.1.1, c p.2) :=
      he.comp (hWc.isOpen.isOpenEmbedding_subtypeVal.prodMap hc)
    have hgc : Continuous g := (continuous_subtype_val.comp h1.continuous).subtype_mk _
    have h2 : IsEmbedding ((Subtype.val : X → N) ∘ g) :=
      (IsEmbedding.subtypeVal (p := (· ∈ P.edge))).comp h1.isEmbedding
    refine ⟨.of_comp hgc continuous_subtype_val h2, ?_⟩
    rw [show range g = (fun z : X => (⟨z.1, hXK z.2⟩ : P.edge)) ⁻¹'
        range (fun p : Ya × ℝ => e (p.1.1, c p.2)) from Set.ext fun z => ?_]
    · exact h1.isOpen_range.preimage (continuous_subtype_val.subtype_mk _)
    exact ⟨fun ⟨p, hp⟩ => ⟨p, Subtype.ext (congrArg Subtype.val hp :)⟩,
      fun ⟨p, hp⟩ => ⟨p, Subtype.ext (congrArg Subtype.val hp :)⟩⟩
  have hgs : ∀ p, P.sign (g p).1 = Real.arctan p.2 / 4 := fun p => by
    show P.sign (e (p.1.1, c p.2)).1 = _
    rw [hes, hc0]
    field_simp
  have hgA : ∀ p σ, (g p).1 ∈ P.part σ ↔ if σ then 0 ≤ p.2 else p.2 ≤ 0 := fun p σ => by
    have hedge : P.height (g p).1 = 0 := hXK (g p).2
    cases σ
    · show _ ∧ P.sign _ ≤ 0 ↔ _
      rw [hgs, and_iff_right hedge, div_le_iff₀ four_pos, zero_mul]
      simp only [Bool.false_eq_true, if_false]
      conv_rhs => rw [← Real.arctan_le_arctan_iff, Real.arctan_zero]
    · show _ ∧ 0 ≤ P.sign _ ↔ _
      rw [hgs, and_iff_right hedge, le_div_iff₀ four_pos, zero_mul]
      simp only [if_true]
      conv_rhs => rw [← Real.arctan_le_arctan_iff, Real.arctan_zero]
  let piece : ∀ σ, ↥(X ∩ P.part σ) ≃ₜ ↥(Subtype.val ⁻¹' P.part σ : Set X) := fun σ =>
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hclσ : ∀ σ, IsClosed (P.part σ) := fun σ => by
    cases σ
    exacts [P.isCompact_rMinus.isClosed, P.isCompact_rPlus.isClosed]
  have hXχ := HasEulerChar.of_seam (A := (Subtype.val ⁻¹' P.part false : Set X))
    (B := Subtype.val ⁻¹' P.part true) (e := g) ((hclσ _).preimage continuous_subtype_val)
    ((hclσ _).preimage continuous_subtype_val)
    (eq_univ_of_forall fun z => by
      rcases le_total 0 (P.sign z.1) with h | h
      exacts [Or.inr ⟨hXK z.2, h⟩, Or.inl ⟨hXK z.2, h⟩])
    hg (fun p => by simpa using hgA p false) (fun p => by simpa using hgA p true)
    (fun z hz => by
      have hzs : z.1 ∈ P.sutures := mem_sutures_of_part Bool.false_ne_true hz.1 hz.2
      have hzW : z.1 ∈ W := ((hXW _).1 z.2).1
      refine ⟨(⟨⟨z.1, hzs⟩, hzW⟩, 0), Subtype.ext ?_⟩
      show (e (_, c 0)).1 = z.1
      rw [show c 0 = ⟨0, by norm_num⟩ from Subtype.ext (by simp [c])]
      exact he0 _)
    ((hside false).of_homeomorph (piece false)) ((hside true).of_homeomorph (piece true)) hYχ
  -- the sides of the filled sutures towards it are the filled sutures of the parts
  have hsides := ncard_bandSides S hS hb hsign hKW
  -- the count
  have hyS : y ∈ P.edge \ P.filledBand 1 := by
    refine ⟨hyf.1.1, fun h => ?_⟩
    obtain ⟨C, ⟨c, t⟩, ⟨-, ht⟩, hct⟩ := mem_iUnion.1 (hfB.subset h)
    have h1 := hsign C c t ht
    rw [hct, hyf.1.2] at h1
    refine hyf.2 (hct ▸ (hb.mem_filled_iff ht).2 h1.symm)
  obtain ⟨b', hb', hK, hn⟩ := P.exists_bands_of_component hyS
  refine ⟨y, hyS, ?_⟩
  obtain ⟨f, -⟩ := hb.exists_homotopyEquiv (y := y)
  obtain ⟨f', -⟩ := hb'.exists_homotopyEquiv (y := y)
  simp only
  have hval : ∀ v ∈ S, eulerCharacteristic v.2 +
      ((connectedComponentIn P.filled '' (P.filled ∩ v.2)).ncard : ℤ) =
        2 - ((P.freeCircles v.2).ncard : ℤ) := fun v hv => by
    obtain ⟨x, hx, hxv⟩ := hS v hv
    rw [← hxv]
    exact eulerCharacteristic_part_add hN hx (hxv ▸ hfree v hv) (hxv ▸ hcap v hv)
  rw [hn, hK, eulerCharacteristic_eq_of_homotopyEquiv (f'.trans f.symm), ← hb.bandSides_eq hb',
    hXχ.eulerCharacteristic_eq, hsides, sub_zero, Nat.cast_sum, ← sum_eq_sum_false_add_true S,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl hval, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum]
  have : (↑(∑ v ∈ S, (P.freeCircles v.2).ncard) : ℤ) + 2 = 2 * S.card := by exact_mod_cast hsum
  linarith

end Sutured.Piece

end Canon

end
