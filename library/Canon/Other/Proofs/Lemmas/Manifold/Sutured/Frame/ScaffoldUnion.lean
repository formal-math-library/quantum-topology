import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Scaffold

/-!
# Scaffolds of the parts of a side

Scaffolds of finitely many parts of a side with disjoint neighbourhoods, whose cores lie in these
and whose sheet maps are minus one outside, make up a scaffold of the side.

## Main results

* `Canon.Sutured.Scaffold.exists_of_parts`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A preconnected set covered by disjoint open sets lies in the one it meets. -/
private theorem subset_of_pairwise_disjoint {ι : Type} {U : ι → Set N} (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) {C : Set N} (hC : IsPreconnected C)
    (hcov : C ⊆ ⋃ i, U i) {i : ι} (hne : (C ∩ U i).Nonempty) : C ⊆ U i := by
  refine hC.subset_left_of_subset_union (v := ⋃ j ∈ {j | j ≠ i}, U j) (hU i)
    (isOpen_biUnion fun j _ => hU j) (disjoint_iUnion₂_right.2 fun j hj => hd (Ne.symm hj))
    (fun x hx => ?_) hne
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
  rcases eq_or_ne j i with rfl | hji
  exacts [.inl hj, .inr (mem_biUnion hji hj)]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A component of a set covered by disjoint open sets is one of its part in one of these. -/
private theorem connectedComponentIn_part {ι : Type} {U : ι → Set N} (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) {T T' : Set N} (hT : T ⊆ ⋃ i, U i) {i : ι}
    {x : N} (hx : x ∈ T) (hxU : x ∈ U i) (hT' : T' ⊆ U i) (hiff : ∀ y ∈ U i, y ∈ T ↔ y ∈ T') :
    connectedComponentIn T x = connectedComponentIn T' x := by
  have hsub : connectedComponentIn T x ⊆ U i := subset_of_pairwise_disjoint hU hd
    isPreconnected_connectedComponentIn (fun y hy => hT (connectedComponentIn_subset _ _ hy))
    ⟨x, mem_connectedComponentIn hx, hxU⟩
  exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hx) fun y hy =>
      (hiff y (hsub hy)).1 (connectedComponentIn_subset _ _ hy)).antisymm
    (connectedComponentIn_mono x fun y hy => (hiff y (hT' hy)).2 hy)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A disc of the edge bounded by a rim in one part lies in the edge of the part. -/
private theorem boundsDiscIn_part {ι : Type} {U : ι → Set N} (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) {h : N → ℝ} {k : ι → N → ℝ}
    (heq : ∀ i, EqOn (k i) h (U i)) (hcov : {x | 0 ≤ h x} ⊆ ⋃ i, U i) {D : Set N} {i : ι}
    (hDU : D ⊆ U i) (hb : BoundsDiscIn {y | h y = 0} (D ∩ {y | h y = 0})) :
    BoundsDiscIn {y | k i y = 0} (D ∩ {y | k i y = 0}) := by
  have hedge : D ∩ {y | h y = 0} = D ∩ {y | k i y = 0} :=
    Set.ext fun y => and_congr_right fun hy => by rw [mem_ofPred_eq, mem_ofPred_eq, heq i (hDU hy)]
  obtain ⟨g, hg, hgA, hgb⟩ := hb
  refine ⟨g, hg, ?_, hgb.trans hedge⟩
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (r := 1)).2 zero_le_one
  have hv' : g ⟨v, sphere_subset_closedBall hv⟩ ∈ D ∩ {y | h y = 0} :=
    hgb.subset (mem_image_of_mem g (mem_sphere_zero_iff_norm.1 hv))
  have hgU : range g ⊆ U i := subset_of_pairwise_disjoint hU hd
    (isPreconnected_range hg.continuous)
    (fun y hy => hcov (show h y = 0 from hgA hy).ge)
    ⟨_, mem_range_self _, hDU hv'.1⟩
  intro y hy
  show k i y = 0
  rw [heq i (hgU hy)]
  exact hgA hy

variable {h : N → ℝ} {ι : Type} [Fintype ι] {U : ι → Set N}

/-- Scaffolds of parts of a side with disjoint neighbourhoods make up one of the side, with the
cores of the parts. -/
theorem Scaffold.exists_of_parts {k : ι → N → ℝ} (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hside : ∀ i, {x | 0 ≤ k i x} ⊆ U i)
    (heq : ∀ i, EqOn (k i) h (U i)) (hcov : {x | 0 ≤ h x} ⊆ ⋃ i, U i) (S : ∀ i, Scaffold (k i))
    (hcore : ∀ i j, {x | 0 ≤ (S i).core j x} ⊆ U i) (hdisc : ∀ i, ∀ x ∉ U i, (S i).disc x = -1) :
    ∃ (T : Scaffold h) (σ : Fin T.card → Σ i, Fin (S i).card),
      Injective σ ∧ ∀ m, T.core m = (S (σ m).1).core (σ m).2 := by
  classical
  let e := (Fintype.equivFin (Σ i, Fin (S i).card)).symm
  set core : Fin (Fintype.card (Σ i, Fin (S i).card)) → N → ℝ :=
    fun m => (S (e m).1).core (e m).2
  have hsymm : ∀ i l, core (e.symm ⟨i, l⟩) = (S i).core l := fun i l =>
    congrArg (fun a : Σ i, Fin (S i).card => (S a.1).core a.2) (e.apply_symm_apply ⟨i, l⟩)
  let ψ : N → ℂ := fun x => ∑ i, ((S i).disc x + 1) - 1
  have hψU : ∀ {i x}, x ∈ U i → ψ =ᶠ[𝓝 x] (S i).disc := fun {i x} hx => by
    filter_upwards [(hU i).mem_nhds hx] with y hy
    simp only [ψ]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), add_sub_cancel_right]
    intro j _ hj
    rw [hdisc j y fun hyj => disjoint_left.1 (hd hj) hyj hy, neg_add_cancel]
  have hψx : ∀ {i x}, x ∈ U i → ψ x = (S i).disc x := fun hx => (hψU hx).self_of_nhds
  have hψim : ∀ {i x}, x ∈ U i → (fun y => (ψ y).im) =ᶠ[𝓝 x] fun y => ((S i).disc y).im :=
    fun hx => (hψU hx).mono fun y hy => congrArg Complex.im hy
  have hhU : ∀ {i x}, x ∈ U i → h =ᶠ[𝓝 x] k i := fun {i x} hx =>
    eventually_of_mem ((hU i).mem_nhds hx) fun y hy => (heq i hy).symm
  have hcU : ∀ m, {x | 0 ≤ core m x} ⊆ U (e m).1 := fun m => hcore _ _
  have hother : ∀ {i x}, x ∈ U i → ∀ j, j ≠ i → ∀ l, (S j).core l x < 0 :=
    fun {i x} hx j hj l => not_le.1 fun hle => disjoint_left.1 (hd hj) (hcore j l hle) hx
  -- the signs of the cores on a neighbourhood
  have hle : ∀ {i x}, x ∈ U i → ((∀ m, core m x ≤ 0) ↔ ∀ l, (S i).core l x ≤ 0) :=
    fun {i x} hx => ⟨fun hm l => hsymm i l ▸ hm (e.symm ⟨i, l⟩),
      fun hl m => by
        rcases eq_or_ne (e m).1 i with he | he
        · subst he; exact hl _
        · exact (hother hx _ he _).le⟩
  have hlt : ∀ {i x}, x ∈ U i → ((∀ m, core m x < 0) ↔ ∀ l, (S i).core l x < 0) :=
    fun {i x} hx => ⟨fun hm l => hsymm i l ▸ hm (e.symm ⟨i, l⟩),
      fun hl m => by
        rcases eq_or_ne (e m).1 i with he | he
        · subst he; exact hl _
        · exact hother hx _ he _⟩
  have hzero : ∀ {i x}, x ∈ U i → ((∃ m, core m x = 0) ↔ ∃ l, (S i).core l x = 0) :=
    fun {i x} hx => ⟨fun ⟨m, hm⟩ => by
        obtain rfl : (e m).1 = i := by_contra fun he => (hother hx _ he _).ne hm
        exact ⟨_, hm⟩,
      fun ⟨l, hl⟩ => ⟨e.symm ⟨i, l⟩, (hsymm i l).symm ▸ hl⟩⟩
  have hnn : ∀ {x}, 0 ≤ h x → ∃ i, x ∈ U i ∧ 0 ≤ k i x := fun {x} hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    exact ⟨i, hi, (heq i hi).symm ▸ hx⟩
  -- the sheet and the regions
  have hsheet : ∀ {i x}, x ∈ U i →
      (x ∈ sheetOf h core ψ ↔ x ∈ sheetOf (k i) (S i).core (S i).disc) := fun {i x} hx => by
    simp only [sheetOf, offCoresOf, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
      hψx hx, hle hx, heq i hx]
  have hreg : ∀ {i x}, x ∈ U i →
      (x ∈ regionsOf h core ψ ↔ x ∈ regionsOf (k i) (S i).core (S i).disc) := fun {i x} hx => by
    simp only [regionsOf, mem_ofPred_eq, hψx hx, hlt hx, heq i hx]
  have hcomp : ∀ {T : Set N} {T' : ι → Set N}, (∀ y ∈ T, 0 ≤ h y) → (∀ i, T' i ⊆ U i) →
      (∀ i y, y ∈ U i → (y ∈ T ↔ y ∈ T' i)) → ∀ {i x}, x ∈ T → x ∈ U i →
      connectedComponentIn T x = connectedComponentIn (T' i) x :=
    fun {T T'} hT hT' hiff {i x} hx hxU => connectedComponentIn_part hU hd
      (fun y hy => hcov (hT y hy)) hx hxU (hT' i) (hiff i)
  have hcs : ∀ {i x}, x ∈ sheetOf h core ψ → x ∈ U i →
      connectedComponentIn (sheetOf h core ψ) x =
        connectedComponentIn (sheetOf (k i) (S i).core (S i).disc) x :=
    fun hx hxU => hcomp (T := sheetOf h core ψ)
      (T' := fun i => sheetOf (k i) (S i).core (S i).disc) (fun y hy => hy.1.1)
      (fun i y hy => hside i hy.1.1) (fun i y hy => hsheet hy) hx hxU
  have hmd : ∀ i, ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ((S i).disc y).im) x := fun i x =>
    ((Complex.imCLM.contMDiff.comp (S i).contMDiff) x).mdifferentiableAt (by simp)
  have hpart : ∀ {x}, x ∈ sheetOf h core ψ →
      ∃ i, x ∈ U i ∧ x ∈ sheetOf (k i) (S i).core (S i).disc := fun {x} hx => by
    obtain ⟨i, hi, -⟩ := hnn hx.1.1
    exact ⟨i, hi, (hsheet hi).1 hx⟩
  refine ⟨{
    card := _
    core := core
    disc := ψ
    isStage := fun m => (S _).isStage _
    disjoint := fun m m' hne => ?_
    core_transverse := fun m x h0 hc => ?_
    mouth := fun m => ?_
    finger := fun m => ?_
    discsRetreat := fun m => ?_
    contMDiff := (contMDiff_finsetSum fun i _ => (S i).contMDiff.add contMDiff_const).sub
      contMDiff_const
    norm_eq_one := fun x hx => ?_
    regular := fun x hx => ?_
    transverse_edge := fun x hx h0 => ?_
    transverse_core := fun m x hx hc => ?_
    transverse_mouth := fun m x hx h0 hc => ?_
    isDisc := fun x hx => ?_
    simplyConnected := fun x hx => ?_
    isPreconnected_collar := fun m => ?_
    isPreconnected_bottom := fun x hx => ?_
    essential := fun x hx hfree => ?_ }, e, e.injective, fun m => rfl⟩
  · show Disjoint _ _
    rcases eq_or_ne (e m).1 (e m').1 with he | he
    · refine (?_ : Disjoint {x | 0 ≤ core m x} {x | 0 ≤ core m' x})
      have hne' : e m ≠ e m' := e.injective.ne hne
      simp only [core]
      revert hne'
      generalize e m = a, e m' = b at he ⊢
      obtain ⟨i, l⟩ := a
      obtain ⟨j, l'⟩ := b
      obtain rfl : i = j := he
      exact fun hne' => (S i).disjoint fun hl => hne' (congrArg (Sigma.mk i) hl)
    · exact (hd he).mono (hcU m) (hcU m')
  · have hx := hcU m (show 0 ≤ core m x from hc.ge)
    have hev : (fun y => (h y, core m y)) =ᶠ[𝓝 x] fun y => (k (e m).1 y, core m y) :=
      (hhU hx).mono fun y hy => Prod.ext hy rfl
    rw [hev.mfderiv_eq]
    exact (S _).core_transverse _ x (((hhU hx).self_of_nhds).symm.trans h0) hc
  · obtain ⟨em⟩ := (S (e m).1).mouth (e m).2
    refine ⟨(Homeomorph.setCongr (Set.ext fun x => and_congr_left fun hx => ?_)).trans em⟩
    rw [heq _ (hcU m hx)]
  · obtain ⟨c, C, hc, hC, hCv, hCs, hp, hCeq⟩ := (S (e m).1).finger (e m).2
    refine ⟨c.restrOpen _ (c.isOpen_inter_preimage (hU (e m).1)), C,
      ⟨hc.contMDiffOn.mono inter_subset_left, hc.contMDiffOn_symm.mono inter_subset_left,
        fun p hp' => ?_, fun p hp' => ?_⟩, hC, hCv,
      fun p hp' => ⟨hCs hp', hCs hp', hcU m (hCeq.subset (mem_image_of_mem c hp')).1⟩, hp, ?_⟩
    · show 0 < h (c p) ↔ _
      rw [← heq _ hp'.2.2]
      exact hc.pos_iff p hp'.1
    · show h (c p) = 0 ↔ _
      rw [← heq _ hp'.2.2]
      exact hc.eq_zero_iff p hp'.1
    · show c '' C = _
      rw [hCeq]
      exact Set.ext fun x => and_congr_right fun hx => by rw [heq _ (hcU m hx)]
  · intro f hf hfO hfS
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 norm_one
    have hfU : f '' closedBall 0 1 ⊆ U (e m).1 := subset_of_pairwise_disjoint hU hd
      ((convex_closedBall (0 : ℂ) 1).isPreconnected.image f hf)
      (hfO.image_subset.trans hcov)
      ⟨f 1, mem_image_of_mem f (sphere_subset_closedBall h1), hcU m (hfS h1).2⟩
    obtain ⟨f', hf', hf'S, he⟩ := (S (e m).1).discsRetreat (e m).2 f hf
      (fun z hz => show 0 ≤ k (e m).1 (f z) from
        (heq _ (hfU (mem_image_of_mem f hz))).symm ▸ hfO hz)
      (fun z hz => ⟨(heq _ (hcU m (hfS hz).2)).symm ▸ (hfS hz).1, (hfS hz).2⟩)
    exact ⟨f', hf', fun z hz =>
      ⟨(heq _ (hcU m (hf'S hz).2)) ▸ (hf'S hz).1, (hf'S hz).2⟩, he⟩
  · obtain ⟨i, hi, hki⟩ := hnn hx.1
    rw [hψx hi]
    exact (S i).norm_eq_one x ⟨hki, (hle hi).1 hx.2⟩
  · obtain ⟨i, hi, hx'⟩ := hpart hx
    rw [(hψim hi).mfderiv_eq]
    exact (S i).regular x hx'
  · obtain ⟨i, hi, hx'⟩ := hpart hx
    have hev : (fun y => (h y, (ψ y).im)) =ᶠ[𝓝 x] fun y => (k i y, ((S i).disc y).im) :=
      ((hhU hi).and (hψim hi)).mono fun y hy => Prod.ext hy.1 hy.2
    rw [hev.mfderiv_eq]
    exact (S i).transverse_edge x hx' ((hhU hi).self_of_nhds.symm.trans h0)
  · have hi := hcU m (show 0 ≤ core m x from hc.ge)
    have hev : (fun y => (core m y, (ψ y).im)) =ᶠ[𝓝 x]
        fun y => (core m y, ((S (e m).1).disc y).im) :=
      (hψim hi).mono fun y hy => Prod.ext rfl hy
    rw [hev.mfderiv_eq]
    exact (S _).transverse_core _ x ((hsheet hi).1 hx) hc
  · have hi := hcU m (show 0 ≤ core m x from hc.ge)
    have hev : (fun y => (h y, core m y, (ψ y).im)) =ᶠ[𝓝 x]
        fun y => (k (e m).1 y, core m y, ((S (e m).1).disc y).im) :=
      ((hhU hi).and (hψim hi)).mono fun y hy => Prod.ext hy.1 (Prod.ext rfl hy.2)
    rw [hev.mfderiv_eq]
    exact (S _).transverse_mouth _ x ((hsheet hi).1 hx) ((hhU hi).self_of_nhds.symm.trans h0) hc
  · obtain ⟨i, hi, hx'⟩ := hpart hx
    rw [hcs hx hi]
    exact (S i).isDisc x hx'
  · obtain ⟨i, hi, -⟩ := hnn (le_of_lt hx.1)
    rw [hcomp (T := regionsOf h core ψ) (T' := fun i => regionsOf (k i) (S i).core (S i).disc)
      (fun y hy => hy.1.le) (fun i y hy => hside i hy.1.le) (fun i y hy => hreg hy) hx hi]
    exact (S i).simplyConnected x ((hreg hi).1 hx)
  · rw [show {x | 0 < h x ∧ core m x = 0 ∧ ψ x ≠ 1} =
      {x | 0 < k (e m).1 x ∧ core m x = 0 ∧ (S (e m).1).disc x ≠ 1} from Set.ext fun x => ?_]
    · exact (S _).isPreconnected_collar _
    · constructor <;> rintro ⟨h1, h2, h3⟩ <;> have hi := hcU m (show 0 ≤ core m x from h2.ge)
      · exact ⟨(heq _ hi).symm ▸ h1, h2, hψx hi ▸ h3⟩
      · exact ⟨heq _ hi ▸ h1, h2, (hψx hi).symm ▸ h3⟩
  · obtain ⟨i, hi, hx'⟩ := hpart hx
    rw [hcs hx hi, show connectedComponentIn _ x ∩ {y | ∃ m, core m y = 0} =
      connectedComponentIn _ x ∩ {y | ∃ l, (S i).core l y = 0} from Set.ext fun y =>
        and_congr_right fun hy => hzero (hside i (connectedComponentIn_subset _ _ hy).1.1)]
    exact (S i).isPreconnected_bottom x hx'
  · obtain ⟨i, hi, hx'⟩ := hpart hx
    rw [hcs hx hi] at hfree ⊢
    set D := connectedComponentIn (sheetOf (k i) (S i).core (S i).disc) x
    have hDU : D ⊆ U i := fun y hy => hside i (connectedComponentIn_subset _ _ hy).1.1
    obtain ⟨⟨f, hf⟩, hno⟩ := (S i).essential x hx' fun l => disjoint_left.2 fun y hy hl =>
      disjoint_left.1 (hfree (e.symm ⟨i, l⟩)) hy ((hsymm i l).symm ▸ hl)
    refine ⟨⟨f, fun z => by rw [← heq i (hDU (f z).2)]; exact hf z⟩, fun hb => hno ?_⟩
    exact boundsDiscIn_part hU hd heq hcov hDU hb

end Canon.Sutured

end
