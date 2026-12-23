import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.DiscUnion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Patches
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.PushAcross

/-!
# The patches of a pocket with the parts cut off at them

Let the arcs of the sheet in the closure of the piece of a pocket cut parts off its disc. A patch
and the parts at its arcs form a group: a disc whose rim is where it meets the edge and the cores.
So a group that meets no core crosses the sutures twice if it crosses them at all.

## Main definitions

* `Canon.Sutured.Frame.HasOuterParts`, `Canon.Sutured.Frame.patchGroup`

## Main results

* `Canon.Sutured.Frame.IsPocket.exists_groupDisc`
* `Canon.Sutured.Frame.IsPocket.two_le_ncard_group`
* `Canon.Sutured.Frame.IsPocket.eventually_mem_group_patch`,
  `Canon.Sutured.Frame.IsPocket.eventually_mem_group_part`,
  `Canon.Sutured.Frame.IsPocket.eventually_mem_group_arc`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {φ : N → ℂ}

/-- The disc of the piece of `z` is the closure of the piece and discs `part j` cut off from it by
the arcs `arc j` of the sheet in the closure. -/
structure Frame.HasOuterParts (F : Frame O P) (φ : N → ℂ) (z : N) {n : ℕ}
    (arc part : Fin n → Set N) : Prop where
  iUnion_arc : closure (F.openPiece φ z) ∩ φ ⁻¹' {1} = ⋃ j, arc j
  meets_edge : ∀ j, (arc j ∩ P.edge).Nonempty
  isConnected_arc : ∀ j, IsConnected (arc j)
  disc_eq : connectedComponentIn (discSet P F.core F.disc) z =
    closure (F.openPiece φ z) ∪ ⋃ j, part j
  part_inter : ∀ j, part j ∩ closure (F.openPiece φ z) = arc j
  disjoint : Pairwise fun i j => Disjoint (part i) (part j)
  exists_discMap : ∀ j, ∃ g : ℂ → N, IsDiscMap g ∧ g '' closedBall 0 1 = part j ∧
    g '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = arc j ∧
    g '' {w | ‖w‖ = 1 ∧ w.im ≤ 0} = part j ∩ (P.edge ∪ ⋃ i, {x | F.core i x = 0})

/-- The patch of `x` with the parts at its arcs. -/
def Frame.patchGroup (φ : N → ℂ) (R : Set N) {n : ℕ} (arc part : Fin n → Set N) (x : N) : Set N :=
  connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x ∪
    ⋃ j ∈ {j | arc j ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x}, part j

namespace Frame.HasOuterParts

variable [T2Space N] {F : Frame O P} {z : N} {n : ℕ} {arc part : Fin n → Set N}
  (A : F.HasOuterParts φ z arc part)
include A

omit [T2Space N] in
theorem arc_subset_part (j : Fin n) : arc j ⊆ part j := A.part_inter j ▸ inter_subset_left

omit [T2Space N] in
theorem arc_subset_closure (j : Fin n) : arc j ⊆ closure (F.openPiece φ z) :=
  A.part_inter j ▸ inter_subset_right

omit [T2Space N] in
theorem eq_one_of_mem_arc {j : Fin n} {x : N} (hx : x ∈ arc j) : φ x = 1 :=
  (A.iUnion_arc.ge (mem_iUnion_of_mem j hx)).2

omit [T2Space N] in
theorem part_subset (j : Fin n) : part j ⊆ connectedComponentIn (discSet P F.core F.disc) z :=
  fun _ hx => A.disc_eq.ge (.inr (mem_iUnion_of_mem j hx))

omit [T2Space N] in
theorem part_subset_discSet (j : Fin n) : part j ⊆ discSet P F.core F.disc :=
  (A.part_subset j).trans (connectedComponentIn_subset _ _)

omit [T2Space N] in
theorem isCompact_part (j : Fin n) : IsCompact (part j) := by
  obtain ⟨g, hg, hgi, -⟩ := A.exists_discMap j
  exact hgi ▸ hg.isCompact_image

omit [T2Space N] in
theorem isPreconnected_part (j : Fin n) : IsPreconnected (part j) := by
  obtain ⟨g, hg, hgi, -⟩ := A.exists_discMap j
  exact hgi ▸ hg.isPreconnected_image

/-- Near a point of a part the other parts do not pass. -/
theorem eventually_notMem_part {j : Fin n} {x : N} (hx : x ∈ part j) :
    ∀ᶠ y in 𝓝 x, ∀ k, k ≠ j → y ∉ part k :=
  eventually_all.2 fun k => by
    by_cases hk : k = j
    · exact Eventually.of_forall fun y h => absurd hk h
    · filter_upwards [(A.isCompact_part k).isClosed.isOpen_compl.mem_nhds
        fun h => disjoint_left.1 (A.disjoint hk) h hx] with y hy _
      exact hy

variable [IsManifold (𝓡 3) ∞ N]

/-- Near a point of a part the discs are this part and the closure of the piece. -/
theorem eventually_mem_discSet {j : Fin n} {x : N} (hx : x ∈ part j) :
    ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc →
      y ∈ closure (F.openPiece φ z) ∨ y ∈ part j := by
  have hD : connectedComponentIn (discSet P F.core F.disc) z ∈ F.discs :=
    mem_image_of_mem _ (connectedComponentIn_nonempty_iff.1 ⟨x, A.part_subset j hx⟩)
  filter_upwards [F.eventually_mem_of_mem_discs hD (A.part_subset j hx),
    A.eventually_notMem_part hx] with y hy hne hyS
  rcases A.disc_eq.le (hy hyS) with h | h
  · exact .inl h
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact .inr (by_contra fun hn => hne k (fun e => hn (e ▸ hk)) hk)

/-- Near a point of a part off the closure of the piece the discs are this part. -/
theorem eventually_mem_part {j : Fin n} {x : N} (hx : x ∈ part j) (hxK : x ∉ arc j) :
    ∀ᶠ y in 𝓝 x, y ∈ discSet P F.core F.disc ↔ y ∈ part j := by
  filter_upwards [A.eventually_mem_discSet hx, isClosed_closure.isOpen_compl.mem_nhds
    fun hK => hxK (A.part_inter j ▸ ⟨hx, hK⟩)] with y hy hyK
  exact ⟨fun h => (hy h).resolve_left hyK, fun h => A.part_subset_discSet j h⟩

end Frame.HasOuterParts

namespace Frame.IsPocket

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {F : Frame O P} {z : N} {s σ : ℝ} {R : Set N} {n : ℕ} {arc part : Fin n → Set N}
  (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
  (hd : Disjoint R (discSet P F.core F.disc)) (A : F.HasOuterParts φ z arc part)
include h hφ A

omit [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N] in
/-- The arcs lie in patches. -/
theorem arc_subset_patches (j : Fin n) : arc j ⊆ closure R ∩ φ ⁻¹' {1} :=
  fun _ hx => ⟨h.closure_piece_subset hφ (A.arc_subset_closure j hx), A.eq_one_of_mem_arc hx⟩

omit [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N] in
/-- An arc that meets a patch lies in it. -/
theorem arc_subset_patch {j : Fin n} {x y : N} (hyj : y ∈ arc j)
    (hy : y ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x) :
    arc j ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x := fun v hv => by
  rw [connectedComponentIn_eq hy]
  exact (A.isConnected_arc j).isPreconnected.subset_connectedComponentIn hyj
    (h.arc_subset_patches hφ A j) hv

omit [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N] in
/-- The arcs at a patch are those that meet it. -/
theorem exists_arc_of_mem_patch {x y : N}
    (hy : y ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x)
    (hyK : y ∈ closure (F.openPiece φ z)) :
    ∃ j, y ∈ arc j ∧ arc j ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x := by
  obtain ⟨j, hj⟩ := mem_iUnion.1
    (A.iUnion_arc.le ⟨hyK, (connectedComponentIn_subset _ _ hy).2⟩)
  exact ⟨j, hj, h.arc_subset_patch hφ A hj hy⟩

include hpos hd

/-- A part meets the patches in its arc alone. -/
theorem part_inter_patches (j : Fin n) : part j ∩ (closure R ∩ φ ⁻¹' {1}) ⊆ arc j :=
  fun _ hx => A.part_inter j ▸
    ⟨hx.1, h.mem_closure_piece_of_mem_discSet hφ hpos hd hx.2.1 (A.part_subset_discSet j hx.1)⟩

/-- Near a point of a patch off the piece its group is the level. -/
theorem eventually_mem_group_patch {x y : N}
    (hy : y ∈ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x)
    (hyK : y ∉ closure (F.openPiece φ z)) :
    ∀ᶠ v in 𝓝 y, v ∈ patchGroup φ R arc part x ↔ (φ v).im = 0 ∧ 0 ≤ P.height v := by
  have hparts : ∀ᶠ v in 𝓝 y, ∀ j, v ∉ part j := eventually_all.2 fun j =>
    (A.isCompact_part j).isClosed.isOpen_compl.mem_nhds fun hj =>
      hyK (A.arc_subset_closure j (h.part_inter_patches hφ hpos hd A j
        ⟨hj, connectedComponentIn_subset _ _ hy⟩))
  filter_upwards [h.eventually_mem_patches hφ hpos (connectedComponentIn_subset _ _ hy) hyK,
    h.eventually_mem_patch hφ hpos hy, hparts] with v hv hvC hvp
  refine ⟨?_, fun hl => .inl (hvC (hv.2 hl))⟩
  rintro (hvG | hvG)
  · exact hv.1 (connectedComponentIn_subset _ _ hvG)
  · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hvG
    exact absurd hj (hvp j)

/-- Near a point of a part off its arc a group with this part is the discs. -/
theorem eventually_mem_group_part {x y : N} {j : Fin n}
    (hjC : arc j ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x) (hy : y ∈ part j)
    (hya : y ∉ arc j) :
    ∀ᶠ v in 𝓝 y, v ∈ patchGroup φ R arc part x ↔ v ∈ discSet P F.core F.disc := by
  filter_upwards [A.eventually_mem_part hy hya, A.eventually_notMem_part hy,
    (h.isCompact_patches hφ).isClosed.isOpen_compl.mem_nhds fun hG =>
      hya (h.part_inter_patches hφ hpos hd A j ⟨hy, hG⟩)] with v hv hne hvG
  refine ⟨?_, fun hl => .inr (mem_biUnion hjC (hv.1 hl))⟩
  rintro (hvC | hvC)
  · exact absurd (connectedComponentIn_subset _ _ hvC) hvG
  · obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hvC
    exact A.part_subset_discSet k hk

/-- Near a point of an arc its group is the halves of the level and of the disc off the pocket. -/
theorem eventually_mem_group_arc {x y : N} {j : Fin n}
    (hjC : arc j ⊆ connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x) (hy : y ∈ arc j) :
    ∀ᶠ v in 𝓝 y, v ∈ patchGroup φ R arc part x ↔
      ((φ v).im = 0 ∧ 0 ≤ P.height v ∧ 0 ≤ s * (F.disc v).im) ∨
        (v ∈ discSet P F.core F.disc ∧ 0 ≤ σ * (φ v).im) := by
  have hyK := A.arc_subset_closure j hy
  have hy1 := A.eq_one_of_mem_arc hy
  filter_upwards [h.eventually_mem_patches_arc hφ hpos hyK hy1,
    h.eventually_mem_closure_arc hφ hpos hyK hy1, h.eventually_mem_patch hφ hpos (hjC hy),
    A.eventually_mem_discSet (A.arc_subset_part j hy),
    A.eventually_notMem_part (A.arc_subset_part j hy),
    continuousAt_const.eventually_lt
      (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt
      (show (0 : ℝ) < (φ y).re by simp [hy1])] with v hvG hvR hvC hvS hne hre
  constructor
  · rintro (hC | hC)
    · exact .inl (hvG.1 (connectedComponentIn_subset _ _ hC))
    · obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hC
      obtain rfl : k = j := by_contra fun hn => hne k hn hk
      have hkS := A.part_subset_discSet k hk
      refine .inr ⟨hkS, not_lt.1 fun hlt => ?_⟩
      have hvK : v ∈ arc k := A.part_inter k ▸ ⟨hk, h.mem_closure_piece_of_mem_discSet hφ hpos hd
        (hvR.2 ⟨hkS.1.1, hlt.le, by simp [show F.disc v = 1 from hkS.2]⟩) hkS⟩
      simp [A.eq_one_of_mem_arc hvK] at hlt
  · rintro (hl | ⟨hS, hle⟩)
    · exact .inl (hvC (hvG.2 hl))
    · rcases hvS hS with hK | hp
      · have hR := hvR.1 (h.closure_piece_subset hφ hK)
        have hσ : σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
        exact .inl (hvC (hvG.2 ⟨(mul_eq_zero.1 (le_antisymm hR.2.1 hle)).resolve_left hσ,
          hR.1, hR.2.2⟩))
      · exact .inr (mem_biUnion hjC hp)

/-- A group is a disc whose rim is where it meets the edge and the cores. -/
theorem exists_groupDisc (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) {x : N}
    (hx : x ∈ closure R ∩ φ ⁻¹' {1}) :
    ∃ f : ℂ → N, IsDiscMap f ∧ f '' closedBall 0 1 = patchGroup φ R arc part x ∧
      f '' sphere 0 1 = patchGroup φ R arc part x ∩ (P.edge ∪ ⋃ i, {y | F.core i y = 0}) := by
  obtain ⟨g, hg, hgi, hgr⟩ := h.exists_patch hφ hpos hm hinc hx
  set C := connectedComponentIn (closure R ∩ φ ⁻¹' {1}) x
  set J := {j | arc j ⊆ C}
  choose q hq hqi hqu hql using fun j : J => A.exists_discMap j
  obtain ⟨f, hf, hfi, hfr⟩ := hg.exists_union_star hq
    (fun j => by
      rw [hqu, hgr]
      exact fun y hy => ⟨j.2 hy, .inr (A.arc_subset_closure _ hy)⟩)
    (fun j => by
      rw [hgi, hqi, hqu]
      exact fun y hy => h.part_inter_patches hφ hpos hd A j
        ⟨hy.2, connectedComponentIn_subset _ _ hy.1⟩)
    (fun i j hij => by
      simp only [hqi]
      exact A.disjoint (Subtype.coe_injective.ne hij))
  have hgroup : patchGroup φ R arc part x = C ∪ ⋃ j : J, part j := by
    rw [patchGroup, biUnion_eq_iUnion]
  simp only [hgi, hqi] at hfi
  simp only [hgr, hqu, hql] at hfr
  refine ⟨f, hf, hfi.trans hgroup.symm, hfr.trans ?_⟩
  rw [hgroup]
  ext y
  constructor
  · rintro (⟨⟨hyC, hyE | hyK⟩, hya⟩ | hy)
    · exact ⟨.inl hyC, .inl hyE⟩
    · obtain ⟨j, hj, hjC⟩ := h.exists_arc_of_mem_patch hφ A hyC hyK
      exact absurd (mem_iUnion_of_mem (⟨j, hjC⟩ : J) hj) hya
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      exact ⟨.inr (mem_iUnion_of_mem j hj.1), hj.2⟩
  · rintro ⟨hy, hyb⟩
    by_cases hyp : y ∈ ⋃ j : J, part j
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hyp
      exact .inr (mem_iUnion_of_mem j ⟨hj, hyb⟩)
    have hyC := hy.resolve_right hyp
    refine .inl ⟨⟨hyC, .inl (hyb.resolve_right fun hc => ?_)⟩, fun ha => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hc
      exact (h.core_neg_of_mem_closure hφ hpos (connectedComponentIn_subset _ _ hyC).1 i).ne hi
    · obtain ⟨j, hj⟩ := mem_iUnion.1 ha
      exact hyp (mem_iUnion_of_mem j (A.arc_subset_part _ hj))

/-- A group off the cores that meets the sutures crosses them at least twice. -/
theorem two_le_ncard_group (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a)) {x : N}
    (hx : x ∈ closure R ∩ φ ⁻¹' {1})
    (hcore : ∀ i, Disjoint (patchGroup φ R arc part x) {y | F.core i y = 0})
    (hs : (patchGroup φ R arc part x ∩ P.sutures).Nonempty) :
    2 ≤ (patchGroup φ R arc part x ∩ P.sutures).ncard := by
  obtain ⟨f, hf, hfi, hfr⟩ := h.exists_groupDisc hφ hpos hd A hm hinc hx
  set T := patchGroup φ R arc part x
  obtain ⟨p, hpT, hp0, hps⟩ := hs
  have hσne : σ ≠ 0 := by rcases h.sutureSign_eq with rfl | rfl <;> norm_num
  have hpR : p ∉ closure R := fun hp => by
    simpa [hps] using h.sign_pos_of_mem_closure hφ hpos hp hp0
  have hTd : ∀ y ∈ T, y ∉ closure R → y ∈ discSet P F.core F.disc := by
    rintro y (hy | hy) hyR
    · exact absurd (connectedComponentIn_subset _ _ hy).1 hyR
    · obtain ⟨j, hj⟩ := mem_iUnion₂.1 hy
      exact A.part_subset_discSet j hj.2
  have hpS := hTd p hpT hpR
  obtain ⟨j, hjC, hpj⟩ := mem_iUnion₂.1
    (hpT.resolve_left fun hp => hpR (connectedComponentIn_subset _ _ hp).1)
  have hnear : ∀ᶠ y in 𝓝 p, y ∈ discSet P F.core F.disc → y ∈ T :=
    (A.eventually_mem_part hpj fun ha => hpR (h.closure_piece_subset hφ
      (A.arc_subset_closure j ha))).mono fun y hy hyS => .inr (mem_biUnion hjC (hy.1 hyS))
  have hfinite : (T ∩ P.sutures).Finite :=
    F.finite_discSet_inter_sutures.subset fun y hy => ⟨hTd y hy.1 fun hyR => by
      simpa [hy.2.2] using h.sign_pos_of_mem_closure hφ hpos hyR hy.2.1, hy.2⟩
  by_contra! hlt
  have honly : ∀ y ∈ T, y ∈ P.sutures → y = p := fun y hy hys =>
    (ncard_le_one hfinite).1 (Nat.le_of_lt_succ hlt) y ⟨hy, hys⟩ p ⟨hpT, hp0, hps⟩
  have hrim : ∀ y ∈ f '' sphere 0 1, y ∈ T ∧ P.height y = 0 := fun y hy => by
    obtain ⟨hyT, hye⟩ := hfr.le hy
    refine ⟨hyT, hye.resolve_right fun hc => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hc
    exact disjoint_left.1 (hcore i) hyT hi
  obtain ⟨w, hw, hwp⟩ := hfr.ge ⟨hpT, .inl hp0⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (Circle.exp t : ℂ) = w := by
    obtain ⟨t, ht⟩ := Circle.surjOn_exp_neg_pi_pi
      (mem_univ (⟨w, by simpa [Submonoid.unitSphere, mem_sphere_zero_iff_norm] using hw⟩ : Circle))
    exact ⟨t, congrArg Subtype.val ht.2⟩
  set Q := (fun u : ℝ => f (Circle.exp u)) '' Ioo t (t + 2 * Real.pi)
  have hmemS : ∀ u : ℝ, (Circle.exp u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  have hQ : IsPreconnected Q := isPreconnected_Ioo.image _
    (hf.continuousOn.comp_continuous (continuous_subtype_val.comp Circle.exp.continuous)
      fun u => sphere_subset_closedBall (hmemS u)).continuousOn
  have hmemQ : ∀ y ∈ f '' sphere 0 1, y ≠ p → y ∈ Q := by
    rintro _ ⟨v, hv, rfl⟩ hne
    obtain ⟨u, hu, huv⟩ :=
      Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos (Complex.arg v) t
    have hve : (Circle.exp u : ℂ) = v := by
      rw [← huv, Circle.coe_exp]
      simpa [mem_sphere_zero_iff_norm.1 hv] using Complex.norm_mul_exp_arg_mul_I v
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun e => hne ?_, hu.2⟩, congrArg f hve⟩
    rw [← hwp, ← ht, ← hve, e]
  have hQne : ∀ y ∈ Q, P.sign y ≠ 0 := by
    rintro _ ⟨u, hu, rfl⟩ h0
    obtain ⟨hyT, hy0⟩ := hrim _ (mem_image_of_mem f (hmemS u))
    have heq := honly _ hyT ⟨hy0, h0⟩
    rw [← hwp, ← ht] at heq
    have := Circle.exp_eq_exp.1 (Subtype.ext (hf.injOn (sphere_subset_closedBall (hmemS u))
      (sphere_subset_closedBall (hmemS t)) heq))
    obtain ⟨m, hm⟩ := this
    rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 hm0
      nlinarith [hu.1, Real.two_pi_pos]
    · simp [hm0] at hm; linarith [hu.1]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith [hu.2, Real.two_pi_pos]
  -- the disc crosses the sutures at the point
  have hd' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  obtain ⟨W, hW, hpW, hWU, -, -, hbox⟩ := exists_submersion_box
    (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hd'))
    (F.transverse_sutures p hpS hp0 hps) (inter_mem hnear (F.eventually_mem_discSet_iff hpS))
  have hside : ∀ c : ℝ, c ≠ 0 → ∃ y ∈ Q, 0 < c * P.sign y := fun c hc => by
    obtain ⟨v, hvW, hv0, hvs, hvd⟩ := closure_nonempty_iff.1 ⟨p,
      (hbox ({0} ×ˢ {a : ℝ | 0 < c * a} ×ˢ ({0} : Set ℝ)) ((convex_singleton _).prod
        (((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ c)).prod
          (convex_singleton _)))).2 p hpW (by
        rw [closure_prod_eq, closure_prod_eq]
        refine ⟨subset_closure hp0, ?_, subset_closure (by simp [show F.disc p = 1 from hpS.2])⟩
        refine mem_closure_of_tendsto (f := fun u => u * c) (b := 𝓝[>] (0 : ℝ))
          (((continuous_id.mul continuous_const).tendsto' 0 (P.sign p)
            (by simp [hps])).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        show 0 < c * (u * c)
        nlinarith [mul_pos hu (mul_self_pos.2 hc)])⟩
    have hvS : v ∈ discSet P F.core F.disc := (hWU hvW).2.2
      ⟨hv0.ge, fun i hi => absurd hi (F.core_neg_of_mem_sutures ⟨hp0, hps⟩ i).ne, hvd⟩
    refine ⟨v, hmemQ v (hfr.ge ⟨(hWU hvW).1 hvS, .inl hv0⟩) fun e => ?_, hvs⟩
    simp [e, hps] at hvs
  obtain ⟨y₁, hy₁, h₁⟩ := hside 1 one_ne_zero
  obtain ⟨y₂, hy₂, h₂⟩ := hside (-1) (by norm_num)
  obtain ⟨y, hy, hy0⟩ := hQ.intermediate_value hy₂ hy₁ P.continuous_sign.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact hQne y hy hy0

end Frame.IsPocket

end Canon.Sutured

end
