import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.Glue
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Surgery on slice circles forgets knotting

In a slice model the surgery on some tubes in an open set of space is read in space again, away
from a core region, by a map which is the identity off a compact set and misses only points of a
smaller open set `N`. So two embeddings of the open set which agree on `N` have one surgery along
the tubes, by gluings which agree near the core region.

## Main definitions

* `Canon.SliceModel`

## Main results

* `Canon.SliceModel.exists_common_surgery`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Tubes in the open set `U` of space and a reading in space of their surgery off the core
`core`: `move` on the complement of the cores and `cap` on the halves of the new tubes where the
cosine of the angle is positive. It is the identity off the compact set `supp` and misses only
points of `N`. -/
structure SliceModel (U N : Set E3) where
  numTubes : ℕ
  tube : Fin numTubes → ℝ × ℂ → E3
  core : Set E3
  supp : Set E3
  move : E3 → E3
  cap : Fin numTubes → ℝ × ℂ → E3
  isTubeSystem : IsTubeSystem tube
  tube_mem : ∀ i p, tube i p ∈ supp
  isCompact_supp : IsCompact supp
  supp_subset : supp ⊆ U
  isCompact_core : IsCompact core
  core_subset : core ⊆ N ∪ interior supp
  move_eq : ∀ v ∉ supp, move v = v
  move_mem : ∀ v ∈ supp, v ∉ core → v ∉ tubeCores tube → move v ∈ supp
  move_local : ∀ v ∉ core, v ∉ tubeCores tube → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ move v ∧
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) move v
  injOn_move : InjOn move (core ∪ tubeCores tube)ᶜ
  tube_mem_core_iff : ∀ i t u, ∀ r : ℝ, 0 < r →
    (tube i (u, r * unitPoint t) ∈ core ↔ Real.cos (2 * Real.pi * t) ≤ 0)
  move_tube : ∀ i t u, ∀ r : ℝ, 0 < r → 0 < Real.cos (2 * Real.pi * t) →
    move (tube i (u, r * unitPoint t)) = cap i (t, r * unitPoint u)
  cap_periodic : ∀ i t z, cap i (t + 1, z) = cap i (t, z)
  cap_local : ∀ i p, 0 < Real.cos (2 * Real.pi * p.1) →
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (cap i) p
  cap_mem : ∀ i p, 0 < Real.cos (2 * Real.pi * p.1) → cap i p ∈ supp
  cap_eq_imp : ∀ i j s t, 0 < Real.cos (2 * Real.pi * s) → 0 < Real.cos (2 * Real.pi * t) →
    cap i (s, 0) = cap j (t, 0) → i = j ∧ ∃ k : ℤ, t = s + k
  move_ne_cap : ∀ v ∉ core, v ∉ tubeCores tube → ∀ i t, 0 < Real.cos (2 * Real.pi * t) →
    move v ≠ cap i (t, 0)
  cover : ∀ w ∈ supp, w ∈ N ∨ (∃ v, v ∉ core ∧ v ∉ tubeCores tube ∧ move v = w) ∨
    ∃ i t, 0 < Real.cos (2 * Real.pi * t) ∧ cap i (t, 0) = w

namespace SliceModel

variable {U N : Set E3} (A : SliceModel U N)

/-- The points of space that the reading misses. -/
def rest : Set E3 :=
  (A.supp \ ((A.move '' (A.core ∪ tubeCores A.tube)ᶜ) ∪
    ⋃ i, (fun t => A.cap i (t, 0)) '' {t | 0 < Real.cos (2 * Real.pi * t)})) ∪
      A.core \ A.supp

theorem rest_subset : A.rest ⊆ N := by
  rintro w (⟨hw, hn⟩ | ⟨hw, hn⟩)
  · simp only [mem_union, mem_image, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_or] at hn
    refine (A.cover w hw).resolve_right fun h => ?_
    rcases h with ⟨v, hv, hv', hvw⟩ | ⟨i, t, ht, htw⟩
    · exact hn.1 ⟨v, ⟨hv, hv'⟩, hvw⟩
    · exact hn.2 ⟨i, t, ht, htw⟩
  · exact (A.core_subset hw).resolve_right fun h => hn (interior_subset h)

variable {C C' : ClosedOrientedManifold 3}

/-- The reading in the manifold of the surgery along the embedded tubes. -/
theorem exists_reading {C₁ : ClosedOrientedManifold 3} {f : E3 → C.carrier}
    (hU : IsOpen U) (hN : N ⊆ U)
    (hf : ∀ v ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f v ∧
      PreservesOrientationAt (standardOrientation 3) C.orientation f v)
    (hinj : InjOn f U) {σ : Fin A.numTubes → ℝ × ℂ → C₁.carrier} {ψ : C.carrier → C₁.carrier}
    (g : IsSurgeryExchange C.orientation C₁.orientation (fun i => f ∘ A.tube i) σ ψ) :
    ∃ (O : Set C₁.carrier) (K : C₁.carrier → C.carrier),
      IsOpen O ∧ InjOn K O ∧
      (∀ q ∈ O, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ K q ∧
        PreservesOrientationAt C₁.orientation C.orientation K q) ∧
      (∀ p, p ∈ K '' O ↔ p ∉ f '' A.rest) ∧
      (∀ v ∈ U, v ∉ tubeCores A.tube →
        (ψ (f v) ∈ O ↔ v ∉ A.core) ∧ (v ∉ A.core → K (ψ (f v)) = f (A.move v))) ∧
      (∀ i p, (σ i p ∈ O ↔ 0 < Real.cos (2 * Real.pi * p.1)) ∧
        (0 < Real.cos (2 * Real.pi * p.1) → K (σ i p) = f (A.cap i p))) ∧
      ∀ q ∉ O, (∃ v ∈ A.core, v ∉ tubeCores A.tube ∧ ψ (f v) = q) ∨
        ∃ i t, ¬ 0 < Real.cos (2 * Real.pi * t) ∧ σ i (t, 0) = q := by
  classical
  have hcoreU : A.core ⊆ U :=
    A.core_subset.trans (union_subset hN (interior_subset.trans A.supp_subset))
  have hcU : tubeCores A.tube ⊆ U := fun v hv => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
    exact A.supp_subset (A.tube_mem i _)
  have hτ : tubeCores (fun i => f ∘ A.tube i) = f '' tubeCores A.tube := tubeCores_comp f _
  have hoff : ∀ v ∈ U, (f v ∉ tubeCores (fun i => f ∘ A.tube i) ↔ v ∉ tubeCores A.tube) :=
    fun v hv => by rw [hτ, hinj.mem_image_iff hcU hv]
  have : Nonempty C.carrier := ⟨f 0⟩
  -- the reading before surgery
  let κ : C.carrier → C.carrier := fun p =>
    if p ∈ f '' A.supp then f (A.move (invFunOn f U p)) else p
  have hκf : ∀ v ∈ U, κ (f v) = f (A.move v) := fun v hv => by
    by_cases hs : f v ∈ f '' A.supp
    · simp only [κ, if_pos hs, hinj.leftInvOn_invFunOn hv]
    · simp only [κ, if_neg hs, A.move_eq v fun h => hs (mem_image_of_mem f h)]
  have hfL : IsClosed (f '' A.supp) := (A.isCompact_supp.image_of_continuousOn fun v hv =>
    (hf v (A.supp_subset hv)).1.contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hκout : ∀ p ∉ f '' A.supp, κ =ᶠ[𝓝 p] id := fun p hp => by
    filter_upwards [hfL.isOpen_compl.mem_nhds hp] with z hz using if_neg hz
  set W : Set C.carrier := (f '' (A.core ∪ tubeCores A.tube))ᶜ
  have hκd : ∀ p ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ κ p ∧
      PreservesOrientationAt C.orientation C.orientation κ p := fun p hp => by
    by_cases hs : p ∈ f '' A.supp
    · obtain ⟨v, hv, rfl⟩ := hs
      have hvU := A.supp_subset hv
      have hvX : v ∉ A.core ∪ tubeCores A.tube := fun h => hp (mem_image_of_mem f h)
      rw [mem_union, not_or] at hvX
      obtain ⟨hm, hmo⟩ := A.move_local v hvX.1 hvX.2
      have hmU : A.move v ∈ U := A.supp_subset (A.move_mem v hv hvX.1 hvX.2)
      have he : κ ∘ f =ᶠ[𝓝 v] f ∘ A.move := by
        filter_upwards [hU.mem_nhds hvU] with z hz using hκf z hz
      have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ κ (f v) :=
        (hf v hvU).1.of_comp_right ((hm.comp _ _ (hf _ hmU).1).congr_of_eventuallyEq he)
      exact ⟨hd, (hf v hvU).2.of_comp_right
        (((hf _ hmU).2.comp hmo ((hf _ hmU).1.mdifferentiableAt (by simp))
          (hm.mdifferentiableAt (by simp))).congr he)
        (hd.mdifferentiableAt (by simp)) ((hf v hvU).1.mdifferentiableAt (by simp))⟩
    · exact ⟨((Diffeomorph.refl (𝓡 3) C.carrier ∞).isLocalDiffeomorph p).congr_of_eventuallyEq
        (hκout p hs), (preservesOrientationAt_id p).congr (hκout p hs)⟩
  have hκW : ∀ p ∈ W, (p ∈ f '' A.supp ∧ ∃ v ∈ A.supp, v ∉ A.core ∧ v ∉ tubeCores A.tube ∧
      f v = p ∧ κ p = f (A.move v) ∧ A.move v ∈ A.supp) ∨ (p ∉ f '' A.supp ∧ κ p = p) :=
    fun p hp => by
      by_cases hs : p ∈ f '' A.supp
      · obtain ⟨v, hv, rfl⟩ := hs
        have hvX : v ∉ A.core ∪ tubeCores A.tube := fun h => hp (mem_image_of_mem f h)
        rw [mem_union, not_or] at hvX
        exact .inl ⟨mem_image_of_mem f hv, v, hv, hvX.1, hvX.2, rfl, hκf v (A.supp_subset hv),
          A.move_mem v hv hvX.1 hvX.2⟩
      · exact .inr ⟨hs, if_neg hs⟩
  obtain ⟨K, hKψ, hKσ⟩ := g.exists_map κ (fun i => f ∘ A.cap i)
    (P := fun t => 0 < Real.cos (2 * Real.pi * t))
    (fun i t z => congrArg f (A.cap_periodic i t z)) fun i t u r hr ht => by
      rw [comp_apply, hκf _ (A.supp_subset (A.tube_mem i _)), A.move_tube i t u r hr ht]
      rfl
  have hP : IsOpen {t : ℝ | 0 < Real.cos (2 * Real.pi * t)} :=
    isOpen_lt continuous_const (by fun_prop)
  set O : Set C₁.carrier := ψ '' W ∪
    ⋃ i, σ i '' {p | 0 < Real.cos (2 * Real.pi * p.1)} with hO
  have hWc : W ⊆ (tubeCores fun i => f ∘ A.tube i)ᶜ := by
    rw [hτ]
    exact compl_subset_compl.2 (image_mono subset_union_right)
  have hWo : IsOpen W := by
    exact ((A.isCompact_core.union A.isTubeSystem.isCompact_tubeCores).image_of_continuousOn
      fun v hv => (hf v (union_subset hcoreU hcU hv)).1.contMDiffAt.continuousAt.continuousWithinAt
      ).isClosed.isOpen_compl
  have hOo : IsOpen O := by
    refine (isOpen_iff_mem_nhds.2 ?_).union (isOpen_iUnion fun i =>
      (g.target_tubes.isLocalDiffeomorph i).isLocalHomeomorph.isOpenMap _
        (hP.preimage continuous_fst))
    rintro _ ⟨p, hp, rfl⟩
    have hi := g.isLocalDiffeomorphAt_invFunOn (g.notMem_tubeCores (hWc hp))
    have hc := g.target_tubes.isOpen_compl_tubeCores.mem_nhds (g.notMem_tubeCores (hWc hp))
    filter_upwards [hi.contMDiffAt.continuousAt.preimage_mem_nhds
      (hWo.mem_nhds ((g.injOn.leftInvOn_invFunOn (hWc hp)).symm ▸ hp)), hc] with z hz hz'
    exact ⟨_, hz, (g.invFunOn_spec hz').2⟩
  have hmem : ∀ v ∈ U, v ∉ tubeCores A.tube → (f v ∈ W ↔ v ∉ A.core) := fun v hv hv' => by
    rw [mem_compl_iff, hinj.mem_image_iff (union_subset hcoreU hcU) hv, mem_union]
    tauto
  have hσO : ∀ (i : Fin A.numTubes) (p : ℝ × ℂ),
      σ i p ∈ O ↔ 0 < Real.cos (2 * Real.pi * p.1) := by
    rintro i ⟨t, z⟩
    refine ⟨fun h => ?_, fun h => .inr (mem_iUnion.2 ⟨i, _, h, rfl⟩)⟩
    rcases h with ⟨p, hp, hpe⟩ | h
    · rcases eq_or_ne z 0 with rfl | hz
      · exact absurd (show ψ p ∈ tubeCores σ from mem_iUnion.2 ⟨i, t, hpe.symm⟩)
          (g.notMem_tubeCores (hWc hp))
      · obtain ⟨r, u, hr, rfl⟩ := exists_eq_mul_unitPoint hz
        rw [g.exchange i t u r hr] at hpe
        have hn : f (A.tube i (u, r * unitPoint t)) ∉ tubeCores fun i => f ∘ A.tube i := fun hm =>
          mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
            (g.source_tubes.mem_tubeCores_iff.1 hm)
        rw [g.injOn (hWc hp) hn hpe] at hp
        exact not_le.1 fun hle => hp
          (mem_image_of_mem f (.inl ((A.tube_mem_core_iff i t u r hr).2 hle)))
    · obtain ⟨j, ⟨s, w⟩, hs, hse⟩ := mem_iUnion.1 h
      obtain ⟨-, -, k, hk⟩ := g.target_tubes.eq_imp _ _ _ _ hse
      simp only [mem_ofPred_eq] at hs hk ⊢
      rwa [hk, show 2 * Real.pi * (s + k) = 2 * Real.pi * s + k * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi]
  have hKW : ∀ p ∈ W, K (ψ p) = κ p := fun p hp => hKψ p (hWc hp)
  have hOcases : ∀ q ∈ O, (∃ p ∈ W, ψ p = q) ∨
      ∃ i t, 0 < Real.cos (2 * Real.pi * t) ∧ σ i (t, 0) = q := by
    rintro q (h | h)
    · exact .inl h
    · obtain ⟨i, ⟨t, z⟩, ht, rfl⟩ := mem_iUnion.1 h
      rcases eq_or_ne z 0 with rfl | hz
      · exact .inr ⟨i, t, ht, rfl⟩
      · obtain ⟨r, u, hr, rfl⟩ := exists_eq_mul_unitPoint hz
        refine .inl ⟨f (A.tube i (u, r * unitPoint t)), (hmem _ (A.supp_subset (A.tube_mem i _))
          fun hm => mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
            (A.isTubeSystem.mem_tubeCores_iff.1 hm)).2
          fun hm => not_le.2 ht ((A.tube_mem_core_iff i t u r hr).1 hm), ?_⟩
        exact (g.exchange i t u r hr).symm
  have hcapU : ∀ i t, 0 < Real.cos (2 * Real.pi * t) → A.cap i (t, 0) ∈ U := fun i t ht =>
    A.supp_subset (A.cap_mem i (t, 0) ht)
  have hne : ∀ p ∈ W, ∀ i t, 0 < Real.cos (2 * Real.pi * t) → κ p ≠ f (A.cap i (t, 0)) := by
    intro p hp i t ht he
    rcases hκW p hp with ⟨-, v, hv, hv1, hv2, -, hκp, hmv⟩ | ⟨hs, hκp⟩
    · rw [hκp] at he
      exact A.move_ne_cap v hv1 hv2 i t ht (hinj (A.supp_subset hmv) (hcapU i t ht) he)
    · exact hs (hκp ▸ he ▸ mem_image_of_mem f (A.cap_mem i (t, 0) ht))
  have hmap := g.isLocalDiffeomorphAt_map (F := K) hP hKψ hKσ
  have hloc : ∀ q ∈ O, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ K q ∧
      ((∃ p ∈ W, ψ p = q) → PreservesOrientationAt C₁.orientation C.orientation K q) := by
    intro q hq
    refine ⟨?_, ?_⟩
    · rcases hOcases q hq with ⟨p, hp, rfl⟩ | ⟨i, t, ht, rfl⟩
      · exact hmap.1 p (hWc hp) (hκd p hp).1
      · exact hmap.2 i _ ht ((A.cap_local i (t, 0) ht).comp _ _ (hf _ (hcapU i t ht)).1)
    · rintro ⟨p, hp, rfl⟩
      refine (g.preservesOrientationAt (hWc hp)).of_comp_right ((hκd p hp).2.congr ?_)
        ((hmap.1 p (hWc hp) (hκd p hp).1).mdifferentiableAt (by simp))
        ((g.isLocalDiffeomorphAt p (hWc hp)).mdifferentiableAt (by simp))
      filter_upwards [hWo.mem_nhds hp] with z hz using hKW z hz
  refine ⟨O, K, hOo, ?_, fun q hq => ⟨(hloc q hq).1, ?_⟩, fun p => ?_, fun v hv hv' => ?_,
    fun i p => ⟨hσO i p, fun h => hKσ i p h⟩, fun q hq => ?_⟩
  · intro q hq q' hq' he
    rcases hOcases q hq with ⟨p, hp, rfl⟩ | ⟨i, t, ht, rfl⟩ <;>
      rcases hOcases q' hq' with ⟨p', hp', rfl⟩ | ⟨j, s, hs, rfl⟩
    · rw [hKW p hp, hKW p' hp'] at he
      rcases hκW p hp with ⟨-, v, hv, hv1, hv2, rfl, hk, hm⟩ | ⟨hn, hk⟩ <;>
        rcases hκW p' hp' with ⟨-, v', hv', hv1', hv2', rfl, hk', hm'⟩ | ⟨hn', hk'⟩ <;>
        rw [hk, hk'] at he
      · rw [A.injOn_move (by simp [hv1, hv2]) (by simp [hv1', hv2'])
          (hinj (A.supp_subset hm) (A.supp_subset hm') he)]
      · exact absurd ⟨_, hm, he⟩ hn'
      · exact absurd ⟨_, hm', he.symm⟩ hn
      · rw [he]
    · rw [hKW p hp, hKσ j (s, 0) hs] at he
      exact absurd he (hne p hp j s hs)
    · rw [hKW p' hp', hKσ i (t, 0) ht] at he
      exact absurd he.symm (hne p' hp' i t ht)
    · rw [hKσ i (t, 0) ht, hKσ j (s, 0) hs] at he
      exact g.target_tubes.congr_apply ((A.cap_eq_imp i j t s ht hs
        (hinj (hcapU i t ht) (hcapU j s hs) he)).imp id fun h => ⟨rfl, h⟩)
  · rcases hOcases q hq with h | ⟨i, t, ht, rfl⟩
    · exact (hloc _ hq).2 h
    refine g.preservesOrientationAt_core (hloc _ hq).1 fun r hr => ?_
    have hmO : σ i (t, (r : ℂ) * unitPoint 0) ∈ O := (hσO i _).2 ht
    refine (hloc _ hmO).2 ((hOcases _ hmO).resolve_right fun ⟨j, s, _, hs⟩ => ?_)
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
      (g.target_tubes.eq_imp _ _ _ _ hs).2.1.symm
  · constructor
    · rintro ⟨q, hq, rfl⟩ ⟨w, hw, hwq⟩
      have hwU : w ∈ U := hN (A.rest_subset hw)
      rcases hOcases q hq with ⟨p, hp, rfl⟩ | ⟨i, t, ht, rfl⟩
      · rw [hKW p hp] at hwq
        rcases hκW p hp with ⟨-, v, hv, hv1, hv2, -, hk, hm⟩ | ⟨hn, hk⟩ <;> rw [hk] at hwq
        · obtain rfl := hinj hwU (A.supp_subset hm) hwq
          rcases hw with ⟨-, hw⟩ | ⟨-, hw⟩
          · exact hw (.inl ⟨v, by simp [hv1, hv2], rfl⟩)
          · exact hw hm
        · rcases hw with ⟨hw, -⟩ | ⟨hw, -⟩
          · exact hn ⟨w, hw, hwq⟩
          · exact hp ⟨w, .inl hw, hwq⟩
      · rw [hKσ i (t, 0) ht] at hwq
        obtain rfl := hinj hwU (hcapU i t ht) hwq
        rcases hw with ⟨-, hw⟩ | ⟨-, hw⟩
        · exact hw (.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
        · exact hw (A.cap_mem i (t, 0) ht)
    · intro hp
      by_cases hs : p ∈ f '' A.supp
      · obtain ⟨w, hw, rfl⟩ := hs
        have hv : w ∈ A.move '' (A.core ∪ tubeCores A.tube)ᶜ ∪
            ⋃ i, (fun t => A.cap i (t, 0)) '' {t | 0 < Real.cos (2 * Real.pi * t)} := by
          by_contra hn
          exact hp (mem_image_of_mem f (.inl ⟨hw, hn⟩))
        rcases hv with ⟨v, hv, rfl⟩ | hv
        · rw [mem_compl_iff, mem_union, not_or] at hv
          have hvs : v ∈ A.supp := not_not.1 fun hn => hn (A.move_eq v hn ▸ hw)
          have hW := (hmem v (A.supp_subset hvs) hv.2).2 hv.1
          exact ⟨ψ (f v), .inl ⟨_, hW, rfl⟩, by rw [hKW _ hW, hκf v (A.supp_subset hvs)]⟩
        · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hv
          exact ⟨σ i (t, 0), (hσO i _).2 ht, hKσ i (t, 0) ht⟩
      · have hW : p ∈ W := by
          rintro ⟨w, hw | hw, rfl⟩
          · exact hp (mem_image_of_mem f (.inr ⟨hw, fun h => hs (mem_image_of_mem f h)⟩))
          · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
            exact hs (mem_image_of_mem f (A.tube_mem i _))
        exact ⟨ψ p, .inl ⟨p, hW, rfl⟩, (hKW p hW).trans (if_neg hs)⟩
  · refine ⟨⟨fun h => ?_, fun h => .inl ⟨_, (hmem v hv hv').2 h, rfl⟩⟩, fun h => by
      rw [hKW _ ((hmem v hv hv').2 h), hκf v hv]⟩
    rcases h with ⟨p, hp, hpe⟩ | h
    · rw [g.injOn (hWc hp) ((hoff v hv).2 hv') hpe] at hp
      exact (hmem v hv hv').1 hp
    · obtain ⟨i, ⟨t, z⟩, ht, hse⟩ := mem_iUnion.1 h
      have hz : z ≠ 0 := fun hz => g.notMem_tubeCores ((hoff v hv).2 hv')
        (mem_iUnion.2 ⟨i, t, by rw [← hse, hz]⟩)
      obtain ⟨r, u, hr, rfl⟩ := exists_eq_mul_unitPoint hz
      rw [g.exchange i t u r hr] at hse
      have hn : f (A.tube i (u, r * unitPoint t)) ∉ tubeCores fun i => f ∘ A.tube i := fun hm =>
        mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
          (g.source_tubes.mem_tubeCores_iff.1 hm)
      rw [← hinj (A.supp_subset (A.tube_mem i _)) hv (g.injOn hn ((hoff v hv).2 hv') hse)]
      exact fun hm => not_le.2 ht ((A.tube_mem_core_iff i t u r hr).1 hm)
  · rcases g.exists_preimage_or_core q with ⟨p, hp, rfl⟩ | ⟨i, t, rfl⟩
    · obtain ⟨w, hw | hw, rfl⟩ : p ∈ f '' (A.core ∪ tubeCores A.tube) := by
        by_contra hn
        exact hq (.inl ⟨p, hn, rfl⟩)
      · exact .inl ⟨w, hw, (hoff w (hcoreU hw)).1 hp, rfl⟩
      · exact absurd (hτ ▸ mem_image_of_mem f hw) hp
    · exact .inr ⟨i, t, fun h => hq ((hσO i _).2 h), rfl⟩

/-- The comparison of the surgeries along two embeddings which agree on `N`. -/
theorem exists_comparison {C₁ C₂ : ClosedOrientedManifold 3} {f f' : E3 → C.carrier}
    (hU : IsOpen U) (hNo : IsOpen N) (hN : N ⊆ U)
    (hf : ∀ v ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f v ∧
      PreservesOrientationAt (standardOrientation 3) C.orientation f v)
    (hinj : InjOn f U)
    (hf' : ∀ v ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f' v ∧
      PreservesOrientationAt (standardOrientation 3) C.orientation f' v)
    (hinj' : InjOn f' U) (hff' : EqOn f f' N)
    {σ : Fin A.numTubes → ℝ × ℂ → C₁.carrier} {ψ : C.carrier → C₁.carrier}
    (g : IsSurgeryExchange C.orientation C₁.orientation (fun i => f ∘ A.tube i) σ ψ)
    {σ' : Fin A.numTubes → ℝ × ℂ → C₂.carrier} {ψ' : C.carrier → C₂.carrier}
    (g' : IsSurgeryExchange C.orientation C₂.orientation (fun i => f' ∘ A.tube i) σ' ψ') :
    ∃ D : C₁.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ C₂.carrier,
      IsOrientationPreserving C₁.orientation C₂.orientation D ∧
      ∀ v ∈ A.core, v ∉ tubeCores A.tube → (D ∘ ψ ∘ f) =ᶠ[𝓝 v] ψ' ∘ f' := by
  classical
  have hfU : ∀ v ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f v := fun v hv => (hf v hv).1
  have hcoreU : A.core ⊆ U :=
    A.core_subset.trans (union_subset hN (interior_subset.trans A.supp_subset))
  have hcU : tubeCores A.tube ⊆ U := fun v hv => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
    exact A.supp_subset (A.tube_mem i _)
  have hoff : ∀ {h : E3 → C.carrier}, InjOn h U → ∀ v ∈ U,
      (h v ∉ tubeCores (fun i => h ∘ A.tube i) ↔ v ∉ tubeCores A.tube) := fun {h} hi v hv => by
    rw [tubeCores_comp, hi.mem_image_iff hcU hv]
  have : Nonempty C.carrier := ⟨f 0⟩
  have : Nonempty C₁.carrier := ⟨ψ (f 0)⟩
  have : Nonempty C₂.carrier := ⟨ψ' (f 0)⟩
  obtain ⟨O, K, hOo, hKi, hKd, hKim, hKv, hKσ, hKout⟩ := A.exists_reading hU hN hf hinj g
  obtain ⟨O', K', hOo', hKi', hKd', hKim', hKv', hKσ', hKout'⟩ :=
    A.exists_reading hU hN hf' hinj' g'
  have hrest : f '' A.rest = f' '' A.rest := (hff'.mono A.rest_subset).image_eq
  have hKeq : K '' O = K' '' O' := by
    ext p
    rw [hKim, hKim', hrest]
  -- the map on the tubes and the embedded open set
  obtain ⟨F, hFψ, hFσ⟩ := g.exists_map (fun p => ψ' (f' (invFunOn f U p))) σ'
    (P := fun _ => True) (fun i => g'.target_tubes.periodic i) fun i t u r hr _ => by
      rw [comp_apply, hinj.leftInvOn_invFunOn (A.supp_subset (A.tube_mem i _))]
      exact (g'.exchange i t u r hr).symm
  have hFv : ∀ v ∈ U, v ∉ tubeCores A.tube → F (ψ (f v)) = ψ' (f' v) := fun v hv hv' => by
    rw [hFψ _ ((hoff hinj v hv).2 hv'), hinj.leftInvOn_invFunOn hv]
  have hFd : ∀ v ∈ U, v ∉ tubeCores A.tube → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (ψ (f v)) ∧
      PreservesOrientationAt C₁.orientation C₂.orientation F (ψ (f v)) := fun v hv hv' => by
    have hx := (hoff hinj v hv).2 hv'
    have hx' := (hoff hinj' v hv).2 hv'
    have h1 := (hfU v hv).comp _ _ (g.isLocalDiffeomorphAt _ hx)
    have h2 := (hf' v hv).1.comp _ _ (g'.isLocalDiffeomorphAt _ hx')
    have he : F ∘ (ψ ∘ f) =ᶠ[𝓝 v] ψ' ∘ f' := by
      filter_upwards [hU.mem_nhds hv, A.isTubeSystem.isOpen_compl_tubeCores.mem_nhds hv']
        with z hz hz' using hFv z hz hz'
    have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F ((ψ ∘ f) v) :=
      h1.of_comp_right (h2.congr_of_eventuallyEq he)
    exact ⟨hd, ((g.preservesOrientationAt hx).comp (hf v hv).2
        ((g.isLocalDiffeomorphAt _ hx).mdifferentiableAt (by simp))
        ((hfU v hv).mdifferentiableAt (by simp))).of_comp_right
      (((g'.preservesOrientationAt hx').comp (hf' v hv).2
        ((g'.isLocalDiffeomorphAt _ hx').mdifferentiableAt (by simp))
        ((hf' v hv).1.mdifferentiableAt (by simp))).congr he)
      (hd.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))⟩
  have hFc : ∀ i t, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (σ i (t, 0)) ∧
      PreservesOrientationAt C₁.orientation C₂.orientation F (σ i (t, 0)) := fun i t => by
    have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (σ i (t, 0)) :=
      (g.isLocalDiffeomorphAt_map (F := F) (P := fun _ => True) isOpen_univ hFψ hFσ).2 i _
        trivial (g'.target_tubes.isLocalDiffeomorph i _)
    refine ⟨hd, g.preservesOrientationAt_core hd fun r hr => ?_⟩
    rw [g.exchange i t 0 r hr]
    exact (hFd _ (A.supp_subset (A.tube_mem i _)) fun hm =>
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
        (A.isTubeSystem.mem_tubeCores_iff.1 hm)).2
  -- the comparison
  let D : C₁.carrier → C₂.carrier := fun q => if q ∈ O then invFunOn K' O' (K q) else F q
  have hDO : ∀ q ∈ O, D q ∈ O' ∧ K' (D q) = K q := fun q hq => by
    simp only [D, if_pos hq]
    have hm : K q ∈ K' '' O' := hKeq ▸ mem_image_of_mem K hq
    exact ⟨invFunOn_mem hm, invFunOn_eq hm⟩
  have hDv : ∀ v ∈ A.core, v ∉ tubeCores A.tube →
      D (ψ (f v)) = ψ' (f' v) ∧ ψ' (f' v) ∉ O' := fun v hv hv' => by
    refine ⟨?_, fun h => ((hKv' v (hcoreU hv) hv').1.1 h) hv⟩
    simp only [D, if_neg fun h => ((hKv v (hcoreU hv) hv').1.1 h) hv]
    exact hFv v (hcoreU hv) hv'
  have hDσ : ∀ i t, ¬ 0 < Real.cos (2 * Real.pi * t) →
      D (σ i (t, 0)) = σ' i (t, 0) ∧ σ' i (t, 0) ∉ O' := fun i t ht => by
    refine ⟨?_, fun h => ht ((hKσ' i _).1.1 h)⟩
    simp only [D, if_neg fun h => ht ((hKσ i (t, 0)).1.1 h)]
    exact hFσ i (t, 0) trivial
  -- near the points that are not read the comparison is the map of the open set
  have hY : IsClosed (invFunOn K O '' (f '' (A.supp \ N))) := by
    refine (IsCompact.image_of_continuousOn ((A.isCompact_supp.diff hNo).image_of_continuousOn
      fun v hv => (hfU v (A.supp_subset hv.1)).contMDiffAt.continuousAt.continuousWithinAt)
      ?_).isClosed
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨q, hq, hqv⟩ : f v ∈ K '' O := (hKim _).2 fun ⟨w, hw, hwv⟩ =>
      hv.2 (hinj (hN (A.rest_subset hw)) (A.supp_subset hv.1) hwv ▸ A.rest_subset hw)
    exact hqv ▸ (isLocalDiffeomorphAt_invFunOn_of_injOn (o := C₁.orientation)
      (o' := C.orientation) hOo (fun z hz => (hKd z hz).1) hKi
      hq).1.contMDiffAt.continuousAt.continuousWithinAt
  have hYO : ∀ q ∈ invFunOn K O '' (f '' (A.supp \ N)), q ∈ O := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact invFunOn_mem ((hKim _).2 fun ⟨w, hw, hwv⟩ =>
      hv.2 (hinj (hN (A.rest_subset hw)) (A.supp_subset hv.1) hwv ▸ A.rest_subset hw))
  have hYK : ∀ q ∈ O, q ∉ invFunOn K O '' (f '' (A.supp \ N)) → ∀ w ∈ A.supp,
      K q = f w → w ∈ N := fun q hq hn w hw he => by
    by_contra hwN
    exact hn ⟨f w, mem_image_of_mem f ⟨hw, hwN⟩, he ▸ hKi.leftInvOn_invFunOn hq⟩
  have hnearv : ∀ v ∈ A.core, v ∉ tubeCores A.tube → D =ᶠ[𝓝 (ψ (f v))] F := fun v hv hv' => by
    have hvU := hcoreU hv
    have hn : ψ (f v) ∉ invFunOn K O '' (f '' (A.supp \ N)) := fun h =>
      ((hKv v hvU hv').1.1 (hYO _ h)) hv
    have hopen : ∀ᶠ q in 𝓝 (ψ (f v)), ∃ w ∈ (N ∪ interior A.supp) \ tubeCores A.tube,
        ψ (f w) = q := by
      have hd := (hfU v hvU).comp _ _ (g.isLocalDiffeomorphAt _ ((hoff hinj v hvU).2 hv'))
      have h1 : ((ψ ∘ f) '' ((N ∪ interior A.supp) \ tubeCores A.tube)) ∈ 𝓝 ((ψ ∘ f) v) := by
        obtain ⟨Φ, hΦ, hΦe⟩ := hd
        have hmap := Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ
        rw [hΦe hΦ]
        refine hmap ▸ ?_
        rw [mem_map]
        filter_upwards [Φ.open_source.mem_nhds hΦ,
          ((hNo.union isOpen_interior).inter A.isTubeSystem.isOpen_compl_tubeCores).mem_nhds
            ⟨A.core_subset hv, hv'⟩] with z hz hz'
        exact ⟨z, hz', hΦe hz⟩
      filter_upwards [h1] with q ⟨w, hw, hwq⟩ using ⟨w, hw, hwq⟩
    filter_upwards [hopen, hY.isOpen_compl.mem_nhds hn] with q ⟨w, ⟨hw, hw'⟩, hwq⟩ hqn
    subst hwq
    by_cases hq : ψ (f w) ∈ O
    · have hwU : w ∈ U := (union_subset hN (interior_subset.trans A.supp_subset)) hw
      have hwc := (hKv w hwU hw').1.1 hq
      have hmN : A.move w ∈ N := by
        by_cases hws : w ∈ A.supp
        · exact hYK _ hq hqn _ (A.move_mem w hws hwc hw') ((hKv w hwU hw').2 hwc)
        · rw [A.move_eq w hws]
          exact hw.resolve_right fun h => hws (interior_subset h)
      refine hKi' (hDO _ hq).1 (hFv w hwU hw' ▸ (hKv' w hwU hw').1.2 hwc) ?_
      rw [(hDO _ hq).2, hFv w hwU hw', (hKv w hwU hw').2 hwc, (hKv' w hwU hw').2 hwc, hff' hmN]
    · simp only [D, if_neg hq]
  have hnearσ : ∀ i t, ¬ 0 < Real.cos (2 * Real.pi * t) → D =ᶠ[𝓝 (σ i (t, 0))] F := by
    intro i t ht
    have hn : σ i (t, 0) ∉ invFunOn K O '' (f '' (A.supp \ N)) := fun h =>
      ht ((hKσ i (t, 0)).1.1 (hYO _ h))
    filter_upwards [(g.target_tubes.isLocalDiffeomorph i).isLocalHomeomorph.isOpenMap.range_mem_nhds
      (t, 0), hY.isOpen_compl.mem_nhds hn] with q ⟨p, hpq⟩ hqn
    subst hpq
    by_cases hq : σ i p ∈ O
    · have hp := (hKσ i p).1.1 hq
      have hmN := hYK _ hq hqn _ (A.cap_mem i p hp) ((hKσ i p).2 hp)
      refine hKi' (hDO _ hq).1 (hFσ i p trivial ▸ (hKσ' i p).1.2 hp) ?_
      rw [(hDO _ hq).2, hFσ i p trivial, (hKσ i p).2 hp, (hKσ' i p).2 hp, hff' hmN]
    · simp only [D, if_neg hq]
  have hD : ∀ q, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D q ∧
      PreservesOrientationAt C₁.orientation C₂.orientation D q := by
    intro q
    by_cases hq : q ∈ O
    · obtain ⟨hm, he⟩ := hDO q hq
      obtain ⟨hl, ho⟩ := isLocalDiffeomorphAt_invFunOn_of_injOn (o := C₂.orientation)
        (o' := C.orientation) hOo' (fun z hz => (hKd' z hz).1) hKi' hm
      rw [he] at hl ho
      have hev : D =ᶠ[𝓝 q] invFunOn K' O' ∘ K := by
        filter_upwards [hOo.mem_nhds hq] with z hz using if_pos hz
      exact ⟨((hKd q hq).1.comp _ _ hl).congr_of_eventuallyEq hev,
        ((ho (hKd' _ hm).2).comp (hKd q hq).2 (hl.mdifferentiableAt (by simp))
          ((hKd q hq).1.mdifferentiableAt (by simp))).congr hev⟩
    · rcases hKout q hq with ⟨v, hv, hv', rfl⟩ | ⟨i, t, ht, rfl⟩
      · exact ⟨(hFd v (hcoreU hv) hv').1.congr_of_eventuallyEq (hnearv v hv hv'),
          (hFd v (hcoreU hv) hv').2.congr (hnearv v hv hv')⟩
      · exact ⟨(hFc i t).1.congr_of_eventuallyEq (hnearσ i t ht),
          (hFc i t).2.congr (hnearσ i t ht)⟩
  have hDout : ∀ q ∉ O, D q ∉ O' := fun q hq => by
    rcases hKout q hq with ⟨v, hv, hv', rfl⟩ | ⟨i, t, ht, rfl⟩
    · exact (hDv v hv hv').1.symm ▸ (hDv v hv hv').2
    · exact (hDσ i t ht).1.symm ▸ (hDσ i t ht).2
  have hDb : Bijective D := by
    refine ⟨fun q q' he => ?_, fun q => ?_⟩
    · by_cases hq : q ∈ O <;> by_cases hq' : q' ∈ O
      · exact hKi hq hq' (by rw [← (hDO q hq).2, he, (hDO q' hq').2])
      · exact absurd (he ▸ (hDO q hq).1) (hDout q' hq')
      · exact absurd (he ▸ (hDO q' hq').1) (hDout q hq)
      rcases hKout q hq with ⟨v, hv, hv', rfl⟩ | ⟨i, t, ht, rfl⟩ <;>
        rcases hKout q' hq' with ⟨w, hw, hw', rfl⟩ | ⟨j, s, hs, rfl⟩
      · rw [(hDv v hv hv').1, (hDv w hw hw').1] at he
        rw [hinj' (hcoreU hv) (hcoreU hw) (g'.injOn ((hoff hinj' v (hcoreU hv)).2 hv')
          ((hoff hinj' w (hcoreU hw)).2 hw') he)]
      · rw [(hDv v hv hv').1, (hDσ j s hs).1] at he
        exact absurd (show ψ' (f' v) ∈ tubeCores σ' from mem_iUnion.2 ⟨j, s, he.symm⟩)
          (g'.notMem_tubeCores ((hoff hinj' v (hcoreU hv)).2 hv'))
      · rw [(hDσ i t ht).1, (hDv w hw hw').1] at he
        exact absurd (show ψ' (f' w) ∈ tubeCores σ' from mem_iUnion.2 ⟨i, t, he⟩)
          (g'.notMem_tubeCores ((hoff hinj' w (hcoreU hw)).2 hw'))
      · rw [(hDσ i t ht).1, (hDσ j s hs).1] at he
        exact g.target_tubes.congr_apply (g'.target_tubes.eq_imp _ _ _ _ he)
    · by_cases hq : q ∈ O'
      · obtain ⟨z, hz, hze⟩ : K' q ∈ K '' O := hKeq.symm ▸ mem_image_of_mem K' hq
        exact ⟨z, hKi' (hDO z hz).1 hq ((hDO z hz).2.trans hze)⟩
      · rcases hKout' q hq with ⟨v, hv, hv', rfl⟩ | ⟨i, t, ht, rfl⟩
        · exact ⟨_, (hDv v hv hv').1⟩
        · exact ⟨_, (hDσ i t ht).1⟩
  refine ⟨IsLocalDiffeomorph.diffeomorphOfBijective (fun q => (hD q).1) hDb,
    fun q => (hD q).2, fun v hv hv' => ?_⟩
  have hvU := hcoreU hv
  have hc : ContinuousAt (ψ ∘ f) v := ((hfU v hvU).comp _ _
    (g.isLocalDiffeomorphAt _ ((hoff hinj v hvU).2 hv'))).contMDiffAt.continuousAt
  filter_upwards [hc.eventually (hnearv v hv hv'), hU.mem_nhds hvU,
    A.isTubeSystem.isOpen_compl_tubeCores.mem_nhds hv'] with z hz hzU hz'
  exact hz.trans (hFv z hzU hz')

/-- Two embeddings which agree on `N` have surgeries along the tubes with one result, by gluings
which agree near the core. -/
theorem exists_common_surgery {f f' : E3 → C.carrier} (hU : IsOpen U) (hNo : IsOpen N)
    (hN : N ⊆ U)
    (hf : ∀ v ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f v ∧
      PreservesOrientationAt (standardOrientation 3) C.orientation f v)
    (hinj : InjOn f U)
    (hf' : ∀ v ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f' v ∧
      PreservesOrientationAt (standardOrientation 3) C.orientation f' v)
    (hinj' : InjOn f' U) (hff' : EqOn f f' N) :
    ∃ (C₁ : ClosedOrientedManifold 3) (σ σ' : Fin A.numTubes → ℝ × ℂ → C₁.carrier)
      (ψ ψ' : C.carrier → C₁.carrier),
      IsSurgeryExchange C.orientation C₁.orientation (fun i => f ∘ A.tube i) σ ψ ∧
      IsSurgeryExchange C.orientation C₁.orientation (fun i => f' ∘ A.tube i) σ' ψ' ∧
      ∀ v ∈ A.core, v ∉ tubeCores A.tube → (ψ ∘ f) =ᶠ[𝓝 v] ψ' ∘ f' := by
  have htU : ∀ i p, A.tube i p ∈ U := fun i p => A.supp_subset (A.tube_mem i p)
  obtain ⟨C₂, σ, ψ, g⟩ :=
    (A.isTubeSystem.comp htU (fun v hv => (hf v hv).1) hinj).exists_isSurgeryExchange C.orientation
  obtain ⟨C₁, σ', ψ', g'⟩ :=
    (A.isTubeSystem.comp htU (fun v hv => (hf' v hv).1) hinj').exists_isSurgeryExchange
      C.orientation
  obtain ⟨D, hD, hDeq⟩ := A.exists_comparison hU hNo hN hf hinj hf' hinj' hff' g g'
  exact ⟨C₁, _, σ', _, ψ', g.comp_diffeomorphism D.bijective D.isLocalDiffeomorph hD, g', hDeq⟩

end SliceModel

end Canon
