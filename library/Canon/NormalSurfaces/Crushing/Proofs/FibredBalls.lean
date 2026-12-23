/-
Balls joined by a bundle of intervals.
-/
import Canon.NormalSurfaces.Crushing.Proofs.FibredReading

/-!
# Balls joined by a bundle of intervals

A space is made of finitely many disjoint balls and of intervals with both ends on their spheres,
one from each point of the spheres; an interval is read from either end, so the other end is a
free involution of the spheres.  If no sphere is kept by it, every component is two balls joined
along their spheres through a product, a 3-sphere.  If some sphere is kept, its component is the
quotient of such a space by a free involution, so the space has no potentials for the group of
order two.

## Main results

* `NormalSurfaces.isSphereUnion_of_fibred`: no sphere kept.
* `NormalSurfaces.not_hasPotentials_of_fibred`: a sphere kept.
-/

open Set Metric Topology Function
open scoped unitInterval

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X] [T2Space X] {κ : Type*} {P : κ → Set X} {S : Set X}
  {Q : S × I → X} {ι : S → S}

/-- **Balls joined by a bundle of intervals whose other ends keep no sphere are spheres.** -/
theorem isSphereUnion_of_fibred [Finite κ] (hP : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3))
    (P k) S)
    (hd : Pairwise fun k l => Disjoint (P k) (P l)) (hS : S ⊆ ⋃ k, P k) (hQ : Continuous Q)
    (h0 : ∀ r, Q (r, 0) = r) (hinv : ∀ r, ι (ι r) = r) (hι : ∀ r s, Q (ι r, s) = Q (r, σ s))
    (hQeq : ∀ p p', Q p = Q p' → p' = p ∨ p' = (ι p.1, σ p.2))
    (hPQ : ∀ k, P k ∩ range Q ⊆ S) (hcover : range Q ∪ ⋃ k, P k = univ)
    (hkept : ∀ k, ∀ r : S, (r : X) ∈ P k → (ι r : X) ∉ P k) : IsSphereUnion X := by
  intro x
  obtain ⟨k, hxk⟩ : ∃ k, x ∈ P k ∨ ∃ r : S, (r : X) ∈ P k ∧ ∃ s, Q (r, s) = x := by
    rcases hcover.symm.subset (mem_univ x) with ⟨⟨r, s⟩, rfl⟩ | h
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hS r.2)
      exact ⟨k, .inr ⟨r, hk, s, rfl⟩⟩
    · exact (mem_iUnion.1 h).imp fun k hk => .inl hk
  obtain ⟨l, hl⟩ := exists_otherSphere hP hd hS (continuous_otherEnd hQ h0 hι) hinv k
  obtain ⟨c, hc, hU, hPk, hQk, -, hlo, hhi, hid, -⟩ :=
    exists_fibredReading hP hd hS hQ h0 hinv hι hQeq hPQ hcover hl
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_rim (hP k)
  have : ConnectedSpace (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1) :=
      isConnected_iff_connectedSpace.1
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : ConnectedSpace ↥(P k ∩ S) := e.symm.surjective.connectedSpace e.symm.continuous
  have hxU : x ∈ range c := by
    rcases hxk with h | ⟨r, hr, s, rfl⟩
    exacts [hPk h, hQk r hr s]
  have hkl : k ≠ l := fun h => by
    obtain ⟨r⟩ := (inferInstance : Nonempty ↥(P k ∩ S))
    subst h
    exact hkept k ⟨r, r.2.2⟩ r.2.1 ((hl _).1 r.2.1)
  rw [show connectedComponent x = range c from Subset.antisymm (hU.connectedComponent_subset hxU)
    ((isPreconnected_range hc).subset_connectedComponent hxU)]
  let Ql : ↥(P k ∩ S) × I → range c := fun p => ⟨c (p.1, -(p.2 : ℝ)), mem_range_self _⟩
  let Qr : ↥(P k ∩ S) × I → range c := fun p => ⟨c (p.1, 2 * (p.2 : ℝ)), mem_range_self _⟩
  have hI : ∀ s : I, -(s : ℝ) ∈ Icc (-1 : ℝ) 2 ∧ 2 * (s : ℝ) ∈ Icc (-1 : ℝ) 2 := fun s =>
    ⟨⟨by linarith [s.2.2], by linarith [s.2.1]⟩, by linarith [s.2.1], by linarith [s.2.2]⟩
  have hinj : ∀ r r' t t', t ∈ Icc (-1 : ℝ) 2 → t' ∈ Icc (-1 : ℝ) 2 → c (r, t) = c (r', t') →
      t' = t ∧ (r' = r ∨ t = -1 ∨ t = 2) := fun r r' t t' ht ht' h =>
    (hid r r' t t' ht ht' h).resolve_right fun h' => hkl h'.1
  have hB := isBallPair_of_cone e Ql
    ((hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).neg)).subtype_mk
        _)
    (fun a b => Subtype.ext ((hlo a a _ (by simp)).trans (hlo b a _ (by simp)).symm)) fun p q h =>
        by
      obtain ⟨h1, h2⟩ := hinj _ _ _ _ (hI p.2).1 (hI q.2).1 (congrArg Subtype.val h)
      have hs : q.2 = p.2 := Subtype.ext (neg_inj.1 h1)
      rcases h2 with h2 | h2 | h2
      · exact .inl (Prod.ext h2.symm hs.symm)
      · exact .inr ⟨Subtype.ext (by simpa using h2), hs ▸ Subtype.ext (by simpa using h2)⟩
      · linarith [p.2.2.1]
  have hB' := isBallPair_of_cone e Qr
    ((hc.comp (continuous_fst.prodMk
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)
    (fun a b => Subtype.ext ((hhi a a _ (by simp)).trans (hhi b a _ (by simp)).symm)) fun p q h =>
        by
      obtain ⟨h1, h2⟩ := hinj _ _ _ _ (hI p.2).2 (hI q.2).2 (congrArg Subtype.val h)
      have hs : q.2 = p.2 := Subtype.ext (by linarith)
      rcases h2 with h2 | h2 | h2
      · exact .inl (Prod.ext h2.symm hs.symm)
      · linarith [p.2.2.1]
      · exact .inr ⟨Subtype.ext (show (p.2 : ℝ) = 1 by linarith),
          hs ▸ Subtype.ext (show (p.2 : ℝ) = 1 by linarith)⟩
  have hR : (range fun a => Qr (a, 0)) = range fun a => Ql (a, 0) := by simp [Ql, Qr]
  refine nonempty_homeomorph_sphere_of_isBallPair hB (hR ▸ hB') ?_ ?_ ?_
  · refine eq_univ_of_forall ?_
    rintro ⟨_, ⟨r, t⟩, rfl⟩
    rcases le_total t 0 with ht | ht
    · rcases le_total t (-1) with h | h
      · exact .inl ⟨(r, 1), Subtype.ext (by simpa [Ql] using (hlo r r t h).symm)⟩
      · exact .inl ⟨(r, ⟨-t, by linarith, by linarith⟩), by simp [Ql]⟩
    · rcases le_total t 2 with h | h
      · exact .inr ⟨(r, ⟨t / 2, by linarith, by linarith⟩),
          Subtype.ext (congrArg (fun t => c (r, t)) (show 2 * (t / 2) = t by ring))⟩
      · exact .inr ⟨(r, 1), Subtype.ext (by simpa [Qr] using (hhi r r t h).symm)⟩
  · rintro _ ⟨⟨p, rfl⟩, q, hq⟩
    obtain ⟨h1, -⟩ := hinj _ _ _ _ (hI q.2).2 (hI p.2).1 (congrArg Subtype.val hq)
    have hp : p.2 = 0 := Subtype.ext (show (p.2 : ℝ) = 0 by linarith [p.2.2.1, q.2.2.1])
    exact ⟨p.1, by rw [← hp]⟩
  · have h1 : ∀ a, Ql (a, 0) ∈ range Qr := fun a => ⟨(a, 0), by simp [Ql, Qr]⟩
    rw [inter_eq_right.2 (range_subset_iff.2 fun a => mem_range_self _),
      inter_eq_right.2 (range_subset_iff.2 h1)]

omit [TopologicalSpace X] [T2Space X] in
/-- At the far times the reading does not depend on the point. -/
private theorem read_ends_eq {Y : Type*} {c : Y × ℝ → X}
    (hlo : ∀ r r' t, t ≤ -1 → c (r, t) = c (r', -1)) (hhi : ∀ r r' t, 2 ≤ t → c (r, t) = c (r', 2))
    (a b : Y) (s : ℝ) (hs : s = -1 ∨ s = 2) :
    (s, c (a, s), c (a, 2 * s - 1), c (a, 2 * s)) =
      (s, c (b, s), c (b, 2 * s - 1), c (b, 2 * s)) := by
  rcases hs with rfl | rfl
  · rw [hlo a b (-1) le_rfl, hlo a b (2 * -1 - 1) (by norm_num),
      hlo a b (2 * -1) (by norm_num), hlo b b (2 * -1 - 1) (by norm_num),
      hlo b b (2 * -1) (by norm_num)]
  · rw [hhi a b 2 le_rfl, hhi a b (2 * 2 - 1) (by norm_num),
      hhi a b (2 * 2) (by norm_num), hhi b b (2 * 2 - 1) (by norm_num),
      hhi b b (2 * 2) (by norm_num)]

/-- **Balls joined by a bundle of intervals whose other ends keep a sphere have no potentials of
order two.** -/
theorem not_hasPotentials_of_fibred [Finite κ]
    (hP : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (P k) S)
    (hd : Pairwise fun k l => Disjoint (P k) (P l)) (hS : S ⊆ ⋃ k, P k) (hQ : Continuous Q)
    (h0 : ∀ r, Q (r, 0) = r) (hinv : ∀ r, ι (ι r) = r) (hι : ∀ r s, Q (ι r, s) = Q (r, σ s))
    (hfree : ∀ r, ι r ≠ r) (hQeq : ∀ p p', Q p = Q p' → p' = p ∨ p' = (ι p.1, σ p.2))
    (hPQ : ∀ k, P k ∩ range Q ⊆ S) (hcover : range Q ∪ ⋃ k, P k = univ) {k : κ} {r₀ : S}
    (hr₀ : (r₀ : X) ∈ P k) (hιr₀ : (ι r₀ : X) ∈ P k) :
    ¬HasPotentials (Multiplicative (ZMod 2)) X := by
  obtain ⟨l, hl⟩ := exists_otherSphere hP hd hS (continuous_otherEnd hQ h0 hι) hinv k
  obtain rfl : l = k := by
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) ((hl r₀).1 hr₀) hιr₀
  obtain ⟨c, hc, hU, -, -, hc0, hlo, hhi, hid, hsym⟩ :=
    exists_fibredReading hP hd hS hQ h0 hinv hι hQeq hPQ hcover hl
  intro hpot
  replace hpot := hpot.of_clopen hU.isOpen.isOpenEmbedding_subtypeVal
    (by rw [Subtype.range_coe]; exact hU.isClosed)
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_rim (hP l)
  have : CompactSpace ↥(P l ∩ S) := e.symm.compactSpace
  have : ConnectedSpace (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1) :=
      isConnected_iff_connectedSpace.1
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : ConnectedSpace ↥(P l ∩ S) := e.symm.surjective.connectedSpace e.symm.continuous
  -- the double covering: the time, the point and the two sides that tell an end from the other
  let m : ↥(P l ∩ S) × ℝ → ℝ × X × X × X := fun p =>
    (p.2, c p, c (p.1, 2 * p.2 - 1), c (p.1, 2 * p.2))
  let E : Set (ℝ × X × X × X) := m '' (univ ×ˢ Icc (-1) 2)
  have hm : Continuous m := continuous_snd.prodMk (hc.prodMk
    ((hc.comp (continuous_fst.prodMk ((continuous_const.mul continuous_snd).sub
      continuous_const))).prodMk
      (hc.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)))))
  have : CompactSpace E :=
    isCompact_iff_compactSpace.1 ((isCompact_univ.prod isCompact_Icc).image hm)
  have : ConnectedSpace E := isConnected_iff_connectedSpace.1
    ((isConnected_univ.prod (isConnected_Icc (by norm_num))).image _ hm.continuousOn)
  have hflip : ∀ r : ↥(P l ∩ S), ∃ r' : ↥(P l ∩ S), (r' : X) = ι ⟨r, r.2.2⟩ := fun r =>
    ⟨⟨_, (hl _).1 r.2.1, (ι ⟨r, r.2.2⟩).2⟩, rfl⟩
  have hswap : ∀ (r r' : ↥(P l ∩ S)) (t : ℝ), (r' : X) = ι ⟨r, r.2.2⟩ →
      m (r', 1 - t) = (1 - t, c (r, t), c (r, 2 * t), c (r, 2 * t - 1)) := by
    intro r r' t hr
    have h := hsym rfl r r' hr
    simp only [m, ← h t, ← h (2 * t), ← h (2 * t - 1)]
    ring_nf
  have hIcc : ∀ t : ℝ, t ∈ Icc (-1 : ℝ) 2 → 1 - t ∈ Icc (-1 : ℝ) 2 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let T : E → E := fun z => ⟨(1 - z.1.1, z.1.2.1, z.1.2.2.2, z.1.2.2.1), by
    obtain ⟨_, ⟨r, t⟩, ⟨-, ht⟩, rfl⟩ := z
    obtain ⟨r', hr'⟩ := hflip r
    exact ⟨(r', 1 - t), ⟨trivial, hIcc t ht⟩, hswap r r' t hr'⟩⟩
  have hT : Continuous T := by fun_prop
  let q : E → range c := fun z => ⟨z.1.2.1, by
    obtain ⟨_, p, -, rfl⟩ := z
    exact mem_range_self p⟩
  have hTT : T^[2] = id := funext fun z => Subtype.ext (by simp [T])
  refine not_hasPotentials_of_periodic (p := 2) one_lt_two hT hTT ?_ (q := q) (by fun_prop) ?_ ?_
    hpot
  · rintro j hj hj2 ⟨_, ⟨r, t⟩, ht, rfl⟩ h
    obtain rfl : j = 1 := by omega
    have h1 : 1 - t = t := congrArg (fun z : E => z.1.1) h
    have h2 : c (r, 2 * t) = c (r, 2 * t - 1) := congrArg (fun z : E => z.1.2.2.1) h
    obtain rfl : t = 1 / 2 := by linarith
    norm_num at h2
    obtain ⟨r', hr'⟩ := hflip r
    rw [hc0, ← hsym rfl r r' hr' 1, sub_self, hc0, hr'] at h2
    exact hfree _ (Subtype.ext h2 : ι ⟨r, r.2.2⟩ = ⟨r, r.2.2⟩)
  · rintro ⟨_, ⟨r, t⟩, rfl⟩
    rcases lt_or_ge t (-1) with h | h
    · exact ⟨⟨_, mem_image_of_mem m ⟨trivial, le_rfl, (by norm_num : (-1 : ℝ) ≤ 2)⟩⟩,
        Subtype.ext (show c (r, -1) = _ from (hlo r r t h.le).symm)⟩
    rcases le_or_gt t 2 with h' | h'
    · exact ⟨⟨_, mem_image_of_mem m ⟨trivial, h, h'⟩⟩, rfl⟩
    · exact ⟨⟨_, mem_image_of_mem m ⟨trivial, (by norm_num : (-1 : ℝ) ≤ 2), le_rfl⟩⟩,
        Subtype.ext (show c (r, 2) = _ from (hhi r r t h'.le).symm)⟩
  · rintro ⟨_, ⟨r, t⟩, ⟨-, ht⟩, rfl⟩ ⟨_, ⟨r', t'⟩, ⟨-, ht'⟩, rfl⟩
    constructor
    · intro h
      have hcone : ∀ a b s, s = -1 ∨ s = 2 → m (a, s) = m (b, s) := read_ends_eq hlo hhi
      rcases hid r r' t t' ht ht' (congrArg Subtype.val h) with ⟨rfl, h'⟩ | ⟨-, rfl, h'⟩
      · refine ⟨0, Subtype.ext ?_⟩
        rcases h' with rfl | h'
        exacts [rfl, hcone r r' t' h']
      · obtain ⟨r'', hr''⟩ := hflip r
        refine ⟨1, Subtype.ext ?_⟩
        show (1 - t, c (r, t), c (r, 2 * t), c (r, 2 * t - 1)) = m (r', 1 - t)
        rw [← hswap r r'' t hr'']
        rcases h' with h' | h' | h'
        · exact hcone _ _ _ (.inr (by linarith))
        · exact hcone _ _ _ (.inl (by linarith))
        · rw [show r'' = r' from Subtype.ext (hr''.trans h'.symm)]
    · rintro ⟨j, hj⟩
      rw [← hj]
      clear hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [iterate_succ_apply']
        exact ih

end NormalSurfaces
