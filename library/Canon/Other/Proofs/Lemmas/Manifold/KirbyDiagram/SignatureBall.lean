import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SpanningTubes
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.HandleLinking
import Mathlib.Analysis.Convex.Contractible

/-!
# The second cohomology of the dotted ball

A tube around a pushed disc less the disc is a disc times a punctured square, which is covered by
two star-shaped sets meeting in two convex ones. So its closed two-cochains vanish on cycles, and
by the Mayer–Vietoris argument for the ball so do those of the dotted ball.

## Main results

* `Canon.Link.exists_coboundaryOne_eq_of_dottedBall`
-/

noncomputable section

open Set Metric Filter Topology

namespace Canon

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- On chains of an embedded space a cochain carried along takes its values. -/
theorem evalChain_boxPullback_pushChain {β : C(X, Y)} (hβ : Function.Injective β)
    (a : SingularSimplex X n → ℝ) (c : singularChains X n) :
    evalChain (boxPullback β a) (pushChain β n c) = evalChain a c :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := (evalChain (boxPullback β a)).comp
    (pushChain β n)) (g := evalChain a) fun τ => by simp [boxPullback_comp hβ]) c

/-- A closed cochain carried along an embedding is closed on the image. -/
theorem IsClosedOn.boxPullback {β : C(X, Y)} (hβ : IsEmbedding β)
    {a : SingularSimplex X (n + 1) → ℝ} (ha : IsClosedOn a univ) :
    IsClosedOn (boxPullback β a) (range β) := fun c hc => by
  rw [← pushChain_liftChain hβ hc, ← pushChain_singularBoundary,
    evalChain_boxPullback_pushChain hβ.injective]
  exact ha _ (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top _)

/-- A cycle in the union of two disjoint open sets is the sum of cycles in each. -/
theorem exists_cycles_of_disjoint {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) {z : singularChains X (n + 1)} (hz : z ∈ chainsWithin (U ∪ V) (n + 1))
    (hz0 : singularBoundary X n z = 0) :
    ∃ p ∈ chainsWithin U (n + 1), ∃ q ∈ chainsWithin V (n + 1),
      singularBoundary X n p = 0 ∧ singularBoundary X n q = 0 ∧ z = p + q := by
  have hsplit : z ∈ chainsWithin U (n + 1) ⊔ chainsWithin V (n + 1) := by
    refine chainsOf_le (fun σ hσ => ?_) hz
    rcases (isPreconnected_range σ.continuous).subset_or_subset hU hV hd hσ with h | h
    · exact AddSubgroup.mem_sup_left (toChain_mem_chainsOf h)
    · exact AddSubgroup.mem_sup_right (toChain_mem_chainsOf h)
  obtain ⟨p, hp, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 hsplit
  rw [map_add] at hz0
  have hp0 : singularBoundary X n p = 0 := by
    have h := mem_chainsWithin_inter (singularBoundary_mem_chainsWithin hp)
      (show singularBoundary X n p ∈ chainsWithin V n by
        rw [eq_neg_of_add_eq_zero_left hz0]
        exact neg_mem (singularBoundary_mem_chainsWithin hq))
    rwa [hd.inter_eq, chainsWithin_empty, AddSubgroup.mem_bot] at h
  rw [hp0, zero_add] at hz0
  exact ⟨p, hp, q, hq, hp0, hz0, rfl⟩

/-- A closed cochain on a union of finitely many disjoint open sets that vanishes on the cycles of
each vanishes on cycles. -/
theorem VanishesOnRelCycles.biUnion_disjoint {ι : Type*} {U : ι → Set X}
    {a : SingularSimplex X (n + 1) → ℝ} (s : Finset ι) (hU : ∀ i ∈ s, IsOpen (U i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j))
    (h : ∀ i ∈ s, VanishesOnRelCycles a ∅ (U i)) :
    VanishesOnRelCycles a ∅ (⋃ i ∈ s, U i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro z hz _
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at hz
    rw [chainsWithin_empty, AddSubgroup.mem_bot] at hz
    rw [hz, map_zero]
  | @insert i t hi ih =>
    intro z hz hz0
    rw [chainsWithin_empty, AddSubgroup.mem_bot] at hz0
    rw [Finset.set_biUnion_insert] at hz
    obtain ⟨p, hp, q, hq, hp0, hq0, rfl⟩ := exists_cycles_of_disjoint
      (hU i (Finset.mem_insert_self i t))
      (isOpen_biUnion fun j hj => hU j (Finset.mem_insert_of_mem hj))
      (disjoint_iUnion₂_right.2 fun j hj => hd i (Finset.mem_insert_self i t) j
        (Finset.mem_insert_of_mem hj) fun e => hi (e ▸ hj)) hz hz0
    rw [map_add, h i (Finset.mem_insert_self i t) p hp (by rw [hp0]; exact zero_mem _),
      ih (fun j hj => hU j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
        (fun j hj => h j (Finset.mem_insert_of_mem hj)) q hq (by rw [hq0]; exact zero_mem _),
      add_zero]

/-- If `U` and `V` are contractible and the one-cycles of their overlap bound in it, a closed
two-cochain vanishes on the cycles of their union. -/
theorem VanishesOnRelCycles.union_of_acyclic {U V : Set X} {a : SingularSimplex X 2 → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) [ContractibleSpace U] [ContractibleSpace V]
    (hUV : ∀ z ∈ chainsWithin (U ∩ V) 1, singularBoundary X 0 z = 0 →
      ∃ w ∈ chainsWithin (U ∩ V) 2, singularBoundary X 1 w = z)
    (ha : IsClosedOn a (U ∪ V)) : VanishesOnRelCycles a ∅ (U ∪ V) := by
  have hW : ∀ {W : Set X} [ContractibleSpace W], W ⊆ U ∪ V → ∀ z ∈ chainsWithin W 2,
      singularBoundary X 1 z = 0 → evalChain a z = 0 := by
    intro W _ hWs z hz hz0
    obtain ⟨w, hw, rfl⟩ := exists_boundary_eq_of_contractible hz
      (show singularBoundary X 1 z = 0 from hz0)
    exact ha w (chainsWithin_mono hWs hw)
  refine VanishesOnRelCycles.union ha hU hV subset_rfl (empty_subset _) ?_ ?_
  · intro z hz hz0
    rw [chainsWithin_empty, AddSubgroup.mem_bot] at hz0
    exact hW subset_union_left z hz hz0
  · intro p _ q hq hqUV _
    obtain ⟨r, hr, hrd⟩ := hUV _ hqUV (singularBoundary_boundary q)
    refine ⟨r, chainsWithin_mono inter_subset_left hr, by
      rw [map_sub, hrd, sub_self]; exact zero_mem _, ?_⟩
    rw [← sub_eq_zero, ← map_sub]
    exact hW subset_union_right _ (sub_mem hq (chainsWithin_mono inter_subset_right hr))
      (by rw [map_sub, hrd, sub_self])

end

namespace DiscTube

variable {δ : ℝ}

/-- The open unit disc times the punctured square. -/
def puncturedBox (δ : ℝ) : Set (ℂ × ℝ × ℝ) :=
  ball (0 : ℂ) 1 ×ˢ ((Ioo (-δ) δ ×ˢ Ioo (-δ) δ) \ {((0 : ℝ), (0 : ℝ))})

/-- The two-cycles of a disc times a punctured square are invisible to closed cochains. -/
theorem vanishesOnRelCycles_puncturedBox (hδ : 0 < δ) {a : SingularSimplex (ℂ × ℝ × ℝ) 2 → ℝ}
    (ha : IsClosedOn a (puncturedBox δ)) : VanishesOnRelCycles a ∅ (puncturedBox δ) := by
  let B : Set (ℂ × ℝ × ℝ) := ball (0 : ℂ) 1 ×ˢ (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)
  have hBo : IsOpen B := isOpen_ball.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hBc : Convex ℝ B := (convex_ball _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))
  let U : Set (ℂ × ℝ × ℝ) := B ∩ ({p | p.2.1 ≠ 0} ∪ {p | p.2.2 < 0})
  let V : Set (ℂ × ℝ × ℝ) := B ∩ ({p | p.2.1 ≠ 0} ∪ {p | 0 < p.2.2})
  have hUo : IsOpen U := hBo.inter
    ((isOpen_ne_fun (by fun_prop) continuous_const).union
      (isOpen_lt (by fun_prop) continuous_const))
  have hVo : IsOpen V := hBo.inter
    ((isOpen_ne_fun (by fun_prop) continuous_const).union
      (isOpen_lt continuous_const (by fun_prop)))
  have hstar : ∀ (C : Set ℝ) (c : ℝ), c ∈ C → c ∈ Ioo (-δ) δ → Convex ℝ C →
      ContractibleSpace ↥(B ∩ ({p | p.2.1 ≠ 0} ∪ {p | p.2.2 ∈ C})) := by
    intro C c hc hcδ hC
    have hcB : ((0 : ℂ), (0 : ℝ), c) ∈ B := ⟨mem_ball_self one_pos, ⟨by linarith, hδ⟩, hcδ⟩
    refine StarConvex.contractibleSpace (x := ((0 : ℂ), (0 : ℝ), c)) ?_
      ⟨_, hcB, Or.inr hc⟩
    rintro p ⟨hp, hp'⟩ s t hs ht hst
    refine ⟨hBc.starConvex hcB hp hs ht hst, ?_⟩
    rcases hp' with h1 | h2
    · rcases ht.eq_or_lt with rfl | ht
      · exact Or.inr (by simpa [show s = 1 by linarith] using hc)
      · exact Or.inl (by simpa using mul_ne_zero ht.ne' h1)
    · exact Or.inr (by simpa using hC hc h2 hs ht hst)
  have : ContractibleSpace U := hstar (Iio 0) (-δ / 2) (show -δ / 2 < 0 by linarith)
    ⟨by linarith, by linarith⟩ (convex_Iio 0)
  have : ContractibleSpace V := hstar (Ioi 0) (δ / 2) (show 0 < δ / 2 by linarith)
    ⟨by linarith, by linarith⟩ (convex_Ioi 0)
  have e : puncturedBox δ = U ∪ V := by
    ext p
    simp only [puncturedBox, U, V, B, mem_prod, Set.mem_sdiff, mem_singleton_iff, mem_union,
      mem_inter_iff, mem_ofPred_eq, ← and_or_left]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rcases lt_trichotomy p.2.2 0 with h | h | h
      · exact .inl (.inr h)
      · exact .inl (.inl fun h' => h3 (Prod.ext h' h))
      · exact .inr (.inr h)
    · rintro ⟨⟨h1, h2⟩, (h | h) | (h | h)⟩ <;> refine ⟨h1, h2, fun h' => ?_⟩
      exacts [h (congrArg Prod.fst h'), h.ne (congrArg Prod.snd h'), h (congrArg Prod.fst h'),
        h.ne' (congrArg Prod.snd h')]
  rw [e] at ha ⊢
  refine VanishesOnRelCycles.union_of_acyclic hUo hVo (fun z hz hz0 => ?_) ha
  let P : Set (ℂ × ℝ × ℝ) := B ∩ {p | 0 < p.2.1}
  let N : Set (ℂ × ℝ × ℝ) := B ∩ {p | p.2.1 < 0}
  have hP : Convex ℝ P := hBc.inter
    ((convex_Ioi (0 : ℝ)).linear_preimage ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℂ (ℝ × ℝ))))
  have hN : Convex ℝ N := hBc.inter
    ((convex_Iio (0 : ℝ)).linear_preimage ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℂ (ℝ × ℝ))))
  have hPUV : P ⊆ U ∩ V := fun p hp =>
    ⟨⟨hp.1, Or.inl hp.2.ne'⟩, ⟨hp.1, Or.inl hp.2.ne'⟩⟩
  have hNUV : N ⊆ U ∩ V := fun p hp => ⟨⟨hp.1, Or.inl hp.2.ne⟩, ⟨hp.1, Or.inl hp.2.ne⟩⟩
  have hcov : U ∩ V ⊆ P ∪ N := by
    rintro p ⟨⟨hpB, h1⟩, -, h2⟩
    rcases lt_trichotomy p.2.1 0 with h | h | h
    · exact Or.inr ⟨hpB, h⟩
    · have h2' : (0 : ℝ) < p.2.2 := h2.resolve_left fun h' => h' h
      have h1' : p.2.2 < (0 : ℝ) := h1.resolve_left fun h' => h' h
      linarith
    · exact Or.inl ⟨hpB, h⟩
  obtain ⟨p, hp, q, hq, hp0, hq0, rfl⟩ := exists_cycles_of_disjoint (U := P) (V := N)
    (hBo.inter (isOpen_lt continuous_const (by fun_prop)))
    (hBo.inter (isOpen_lt (by fun_prop) continuous_const))
    (disjoint_left.2 fun p hp hn => lt_asymm (show (0 : ℝ) < p.2.1 from hp.2) hn.2)
    (chainsWithin_mono hcov hz) hz0
  have : ContractibleSpace P := hP.contractibleSpace
    ⟨(0, δ / 2, 0), ⟨mem_ball_self one_pos, ⟨by linarith, by linarith⟩, by linarith, hδ⟩,
      show 0 < δ / 2 by linarith⟩
  have : ContractibleSpace N := hN.contractibleSpace
    ⟨(0, -δ / 2, 0), ⟨mem_ball_self one_pos, ⟨by linarith, by linarith⟩, by linarith, hδ⟩,
      show -δ / 2 < 0 by linarith⟩
  obtain ⟨w, hw, rfl⟩ := exists_boundary_eq_of_contractible hp
    (show singularBoundary _ 0 p = 0 from hp0)
  obtain ⟨w', hw', rfl⟩ := exists_boundary_eq_of_contractible hq
    (show singularBoundary _ 0 q = 0 from hq0)
  exact ⟨w + w', add_mem (chainsWithin_mono hPUV hw) (chainsWithin_mono hNUV hw'), map_add _ _ _⟩

/-- The length of the corner through a point of gap `g`, up to the unit sphere. -/
def cornerLength (g : ℝ) : ℝ := 3 / 2 + 2 * g

theorem cornerLength_pos {g : ℝ} (hδ : δ < 1 / 4) (hg : |g| < δ) : 0 < cornerLength g := by
  rw [cornerLength]; linarith [(abs_lt.1 hg).1]

theorem continuous_cornerLength : Continuous cornerLength := by unfold cornerLength; fun_prop

/-- A point of a tube as a point of a disc, placed along the corner through it, and its two
transverse coordinates. -/
def toBox (p : (ℂ × ℝ) × ℝ) : ℂ × ℝ × ℝ :=
  (((cornerLength (gap p.1.1 p.2))⁻¹ *
    (1 + (p.2 - 1 / 2 + gap p.1.1 p.2) / max ‖p.1.1‖ (1 / 2))) • p.1.1, p.1.2, gap p.1.1 p.2)

/-- The inverse of `toBox`. -/
def ofBox (q : ℂ × ℝ × ℝ) : (ℂ × ℝ) × ℝ :=
  (((cornerLength q.2.2 * (1 + q.2.2) / max (‖q.1‖ * cornerLength q.2.2) (1 + q.2.2)) • q.1, q.2.1),
    1 / 2 - q.2.2 + max 0 (‖q.1‖ * cornerLength q.2.2 - (1 + q.2.2)))

/-- Along a corner the radius grows only beyond the end of its horizontal part. -/
theorem gap_cases (p : (ℂ × ℝ) × ℝ) : 0 ≤ p.2 - 1 / 2 + gap p.1.1 p.2 ∧
    (‖p.1.1‖ = 1 + gap p.1.1 p.2 ∨
      p.2 - 1 / 2 + gap p.1.1 p.2 = 0 ∧ ‖p.1.1‖ ≤ 1 + gap p.1.1 p.2) := by
  rw [gap]
  rcases le_total (‖p.1.1‖ - 1) (1 / 2 - p.2) with h | h
  · rw [max_eq_right h]
    exact ⟨by linarith, .inr ⟨by ring, by linarith⟩⟩
  · rw [max_eq_left h]
    exact ⟨by linarith, .inl (by ring)⟩

theorem norm_toBox_mul (hδ : δ < 1 / 4) {p : (ℂ × ℝ) × ℝ} (hp : p ∈ domain δ) :
    ‖(toBox p).1‖ * cornerLength (gap p.1.1 p.2) =
      ‖p.1.1‖ + (p.2 - 1 / 2 + gap p.1.1 p.2) := by
  have hg := cornerLength_pos hδ hp.2
  have hg1 := (abs_lt.1 hp.2).1
  obtain ⟨he, hc⟩ := gap_cases p
  show ‖(_ : ℝ) • p.1.1‖ * _ = _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases hc with hc | ⟨hc, -⟩
  · have : ‖p.1.1‖ ≠ 0 := by linarith
    rw [max_eq_left (by linarith)]
    field_simp
  · rw [hc]
    field_simp
    ring

theorem mapsTo_toBox (hδ : δ < 1 / 4) : MapsTo toBox (punctured δ) (puncturedBox δ) := by
  intro p hp
  obtain ⟨-, hc⟩ := gap_cases p
  refine ⟨mem_ball_zero_iff.2 ?_, ⟨abs_lt.1 hp.1.1, abs_lt.1 hp.1.2⟩, fun e => hp.2.2
    (transverse_eq_zero_iff.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)⟩
  have h1 := norm_toBox_mul hδ hp.1
  have h2 : ‖p.1.1‖ + (p.2 - 1 / 2 + gap p.1.1 p.2) < cornerLength (gap p.1.1 p.2) := by
    rw [cornerLength]
    rcases hc with hc | ⟨hc, hc'⟩
    · linarith [hp.2.1]
    · rw [hc]
      linarith [(abs_lt.1 hp.1.2).1]
  exact lt_of_mul_lt_mul_right (by linarith) (cornerLength_pos hδ hp.1.2).le

theorem mapsTo_ofBox (hδ : δ < 1 / 4) : MapsTo ofBox (puncturedBox δ) (punctured δ) := by
  rintro ⟨w, t, g⟩ ⟨hw, ⟨ht, hg⟩, hne⟩
  rw [mem_ball_zero_iff] at hw
  have hg' : |g| < δ := abs_lt.2 hg
  have hL := cornerLength_pos hδ hg'
  set ρ := ‖w‖ * cornerLength g with hρdef
  have hρ : ρ < cornerLength g := mul_lt_of_lt_one_left hL hw
  have hm : 0 < max ρ (1 + g) := lt_max_of_lt_right (by linarith [hg.1])
  have hz : ‖(cornerLength g * (1 + g) / max ρ (1 + g)) • w‖ = ρ * (1 + g) / max ρ (1 + g) := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg hL.le (by linarith [hg.1])) hm.le),
      hρdef]
    ring
  have hgap : gap ((cornerLength g * (1 + g) / max ρ (1 + g)) • w)
      (1 / 2 - g + max 0 (ρ - (1 + g))) = g := by
    rw [gap, hz]
    rcases le_total ρ (1 + g) with h | h
    · rw [max_eq_right h, max_eq_left (sub_nonpos.2 h), mul_div_assoc,
        div_self (by linarith [hg.1]), mul_one, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (sub_nonneg.2 h), mul_div_assoc, mul_comm,
        div_mul_cancel₀ _ (by linarith [hg.1]), max_eq_left (by linarith)]
      ring
  refine ⟨⟨abs_lt.2 ht, ?_⟩, ?_, fun e => hne ?_⟩
  · show |gap _ _| < δ
    simp only [ofBox]
    rw [← hρdef, hgap]
    exact hg'
  · show 1 / 2 - g + max 0 (ρ - (1 + g)) < 1
    have : cornerLength g = 3 / 2 + 2 * g := rfl
    rcases le_total ρ (1 + g) with h | h
    · rw [max_eq_left (sub_nonpos.2 h)]; linarith [hg.1]
    · rw [max_eq_right (sub_nonneg.2 h)]; linarith
  · rw [transverse_eq_zero_iff] at e
    simp only [ofBox, ← hρdef] at e
    exact Prod.ext e.1 (hgap.symm.trans e.2)

theorem ofBox_toBox (hδ : δ < 1 / 4) {p : (ℂ × ℝ) × ℝ} (hp : p ∈ domain δ) :
    ofBox (toBox p) = p := by
  have hn := norm_toBox_mul hδ hp
  obtain ⟨⟨z, t⟩, r⟩ := p
  have hg : cornerLength (gap z r) ≠ 0 := (cornerLength_pos hδ hp.2).ne'
  have hg1 : -δ < gap z r := (abs_lt.1 hp.2).1
  obtain ⟨he, hc⟩ := gap_cases ((z, t), r)
  simp only [toBox] at hn
  simp only [ofBox, toBox] at he hc ⊢
  simp only [hn]
  rcases hc with hc | ⟨hc, hc'⟩
  · have hz : (0 : ℝ) < ‖z‖ := by linarith
    rw [max_eq_left (by linarith : 1 + gap z r ≤ ‖z‖ + (r - 1 / 2 + gap z r)),
      max_eq_right (by linarith : (0 : ℝ) ≤ ‖z‖ + (r - 1 / 2 + gap z r) - (1 + gap z r)),
      max_eq_left (by linarith : (1 / 2 : ℝ) ≤ ‖z‖), smul_smul]
    refine Prod.ext (Prod.ext ?_ rfl) (by rw [hc]; ring)
    show (_ : ℝ) • z = z
    conv_rhs => rw [← one_smul ℝ z]
    congr 1
    rw [← hc]
    field_simp
    exact div_self (by linarith)
  · rw [hc, add_zero, max_eq_right hc', max_eq_left (sub_nonpos.2 hc'), zero_div, add_zero,
      mul_one, smul_smul]
    refine Prod.ext (Prod.ext ?_ rfl) (by linarith)
    show (_ : ℝ) • z = z
    rw [mul_div_assoc, div_self (by linarith), mul_one, mul_inv_cancel₀ hg, one_smul]

theorem continuousOn_toBox (hδ : δ < 1 / 4) : ContinuousOn toBox (punctured δ) := by
  have hg : Continuous fun p : (ℂ × ℝ) × ℝ => gap p.1.1 p.2 := by unfold gap; fun_prop
  have hz : Continuous fun p : (ℂ × ℝ) × ℝ => p.1.1 := by fun_prop
  have hc : ContinuousOn (fun p : (ℂ × ℝ) × ℝ => (cornerLength (gap p.1.1 p.2))⁻¹ *
      (1 + (p.2 - 1 / 2 + gap p.1.1 p.2) / max ‖p.1.1‖ (1 / 2))) (punctured δ) :=
    ((continuous_cornerLength.comp hg).continuousOn.inv₀
      fun p hp => (cornerLength_pos hδ hp.1.2).ne').mul
    (continuousOn_const.add (((continuous_snd.sub continuous_const).add hg).continuousOn.div
      (hz.norm.max continuous_const).continuousOn fun p _ =>
        (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne'))
  exact (hc.smul hz.continuousOn).prodMk
    ((continuous_snd.comp continuous_fst).prodMk hg).continuousOn

theorem continuousOn_ofBox (hδ : δ < 1 / 4) : ContinuousOn ofBox (puncturedBox δ) := by
  have hg : Continuous fun q : ℂ × ℝ × ℝ => q.2.2 := by fun_prop
  have hr : Continuous fun q : ℂ × ℝ × ℝ => ‖q.1‖ * cornerLength q.2.2 :=
    continuous_fst.norm.mul (continuous_cornerLength.comp hg)
  have hc : ContinuousOn (fun q : ℂ × ℝ × ℝ => cornerLength q.2.2 * (1 + q.2.2) /
      max (‖q.1‖ * cornerLength q.2.2) (1 + q.2.2)) (puncturedBox δ) :=
    ((continuous_cornerLength.comp hg).mul (continuous_const.add hg)).continuousOn.div
      (hr.max (continuous_const.add hg)).continuousOn fun q hq =>
        (lt_max_of_lt_right (by linarith [hq.2.1.2.1] : (0 : ℝ) < 1 + q.2.2)).ne'
  exact ((hc.smul continuous_fst.continuousOn).prodMk
    (continuous_fst.comp continuous_snd).continuousOn).prodMk
    ((continuous_const.sub hg).add (continuous_const.max
      (hr.sub (continuous_const.add hg)))).continuousOn

/-- A punctured tube is a retract of the disc times the punctured square. -/
theorem exists_retraction_punctured (hδ : δ < 1 / 4) :
    ∃ (Φ : C(↥(punctured δ), ↥(puncturedBox δ))) (Ψ : C(↥(puncturedBox δ), ↥(punctured δ))),
      ∀ p, Ψ (Φ p) = p :=
  ⟨⟨(mapsTo_toBox hδ).restrict, (continuousOn_toBox hδ).mapsToRestrict _⟩,
    ⟨(mapsTo_ofBox hδ).restrict, (continuousOn_ofBox hδ).mapsToRestrict _⟩,
    fun p => Subtype.ext (ofBox_toBox hδ p.2.1)⟩

/-- The two-cycles of a punctured tube are invisible to closed cochains. -/
theorem vanishesOnRelCycles_punctured (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    {a : SingularSimplex ↥(punctured δ) 2 → ℝ} (ha : IsClosedOn a univ)
    {z : singularChains ↥(punctured δ) 2} (hz : singularBoundary _ 1 z = 0) :
    evalChain a z = 0 := by
  obtain ⟨Φ, Ψ, hΨ⟩ := exists_retraction_punctured hδ'
  let ι := subtypeInclusion (puncturedBox δ)
  have hι : range ι = puncturedBox δ := Subtype.range_coe
  have hemb : IsEmbedding ι := IsEmbedding.subtypeVal
  have hcl : IsClosedOn (boxPullback ι fun e => a (Ψ.comp e)) (puncturedBox δ) := fun c hc =>
    (ha.comp_continuous Ψ).boxPullback hemb c (chainsWithin_mono hι.ge hc)
  have hw := vanishesOnRelCycles_puncturedBox hδ hcl
    (pushChain ι 2 (pushChain Φ 2 z)) (pushChain_mem ι (fun x => x.2) _)
    (by rw [← pushChain_singularBoundary, ← pushChain_singularBoundary, hz, map_zero, map_zero]
        exact zero_mem _)
  rw [evalChain_boxPullback_pushChain hemb.injective] at hw
  have e : (evalChain fun e => a (Ψ.comp e)).comp (pushChain Φ 2) = evalChain a :=
    singularChains_addHom_ext fun σ => by
      simp only [AddMonoidHom.comp_apply, pushChain_toChain, evalChain_toChain]
      exact congrArg a (ContinuousMap.ext fun t => hΨ _)
  exact (DFunLike.congr_fun e z).symm.trans hw

end DiscTube

open DiscTube

namespace Link

variable {L : Link} {S : Finset (Fin L.numComponents)}
  {Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)} {δ : ℝ}

/-- The coordinates of a punctured tube, as a map into the dotted ball. -/
def IsDiscTubes.puncturedTube (hd : L.IsSpanningDiscs S Δ) (h : L.IsDiscTubes S Δ δ)
    (i : {i // i ∈ S}) : C(↥(punctured δ), ↥(L.dottedBall S Δ)) :=
  ⟨fun p => ⟨ballTube (Δ i.1) p.1, by
      rw [mem_ball_zero_iff, norm_ballTube _ (radius_pos_of_mem h.lt p.2.1).le]
      exact p.2.2.1,
    fun hp => p.2.2.2 ((h.mem_pushedDiscs_iff hd i.2 p.2.1 p.2.2.1.le).1 hp)⟩,
    Continuous.subtype_mk ((continuous_snd.smul ((continuous_subtype_val.comp
      continuous_toSphereThree).comp ((h.smooth i.1 i.2).continuous.comp continuous_fst))).comp
        continuous_subtype_val) _⟩

/-- A punctured tube is openly embedded in the dotted ball. -/
theorem IsDiscTubes.isOpenEmbedding_puncturedTube (hd : L.IsSpanningDiscs S Δ)
    (h : L.IsDiscTubes S Δ δ) (i : {i // i ∈ S}) :
    IsOpenEmbedding (h.puncturedTube hd i) := by
  refine IsOpenEmbedding.of_comp _ (isOpen_dottedBall hd).isOpenEmbedding_subtypeVal ?_
  exact (h.isOpenEmbedding_ballTube hd i.2).comp
    (IsOpenEmbedding.of_comp (inclusion punctured_subset)
      isOpen_domain.isOpenEmbedding_subtypeVal isOpen_punctured.isOpenEmbedding_subtypeVal)

/-- The image of a punctured tube is the part of the tube in the dotted ball. -/
theorem IsDiscTubes.range_puncturedTube (hd : L.IsSpanningDiscs S Δ)
    (h : L.IsDiscTubes S Δ δ) (i : {i // i ∈ S}) :
    range (h.puncturedTube hd i) = Subtype.val ⁻¹' (ballTube (Δ i.1) '' domain δ) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.2.1, rfl⟩
  · rintro ⟨p, hp, e⟩
    have hp1 : p.2 < 1 := by
      rw [← norm_ballTube (Δ i.1) (radius_pos_of_mem h.lt hp).le, e]
      exact mem_ball_zero_iff.1 x.2.1
    exact ⟨⟨p, hp, hp1, fun ht => x.2.2
      (e ▸ (h.mem_pushedDiscs_iff hd i.2 hp hp1.le).2 ht)⟩, Subtype.ext e⟩

/-- Closed two-cochains of the dotted ball are coboundaries. -/
theorem exists_coboundaryOne_eq_of_dottedBall (hΔ : L.IsSpanningDiscs S Δ)
    {y : SingularSimplex ↥(L.dottedBall S Δ) 2 → ℝ}
    (hy : y ∈ relativeTwoCocycles (∅ : Set ↥(L.dottedBall S Δ))) :
    ∃ G, ∀ s, y s = coboundaryOne G s := by
  obtain ⟨δ, h⟩ := hΔ.eventually_isDiscTubes.exists
  have hyc : IsClosedOn y univ := isClosedOn_of_mem_relativeTwoCocycles hy
  let D := L.dottedBall S Δ
  let ι := subtypeInclusion D
  let N : Set (EuclideanSpace ℝ (Fin 4)) :=
    ⋃ i ∈ S, ballTube (Δ i) '' (domain δ ∩ {p | p.2 < 1})
  have htube : ∀ i ∈ S, IsOpen (ballTube (Δ i) '' (domain δ ∩ {p | p.2 < 1})) := fun i hi => by
    rw [show ballTube (Δ i) '' (domain δ ∩ {p | p.2 < 1}) =
      (domain δ).domRestrict (ballTube (Δ i)) '' (Subtype.val ⁻¹' {p | p.2 < 1}) by
        rw [← Subtype.image_preimage_coe, image_image]; rfl]
    exact (h.isOpenEmbedding_ballTube hΔ hi).isOpenMap _
      ((isOpen_lt continuous_snd continuous_const).preimage continuous_subtype_val)
  have hN : IsOpen N := isOpen_biUnion htube
  have hNball : N ⊆ ball 0 1 := iUnion₂_subset fun i hi => by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_ball_zero_iff, norm_ballTube _ (radius_pos_of_mem h.lt hp.1).le]
    exact hp.2
  let U : Bool → Set (EuclideanSpace ℝ (Fin 4)) := fun b => cond b D N
  have hU : ∀ b, IsOpen (U b) := bool_isOpen (isOpen_dottedBall hΔ) hN
  have hcov : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1, ∃ b, x ∈ U b := fun x hx => by
    by_cases hp : x ∈ L.pushedDiscs S Δ
    · obtain ⟨i, hi, p, hp', rfl⟩ := mem_iUnion₂.1 (h.pushedDiscs_subset hΔ hp)
      refine ⟨false, mem_iUnion₂.2 ⟨i, hi, p, ⟨hp', ?_⟩, rfl⟩⟩
      rw [mem_ball_zero_iff, norm_ballTube _ (radius_pos_of_mem h.lt hp').le] at hx
      exact hx
    · exact ⟨true, hx, hp⟩
  set a := boxPullback ι y
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal
  have ha : IsClosedOn a D := fun c hc =>
    hyc.boxPullback hι c (chainsWithin_mono (Subtype.range_coe (s := D)).ge hc)
  -- cycles of the punctured tubes
  let piece : {i // i ∈ S} → Set (EuclideanSpace ℝ (Fin 4)) := fun i =>
    range (ι.comp (h.puncturedTube hΔ i))
  have hemb : ∀ i, IsOpenEmbedding (ι.comp (h.puncturedTube hΔ i)) := fun i =>
    (isOpen_dottedBall hΔ).isOpenEmbedding_subtypeVal.comp (h.isOpenEmbedding_puncturedTube hΔ i)
  have hpiece : ∀ i, VanishesOnRelCycles a ∅ (piece i) := by
    intro i z hz hz0
    rw [chainsWithin_empty, AddSubgroup.mem_bot] at hz0
    have hinj := (hemb i).isEmbedding
    obtain ⟨z', rfl⟩ : ∃ z', pushChain (ι.comp (h.puncturedTube hΔ i)) 2 z' = z :=
      ⟨_, pushChain_liftChain hinj hz⟩
    have hz' : singularBoundary _ 1 z' = 0 := by
      rw [← liftChain_pushChain hinj (singularBoundary _ 1 z'), pushChain_singularBoundary, hz0,
        map_zero]
    rw [pushChain_comp, evalChain_boxPullback_pushChain hι.injective]
    refine Eq.trans ?_ (vanishesOnRelCycles_punctured h.pos h.lt
      (hyc.comp_continuous (h.puncturedTube hΔ i)) hz')
    exact DFunLike.congr_fun (singularChains_addHom_ext
      (f := (evalChain y).comp (pushChain (h.puncturedTube hΔ i) 2))
      (g := evalChain fun e => y ((h.puncturedTube hΔ i).comp e)) fun σ => by simp) z'
  have hDN : D ∩ N ⊆ ⋃ i ∈ (Finset.univ : Finset {i // i ∈ S}), piece i := fun x hx => by
    obtain ⟨i, hi, p, hp, rfl⟩ := mem_iUnion₂.1 hx.2
    exact mem_iUnion₂.2 ⟨⟨i, hi⟩, Finset.mem_univ _, ⟨p, hp.1, hp.2, fun ht => hx.1.2
      ((h.mem_pushedDiscs_iff hΔ hi hp.1 hp.2.le).2 ht)⟩, rfl⟩
  have hdis : VanishesOnRelCycles a ∅ (⋃ i ∈ (Finset.univ : Finset {i // i ∈ S}), piece i) := by
    refine VanishesOnRelCycles.biUnion_disjoint _ (fun i _ => (hemb i).isOpen_range)
      (fun i _ j _ hij => disjoint_left.2 ?_) fun i _ => hpiece i
    rintro _ ⟨p, rfl⟩ ⟨q, e⟩
    exact hij (Subtype.ext (h.ballTube_eq_imp j.2 i.2 q.2.1 p.2.1 e).1.symm)
  have key : ∀ z ∈ chainsWithin D 2, singularBoundary _ 1 z = 0 → evalChain a z = 0 := by
    intro z hz hz0
    have : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    obtain ⟨c, hc, rfl⟩ := exists_boundary_eq_of_contractible
      (chainsWithin_mono (show D ⊆ ball 0 1 from sdiff_subset) hz)
      (show singularBoundary _ 1 z = 0 from hz0)
    obtain ⟨b, hb⟩ := exists_sub_boundary_mem_smallChains hU hcov hc (n := 3)
      (chainsWithin_le_smallChains U true hz)
    obtain ⟨p, hp, q, hq, hpq⟩ := mem_smallChains_pair hb
    have hsum : singularBoundary _ 2 c = singularBoundary _ 2 p + singularBoundary _ 2 q := by
      rw [← map_add, hpq, map_sub, singularBoundary_boundary, sub_zero]
    have hq2 : singularBoundary _ 2 q ∈ chainsWithin (D ∩ N) 2 := mem_chainsWithin_inter
      (by rw [← add_sub_cancel_left (singularBoundary _ 2 p) (singularBoundary _ 2 q), ← hsum]
          exact sub_mem hz (singularBoundary_mem_chainsWithin hp))
      (singularBoundary_mem_chainsWithin hq)
    rw [hsum, map_add, ha p hp,
      hdis _ (chainsWithin_mono hDN hq2) (by rw [singularBoundary_boundary]; exact zero_mem _),
      add_zero]
  have hvan : VanishesOnRelCycles y ∅ (univ : Set ↥D) := by
    intro z _ hz0
    rw [chainsWithin_empty, AddSubgroup.mem_bot] at hz0
    rw [← evalChain_boxPullback_pushChain hι.injective y z]
    exact key _ (pushChain_mem ι (fun x => x.2) z)
      (by rw [← pushChain_singularBoundary, hz0, map_zero])
  obtain ⟨G, -, hG⟩ := hvan.exists_primitive
  exact ⟨G, fun s => by rw [coboundaryOne_eq_evalChain, hG s (subset_univ _)]⟩

end Link

end Canon

end
