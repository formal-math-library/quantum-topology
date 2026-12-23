/-
Complements of surfaces without thin tori, and exteriors of surfaces.
-/
import Canon.Lemmas.Knot.AlexanderOne.Rim
import Canon.Published3.TopManifold.SurfaceExterior
import Mathlib.Topology.PartitionOfUnity

/-!
# Complements of surfaces without thin tori

The proof that knots with Alexander polynomial one are slice removes thin solid tori from the
complement `U` of a surface in four-space, around finitely many curves on the surface
(`Knot.AlexanderOne.Rim.exterior`).  An exterior of the surface lacks a neighbourhood of the whole
surface instead.  The two notions differ, since exteriors are closed, but what remains has the same
homotopy type: that of the complement of the surface.

## Main results

* `Published3.Links.RimExterior.exists_homotopyEquiv_compl`: the inclusion of an exterior of a
  surface in its complement is a homotopy equivalence.
* `Published3.Links.RimExterior.nonempty_homotopyEquiv_exterior`: the set of the proof is homotopy
  equivalent to every exterior of the surface.
* `Published3.Links.RimExterior.not_isSurfaceExterior_exterior`: but it is an exterior of no
  surface.
-/

open Set Metric Topology Knot.AlexanderOne.Rim TopManifold.Compression
open scoped ContinuousMap

namespace Published3.Links.RimExterior

variable {X : Type*} [TopologicalSpace X] {K N W : Set X} {p : N → K} {r : N → ℝ}

/-- The projection `p` to the surface `K` and the distance `r` from it, on an open tubular
neighbourhood `N` of `K`. -/
structure IsTube (p : N → K) (r : N → ℝ) : Prop where
  /-- The neighbourhood is open. -/
  isOpen : IsOpen N
  /-- Locally the neighbourhood is a product of the surface and the plane. -/
  exists_chart (k : K) : ∃ (V : Set K) (e : ℂ × V → N), IsOpen V ∧ k ∈ V ∧ IsOpenEmbedding e ∧
    range e = p ⁻¹' V ∧ ∀ z v, p (e (z, v)) = v ∧ r (e (z, v)) = ‖z‖ ∧ (e (0, v) : X) = v.1

/-- The charts of a tubular neighbourhood have a common projection and a common distance. -/
theorem exists_isTube (h : IsSurfaceExterior K W) : IsCompact K ∧
    ∃ (N : Set X) (p : N → K) (r : N → ℝ), IsTube p r ∧ W = {x | ∀ h : x ∈ N, 1 ≤ r ⟨x, h⟩} := by
  obtain ⟨hK, V, e, h, rfl⟩ := h
  have hN (x : ↥(⋃ k, range (e k))) : ∃ k q, e k q = x := by simpa using x.2
  choose c q hq using hN
  have hmem (k : K) (a : ℂ × V k) : e k a ∈ ⋃ k, range (e k) := mem_iUnion_of_mem k ⟨a, rfl⟩
  have key (k : K) (a : ℂ × V k) :
      ((q ⟨e k a, hmem k a⟩).2 : K) = a.2 ∧ ‖(q ⟨e k a, hmem k a⟩).1‖ = ‖a.1‖ := by
    have h1 := hq ⟨e k a, hmem k a⟩
    have h2 := h.eq_of_eq _ _ _ _ h1
    obtain ⟨A, hA⟩ := h.exists_isometry _ _ _ _ h2
    refine ⟨h2, ?_⟩
    rw [← A.norm_map]
    exact congrArg (‖·.1‖) ((h.isOpenEmbedding k).injective ((hA _).symm.trans h1))
  have ho : IsOpen (⋃ k, range (e k)) := isOpen_iUnion fun k => (h.isOpenEmbedding k).isOpen_range
  refine ⟨hK, _, fun x => (q x).2, fun x => ‖(q x).1‖, ⟨ho, fun k => ⟨V k,
    fun a => ⟨e k a, hmem k a⟩, (V k).isOpen, h.mem k,
    .of_comp _ ho.isOpenEmbedding_subtypeVal (h.isOpenEmbedding k), ?_,
    fun z v => ⟨(key k (z, v)).1, (key k (z, v)).2, h.apply_zero k v⟩⟩⟩, ?_⟩
  · ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨a, rfl⟩
      exact (congrArg (· ∈ V k) (key k a).1).mpr a.2.2
    · obtain ⟨A, hA⟩ := h.exists_isometry (c x) k (q x).2 ⟨(q x).2, hx⟩ rfl
      exact ⟨(A (q x).1, ⟨(q x).2, hx⟩), Subtype.ext ((hA _).symm.trans (hq x))⟩
  · ext x
    refine ⟨fun hx hxN => not_lt.1 fun h1 => hx (mem_iUnion_of_mem _ ⟨_, h1, hq ⟨x, hxN⟩⟩), ?_⟩
    intro hx hx'
    obtain ⟨k, a, ha, rfl⟩ := mem_iUnion.1 hx'
    exact (hx (hmem k a)).not_gt ((key k a).2.trans_lt ha)

/-- The projection and the distance of a tubular neighbourhood are continuous. -/
theorem continuous_of_isTube (h : IsTube p r) :
    Continuous p ∧ Continuous r := by
  have key (x : N) : ContinuousAt p x ∧ ContinuousAt r x := by
    obtain ⟨V, e, -, hV, he, hr, hc⟩ := h.exists_chart (p x)
    obtain ⟨q, rfl⟩ := hr.superset hV
    rw [← he.continuousAt_iff, ← he.continuousAt_iff]
    refine ⟨(continuous_subtype_val.comp continuous_snd).continuousAt.congr
      (.of_forall fun q => ((hc q.1 q.2).1).symm), (continuous_norm.comp
        continuous_fst).continuousAt.congr (.of_forall fun q => ((hc q.1 q.2).2.1).symm)⟩
  exact ⟨continuous_iff_continuousAt.2 fun x => (key x).1,
    continuous_iff_continuousAt.2 fun x => (key x).2⟩

/-- A tubular neighbourhood can be stretched in its planes, by a factor that depends on the point of
the surface and is one away from a local product. -/
theorem exists_stretch (h : IsTube p r) {V : Set K} {e : ℂ × V → N}
    (he : IsOpenEmbedding e) (hr : range e = p ⁻¹' V)
    (hc : ∀ z v, p (e (z, v)) = v ∧ r (e (z, v)) = ‖z‖ ∧ (e (0, v) : X) = v.1) {f : K → ℝ}
    (hf : Continuous f) (hfV : tsupport f ⊆ V) :
    ∃ F : ℝ × N → N, Continuous F ∧ (∀ x, F (0, x) = x) ∧
      ∀ τ x, p (F (τ, x)) = p x ∧ r (F (τ, x)) = Real.exp (τ * f (p x)) * r x := by
  classical
  let F : ℝ × N → N := fun q => if hx : q.2 ∈ range e then
    e (Real.exp (q.1 * f (p q.2)) • hx.choose.1, hx.choose.2) else q.2
  have hF (τ : ℝ) (z : ℂ) (v : V) :
      F (τ, e (z, v)) = e (Real.exp (τ * f v) • z, v) := by
    have hx : e (z, v) ∈ range e := mem_range_self _
    have e1 : hx.choose = (z, v) := he.injective hx.choose_spec
    simp only [F, dif_pos hx, e1, (hc z v).1]
  have hF' (τ : ℝ) {x : N} (hx : f (p x) = 0) : F (τ, x) = x := by
    by_cases hx' : x ∈ range e
    · obtain ⟨⟨z, v⟩, rfl⟩ := hx'
      rw [(hc z v).1] at hx
      rw [hF, hx, mul_zero, Real.exp_zero, one_smul]
    · exact dif_neg hx'
  refine ⟨F, continuous_iff_continuousAt.2 ?_, fun x => ?_, fun τ x => ?_⟩
  · rintro ⟨τ, x⟩
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      have ho : IsOpenEmbedding (Prod.map id e : ℝ × (ℂ × V) → ℝ × N) :=
        IsOpenEmbedding.id.prodMap he
      refine (ho.continuousAt_iff (x := (τ, q))).1 (Continuous.continuousAt ?_)
      refine Continuous.congr (f := fun q : ℝ × (ℂ × V) =>
        e (Real.exp (q.1 * f q.2.2) • q.2.1, q.2.2)) ?_ fun q => (hF q.1 q.2.1 q.2.2).symm
      exact he.continuous.comp (by fun_prop)
    · have h1 : p x ∉ tsupport f := fun h => hx (hr ▸ hfV h)
      have h2 : ∀ᶠ q : ℝ × N in 𝓝 (τ, x), q.2 = F q := by
        have h3 : IsOpen {q : ℝ × N | p q.2 ∉ tsupport f} :=
          (isClosed_tsupport f).isOpen_compl.preimage
            ((continuous_of_isTube h).1.comp continuous_snd)
        filter_upwards [h3.mem_nhds h1] with q hq
        exact (hF' q.1 (image_eq_zero_of_notMem_tsupport hq)).symm
      exact continuous_snd.continuousAt.congr h2
  · by_cases hx : x ∈ range e
    · obtain ⟨⟨z, v⟩, rfl⟩ := hx
      rw [hF, zero_mul, Real.exp_zero, one_smul]
    · exact dif_neg hx
  · by_cases hx : x ∈ range e
    · obtain ⟨⟨z, v⟩, rfl⟩ := hx
      rw [hF, (hc _ v).1, (hc _ v).2.1, (hc z v).1, (hc z v).2.1, norm_smul, Real.norm_eq_abs,
        Real.abs_exp]
      exact ⟨rfl, rfl⟩
    · have h1 : f (p x) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hr ▸ hfV h)
      rw [hF' τ h1, h1, mul_zero, Real.exp_zero, one_mul]
      exact ⟨rfl, rfl⟩

/-- **Stretching the planes.**  The tubular neighbourhood of a compact surface can be stretched by
any factor. -/
theorem exists_dilation [T2Space X] (hK : IsCompact K) (h : IsTube p r) :
    IsClosed {x : X | ∃ hx : x ∈ N, r ⟨x, hx⟩ ≤ 1} ∧
      ∃ F : ℝ × N → N, Continuous F ∧ (∀ x, F (0, x) = x) ∧
        ∀ τ x, r (F (τ, x)) = Real.exp τ * r x := by
  classical
  have := isCompact_iff_compactSpace.1 hK
  choose V e hV hkV he hr hc using h.exists_chart
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover V fun k => (hV k).mem_nhds (hkV k)
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun k : t => V k)
    (fun k => hV k) fun k _ => by
      obtain ⟨i, hi, hk⟩ := mem_iUnion₂.1 (ht ▸ mem_univ k : k ∈ ⋃ x ∈ t, V x)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hk⟩
  have hsum (k : K) : ∑ i, f i k = 1 :=
    (finsum_eq_sum_of_fintype _).symm.trans (f.sum_eq_one (mem_univ k))
  constructor
  · have e1 : {x : X | ∃ hx : x ∈ N, r ⟨x, hx⟩ ≤ 1} = ⋃ i : t, (fun q => (e i q : X)) ''
        {q | ‖q.1‖ ≤ 1 ∧ (q.2 : K) ∈ tsupport (f i)} := by
      ext x
      constructor
      · rintro ⟨hx, h1⟩
        obtain ⟨i, hi⟩ : ∃ i, f i (p ⟨x, hx⟩) ≠ 0 := by
          by_contra! h0
          have := hsum (p ⟨x, hx⟩)
          simp [h0] at this
        have hi' := subset_tsupport _ (Function.mem_support.2 hi)
        obtain ⟨⟨z, v⟩, hq⟩ := (hr i).superset (hf i hi')
        refine mem_iUnion.2 ⟨i, (z, v), ⟨?_, ?_⟩, congrArg Subtype.val hq⟩
        · rw [← (hc i z v).2.1, hq]
          exact h1
        · rw [← (hc i z v).1, hq]
          exact hi'
      · intro hx
        obtain ⟨i, ⟨z, v⟩, ⟨hz, -⟩, rfl⟩ := mem_iUnion.1 hx
        exact ⟨(e i (z, v)).2, (hc i z v).2.1.trans_le hz⟩
    rw [e1]
    refine (isCompact_iUnion fun i => ?_).isClosed
    refine IsCompact.image ?_ (continuous_subtype_val.comp (he i).continuous)
    have h1 : IsCompact (Subtype.val ⁻¹' tsupport (f i) : Set (V i)) :=
      IsEmbedding.subtypeVal.isInducing.isCompact_preimage' (isClosed_tsupport _).isCompact
        (by rw [Subtype.range_coe]; exact hf i)
    refine ((isCompact_closedBall (0 : ℂ) 1).prod h1).of_isClosed_subset ?_ fun q hq =>
      ⟨mem_closedBall_zero_iff.2 hq.1, hq.2⟩
    exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isClosed_tsupport (f i)).preimage (continuous_subtype_val.comp continuous_snd))
  · have key (s : Finset t) : ∃ F : ℝ × N → N, Continuous F ∧ (∀ x, F (0, x) = x) ∧
        ∀ τ x, p (F (τ, x)) = p x ∧ r (F (τ, x)) = Real.exp (τ * ∑ i ∈ s, f i (p x)) * r x := by
      induction s using Finset.induction with
      | empty => exact ⟨Prod.snd, continuous_snd, fun _ => rfl, fun _ _ => by simp⟩
      | insert i s hi ih =>
        obtain ⟨F, hF, hF0, hF1⟩ := ih
        obtain ⟨G, hG, hG0, hG1⟩ := exists_stretch h (he i) (hr i) (hc i) (f i).continuous (hf i)
        refine ⟨fun q => G (q.1, F q), hG.comp (continuous_fst.prodMk hF), fun x => ?_,
          fun τ x => ?_⟩
        · exact (congrArg (fun y => G (0, y)) (hF0 x)).trans (hG0 x)
        · rw [(hG1 _ _).1, (hG1 _ _).2, (hF1 _ _).1, (hF1 _ _).2, Finset.sum_insert hi, mul_add,
            Real.exp_add, mul_assoc]
          exact ⟨rfl, rfl⟩
    obtain ⟨F, hF, hF0, hF1⟩ := key Finset.univ
    exact ⟨F, hF, hF0, fun τ x => by rw [(hF1 τ x).2, hsum, mul_one]⟩

/-- **The inclusion of an exterior** of a surface in its complement is a homotopy equivalence. -/
theorem exists_homotopyEquiv_compl [T2Space X] (h : IsSurfaceExterior K W) :
    ∃ e : ↥W ≃ₕ ↥Kᶜ, ∀ x, (e x : X) = x := by
  classical
  obtain ⟨hK, N, p, r, hN, rfl⟩ := exists_isTube h
  obtain ⟨hD, F, hF, hF0, hF1⟩ := exists_dilation hK hN
  have hr := (continuous_of_isTube hN).2
  have hpos (x : N) : 0 ≤ r x ∧ ((x : X) ∉ K → 0 < r x) ∧ ((x : X) ∈ K → r x = 0) := by
    obtain ⟨V, e, -, hV, -, he, hc⟩ := hN.exists_chart (p x)
    obtain ⟨⟨z, v⟩, rfl⟩ := he.superset hV
    rw [(hc z v).2.1]
    refine ⟨norm_nonneg z, fun h => norm_pos_iff.2 ?_, fun hx => ?_⟩
    · rintro rfl
      exact h ((hc 0 v).2.2 ▸ v.1.2)
    · obtain ⟨V', e', -, hV', -, -, hc'⟩ := hN.exists_chart ⟨_, hx⟩
      have h1 : e' (0, ⟨_, hV'⟩) = e (z, v) := Subtype.ext (hc' 0 ⟨_, hV'⟩).2.2
      rw [← (hc z v).2.1, ← h1, (hc' 0 _).2.1, norm_zero]
  -- points close to the surface are pushed away from it
  let T : N → ℝ := fun x => max 0 (-Real.log (r x))
  have hT {x : N} (hx : 1 ≤ r x) : T x = 0 := max_eq_left (neg_nonpos.2 (Real.log_nonneg hx))
  let push : ℝ → X → X := fun s x => if hx : x ∈ N then F (s * T ⟨x, hx⟩, ⟨x, hx⟩) else x
  have hpush (s : ℝ) (x : N) : push s x = F (s * T x, x) := dif_pos x.2
  have hW {x : X} (hx : ∀ h : x ∈ N, 1 ≤ r ⟨x, h⟩) (s : ℝ) : push s x = x := by
    by_cases h : x ∈ N
    · exact (hpush s ⟨x, h⟩).trans (by rw [hT (hx h), mul_zero, hF0])
    · exact dif_neg h
  have hzero (x : X) : push 0 x = x := by
    by_cases h : x ∈ N
    · exact (hpush 0 ⟨x, h⟩).trans (by rw [zero_mul, hF0])
    · exact dif_neg h
  have hmem (s : ℝ) {x : X} (hx : x ∉ K) : push s x ∉ K := by
    by_cases h : x ∈ N
    · rw [show push s x = F (s * T ⟨x, h⟩, ⟨x, h⟩) from hpush s ⟨x, h⟩]
      refine fun hK => absurd ((hpos _).2.2 hK) ?_
      rw [hF1]
      exact (mul_pos (Real.exp_pos _) ((hpos ⟨x, h⟩).2.1 hx)).ne'
    · rwa [show push s x = x from dif_neg h]
  have hone {x : X} (hx : x ∉ K) (h' : push 1 x ∈ N) : 1 ≤ r ⟨push 1 x, h'⟩ := by
    by_cases h : x ∈ N
    · have h1 := (hpos ⟨x, h⟩).2.1 hx
      have e1 : (⟨push 1 x, h'⟩ : N) = F (T ⟨x, h⟩, ⟨x, h⟩) :=
        Subtype.ext ((hpush 1 ⟨x, h⟩).trans (by rw [one_mul]))
      rw [e1, hF1]
      calc (1 : ℝ) = Real.exp (-Real.log (r ⟨x, h⟩)) * r ⟨x, h⟩ := by
            rw [Real.exp_neg, Real.exp_log h1, inv_mul_cancel₀ h1.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_max_right _ _)) h1.le
    · rw [show push 1 x = x from dif_neg h] at h'
      exact absurd h' h
  have hcont : Continuous fun q : ℝ × ↥Kᶜ => push q.1 q.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
    refine ContinuousAt.comp (g := fun q : ℝ × X => push q.1 q.2)
      (f := fun q : ℝ × ↥Kᶜ => (q.1, (q.2 : X))) ?_ (by fun_prop)
    by_cases h : (x : X) ∈ N
    · have ho : IsOpenEmbedding (Prod.map id Subtype.val : ℝ × N → ℝ × X) :=
        IsOpenEmbedding.id.prodMap hN.isOpen.isOpenEmbedding_subtypeVal
      refine (ho.continuousAt_iff (x := (s, ⟨x, h⟩))).1 ?_
      have h1 : ContinuousAt (fun q : ℝ × N => (F (q.1 * T q.2, q.2) : X)) (s, ⟨x, h⟩) := by
        refine (continuous_subtype_val.comp hF).continuousAt.comp ?_
        refine ContinuousAt.prodMk (continuousAt_fst.mul ?_) continuousAt_snd
        exact continuousAt_const.max ((ContinuousAt.log (f := fun q : ℝ × N => r q.2)
          (hr.comp continuous_snd).continuousAt ((hpos ⟨x, h⟩).2.1 x.2).ne').neg)
      exact h1.congr (.of_forall fun q => (hpush q.1 q.2).symm)
    · have h1 : ∀ᶠ q : ℝ × X in 𝓝 (s, (x : X)), q.2 = push q.1 q.2 := by
        filter_upwards [(hD.isOpen_compl.preimage continuous_snd).mem_nhds
          (show (x : X) ∉ {x : X | ∃ hx : x ∈ N, r ⟨x, hx⟩ ≤ 1} from fun hx => h hx.1)] with q hq
        exact (hW (fun hqN => (not_le.1 fun h2 => hq ⟨hqN, h2⟩).le) q.1).symm
      exact continuousAt_snd.congr h1
  have hWK {x : X} (hx : ∀ h : x ∈ N, 1 ≤ r ⟨x, h⟩) : x ∉ K := fun hxK => by
    obtain ⟨V, e, -, hV, -, -, hc⟩ := hN.exists_chart ⟨x, hxK⟩
    have h1 : x ∈ N := by
      have := (e (0, ⟨_, hV⟩)).2
      rwa [(hc 0 ⟨_, hV⟩).2.2] at this
    have := hx h1
    rw [(hpos ⟨x, h1⟩).2.2 hxK] at this
    norm_num at this
  let i : C(↥{x | ∀ h : x ∈ N, 1 ≤ r ⟨x, h⟩}, ↥Kᶜ) := ⟨fun x => ⟨x, hWK x.2⟩, by fun_prop⟩
  let j : C(↥Kᶜ, ↥{x | ∀ h : x ∈ N, 1 ≤ r ⟨x, h⟩}) := ⟨fun x => ⟨push 1 x, hone x.2⟩,
    (hcont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have e1 : j.comp i = .id _ := ContinuousMap.ext fun x => Subtype.ext (hW x.2 1)
  refine ⟨⟨i, j, e1 ▸ .refl _, .symm ⟨⟨⟨fun q => ⟨push q.1 q.2, hmem _ q.2.2⟩, ?_⟩, ?_, ?_⟩⟩⟩,
    fun x => rfl⟩
  · exact (hcont.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _
  · exact fun x => Subtype.ext (hzero x)
  · exact fun x => rfl

/-- The exteriors of surfaces are closed. -/
theorem isClosed_of_isSurfaceExterior (h : IsSurfaceExterior K W) : IsClosed W := by
  obtain ⟨-, N, p, ρ, hN, rfl⟩ := exists_isTube h
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨hxN, hx⟩ := hx
  obtain ⟨V, e, -, hV, he, hr, hc⟩ := hN.exists_chart (p ⟨x, hxN⟩)
  obtain ⟨⟨z, v⟩, hz⟩ := hr.superset hV
  have hopen : IsOpen (Subtype.val '' (e '' {q | ‖q.1‖ < 1})) :=
    hN.isOpen.isOpenMap_subtype_val _ (he.isOpenMap _
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const))
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨_, ⟨(z, v), ?_, hz⟩, rfl⟩) ?_
  · rw [mem_ofPred_eq, ← (hc z v).2.1, hz]
    exact hx
  · rintro _ ⟨_, ⟨⟨w, u⟩, hw, rfl⟩, rfl⟩ h
    have h1 := h (e (w, u)).2
    rw [Subtype.coe_eta, (hc w u).2.1] at h1
    exact absurd hw (not_lt.2 h1)

variable {ι : Type*} {U : Set (EuclideanSpace ℝ (Fin 4))}
  {ρ : ι → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))}

/-- **The complement of a surface without thin tori has the homotopy type of an exterior.**  The set
`U` is the complement of the surface, or homotopy equivalent to it, like its part in the open ball
for a surface in the closed ball. -/
theorem nonempty_homotopyEquiv_exterior [T2Space X] [Finite ι] (hρ : ∀ i, IsRim (ρ i) U)
    (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target) (e : ↥U ≃ₕ ↥Kᶜ)
    (h : IsSurfaceExterior K W) : Nonempty (↥(exterior U ρ) ≃ₕ ↥W) := by
  obtain ⟨a, -⟩ := Knot.AlexanderOne.Rim.nonempty_homotopyEquiv_exterior hρ hd
  obtain ⟨b, -⟩ := exists_homotopyEquiv_compl h
  exact ⟨a.trans (e.trans b.symm)⟩

/-- **The complement of a surface without thin tori is no exterior of a surface.**  It is not
closed: the surface leaves the tori, and it belongs to the closure there. -/
theorem not_isSurfaceExterior_exterior [Nonempty ι] (hρ : ∀ i, IsRim (ρ i) U)
    (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target)
    (K : Set (EuclideanSpace ℝ (Fin 4))) : ¬ IsSurfaceExterior K (exterior U ρ) := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  let γ : ℝ → Coords := fun t => (EuclideanSpace.single 0 1, 3, t)
  have hγ : ∀ t, γ t ∈ rimDomain := fun t => by
    simp only [γ, rimDomain, mem_ofPred_eq, PiLp.norm_single, norm_one]
    norm_num
  have hcont : Continuous fun t => ρ i (γ t) :=
    (ρ i).continuousOn.comp_continuous (by fun_prop) fun t => (hρ i).source_eq.symm ▸ hγ t
  have hset : (fun t => ρ i (γ t)) ⁻¹' exterior U ρ = {0}ᶜ := by
    ext t
    refine ⟨?_, fun ht => ?_⟩
    · rintro ⟨hU, -⟩ rfl
      exact ((hρ i).mem_iff _ (hγ 0)).1 hU ⟨by simp [γ], rfl⟩
    · exact apply_mem_exterior hρ hd (hγ t) (fun h0 => ht h0.2)
        (rimFun_nonneg_of_le (.inr (.inl (by norm_num [γ]))))
  have h1 := (isClosed_of_isSurfaceExterior h).preimage hcont
  rw [hset, isClosed_compl_iff] at h1
  exact not_isOpen_singleton (0 : ℝ) h1

end Published3.Links.RimExterior
