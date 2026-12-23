/-
The number of double points of a generic cut curve, modulo two, from the ends of its pieces.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.ChordCrossing.TieSum

/-!
# The double points of a cut curve

A generically immersed closed curve is cut into simple pieces in the faces.  After the cut points
are pushed slightly along their edges its number of double points is congruent modulo `2` to the
order parity of the ends plus the number of pieces running upwards, that is to the parity of the
crossings of straight pieces with these ends.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_orderParity_eq_ncard_doublePoints`.
-/

open scoped Manifold ContDiff Topology
open Set Classical

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}
  {o : Manifold.Orientation (𝓡∂ 2) S} {γ : ℝ → S} {m : ℕ} {t : ℕ → ℝ} {f : ℕ → F}
  {a b : ℕ → Fin 3} {y : ℕ → ℝ → Fin 3 → ℝ}

/-- The meetings of two pieces in one face. -/
private def pieceMeetings (t : ℕ → ℝ) (f : ℕ → F) (y : ℕ → ℝ → Fin 3 → ℝ) (i j : ℕ) :
    Set (ℝ × ℝ) :=
  if f i = f j then
    (fun z : ℝ × ℝ => (t i + z.1 * (t (i + 1) - t i), t j + z.2 * (t (j + 1) - t j))) ''
      arcMeetings (fun θ => y i (t i + θ * (t (i + 1) - t i)))
        (fun θ => y j (t j + θ * (t (j + 1) - t j)))
  else ∅

/-- The meetings of two pieces, modulo `2`. -/
private theorem IsLiftedLoop.ncard_pieceMeetings (h : lam.IsLiftedLoop γ m t f a b y)
    (hs : lam.IsSmooth (𝓡∂ 2) o) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hind : ∀ s ∈ Ico (t 0) (t 0 + 1), ∀ s' ∈ Ico (t 0) (t 0 + 1), s ≠ s' → γ s = γ s' →
      LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s' (1 : ℝ) : EuclideanSpace ℝ (Fin 2))])
    (hpos : ∀ j < m, ∀ s ∈ Ioo (t j) (t (j + 1)), ∀ k, 0 < y j s k)
    (hown : ∀ j < m, rangeEnd f a b (entryPos t a y) j 0 ≠ rangeEnd f a b (entryPos t a y) j 1)
    {ε : ℝ}
    (hkeep : ∀ x x' : ℕ × Fin 2, x.1 < m → x'.1 < m →
      rangeEnd f a b (entryPos t a y) x.1 x.2 ≠ rangeEnd f a b (entryPos t a y) x'.1 x'.2 →
      endLT (rangeEnd f a b (pushedPos m (entryPos t a y) ε) x.1 x.2)
          (rangeEnd f a b (pushedPos m (entryPos t a y) ε) x'.1 x'.2) =
        endLT (rangeEnd f a b (entryPos t a y) x.1 x.2)
          (rangeEnd f a b (entryPos t a y) x'.1 x'.2))
    {i j : ℕ} (hij : i < j) (hj : j < m) :
    (pieceMeetings t f y i j).Finite ∧ ((pieceMeetings t f y i j).ncard : ZMod 2) =
      ∑ k, ∑ l, (endLT (rangeEnd f a b (pushedPos m (entryPos t a y) ε) i k)
          (rangeEnd f a b (pushedPos m (entryPos t a y) ε) j l) +
        tieExcess m t f a b y ε (i, k) (j, l)) := by
  have hi : i < m := hij.trans hj
  by_cases hf : f i = f j
  swap
  · rw [pieceMeetings, if_neg hf]
    refine ⟨finite_empty, ?_⟩
    rw [ncard_empty, Nat.cast_zero]
    refine (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_).symm
    have hne : ∀ σ : ℕ → ℝ, (rangeEnd f a b σ i k).1.1 ≠ (rangeEnd f a b σ j l).1.1 := fun σ => by
      rwa [IsLiftedLoop.end_face, IsLiftedLoop.end_face]
    rw [tieExcess, if_neg fun e => hne _ (congrArg (fun p : PieceEnd F => p.1.1) e), endLT,
      if_neg fun e => hne _ e.1, add_zero]
  rw [pieceMeetings, if_pos hf]
  have hmono : Monotone t := monotone_nat_of_le_succ fun q => (h.lt q).le
  have hrange : ∀ q < m, ∀ θ ∈ Icc (0 : ℝ) 1,
      t q + θ * (t (q + 1) - t q) ∈ Icc (t q) (t (q + 1)) := by
    intro q _ θ hθ
    have h1 := h.lt q
    constructor <;> nlinarith [hθ.1, hθ.2]
  have hIoo : ∀ q < m, ∀ θ ∈ Ioo (0 : ℝ) 1,
      t q + θ * (t (q + 1) - t q) ∈ Ioo (t q) (t (q + 1)) := by
    intro q _ θ hθ
    have h1 := h.lt q
    constructor <;> nlinarith [hθ.1, hθ.2]
  set u : ℕ → ℝ → Fin 3 → ℝ := fun q θ => y q (t q + θ * (t (q + 1) - t q)) with hu
  let p : ℕ → Fin 2 → Fin 3 × ℝ := fun q k =>
    ((rangeEnd f a b (entryPos t a y) q k).1.2, (rangeEnd f a b (entryPos t a y) q k).2)
  have harc : ∀ q < m, IsTriangleArc (u q) (p q 0) (p q 1) := by
    intro q hq
    refine ⟨(h.continuousOn q).comp (by fun_prop) (hrange q hq), fun θ hθ =>
      (h.lift q _ (hrange q hq θ hθ)).1, fun θ hθ => hpos q hq _ (hIoo q hq θ hθ), ?_, ?_,
      h.end_mem (q, 0), h.end_mem (q, 1)⟩
    · simpa [hu, p, rangeEnd] using h.start_eq q
    · simpa [hu, p, rangeEnd] using h.stop_eq q
  have hder : ∀ q < m, ∀ k, HasDerivWithinAt (fun θ => u q (if k = 0 then θ else 1 - θ))
      (inVelocity t y (q, k)) (Icc 0 1) 0 := by
    intro q hq k
    have h1 : HasDerivWithinAt
        (fun θ : ℝ => t q + (if k = 0 then θ else 1 - θ) * (t (q + 1) - t q))
        (if k = 0 then t (q + 1) - t q else t q - t (q + 1)) (Icc 0 1) 0 := by
      split_ifs
      · simpa using (((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).mul_const
          (t (q + 1) - t q)).const_add (t q))
      · simpa using ((((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).const_sub 1).mul_const
          (t (q + 1) - t q)).const_add (t q))
    have hm : pieceTime t (q, k) ∈ Icc (t q) (t (q + 1)) := by
      unfold pieceTime
      split_ifs
      exacts [⟨le_rfl, (h.lt q).le⟩, ⟨(h.lt q).le, le_rfl⟩]
    refine (h.isLiftVelocity hs hγ q hm).1.scomp_of_eq 0 h1 (fun θ hθ => hrange q hq _ ?_) ?_
    · split_ifs
      exacts [hθ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩]
    · unfold pieceTime
      split_ifs <;> ring
  have hne : ∀ q < m, p q 0 ≠ p q 1 := by
    intro q hq he
    refine hown q hq (Prod.ext (Prod.ext ?_ (congrArg Prod.fst he)) (congrArg Prod.snd he :))
    rw [IsLiftedLoop.end_face, IsLiftedLoop.end_face]
  have hdiff : ∀ q < m, ∀ θ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (u q) ((t (q + 1) - t q) • derivWithin (y q) (Icc (t q) (t (q + 1)))
        (t q + θ * (t (q + 1) - t q))) θ := by
    intro q hq θ hθ
    have h1 : HasDerivAt (fun θ : ℝ => t q + θ * (t (q + 1) - t q)) (t (q + 1) - t q) θ := by
      simpa using ((hasDerivAt_id θ).mul_const (t (q + 1) - t q)).const_add (t q)
    exact (((h.isLiftVelocity hs hγ q (Ioo_subset_Icc_self (hIoo q hq θ hθ))).1.hasDerivAt
      (Icc_mem_nhds (hIoo q hq θ hθ).1 (hIoo q hq θ hθ).2)).scomp θ h1)
  have hper : ∀ q < m, ∀ s ∈ Ioo (t q) (t (q + 1)), s ∈ Ico (t 0) (t 0 + 1) := fun q hq s hs' =>
    ⟨(hmono (Nat.zero_le q)).trans hs'.1.le,
      hs'.2.trans_le (h.t_m ▸ hmono (show q + 1 ≤ m by omega))⟩
  have htr : IsArcTransversal (u i) (u j) := by
    intro θ hθ θ' hθ' he
    refine ⟨_, _, hdiff i hi θ hθ, hdiff j hj θ' hθ', linearIndependent_of_sideDet_ne_zero ?_⟩
    rw [sideDet_smul]
    refine mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (h.lt i).ne') (sub_ne_zero.2 (h.lt j).ne')) ?_
    have hv := (h.isLiftVelocity hs hγ i (Ioo_subset_Icc_self (hIoo i hi θ hθ))).2
    have hv' := (h.isLiftVelocity hs hγ j (Ioo_subset_Icc_self (hIoo j hj θ' hθ'))).2
    simp only [hu] at he
    rw [← hf, ← he] at hv'
    obtain ⟨hm, h1⟩ := h.lift i _ (Ioo_subset_Icc_self (hIoo i hi θ hθ))
    obtain ⟨hm', h2⟩ := h.lift j _ (Ioo_subset_Icc_self (hIoo j hj θ' hθ'))
    simp only [← hf, ← he] at h2
    refine hs.sideDet_ne_zero hm (hγ.mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)) hv hv' (hind _ (hper i hi _ (hIoo i hi θ hθ)) _
        (hper j hj _ (hIoo j hj θ' hθ')) ?_ (h1.symm.trans h2))
    exact ((hIoo i hi θ hθ).2.trans_le ((hmono (show i + 1 ≤ j by omega)).trans
      (hIoo j hj θ' hθ').1.le)).ne
  have hP : ∀ k l, (p i k = p j l ↔ rangeEnd f a b (entryPos t a y) i k =
      rangeEnd f a b (entryPos t a y) j l) := by
    intro k l
    refine ⟨fun he => Prod.ext (Prod.ext ?_ (congrArg Prod.fst he)) (congrArg Prod.snd he :),
      fun he => by simp only [p, he]⟩
    rw [IsLiftedLoop.end_face, IsLiftedLoop.end_face, hf]
  have hindc : ∀ c d, c < m → d < m → c ≠ d → γ (t c) = γ (t d) → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (t c) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (t d) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))] := by
    have hst : StrictMono t := strictMono_nat_of_lt_succ h.lt
    exact fun c d hc hd hcd => hind _ ⟨hst.monotone (Nat.zero_le c), h.t_m ▸ hst hc⟩ _
      ⟨hst.monotone (Nat.zero_le d), h.t_m ▸ hst hd⟩ (hst.injective.ne hcd)
  obtain ⟨hfin, hcount⟩ := ncard_arcMeetings_eq_sum_tieBit (f i) (harc i hi) (harc j hj)
    (hne i hi) (hne j hj) htr (hder i hi) (hder j hj) fun k l he =>
      h.sideDet_inVelocity_ne_zero hs hγ hindc (x := (i, k)) (x' := (j, l)) hi hj
        (fun e => hij.ne (congrArg Prod.fst e)) ((hP k l).1 he)
  refine ⟨hfin.image _, ?_⟩
  rw [ncard_image_of_injective, hcount]
  swap
  · intro z z' he
    simp only [Prod.mk.injEq, add_right_inj] at he
    exact Prod.ext (mul_right_cancel₀ (sub_ne_zero.2 (h.lt i).ne') he.1)
      (mul_right_cancel₀ (sub_ne_zero.2 (h.lt j).ne') he.2)
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  unfold tieBit tieExcess
  by_cases he : p i k = p j l
  · rw [if_pos he, if_pos ((hP k l).1 he), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rw [if_neg he, if_neg fun e => he ((hP k l).2 e), add_zero,
      hkeep (i, k) (j, l) hi hj fun e => he ((hP k l).2 e)]
    congr 1
    · exact Prod.ext (Prod.ext (IsLiftedLoop.end_face i k _).symm rfl) rfl
    · exact Prod.ext (Prod.ext (hf.trans (IsLiftedLoop.end_face j l _).symm) rfl) rfl

/-- **The double points of a generic cut curve, modulo `2`.**  For a generically immersed closed
curve cut into simple pieces, inside the faces except for their ends, there are positions of the
cut points which give different ends, compare unequal ends as the true positions do, and whose
order parity plus the number of upward pieces is congruent to the number of double points. -/
theorem IsSmooth.exists_orderParity_eq_ncard_doublePoints (hs : lam.IsSmooth (𝓡∂ 2) o)
    {β : C(AddCircle (1 : ℝ), S)} (hβ : IsGenericLoop (𝓡∂ 2) β)
    (hγβ : ∀ s : ℝ, γ s = β (s : AddCircle (1 : ℝ))) (h : lam.IsLiftedLoop γ m t f a b y)
    (hinj : ∀ j < m, InjOn (y j) (Icc (t j) (t (j + 1))))
    (hpos : ∀ j < m, ∀ s ∈ Ioo (t j) (t (j + 1)), ∀ k, 0 < y j s k) :
    ∃ σ : ℕ → ℝ, σ m = σ 0 ∧ (∀ j, σ j ∈ Ioo (0 : ℝ) 1) ∧
      (ends ((List.range m).map fun j => ((f j, a j, b j), σ j))).Nodup ∧
      (∀ i < m, ∀ j < m, ∀ k l,
        rangeEnd f a b (fun q => y q (t q) (a q + 1)) i k ≠
          rangeEnd f a b (fun q => y q (t q) (a q + 1)) j l →
        endLT (rangeEnd f a b σ i k) (rangeEnd f a b σ j l) =
          endLT (rangeEnd f a b (fun q => y q (t q) (a q + 1)) i k)
            (rangeEnd f a b (fun q => y q (t q) (a q + 1)) j l)) ∧
      ({p | ∃ u v, u ≠ v ∧ β u = p ∧ β v = p}.ncard : ZMod 2) =
        orderParity (ends ((List.range m).map fun j => ((f j, a j, b j), σ j))) +
          ∑ j ∈ Finset.range m, endLT (rangeEnd f a b σ j 0) (rangeEnd f a b σ j 1) := by
  obtain ⟨hsmooth, -, htriple, hindep⟩ := hβ
  have hγ' : γ = fun s : ℝ => β (s : AddCircle (1 : ℝ)) := funext hγβ
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ := hγ' ▸ hsmooth
  set J := Ico (t 0) (t 0 + 1) with hJ
  have hcoe : ∀ s ∈ J, ∀ s' ∈ J, (s : AddCircle (1 : ℝ)) = (s' : AddCircle (1 : ℝ)) → s = s' :=
    fun s hs' s' hs'' => (AddCircle.coe_eq_coe_iff_of_mem_Ico hs' hs'').1
  have hind : ∀ s ∈ J, ∀ s' ∈ J, s ≠ s' → γ s = γ s' → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s' (1 : ℝ) : EuclideanSpace ℝ (Fin 2))] := by
    intro s hs' s' hs'' hne he
    rw [hγβ, hγβ] at he
    rw [hγ']
    exact hindep s s' (fun e => hne (hcoe s hs' s' hs'' e)) he
  have hmono : StrictMono t := strictMono_nat_of_lt_succ h.lt
  have hcutJ : ∀ c < m, t c ∈ J :=
    fun c hc => ⟨hmono.monotone (Nat.zero_le c), h.t_m ▸ hmono hc⟩
  have hindc : ∀ c d, c < m → d < m → c ≠ d → γ (t c) = γ (t d) → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (t c) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (t d) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))] :=
    fun c d hc hd hcd => hind _ (hcutJ c hc) _ (hcutJ d hd) (hmono.injective.ne hcd)
  have hown : ∀ j < m,
      rangeEnd f a b (entryPos t a y) j 0 ≠ rangeEnd f a b (entryPos t a y) j 1 := by
    intro j hj he
    refine (h.lt j).ne (hinj j hj ⟨le_rfl, (h.lt j).le⟩ ⟨(h.lt j).le, le_rfl⟩ ?_)
    rw [h.start_eq, h.stop_eq]
    simp only [rangeEnd, if_pos, one_ne_zero, if_false, Prod.mk.injEq] at he
    rw [he.1.2, he.2]
  obtain ⟨ε, hε, hmem, hkeep, hsep⟩ := h.exists_pushedPos
  refine ⟨pushedPos m (entryPos t a y) ε, by simp [pushedPos], hmem, ?_,
    fun i hi j hj k l hne => hkeep (i, k) (j, l) hi hj hne, ?_⟩
  · refine nodup_ends_range (by simp [pushedPos]) fun i hi j hj k l he => ?_
    exact Prod.mk.injEq _ _ _ _ ▸ hsep (i, k) (j, l) hi hj he
  -- the pairs of times of the double points
  set T : Set (ℝ × ℝ) := {z | z.1 ∈ J ∧ z.2 ∈ J ∧ z.1 < z.2 ∧ γ z.1 = γ z.2} with hT
  have hTim : (fun z : ℝ × ℝ => γ z.1) '' T = {p | ∃ u v, u ≠ v ∧ β u = p ∧ β v = p} := by
    ext p
    constructor
    · rintro ⟨⟨s, s'⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact ⟨_, _, fun e => h3.ne (hcoe s h1 s' h2 e), (hγβ s).symm,
        ((hγβ s').symm.trans h4.symm)⟩
    · rintro ⟨u, v, huv, hu, hv⟩
      have hrep : ∀ w : AddCircle (1 : ℝ), ∃ s ∈ J, (s : AddCircle (1 : ℝ)) = w := fun w =>
        ⟨_, (AddCircle.equivIco 1 (t 0) w).2, AddCircle.coe_equivIco⟩
      obtain ⟨s, hs1, rfl⟩ := hrep u
      obtain ⟨s', hs2, rfl⟩ := hrep v
      rw [← hγβ] at hu hv
      rcases (ne_of_apply_ne _ huv).lt_or_gt with h1 | h1
      · exact ⟨(s, s'), ⟨hs1, hs2, h1, hu.trans hv.symm⟩, hu⟩
      · exact ⟨(s', s), ⟨hs2, hs1, h1, hv.trans hu.symm⟩, hv⟩
  have hTinj : InjOn (fun z : ℝ × ℝ => γ z.1) T := by
    rintro ⟨s, s'⟩ ⟨h1, h2, h3, h4⟩ ⟨r, r'⟩ ⟨k1, k2, k3, k4⟩ (he : γ s = γ r)
    simp only at h1 h2 h3 h4 k1 k2 k3 k4
    have three : ∀ x ∈ J, ∀ x' ∈ J, ∀ x'' ∈ J, γ x = γ x' → γ x' = γ x'' →
        x = x' ∨ x' = x'' ∨ x = x'' := by
      intro x hx x' hx' x'' hx'' e e'
      rw [hγβ, hγβ] at e e'
      rcases htriple _ _ _ e e' with q | q | q
      exacts [Or.inl (hcoe _ hx _ hx' q), Or.inr (Or.inl (hcoe _ hx' _ hx'' q)),
        Or.inr (Or.inr (hcoe _ hx _ hx'' q))]
    rcases three s h1 r k1 r' k2 he k4 with q | q | q
    · subst q
      rcases three s h1 s' h2 r' k2 h4 (h4.symm.trans k4) with q | q | q
      exacts [absurd q h3.ne, by rw [q], absurd q k3.ne]
    · exact absurd q k3.ne
    · subst q
      rcases three r k1 s h1 s' h2 k4 h4 with q | q | q
      exacts [absurd q k3.ne, absurd q h3.ne, absurd q (k3.trans h3).ne]
  rw [← hTim, hTinj.ncard_image, orderParity_ends_range (by simp [pushedPos])]
  -- their partition
  set Q := (Finset.range m).sigma fun j => Finset.range j with hQ
  set C : Finset (ℝ × ℝ) := (Q.filter fun q => γ (t q.2) = γ (t q.1)).image
    fun q => (t q.2, t q.1) with hC
  let M : (_ : ℕ) × ℕ → Finset (ℝ × ℝ) := fun q =>
    if hfin : (pieceMeetings t f y q.2 q.1).Finite then hfin.toFinset else ∅
  have hmemQ : ∀ q, q ∈ Q ↔ q.1 < m ∧ q.2 < q.1 := by simp [hQ]
  have hpiece := fun (q : (_ : ℕ) × ℕ) (hq : q ∈ Q) =>
    h.ncard_pieceMeetings hs hγ hind hpos hown hkeep ((hmemQ q).1 hq).2 ((hmemQ q).1 hq).1
  have hM : ∀ q ∈ Q, ∀ z, z ∈ M q ↔ z ∈ pieceMeetings t f y q.2 q.1 := fun q hq z => by
    simp only [M, dif_pos (hpiece q hq).1, Finite.mem_toFinset]
  have hMT : ∀ q ∈ Q, ∀ z ∈ M q, z.1 ∈ Ioo (t q.2) (t (q.2 + 1)) ∧
      z.2 ∈ Ioo (t q.1) (t (q.1 + 1)) ∧ γ z.1 = γ z.2 := by
    intro q hq z hz
    rw [hM q hq, pieceMeetings] at hz
    split_ifs at hz with hf
    swap
    · exact hz.elim
    obtain ⟨⟨θ, θ'⟩, ⟨hθ, hθ', he⟩, rfl⟩ := hz
    have h1 := h.lt q.2
    have h2 := h.lt q.1
    simp only at hθ hθ' he ⊢
    have hI : t q.2 + θ * (t (q.2 + 1) - t q.2) ∈ Ioo (t q.2) (t (q.2 + 1)) := by
      constructor <;> nlinarith [hθ.1, hθ.2]
    have hI' : t q.1 + θ' * (t (q.1 + 1) - t q.1) ∈ Ioo (t q.1) (t (q.1 + 1)) := by
      constructor <;> nlinarith [hθ'.1, hθ'.2]
    refine ⟨hI, hI', ?_⟩
    obtain ⟨hm1, e1⟩ := h.lift q.2 _ (Ioo_subset_Icc_self hI)
    obtain ⟨hm2, e2⟩ := h.lift q.1 _ (Ioo_subset_Icc_self hI')
    rw [← e1, ← e2]
    simp only [he, hf]
  have hloc : ∀ n, ∀ s, t 0 ≤ s → s < t n → ∃ j < n, s ∈ Ico (t j) (t (j + 1)) := by
    intro n
    induction n with
    | zero => exact fun s h1 h2 => absurd h2 h1.not_gt
    | succ n ih =>
      intro s h1 h2
      rcases lt_or_ge s (t n) with h3 | h3
      · obtain ⟨j, hj, hj'⟩ := ih s h1 h3
        exact ⟨j, hj.trans (Nat.lt_succ_self n), hj'⟩
      · exact ⟨n, Nat.lt_succ_self n, h3, h2⟩
  have huniq : ∀ {i j : ℕ} {s : ℝ}, s ∈ Ico (t i) (t (i + 1)) → s ∈ Ico (t j) (t (j + 1)) →
      i = j := by
    intro i j s h1 h2
    have e1 : i < j + 1 := hmono.lt_iff_lt.1 (h1.1.trans_lt h2.2)
    have e2 : j < i + 1 := hmono.lt_iff_lt.1 (h2.1.trans_lt h1.2)
    omega
  have hTeq : T = ↑(C ∪ Q.biUnion M) := by
    ext ⟨s, s'⟩
    simp only [Finset.coe_union, mem_union, Finset.mem_coe, Finset.mem_biUnion, hC,
      Finset.mem_image, Finset.mem_filter, Prod.mk.injEq, hT, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨i, hi, hsi⟩ := hloc m s h1.1 (h.t_m ▸ h1.2)
      obtain ⟨j, hj, hsj⟩ := hloc m s' h2.1 (h.t_m ▸ h2.2)
      obtain ⟨hm1, e1⟩ := h.lift i s ⟨hsi.1, hsi.2.le⟩
      obtain ⟨hm2, e2⟩ := h.lift j s' ⟨hsj.1, hsj.2.le⟩
      have hf := e1.trans (h4.trans e2.symm)
      rcases hsi.1.eq_or_lt with hc | hc <;> rcases hsj.1.eq_or_lt with hd | hd
      · refine Or.inl ⟨⟨j, i⟩, ⟨(hmemQ _).2 ⟨hj, hmono.lt_iff_lt.1 (hc ▸ hd ▸ h3)⟩, ?_⟩, hc, hd⟩
        show γ (t i) = γ (t j)
        rw [hc, hd]
        exact h4
      · exfalso
        obtain ⟨-, e⟩ := lam.eq_of_faceMap_eq_of_pos (hpos j hj s' ⟨hd, hsj.2⟩) hf.symm
        have h5 := hpos j hj s' ⟨hd, hsj.2⟩ (a i + 2)
        rw [show y j s' = y i s from congrArg Subtype.val e, ← hc, h.start] at h5
        exact lt_irrefl _ h5
      · exfalso
        obtain ⟨-, e⟩ := lam.eq_of_faceMap_eq_of_pos (hpos i hi s ⟨hc, hsi.2⟩) hf
        have h5 := hpos i hi s ⟨hc, hsi.2⟩ (a j + 2)
        rw [show y i s = y j s' from congrArg Subtype.val e, ← hd, h.start] at h5
        exact lt_irrefl _ h5
      · obtain ⟨efi, e⟩ := lam.eq_of_faceMap_eq_of_pos (hpos i hi s ⟨hc, hsi.2⟩) hf
        have hlt : i < j := by
          have h5 : i < j + 1 := hmono.lt_iff_lt.1 (hsi.1.trans_lt (h3.trans hsj.2))
          refine (Nat.lt_succ_iff.1 h5).lt_of_ne fun hij => ?_
          subst hij
          exact h3.ne (hinj i hi ⟨hsi.1, hsi.2.le⟩ ⟨hsj.1, hsj.2.le⟩ (congrArg Subtype.val e))
        have hq : (⟨j, i⟩ : (_ : ℕ) × ℕ) ∈ Q := (hmemQ _).2 ⟨hj, hlt⟩
        refine Or.inr ⟨⟨j, i⟩, hq, ?_⟩
        rw [hM _ hq, pieceMeetings, if_pos efi]
        have h6 := h.lt i
        have h7 := h.lt j
        refine ⟨((s - t i) / (t (i + 1) - t i), (s' - t j) / (t (j + 1) - t j)),
          ⟨⟨div_pos (sub_pos.2 hc) (sub_pos.2 h6),
            (div_lt_one (sub_pos.2 h6)).2 (by linarith [hsi.2])⟩,
           ⟨div_pos (sub_pos.2 hd) (sub_pos.2 h7),
            (div_lt_one (sub_pos.2 h7)).2 (by linarith [hsj.2])⟩, ?_⟩, ?_⟩ <;>
          simp only [div_mul_cancel₀ _ (sub_pos.2 h6).ne', div_mul_cancel₀ _ (sub_pos.2 h7).ne',
            add_sub_cancel]
        exact congrArg Subtype.val e
    · rintro (⟨q, ⟨hq, he⟩, rfl, rfl⟩ | ⟨q, hq, hz⟩)
      · obtain ⟨h1, h2⟩ := (hmemQ q).1 hq
        exact ⟨hcutJ _ (h2.trans h1), hcutJ _ h1, hmono h2, he⟩
      · obtain ⟨h1, h2⟩ := (hmemQ q).1 hq
        obtain ⟨k1, k2, k3⟩ := hMT q hq _ hz
        simp only at k1 k2 k3
        refine ⟨⟨(hmono.monotone (Nat.zero_le _)).trans k1.1.le, k1.2.trans_le (h.t_m ▸
          hmono.monotone (show q.2 + 1 ≤ m by omega))⟩,
          ⟨(hmono.monotone (Nat.zero_le _)).trans k2.1.le, k2.2.trans_le (h.t_m ▸
          hmono.monotone (show q.1 + 1 ≤ m by omega))⟩, ?_, k3⟩
        exact k1.2.trans_le ((hmono.monotone (show q.2 + 1 ≤ q.1 by omega)).trans k2.1.le)
  have hdisj : Disjoint C (Q.biUnion M) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [hC, Finset.mem_image, Finset.mem_filter] at hz
    obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hz
    obtain ⟨q', hq', hz'⟩ := Finset.mem_biUnion.1 hz'
    obtain ⟨h1, -, -⟩ := hMT q' hq' _ hz'
    have e := huniq (i := q.2) (j := q'.2) ⟨le_rfl, h.lt _⟩ ⟨h1.1.le, h1.2⟩
    simp only [e] at h1
    exact lt_irrefl _ h1.1
  have hpd : (Q : Set ((_ : ℕ) × ℕ)).PairwiseDisjoint M := by
    intro q hq q' hq' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨a1, a2, -⟩ := hMT q hq _ hz
    obtain ⟨b1, b2, -⟩ := hMT q' hq' _ hz'
    exact hne (Sigma.ext (huniq ⟨a2.1.le, a2.2⟩ ⟨b2.1.le, b2.2⟩)
      (heq_of_eq (huniq ⟨a1.1.le, a1.2⟩ ⟨b1.1.le, b1.2⟩)))
  have hCcard : C.card = (Q.filter fun q => γ (t q.2) = γ (t q.1)).card :=
    Finset.card_image_of_injective _ fun q q' e => Sigma.ext
      (hmono.injective (congrArg Prod.snd e)) (heq_of_eq (hmono.injective (congrArg Prod.fst e)))
  have hMcard : ∀ q ∈ Q, ((M q).card : ZMod 2) = ∑ k, ∑ l,
      (endLT (rangeEnd f a b (pushedPos m (entryPos t a y) ε) q.2 k)
          (rangeEnd f a b (pushedPos m (entryPos t a y) ε) q.1 l) +
        tieExcess m t f a b y ε (q.2, k) (q.1, l)) := by
    intro q hq
    rw [← (hpiece q hq).2, ncard_eq_toFinset_card _ (hpiece q hq).1]
    simp only [M, dif_pos (hpiece q hq).1]
  rw [hTeq, ncard_coe_finset, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpd,
    hCcard, Nat.cast_add, Nat.cast_sum, Finset.natCast_card_filter, Finset.sum_congr rfl hMcard,
    hQ, Finset.sum_sigma, Finset.sum_sigma]
  simp only [Finset.sum_add_distrib]
  rw [h.sum_tieExcess hs hγ hindc hε hown]
  generalize (∑ d ∈ Finset.range m, ∑ c ∈ Finset.range d,
    if γ (t c) = γ (t d) then (1 : ZMod 2) else 0) = c₀
  generalize (∑ j ∈ Finset.range m, endLT _ _) = c₁
  generalize (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, ∑ k : Fin 2, ∑ l : Fin 2,
    endLT _ _) = c₂
  revert c₀ c₁ c₂
  decide

end Surface.IdealTriangulation
