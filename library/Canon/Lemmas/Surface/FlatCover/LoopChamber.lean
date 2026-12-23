/-
The chambers inside bigons and quadrilaterals of leaf segments.
-/
import Canon.Lemmas.Surface.FlatCover.Chamber
import Canon.Lemmas.Surface.FlatCover.Parity.Rim
import Canon.Lemmas.Surface.FlatCover.Injective
import Canon.Lemmas.Surface.FlatCover.Parity.Compact

/-!
# Chambers inside loops of segments

A finite cycle of horizontal and vertical segments has a side function; where it differs from
its value outside a compact set is the inside. When the vertical segments are simple and disjoint
and no other segment meets them in an inner point, the inside is a chamber whose sides are the
vertical segments, each turned so that the inside is on its right.

## Main results

* `Surface.FlatCover.exists_chamber_of_cycle`: the chamber of a cycle.
* `Surface.FlatCover.exists_chamber_bigon`, `exists_chamber_quadrilateral`: the chambers inside
  simple bigons and quadrilaterals.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {X : Type*} [TopologicalSpace X] [T2Space X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X}

/-- **The chamber of a cycle.** The inside of a side function is a chamber, its sides the
vertical pieces `s k`, kept where the value on the right is not the outer one and reversed where
it is. -/
theorem exists_chamber_of_cycle {ι : Type*} {κ : Type} [Finite κ] {g : ι → ℝ → X} {a : ι → ℝ}
    (hP : D.IsPieces g a) {f : X → ℤˣ} (hf : D.IsSideOn g a f univ) {K : Set X} {v : ℤˣ}
    (hK : IsCompact K) (hv : ∀ x ∉ K, f x = v) (s : κ → ι)
    (hH : ∀ i, i ∉ range s → D.IsHSeg (g i) (Icc 0 (a i)))
    (hends : ∀ i, ∀ t ∈ ({0, a i} : Set ℝ), ∃ k, g i t = g (s k) 0 ∨ g i t = g (s k) (a (s k)))
    (hinj : ∀ k l, ∀ y ∈ Icc 0 (a (s k)), ∀ y' ∈ Icc 0 (a (s l)),
      g (s k) y = g (s l) y' → k = l ∧ y = y')
    (F : κ → ℂ → X) {w : ℝ} (hw : 0 < w)
    (hF : ∀ k, IsNatural D.charts (F k) {z | |z.re| < w ∧ z.im ∈ Ioo (-w) (a (s k) + w)})
    (hFg : ∀ k, ∀ y ∈ Icc 0 (a (s k)), F k (y * I) = g (s k) y) (R : κ → ℤˣ)
    (hR : ∀ k, ∀ x y : ℝ, x ≠ 0 → |x| < w → y ∈ Ioo 0 (a (s k)) →
      F k (x + y * I) ∉ pieceSet g a ∧ f (F k (x + y * I)) = if 0 < x then R k else -R k) :
    ∃ (C : Chamber D) (e : κ ≃ C.ι), C.width = w ∧ Disjoint C.inner (pieceSet g a) ∧
      (∀ k, C.len (e k) = a (s k) ∧
        (∀ y ∈ Icc 0 (a (s k)), C.side (e k) (y * I) =
          if R k = v then g (s k) (a (s k) - y) else g (s k) y) ∧
        ∀ x y : ℝ, x ≠ 0 → |x| < w → y ∈ Ioo 0 (a (s k)) →
          C.side (e k) (x + y * I) ∉ pieceSet g a) ∧
      ∀ c ∈ C.corners, ∃ k, c = C.side (e k) 0 ∨ c = C.side (e k) (C.len (e k) * I) := by
  classical
  -- turn a strip so that the inside is on its right
  let τ : κ → ℤˣ := fun k => if R k = v then -1 else 1
  let o : κ → ℂ := fun k => if R k = v then (a (s k) : ℂ) * I else 0
  let side : κ → ℂ → X := fun k z => F k (((τ k : ℤ) : ℂ) * z + o k)
  -- the parameter on the segment of a parameter on the side
  let π : κ → ℝ → ℝ := fun k y => if R k = v then a (s k) - y else y
  have hπ : ∀ k y, y ∈ Icc 0 (a (s k)) → π k y ∈ Icc 0 (a (s k)) := fun k y hy => by
    by_cases h : R k = v <;> simp only [π, h, if_true, if_false] <;>
      exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have hπ' : ∀ k y, y ∈ Ioo 0 (a (s k)) → π k y ∈ Ioo 0 (a (s k)) := fun k y hy => by
    by_cases h : R k = v <;> simp only [π, h, if_true, if_false] <;>
      exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
  have hside : ∀ (k : κ) (x y : ℝ),
      side k (x + y * I) = F k ((((τ k : ℤ) : ℝ) * x : ℝ) + (π k y : ℝ) * I) := fun k x y => by
    simp only [side]
    congr 1
    by_cases h : R k = v <;> simp only [τ, o, π, h, if_true, if_false] <;> push_cast <;> ring
  have hside0 : ∀ (k : κ) (y : ℝ), y ∈ Icc 0 (a (s k)) →
      side k (y * I) = g (s k) (π k y) := fun k y hy => by
    have := hside k 0 y
    simp only [ofReal_zero, zero_add, mul_zero] at this
    rw [this, hFg k _ (hπ k y hy)]
  have hoff : ∀ k, ∀ x y : ℝ, x ≠ 0 → |x| < w → y ∈ Ioo 0 (a (s k)) →
      side k (x + y * I) ∉ pieceSet g a ∧
        f (side k (x + y * I)) = if 0 < x then -v else v := fun k x y hx hxw hy => by
    rw [hside]
    by_cases h : R k = v
    · obtain ⟨h1, h2⟩ := hR k (((τ k : ℤ) : ℝ) * x) (π k y) (by simp [τ, h, hx])
        (by simpa [τ, h] using hxw) (hπ' k y hy)
      refine ⟨h1, h2.trans ?_⟩
      rcases lt_or_gt_of_ne hx with hn | hp
      · simp [τ, h, hn, hn.not_gt]
      · simp [τ, h, hp, hp.le]
    · have hRv : R k = -v := Int.units_ne_iff_eq_neg.1 h
      obtain ⟨h1, h2⟩ := hR k (((τ k : ℤ) : ℝ) * x) (π k y) (by simp [τ, h, hx])
        (by simpa [τ, h] using hxw) (hπ' k y hy)
      refine ⟨h1, h2.trans ?_⟩
      simp [τ, hRv]
  have hmem : ∀ (k : κ) (y : ℝ), y ∈ Icc 0 (a (s k)) → side k (y * I) ∈ pieceSet g a :=
    fun k y hy => mem_iUnion.2 ⟨s k, π k y, hπ k y hy, (hside0 k y hy).symm⟩
  have hvne : -v ≠ v := fun h => by rcases Int.units_eq_one_or v with rfl | rfl <;> simp at h
  let C : Chamber D :=
    { inner := {x | x ∉ pieceSet g a ∧ f x ≠ v}
      isOpen_inner := by
        refine isOpen_iff_mem_nhds.2 fun x hx => ?_
        filter_upwards [hP.isClosed_pieceSet.isOpen_compl.mem_nhds hx.1,
          hf.eventually_eq x trivial hx.1] with y hy hy'
        exact ⟨hy, hy' ▸ hx.2⟩
      isCompact_closure := hK.of_isClosed_subset isClosed_closure (closure_minimal
        (fun x hx => by_contra fun h => hx.2 (hv x h)) hK.isClosed)
      ι := κ
      finite_ι := inferInstance
      len := fun k => a (s k)
      len_pos := fun k => hP.length_pos _
      width := w
      width_pos := hw
      side := side
      side_natural := fun k => (hF k).comp_affine (τ k) (o k) fun z hz => by
        obtain ⟨h1, h2, h3⟩ := hz
        by_cases h : R k = v <;> simp only [τ, o, h, if_true, if_false] <;>
          refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
      inner_side := fun k x hx y hy => by
        obtain ⟨h1, h2⟩ := hoff k x y hx.1.ne' (by rw [abs_of_pos hx.1]; exact hx.2) hy
        refine ⟨h1, ?_⟩
        rw [h2, if_pos hx.1]
        exact hvne
      notMem_inner := fun k x hx y hy hmem' => by
        rcases hx.2.eq_or_lt with rfl | hx0
        · exact hmem'.1 (by simpa using hmem k y (Ioo_subset_Icc_self hy))
        · refine hmem'.2 ?_
          rw [(hoff k x y hx0.ne (abs_lt.2 ⟨hx.1, hx0.trans hw⟩) hy).2, if_neg hx0.not_gt]
      side_injective := fun k l y hy y' hy' e => by
        rw [hside0 k y hy, hside0 l y' hy'] at e
        obtain ⟨rfl, e'⟩ := hinj k l _ (hπ k y hy) _ (hπ l y' hy') e
        refine ⟨rfl, ?_⟩
        by_cases h : R k = v <;> simp only [π, h, if_true, if_false] at e' <;> linarith
      side_ne := fun k l x hx hx0 y hy y' hy' e =>
        (hoff k x y hx0 (abs_lt.2 hx) hy).1 (e ▸ hmem l y' hy')
      corners := range (fun k => g (s k) 0) ∪ range fun k => g (s k) (a (s k))
      finite_corners := (finite_range _).union (finite_range _)
      exit := fun h p q hpq hh hin hout => by
        -- the segment leaves the inside on the cycle
        have hev : ∀ᶠ t in 𝓝[Icc p q] q, t ∈ Ioo p q → h t ∉ pieceSet g a ∧ f (h t) ≠ v :=
          eventually_nhdsWithin_of_forall fun t _ ht => hin t ht
        have hlt : 𝓝[<] q ≤ 𝓝[Icc p q] q := nhdsWithin_le_iff.2
          (mem_of_superset (Ioo_mem_nhdsLT hpq) Ioo_subset_Icc_self)
        have hL : h q ∈ pieceSet g a := by
          by_contra hL
          obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := (((hh.continuousOn q (right_mem_Icc.2 hpq.le)).eventually
            (hf.eventually_eq _ trivial hL)).and hev |>.filter_mono hlt |>.and
              (Ioo_mem_nhdsLT hpq)).exists
          exact hout ⟨hL, ht1 ▸ (ht2 ht).2⟩
        obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hL
        have hcorner : ∀ t₀ ∈ ({0, a i} : Set ℝ), t = t₀ →
            h q ∈ range (fun k => g (s k) 0) ∪ range fun k => g (s k) (a (s k)) := by
          rintro t₀ ht₀ rfl
          obtain ⟨k, hk | hk⟩ := hends i t ht₀
          exacts [Or.inl ⟨k, by rw [← e, hk]⟩, Or.inr ⟨k, by rw [← e, hk]⟩]
        rcases ht.1.eq_or_lt with h0 | h0
        · exact Or.inr (hcorner 0 (mem_insert _ _) h0.symm)
        rcases ht.2.eq_or_lt with h1 | h1
        · exact Or.inr (hcorner _ (mem_insert_of_mem _ rfl) h1)
        by_cases hi : i ∈ range s
        · obtain ⟨k, rfl⟩ := hi
          refine Or.inl ⟨k, π k t, hπ' k t ⟨h0, h1⟩, ?_⟩
          rw [hside0 k _ (hπ k t ht), ← e]
          by_cases h : R k = v <;> simp [π, h]
        · -- along a horizontal piece it would run
          exfalso
          have hsm := hH i hi
          obtain ⟨ch, hch, hts⟩ := exists_chart_of_seg (Or.inl hsm) ht
          obtain ⟨σ, c, hσ⟩ := hsm.exists_sign_eq ht hch hts
          rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds h0 h1)] at hσ
          obtain ⟨τ', d, hτ'⟩ := hh.exists_sign_eq (right_mem_Icc.2 hpq.le) hch (e ▸ hts)
          have hq : ((σ : ℤ) : ℂ) * t + c = ((τ' : ℤ) : ℂ) * q + d := by
            rw [← hσ.self_of_nhds.2, ← (hτ'.self_of_nhdsWithin (right_mem_Icc.2 hpq.le)).2, e]
          set μ : ℝ → ℝ := fun u => ((σ : ℤ) : ℝ) * ((τ' : ℤ) : ℝ) * (u - q) + t with hμ
          have hlim : Tendsto μ (𝓝[Icc p q] q) (𝓝 t) :=
            (Continuous.tendsto' (by fun_prop) q t (by simp [hμ])).mono_left nhdsWithin_le_nhds
          have hμL : ∀ᶠ u in 𝓝[Icc p q] q, h u ∈ pieceSet g a := by
            filter_upwards [hτ', hlim.eventually hσ,
              hlim.eventually (Icc_mem_nhds h0 h1)] with u ⟨hu, hu'⟩ ⟨hr, hr'⟩ hrI
            refine mem_iUnion.2 ⟨i, μ u, hrI, ch.injOn hr hu ?_⟩
            rw [hr', hu', hμ]
            push_cast
            linear_combination (((τ' : ℤ) : ℂ) * ((u : ℂ) - q)) * sign_mul_self σ + hq
          obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := ((hμL.and hev).filter_mono hlt |>.and
            (Ioo_mem_nhdsLT hpq)).exists
          exact (hu2 hu3).1 hu1 }
  refine ⟨C, Equiv.refl κ, rfl, disjoint_left.2 fun x hx hxL => hx.1 hxL, fun k => ⟨rfl,
    fun y hy => ?_, fun x y hx hxw hy => (hoff k x y hx hxw hy).1⟩, ?_⟩
  · show side k (y * I) = _
    rw [hside0 k y hy]
    by_cases h : R k = v <;> simp [π, h]
  · have h00 : ∀ k, side k 0 = g (s k) (π k 0) := fun k => by
      simpa using hside0 k 0 ⟨le_rfl, (hP.length_pos _).le⟩
    have hll : ∀ k, side k (a (s k) * I) = g (s k) (π k (a (s k))) := fun k =>
      hside0 k _ ⟨(hP.length_pos _).le, le_rfl⟩
    rintro c (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> refine ⟨k, ?_⟩ <;>
      show _ = side k 0 ∨ _ = side k (a (s k) * I) <;> rw [h00, hll] <;>
      by_cases h : R k = v <;> simp [π, h]

omit [T2Space X] in
/-- A finite family of segments of positive length is a family of pieces. -/
theorem isPieces_of_finite {ι : Type*} [Finite ι] {g : ι → ℝ → X} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hg : ∀ i, D.IsHSeg (g i) (Icc 0 (a i)) ∨ D.IsVSeg (g i) (Icc 0 (a i))) : D.IsPieces g a :=
  ⟨ha, hg, locallyFinite_of_finite _⟩

/-- The rims of an inner stretch of a piece met only there, in a strip around it. -/
theorem IsSideOn.exists_piece_rim {ι : Type*} {g : ι → ℝ → X} {a : ι → ℝ} {f : X → ℤˣ}
    (hP : D.IsPieces g a) (hf : D.IsSideOn g a f univ) {i : ι}
    (hm : D.IsVSeg (g i) (Icc 0 (a i)))
    (hone : ∀ y ∈ Ioo 0 (a i), ∀ j, ∀ r ∈ Icc 0 (a j), g j r = g i y → j = i ∧ r = y) :
    ∃ w > 0, ∃ (F : ℂ → X) (R : ℤˣ),
      IsNatural D.charts F {z | |z.re| < w ∧ z.im ∈ Ioo (-w) (a i + w)} ∧
      (∀ y ∈ Icc 0 (a i), F (y * I) = g i y) ∧
      ∀ x y : ℝ, x ≠ 0 → |x| < w → y ∈ Ioo 0 (a i) →
        F (x + y * I) ∉ pieceSet g a ∧ f (F (x + y * I)) = if 0 < x then R else -R := by
  obtain ⟨δ, hδ, F, hF, hFg⟩ := hm.exists_strip (hP.length_pos i).le
  obtain ⟨w, hw, R, hR⟩ := hf.exists_rim hP (Or.inl ⟨rfl, rfl⟩)
    ((isOpen_Ioo.preimage continuous_im).inter (isOpen_lt continuous_re.abs continuous_const))
    hF (hP.length_pos i)
    (fun y hy => ⟨⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩, by simpa using hδ⟩)
    (fun y hy => mem_iUnion.2 ⟨i, y, hy, (hFg y hy).symm⟩) fun y hy => by
      rw [hFg y (Ioo_subset_Icc_self hy)]
      exact ⟨hP.ends_eq_zero hy (hone y hy),
        IsPieces.multiplicity_eq_one (Ioo_subset_Icc_self hy) (hone y hy)⟩
  refine ⟨min w δ, lt_min hw hδ, F, R, hF.mono ?_, hFg, fun x y hx hxw hy => ?_⟩
  · rintro z ⟨h1, h2, h3⟩
    have := min_le_right w δ
    exact ⟨⟨by linarith, by linarith⟩, h1.trans_le this⟩
  · simpa using hR x y hx (hxw.trans_le (min_le_left _ _)) hy

/-- The rims of a horizontal piece, in a strip around it. -/
theorem IsSideOn.exists_hPiece_rim {ι : Type*} {g : ι → ℝ → X} {a : ι → ℝ} {f : X → ℤˣ}
    (hP : D.IsPieces g a) (hf : D.IsSideOn g a f univ) {i : ι}
    (hm : D.IsHSeg (g i) (Icc 0 (a i)))
    (hone : ∀ y ∈ Ioo 0 (a i), ∀ j, ∀ r ∈ Icc 0 (a j), g j r = g i y → j = i ∧ r = y) :
    ∃ δ > 0, ∃ w > 0, ∃ (H : ℂ → X) (S : ℤˣ),
      IsNatural D.charts H {z | z.re ∈ Ioo (-δ) (a i + δ) ∧ |z.im| < δ} ∧
      (∀ y ∈ Icc 0 (a i), H y = g i y) ∧
      ∀ x y : ℝ, x ≠ 0 → |x| < w → y ∈ Ioo 0 (a i) →
        f (H (x * I + y)) = if 0 < x then S else -S := by
  obtain ⟨δ, hδ, H, hH, hHg⟩ := hm.exists_strip (hP.length_pos i).le
  obtain ⟨w, hw, S, hS⟩ := hf.exists_rim hP (Or.inr ⟨rfl, rfl⟩)
    ((isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im.abs continuous_const))
    hH (hP.length_pos i)
    (fun y hy => ⟨⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩, by simpa using hδ⟩)
    (fun y hy => mem_iUnion.2 ⟨i, y, hy, by simpa using (hHg y hy).symm⟩) fun y hy => by
      rw [mul_one, hHg y (Ioo_subset_Icc_self hy)]
      exact ⟨hP.ends_eq_zero hy (hone y hy),
        IsPieces.multiplicity_eq_one (Ioo_subset_Icc_self hy) (hone y hy)⟩
  refine ⟨δ, hδ, w, hw, H, S, by simpa using hH, hHg, fun x y hx hxw hy => ?_⟩
  simpa using (hS x y hx hxw hy).2

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- The chamber inside a simple bigon. -/
theorem exists_chamber_bigon {g m : ℝ → X} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : D.IsHSeg g (Icc 0 a)) (hm : D.IsVSeg m (Icc 0 b)) (hgi : InjOn g (Icc 0 a))
    (hmi : InjOn m (Icc 0 b)) (e₀ : g 0 = m 0) (e₁ : g a = m b)
    (hgm : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 b, g x = m y → (x = 0 ∧ y = 0) ∨ (x = a ∧ y = b)) :
    ∃ (C : Chamber D) (i : C.ι), (∀ j, j = i) ∧
      ∀ c ∈ C.corners, c = C.side i 0 ∨ c = C.side i (C.len i * I) := by
  classical
  set p : Fin 2 → ℝ → X := ![g, m] with hp
  set l : Fin 2 → ℝ := ![a, b] with hl
  have hP : D.IsPieces p l := isPieces_of_finite
    (Fin.forall_fin_two.2 ⟨ha, hb⟩) (Fin.forall_fin_two.2 ⟨Or.inl hg, Or.inr hm⟩)
  have hev : ∀ x, Even (ends p l x) := fun x => by
    rw [ends_eq_sum fun i => (hP.length_pos i).le, Fin.sum_univ_two]
    simp only [hp, hl, Matrix.cons_val_zero, Matrix.cons_val_one, e₀, e₁]
    exact ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := hP.exists_isSide hev
  obtain ⟨K, v, hK, -, hv⟩ := hP.exists_compact_const hev hf
  have hone : ∀ y ∈ Ioo 0 b, ∀ j, ∀ r ∈ Icc 0 (l j), p j r = m y → j = 1 ∧ r = y := fun y hy =>
    Fin.forall_fin_two.2 ⟨fun r hr he => by
      rcases hgm r hr y (Ioo_subset_Icc_self hy) he with ⟨-, h⟩ | ⟨-, h⟩
      exacts [absurd h hy.1.ne', absurd h hy.2.ne],
      fun r hr he => ⟨rfl, hmi hr (Ioo_subset_Icc_self hy) he⟩⟩
  obtain ⟨w, hw, F, R, hF, hFg, hR⟩ := hf.exists_piece_rim hP (i := 1) hm hone
  have hends : ∀ i, ∀ t ∈ ({0, l i} : Set ℝ), ∃ _k : Unit, p i t = p 1 0 ∨ p i t = p 1 (l 1) :=
    Fin.forall_fin_two.2 ⟨by rintro t (rfl | rfl); exacts [⟨(), Or.inl e₀⟩, ⟨(), Or.inr e₁⟩],
      by rintro t (rfl | rfl); exacts [⟨(), Or.inl rfl⟩, ⟨(), Or.inr rfl⟩]⟩
  obtain ⟨C, e, -, -, -, hC⟩ := exists_chamber_of_cycle (κ := Unit) hP hf hK hv (fun _ => 1)
    (Fin.forall_fin_two.2 ⟨fun _ => hg, fun h => absurd ⟨(), rfl⟩ h⟩) hends
    (fun _ _ y hy y' hy' h => ⟨rfl, hmi hy hy' h⟩)
    (fun _ => F) hw (fun _ => hF) (fun _ => hFg) (fun _ => R) fun _ => hR
  refine ⟨C, e (), fun j => ?_, fun c hc => ?_⟩
  · rw [← e.apply_symm_apply j]
  · obtain ⟨⟨⟩, h⟩ := hC c hc
    exact h

/-- The chamber inside a simple quadrilateral: the sides `m`, `m'` are oriented with the inside
on the right, and the horizontal sides stay outside. -/
theorem exists_chamber_quadrilateral {g g' m m' : ℝ → X} {a a' b b' : ℝ} (ha : 0 < a)
    (ha' : 0 < a') (hb : 0 < b) (hb' : 0 < b') (hg : D.IsHSeg g (Icc 0 a))
    (hg' : D.IsHSeg g' (Icc 0 a')) (hm : D.IsVSeg m (Icc 0 b)) (hm' : D.IsVSeg m' (Icc 0 b'))
    (hgi : InjOn g (Icc 0 a)) (hgi' : InjOn g' (Icc 0 a')) (hmi : InjOn m (Icc 0 b))
    (hmi' : InjOn m' (Icc 0 b')) (e₀ : g 0 = m 0) (e₁ : g a = m' 0) (e₂ : m b = g' 0)
    (e₃ : g' a' = m' b') (hgg : Disjoint (g '' Icc 0 a) (g' '' Icc 0 a'))
    (hmm : Disjoint (m '' Icc 0 b) (m' '' Icc 0 b'))
    (hgm : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 b, g x = m y → x = 0 ∧ y = 0)
    (hgm' : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 b', g x = m' y → x = a ∧ y = 0)
    (hg'm : ∀ x ∈ Icc 0 a', ∀ y ∈ Icc 0 b, g' x = m y → x = 0 ∧ y = b)
    (hg'm' : ∀ x ∈ Icc 0 a', ∀ y ∈ Icc 0 b', g' x = m' y → x = a' ∧ y = b') :
    ∃ (C : Chamber D) (i j : C.ι), i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧ C.len i = b ∧ C.len j = b' ∧
      (((∀ y ∈ Icc 0 b, C.side i (y * I) = m y) ∧
          ∀ y ∈ Icc 0 b', C.side j (y * I) = m' (b' - y)) ∨
        ((∀ y ∈ Icc 0 b, C.side i (y * I) = m (b - y)) ∧
          ∀ y ∈ Icc 0 b', C.side j (y * I) = m' y)) ∧
      (∀ c ∈ C.corners, ∃ k, c = C.side k 0 ∨ c = C.side k (C.len k * I)) ∧
      Disjoint C.inner (g '' Icc 0 a ∪ g' '' Icc 0 a') ∧
      ∀ k, ∀ x ∈ Ioo (-C.width) C.width, ∀ y ∈ Ioo 0 (C.len k),
        C.side k (x + y * I) ∉ g '' Icc 0 a ∪ g' '' Icc 0 a' := by
  classical
  set p : Fin 4 → ℝ → X := ![g, g', m, m'] with hp
  set l : Fin 4 → ℝ := ![a, a', b, b'] with hl
  have hfour : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := by
    intro P h0 h1 h2 h3 i
    fin_cases i <;> assumption
  have hP : D.IsPieces p l := isPieces_of_finite (hfour ha ha' hb hb')
    (hfour (Or.inl hg) (Or.inl hg') (Or.inr hm) (Or.inr hm'))
  have hev : ∀ x, Even (ends p l x) := fun x => by
    rw [ends_eq_sum fun i => (hP.length_pos i).le, Fin.sum_univ_four]
    simp only [hp, hl, Matrix.cons_val, e₀, e₁, e₂, e₃]
    refine ⟨(if m 0 = x then 1 else 0) + (if m' 0 = x then 1 else 0) +
      (if g' 0 = x then 1 else 0) + (if m' b' = x then 1 else 0), ?_⟩
    ring
  obtain ⟨f, hf⟩ := hP.exists_isSide hev
  obtain ⟨K, v, hK, -, hv⟩ := hP.exists_compact_const hev hf
  -- no other passage runs through an inner point of a vertical side or of the first horizontal one
  have hone : ∀ y ∈ Ioo 0 b, ∀ j, ∀ r ∈ Icc 0 (l j), p j r = m y → j = 2 ∧ r = y := fun y hy =>
    hfour (fun r hr he => absurd (hgm r hr y (Ioo_subset_Icc_self hy) he).2 hy.1.ne')
      (fun r hr he => absurd (hg'm r hr y (Ioo_subset_Icc_self hy) he).2 hy.2.ne)
      (fun r hr he => ⟨rfl, hmi hr (Ioo_subset_Icc_self hy) he⟩)
      fun r hr he => (disjoint_left.1 hmm ⟨y, Ioo_subset_Icc_self hy, rfl⟩ ⟨r, hr, he⟩).elim
  have hone' : ∀ y ∈ Ioo 0 b', ∀ j, ∀ r ∈ Icc 0 (l j), p j r = m' y → j = 3 ∧ r = y := fun y hy =>
    hfour (fun r hr he => absurd (hgm' r hr y (Ioo_subset_Icc_self hy) he).2 hy.1.ne')
      (fun r hr he => absurd (hg'm' r hr y (Ioo_subset_Icc_self hy) he).2 hy.2.ne)
      (fun r hr he => (disjoint_left.1 hmm ⟨r, hr, he⟩ ⟨y, Ioo_subset_Icc_self hy, rfl⟩).elim)
      fun r hr he => ⟨rfl, hmi' hr (Ioo_subset_Icc_self hy) he⟩
  have honeg : ∀ y ∈ Ioo 0 a, ∀ j, ∀ r ∈ Icc 0 (l j), p j r = g y → j = 0 ∧ r = y := fun y hy =>
    hfour (fun r hr he => ⟨rfl, hgi hr (Ioo_subset_Icc_self hy) he⟩)
      (fun r hr he => (disjoint_left.1 hgg ⟨y, Ioo_subset_Icc_self hy, rfl⟩ ⟨r, hr, he⟩).elim)
      (fun r hr he => absurd (hgm y (Ioo_subset_Icc_self hy) r hr he.symm).1 hy.1.ne')
      fun r hr he => absurd (hgm' y (Ioo_subset_Icc_self hy) r hr he.symm).1 hy.2.ne
  obtain ⟨w, hw, F, R, hF, hFg, hR⟩ := hf.exists_piece_rim hP (i := 2) hm hone
  obtain ⟨w', hw', F', R', hF', hFg', hR'⟩ := hf.exists_piece_rim hP (i := 3) hm' hone'
  obtain ⟨δ, hδ, η, hη, H, S, hH, hHg, hS⟩ := hf.exists_hPiece_rim hP (i := 0) hg honeg
  -- the corners of `g`
  have hzero : ∀ {u : ℝ}, 0 < u → ∀ {t : ℝ}, 0 < t →
      {z : ℂ | |z.re| < u ∧ z.im ∈ Ioo (-u) (t + u)} ∈ 𝓝 0 := fun {u} hu {t} ht =>
    ((isOpen_lt continuous_re.abs continuous_const).inter
      (isOpen_Ioo.preimage continuous_im)).mem_nhds ⟨by simpa using hu, by simp; constructor <;>
        linarith⟩
  have hHo : IsOpen {z : ℂ | z.re ∈ Ioo (-δ) (a + δ) ∧ |z.im| < δ} :=
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_lt continuous_im.abs continuous_const)
  have hF0 : F 0 = m 0 := by simpa [hp] using hFg 0 ⟨le_rfl, hb.le⟩
  have hF0' : F' 0 = m' 0 := by simpa [hp] using hFg' 0 ⟨le_rfl, hb'.le⟩
  have hRS : R = S := rim_eq hF (hzero hw hb) hH
    (hHo.mem_nhds ⟨by simp; constructor <;> linarith, by simpa using hδ⟩)
    (by rw [hF0, ← e₀]; simpa [hp] using hHg 0 ⟨le_rfl, ha.le⟩) hw hη hb ha
    (fun x y hx hxw hy => (hR x y hx hxw hy).2) hS
  have hRS' : R' = -S := by
    have hmaps : MapsTo (fun z => (((-1 : ℤˣ) : ℤ) : ℂ) * z + a)
        {z : ℂ | z.re ∈ Ioo (-δ) (a + δ) ∧ |z.im| < δ}
        {z : ℂ | z.re ∈ Ioo (-δ) (a + δ) ∧ |z.im| < δ} := fun z hz => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hz
      simpa using ⟨⟨by linarith, by linarith⟩, h3⟩
    refine rim_eq hF' (hzero hw' hb') (hH.comp_affine (-1) a hmaps)
      (hHo.mem_nhds ⟨by simp; constructor <;> linarith, by simpa using hδ⟩)
      (by rw [hF0', ← e₁]; simpa [hp] using hHg a ⟨ha.le, le_rfl⟩) hw' hη hb' ha
      (fun x y hx hxw hy => (hR' x y hx hxw hy).2) fun x y hx hxw hy => ?_
    have := hS (-x) (a - y) (neg_ne_zero.2 hx) (by rwa [abs_neg])
      ⟨by linarith [hy.2], show a - y < a by linarith [hy.1]⟩
    rw [show (((-1 : ℤˣ) : ℤ) : ℂ) * ((x : ℂ) * I + y) + a =
      ((-x : ℝ) : ℂ) * I + ((a - y : ℝ) : ℂ) by push_cast; simp; ring, this]
    rcases lt_or_gt_of_ne hx with h | h <;> simp [h, h.not_gt]
  set u := min w w'
  have hu : 0 < u := lt_min hw hw'
  have hends : ∀ i, ∀ t ∈ ({0, l i} : Set ℝ),
      ∃ k, p i t = p (![2, 3] k) 0 ∨ p i t = p (![2, 3] k) (l (![2, 3] k)) :=
    hfour (by rintro t (rfl | rfl); exacts [⟨0, Or.inl e₀⟩, ⟨1, Or.inl e₁⟩])
      (by rintro t (rfl | rfl); exacts [⟨0, Or.inr e₂.symm⟩, ⟨1, Or.inr e₃⟩])
      (by rintro t (rfl | rfl); exacts [⟨0, Or.inl rfl⟩, ⟨0, Or.inr rfl⟩])
      (by rintro t (rfl | rfl); exacts [⟨1, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩])
  have hinj : ∀ k k' : Fin 2, ∀ y ∈ Icc 0 (l (![2, 3] k)), ∀ y' ∈ Icc 0 (l (![2, 3] k')),
      p (![2, 3] k) y = p (![2, 3] k') y' → k = k' ∧ y = y' := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
      intro y hy y' hy' h
    exacts [⟨rfl, hmi hy hy' h⟩, (disjoint_left.1 hmm ⟨y, hy, rfl⟩ ⟨y', hy', h.symm⟩).elim,
      (disjoint_left.1 hmm ⟨y', hy', h.symm⟩ ⟨y, hy, rfl⟩).elim, ⟨rfl, hmi' hy hy' h⟩]
  have hFu : ∀ k : Fin 2, IsNatural D.charts ((![F, F'] : Fin 2 → ℂ → X) k)
      {z | |z.re| < u ∧ z.im ∈ Ioo (-u) (l (![2, 3] k) + u)} := by
    have h4 : u ≤ w ∧ u ≤ w' := ⟨min_le_left _ _, min_le_right _ _⟩
    refine Fin.forall_fin_two.2 ⟨hF.mono ?_, hF'.mono ?_⟩ <;> rintro z ⟨h1, h2, h3⟩ <;>
      simp [hl] at h3 ⊢ <;> exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨C, e, hwd, hdisj, hside, hC⟩ := exists_chamber_of_cycle (κ := Fin 2) hP hf hK hv ![2, 3]
    (hfour (fun _ => hg) (fun _ => hg') (fun h => absurd ⟨0, rfl⟩ h) fun h => absurd ⟨1, rfl⟩ h)
    hends hinj ![F, F'] hu hFu (Fin.forall_fin_two.2 ⟨hFg, hFg'⟩) ![R, R'] (Fin.forall_fin_two.2
      ⟨fun x y hx hxw hy => hR x y hx (hxw.trans_le (min_le_left _ _)) hy,
        fun x y hx hxw hy => hR' x y hx (hxw.trans_le (min_le_right _ _)) hy⟩)
  have hL : g '' Icc 0 a ∪ g' '' Icc 0 a' ⊆ pieceSet p l :=
    union_subset (subset_iUnion_of_subset 0 subset_rfl) (subset_iUnion_of_subset 1 subset_rfl)
  obtain ⟨hlen, hax, -⟩ := hside 0
  obtain ⟨hlen', hax', -⟩ := hside 1
  refine ⟨C, e 0, e 1, e.injective.ne (by decide), fun k => ?_, hlen, hlen', ?_, fun c hc => ?_,
    hdisj.mono_right hL, fun k x hx y hy => ?_⟩
  · rw [← e.apply_symm_apply k]
    generalize e.symm k = n
    fin_cases n
    exacts [Or.inl rfl, Or.inr rfl]
  · have hne : -S ≠ S := fun h => by rcases Int.units_eq_one_or S with rfl | rfl <;> simp at h
    rcases eq_or_ne S v with h | h
    · right
      refine ⟨fun y hy => (hax y hy).trans ?_, fun y hy => (hax' y hy).trans ?_⟩
      · simp [hp, hl, hRS, h]
      · simp [hp, hRS']
        exact fun h' => absurd (h'.trans h.symm) hne
    · left
      refine ⟨fun y hy => (hax y hy).trans ?_, fun y hy => (hax' y hy).trans ?_⟩
      · simp [hp, hRS, h]
      · simp [hp, hl, hRS', (Int.units_ne_iff_eq_neg.1 h.symm).symm]
  · obtain ⟨k, hk⟩ := hC c hc
    exact ⟨e k, hk⟩
  · obtain ⟨n, rfl⟩ := e.surjective k
    obtain ⟨hn, hn', hoff⟩ := hside n
    rw [hn] at hy
    intro hmem
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [ofReal_zero, zero_add, hn' y (Ioo_subset_Icc_self hy)] at hmem
      clear hoff hn' hn hside
      revert hmem hy
      generalize hy' : (if (![R, R'] : Fin 2 → ℤˣ) n = v then l (![2, 3] n) - y else y) = y'
      intro hy hmem
      have hy'' : y' ∈ Ioo 0 (l (![2, 3] n)) := by
        subst hy'
        split_ifs <;> exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
      rw [← apply_ite (p (![2, 3] n)), hy'] at hmem
      fin_cases n <;> rcases hmem with ⟨r, hr, he⟩ | ⟨r, hr, he⟩ <;>
        simp [hp, hl] at he hy''
      exacts [absurd (hgm r hr y' ⟨hy''.1.le, hy''.2.le⟩ he).2 hy''.1.ne',
        absurd (hg'm r hr y' ⟨hy''.1.le, hy''.2.le⟩ he).2 hy''.2.ne,
        absurd (hgm' r hr y' ⟨hy''.1.le, hy''.2.le⟩ he).2 hy''.1.ne',
        absurd (hg'm' r hr y' ⟨hy''.1.le, hy''.2.le⟩ he).2 hy''.2.ne]
    · exact hoff x y hx0 (abs_lt.2 (hwd ▸ hx)) hy (hL hmem)

end Surface.FlatCover
