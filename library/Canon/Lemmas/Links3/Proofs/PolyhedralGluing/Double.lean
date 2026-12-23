/-
Two parallel copies of a surface.
-/
import Canon.Lemmas.Links3.Proofs.PolyhedralGluing.SurfaceOfPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Double
import Canon.Published3.PolyhedralGluing.Weight

/-!
# The double of a surface

The certificate of knottedness cuts a patterned complex along the double of a surface, which has two
parallel copies of each arc.  This is the official surface that is made of two parallel copies of
every disc.

## Main result

* `Published3.Links.PatternedComplex.isDouble_iff`: a double is two parallel copies of every disc.
-/

open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex

namespace Published3.Links.PatternedComplex

/-- A monotone function that takes every value twice halves the numbers. -/
theorem eq_half {n m : ℕ} {f : Fin n → Fin m} (hf : Monotone f)
    (h : ∀ b, (Finset.univ.filter fun a => f a = b).card = 2) :
    n = 2 * m ∧ ∀ i, (f i : ℕ) = i / 2 := by
  have key (s : Finset (Fin m)) : (Finset.univ.filter fun a => f a ∈ s).card = 2 * s.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ.filter fun a => f a ∈ s)
      (t := s) fun a ha => (Finset.mem_filter.1 ha).2, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← h b, Finset.filter_filter]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hb
  refine ⟨by simpa using key Finset.univ, fun i => ?_⟩
  have h1 : (Finset.univ.filter fun a => f a ∈ Finset.Iio (f i)).card ≤ (Finset.Iio i).card :=
    Finset.card_le_card fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at ha ⊢
      exact hf.reflect_lt ha
  have h2 : (Finset.Iic i).card ≤ (Finset.univ.filter fun a => f a ∈ Finset.Iic (f i)).card :=
    Finset.card_le_card fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at ha ⊢
      exact hf ha
  rw [key] at h1 h2
  simp only [Fin.card_Iio, Fin.card_Iic] at h1 h2
  omega

variable {C : NormalSurfaces.Knottedness.PatternedComplex} {P Q : C.Pattern}

/-- The place before that of a point is on the same dart. -/
theorem eq_of_succPlace_eq {count : Fin C.size → ℕ} {x : Place count} {p : Point count}
    (h : succPlace count x = p.place) : x.1 = p.1 ∧ x.2.1 = p.2.1 := by
  by_cases hx : x.2.1 < count x.1
  · rw [succPlace, dif_pos hx] at h
    exact ⟨congrArg (fun y : Place count => y.1) h,
      Nat.succ_injective (congrArg (fun y : Place count => y.2.1) h)⟩
  · rw [succPlace, dif_neg hx] at h
    exact absurd (congrArg (fun y : Place count => y.2.1) h) (Nat.succ_ne_zero _).symm

/-- Two parallel copies of the discs of a pattern are a double: as the arcs are disjoint, the first
copy of an arc starts at a first copy and ends at a second one. -/
theorem isDouble_of_copies {π : Point Q.count → Point P.count} (hπ : ∀ p, (π p).1 = p.1)
    (hmono : ∀ d, Monotone fun i => (π ⟨d, i⟩).2.1) (harc : ∀ p, π (Q.arc p) = P.arc (π p))
    (hcard : ∀ q, Nat.card {p // π p = q} = 2) : Q.IsDouble P := by
  have hhalf (d : Fin C.size) : Q.count d = 2 * P.count d ∧
      ∀ i : Fin (Q.count d), (π ⟨d, i⟩).2.1 = i / 2 := by
    refine eq_half (f := fun i => ⟨(π ⟨d, i⟩).2.1, (π ⟨d, i⟩).2.2.trans_eq
      (congrArg P.count (hπ ⟨d, i⟩))⟩) (hmono d) fun b => ?_
    rw [← hcard ⟨d, b⟩, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_eq_of_bijective (fun i => ⟨⟨d, i.1⟩, Point.ext_val (hπ ⟨d, i.1⟩)
      (congrArg Fin.val i.2)⟩) ⟨fun i j hij => ?_, ?_⟩
    · exact Subtype.ext (Fin.ext (congrArg (fun p : {p // π p = _} => p.1.2.1) hij))
    · rintro ⟨⟨e, i⟩, hi⟩
      obtain rfl : e = d := (hπ ⟨e, i⟩).symm.trans (congrArg Sigma.fst hi)
      exact ⟨⟨i, Fin.ext (congrArg (fun p : Point P.count => p.2.1) hi)⟩, rfl⟩
  refine ⟨fun d => (hhalf d).1, fun p q h1 h2 => ?_⟩
  -- the other copy of `p` follows `q`
  have hlt : 2 * p.2.1 + 1 < Q.count q.1 := by
    have := p.2.2
    rw [(hhalf q.1).1, h1]
    omega
  let q' : Point Q.count := ⟨q.1, ⟨2 * p.2.1 + 1, hlt⟩⟩
  have hq : π q = p := Point.ext_val ((hπ q).trans h1) (((hhalf q.1).2 q.2).trans (by omega))
  have hq' : π q' = p := Point.ext_val ((hπ q').trans h1) (((hhalf q.1).2 q'.2).trans (by
    simp only [q']
    omega))
  have ha : π (Q.arc q) = P.arc p := (harc q).trans (congrArg P.arc hq)
  have ha' : π (Q.arc q') = P.arc p := (harc q').trans (congrArg P.arc hq')
  have h3 : (Q.arc q).2.1 / 2 = (P.arc p).2.1 :=
    ((hhalf _).2 _).symm.trans (congrArg (fun p : Point P.count => p.2.1) ha)
  have h3' : (Q.arc q').2.1 / 2 = (P.arc p).2.1 :=
    ((hhalf _).2 _).symm.trans (congrArg (fun p : Point P.count => p.2.1) ha')
  have h4 : (Q.arc q).1 = (P.arc p).1 := (hπ _).symm.trans (congrArg Sigma.fst ha)
  have h4' : (Q.arc q').1 = (P.arc p).1 := (hπ _).symm.trans (congrArg Sigma.fst ha')
  refine ⟨h4, ?_⟩
  by_contra hne
  have hq0 : q ≠ q' := fun e => by
    have := congrArg (fun p : Point Q.count => p.2.1) e
    simp only [q'] at this
    omega
  have h5 : (Q.arc q').2.1 = (Q.arc q).2.1 + 1 := by
    have : (Q.arc q).2.1 ≠ (Q.arc q').2.1 := fun e =>
      hq0 (Q.arc.injective (Point.ext_val (h4.trans h4'.symm) e))
    omega
  have hs : succPlace Q.count q.place = q'.place := by
    have hlt' : q.2.1 + 1 < Q.count q.1 := by omega
    rw [succPlace, dif_pos (by exact hlt')]
    exact Place.ext_val rfl (congrArg (· + 1 + 1) h2)
  have hb : Between q.place (Q.arc q).place q'.place := by
    refine ⟨1, one_pos, hs, fun j hj e => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · exact Q.arc_ne q (Pattern.place_injective e).symm
    · have e1 : q' = Q.arc q := Pattern.place_injective (hs.symm.trans e)
      exact P.arc_ne p (ha.symm.trans ((congrArg π e1).symm.trans hq'))
  obtain ⟨k, hk, hk1, hk2⟩ := Q.between_arc q q' hb
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Function.iterate_succ_apply'] at hk1
  obtain ⟨h6, h7⟩ := eq_of_succPlace_eq hk1
  exact hk2 j j.le_succ (Place.ext_val (h6.trans (h4'.trans h4.symm)) (h7.trans h5))

/-- **Doubles**: a pattern is a double of another exactly when its surface is made of two parallel
copies of every disc of the other. -/
theorem isDouble_iff : (surface P).IsParallelCopies (fun _ => 2) (surface Q).toDiscSystem ↔
    Q.IsDouble P := by
  constructor
  · rintro ⟨π, hπ, hmono, harc, hcard⟩
    exact isDouble_of_copies hπ hmono harc hcard
  · intro h
    let π : Point Q.count → Point P.count := fun q =>
      ⟨q.1, ⟨q.2.1 / 2, by have := q.2.2; have := h.count q.1; omega⟩⟩
    have h1 : ∀ p, π (h.lower p) = p := fun p => Point.ext_val rfl (by
      simp [π, Pattern.IsDouble.lower])
    have h2 : ∀ p, π (h.upper p) = p := fun p => Point.ext_val rfl (by
      simp only [π, Pattern.IsDouble.upper]
      omega)
    refine ⟨π, fun _ => rfl, fun d i j hij => Nat.div_le_div_right hij, fun q => ?_, fun p => ?_⟩
    · obtain ⟨p, rfl | rfl⟩ := h.eq_lower_or_upper q
      · exact (congrArg π (h.arc_lower p)).trans ((h2 _).trans (congrArg P.arc (h1 p)).symm)
      · exact (congrArg π (h.arc_upper p)).trans ((h1 _).trans (congrArg P.arc (h2 p)).symm)
    · have h3 : {q | π q = p} = {h.lower p, h.upper p} := by
        ext q
        constructor
        · rintro rfl
          obtain ⟨p, rfl | rfl⟩ := h.eq_lower_or_upper q
          · exact .inl (congrArg h.lower (h1 p)).symm
          · exact .inr (congrArg h.upper (h2 p)).symm
        · rintro (rfl | rfl)
          exacts [h1 p, h2 p]
      exact (Nat.card_coe_set_eq {q | π q = p}).trans
        (h3 ▸ Set.ncard_pair (h.lower_ne_upper p p))

end Published3.Links.PatternedComplex
