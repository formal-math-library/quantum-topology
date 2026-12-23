import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowExclusion
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The Koszul complex of a regular sequence

With a first column of zeros the Koszul differential lowers the size of a set of rows by one.
If each entry of the second column is regular modulo the earlier ones, this complex is exact
away from the empty set.
-/

namespace Canon.LinkHomology.KhovanovRozansky

/-- Each entry is regular modulo the ideal of the earlier ones. -/
def IsRegularColumn {R : Type*} [CommRing R] {m : ℕ} (b : Fin m → R) : Prop :=
  ∀ (r : Fin m) (x : R), b r * x ∈ Ideal.span (b '' Set.Iio r) → x ∈ Ideal.span (b '' Set.Iio r)

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The coefficient at the empty set of an image is in the ideal of the column, and at every set
the differential only reads larger sets. -/
lemma koszulDifferential_zero_apply (b : Fin m → R) (v : Finset (Fin m) → R)
    (S : Finset (Fin m)) :
    koszulDifferential 0 b v S = ∑ i ∈ Sᶜ, koszulSign S i * b i * v (insert i S) := by
  show (∑ i ∈ S, koszulSign (S.erase i) i * (0 : Fin m → R) i * v (S.erase i)) + _ = _
  rw [Finset.sum_eq_zero fun i _ => by rw [Pi.zero_apply, mul_zero, zero_mul], zero_add]

/-- The Koszul differential with first column zero squares to zero. -/
lemma koszulDifferential_zero_sq (b : Fin m → R) (v : Finset (Fin m) → R) :
    koszulDifferential 0 b (koszulDifferential 0 b v) = 0 := by
  rw [koszulDifferential_sq]
  simp

/-- The tail of a regular column is regular modulo the first entry. -/
lemma IsRegularColumn.tail {b : Fin (m + 1) → R} (hb : IsRegularColumn b) :
    IsRegularColumn (fun i => Ideal.Quotient.mk (Ideal.span {b 0}) (b i.succ)) := by
  intro r x hx
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  set π := Ideal.Quotient.mk (Ideal.span {b 0})
  have hset : b '' Set.Iio r.succ = insert (b 0) ((fun i => b i.succ) '' Set.Iio r) := by
    ext y
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, by simpa using hi, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, Fin.succ_pos r, rfl⟩
      · exact ⟨j.succ, by simpa using hj, rfl⟩
  have hcomap : (Ideal.span ((fun i => π (b i.succ)) '' Set.Iio r)).comap π =
      Ideal.span (b '' Set.Iio r.succ) := by
    rw [show (fun i : Fin m => π (b i.succ)) '' Set.Iio r =
        π '' ((fun i => b i.succ) '' Set.Iio r) from (Set.image_image _ _ _).symm,
      ← Ideal.map_span, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, hset, Ideal.span_insert, sup_comm]
  rw [← Ideal.mem_comap, hcomap]
  apply hb
  rw [← hcomap, Ideal.mem_comap, map_mul]
  exact hx

/-- The first entry of a regular column is regular. -/
lemma IsRegularColumn.mul_zero_imp {b : Fin (m + 1) → R} (hb : IsRegularColumn b) {x : R}
    (h : b 0 * x = 0) : x = 0 := by
  have := hb 0 x (by
    rw [h]
    exact Ideal.zero_mem _)
  simpa using this

/-- The Koszul complex of a regular column is exact away from the empty set. -/
theorem IsRegularColumn.exact : ∀ {m : ℕ} {R : Type*} [CommRing R] {b : Fin m → R},
    IsRegularColumn b → ∀ v, v ∅ = 0 → koszulDifferential 0 b v = 0 →
      ∃ u, koszulDifferential 0 b u = v := by
  intro m
  induction m with
  | zero =>
    intro R _ b _ v h0 _
    exact ⟨0, funext fun S => by rw [map_zero, Subsingleton.elim S ∅, h0]; rfl⟩
  | succ m ih =>
    intro R _ b hb v h0 hv
    let π : R →ₐ[ℤ] R ⧸ Ideal.span {b 0} := (Ideal.Quotient.mk (Ideal.span {b 0})).toIntAlgHom
    have hπ0 : π (b 0) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    have hrest : rowRest π 0 (0 : Fin (m + 1) → R) = 0 := funext fun i => map_zero π
    have hcomm : ∀ w, rowProjection π 0 (koszulDifferential 0 b w) =
        koszulDifferential 0 (rowRest π 0 b) (rowProjection π 0 w) := fun w => by
      rw [rowProjection_koszulDifferential (a := 0) hπ0, hrest]
    have hbr : rowRest π 0 b = fun i => Ideal.Quotient.mk (Ideal.span {b 0}) (b i.succ) :=
      funext fun i => by simp only [rowRest, Fin.succAbove_zero, π]; rfl
    obtain ⟨u', hu'⟩ := ih (b := rowRest π 0 b) (hbr ▸ hb.tail) (rowProjection π 0 v)
      (by simp [rowProjection, withRow, h0]) (by rw [← hcomm, hv, map_zero])
    let u : Finset (Fin (m + 1)) → R := fun S => Function.surjInv
      (f := Ideal.Quotient.mk (Ideal.span {b 0})) Ideal.Quotient.mk_surjective
      (u' (withoutRow 0 S))
    have hu : rowProjection π 0 u = u' := funext fun S => by
      show Ideal.Quotient.mk _ (u (withRow 0 S)) = _
      simp only [u]
      refine (Function.surjInv_eq (f := Ideal.Quotient.mk (Ideal.span {b 0}))
        Ideal.Quotient.mk_surjective _).trans ?_
      rw [withoutRow_withRow]
    set v₁ := v - koszulDifferential 0 b u with hv₁
    have hdiv : ∀ S, (0 : Fin (m + 1)) ∉ S → b 0 ∣ v₁ S := fun S hS => by
      have h := congrFun (show rowProjection π 0 v₁ = 0 by
        rw [hv₁, map_sub, hcomm, hu, hu', sub_self]) (withoutRow 0 S)
      rw [rowProjection, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        withRow_withoutRow hS] at h
      exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
    choose q hq using hdiv
    classical
    let u₂ : Finset (Fin (m + 1)) → R := fun S => if h : (0 : Fin (m + 1)) ∈ S then
      koszulSign (S.erase 0) 0 * q (S.erase 0) (Finset.notMem_erase 0 S) else 0
    set v₂ := v₁ - koszulDifferential 0 b u₂ with hv₂
    have hout : ∀ S, (0 : Fin (m + 1)) ∉ S → v₂ S = 0 := fun S hS => by
      rw [hv₂, Pi.sub_apply, koszulDifferential_zero_apply,
        Finset.sum_eq_single_of_mem 0 (by simpa using hS) fun i _ hi => by
          simp [u₂, Finset.mem_insert, hS, Ne.symm hi]]
      simp only [u₂, Finset.mem_insert_self, dif_pos]
      simp only [Finset.erase_insert hS]
      rw [show koszulSign S 0 * b 0 * (koszulSign S 0 * q S hS) =
          (koszulSign S 0 * koszulSign S 0) * (b 0 * q S hS) by ring, koszulSign, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_mul, ← hq S hS, sub_self]
    have hcyc : koszulDifferential 0 b v₂ = 0 := by
      rw [hv₂, hv₁, map_sub, map_sub, hv, koszulDifferential_zero_sq,
        koszulDifferential_zero_sq]
      simp
    refine ⟨u + u₂, ?_⟩
    rw [map_add]
    suffices h : v₂ = 0 by
      rw [hv₂, hv₁, sub_sub, sub_eq_zero] at h
      exact h.symm
    funext S
    by_cases hS : (0 : Fin (m + 1)) ∈ S
    swap
    · exact hout S hS
    have h := congrFun hcyc (S.erase 0)
    rw [koszulDifferential_zero_apply,
      Finset.sum_eq_single_of_mem 0 (by simp) fun i _ hi => by
        rw [hout _ (by simp [Ne.symm hi]), mul_zero],
      Finset.insert_erase hS, Pi.zero_apply, mul_assoc] at h
    refine hb.mul_zero_imp ?_
    rcases neg_one_pow_eq_or R ((S.erase 0).filter fun t => (0 : Fin (m + 1)) < t).card with
      hs | hs <;> simpa [koszulSign, hs] using h

end Canon.LinkHomology.KhovanovRozansky
