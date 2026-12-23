import Canon.Other.Proofs.Lemmas.Knot.Drawing.Reparam
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Path

/-!
# Runs along a link between crossings

A run follows a component forwards over points without crossings, an arc less than once round and
with no crossing at its ends either. Runs follow one another, and where two links agree and point
the same way a run of one is a run of the other.

## Main definitions

* `Link.IsRun`, `Link.IsArc`.

## Main results

* `Link.IsRun.trans`, `Link.IsRun.transfer`, `Link.exists_arc_of_injOn`.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.Link

variable {L K : Link}

/-- From `p` forwards to `q` some component of the link runs through exactly the points of `P`,
and no parameter strictly between is a double point of the projection. -/
def IsRun (L : Link) (p q : EuclideanSpace ℝ (Fin 3)) (P : Set (EuclideanSpace ℝ (Fin 3))) :
    Prop :=
  ∃ i s t, s < t ∧ L.curve i s = p ∧ L.curve i t = q ∧ L.curve i '' Icc s t = P ∧
    ∀ u ∈ Ioo s t, ¬ L.IsDoublePoint (i, u)

/-- From `p` forwards to `q`, less than once round, some component of the link runs through exactly
the points of `P`, none of which is a double point of the projection. -/
def IsArc (L : Link) (p q : EuclideanSpace ℝ (Fin 3)) (P : Set (EuclideanSpace ℝ (Fin 3))) :
    Prop :=
  ∃ i s t, s < t ∧ t < s + 1 ∧ L.curve i s = p ∧ L.curve i t = q ∧ L.curve i '' Icc s t = P ∧
    ∀ u ∈ Icc s t, ¬ L.IsDoublePoint (i, u)

/-- An arc is a run. -/
theorem IsArc.isRun {p q : EuclideanSpace ℝ (Fin 3)} {P : Set (EuclideanSpace ℝ (Fin 3))}
    (h : L.IsArc p q P) : L.IsRun p q P :=
  let ⟨i, s, t, hst, _, hs, ht, hP, hclear⟩ := h
  ⟨i, s, t, hst, hs, ht, hP, fun u hu => hclear u (Ioo_subset_Icc_self hu)⟩

/-- Being a double point depends on the point of space only. -/
theorem isDoublePoint_iff_mem (i : Fin L.numComponents) (u : ℝ) :
    L.IsDoublePoint (i, u) ↔
      ∃ y ∈ L.image, y ≠ L.curve i u ∧ (y 0, y 1) = L.shadow i u := by
  rw [isDoublePoint_iff_exists]
  constructor
  · rintro ⟨⟨k, v⟩, hne, he⟩
    exact ⟨L.curve k v, mem_iUnion.2 ⟨k, v, rfl⟩, fun e => hne (L.eq_imp _ _ _ _ e), he⟩
  · rintro ⟨y, hy, hne, he⟩
    obtain ⟨k, v, rfl⟩ := mem_iUnion.1 hy
    exact ⟨(k, v), fun e => hne (L.curve_eq_of_sameParam e).symm, he⟩

/-- A point in the same place as a point of the link has the same double points. -/
theorem isDoublePoint_iff_of_curve_eq {i k : Fin L.numComponents} {u v : ℝ}
    (h : L.curve i u = L.curve k v) : L.IsDoublePoint (i, u) ↔ L.IsDoublePoint (k, v) := by
  simp only [isDoublePoint_iff_mem, shadow, h]

namespace IsRun

variable {p q m : EuclideanSpace ℝ (Fin 3)} {P Q : Set (EuclideanSpace ℝ (Fin 3))}

/-- A run consists of points of the link. -/
theorem subset_image (h : L.IsRun p q P) : P ⊆ L.image := by
  obtain ⟨i, s, t, -, -, -, rfl, -⟩ := h
  exact image_subset_iff.2 fun u _ => mem_iUnion.2 ⟨i, u, rfl⟩

/-- A run contains its ends. -/
theorem left_mem (h : L.IsRun p q P) : p ∈ P ∧ q ∈ P := by
  obtain ⟨i, s, t, hst, rfl, rfl, rfl, -⟩ := h
  exact ⟨⟨s, left_mem_Icc.2 hst.le, rfl⟩, ⟨t, right_mem_Icc.2 hst.le, rfl⟩⟩

/-- Runs follow one another at a point without a crossing. -/
theorem trans (h : L.IsRun p m P) (h' : L.IsRun m q Q)
    (hm : ∀ i u, L.curve i u = m → ¬ L.IsDoublePoint (i, u)) : L.IsRun p q (P ∪ Q) := by
  obtain ⟨i, s, t, hst, hs, ht, hP, hclear⟩ := h
  obtain ⟨i', s', t', hst', hs', ht', hQ, hclear'⟩ := h'
  obtain ⟨rfl, k, hk⟩ := L.eq_imp _ _ _ _ (hs'.trans ht.symm)
  have hshift : ∀ u, L.curve i' (u + k) = L.curve i' u := fun u => L.curve_add_int i' u k
  refine ⟨i', s, t' + k, by linarith, hs, by rw [hshift, ht'], ?_, fun u hu => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hst.le (by linarith : t ≤ t' + k), image_union, hP, hk]
    congr 1
    rw [← hQ]
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u - k, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by
        rw [← hshift (u - k), sub_add_cancel]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u + k, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hshift u⟩
  · rcases lt_trichotomy u t with e | e | e
    · exact hclear u ⟨hu.1, e⟩
    · exact e ▸ hm i' t ht
    · intro hdp
      refine hclear' (u - k) ⟨by linarith, by linarith [hu.2]⟩ ?_
      rwa [isDoublePoint_iff_of_curve_eq (i := i') (k := i') (u := u - k) (v := u)
        (by rw [← hshift (u - k), sub_add_cancel])]

end IsRun

/-- Two links that agree outside a set of the plane have the same double points there. -/
theorem isDoublePoint_iff_of_diff_eq {U : Set (ℝ × ℝ)}
    (hsame : L.image \ {x | (x 0, x 1) ∈ U} = K.image \ {x | (x 0, x 1) ∈ U})
    {i : Fin L.numComponents} {k : Fin K.numComponents} {u v : ℝ} (hu : L.shadow i u ∉ U)
    (h : K.curve k v = L.curve i u) : K.IsDoublePoint (k, v) ↔ L.IsDoublePoint (i, u) := by
  have hsh : K.shadow k v = L.shadow i u := by simp [shadow, h]
  rw [isDoublePoint_iff_mem, isDoublePoint_iff_mem, hsh, h]
  refine exists_congr fun y => ⟨fun ⟨hy, hne, he⟩ => ?_, fun ⟨hy, hne, he⟩ => ?_⟩
  · exact ⟨(hsame.superset ⟨hy, show (y 0, y 1) ∉ U from he ▸ hu⟩).1, hne, he⟩
  · exact ⟨(hsame.subset ⟨hy, show (y 0, y 1) ∉ U from he ▸ hu⟩).1, hne, he⟩

/-- A run outside a set of the plane is a run of every link that agrees outside it and points the
same way there. -/
theorem IsRun.transfer {U : Set (ℝ × ℝ)}
    (hsame : L.image \ {x | (x 0, x 1) ∈ U} = K.image \ {x | (x 0, x 1) ∈ U})
    (hdir : ∀ i u k v, L.shadow i u ∉ U → K.curve k v = L.curve i u →
      ∃ c : ℝ, 0 < c ∧ deriv (L.curve i) u = c • deriv (K.curve k) v)
    {p q : EuclideanSpace ℝ (Fin 3)} {P : Set (EuclideanSpace ℝ (Fin 3))} (h : L.IsRun p q P)
    (hout : ∀ x ∈ P, (x 0, x 1) ∉ U) : K.IsRun p q P := by
  obtain ⟨i, s, t, hst, rfl, rfl, rfl, hclear⟩ := h
  have hU : ∀ u ∈ Icc s t, L.shadow i u ∉ U := fun u hu => hout _ ⟨u, hu, rfl⟩
  have hmem : ∀ u ∈ Icc s t, L.curve i u ∈ K.image := fun u hu =>
    (hsame.subset ⟨mem_iUnion.2 ⟨i, u, rfl⟩, hU u hu⟩).1
  obtain ⟨k, v, hv⟩ := mem_iUnion.1 (hmem s (left_mem_Icc.2 hst.le))
  obtain ⟨φ, hφ, hφs, hcurve⟩ := K.exists_lift (k := k) (left_mem_Icc.2 hst.le)
    (L.smooth i).continuous.continuousOn hmem hv
  have hmono := strictMonoOn_lift hφ hcurve fun u hu => by
    have hu' := Ioo_subset_Icc_self hu
    obtain ⟨c, hc, hd⟩ := hdir i u k (φ u) (hU u hu') (hcurve u hu')
    exact ⟨c, hc, hd ▸ ((L.smooth i).differentiable (by simp) u).hasDerivAt⟩
  have himage : φ '' Icc s t = Icc (φ s) (φ t) := by
    refine subset_antisymm ?_ (intermediate_value_Icc hst.le hφ)
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hmono.monotoneOn (left_mem_Icc.2 hst.le) hu hu.1,
      hmono.monotoneOn hu (right_mem_Icc.2 hst.le) hu.2⟩
  refine ⟨k, φ s, φ t, hmono (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) hst,
    hcurve s (left_mem_Icc.2 hst.le), hcurve t (right_mem_Icc.2 hst.le), ?_, fun w hw => ?_⟩
  · rw [← himage, image_image]
    exact image_congr hcurve
  · obtain ⟨u, hu, rfl⟩ := himage.superset (Ioo_subset_Icc_self hw)
    have hu' : u ∈ Ioo s t := by
      refine ⟨lt_of_le_of_ne hu.1 fun e => ?_, lt_of_le_of_ne hu.2 fun e => ?_⟩
      · exact hw.1.ne (congrArg φ e)
      · exact hw.2.ne (congrArg φ e)
    rw [isDoublePoint_iff_of_diff_eq hsame (hU u hu) (hcurve u hu)]
    exact hclear u hu'

/-- An injective path without crossings in the points of a link is an arc, one way or the other. -/
theorem exists_arc_of_injOn {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : ℝ} (hab : a < b)
    (hγ : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b))
    (hmem : ∀ s ∈ Icc a b, γ s ∈ L.image)
    (hclear : ∀ s ∈ Icc a b, ∀ i u, L.curve i u = γ s → ¬ L.IsDoublePoint (i, u)) :
    L.IsArc (γ a) (γ b) (γ '' Icc a b) ∨ L.IsArc (γ b) (γ a) (γ '' Icc a b) := by
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  obtain ⟨k, v, hv⟩ := mem_iUnion.1 (hmem a ha)
  obtain ⟨φ, hφ, -, hcurve⟩ := L.exists_lift (k := k) ha hγ hmem hv
  have hφinj : InjOn φ (Icc a b) := fun x hx y hy e => hinj hx hy (by
    rw [← hcurve x hx, ← hcurve y hy, e])
  have himg : ∀ S : Set ℝ, φ '' Icc a b = S → L.curve k '' S = γ '' Icc a b := fun S hS => by
    rw [← hS, image_image]
    exact image_congr hcurve
  have hin : ∀ S : Set ℝ, φ '' Icc a b = S → ∀ w ∈ S, ¬ L.IsDoublePoint (k, w) := by
    rintro S rfl _ ⟨s, hs, rfl⟩
    exact hclear s hs k _ (hcurve s hs)
  -- less than once round, as the path is injective
  have hshort : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, φ '' Icc a b = Icc (φ x) (φ y) →
      φ y < φ x + 1 := fun x hx y _ hI => by
    by_contra hle
    obtain ⟨z, hz, e⟩ := hI.superset (show φ x + 1 ∈ Icc (φ x) (φ y) from
      ⟨by linarith, not_lt.1 hle⟩)
    obtain rfl := hinj hz hx (by rw [← hcurve z hz, e, L.periodic k (φ x), hcurve x hx])
    linarith
  rcases le_total (φ a) (φ b) with hle | hle
  · have hlt : φ a < φ b := lt_of_le_of_ne hle fun e => hab.ne (hφinj ha hb e)
    have hmono := hφ.strictMonoOn_of_injOn_Icc hab.le hle hφinj
    have hI : φ '' Icc a b = Icc (φ a) (φ b) := by
      refine subset_antisymm ?_ (intermediate_value_Icc hab.le hφ)
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hmono.monotoneOn ha hu hu.1, hmono.monotoneOn hu hb hu.2⟩
    exact Or.inl ⟨k, φ a, φ b, hlt, hshort a ha b hb hI, hcurve a ha, hcurve b hb, himg _ hI,
      hin _ hI⟩
  · have hlt : φ b < φ a := lt_of_le_of_ne hle fun e => hab.ne' (hφinj hb ha e)
    have hanti := hφ.strictAntiOn_of_injOn_Icc hab.le hle hφinj
    have hI : φ '' Icc a b = Icc (φ b) (φ a) := by
      refine subset_antisymm ?_ (intermediate_value_Icc' hab.le hφ)
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hanti.antitoneOn hu hb hu.2, hanti.antitoneOn ha hu hu.1⟩
    exact Or.inr ⟨k, φ b, φ a, hlt, hshort b hb a ha hI, hcurve b hb, hcurve a ha, himg _ hI,
      hin _ hI⟩

end Canon.Link
