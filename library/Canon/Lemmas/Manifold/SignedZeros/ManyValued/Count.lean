/-
The zeros of smooth maps with several values at each point.
-/
import Canon.Lemmas.Manifold.SignedZeros.Homotopy
import Canon.Lemmas.Manifold.SignedZeros.ManyValued.Basic

/-!
# The zeros of smooth many-valued maps

A smooth `N`-valued map near the `N`-valued map `F` is given by functions `g w` on the manifold, for
the vectors `w`, which do not depend on `w` near the values of `F`.  Its values at `x` are
`g (F x k) x`, its branches are the functions `g (F x k)`.  The zeros of the branches are counted
with signs.

## Main definitions

* `SignedZeros.IsAdapted κ F g x`: the maps `g w` give a smooth `N`-valued map near `x`.
* `SignedZeros.zeroSign κ f x`: the sign of a zero, and zero elsewhere.
* `SignedZeros.manyCount κ F g K`: the number of zeros of an `N`-valued map.

## Main results

* `SignedZeros.IsOrientedAtlas.ae_regular_many`: almost every value is regular.
* `SignedZeros.IsOrientedAtlas.eventually_manyCount_sub_eq`: regular values near zero are taken as
  often as zero.
-/

open Filter Function MeasureTheory Metric Set
open scoped Topology

noncomputable section

namespace SignedZeros

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

variable (κ : X → OpenPartialHomeomorph X E)

/-- The maps `g w` are **adapted** to the `N`-valued map `F` at `x`: near the values `w` of `F` they
are smooth and do not depend on `w`.  Then `y ↦ g (F y k) y` is a smooth `N`-valued map. -/
def IsAdapted (F : X → Fin N → E) (g : E → X → E) (x : X) : Prop :=
  ∀ k, (∀ᶠ y in 𝓝 x, SmoothAt κ (g (F x k)) y) ∧
    ∀ᶠ q in 𝓝 (F x k, x), g q.1 q.2 = g (F x k) q.2

open scoped Classical in
/-- The sign of the zero of `f` at `x`; it is zero if `f x` is not zero. -/
def zeroSign (f : X → E) (x : X) : ℤ :=
  if f x = 0 then jacobianSign κ f x else 0

/-- The number of zeros in `K` of the `N`-valued map `y ↦ g (F y k) y`, with signs, where `g` is
adapted to `F`: its branches near `x` are then the maps `g (F x k)`.  If `g` is not adapted, the signs
are not those of this map. -/
def manyCount (F : X → Fin N → E) (g : E → X → E) (K : Set X) : ℤ :=
  ∑ᶠ x ∈ K, ∑ k, zeroSign κ (g (F x k)) x

variable {κ} {F : X → Fin N → E} {g : E → X → E} {K K' : Set X} {x x₀ : X}

theorem zeroSign_of_ne {f : X → E} (h : f x ≠ 0) : zeroSign κ f x = 0 := if_neg h

theorem count_eq_finsum (f : X → E) (K : Set X) : count κ f K = ∑ᶠ x ∈ K, zeroSign κ f x := by
  rw [count, ← finsum_mem_inter_support_eq (zeroSign κ f) (K ∩ f ⁻¹' {0}) K ?_]
  · exact finsum_mem_congr rfl fun x hx => (if_pos hx.2).symm
  · ext x
    refine and_congr_left fun hx => and_iff_left (by_contra fun h => hx (zeroSign_of_ne h))

/-- The terms of the number of zeros vanish off the zeros. -/
theorem exists_eq_zero_of_mem_support
    (hx : x ∈ support fun x => ∑ k, zeroSign κ (g (F x k)) x) : ∃ k, g (F x k) x = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact ⟨k, by_contra fun h => hk (zeroSign_of_ne h)⟩

/-- Only the zeros matter for the number of zeros in a set. -/
theorem manyCount_congr_set (h : ∀ x k, g (F x k) x = 0 → (x ∈ K ↔ x ∈ K')) :
    manyCount κ F g K = manyCount κ F g K' :=
  finsum_mem_inter_support_eq _ _ _ <| ext fun x => and_congr_left fun hx => by
    obtain ⟨k, hk⟩ := exists_eq_zero_of_mem_support hx
    exact h x k hk

/-- A sum over a set of finite sums. -/
theorem finsum_mem_sum_comm {α β M : Type*} [AddCommMonoid M] (S : Set α) (s : Finset β)
    (f : α → β → M) (h : ∀ b ∈ s, (S ∩ support fun a => f a b).Finite) :
    ∑ᶠ a ∈ S, ∑ b ∈ s, f a b = ∑ b ∈ s, ∑ᶠ a ∈ S, f a b := by
  simp_rw [finsum_mem_def]
  rw [← finsum_sum_comm s (fun a b => S.indicator (fun a => f a b) a) fun b hb => ?_]
  · exact finsum_congr fun a => by
      by_cases ha : a ∈ S <;> simp [ha]
  · have := h b hb
    rw [← support_indicator] at this
    exact this

/-- Subtraction of a constant keeps maps adapted. -/
theorem IsAdapted.sub_const (hg : IsAdapted κ F g x) (v : E) :
    IsAdapted κ F (fun w x => g w x - v) x := fun k =>
  ⟨(hg k).1.mono fun _ hy => ContDiffAt.sub hy contDiffAt_const,
    (hg k).2.mono fun _ hq => congrArg (· - v) hq⟩

/-- A branch `y ↦ g (F y k) y` of an adapted map agrees with `g (F x k)` near `x`. -/
theorem IsAdapted.eventuallyEq {k : Fin N} (hg : IsAdapted κ F g x)
    (hF : ContinuousAt (fun y => F y k) x) : (fun y => g (F y k) y) =ᶠ[𝓝 x] g (F x k) :=
  (hF.prodMk continuousAt_id).eventually (hg k).2

namespace IsOrientedAtlas

variable (hκ : IsOrientedAtlas κ)
include hκ

theorem zeroSign_congr {f f' : X → E} (h : f =ᶠ[𝓝 x] f') : zeroSign κ f x = zeroSign κ f' x := by
  rw [zeroSign, zeroSign, h.eq_of_nhds, hκ.jacobianSign_congr h]

/-- The branches of an adapted map are smooth. -/
theorem smoothAt_branch (hg : IsAdapted κ F g x)
    (hs : ∃ π : Equiv.Perm (Fin N), ∀ k, g (F x (π k)) =ᶠ[𝓝 x] g (F x₀ k)) (k : Fin N) :
    SmoothAt κ (g (F x₀ k)) x := by
  obtain ⟨π, hπ⟩ := hs
  exact (hκ.smoothAt_congr (hπ k)).1 (hg (π k)).1.self_of_nhds

/-- Where an `N`-valued map splits, its zeros are those of the branches. -/
theorem manyCount_eq_sum_count {S : Set X}
    (hS : ∀ x ∈ S, ∃ π : Equiv.Perm (Fin N), ∀ k, g (F x (π k)) =ᶠ[𝓝 x] g (F x₀ k))
    (hfin : ∀ k, (S ∩ g (F x₀ k) ⁻¹' {0}).Finite) :
    manyCount κ F g S = ∑ k, count κ (g (F x₀ k)) S := by
  have h (x) (hx : x ∈ S) :
      ∑ k, zeroSign κ (g (F x k)) x = ∑ k, zeroSign κ (g (F x₀ k)) x := by
    obtain ⟨π, hπ⟩ := hS x hx
    rw [← Equiv.sum_comp π]
    exact Finset.sum_congr rfl fun k _ => hκ.zeroSign_congr (hπ k)
  rw [manyCount, finsum_mem_congr rfl h, finsum_mem_sum_comm]
  · exact Finset.sum_congr rfl fun k _ => (count_eq_finsum _ _).symm
  · exact fun k _ => (hfin k).subset fun x hx =>
      ⟨hx.1, by_contra fun h => hx.2 (zeroSign_of_ne h)⟩

variable [FiniteDimensional ℝ E]

/-- A point has a small compact neighbourhood on which an `N`-valued map splits into smooth
branches. -/
theorem exists_isCompact_split (hF : IsManyContinuousAt F x₀) (hg : IsAdapted κ F g x₀)
    {W : Set X} (hW : W ∈ 𝓝 x₀) : ∃ C, IsCompact C ∧ C ∈ 𝓝 x₀ ∧ C ⊆ W ∧ ∀ x ∈ C,
      (∃ π : Equiv.Perm (Fin N), ∀ k, g (F x (π k)) =ᶠ[𝓝 x] g (F x₀ k)) ∧
        ∀ k, SmoothAt κ (g (F x₀ k)) x := by
  have h := (hF.eventually_split fun k => (hg k).2).and
    ((eventually_all.2 fun k => (hg k).1).and hW)
  obtain ⟨C, hC, hxC, hCW⟩ := hκ.exists_isCompact_between isCompact_singleton
    (isOpen_interior (s := {x | _})) (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 h))
  exact ⟨C, hC, mem_interior_iff_mem_nhds.1 (hxC rfl), fun x hx => (interior_subset (hCW hx)).2.2,
    fun x hx => ⟨(interior_subset (hCW hx)).1, (interior_subset (hCW hx)).2.1⟩⟩

/-- Almost every value is regular over a compact set. -/
theorem ae_regular_many [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hK : IsCompact K) (hF : ∀ x ∈ K, IsManyContinuousAt F x) (hg : ∀ x ∈ K, IsAdapted κ F g x) :
    ∀ᵐ v ∂μ, ∀ x ∈ K, ∀ k, g (F x k) x = v → jacobianSign κ (g (F x k)) x ≠ 0 := by
  refine hK.induction_on (p := fun S => ∀ᵐ v ∂μ, ∀ x ∈ S, ∀ k, g (F x k) x = v →
    jacobianSign κ (g (F x k)) x ≠ 0) (by simp) (fun S S' hS h => ?_) (fun S S' h h' => ?_)
    fun x₀ hx₀ => ?_
  · filter_upwards [h] with v hv x hx using hv x (hS hx)
  · filter_upwards [h, h'] with v hv hv' x hx using hx.elim (hv x) (hv' x)
  · obtain ⟨C, hC, hxC, -, h⟩ := hκ.exists_isCompact_split (hF x₀ hx₀) (hg x₀ hx₀) univ_mem
    refine ⟨C, mem_nhdsWithin_of_mem_nhds hxC, ?_⟩
    filter_upwards [ae_all_iff.2 fun k => hκ.ae_regular μ hC fun x hx => (h x hx).2 k] with
      v hv x hx k hk
    obtain ⟨π, hπ⟩ := (h x hx).1
    have h1 := hπ (π.symm k)
    rw [π.apply_symm_apply] at h1
    rw [hκ.jacobianSign_congr h1]
    exact hv _ x hx (h1.eq_of_nhds.symm.trans hk)

variable [T2Space X]

/-- There are finitely many regular zeros in a compact set. -/
theorem finite_zeros_many (hK : IsCompact K) (hF : ∀ x ∈ K, IsManyContinuousAt F x)
    (hg : ∀ x ∈ K, IsAdapted κ F g x)
    (hreg : ∀ x ∈ K, ∀ k, g (F x k) x = 0 → jacobianSign κ (g (F x k)) x ≠ 0) :
    {x ∈ K | ∃ k, g (F x k) x = 0}.Finite := by
  suffices h : {x ∈ K | x ∈ K ∧ ∃ k, g (F x k) x = 0}.Finite from
    h.subset fun x hx => ⟨hx.1, hx⟩
  refine hK.induction_on (p := fun S => {x ∈ S | x ∈ K ∧ ∃ k, g (F x k) x = 0}.Finite) (by simp)
    (fun S S' hS h => h.subset fun x hx => ⟨hS hx.1, hx.2⟩) (fun S S' h h' => ?_) fun x₀ hx₀ => ?_
  · exact (h.union h').subset fun x hx => hx.1.imp (fun h => ⟨h, hx.2⟩) fun h => ⟨h, hx.2⟩
  · obtain ⟨C, hC, hxC, -, h⟩ := hκ.exists_isCompact_split (hF x₀ hx₀) (hg x₀ hx₀) univ_mem
    refine ⟨C, mem_nhdsWithin_of_mem_nhds hxC, ?_⟩
    have h1 (k : Fin N) : (C ∩ K ∩ g (F x₀ k) ⁻¹' {0}).Finite := by
      refine hκ.finite_zeros (hC.inter hK) (fun x hx => (h x hx.1).2 k) fun x hx h0 => ?_
      obtain ⟨π, hπ⟩ := (h x hx.1).1
      rw [← hκ.jacobianSign_congr (hπ k)]
      exact hreg x hx.2 _ ((hπ k).eq_of_nhds.trans h0)
    refine (finite_iUnion h1).subset ?_
    rintro x ⟨hx, hxK, k, hk⟩
    obtain ⟨π, hπ⟩ := (h x hx).1
    refine mem_iUnion.2 ⟨π.symm k, ⟨hx, hxK⟩, ?_⟩
    have h2 := hπ (π.symm k)
    rw [π.apply_symm_apply] at h2
    exact h2.eq_of_nhds.symm.trans hk

/-- The zeros in a compact set are those in small sets round them. -/
theorem manyCount_eq_finsum (hK : IsCompact K) (hF : ∀ x ∈ K, IsManyContinuousAt F x)
    (hg : ∀ x ∈ K, IsAdapted κ F g x)
    (hreg : ∀ x ∈ K, ∀ k, g (F x k) x = 0 → jacobianSign κ (g (F x k)) x ≠ 0) {Z : Set X}
    (hZ : Z.Finite) {C : X → Set X} (hd : Z.PairwiseDisjoint C) (hC : ∀ z ∈ Z, C z ⊆ K)
    (hs : ∀ z ∈ Z, ∀ x ∈ C z, ∃ π : Equiv.Perm (Fin N), ∀ k, g (F x (π k)) =ᶠ[𝓝 x] g (F z k))
    (h0 : ∀ x ∈ K, ∀ k, g (F x k) x = 0 → ∃ z ∈ Z, x ∈ C z) :
    manyCount κ F g K = ∑ᶠ z ∈ Z, ∑ k, count κ (g (F z k)) (C z) := by
  have hfin := hκ.finite_zeros_many hK hF hg hreg
  let S : Set X := {x | ∃ k, g (F x k) x = 0}
  have h1 : manyCount κ F g K = manyCount κ F g (⋃ z ∈ Z, C z ∩ S) :=
    finsum_mem_inter_support_eq _ _ _ <| ext fun x => and_congr_left fun hx => by
      obtain ⟨k, hk⟩ := exists_eq_zero_of_mem_support hx
      refine ⟨fun hxK => ?_, fun h => ?_⟩
      · obtain ⟨z, hz, hxz⟩ := h0 x hxK k hk
        exact mem_iUnion₂.2 ⟨z, hz, hxz, k, hk⟩
      · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 h
        exact hC z hz hxz.1
  have h2 : ∀ z ∈ Z, (C z ∩ S).Finite := fun z hz =>
    hfin.subset fun x hx => ⟨hC z hz hx.1, hx.2⟩
  rw [h1, manyCount, finsum_mem_biUnion (fun z hz z' hz' hzz => (hd hz hz' hzz).mono
    inter_subset_left inter_subset_left) hZ h2]
  refine finsum_mem_congr rfl fun z hz => ?_
  rw [← hκ.manyCount_eq_sum_count (hs z hz)]
  · exact manyCount_congr_set fun x k hk => and_iff_left ⟨k, hk⟩
  · refine fun k => hfin.subset fun x hx => ⟨hC z hz hx.1, ?_⟩
    obtain ⟨π, hπ⟩ := hs z hz x hx.1
    exact ⟨π k, (hπ k).eq_of_nhds.trans hx.2⟩

/-- **Values near zero**: the regular ones are taken as often as zero, if the zeros are regular
points in the interior. -/
theorem eventually_manyCount_sub_eq (hK : IsCompact K) (hF : ∀ x ∈ K, IsManyContinuousAt F x)
    (hg : ∀ x ∈ K, IsAdapted κ F g x) (hint : ∀ x ∈ K, ∀ k, g (F x k) x = 0 → x ∈ interior K)
    (hreg : ∀ x ∈ K, ∀ k, g (F x k) x = 0 → jacobianSign κ (g (F x k)) x ≠ 0) :
    ∀ᶠ v in 𝓝 (0 : E), (∀ x ∈ K, ∀ k, g (F x k) x = v → jacobianSign κ (g (F x k)) x ≠ 0) →
      manyCount κ F (fun w x => g w x - v) K = manyCount κ F g K := by
  have hfin := hκ.finite_zeros_many hK hF hg hreg
  set Z := {x ∈ K | ∃ k, g (F x k) x = 0}
  obtain ⟨U, hU, hd⟩ := hfin.t2_separation
  have hC : ∀ z ∈ Z, ∃ C, IsCompact C ∧ C ∈ 𝓝 z ∧ C ⊆ U z ∩ K ∧ ∀ x ∈ C,
      (∃ π : Equiv.Perm (Fin N), ∀ k, g (F x (π k)) =ᶠ[𝓝 x] g (F z k)) ∧
        ∀ k, SmoothAt κ (g (F z k)) x := fun z ⟨hz, k, hk⟩ =>
    hκ.exists_isCompact_split (hF z hz) (hg z hz) (inter_mem ((hU z).2.mem_nhds (hU z).1)
      (mem_interior_iff_mem_nhds.1 (hint z hz k hk)))
  choose! C hC hzC hCU hCs using hC
  have hCK : ∀ z ∈ Z, C z ⊆ K := fun z hz => (hCU z hz).trans inter_subset_right
  have hdC : Z.PairwiseDisjoint C := fun z hz z' hz' hzz => (hd hz hz' hzz).mono
    ((hCU z hz).trans inter_subset_left) ((hCU z' hz').trans inter_subset_left)
  -- the zeros of a branch
  have h1 : ∀ z ∈ Z, ∀ x ∈ C z, ∀ k, g (F z k) x = 0 →
      x = z ∧ jacobianSign κ (g (F z k)) x ≠ 0 := fun z hz x hx k hk => by
    obtain ⟨π, hπ⟩ := (hCs z hz x hx).1
    have h2 := (hπ k).eq_of_nhds.trans hk
    have hxZ : x ∈ Z := ⟨hCK z hz hx, _, h2⟩
    refine ⟨by_contra fun hne => disjoint_left.1 (hd hxZ hz hne) (hU x).1 (hCU z hz hx).1, ?_⟩
    rw [← hκ.jacobianSign_congr (hπ k)]
    exact hreg x hxZ.1 _ h2
  have h2 : ∀ᶠ v in 𝓝 (0 : E), ∀ z ∈ Z, ∀ k,
      count κ (fun x => g (F z k) x - v) (C z) = count κ (g (F z k)) (C z) :=
    (eventually_all_finite hfin).2 fun z hz => eventually_all.2 fun k =>
      hκ.eventually_count_sub_eq (hC z hz) (fun x hx => (hCs z hz x hx).2 k)
        (fun x hx h0 => (h1 z hz x hx k h0).1.symm ▸ mem_interior_iff_mem_nhds.2 (hzC z hz))
        fun x hx h0 => (h1 z hz x hx k h0).2
  -- elsewhere there are no zeros
  obtain ⟨m, hm, hmK⟩ := exists_pos_le_norm_many
    (hK.diff (isOpen_biUnion fun z (_ : z ∈ Z) => isOpen_interior (s := C z)))
    (fun x hx => (hF x hx.1).comp_adapted (fun k => (hg x hx.1 k).2) fun k =>
      hκ.continuousAt (hg x hx.1 k).1.self_of_nhds) fun x hx k hk =>
      hx.2 (mem_biUnion (show x ∈ Z from ⟨hx.1, k, hk⟩)
        (mem_interior_iff_mem_nhds.2 (hzC x ⟨hx.1, k, hk⟩)))
  have h3 : ∀ v : E, ‖v‖ < m → ∀ x ∈ K, ∀ k, g (F x k) x = v → ∃ z ∈ Z, x ∈ C z :=
    fun v hv x hx k hk => by
      by_contra! h
      have := hmK x ⟨hx, fun h' => by
        obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 h'
        exact h z hz (interior_subset hxz)⟩ k
      rw [hk] at this
      exact this.not_gt hv
  filter_upwards [h2, ball_mem_nhds 0 hm] with v hv hvm hvr
  rw [hκ.manyCount_eq_finsum hK hF hg hreg hfin hdC hCK (fun z hz x hx => (hCs z hz x hx).1)
    (h3 0 (by simpa using hm)), hκ.manyCount_eq_finsum (g := fun w x => g w x - v) hK hF
      (fun x hx => (hg x hx).sub_const v) (fun x hx k hk => ?_) hfin hdC hCK (fun z hz x hx => ?_)
      fun x hx k hk => h3 v (by simpa using hvm) x hx k (sub_eq_zero.1 hk)]
  · exact finsum_mem_congr rfl fun z hz => Finset.sum_congr rfl fun k _ => hv z hz k
  · rw [jacobianSign_sub_const]
    exact hvr x hx k (sub_eq_zero.1 hk)
  · obtain ⟨π, hπ⟩ := (hCs z hz x hx).1
    exact ⟨π, fun k => (hπ k).mono fun y hy => congrArg (· - v) hy⟩

end IsOrientedAtlas

end SignedZeros
