/-
Small simplices in a space with an attached cell.
-/
import Canon.Lemmas.SingularHomology.SegmentClasses
import Canon.Lemmas.StatementNotions.ContinuousFamilies.HomeoSpace
import Canon.Lemmas.StatementNotions.PLPolytope.Cone

/-!
# Chains in an attached cell are pushed out of its core

Let a cell be attached to a closed set `Q`, and let `A` be a class of singular simplices that is
closed under the piecewise-linear motions of the cell.  A chain whose boundary lies in the class is
homologous, relative to the class, to a chain that avoids the core of the cell.

## Main results

* `SingularSubdivision.exists_sub_sbdry_sub_mem_of_cell`
-/

open Set Finsupp Manifold.DeRhamPeriods PLBlob
open DefectTQFT (IsPiecewiseAffine)

noncomputable section

namespace SingularSubdivision

/-- A chain is the sum of the part where a property holds and of the rest. -/
theorem exists_add_eq_of_forall_support {ι : Type*} (p : ι → Prop) (e : ι →₀ ℤ) :
    ∃ a b : ι →₀ ℤ, a + b = e ∧ (∀ i ∈ a.support, i ∈ e.support ∧ p i) ∧
      ∀ i ∈ b.support, i ∈ e.support ∧ ¬ p i := by
  classical
  exact ⟨e.filter p, e.filter (¬ p ·), filter_add_filter_not _ _, by simp, by simp⟩

/-- **Chains are pushed out of small sets.**  Let the class `A` be closed under the segments in the
sets of `𝒮`.  If a subset `Z` of the space is covered by `W` and sets of `𝒮`, then a chain in `Z`
whose boundary lies in the class is homologous, relative to the class, to one in `W` and the sets of
`𝒮` that meet it. -/
theorem IsSegmentClass.exists_sub_sbdry_sub_mem {X : Type*} [TopologicalSpace X]
    {𝒮 𝒰 : Set (Set X)} {s : X × X × ℝ → X} {A : ∀ n, Set C(Splx n, X)}
    (h : IsSegmentClass 𝒮 s A) (h𝒰 : ⋃ U ∈ 𝒰, interior U = univ) {Z W W' : Set X}
    (hZ : ∀ U ∈ 𝒰, Z ∩ U ⊆ W ∨ ∃ S ∈ 𝒮, Z ∩ U ⊆ S) (h𝒮 : ∀ S ∈ 𝒮, S ⊆ Z) (hW : W ⊆ W')
    (hW' : ∀ S ∈ 𝒮, (S ∩ W).Nonempty → S ⊆ W') {n : ℕ} {c : SChain X (n + 1)}
    (hc : c ∈ chainsIn Z (n + 1)) (hb : sbdry X n c ∈ supported ℤ ℤ (A n)) :
    ∃ b ∈ chainsIn Z (n + 2), ∃ c' ∈ chainsIn W' (n + 1),
      c - sbdry X (n + 1) b - c' ∈ supported ℤ ℤ (A (n + 1)) := by
  have hA := h.isAffineStable
  have hhop {k : ℕ} {e : SChain X k} (he : e ∈ chainsIn Z k) : hop 𝒰 k e ∈ chainsIn Z (k + 1) :=
    smallSupp_iff_mem_chainsIn.1 (smallSupp_iff_mem_chainsIn.2 he).map_hop
  obtain ⟨e, he⟩ : ∃ e, e = c - sbdry X (n + 1) (hop 𝒰 (n + 1) c) - hop 𝒰 n (sbdry X n c) :=
    ⟨_, rfl⟩
  have heZ : e ∈ chainsIn Z (n + 1) := he ▸
    sub_mem (sub_mem hc (sbdry_mem_chainsIn (hhop hc))) (hhop (sbdry_mem_chainsIn hc))
  have hbe : sbdry X n e ∈ supported ℤ ℤ (A n) := by
    rw [he, map_sub, map_sub, sbdry_sbdry, sub_zero]
    exact sub_mem hb (hA.sbdry_mem (hA.hop_mem 𝒰 hb))
  -- the simplices in the small sets, and the others
  obtain ⟨e₁, e₀, he₁₀, h₁, h₀'⟩ := exists_add_eq_of_forall_support (IsSmall 𝒮) e
  have h₀ : e₀ ∈ chainsIn W (n + 1) := fun σ hσ => by
    obtain ⟨hσe, hσ'⟩ := h₀' σ hσ
    obtain ⟨U, hU, hσU⟩ := (he ▸ smallSupp_sub_hop h𝒰 c : SmallSupp 𝒰 e) σ hσe
    have hσZ : range σ ⊆ Z ∩ U := subset_inter (heZ hσe) hσU
    obtain h | ⟨S, hS, h⟩ := hZ U hU
    · exact hσZ.trans h
    · exact absurd ⟨S, hS, hσZ.trans h⟩ hσ'
  -- the boundary of the small part
  obtain ⟨α, β, hαβ, hα, hβ⟩ := exists_add_eq_of_forall_support (· ∈ A n) (sbdry X n e₁)
  have h₁' : SmallSupp 𝒮 (sbdry X n e₁) := SmallSupp.map_sbdry fun σ hσ => (h₁ σ hσ).2
  have hβW {σ} (hσ : σ ∈ β.support) : range σ ⊆ W := by
    obtain ⟨hσ₁, hσA⟩ := hβ σ hσ
    have h0 : sbdry X n e σ = 0 := notMem_support_iff.1 fun h => hσA (hbe h)
    rw [← he₁₀, map_add, Finsupp.add_apply] at h0
    exact sbdry_mem_chainsIn h₀ (mem_support_iff.2 fun h =>
      mem_support_iff.1 hσ₁ (by rwa [h, add_zero] at h0))
  have hFβ : segmentFill s n β ∈ chainsIn W' (n + 1) :=
    map_mem_of_single (T := β.support) (fun _ h => h) _ _ fun σ hσ => by
      obtain ⟨S, hS, hσS⟩ := h₁' σ (hβ σ hσ).1
      exact chainsIn_mono (hW' S hS ⟨σ (stdSimplex.vertex 0), hσS ⟨_, rfl⟩, hβW hσ ⟨_, rfl⟩⟩)
        (h.segmentFill_mem_chainsIn hS n (single_mem_chainsIn hσS 1))
  have hFα : segmentFill s n α ∈ supported ℤ ℤ (A (n + 1)) :=
    map_mem_of_single (T := α.support) (fun _ h => h) _ _ fun σ hσ => by
      obtain ⟨S, hS, hσS⟩ := h₁' σ (hα σ hσ).1
      exact h.segmentFill_mem hS n (single_mem_chainsIn hσS 1)
        (single_mem_supported ℤ 1 (hα σ hσ).2)
  have hF₁ : segmentFill s (n + 1) e₁ ∈ chainsIn Z (n + 2) :=
    map_mem_of_single (T := e₁.support) (fun _ h => h) _ _ fun σ hσ => by
      obtain ⟨S, hS, hσS⟩ := (h₁ σ hσ).2
      exact chainsIn_mono (h𝒮 S hS) (h.segmentFill_mem_chainsIn hS _ (single_mem_chainsIn hσS 1))
  have hF : e₁ - sbdry X (n + 1) (segmentFill s (n + 1) e₁) - segmentFill s n (sbdry X n e₁) ∈
      supported ℤ ℤ (A (n + 1)) :=
    map_mem_of_single (T := e₁.support) (fun _ h => h) (LinearMap.id -
      sbdry X (n + 1) ∘ₗ segmentFill s (n + 1) - segmentFill s n ∘ₗ sbdry X n) _ fun σ hσ => by
        obtain ⟨S, hS, hσS⟩ := (h₁ σ hσ).2
        exact h.sub_segmentFill_mem hS n (single_mem_chainsIn hσS 1)
  refine ⟨hop 𝒰 (n + 1) c + segmentFill s (n + 1) e₁, add_mem (hhop hc) hF₁,
    e₀ + segmentFill s n β, add_mem (chainsIn_mono hW h₀) hFβ, ?_⟩
  convert add_mem (add_mem hF hFα) (hA.hop_mem 𝒰 hb) using 1
  have h2 : c = e₁ + e₀ + sbdry X (n + 1) (hop 𝒰 (n + 1) c) + hop 𝒰 n (sbdry X n c) := by
    rw [he₁₀, he]
    abel
  rw [← hαβ, map_add, map_add, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  exact h2.trans (by abel)

variable {d : ℕ}

theorem max_min_mem_uIcc {x y t : ℝ} (ht : t ≤ 1) :
    max (min x (y + 1 - t)) (y - 1 + t) ∈ uIcc x y := by
  refine ⟨?_, max_le (min_le_of_left_le le_sup_left) (le_sup_of_le_right (by linarith))⟩
  obtain h | h := le_total x y
  · exact inf_le_of_left_le (le_max_of_le_left (le_min le_rfl (by linarith)))
  · exact inf_le_of_right_le (le_max_of_le_left (le_min h (by linarith)))

/-- The piecewise-linear segment from `x` to `y` in the cube. -/
def cubeSegment (t : Icc (0 : ℝ) 1) (y x : cube d) : cube d :=
  ⟨fun i => max (min (x.1 i) (y.1 i + 1 - t)) (y.1 i - 1 + t), fun i =>
    (le_inf (x.2.1 i) (y.2.1 i)).trans (max_min_mem_uIcc t.2.2).1, fun i =>
      (max_min_mem_uIcc t.2.2).2.trans (sup_le (x.2.2 i) (y.2.2 i))⟩

theorem cubeSegment_zero (y x : cube d) : cubeSegment 0 y x = x := by
  refine Subtype.ext (funext fun i => ?_)
  have h1 : x.1 i ≤ 1 := x.2.2 i
  have h2 : 0 ≤ y.1 i := y.2.1 i
  have h3 : 0 ≤ x.1 i := x.2.1 i
  have h4 : y.1 i ≤ 1 := y.2.2 i
  show max (min (x.1 i) (y.1 i + 1 - 0)) (y.1 i - 1 + 0) = _
  rw [min_eq_left (by linarith), max_eq_left (by linarith)]

theorem cubeSegment_one (y x : cube d) : cubeSegment 1 y x = y := by
  refine Subtype.ext (funext fun i => ?_)
  show max (min (x.1 i) (y.1 i + 1 - 1)) (y.1 i - 1 + 1) = _
  rw [add_sub_cancel_right, sub_add_cancel, max_eq_right (min_le_right _ _)]

theorem isPLFamily_cubeSegment (y : cube d) :
    IsPLFamily fun t : Icc (0 : ℝ) 1 => cubeSegment t y := by
  have hf : IsPiecewiseAffine fun (z : ℝ × (Fin d → ℝ)) (i : Fin d) =>
      max (min (z.2 i) (y.1 i + 1 - z.1)) (y.1 i - 1 + z.1) :=
    .pi fun i => .max (.min (.apply .snd i) (.sub (.const _) .fst)) (.add (.const _) .fst)
  exact isPL_of_isPiecewiseAffine hf (P := Icc (0 : ℝ) 1 ×ˢ cube d) (Q := cube d)
    fun z hz => (cubeSegment ⟨z.1, hz.1⟩ y ⟨z.2, hz.2⟩).2

variable {Y : Type*} [TopologicalSpace Y] (Q : Set Y) (χ : C(cube d, Y))

open Classical in
/-- The segments in an attached cell, with default values for the other points. -/
def cellSegment (z : Y × Y × ℝ) : Y :=
  if h : z.1 ∈ range χ \ Q ∧ z.2.1 ∈ range χ \ Q ∧ z.2.2 ∈ Icc (0 : ℝ) 1 then
    χ (cubeSegment ⟨_, h.2.2⟩ h.2.1.1.choose h.1.1.choose) else if z.2.2 = 1 then z.2.1 else z.1

/-- The small boxes in an attached cell. -/
def cellBoxes : Set (Set Y) :=
  {S | ∃ B : Set (cube d), S = χ '' B ∧ (∀ x ∈ B, χ x ∉ Q) ∧
    (∀ x ∈ B, ∀ y ∈ B, ∀ t, cubeSegment t y x ∈ B) ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ i, |x.1 i - y.1 i| < 1 / 8}

variable {Q χ}

theorem cellSegment_apply (hinj : InjOn χ {x | χ x ∉ Q}) {x y : cube d} (hx : χ x ∉ Q)
    (hy : χ y ∉ Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cellSegment Q χ (χ x, χ y, t) = χ (cubeSegment ⟨t, ht⟩ y x) := by
  have hx' : ∃ z, χ z = χ x := ⟨x, rfl⟩
  have hy' : ∃ z, χ z = χ y := ⟨y, rfl⟩
  have h1 : hx'.choose = x :=
    hinj (by rw [mem_ofPred, hx'.choose_spec]; exact hx) hx hx'.choose_spec
  have h2 : hy'.choose = y :=
    hinj (by rw [mem_ofPred, hy'.choose_spec]; exact hy) hy hy'.choose_spec
  rw [cellSegment, dif_pos ⟨⟨hx', hx⟩, ⟨hy', hy⟩, ht⟩]
  exact congrArg₂ (fun a b => χ (cubeSegment ⟨t, ht⟩ a b)) h2 h1

/-- Maps to a box lift to the cube. -/
theorem exists_lift_of_range_subset_image [T2Space Y] (hinj : InjOn χ {x | χ x ∉ Q}) {B : Set (cube d)}
    (hB : ∀ x ∈ B, χ x ∉ Q) {T : Type*} [TopologicalSpace T] {f : T → Y} (hf : Continuous f)
    (h : range f ⊆ χ '' B) : ∃ g : C(T, cube d), ∀ t, g t ∈ B ∧ χ (g t) = f t := by
  choose g hg using fun t => h ⟨t, rfl⟩
  refine ⟨⟨g, continuous_iff_isClosed.2 fun C hC => ?_⟩, hg⟩
  convert (hC.isCompact.image χ.continuous).isClosed.preimage hf using 1
  ext t
  refine ⟨fun ht => ⟨g t, ht, (hg t).2⟩, fun ⟨x, hx, hxt⟩ => ?_⟩
  have : χ x = χ (g t) := hxt.trans (hg t).2.symm
  have hxQ : χ x ∉ Q := this ▸ hB _ (hg t).1
  show g t ∈ C
  rwa [← hinj hxQ (hB _ (hg t).1) this]

/-- The time of a point of the doubled simplex. -/
def doubledTime (n : ℕ) (t : Splx (n + 1 + n)) : Icc (0 : ℝ) 1 :=
  ⟨height n t 1, stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩

theorem isPL_doubledTime (n : ℕ) : IsPL (doubledTime n) :=
  (isPL_of_affine (P := stdSimplex ℝ (Fin 2)) (Q := Icc (0 : ℝ) 1)
    (f := fun t => ⟨t.1 1, stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩)
    (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _) (AffineMap.proj 1)
    fun _ => rfl).comp (isPL_affine _)

/-- The class `A` is closed under the segments in the boxes. -/
theorem isSegmentClass_cellBoxes [T2Space Y] {A : ∀ n, Set C(Splx n, Y)} (hA : IsAffineStable A)
    (hc : ∀ n y, .const _ y ∈ A n) (hinj : InjOn χ {x | χ x ∉ Q})
    (hχ : ∀ ⦃n : ℕ⦄ ⦃σ : C(Splx n, Y)⦄, σ ∈ A n → range σ ⊆ Q ∪ range χ →
      ∀ ⦃m : ℕ⦄ (w : Fin (m + 1) → Splx n) (r : Splx m → cube d → cube d),
        IsPLFamily r → ∀ τ : C(Splx m, Y),
        (∀ t, σ (affine w t) ∈ Q → τ t = σ (affine w t)) →
        (∀ t x, χ x ∉ Q → σ (affine w t) = χ x → τ t = χ (r t x)) → τ ∈ A m) :
    IsSegmentClass (cellBoxes Q χ) (cellSegment Q χ) A := by
  have key {S : Set Y} (hS : S ∈ cellBoxes Q χ) {y : Y} (hy : y ∈ S) {n : ℕ} {σ : C(Splx n, Y)}
      (hσ : range σ ⊆ S) : ∃ (y' : cube d) (g : C(Splx n, cube d)), (∀ t, χ (g t) = σ t) ∧
        (∀ t, χ (g t) ∉ Q) ∧ nearDouble (cellSegment Q χ) (fun _ _ => .const _ y) n σ =
          fun t => χ (cubeSegment (doubledTime n t) y' (g (fold n t))) := by
    obtain ⟨B, rfl, hB, -, -⟩ := hS
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨g, hg⟩ := exists_lift_of_range_subset_image hinj hB σ.continuous hσ
    refine ⟨y', g, fun t => (hg t).2, fun t => hB _ (hg t).1, funext fun t => ?_⟩
    rw [nearDouble, ← (hg (fold n t)).2]
    exact cellSegment_apply hinj (hB _ (hg _).1) (hB _ hy') _
  have hcont {S : Set Y} (hS : S ∈ cellBoxes Q χ) {y : Y} (hy : y ∈ S) {n : ℕ} {σ : C(Splx n, Y)}
      (hσ : range σ ⊆ S) :
      Continuous (nearDouble (cellSegment Q χ) (fun _ _ => .const _ y) n σ) := by
    obtain ⟨y', g, -, -, h⟩ := key hS hy hσ
    rw [h]
    exact χ.continuous.comp ((isPLFamily_cubeSegment y').continuous_uncurry.comp
      ((isPL_doubledTime n).continuous.prodMk (g.continuous.comp (fold n).continuous)))
  refine ⟨hA, hc, fun x y => ?_, fun x y => ?_, ?_, hcont, fun {S} hS {y} hy {n} {σ} hσ h => ?_⟩
  · rw [cellSegment]
    split_ifs with h h'
    · exact (congrArg χ (cubeSegment_zero _ _)).trans h.1.1.choose_spec
    · exact absurd h' zero_ne_one
    · rfl
  · rw [cellSegment]
    split_ifs with h h'
    · exact (congrArg χ (cubeSegment_one _ _)).trans h.2.1.1.choose_spec
    · rfl
    · exact absurd rfl h'
  · rintro _ ⟨B, rfl, hB, hB', -⟩ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ t ht
    rw [cellSegment_apply hinj (hB x hx) (hB y hy) ht]
    exact ⟨_, hB' x hx y hy _, rfl⟩
  · obtain ⟨y', g, hg, hgQ, h'⟩ := key hS hy hσ
    rw [nearSimplex, dif_pos (hcont hS hy hσ)]
    have hSχ : S ⊆ range χ := by
      obtain ⟨B, rfl, -⟩ := hS
      exact image_subset_range _ _
    refine hχ h (hσ.trans (hSχ.trans subset_union_right)) _
      (fun t => cubeSegment (doubledTime n t) y')
      ((isPLFamily_cubeSegment y').comp_param (isPL_doubledTime n)) _
      (fun t ht => absurd ht (hg _ ▸ hgQ (fold n t))) fun t x hx hxt => (congrFun h' t).trans ?_
    rw [hinj (hgQ (fold n t)) hx ((hg _).trans hxt)]

/-- **Chains are pushed out of the core of a cell.** -/
theorem exists_sub_sbdry_sub_mem_of_cell [T2Space Y] {A : ∀ n, Set C(Splx n, Y)}
    (hA : IsAffineStable A) (hc : ∀ n y, .const _ y ∈ A n) (hQ : IsClosed Q)
    (hbd : ∀ x, χ x ∈ Q ↔ ∃ i, x.1 i = 0 ∨ x.1 i = 1) (hinj : InjOn χ {x | χ x ∉ Q})
    (hχ : ∀ ⦃n : ℕ⦄ ⦃σ : C(Splx n, Y)⦄, σ ∈ A n → range σ ⊆ Q ∪ range χ →
      ∀ ⦃m : ℕ⦄ (w : Fin (m + 1) → Splx n) (r : Splx m → cube d → cube d),
        IsPLFamily r → ∀ τ : C(Splx m, Y),
        (∀ t, σ (affine w t) ∈ Q → τ t = σ (affine w t)) →
        (∀ t x, χ x ∉ Q → σ (affine w t) = χ x → τ t = χ (r t x)) → τ ∈ A m)
    {n : ℕ} {c : SChain Y (n + 1)} (h : c ∈ chainsIn (Q ∪ range χ) (n + 1))
    (hb : sbdry Y n c ∈ supported ℤ ℤ (A n)) :
    ∃ b ∈ chainsIn (Q ∪ range χ) (n + 2),
      ∃ c' ∈ chainsIn (Q ∪ χ '' {x | ∃ i, x.1 i ≤ 1 / 4 ∨ 3 / 4 ≤ x.1 i}) (n + 1),
        c - sbdry Y (n + 1) b - c' ∈ supported ℤ ℤ (A (n + 1)) := by
  have hi (i : Fin d) : Continuous fun x : cube d => x.1 i :=
    (continuous_apply i).comp continuous_subtype_val
  let K : Set (cube d) := {x | ∀ i, x.1 i ∈ Icc (1 / 8 : ℝ) (7 / 8)}
  let box (p : cube d) : Set (cube d) := {x | ∀ i, |x.1 i - p.1 i| < 1 / 16}
  let O (p : cube d) : Set Y := (Q ∪ χ '' (box p)ᶜ)ᶜ
  have hp (p) : p ∈ box p := fun i => by simp
  have hboxQ {p x} (hp : p ∈ K) (hx : x ∈ box p) : χ x ∉ Q := by
    rw [hbd, not_exists]
    intro i h
    have h1 := abs_lt.1 (hx i)
    rcases h with h | h <;> rw [h] at h1 <;> linarith [(hp i).1, (hp i).2]
  have hbox {p} (hp : p ∈ K) : χ '' box p ∈ cellBoxes Q χ := by
    refine ⟨_, rfl, fun x => hboxQ hp, fun x hx y hy t i => ?_, fun x hx y hy i => ?_⟩ <;>
    have hx := abs_lt.1 (hx i) <;> have hy := abs_lt.1 (hy i)
    · have h1 := max_min_mem_uIcc (x := x.1 i) (y := y.1 i) t.2.2
      exact abs_lt.2 ⟨lt_sub_iff_add_lt.2 ((lt_min (by linarith) (by linarith)).trans_le h1.1),
        sub_lt_iff_lt_add.2 (h1.2.trans_lt (max_lt (by linarith) (by linarith)))⟩
    · exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hK : IsOpen (χ '' K)ᶜ := by
    have : IsClosed K := by
      simp only [K, ofPred_forall]
      exact isClosed_iInter fun i => isClosed_Icc.preimage (hi i)
    exact (this.isCompact.image χ.continuous).isClosed.isOpen_compl
  have hO (p) : IsOpen (O p) := by
    have : IsOpen (box p) := by
      simp only [box, ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((hi i).sub continuous_const).abs continuous_const
    exact (hQ.union (this.isClosed_compl.isCompact.image χ.continuous).isClosed).isOpen_compl
  have hcore {x} (hx : χ x ∉ χ '' K) : ∃ i, x.1 i < 1 / 8 ∨ 7 / 8 < x.1 i := by
    by_contra! h
    exact hx ⟨x, h, rfl⟩
  refine (isSegmentClass_cellBoxes hA hc hinj hχ).exists_sub_sbdry_sub_mem
    (𝒰 := insert (χ '' K)ᶜ (O '' K)) (W := (Q ∪ range χ) \ χ '' K)
    (eq_univ_of_forall fun y => ?_) ?_ ?_ ?_ ?_ h hb
  · by_cases hy : y ∈ χ '' K
    · obtain ⟨p, hpK, rfl⟩ := hy
      refine mem_biUnion (x := O p) (mem_insert_of_mem _ ⟨p, hpK, rfl⟩) ?_
      rw [(hO p).interior_eq]
      rintro (h | ⟨x, hx, hxp⟩)
      · exact hboxQ hpK (hp p) h
      · have hpQ := hboxQ hpK (hp p)
        exact hx (hinj (show χ x ∉ Q from hxp ▸ hpQ) hpQ hxp ▸ hp p)
    · exact mem_biUnion (mem_insert _ _) (by rwa [hK.interior_eq])
  · rintro _ (rfl | ⟨p, hpK, rfl⟩)
    · exact .inl fun y hy => hy
    · refine .inr ⟨_, hbox hpK, ?_⟩
      rintro _ ⟨hy | ⟨x, rfl⟩, hy'⟩
      · exact absurd (.inl hy) hy'
      · exact ⟨x, by_contra fun hx => hy' (.inr ⟨x, hx, rfl⟩), rfl⟩
  · rintro _ ⟨B, rfl, -⟩
    exact (image_subset_range _ _).trans subset_union_right
  · rintro _ ⟨hy | ⟨x, rfl⟩, hy'⟩
    · exact .inl hy
    · obtain ⟨i, hi⟩ := hcore hy'
      exact .inr ⟨x, ⟨i, hi.imp (fun h => by linarith) fun h => by linarith⟩, rfl⟩
  · rintro _ ⟨B, rfl, -, -, hB⟩ ⟨_, ⟨x, hx, rfl⟩, -, hy⟩ _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := hcore hy
    have h1 := abs_lt.1 (hB x hx z hz i)
    exact .inr ⟨z, ⟨i, hi.imp (fun h => by linarith) fun h => by linarith⟩, rfl⟩

end SingularSubdivision

end
