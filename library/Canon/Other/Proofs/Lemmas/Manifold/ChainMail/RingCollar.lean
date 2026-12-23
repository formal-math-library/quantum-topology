import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Handles
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Shear

/-!
# Straight collars of the rings in their surfaces

Beside a ring its surface is the product of the ring with an interval: for an edge the interval
measures the difference of its two coordinates, for a triangle the coordinate outside it, on
either side, as in the maps of the handles. The band is the part of half width two thirds.

## Main definitions

* `Canon.ChainMail.ringSide`: the open set that cuts the collar out of the surface.

## Main results

* `Canon.ChainMail.exists_ringCollar`: the collar as a product;
* `Canon.ChainMail.eq_of_mem_ringSide`: collars at one height are disjoint.
-/

open Set

noncomputable section

namespace Canon.ChainMail

variable {V : Type} [DecidableEq V] [Fintype V]

variable (T : OrientedSingularManifold V) in
/-- The points strictly beside a ring: for an edge its coordinates lead all others and differ by
less than `3/8`, for a triangle the others are less than `3/32` and than the three of it. -/
def ringSide : T.Simplex 1 ⊕ T.Simplex 2 → Set (Space T) :=
  Sum.elim
    (fun e => {x | |x.1 (e 0) - x.1 (e 1)| < 3 / 8 ∧
      ∀ u, u ≠ e 0 → u ≠ e 1 → ∀ i, x.1 u < x.1 (e i)})
    fun s => {x | ∀ u, u ∉ s.vertices → x.1 u < 3 / 32 ∧ ∀ i, x.1 u < x.1 (s i)}

variable {T : OrientedSingularManifold V}

/-- The set beside a ring is open. -/
theorem isOpen_ringSide (c : T.Simplex 1 ⊕ T.Simplex 2) : IsOpen (ringSide T c) := by
  rcases c with e | s
  · simp only [ringSide, Sum.elim_inl, ofPred_and, ofPred_forall]
    exact (isOpen_lt ((continuous_coord _).sub (continuous_coord _)).abs continuous_const).inter
      (isOpen_iInter_of_finite fun u => isOpen_iInter_of_finite fun _ =>
        isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun i =>
          isOpen_lt (continuous_coord _) (continuous_coord _))
  · simp only [ringSide, Sum.elim_inr, ofPred_and, ofPred_forall]
    exact isOpen_iInter_of_finite fun u => isOpen_iInter_of_finite fun _ =>
      (isOpen_lt (continuous_coord _) continuous_const).inter
        (isOpen_iInter_of_finite fun i => isOpen_lt (continuous_coord _) (continuous_coord _))

/-- A simplex is determined by a point at which its coordinates lead all others. -/
theorem eq_of_forall_lt {n : ℕ} {s s' : T.Simplex n} {x : Space T}
    (h : ∀ u, u ∉ s.vertices → ∀ i, x.1 u < x.1 (s i))
    (h' : ∀ u, u ∉ s'.vertices → ∀ i, x.1 u < x.1 (s' i)) : s = s' := by
  refine OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
    (Finset.eq_of_subset_of_card_le (fun v hv => by_contra fun hv' => ?_)
      (by rw [OrderedSimplicialComplex.Simplex.card_vertices,
        OrderedSimplicialComplex.Simplex.card_vertices]))
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨j, hj⟩ : ∃ j, s' j ∉ s.vertices := by
    by_contra hc
    push Not at hc
    have hsub : s'.vertices ⊆ s.vertices := fun y hy => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      exact hc j
    rw [← Finset.eq_of_subset_of_card_le hsub
      (by rw [OrderedSimplicialComplex.Simplex.card_vertices,
        OrderedSimplicialComplex.Simplex.card_vertices])] at hv
    exact hv' hv
  exact (h _ hj i).asymm (h' _ hv' j)

/-- The sets beside two rings at one height are disjoint. -/
theorem eq_of_mem_ringSide {c c' : T.Simplex 1 ⊕ T.Simplex 2} {x : Space T}
    (hh : ringHeight T c = ringHeight T c') (hc : x ∈ ringSide T c) (hc' : x ∈ ringSide T c') :
    c = c' := by
  have edge : ∀ (e : T.Simplex 1), x ∈ ringSide T (Sum.inl e) →
      ∀ u, u ∉ e.vertices → ∀ i, x.1 u < x.1 (e i) := fun e he u hu =>
    he.2 u (fun h => hu (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
      fun h => hu (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 1))
  rcases c with e | s <;> rcases c' with e' | s'
  · rw [eq_of_forall_lt (edge e hc) (edge e' hc')]
  · norm_num [ringHeight] at hh
  · norm_num [ringHeight] at hh
  · rw [eq_of_forall_lt (fun u hu => (hc u hu).2) fun u hu => (hc' u hu).2]

/-- The collar of the ring of an edge in its surface as a product. -/
theorem exists_edgeCollar (e : T.Simplex 1) {φ : Circle → Space T} (hc : Continuous φ)
    (hi : Function.Injective φ) (hr : range φ = edgeRing T e) :
    ∃ ψ : C(Circle × ℝ, Space T), InjOn ψ (cylinderBand (-(3 / 2)) (3 / 2)) ∧
      ψ '' (univ ×ˢ Ioo (-(3 / 2)) (3 / 2)) = levelSet T (1 / 2) ∩ ringSide T (Sum.inl e) ∧
      ψ '' cylinderBand (-1) 1 = band T (Sum.inl e) ∧ ∀ z, ψ (z, 0) = φ z := by
  have hne : e 0 ≠ e 1 := fun h => zero_ne_one (e.injective h)
  let n : V → ℝ := Pi.single (e 0) 1 - Pi.single (e 1) 1
  let cl : ℝ → ℝ := fun b => max (-(3 / 2)) (min b (3 / 2))
  let F : Circle × ℝ → V → ℝ := fun p => (φ p.1).1 + (cl p.2 / 8) • n
  have hcl : ∀ b, -(3 / 2) ≤ cl b ∧ cl b ≤ 3 / 2 := fun b =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hcl' : ∀ {b}, b ∈ Icc (-(3 / 2) : ℝ) (3 / 2) → cl b = b := fun hb => by
    simp only [cl]; rw [min_eq_left hb.2, max_eq_right hb.1]
  have hring : ∀ z, (φ z).1 (e 0) = (φ z).1 (e 1) ∧
      (∀ u, u ≠ e 0 → u ≠ e 1 → (φ z).1 u + 1 / 4 ≤ (φ z).1 (e 0)) ∧
      ∃ u, u ≠ e 0 ∧ u ≠ e 1 ∧ (φ z).1 u + 1 / 4 = (φ z).1 (e 0) := fun z =>
    (hr ▸ mem_range_self z : φ z ∈ edgeRing T e)
  have hA : ∀ z, 1 / 4 ≤ (φ z).1 (e 0) := fun z => by
    obtain ⟨-, -, u, -, -, hu⟩ := hring z
    linarith [coord_nonneg (φ z) u]
  have hF0 : ∀ p, F p (e 0) = (φ p.1).1 (e 0) + cl p.2 / 8 := fun p => by simp [F, n, hne]
  have hF1 : ∀ p, F p (e 1) = (φ p.1).1 (e 0) - cl p.2 / 8 := fun p => by
    simp [F, n, hne.symm, (hring p.1).1, sub_eq_add_neg]
  have hFu : ∀ p u, u ≠ e 0 → u ≠ e 1 → F p u = (φ p.1).1 u := fun p u h₀ h₁ => by
    simp [F, n, h₀, h₁]
  have hlead : ∀ p u, u ≠ e 0 → u ≠ e 1 → F p u < F p (e 0) ∧ F p u < F p (e 1) :=
    fun p u h₀ h₁ => by
      rw [hF0, hF1, hFu p u h₀ h₁]
      constructor <;> linarith [(hcl p.2).1, (hcl p.2).2, (hring p.1).2.1 u h₀ h₁]
  have hmem : ∀ p, F p ∈ geometricRealization T.toAbstractSimplicialComplex := fun p => by
    obtain ⟨h1, -, -⟩ := hring p.1
    refine mem_geometricRealization_of_zero (φ p.1) (fun u => ?_) ?_ fun u hu => ?_
    · rcases eq_or_ne u (e 0) with rfl | h₀
      · rw [hF0]; linarith [(hcl p.2).1, hA p.1]
      rcases eq_or_ne u (e 1) with rfl | h₁
      · rw [hF1]; linarith [(hcl p.2).2, hA p.1]
      rw [hFu p u h₀ h₁]; exact coord_nonneg _ _
    · simp [F, n, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_coord]
    · rcases eq_or_ne u (e 0) with rfl | h₀
      · linarith [hA p.1]
      rcases eq_or_ne u (e 1) with rfl | h₁
      · linarith [hA p.1]
      rw [hFu p u h₀ h₁, hu]
  let ψ : C(Circle × ℝ, Space T) := ⟨fun p => ⟨F p, hmem p⟩,
    (((continuous_subtype_val.comp hc).comp continuous_fst).add
      (((continuous_const.max (continuous_snd.min continuous_const)).div_const _).smul
        continuous_const)).subtype_mk _⟩
  have hdiff : ∀ {p : Circle × ℝ}, p.2 ∈ Icc (-(3 / 2) : ℝ) (3 / 2) →
      (ψ p).1 (e 0) - (ψ p).1 (e 1) = p.2 / 4 := fun {p} hp => by
    show F p (e 0) - F p (e 1) = _
    rw [hF0, hF1, hcl' hp]; ring
  have hlevel : ∀ p, ψ p ∈ levelSet T (1 / 2) := fun p => by
    obtain ⟨h1, hle, u, hu₀, hu₁, hu⟩ := hring p.1
    have hl : ∀ y, y ≠ e 0 → y ≠ e 1 → (ψ p).1 y ≤ (ψ p).1 (e 0) ∧ (ψ p).1 y ≤ (ψ p).1 (e 1) :=
      fun y h₀ h₁ => ⟨(hlead p y h₀ h₁).1.le, (hlead p y h₀ h₁).2.le⟩
    refine ⟨(mem_lowSet_iff_of_pair hne hl).2 ⟨u, hu₀, hu₁, ?_⟩,
      (mem_highSet_iff_of_pair hne hl).2 fun y h₀ h₁ => ?_⟩
    · show F p (e 0) + F p (e 1) ≤ 1 / 2 + 2 * F p u
      rw [hF0, hF1, hFu p u hu₀ hu₁]; linarith
    · show 1 / 2 + 2 * F p y ≤ F p (e 0) + F p (e 1)
      rw [hF0, hF1, hFu p y h₀ h₁]; linarith [hle y h₀ h₁]
  -- every point of the collar comes from the ring
  have hsurj : ∀ x ∈ levelSet T (1 / 2) ∩ ringSide T (Sum.inl e),
      ∃ z, ψ (z, 4 * (x.1 (e 0) - x.1 (e 1))) = x := by
    rintro x ⟨⟨hlow, hhigh⟩, hd, hside⟩
    obtain ⟨hd₁, hd₂⟩ := abs_lt.1 hd
    have hl : ∀ y, y ≠ e 0 → y ≠ e 1 → x.1 y ≤ x.1 (e 0) ∧ x.1 y ≤ x.1 (e 1) :=
      fun y h₀ h₁ => ⟨(hside y h₀ h₁ 0).le, (hside y h₀ h₁ 1).le⟩
    obtain ⟨u, hu₀, hu₁, hu⟩ := (mem_lowSet_iff_of_pair hne hl).1 hlow
    have hge := (mem_highSet_iff_of_pair hne hl).1 hhigh
    let y : V → ℝ := x.1 - ((x.1 (e 0) - x.1 (e 1)) / 2) • n
    have hy0 : y (e 0) = (x.1 (e 0) + x.1 (e 1)) / 2 := by simp [y, n, hne]; ring
    have hy1 : y (e 1) = (x.1 (e 0) + x.1 (e 1)) / 2 := by simp [y, n, hne.symm]; ring
    have hyu : ∀ w, w ≠ e 0 → w ≠ e 1 → y w = x.1 w := fun w h₀ h₁ => by simp [y, n, h₀, h₁]
    have hT : y ∈ geometricRealization T.toAbstractSimplicialComplex := by
      refine mem_geometricRealization_of_zero x (fun w => ?_) ?_ fun w hw => ?_
      · rcases eq_or_ne w (e 0) with rfl | h₀
        · rw [hy0]; linarith [coord_nonneg x (e 0), coord_nonneg x (e 1)]
        rcases eq_or_ne w (e 1) with rfl | h₁
        · rw [hy1]; linarith [coord_nonneg x (e 0), coord_nonneg x (e 1)]
        rw [hyu w h₀ h₁]; exact coord_nonneg _ _
      · simp [y, n, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_coord]
      · rcases eq_or_ne w (e 0) with rfl | h₀
        · linarith [hside u hu₀ hu₁ 0, coord_nonneg x u]
        rcases eq_or_ne w (e 1) with rfl | h₁
        · linarith [hside u hu₀ hu₁ 1, coord_nonneg x u]
        rw [hyu w h₀ h₁, hw]
    obtain ⟨z, hz⟩ : (⟨y, hT⟩ : Space T) ∈ range φ := by
      rw [hr]
      refine ⟨hy0.trans hy1.symm, fun w h₀ h₁ => ?_, u, hu₀, hu₁, ?_⟩
      · show y w + 1 / 4 ≤ y (e 0)
        rw [hy0, hyu w h₀ h₁]; linarith [hge w h₀ h₁]
      · show y u + 1 / 4 = y (e 0)
        rw [hy0, hyu u hu₀ hu₁]; linarith [hge u hu₀ hu₁]
    refine ⟨z, Subtype.ext (funext fun w => ?_)⟩
    have hz' : (φ z).1 = y := congrArg Subtype.val hz
    show F (z, _) w = _
    have hb : cl (4 * (x.1 (e 0) - x.1 (e 1))) = 4 * (x.1 (e 0) - x.1 (e 1)) :=
      hcl' ⟨by linarith, by linarith⟩
    rcases eq_or_ne w (e 0) with rfl | h₀
    · rw [hF0, hz', hy0, hb]; ring
    rcases eq_or_ne w (e 1) with rfl | h₁
    · rw [hF1, hz', hy0, hb]; ring
    rw [hFu _ w h₀ h₁, hz', hyu w h₀ h₁]
  refine ⟨ψ, fun p hp q hq h => ?_, Subset.antisymm ?_ fun x hx => ?_,
    Subset.antisymm ?_ fun x hx => ?_, fun z => Subtype.ext ?_⟩
  · have hp' := (mem_cylinderBand.1 hp : _ ∧ _)
    have hb : p.2 = q.2 := by
      have := hdiff hp'
      rw [h, hdiff (mem_cylinderBand.1 hq)] at this
      linarith
    refine Prod.ext (hi (Subtype.ext (funext fun u => ?_))) hb
    have hu : F p u = F q u := congrFun (congrArg Subtype.val h) u
    simp only [F, hb, Pi.add_apply] at hu
    linarith
  · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    refine ⟨hlevel p, ?_, fun u h₀ h₁ i => ?_⟩
    · rw [hdiff ⟨hp.1.le, hp.2.le⟩, abs_lt]
      constructor <;> linarith [hp.1, hp.2]
    · match i with
      | 0 => exact (hlead p u h₀ h₁).1
      | 1 => exact (hlead p u h₀ h₁).2
  · obtain ⟨z, hz⟩ := hsurj x hx
    obtain ⟨hd₁, hd₂⟩ := abs_lt.1 hx.2.1
    exact ⟨_, ⟨mem_univ _, by linarith, by linarith⟩, hz⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp₁, hp₂⟩ := mem_cylinderBand.1 hp
    refine ⟨hlevel p, ?_, fun u h₀ h₁ i => ?_⟩
    · rw [hdiff ⟨by linarith, by linarith⟩, abs_le]
      constructor <;> linarith
    · match i with
      | 0 => exact (hlead p u h₀ h₁).1.le
      | 1 => exact (hlead p u h₀ h₁).2.le
  · obtain ⟨⟨hlow, hhigh⟩, hd, hside⟩ := hx
    obtain ⟨hd₁, hd₂⟩ := abs_le.1 hd
    have hge := (mem_highSet_iff_of_pair hne
      fun y h₀ h₁ => ⟨hside y h₀ h₁ 0, hside y h₀ h₁ 1⟩).1 hhigh
    obtain ⟨z, hz⟩ := hsurj x ⟨⟨hlow, hhigh⟩, by rw [abs_lt]; constructor <;> linarith,
      fun u h₀ h₁ i => by
        have := hge u h₀ h₁
        match i with
        | 0 => linarith
        | 1 => linarith⟩
    exact ⟨_, mem_cylinderBand.2 ⟨by linarith, by linarith⟩, hz⟩
  · show F (z, 0) = _
    simp [F, hcl' (b := 0) ⟨by norm_num, by norm_num⟩]

/-- The collar of the ring of a triangle in its surface as a product. -/
theorem exists_triangleCollar (s : T.Simplex 2) {φ : Circle → Space T} (hc : Continuous φ)
    (hi : Function.Injective φ) (hr : range φ = triangleRing T s) :
    ∃ ψ : C(Circle × ℝ, Space T), InjOn ψ (cylinderBand (-(3 / 2)) (3 / 2)) ∧
      ψ '' (univ ×ˢ Ioo (-(3 / 2)) (3 / 2)) = levelSet T (3 / 5) ∩ ringSide T (Sum.inr s) ∧
      ψ '' cylinderBand (-1) 1 = band T (Sum.inr s) ∧ ∀ z, ψ (z, 0) = φ z := by
  obtain ⟨a, b, hab, hlink⟩ :=
    ncard_eq_two.1 (T.isSingularManifold.triangle_link s.vertices s.2.2 s.card_vertices)
  obtain ⟨ha, hfa⟩ : a ∈ SimplicialComplex.linkVertices T.toAbstractSimplicialComplex s.vertices :=
    hlink.symm ▸ mem_insert a _
  obtain ⟨hb, hfb⟩ : b ∈ SimplicialComplex.linkVertices T.toAbstractSimplicialComplex s.vertices :=
    hlink.symm ▸ mem_insert_of_mem a rfl
  have hsne : ∀ i, s i ∈ s.vertices := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hsne' : ∀ {u}, u ∉ s.vertices → ∀ i, s i ≠ u := fun hu i h => hu (h ▸ hsne i)
  let m : V → ℝ := fun u => if u ∈ s.vertices then 1 / 3 else 0
  have hms : ∀ i, m (s i) = 1 / 3 := fun i => by simp [m, hsne i]
  have hmu : ∀ u, u ∉ s.vertices → m u = 0 := fun u hu => by simp [m, hu]
  have hmsum : ∑ u, m u = 1 := by simp [m, OrderedSimplicialComplex.Simplex.card_vertices]
  let cl : ℝ → ℝ := fun t => max (-(3 / 2)) (min t (3 / 2))
  let F : Circle × ℝ → V → ℝ := fun p => (φ p.1).1 +
    (max (cl p.2) 0 / 16) • (Pi.single a 1 - m) + (max (-cl p.2) 0 / 16) • (Pi.single b 1 - m)
  have hcl : ∀ t, -(3 / 2) ≤ cl t ∧ cl t ≤ 3 / 2 := fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hcl' : ∀ {t}, t ∈ Icc (-(3 / 2) : ℝ) (3 / 2) → cl t = t := fun ht => by
    simp only [cl]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have hq : ∀ t : ℝ, max t 0 + max (-t) 0 = |t| ∧ max t 0 - max (-t) 0 = t := fun t => by
    rcases le_total t 0 with h | h
    · simp [h, abs_of_nonpos h]
    · simp [h, abs_of_nonneg h]
  have hring : ∀ z, (∀ u, u ∉ s.vertices → (φ z).1 u = 0) ∧ (∀ i, 2 / 15 ≤ (φ z).1 (s i)) ∧
      ∃ i, (φ z).1 (s i) = 2 / 15 := fun z => (hr ▸ mem_range_self z : φ z ∈ triangleRing T s)
  have hFs : ∀ p i, F p (s i) = (φ p.1).1 (s i) - |cl p.2| / 48 := fun p i => by
    rw [← (hq (cl p.2)).1]
    simp [F, hms, hsne' ha i, hsne' hb i, -max_zero_add_max_neg_zero_eq_abs_self]
    ring
  have hFa : ∀ p, F p a = max (cl p.2) 0 / 16 := fun p => by
    simp [F, hmu a ha, (hring _).1 a ha, hab]
  have hFb : ∀ p, F p b = max (-cl p.2) 0 / 16 := fun p => by
    simp [F, hmu b hb, (hring _).1 b hb, hab.symm]
  have hFu : ∀ p u, u ∉ s.vertices → u ≠ a → u ≠ b → F p u = 0 := fun p u hu h₁ h₂ => by
    simp [F, hmu u hu, (hring _).1 u hu, h₁, h₂]
  have habs : ∀ p : Circle × ℝ, |cl p.2| ≤ 3 / 2 := fun p => abs_le.2 (hcl p.2)
  have hout : ∀ p u, u ∉ s.vertices → 0 ≤ F p u ∧ F p u ≤ |cl p.2| / 16 := fun p u hu => by
    have := (hq (cl p.2)).1
    have := le_max_right (cl p.2) 0; have := le_max_right (-cl p.2) 0
    rcases eq_or_ne u a with rfl | h₁
    · rw [hFa]; constructor <;> linarith
    rcases eq_or_ne u b with rfl | h₂
    · rw [hFb]; constructor <;> linarith
    rw [hFu p u hu h₁ h₂]
    exact ⟨le_rfl, by positivity⟩
  have hlead : ∀ p u, u ∉ s.vertices → ∀ i, F p u < F p (s i) := fun p u hu i => by
    rw [hFs]
    linarith [habs p, (hring p.1).2.1 i, (hout p u hu).2]
  have hmem : ∀ p, F p ∈ geometricRealization T.toAbstractSimplicialComplex := fun p => by
    have h0 : ∀ u, 0 ≤ F p u := fun u => by
      by_cases hu : u ∈ s.vertices
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
        exact (hout p a ha).1.trans (hlead p a ha i).le
      · exact (hout p u hu).1
    have h1 : ∑ u, F p u = 1 := by
      simp [F, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_coord, hmsum]
    rcases le_total (cl p.2) 0 with h | h
    · refine mem_iUnion₂.2 ⟨_, hfb, ⟨h0, h1⟩, fun u hu => ?_⟩
      simp only [Finset.mem_insert, not_or] at hu
      rcases eq_or_ne u a with rfl | h₁
      · rw [hFa, max_eq_right h, zero_div]
      · exact hFu p u hu.2 h₁ hu.1
    · refine mem_iUnion₂.2 ⟨_, hfa, ⟨h0, h1⟩, fun u hu => ?_⟩
      simp only [Finset.mem_insert, not_or] at hu
      rcases eq_or_ne u b with rfl | h₂
      · rw [hFb, max_eq_right (neg_nonpos.2 h), zero_div]
      · exact hFu p u hu.2 hu.1 h₂
  let ψ : C(Circle × ℝ, Space T) := ⟨fun p => ⟨F p, hmem p⟩, by
    have hk : Continuous fun p : Circle × ℝ => cl p.2 :=
      continuous_const.max (continuous_snd.min continuous_const)
    exact ((((continuous_subtype_val.comp hc).comp continuous_fst).add
      (((hk.max continuous_const).div_const _).smul continuous_const)).add
      (((hk.neg.max continuous_const).div_const _).smul continuous_const)).subtype_mk _⟩
  have hsided : ∀ p, ψ p ∈ triangleSide T (3 / 32) s := fun p u hu =>
    ⟨(hout p u hu).2.trans (by linarith [habs p]), fun i => (hlead p u hu i).le⟩
  have hlevel : ∀ p, ψ p ∈ levelSet T (3 / 5) := fun p => by
    obtain ⟨hz, hle, i, hi'⟩ := hring p.1
    have hval : ∀ k, ∑ j, (ψ p).1 (s j) - 3 * (ψ p).1 (s k) = 1 - 3 * (φ p.1).1 (s k) :=
      fun k => by
        have : ∑ j, (φ p.1).1 (s j) = 1 := by
          rw [← sum_coord (φ p.1),
            ← Finset.sum_subset (Finset.subset_univ s.vertices) fun u _ hu => hz u hu]
          exact (Finset.sum_image fun i _ j _ e => s.injective e).symm
        show ∑ j, F p (s j) - 3 * F p (s k) = _
        rw [Fin.sum_univ_three] at this ⊢
        simp only [hFs]
        linarith
    have hcrit := @mem_lowSet_highSet_iff_of_triangle V _ _ T s (ψ p)
      (fun u hu => (hsided p u hu).2) (fun _ _ => eq_zero_or_eq_zero_of_mem_triangleSide (hsided p))
      (3 / 5)
    exact ⟨hcrit.1.2 fun k => by rw [hval]; linarith [hle k],
      hcrit.2.2 ⟨i, by rw [hval, hi']; norm_num⟩⟩
  -- beside the triangle only the two opposite vertices count
  have hz0 : ∀ {δ : ℝ} {x : Space T}, x ∈ triangleSide T δ s → (∀ u, u ∉ s.vertices → u ≠ a →
      u ≠ b → x.1 u = 0) ∧ ∑ i, x.1 (s i) = 1 - x.1 a - x.1 b := fun {δ x} hside => by
    have hz : ∀ u, u ∉ s.vertices → u ≠ a → u ≠ b → x.1 u = 0 := fun u hu h₁ h₂ => by
      by_contra hne
      exact ((Set.ext_iff.1 hlink u).1 (mem_linkVertices_of_mem_triangleSide hside hu hne)).elim
        h₁ h₂
    refine ⟨hz, ?_⟩
    have h := sum_coord x
    rw [← Finset.sum_subset (Finset.subset_univ (insert a (insert b s.vertices))) fun u _ hu => by
        simp only [Finset.mem_insert, not_or] at hu
        exact hz u hu.2.2 hu.1 hu.2.1,
      Finset.sum_insert (by simp [hab, ha]), Finset.sum_insert hb,
      OrderedSimplicialComplex.Simplex.vertices,
      Finset.sum_image fun i _ j _ e => s.injective e] at h
    linarith
  have hsurj : ∀ x ∈ levelSet T (3 / 5) ∩ ringSide T (Sum.inr s),
      ∃ z, ψ (z, 16 * (x.1 a - x.1 b)) = x := by
    rintro x ⟨⟨hlow, hhigh⟩, hside⟩
    have hside' : x ∈ triangleSide T (3 / 32) s := fun u hu =>
      ⟨(hside u hu).1.le, fun i => ((hside u hu).2 i).le⟩
    obtain ⟨hz, hS⟩ := hz0 hside'
    have hzab := eq_zero_or_eq_zero_of_mem_triangleSide hside' ha hb hab
    let y : V → ℝ := x.1 + (x.1 a + x.1 b) • m - x.1 a • Pi.single a 1 - x.1 b • Pi.single b 1
    have hys : ∀ i, y (s i) = x.1 (s i) + (x.1 a + x.1 b) / 3 := fun i => by
      simp [y, hms, hsne' ha i, hsne' hb i]; ring
    have hyu : ∀ u, u ∉ s.vertices → y u = 0 := fun u hu => by
      rcases eq_or_ne u a with rfl | h₁
      · simp [y, hmu u hu, hab]
      rcases eq_or_ne u b with rfl | h₂
      · simp [y, hmu u hu, hab.symm]
      simp [y, hmu u hu, hz u hu h₁ h₂, h₁, h₂]
    have hT : y ∈ geometricRealization T.toAbstractSimplicialComplex := by
      refine mem_geometricRealization_of_zero x (fun u => ?_) ?_ fun u hu => ?_
      · by_cases hu : u ∈ s.vertices
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
          rw [hys]
          linarith [coord_nonneg x (s i), coord_nonneg x a, coord_nonneg x b]
        · rw [hyu u hu]
      · simp [y, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_coord,
          hmsum]
        ring
      · by_cases hus : u ∈ s.vertices
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hus
          linarith [(hside a ha).2 i, coord_nonneg x a]
        · exact hyu u hus
    have hcrit := @mem_lowSet_highSet_iff_of_triangle V _ _ T s x
      (fun u hu => (hside' u hu).2) (fun _ _ => eq_zero_or_eq_zero_of_mem_triangleSide hside')
      (3 / 5)
    have hlo := hcrit.1.1 hlow
    obtain ⟨k, hk⟩ := hcrit.2.1 hhigh
    rw [hS] at hk
    simp only [hS] at hlo
    obtain ⟨z, hzy⟩ : (⟨y, hT⟩ : Space T) ∈ range φ := by
      rw [hr]
      refine ⟨hyu, fun i => ?_, k, ?_⟩
      · show _ ≤ y (s i)
        rw [hys]; linarith [hlo i]
      · show y (s k) = _
        rw [hys]; linarith [hlo k]
    refine ⟨z, Subtype.ext (funext fun u => ?_)⟩
    have hy : (φ z).1 = y := congrArg Subtype.val hzy
    have hbd : cl (16 * (x.1 a - x.1 b)) = 16 * (x.1 a - x.1 b) :=
      hcl' ⟨by linarith [(hside b hb).1, coord_nonneg x a],
        by linarith [(hside a ha).1, coord_nonneg x b]⟩
    show F (z, _) u = _
    by_cases hu : u ∈ s.vertices
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
      rw [hFs, hy, hys, hbd]
      rcases hzab with h | h <;> rw [h]
      · rw [abs_of_nonpos (by linarith [coord_nonneg x b])]; ring
      · rw [abs_of_nonneg (by linarith [coord_nonneg x a])]; ring
    rcases eq_or_ne u a with rfl | h₁
    · rw [hFa, hbd]
      rcases hzab with h | h <;> rw [h]
      · rw [max_eq_right (by linarith [coord_nonneg x b])]; simp
      · rw [max_eq_left (by linarith [coord_nonneg x u])]; ring
    rcases eq_or_ne u b with rfl | h₂
    · rw [hFb, hbd]
      rcases hzab with h | h <;> rw [h]
      · rw [max_eq_left (by linarith [coord_nonneg x u])]; ring
      · rw [max_eq_right (by linarith [coord_nonneg x a])]; simp
    rw [hFu _ u hu h₁ h₂, hz u hu h₁ h₂]
  refine ⟨ψ, fun p hp q hq' h => ?_, Subset.antisymm ?_ fun x hx => ?_,
    Subset.antisymm ?_ fun x hx => ?_, fun z => Subtype.ext ?_⟩
  · have h' : ∀ u, F p u = F q u := fun u => congrFun (congrArg Subtype.val h) u
    have eA := h' a; have eB := h' b
    rw [hFa, hFa] at eA
    rw [hFb, hFb] at eB
    have hbp : p.2 = q.2 := by
      have h1 := (hq (cl p.2)).2; have h2 := (hq (cl q.2)).2
      rw [hcl' (mem_cylinderBand.1 hp)] at h1
      rw [hcl' (mem_cylinderBand.1 hq')] at h2
      rw [hcl' (mem_cylinderBand.1 hp), hcl' (mem_cylinderBand.1 hq')] at eA eB
      linarith
    refine Prod.ext (hi (Subtype.ext (funext fun u => ?_))) hbp
    have hu := h' u
    simp only [F, hbp, Pi.add_apply] at hu
    linarith
  · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    refine ⟨hlevel p, fun u hu => ⟨(hout p u hu).2.trans_lt ?_, hlead p u hu⟩⟩
    rw [hcl' ⟨hp.1.le, hp.2.le⟩]
    linarith [abs_lt.2 hp]
  · obtain ⟨z, hz⟩ := hsurj x hx
    exact ⟨_, ⟨mem_univ _, by linarith [(hx.2 b hb).1, coord_nonneg x a],
      by linarith [(hx.2 a ha).1, coord_nonneg x b]⟩, hz⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hp₁, hp₂⟩ := mem_cylinderBand.1 hp
    refine ⟨hlevel p, fun u hu => ⟨(hout p u hu).2.trans ?_, fun i => (hlead p u hu i).le⟩⟩
    rw [hcl' ⟨by linarith, by linarith⟩]
    linarith [abs_le.2 ⟨hp₁, hp₂⟩]
  · obtain ⟨⟨hlow, hhigh⟩, hside⟩ := hx
    have hlo := (mem_lowSet_highSet_iff_of_triangle (c := 3 / 5) (fun u hu => (hside u hu).2)
      fun _ _ => eq_zero_or_eq_zero_of_mem_triangleSide hside).1.1 hlow
    have hsum : 1 - 1 / 16 ≤ ∑ i, x.1 (s i) := by
      rw [(hz0 hside).2]
      rcases eq_zero_or_eq_zero_of_mem_triangleSide hside ha hb hab with h | h
      · linarith [(hside b hb).1]
      · linarith [(hside a ha).1]
    obtain ⟨z, hz⟩ := hsurj x ⟨⟨hlow, hhigh⟩, fun u hu =>
      ⟨(hside u hu).1.trans_lt (by norm_num), fun i => by linarith [hlo i, (hside u hu).1]⟩⟩
    exact ⟨_, mem_cylinderBand.2 ⟨by linarith [(hside b hb).1, coord_nonneg x a],
      by linarith [(hside a ha).1, coord_nonneg x b]⟩, hz⟩
  · show F (z, 0) = _
    simp [F, hcl' (t := 0) ⟨by norm_num, by norm_num⟩]

/-- The collar of a ring in its surface is the product of the ring with an interval, and the band
the middle part. -/
theorem exists_ringCollar (c : T.Simplex 1 ⊕ T.Simplex 2) {φ : Circle → Space T}
    (hc : Continuous φ) (hi : Function.Injective φ) (hr : range φ = ring T c) :
    ∃ ψ : C(Circle × ℝ, Space T), InjOn ψ (cylinderBand (-(3 / 2)) (3 / 2)) ∧
      ψ '' (univ ×ˢ Ioo (-(3 / 2)) (3 / 2)) = levelSet T (ringHeight T c) ∩ ringSide T c ∧
      ψ '' cylinderBand (-1) 1 = band T c ∧ ∀ z, ψ (z, 0) = φ z := by
  rcases c with e | s
  · exact exists_edgeCollar e hc hi hr
  · exact exists_triangleCollar s hc hi hr

end Canon.ChainMail

end
