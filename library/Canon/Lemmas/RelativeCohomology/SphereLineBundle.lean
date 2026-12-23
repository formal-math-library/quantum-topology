/-
The tautological line bundle over the Riemann sphere as an oriented real plane bundle, and its
Thom class with integer coefficients.
-/
import Canon.Lemmas.RelativeCohomology.BundleSection
import Canon.Lemmas.RelativeCohomology.ComplRestrict
import Canon.Lemmas.RelativeCohomology.LineCrossProduct
import Canon.Lemmas.RelativeCohomology.OrientationInvariance
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.RelativeCohomology.TwoPoints
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.LinearAlgebra.Orientation

/-!
# The Thom class of the tautological line bundle over the Riemann sphere

The total space of a plane bundle over the sphere is covered by two open pieces, each a copy of
`ℂ × ℂ` with the second coordinate the vector.  If the first piece meets the second one in the
points where the base coordinate of the second is not zero, then restriction to one fibre is a
bijection `H²(E, E₀) → H²(ℂ, ℂ ∖ 0)`: the relative cohomology of `E` with respect to the union
of `E₀` and the first piece is that of `(ℂ², ℂ² ∖ 0)`, which vanishes in the degrees `2` and `3`.

For the tautological bundle the punctured fibre moves to a point inside `E₀`, so a class of
`H²(E, E₀)` that vanishes in `H²(E)` vanishes on the fibre.  So twice the Thom class does not
vanish in the cohomology of the total space, and twice the Euler class is not zero.

* `AlgebraicTopology.relativeCohomology.subsingleton_prod_real`: the pair `(ℝ, ℝ ∖ 0)` shifts
  degrees by one.
* `AlgebraicTopology.relativeCohomology.bijective_map_fiber_of_two_charts`: restriction to the
  fibre.
* `Bundle.sphereLine`: the tautological bundle, with the real scalars.
* `Bundle.sphereLine_thomClass`: existence and uniqueness of the Thom class, in terms of the
  fibre over `0`, and the fact that it does not vanish in the cohomology of the total space.
-/

open AlgebraicTopology Set Filter Topology

namespace AlgebraicTopology.relativeCohomology

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- If `H^n(X, S)` vanishes for an open `S`, so does `H^(n+1)` of the product of `(X, S)` with
the pair `(ℝ, ℝ ∖ 0)`. -/
theorem subsingleton_prod_real {S : Set X} (hS : IsOpen S) (n : ℕ)
    (h : Subsingleton (relativeCohomology R X R S n)) :
    Subsingleton (relativeCohomology R (X × ℝ) R
      (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) (n + 1)) := by
  set S' : Set (X × ℝ) := Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) with hS'
  set T : Set (X × ℝ) := Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' Iio 0 with hT
  have hTo : IsOpen T := (hS.preimage continuous_fst).union (isOpen_Iio.preimage continuous_snd)
  let ι : C(X × Ioi (0 : ℝ), ↥S') :=
    ⟨fun p => ⟨(p.1, p.2.1), Or.inr (ne_of_gt p.2.2)⟩, by fun_prop⟩
  have hι : IsEmbedding ι :=
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).codRestrict S' _
  have hrange : range ι = {q : ↥S' | 0 < q.1.2} := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact p.2.2
    · intro hq
      exact ⟨(q.1.1, ⟨q.1.2, hq⟩), Subtype.ext rfl⟩
  have hcover : interior (range ι) ∪ interior (Subtype.val ⁻¹' T : Set ↥S') = univ := by
    have ho : IsOpen {q : ↥S' | 0 < q.1.2} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    rw [hrange, ho.interior_eq, (hTo.preimage continuous_subtype_val).interior_eq]
    refine eq_univ_of_forall fun q => ?_
    rcases q.2 with hq | hq
    · exact Or.inr (Or.inl hq)
    · rcases lt_or_gt_of_ne (hq : q.1.2 ≠ 0) with hq' | hq'
      · exact Or.inr (Or.inr hq')
      · exact Or.inl hq'
  have h1 : Subsingleton (relativeCohomology R (X × Ioi (0 : ℝ)) R
      (ι ⁻¹' (Subtype.val ⁻¹' T)) n) := by
    let j : C(X, X × Ioi (0 : ℝ)) := ⟨fun x => (x, ⟨1, mem_Ioi.2 one_pos⟩), by fun_prop⟩
    have hj : MapsTo j S (ι ⁻¹' (Subtype.val ⁻¹' T)) := fun x hx => Or.inl hx
    have hp : MapsTo (⟨Prod.fst, continuous_fst⟩ : C(X × Ioi (0 : ℝ), X))
        (ι ⁻¹' (Subtype.val ⁻¹' T)) S := fun p hp =>
      hp.resolve_right fun hlt => lt_asymm (a := (0 : ℝ)) p.2.2 hlt
    refine subsingleton_of_forall_eq 0 fun c => ?_
    have key := map_eq_of_homotopy R R n
      (f := j.comp (⟨Prod.fst, continuous_fst⟩ : C(X × Ioi (0 : ℝ), X)))
      (g := ContinuousMap.id (X × Ioi (0 : ℝ))) (hj.comp hp) (fun _ hx => hx)
      ⟨fun q => (q.2.1, ⟨(1 - (q.1 : ℝ)) + (q.1 : ℝ) * q.2.2.1, by
          rcases (q.1.2.1 : (0 : ℝ) ≤ q.1).eq_or_lt with h | h
          · rw [mem_Ioi, ← h]
            norm_num
          · exact mem_Ioi.2 (add_pos_of_nonneg_of_pos (sub_nonneg.2 q.1.2.2)
              (mul_pos h q.2.2.2))⟩), by fun_prop⟩
      (fun x => Prod.ext rfl (Subtype.ext (by simp [j])))
      (fun x => Prod.ext rfl (Subtype.ext (by simp)))
      (fun t x hx => Or.inl (hp hx))
    have hc := (LinearMap.congr_fun key c).trans
      (LinearMap.congr_fun (relativeCohomology.map_id R R _ n fun _ hx => hx) c)
    rw [LinearMap.id_apply, ← map_map R R n j _ hj hp c (hj.comp hp),
      Subsingleton.elim (map R R n j hj c) 0, map_zero] at hc
    exact hc.symm
  have hm : MapsTo ι (ι ⁻¹' (Subtype.val ⁻¹' T)) (Subtype.val ⁻¹' T) := fun _ hx => hx
  have h2 : Subsingleton (relativeCohomology R ↥S' R (Subtype.val ⁻¹' T) n) :=
    (bijective_map_excision R R ι hι _ hcover n hm).1.subsingleton
  exact (bijective_connecting_of_subsingleton (R := R) (A := R) (S := S') (T := T)
    (union_subset_union_right _ (preimage_mono fun _ hx => ne_of_lt hx))
    (subsingleton_prod_line_negative R R S) n).2.subsingleton

/-- The pairs `(X, X ∖ 0)` and `(X × ℝ, X × ℝ ∖ 0)`: vanishing moves up by one degree. -/
theorem subsingleton_prod_real_compl_zero [Zero X] [T1Space X] (n : ℕ)
    (h : Subsingleton (relativeCohomology R X R ({0}ᶜ : Set X) n)) :
    Subsingleton (relativeCohomology R (X × ℝ) R ({0}ᶜ : Set (X × ℝ)) (n + 1)) := by
  have e : ({0}ᶜ : Set (X × ℝ)) = Prod.fst ⁻¹' ({0}ᶜ : Set X) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) := by
    ext p
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_preimage, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero, not_and_or]
  rw [e]
  exact subsingleton_prod_real R isOpen_compl_singleton n h

/-- `H²` and `H³` of `(ℂ², ℂ² ∖ 0)` vanish. -/
theorem subsingleton_complex_prod {k : ℕ} (hk : k = 2 ∨ k = 3) :
    Subsingleton (relativeCohomology R (ℂ × ℂ) R ({0}ᶜ : Set (ℂ × ℂ)) k) := by
  have h4 : Subsingleton (relativeCohomology R (((ℝ × ℝ) × ℝ) × ℝ) R
      ({0}ᶜ : Set (((ℝ × ℝ) × ℝ) × ℝ)) k) := by
    rcases hk with rfl | rfl
    · exact subsingleton_prod_real_compl_zero R 1 (subsingleton_prod_real_compl_zero R 0
        (subsingleton_zero_of_nonempty R R ⟨(1, 0), by simp⟩))
    · exact subsingleton_prod_real_compl_zero R 2 (subsingleton_prod_real_compl_zero R 1
        (subsingleton_prod_real_compl_zero R 0
          (subsingleton_zero_of_nonempty R R ⟨1, one_ne_zero⟩)))
  let f : C(ℂ × ℂ, ((ℝ × ℝ) × ℝ) × ℝ) :=
    ⟨fun p => (((p.1.re, p.1.im), p.2.re), p.2.im), by fun_prop⟩
  let g : C(((ℝ × ℝ) × ℝ) × ℝ, ℂ × ℂ) :=
    ⟨fun q => ((q.1.1.1 : ℂ) + q.1.1.2 * Complex.I, (q.1.2 : ℂ) + q.2 * Complex.I), by fun_prop⟩
  have hfg : f.comp g = ContinuousMap.id _ := by
    ext q <;> simp [f, g]
  have hgf : g.comp f = ContinuousMap.id _ := by
    ext p <;> simp [f, g]
  have hf : MapsTo f ({0}ᶜ : Set (ℂ × ℂ)) ({0}ᶜ) := fun p hp h0 => hp (by
    have h1 := congrArg g h0
    have h2 : g (f p) = p := DFunLike.congr_fun hgf p
    rw [h2] at h1
    rw [h1]
    ext <;> simp [g])
  have hg : MapsTo g ({0}ᶜ : Set (((ℝ × ℝ) × ℝ) × ℝ)) ({0}ᶜ) := fun q hq h0 => hq (by
    have h1 := congrArg f h0
    have h2 : f (g q) = q := DFunLike.congr_fun hfg q
    rw [h2] at h1
    rw [h1]
    ext <;> simp [f])
  exact (bijective_map_of_inverse R R k f g hf hg hgf hfg).2.subsingleton

/-- Two charts `ℂ × ℂ` of a pair `(E, T)`, the first covering the points of the second with
nonzero first coordinate: restriction to the fibre over `0` of the first chart is bijective in
degree `2`. -/
theorem bijective_map_fiber_of_two_charts {E : Type} [TopologicalSpace E] {T : Set E}
    (hT : IsOpen T) (K₀ K₁ : C(ℂ × ℂ, E)) (hK₀ : IsOpenEmbedding K₀)
    (hK₁ : IsOpenEmbedding K₁) (hcover : range K₀ ∪ range K₁ = univ)
    (h₀ : K₀ ⁻¹' T = Prod.snd ⁻¹' ({0}ᶜ : Set ℂ))
    (h₁ : K₁ ⁻¹' (range K₀ ∪ T) = ({0}ᶜ : Set (ℂ × ℂ)))
    (r : C(ℂ, E)) (hr₀ : ∀ v, r v = K₀ (0, v)) (hr : MapsTo r ({0}ᶜ : Set ℂ) T) :
    Function.Bijective (map R R 2 r hr) := by
  set S : Set E := range K₀ ∪ T with hSdef
  have hSo : IsOpen S := hK₀.isOpen_range.union hT
  have hES : ∀ k, k = 2 ∨ k = 3 → Subsingleton (relativeCohomology R E R S k) := fun k hk => by
    have hU : interior (range K₁) ∪ interior S = univ := by
      rw [hK₁.isOpen_range.interior_eq, hSo.interior_eq, hSdef]
      refine eq_univ_of_forall fun x => ?_
      rcases (hcover.symm ▸ mem_univ x : x ∈ range K₀ ∪ range K₁) with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    have hm : MapsTo K₁ (K₁ ⁻¹' S) S := fun _ hx => hx
    have h' : Subsingleton (relativeCohomology R (ℂ × ℂ) R (K₁ ⁻¹' S) k) := by
      rw [h₁]
      exact subsingleton_complex_prod R hk
    exact (bijective_map_excision R R K₁ hK₁.isEmbedding S hU k hm).1.subsingleton
  let ι : C(ℂ × ℂ, ↥S) := ⟨fun p => ⟨K₀ p, Or.inl ⟨p, rfl⟩⟩, by fun_prop⟩
  have hι : IsEmbedding ι := hK₀.isEmbedding.codRestrict S _
  have hrange : range ι = Subtype.val ⁻¹' range K₀ := by
    ext q
    exact ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
  have hU : interior (range ι) ∪ interior (Subtype.val ⁻¹' T : Set ↥S) = univ := by
    rw [hrange, (hK₀.isOpen_range.preimage continuous_subtype_val).interior_eq,
      (hT.preimage continuous_subtype_val).interior_eq]
    exact eq_univ_of_forall fun q => q.2
  have hm : MapsTo ι (ι ⁻¹' (Subtype.val ⁻¹' T)) (Subtype.val ⁻¹' T) := fun _ hx => hx
  have hex := bijective_map_excision R R ι hι _ hU 2 hm
  let i₀ : C(ℂ, ℂ × ℂ) := ⟨fun v => (0, v), by fun_prop⟩
  let q₀ : C(ℂ × ℂ, ℂ) := ⟨Prod.snd, continuous_snd⟩
  have hpre : ι ⁻¹' (Subtype.val ⁻¹' T) = Prod.snd ⁻¹' ({0}ᶜ : Set ℂ) := h₀
  have hi : MapsTo i₀ ({0}ᶜ : Set ℂ) (ι ⁻¹' (Subtype.val ⁻¹' T)) := fun v hv => by
    rw [hpre]
    exact hv
  have hq : MapsTo q₀ (ι ⁻¹' (Subtype.val ⁻¹' T)) ({0}ᶜ : Set ℂ) := fun p hp => by
    rw [hpre] at hp
    exact hp
  have hfib : Function.Bijective (map R R 2 i₀ hi) := by
    refine bijective_map_of_homotopyEquiv R R 2 i₀ q₀ hi hq ?_ ?_
    · exact ContinuousMap.HomotopicWith.refl _ fun _ hx => hx
    · exact ⟨{ toFun := fun p => ((p.1 : ℝ) • p.2.1, p.2.2)
               continuous_toFun := by fun_prop
               map_zero_left := fun p => by simp [i₀, q₀]
               map_one_left := fun p => by simp
               prop' := fun t p hp => by
                rw [hpre] at hp ⊢
                exact hp }⟩
  let inc : C(↥S, E) := (ContinuousMap.id E).restrict S
  have hinc : MapsTo inc (Subtype.val ⁻¹' T) T := fun _ hx => hx
  have hrw : ∀ c, map R R 2 r hr c = map R R 2 i₀ hi (map R R 2 ι hm (map R R 2 inc hinc c)) := by
    intro c
    rw [map_map R R 2 inc ι hinc hm c (hinc.comp hm),
      map_map R R 2 (inc.comp ι) i₀ (hinc.comp hm) hi c ((hinc.comp hm).comp hi)]
    congr 2
    exact ContinuousMap.ext fun v => (hr₀ v)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    rw [hrw, LinearMap.map_eq_zero_iff _ hfib.1, LinearMap.map_eq_zero_iff _ hex.1] at hc
    have hid : MapsTo (ContinuousMap.id E) T S := fun _ hx => Or.inr hx
    obtain ⟨c', hc'⟩ := exists_map_id_eq_of_map_restrict_eq_zero R R 2 hid hinc c hc
    have := hES 2 (Or.inl rfl)
    rw [← hc', Subsingleton.elim c' 0, map_zero]
  · intro d
    obtain ⟨d₁, rfl⟩ := hfib.2 d
    obtain ⟨d₂, rfl⟩ := hex.2 d₁
    have := hES 3 (Or.inr rfl)
    obtain ⟨c, rfl⟩ := exists_map_restrict_eq_of_connecting_eq_zero R R 2 subset_union_right
      hinc d₂ (Subsingleton.elim (α := relativeCohomology R E R S 3) _ _)
    exact ⟨c, hrw c⟩

/-- A class that vanishes in the absolute cohomology pulls back to zero along a map of pairs
whose map of subspaces kills the absolute cohomology of the degree below. -/
theorem map_eq_zero_of_map_id_eq_zero {Y : Type} [TopologicalSpace Y] {S : Set X} {T : Set Y}
    (n : ℕ) (f : C(X, Y)) (hf : MapsTo f S T) (g : C(↥S, ↥T)) (hfg : ∀ s, (g s : Y) = f s)
    (hg : ∀ a : relativeCohomology R ↥T R (Subtype.val ⁻¹' (∅ : Set Y)) n,
      map R R n g (fun _ hx => hx.elim : MapsTo g (∅ : Set ↥S) _) a = 0)
    (u : relativeCohomology R Y R T (n + 1))
    (hu : map R R (n + 1) (ContinuousMap.id Y) (mapsTo_empty _ _) u = 0) :
    map R R (n + 1) f hf u = 0 := by
  obtain ⟨a, rfl⟩ := exists_connecting_eq_of_map_id_eq_zero R R (T := (∅ : Set Y)) n
    (mapsTo_empty _ _) u hu
  rw [map_connecting R R f hf g hfg (fun _ hx => hx.elim : MapsTo g (∅ : Set ↥S) _) n a, hg a,
    map_zero]

/-- A constant map kills the cohomology of positive degree. -/
theorem map_const_eq_zero {Y : Type} [TopologicalSpace Y] {T : Set Y} {n : ℕ} (hn : n ≠ 0)
    (y : Y) (c : relativeCohomology R Y R T n) :
    map R R n (ContinuousMap.const X y) (mapsTo_empty _ _ : MapsTo _ (∅ : Set X) T) c = 0 := by
  have h : Subsingleton (relativeCohomology R Unit R (∅ : Set Unit) n) :=
    subsingleton_empty_of_subsingleton R R hn
  rw [show map R R n (ContinuousMap.const X y) (mapsTo_empty _ _ : MapsTo _ (∅ : Set X) T) c =
      map R R n (ContinuousMap.const X ()) (mapsTo_empty _ _ : MapsTo _ (∅ : Set X) (∅ : Set Unit))
        (map R R n (ContinuousMap.const Unit y) (mapsTo_empty _ _) c) from
    (map_map R R n (ContinuousMap.const Unit y) (ContinuousMap.const X ()) (mapsTo_empty _ _)
      (mapsTo_empty _ _) c (mapsTo_empty _ _)).symm,
    Subsingleton.elim (map R R n (ContinuousMap.const Unit y) (mapsTo_empty _ _) c) 0, map_zero]

end AlgebraicTopology.relativeCohomology

namespace Bundle

open OnePoint AlgebraicTopology.relativeCohomology

/-- The two open sets of the Riemann sphere: the finite points, and the points other than `0`. -/
def sphereBaseSet : Fin 2 → Set (OnePoint ℂ)
  | 0 => range ((↑) : ℂ → OnePoint ℂ)
  | 1 => {x | x ≠ ((0 : ℂ) : OnePoint ℂ)}

/-- The two sets are open. -/
theorem isOpen_sphereBaseSet : ∀ i, IsOpen (sphereBaseSet i)
  | 0 => isOpen_range_coe
  | 1 => isOpen_ne_fun continuous_id continuous_const

/-- The coordinate of a finite point, and `1` at infinity. -/
noncomputable def sphereCoord (x : OnePoint ℂ) : ℂ :=
  OnePoint.elim x 1 id

/-- The coordinate of a point other than `0` near infinity: `1/x`, and `0` at infinity. -/
noncomputable def sphereInvCoord (x : OnePoint ℂ) : ℂ :=
  OnePoint.elim x 0 fun z => z⁻¹

/-- The coordinate `1/x` is continuous away from `0`. -/
theorem continuousOn_sphereInvCoord : ContinuousOn sphereInvCoord (sphereBaseSet 1) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  induction x using OnePoint.rec with
  | infty =>
    refine continuousAt_infty'.2 ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  | coe z =>
    exact isOpenEmbedding_coe.continuousAt_iff (g := sphereInvCoord).1
      (continuousAt_inv₀ fun h => hx (h ▸ rfl))

/-- The factor of the change of coordinates between the two charts. -/
noncomputable def sphereTransition (i j : Fin 2) (x : OnePoint ℂ) : ℂ :=
  if i = j then 1 else if i = 0 then sphereCoord x else (sphereCoord x)⁻¹

/-- On the intersection of two different open sets the coordinate is not zero. -/
theorem sphereCoord_ne_zero {x : OnePoint ℂ} (h₀ : x ∈ sphereBaseSet 0)
    (h₁ : x ∈ sphereBaseSet 1) : sphereCoord x ≠ 0 := by
  obtain ⟨z, rfl⟩ := h₀
  exact fun h => h₁ (congrArg _ (show z = 0 from h))

/-- The tautological line bundle over the Riemann sphere, as a real vector bundle core of rank
two: from the chart of the finite points to the other one a vector is multiplied by the
coordinate of the point. -/
noncomputable def sphereLine : VectorBundleCore ℝ (OnePoint ℂ) ℂ (Fin 2) where
  baseSet := sphereBaseSet
  isOpen_baseSet := isOpen_sphereBaseSet
  indexAt x := OnePoint.elim x 1 fun _ => 0
  mem_baseSet_at x := by
    induction x using OnePoint.rec with
    | infty => exact infty_ne_coe 0
    | coe z => exact ⟨z, rfl⟩
  coordChange i j x := sphereTransition i j x • ContinuousLinearMap.id ℝ ℂ
  coordChange_self i x _ v := by simp [sphereTransition]
  continuousOn_coordChange i j := by
    refine (continuous_id.smul continuous_const :
      Continuous fun c : ℂ => c • ContinuousLinearMap.id ℝ ℂ).comp_continuousOn ?_
    have hc : ContinuousOn sphereCoord (sphereBaseSet 0) := by
      rintro _ ⟨z, rfl⟩
      exact (isOpenEmbedding_coe.continuousAt_iff (g := sphereCoord).1
        continuous_id.continuousAt).continuousWithinAt
    fin_cases i <;> fin_cases j
    · exact continuousOn_const
    · exact hc.mono inter_subset_left
    · exact (hc.mono inter_subset_right).inv₀ fun x hx => sphereCoord_ne_zero hx.2 hx.1
    · exact continuousOn_const
  coordChange_comp i j k x hx v := by
    obtain ⟨⟨hi, hj⟩, hk⟩ := hx
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [sphereTransition] at hi hj hk ⊢
    · rw [← mul_assoc, inv_mul_cancel₀ (sphereCoord_ne_zero hi hj), one_mul]
    · rw [← mul_assoc, mul_inv_cancel₀ (sphereCoord_ne_zero hj hi), one_mul]

/-- The changes of coordinates multiply by `sphereTransition`. -/
theorem sphereLine_coordChange_apply (i j : Fin 2) (x : OnePoint ℂ) (v : ℂ) :
    sphereLine.coordChange i j x v = sphereTransition i j x * v :=
  rfl

/-- The complex orientation of the fibres of `Bundle.sphereLine`. -/
noncomputable def sphereLineOrientation (b : OnePoint ℂ) :
    Orientation ℝ (sphereLine.Fiber b) (Fin 2) :=
  (Complex.basisOneI.orientation : Orientation ℝ ℂ (Fin 2))

/-- The inverse of the second coordinate of the sphere, defined on all of `ℂ`. -/
noncomputable def sphereSecondPoint (y : ℂ) : OnePoint ℂ :=
  if y = 0 then ∞ else ((y⁻¹ : ℂ) : OnePoint ℂ)

/-- `sphereSecondPoint` takes its values outside the point `0`, and `sphereInvCoord` inverts it. -/
theorem sphereSecondPoint_mem (y : ℂ) :
    sphereSecondPoint y ∈ sphereBaseSet 1 ∧ sphereInvCoord (sphereSecondPoint y) = y := by
  unfold sphereSecondPoint
  by_cases hy : y = 0
  · rw [if_pos hy, hy]
    exact ⟨infty_ne_coe 0, rfl⟩
  · rw [if_neg hy]
    exact ⟨fun h => hy (inv_eq_zero.1 (OnePoint.coe_injective h)), inv_inv y⟩

/-- Every point other than `0` is `sphereSecondPoint` of its second coordinate. -/
theorem sphereSecondPoint_invCoord {x : OnePoint ℂ} (hx : x ∈ sphereBaseSet 1) :
    sphereSecondPoint (sphereInvCoord x) = x := by
  induction x using OnePoint.rec with
  | infty => exact if_pos rfl
  | coe z =>
    have hz : z ≠ 0 := fun h => hx (h ▸ rfl)
    change (if z⁻¹ = 0 then _ else ((z⁻¹⁻¹ : ℂ) : OnePoint ℂ)) = _
    rw [if_neg (inv_ne_zero hz), inv_inv]

/-- `sphereSecondPoint` is continuous. -/
theorem continuous_sphereSecondPoint : Continuous sphereSecondPoint := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y = 0
  · subst hy
    rw [continuousAt_iff_punctured_nhds]
    have h0 : sphereSecondPoint 0 = ∞ := if_pos rfl
    rw [h0]
    have h1 : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 ∞) := by
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_nhdsNE_zero
    exact h1.congr' (eventually_nhdsWithin_of_forall fun z hz => (if_neg hz).symm)
  · exact ((OnePoint.continuous_coe.continuousAt).comp (continuousAt_inv₀ hy)).congr
      (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hy) fun z hz => (if_neg hz).symm)

/-- A chart of `Bundle.sphereLine` read along a map `ψ` of `ℂ` onto its base set. -/
noncomputable def sphereLineChart (i : Fin 2) (ψ : C(ℂ, OnePoint ℂ))
    (hψ : ∀ z, ψ z ∈ sphereBaseSet i) : C(ℂ × ℂ, TotalSpace ℂ sphereLine.Fiber) :=
  ⟨fun p => (sphereLine.localTriv i).toOpenPartialHomeomorph.symm (ψ p.1, p.2),
    (sphereLine.localTriv i).toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
      ((ψ.continuous.comp continuous_fst).prodMk continuous_snd)
      fun p => ⟨hψ p.1, mem_univ _⟩⟩

/-- A chart read along an open embedding onto its base set is an open embedding. -/
theorem isOpenEmbedding_sphereLineChart (i : Fin 2) (ψ : C(ℂ, OnePoint ℂ))
    (hψ : ∀ z, ψ z ∈ sphereBaseSet i) (h : IsOpenEmbedding ψ) :
    IsOpenEmbedding (sphereLineChart i ψ hψ) := by
  have hmem : ∀ p : ℂ × ℂ, Prod.map ψ id p ∈
      (sphereLine.localTriv i).toOpenPartialHomeomorph.target := fun p => ⟨hψ p.1, mem_univ _⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (ContinuousMap.continuous _)
    (fun p q hpq => (h.prodMap IsOpenEmbedding.id).injective
      ((sphereLine.localTriv i).toOpenPartialHomeomorph.symm.injOn (hmem p) (hmem q) hpq)) ?_
  intro U hU
  have he : sphereLineChart i ψ hψ '' U =
      (sphereLine.localTriv i).toOpenPartialHomeomorph.symm '' (Prod.map ψ id '' U) := by
    rw [image_image]
    rfl
  rw [he]
  exact (sphereLine.localTriv i).toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target
    ((h.prodMap IsOpenEmbedding.id).isOpenMap U hU)
    (by rintro _ ⟨p, -, rfl⟩; exact hmem p)

/-- The first chart, over the finite points. -/
noncomputable def sphereLineChartZero : C(ℂ × ℂ, TotalSpace ℂ sphereLine.Fiber) :=
  sphereLineChart 0 ⟨((↑) : ℂ → OnePoint ℂ), OnePoint.continuous_coe⟩ fun z => mem_range_self z

/-- The second chart, over the points other than `0`, in the coordinate `y = 1/x`. -/
noncomputable def sphereLineChartOne : C(ℂ × ℂ, TotalSpace ℂ sphereLine.Fiber) :=
  sphereLineChart 1 ⟨sphereSecondPoint, continuous_sphereSecondPoint⟩
    fun y => (sphereSecondPoint_mem y).1

/-- `sphereSecondPoint` is an open embedding. -/
theorem isOpenEmbedding_sphereSecondPoint : IsOpenEmbedding sphereSecondPoint := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_sphereSecondPoint
    (Function.LeftInverse.injective fun y => (sphereSecondPoint_mem y).2) fun U hU => ?_
  have he : sphereSecondPoint '' U = sphereBaseSet 1 ∩ sphereInvCoord ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(sphereSecondPoint_mem y).1, by rw [mem_preimage, (sphereSecondPoint_mem y).2]; exact hy⟩
    · exact fun hx => ⟨sphereInvCoord x, hx.2, sphereSecondPoint_invCoord hx.1⟩
  rw [he]
  exact continuousOn_sphereInvCoord.isOpen_inter_preimage (isOpen_sphereBaseSet 1) hU

/-- The first chart puts `(x, v)` at the vector `v` over `x`. -/
theorem sphereLineChartZero_apply (x v : ℂ) :
    sphereLineChartZero (x, v) = ⟨(x : OnePoint ℂ), v⟩ := by
  change (⟨(x : OnePoint ℂ), sphereLine.coordChange 0 0 (x : OnePoint ℂ) v⟩ :
    TotalSpace ℂ sphereLine.Fiber) = _
  refine congrArg (TotalSpace.mk (x : OnePoint ℂ)) ?_
  change sphereTransition 0 0 (x : OnePoint ℂ) * v = v
  simp [sphereTransition]

/-- The second chart at a finite point: the vector is multiplied by the coordinate. -/
theorem sphereLineChartOne_apply {y : ℂ} (hy : y ≠ 0) (w : ℂ) :
    sphereLineChartOne (y, w) = ⟨((y⁻¹ : ℂ) : OnePoint ℂ), y * w⟩ := by
  have h : sphereSecondPoint y = ((y⁻¹ : ℂ) : OnePoint ℂ) := if_neg hy
  change (⟨sphereSecondPoint y,
    sphereLine.coordChange 1 (sphereLine.indexAt (sphereSecondPoint y))
      (sphereSecondPoint y) w⟩ : TotalSpace ℂ sphereLine.Fiber) = _
  rw [h]
  change (⟨((y⁻¹ : ℂ) : OnePoint ℂ),
    sphereLine.coordChange 1 0 ((y⁻¹ : ℂ) : OnePoint ℂ) w⟩ :
      TotalSpace ℂ sphereLine.Fiber) = _
  refine congrArg (TotalSpace.mk ((y⁻¹ : ℂ) : OnePoint ℂ)) ?_
  change sphereTransition 1 0 ((y⁻¹ : ℂ) : OnePoint ℂ) * w = y * w
  simp [sphereTransition, sphereCoord]

/-- The second chart over infinity puts `w` at the vector `w`. -/
theorem sphereLineChartOne_apply_zero (w : ℂ) :
    sphereLineChartOne (0, w) = ⟨∞, w⟩ := by
  have h : sphereSecondPoint 0 = ∞ := if_pos rfl
  change (⟨sphereSecondPoint 0,
    sphereLine.coordChange 1 (sphereLine.indexAt (sphereSecondPoint 0))
      (sphereSecondPoint 0) w⟩ : TotalSpace ℂ sphereLine.Fiber) = _
  rw [h]
  change (⟨∞, sphereLine.coordChange 1 1 ∞ w⟩ : TotalSpace ℂ sphereLine.Fiber) = _
  refine congrArg (TotalSpace.mk (∞ : OnePoint ℂ)) ?_
  change sphereTransition 1 1 (∞ : OnePoint ℂ) * w = w
  simp [sphereTransition]

/-- A point of the first chart is in the deleted space exactly when its vector is not zero. -/
theorem preimage_deletedSpace_chartZero :
    sphereLineChartZero ⁻¹' deletedSpace ℂ sphereLine.Fiber = Prod.snd ⁻¹' ({0}ᶜ : Set ℂ) := by
  ext ⟨x, v⟩
  rw [mem_preimage, sphereLineChartZero_apply]
  rfl

/-- The deleted space of the tautological bundle is open. -/
theorem isOpen_deletedSpace_sphereLine : IsOpen (deletedSpace ℂ sphereLine.Fiber) := by
  have h1 : sphereLineChartOne ⁻¹' deletedSpace ℂ sphereLine.Fiber =
      Prod.snd ⁻¹' ({0}ᶜ : Set ℂ) := by
    ext ⟨y, w⟩
    rw [mem_preimage]
    by_cases hy : y = 0
    · rw [hy, sphereLineChartOne_apply_zero]
      rfl
    · rw [sphereLineChartOne_apply hy]
      exact ⟨fun h h0 => h (show y * w = 0 by rw [show w = 0 from h0, mul_zero]),
        fun h h0 => h ((mul_eq_zero.1 (show y * w = 0 from h0)).resolve_left hy)⟩
  have h0 := isOpenEmbedding_sphereLineChart 0 ⟨_, OnePoint.continuous_coe⟩
    (fun z => mem_range_self z) OnePoint.isOpenEmbedding_coe
  have h1' := isOpenEmbedding_sphereLineChart 1 ⟨_, continuous_sphereSecondPoint⟩
    (fun y => (sphereSecondPoint_mem y).1) isOpenEmbedding_sphereSecondPoint
  have hz : IsOpen (Prod.snd ⁻¹' ({0}ᶜ : Set ℂ) : Set (ℂ × ℂ)) :=
    isOpen_compl_singleton.preimage continuous_snd
  have he : deletedSpace ℂ sphereLine.Fiber =
      sphereLineChartZero '' (Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) ∪
        sphereLineChartOne '' (Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro ⟨b, v⟩ hv
      induction b using OnePoint.rec with
      | infty => exact Or.inr ⟨(0, v), hv, sphereLineChartOne_apply_zero v⟩
      | coe x => exact Or.inl ⟨(x, v), hv, sphereLineChartZero_apply x v⟩
    · rw [image_subset_iff, preimage_deletedSpace_chartZero]
    · rw [image_subset_iff, h1]
  rw [he]
  exact (h0.isOpenMap _ hz).union (h1'.isOpenMap _ hz)

/-- Restriction to the fibre over `0` is a bijection in degree two. -/
theorem bijective_map_fiberInclusion_sphereLine :
    Function.Bijective (map ℤ ℤ 2 (fiberInclusion ℂ sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ))
      (mapsTo_fiberInclusion ℂ sphereLine.Fiber _)) := by
  refine bijective_map_fiber_of_two_charts ℤ isOpen_deletedSpace_sphereLine
    sphereLineChartZero sphereLineChartOne
    (isOpenEmbedding_sphereLineChart 0 ⟨_, OnePoint.continuous_coe⟩ (fun z => mem_range_self z)
      OnePoint.isOpenEmbedding_coe)
    (isOpenEmbedding_sphereLineChart 1 ⟨_, continuous_sphereSecondPoint⟩
      (fun y => (sphereSecondPoint_mem y).1) isOpenEmbedding_sphereSecondPoint)
    (eq_univ_of_forall ?_) preimage_deletedSpace_chartZero ?_ _
    (fun v => (sphereLineChartZero_apply 0 v).symm) _
  · rintro ⟨b, v⟩
    induction b using OnePoint.rec with
    | infty => exact Or.inr ⟨(0, v), sphereLineChartOne_apply_zero v⟩
    | coe x => exact Or.inl ⟨(x, v), sphereLineChartZero_apply x v⟩
  · ext ⟨y, w⟩
    rw [mem_preimage, mem_union]
    by_cases hy : y = 0
    · subst hy
      rw [sphereLineChartOne_apply_zero]
      constructor
      · rintro (⟨p, hp⟩ | h)
        · rw [sphereLineChartZero_apply] at hp
          exact absurd (congrArg TotalSpace.proj hp) (coe_ne_infty _)
        · exact fun h0 => h (congrArg Prod.snd h0)
      · exact fun h => Or.inr fun h0 => h (Prod.ext rfl h0)
    · refine iff_of_true (Or.inl ⟨(y⁻¹, y * w), ?_⟩) fun h0 => hy (congrArg Prod.fst h0)
      rw [sphereLineChartOne_apply hy, sphereLineChartZero_apply]

/-- The restrictions of a class to all the fibres agree: they are joined by paths in the charts,
and the change of coordinates at the point `1` is the identity. -/
theorem map_fiberInclusion_sphereLine_eq (b : OnePoint ℂ)
    (u : relativeCohomology ℤ (TotalSpace ℂ sphereLine.Fiber) ℤ
      (deletedSpace ℂ sphereLine.Fiber) 2) :
    (map ℤ ℤ 2 (fiberInclusion ℂ sphereLine.Fiber b)
      (mapsTo_fiberInclusion ℂ sphereLine.Fiber b) u :
        relativeCohomology ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2) =
      map ℤ ℤ 2 (fiberInclusion ℂ sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ))
        (mapsTo_fiberInclusion ℂ sphereLine.Fiber _) u := by
  have fin : ∀ x : ℂ, (map ℤ ℤ 2 (fiberInclusion ℂ sphereLine.Fiber (x : OnePoint ℂ))
      (mapsTo_fiberInclusion ℂ sphereLine.Fiber _) u :
        relativeCohomology ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2) =
      map ℤ ℤ 2 (fiberInclusion ℂ sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ))
        (mapsTo_fiberInclusion ℂ sphereLine.Fiber _) u := fun x => by
    refine LinearMap.congr_fun (map_eq_of_homotopy ℤ ℤ 2 _ _
      (sphereLineChartZero.comp ⟨fun p : unitInterval × ℂ =>
        ((1 - (p.1 : ℝ) : ℂ) * x, p.2), by fun_prop⟩) ?_ ?_ ?_) u
    · intro v
      simp [sphereLineChartZero_apply]
      rfl
    · intro v
      simp [sphereLineChartZero_apply]
      rfl
    · intro t v hv
      rw [ContinuousMap.comp_apply, sphereLineChartZero_apply]
      exact hv
  induction b using OnePoint.rec with
  | coe x => exact fin x
  | infty =>
    refine (LinearMap.congr_fun (map_eq_of_homotopy ℤ ℤ 2 _
      (mapsTo_fiberInclusion ℂ sphereLine.Fiber ((1 : ℂ) : OnePoint ℂ))
      (sphereLineChartOne.comp ⟨fun p : unitInterval × ℂ => (((p.1 : ℝ) : ℂ), p.2), by fun_prop⟩)
      ?_ ?_ ?_) u).trans (fin 1)
    · intro (v : ℂ)
      change sphereLineChartOne (((0 : ℝ) : ℂ), (v : ℂ)) = _
      rw [Complex.ofReal_zero]
      exact sphereLineChartOne_apply_zero v
    · intro (v : ℂ)
      change sphereLineChartOne (((1 : ℝ) : ℂ), (v : ℂ)) = _
      refine (congrArg (fun r : ℂ => sphereLineChartOne (r, (v : ℂ))) Complex.ofReal_one).trans
        ((sphereLineChartOne_apply one_ne_zero (v : ℂ)).trans ?_)
      rw [inv_one]
      exact congrArg (TotalSpace.mk ((1 : ℂ) : OnePoint ℂ)) (one_mul (v : ℂ))
    · intro t (v : ℂ) hv
      rw [ContinuousMap.comp_apply]
      rcases eq_or_ne (((t : ℝ) : ℂ)) 0 with h | h
      · change sphereLineChartOne (((t : ℝ) : ℂ), v) ∈ _
        rw [h, sphereLineChartOne_apply_zero]
        exact hv
      · change sphereLineChartOne (((t : ℝ) : ℂ), v) ∈ _
        rw [sphereLineChartOne_apply h]
        exact mul_ne_zero (a := ((t : ℝ) : ℂ)) (b := (v : ℂ)) h hv

/-- A class of `H²(E, E₀)` of the tautological bundle that vanishes in `H²(E)` vanishes on the
fibre over `0`: inside `E₀` the punctured fibre moves to the section `(v⁻¹, v)` of the first
chart, which is `(v, 1)` in the second, and from there to a point. -/
theorem map_fiberInclusion_eq_zero_of_map_id_eq_zero
    (u : relativeCohomology ℤ (TotalSpace ℂ sphereLine.Fiber) ℤ
      (deletedSpace ℂ sphereLine.Fiber) 2)
    (hu : map ℤ ℤ 2 (ContinuousMap.id _) (mapsTo_empty _ _) u = 0) :
    (map ℤ ℤ 2 (fiberInclusion ℂ sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ))
      (mapsTo_fiberInclusion ℂ sphereLine.Fiber _) u :
        relativeCohomology ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2) = 0 := by
  let g : C(↥({0}ᶜ : Set ℂ), ↥(deletedSpace ℂ sphereLine.Fiber)) :=
    ⟨fun v => ⟨fiberInclusion ℂ sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ) v.1,
      mapsTo_fiberInclusion ℂ sphereLine.Fiber _ v.2⟩,
      ((fiberInclusion ℂ sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ)).continuous.comp
        continuous_subtype_val).subtype_mk _⟩
  refine map_eq_zero_of_map_id_eq_zero ℤ 1 _ (mapsTo_fiberInclusion ℂ sphereLine.Fiber _) g
    (fun _ => rfl) (fun a => ?_) u hu
  have hin : Continuous fun v : ↥({0}ᶜ : Set ℂ) => (v.1)⁻¹ :=
    continuous_subtype_val.inv₀ fun v => v.2
  let H₀ : C(unitInterval × ↥({0}ᶜ : Set ℂ), TotalSpace ℂ sphereLine.Fiber) :=
    sphereLineChartZero.comp ⟨fun p => (((p.1 : ℝ) : ℂ) * (p.2.1)⁻¹, p.2.1),
      (((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (hin.comp continuous_snd)).prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hH₀ : ∀ p, H₀ p ∈ deletedSpace ℂ sphereLine.Fiber := fun p => by
    change sphereLineChartZero (((p.1 : ℝ) : ℂ) * (p.2.1)⁻¹, p.2.1) ∈ _
    rw [sphereLineChartZero_apply]
    exact p.2.2
  let H : C(unitInterval × ↥({0}ᶜ : Set ℂ), ↥(deletedSpace ℂ sphereLine.Fiber)) :=
    ⟨fun p => ⟨H₀ p, hH₀ p⟩, H₀.continuous.subtype_mk hH₀⟩
  have hone : ∀ y : ℂ, sphereLineChartOne (y, 1) ∈ deletedSpace ℂ sphereLine.Fiber := fun y => by
    rcases eq_or_ne y 0 with h | h
    · rw [h, sphereLineChartOne_apply_zero]
      exact (one_ne_zero : (1 : ℂ) ≠ 0)
    · rw [sphereLineChartOne_apply h, mul_one]
      exact h
  let K₀ : C(unitInterval × ↥({0}ᶜ : Set ℂ), TotalSpace ℂ sphereLine.Fiber) :=
    sphereLineChartOne.comp ⟨fun p => ((1 - (p.1 : ℝ) : ℂ) * p.2.1, 1),
      (((continuous_const.sub (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst))).mul
          (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const)⟩
  let K : C(unitInterval × ↥({0}ᶜ : Set ℂ), ↥(deletedSpace ℂ sphereLine.Fiber)) :=
    ⟨fun p => ⟨K₀ p, hone _⟩, K₀.continuous.subtype_mk fun _ => hone _⟩
  have hE : ∀ k : C(↥({0}ᶜ : Set ℂ), ↥(deletedSpace ℂ sphereLine.Fiber)),
      MapsTo k (∅ : Set ↥({0}ᶜ : Set ℂ)) (Subtype.val ⁻¹' ∅) := fun _ _ hx => hx.elim
  let k₁ : C(↥({0}ᶜ : Set ℂ), ↥(deletedSpace ℂ sphereLine.Fiber)) := homotopySlice H 1
  have e1 := map_eq_of_homotopy ℤ ℤ 1 (f := g) (g := k₁) (hE g) (hE k₁) H
    (fun v => Subtype.ext (by
      change sphereLineChartZero (((0 : ℝ) : ℂ) * (v.1)⁻¹, v.1) = _
      rw [Complex.ofReal_zero, zero_mul, sphereLineChartZero_apply]
      rfl))
    (fun _ => rfl) (fun _ _ hx => hx.elim)
  have e2 := map_eq_of_homotopy ℤ ℤ 1 (f := k₁)
    (g := ContinuousMap.const _ (⟨sphereLineChartOne (0, 1), hone 0⟩ :
      ↥(deletedSpace ℂ sphereLine.Fiber))) (hE k₁) (hE _) K
    (fun v => Subtype.ext (by
      have hv : v.1 ≠ 0 := v.2
      change sphereLineChartOne ((1 - ((0 : ℝ) : ℂ)) * v.1, 1) =
        sphereLineChartZero (((1 : ℝ) : ℂ) * (v.1)⁻¹, v.1)
      rw [Complex.ofReal_zero, sub_zero, one_mul, sphereLineChartOne_apply hv, Complex.ofReal_one,
        one_mul, sphereLineChartZero_apply, mul_one]))
    (fun v => Subtype.ext (by
      change sphereLineChartOne ((1 - ((1 : ℝ) : ℂ)) * v.1, 1) = _
      rw [Complex.ofReal_one, sub_self, zero_mul]
      rfl))
    (fun _ _ hx => hx.elim)
  exact (LinearMap.congr_fun (e1.trans e2) a).trans (map_const_eq_zero ℤ one_ne_zero _ a)

/-- **The Thom class of the tautological bundle.**  For every class `c` of `H²(ℂ, ℂ ∖ 0)` exactly
one class restricts to `c` on every fibre; and if `c + c ≠ 0`, twice this class is not zero in
the cohomology of the total space. -/
theorem sphereLine_thomClass (c : relativeCohomology ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2) :
    ∃ u, (∀ b, map ℤ ℤ 2 (fiberInclusion ℂ sphereLine.Fiber b)
        (mapsTo_fiberInclusion ℂ sphereLine.Fiber b) u = c) ∧
      (∀ v, (map ℤ ℤ 2 (fiberInclusion ℂ sphereLine.Fiber ((0 : ℂ) : OnePoint ℂ))
        (mapsTo_fiberInclusion ℂ sphereLine.Fiber _) v :
          relativeCohomology ℤ ℂ ℤ ({0}ᶜ : Set ℂ) 2) = c → v = u) ∧
      (c + c ≠ 0 → map ℤ ℤ 2 (ContinuousMap.id _) (mapsTo_empty _ _) (u + u) ≠ 0) := by
  obtain ⟨u, hu⟩ := bijective_map_fiberInclusion_sphereLine.2 c
  refine ⟨u, fun b => (map_fiberInclusion_sphereLine_eq b u).trans hu, fun v hv =>
    bijective_map_fiberInclusion_sphereLine.1 (hv.trans hu.symm), fun hc h0 => hc ?_⟩
  have := map_fiberInclusion_eq_zero_of_map_id_eq_zero (u + u) h0
  rw [map_add] at this
  rw [← hu]
  exact this

end Bundle
