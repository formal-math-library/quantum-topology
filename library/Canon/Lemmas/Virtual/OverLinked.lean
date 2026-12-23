/-
Closed sets in a thickened space of which one part passes over another part.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Parts of a link which pass over one another

Let `L` be a closed subset of a thickened space `S × [0, 1]`, for instance a link in a thickened
surface.  A part `A` of `L` which is closed and whose complement in `L` is closed, for instance a
union of components of a link, is detected by the continuous maps `f` from the complement of `A`
to the punctured plane which are `1` on the lower boundary `S × 0`: such a map winds around `A`,
and it is dual to a surface that hangs from `A` and reaches the upper boundary.  The rest of `L`
passes over `A` when some such map has no continuous logarithm on the rest of `L`; then
`Virtual.IsOverLinked L` holds.  For two disjoint circles this says that the number of times the
one passes over the other, counted with signs, is not zero.

The property is carried along by homeomorphisms of thickened spaces which keep the lower boundary
below, and by maps `g × id` for a homeomorphism `g` between open subsets of compact Hausdorff
spaces `S` and `S'` whose source contains the projection of `L`.  The second fact is what happens
at a destabilisation of a link in a thickened surface; it rests on the lifting of homotopies
through the exponential map.  A set whose parts have disjoint projections to `S` is not of this
kind, since each part can be lowered to the lower boundary without meeting the others.

## Main statements

* `Virtual.IsOverLinked`: some part of the set passes over the rest.
* `Virtual.IsOverLinked.image_homeomorph`: transport by a homeomorphism of thickened spaces.
* `Virtual.exists_map_openPartialHomeomorph`, `Virtual.IsOverLinked.image_openPartialHomeomorph`:
  transport of a map, and of the property, by `g × id`.
* `Virtual.exists_log_of_disjoint_fst`: a part whose projection misses the projection of `A` has
  a continuous logarithm.
* `Virtual.not_continuous_log_of_re_neg`: a closed curve in the punctured plane which winds once
  around the origin has no continuous logarithm.
-/

open Set Topology unitInterval

noncomputable section

namespace Virtual

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- A part of the closed set `L` of the thickened space `S × [0, 1]` passes over the rest: there
are a subset `A` of `L`, closed and with closed complement in `L`, and a continuous map `f` from
the complement of `A` to the punctured plane, equal to `1` on the lower boundary `S × 0`, which
has no continuous logarithm on the rest `L \ A` of `L`. -/
def IsOverLinked (L : Set (S × unitInterval)) : Prop :=
  ∃ (A : Set (S × unitInterval)) (f : S × unitInterval → ℂ),
    A ⊆ L ∧ IsClosed A ∧ IsClosed (L \ A) ∧ ContinuousOn f Aᶜ ∧ (∀ p ∉ A, f p ≠ 0) ∧
      (∀ x, f (x, 0) = 1) ∧
      ¬ ∃ θ : S × unitInterval → ℂ, ContinuousOn θ (L \ A) ∧ ∀ p ∈ L \ A, f p = Complex.exp (θ p)

/-- Lifting of homotopies through the exponential map: a homotopy of maps to the punctured plane
whose start has a continuous logarithm `θ₀` has a continuous logarithm `Θ` which starts at `θ₀`;
moreover `Θ` does not move at the points where the homotopy does not move. -/
theorem exists_log_of_homotopy {X : Type*} [TopologicalSpace X] {H : unitInterval × X → ℂ}
    (hH : Continuous H) (hH0 : ∀ q, H q ≠ 0) {θ₀ : X → ℂ} (hθ₀ : Continuous θ₀)
    (h0 : ∀ x, H (0, x) = Complex.exp (θ₀ x)) :
    ∃ Θ : unitInterval × X → ℂ, Continuous Θ ∧ (∀ q, H q = Complex.exp (Θ q)) ∧
      (∀ x, Θ (0, x) = θ₀ x) ∧ ∀ x, (∀ t, H (t, x) = H (0, x)) → ∀ t, Θ (t, x) = θ₀ x := by
  let H' : C(unitInterval × X, {z : ℂ // z ≠ 0}) :=
    ⟨fun q => ⟨H q, hH0 q⟩, hH.subtype_mk _⟩
  let f : C(X, ℂ) := ⟨θ₀, hθ₀⟩
  have H_0 : ∀ a, H' (0, a) = (⟨_, (f a).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) := fun a =>
    Subtype.ext (h0 a)
  have cov := Complex.isCoveringMap_exp
  let Θ := cov.liftHomotopy H' f H_0
  have hlift : ∀ q, H q = Complex.exp (Θ q) := fun q =>
    (congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H' f H_0) q)).symm
  have hzero : ∀ x, Θ (0, x) = θ₀ x := fun x => cov.liftHomotopy_zero H' f H_0 x
  refine ⟨Θ, Θ.continuous, hlift, hzero, fun x hx t => ?_⟩
  let γ : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun s => H' (s, x), H'.continuous.comp (Continuous.prodMk_left x)⟩
  have γ_0 : γ 0 = (⟨_, (θ₀ x).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) := H_0 x
  let Γ₁ : C(unitInterval, ℂ) := ⟨fun s => Θ (s, x), Θ.continuous.comp (Continuous.prodMk_left x)⟩
  have h₁ : Γ₁ = cov.liftPath γ (θ₀ x) γ_0 :=
    (cov.eq_liftPath_iff' γ_0).2
      ⟨funext fun s => Subtype.ext (hlift (s, x)).symm, hzero x⟩
  have h₂ : ContinuousMap.const unitInterval (θ₀ x) = cov.liftPath γ (θ₀ x) γ_0 :=
    (cov.eq_liftPath_iff' γ_0).2
      ⟨funext fun s => Subtype.ext ((h0 x).symm.trans (hx s).symm), rfl⟩
  have h₃ := congrArg (fun Γ : C(unitInterval, ℂ) => Γ t) (h₁.trans h₂.symm)
  exact h₃

/-- Making a map trivial near a vertical wall.  Let `A` be a closed part of the closed set `L`,
which does not meet the lower boundary, and let `f` be a continuous map from the complement of `A`
to the punctured plane which is `1` on the lower boundary.  If `Z` is a closed subset of `S` which
the projection of `L` does not meet, then `f` can be changed, away from `L`, into such a map which
is `1` on `V × [0, 1]` for an open neighbourhood `V` of `Z`. -/
theorem exists_eq_one_near [T2Space S] [CompactSpace S] {L A : Set (S × unitInterval)}
    {f : S × unitInterval → ℂ} (hAL : A ⊆ L) (hL : IsClosed L) (hbot : ∀ p ∈ L, p.2 ≠ 0)
    (hf : ContinuousOn f Aᶜ) (hf0 : ∀ p ∉ A, f p ≠ 0) (hf1 : ∀ x, f (x, 0) = 1)
    {Z : Set S} (hZ : IsClosed Z) (hZL : ∀ p ∈ L, p.1 ∉ Z) :
    ∃ (V : Set S) (f₁ : S × unitInterval → ℂ), IsOpen V ∧ Z ⊆ V ∧ ContinuousOn f₁ Aᶜ ∧
      (∀ p ∉ A, f₁ p ≠ 0) ∧ (∀ x, f₁ (x, 0) = 1) ∧ (∀ p : S × unitInterval, p.1 ∈ V → f₁ p = 1) ∧
      ∀ p ∈ L, f₁ p = f p := by
  have hπ : IsClosed (Prod.fst '' L) := (hL.isCompact.image continuous_fst).isClosed
  have hZπ : Z ⊆ (Prod.fst '' L)ᶜ := fun x hx ⟨p, hp, hpx⟩ => hZL p hp (hpx ▸ hx)
  obtain ⟨V, hV, hZV, hVπ⟩ := normal_exists_closure_subset hZ hπ.isOpen_compl hZπ
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed hπ isClosed_closure
    (Set.disjoint_left.2 fun x hx hx' => hVπ hx' hx)
  let m : unitInterval × S → S × unitInterval := fun q =>
    (q.2, ⟨q.1 * χ q.2, mul_nonneg q.1.2.1 (hχ q.2).1,
      mul_le_one₀ q.1.2.2 (hχ q.2).1 (hχ q.2).2⟩)
  have hm : Continuous m :=
    continuous_snd.prodMk (Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).mul (χ.continuous.comp continuous_snd)) _)
  have hmA : ∀ q, m q ∉ A := by
    intro q hq
    by_cases hx : q.2 ∈ Prod.fst '' L
    · have h0 : χ q.2 = 0 := hχ0 hx
      have h2 : (m q).2 = 0 := Subtype.ext (by simp [m, h0])
      exact hbot _ (hAL hq) h2
    · exact hx ⟨m q, hAL hq, rfl⟩
  have hm0 : ∀ x, m (0, x) = (x, 0) := fun x => Prod.ext rfl (Subtype.ext (by simp [m]))
  obtain ⟨Θ, hΘ, hΘe, hΘ0, hΘc⟩ := exists_log_of_homotopy (H := fun q => f (m q))
    (hf.comp_continuous hm hmA) (fun q => hf0 _ (hmA q)) (θ₀ := fun _ => 0) continuous_const
    (fun x => by simp only [hm0, hf1, Complex.exp_zero])
  refine ⟨V, fun p => f p * Complex.exp (-Θ (p.2, p.1)), hV, hZV, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf.mul (Complex.continuous_exp.comp
      (hΘ.comp (continuous_snd.prodMk continuous_fst)).neg).continuousOn
  · intro p hp
    exact mul_ne_zero (hf0 p hp) (Complex.exp_ne_zero _)
  · intro x
    simp only [hf1, hΘ0, neg_zero, Complex.exp_zero, mul_one]
  · intro p hp
    have h1 : χ p.1 = 1 := hχ1 (subset_closure hp)
    have hmp : m (p.2, p.1) = p := Prod.ext rfl (Subtype.ext (by simp [m, h1]))
    have hpA : p ∉ A := fun h => hVπ (subset_closure hp) ⟨p, hAL h, rfl⟩
    have h2 := hΘe (p.2, p.1)
    simp only [hmp] at h2
    simp only [Complex.exp_neg, ← h2]
    exact mul_inv_cancel₀ (hf0 p hpA)
  · intro p hp
    have h0 : χ p.1 = 0 := hχ0 ⟨p, hp, rfl⟩
    have hc : ∀ t, f (m (t, p.1)) = f (m (0, p.1)) := fun t =>
      congrArg f (Prod.ext rfl (Subtype.ext (by simp [m, h0])))
    have h2 := hΘc p.1 hc p.2
    simp only [h2, neg_zero, Complex.exp_zero, mul_one]

/-- The property is carried along by a homeomorphism of thickened spaces which keeps the lower
boundary below. -/
theorem IsOverLinked.image_homeomorph {L : Set (S × unitInterval)} (h : IsOverLinked L)
    (Φ : S × unitInterval ≃ₜ S' × unitInterval) (hΦ : ∀ p, (Φ p).2 = 0 ↔ p.2 = 0) :
    IsOverLinked (Φ '' L) := by
  obtain ⟨A, f, hAL, hA, hLA, hf, hf0, hf1, hlog⟩ := h
  have hd : Φ '' L \ Φ '' A = Φ '' (L \ A) := (image_sdiff Φ.injective L A).symm
  refine ⟨Φ '' A, f ∘ Φ.symm, image_mono hAL, Φ.isClosed_image.2 hA, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact Φ.isClosed_image.2 hLA
  · exact hf.comp Φ.symm.continuous.continuousOn fun q hq hq' =>
      hq ⟨Φ.symm q, hq', Φ.apply_symm_apply q⟩
  · intro q hq
    exact hf0 _ fun h' => hq ⟨Φ.symm q, h', Φ.apply_symm_apply q⟩
  · intro y
    have h2 : (Φ.symm (y, 0)).2 = 0 :=
      (hΦ (Φ.symm (y, 0))).1 (by rw [Φ.apply_symm_apply])
    have h3 : Φ.symm (y, 0) = ((Φ.symm (y, 0)).1, 0) := Prod.ext rfl h2
    simp only [Function.comp_apply]
    rw [h3]
    exact hf1 _
  · rintro ⟨θ, hθ, hθe⟩
    refine hlog ⟨θ ∘ Φ, hθ.comp Φ.continuous.continuousOn fun p hp => ?_, fun p hp => ?_⟩
    · rw [hd]
      exact mem_image_of_mem Φ hp
    · have h2 := hθe (Φ p) (by rw [hd]; exact mem_image_of_mem Φ hp)
      simpa using h2

/-- Transport of a map through `g × id`.  Let `g` be a homeomorphism from an open subset of `S`
which contains the projection of the closed set `L` onto an open subset of `S'`, let `A` be a
closed part of `L`, and let `f` be a continuous map from the complement of `A` to the punctured
plane which is `1` on the lower boundary.  Then there is such a map `f'` on the complement of the
image of `A` under `g × id` which takes at the image of every point of `L` the value of `f` at
that point.  The set `L` does not meet the lower boundary. -/
theorem exists_map_openPartialHomeomorph [T2Space S] [CompactSpace S] [T2Space S']
    {L A : Set (S × unitInterval)} {f : S × unitInterval → ℂ} (hAL : A ⊆ L) (hA : IsClosed A)
    (hL : IsClosed L) (hbot : ∀ p ∈ L, p.2 ≠ 0) (hf : ContinuousOn f Aᶜ)
    (hf0 : ∀ p ∉ A, f p ≠ 0) (hf1 : ∀ x, f (x, 0) = 1) (e : OpenPartialHomeomorph S S')
    (hsrc : ∀ p ∈ L, p.1 ∈ e.source) :
    ∃ f' : S' × unitInterval → ℂ,
      ContinuousOn f' ((fun p : S × unitInterval => (e p.1, p.2)) '' A)ᶜ ∧
        (∀ q ∉ (fun p : S × unitInterval => (e p.1, p.2)) '' A, f' q ≠ 0) ∧
        (∀ y, f' (y, 0) = 1) ∧ ∀ p ∈ L, f' (e p.1, p.2) = f p := by
  obtain ⟨V, f₁, hV, hZV, hf₁, hf₁0, hf₁1, hf₁V, hf₁L⟩ :=
    exists_eq_one_near hAL hL hbot hf hf0 hf1 (Z := e.sourceᶜ) e.open_source.isClosed_compl
      (fun p hp h' => h' (hsrc p hp))
  have hVs : Vᶜ ⊆ e.source := compl_subset_comm.1 hZV
  set G : S × unitInterval → S' × unitInterval := fun p => (e p.1, p.2) with hG
  have hGc : ContinuousOn G (e.source ×ˢ univ) :=
    (e.continuousOn.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd
  have hLs : L ⊆ e.source ×ˢ univ := fun p hp => ⟨hsrc p hp, mem_univ _⟩
  have hGA : IsClosed (G '' A) :=
    (hA.isCompact.image_of_continuousOn (hGc.mono (hAL.trans hLs))).isClosed
  classical
  let f' : S' × unitInterval → ℂ := fun q => if q.1 ∈ e.target then f₁ (e.symm q.1, q.2) else 1
  have hf'pos : ∀ q : S' × unitInterval, q.1 ∈ e.target → f' q = f₁ (e.symm q.1, q.2) :=
    fun q hq => by simp only [f', if_pos hq]
  have hf'neg : ∀ q : S' × unitInterval, q.1 ∉ e.target → f' q = 1 :=
    fun q hq => by simp only [f', if_neg hq]
  have hf'G : ∀ p : S × unitInterval, p.1 ∈ e.source → f' (G p) = f₁ p := by
    intro p hp
    have h1 : (G p).1 ∈ e.target := e.map_source hp
    have h2 : e.symm (G p).1 = p.1 := e.left_inv hp
    rw [hf'pos _ h1, h2]
  refine ⟨f', ?_, ?_, ?_, fun p hp => (hf'G p (hsrc p hp)).trans (hf₁L p hp)⟩
  · rw [hGA.isOpen_compl.continuousOn_iff]
    intro q hq
    by_cases hqt : q.1 ∈ e.target
    · have hq' : (e.symm q.1, q.2) ∉ A := fun h' =>
        hq ⟨_, h', Prod.ext (e.right_inv hqt) rfl⟩
      have h1 : ContinuousAt (fun q : S' × unitInterval => (e.symm q.1, q.2)) q :=
        ((e.continuousAt_symm hqt).comp continuousAt_fst).prodMk continuousAt_snd
      have h2 : ContinuousAt f₁ (e.symm q.1, q.2) :=
        hf₁.continuousAt (hA.isOpen_compl.mem_nhds hq')
      have h3 : ContinuousAt (fun q : S' × unitInterval => f₁ (e.symm q.1, q.2)) q :=
        ContinuousAt.comp (g := f₁) (f := fun q : S' × unitInterval => (e.symm q.1, q.2)) h2 h1
      refine h3.congr ?_
      filter_upwards [(e.open_target.preimage continuous_fst).mem_nhds hqt] with q' hq'
      exact (hf'pos q' hq').symm
    · have hK : IsClosed (e '' Vᶜ) :=
        (hV.isClosed_compl.isCompact.image_of_continuousOn (e.continuousOn.mono hVs)).isClosed
      have hqK : q.1 ∉ e '' Vᶜ := fun ⟨x, hx, hxq⟩ => hqt (hxq ▸ e.map_source (hVs hx))
      refine (continuousAt_const (y := (1 : ℂ))).congr ?_
      filter_upwards [(hK.isOpen_compl.preimage continuous_fst).mem_nhds hqK] with q' hq'
      by_cases h' : q'.1 ∈ e.target
      · have hxV : e.symm q'.1 ∈ V := by
          by_contra hx
          exact hq' ⟨e.symm q'.1, hx, e.right_inv h'⟩
        exact (hf₁V (e.symm q'.1, q'.2) hxV).symm.trans (hf'pos q' h').symm
      · exact (hf'neg q' h').symm
  · intro q hq
    by_cases hqt : q.1 ∈ e.target
    · rw [hf'pos q hqt]
      exact hf₁0 _ fun h' => hq ⟨_, h', Prod.ext (e.right_inv hqt) rfl⟩
    · rw [hf'neg q hqt]
      exact one_ne_zero
  · intro y
    by_cases hyt : y ∈ e.target
    · exact (hf'pos (y, 0) hyt).trans (hf₁1 _)
    · exact hf'neg (y, 0) hyt

/-- The property is carried along by `g × id`, for a homeomorphism `g` from an open subset of `S`
which contains the projection of `L` onto an open subset of `S'`: this is what a destabilisation
of a link in a thickened surface does to the link.  The set `L` does not meet the lower
boundary. -/
theorem IsOverLinked.image_openPartialHomeomorph [T2Space S] [CompactSpace S] [T2Space S']
    {L : Set (S × unitInterval)} (h : IsOverLinked L) (e : OpenPartialHomeomorph S S')
    (hsrc : ∀ p ∈ L, p.1 ∈ e.source) (hbot : ∀ p ∈ L, p.2 ≠ 0) :
    IsOverLinked ((fun p : S × unitInterval => (e p.1, p.2)) '' L) := by
  obtain ⟨A, f, hAL, hA, hLA, hf, hf0, hf1, hlog⟩ := h
  have hL : IsClosed L := by
    have h1 : L = A ∪ L \ A := (union_sdiff_cancel hAL).symm
    rw [h1]
    exact hA.union hLA
  obtain ⟨f', hf', hf'0, hf'1, hf'L⟩ :=
    exists_map_openPartialHomeomorph hAL hA hL hbot hf hf0 hf1 e hsrc
  set G : S × unitInterval → S' × unitInterval := fun p => (e p.1, p.2) with hG
  have hGc : ContinuousOn G (e.source ×ˢ univ) :=
    (e.continuousOn.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd
  have hLs : L ⊆ e.source ×ˢ univ := fun p hp => ⟨hsrc p hp, mem_univ _⟩
  have hcl : ∀ K : Set (S × unitInterval), IsClosed K → K ⊆ L → IsClosed (G '' K) :=
    fun K hK hKL => (hK.isCompact.image_of_continuousOn (hGc.mono (hKL.trans hLs))).isClosed
  have hGA : ∀ p ∈ L, G p ∈ G '' A → p ∈ A := by
    rintro p hp ⟨a, ha, hap⟩
    have h4 : (G a).1 = (G p).1 := congrArg Prod.fst hap
    have h3 : (G a).2 = (G p).2 := congrArg Prod.snd hap
    have h1 : a.1 = p.1 := e.injOn (hsrc a (hAL ha)) (hsrc p hp) h4
    have h2 : a = p := Prod.ext h1 h3
    exact h2 ▸ ha
  have hd : G '' L \ G '' A = G '' (L \ A) := by
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      exact ⟨p, ⟨hp, fun h' => hq (mem_image_of_mem G h')⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpA⟩, rfl⟩
      exact ⟨mem_image_of_mem G hp, fun h' => hpA (hGA p hp h')⟩
  refine ⟨G '' A, f', image_mono hAL, hcl A hA hAL, ?_, hf', hf'0, hf'1, ?_⟩
  · rw [hd]
    exact hcl _ hLA sdiff_subset
  · rintro ⟨θ, hθ, hθe⟩
    refine hlog ⟨θ ∘ G, hθ.comp (hGc.mono (sdiff_subset.trans hLs)) fun p hp => ?_,
      fun p hp => ?_⟩
    · rw [hd]
      exact mem_image_of_mem G hp
    · have h2 := hθe (G p) (by rw [hd]; exact mem_image_of_mem G hp)
      rw [hf'L p hp.1] at h2
      exact h2

/-- A part `K` whose projection to `S` misses the projection of `A` does not pass over `A`: every
continuous map from the complement of `A` to the punctured plane which is `1` on the lower
boundary has a continuous logarithm on `K`, since `K` can be lowered to the lower boundary without
meeting `A`. -/
theorem exists_log_of_disjoint_fst {A K : Set (S × unitInterval)} {f : S × unitInterval → ℂ}
    (hf : ContinuousOn f Aᶜ) (hf0 : ∀ p ∉ A, f p ≠ 0) (hf1 : ∀ x, f (x, 0) = 1)
    (hK : ∀ p ∈ K, ∀ q ∈ A, p.1 ≠ q.1) :
    ∃ θ : S × unitInterval → ℂ, ContinuousOn θ K ∧ ∀ p ∈ K, f p = Complex.exp (θ p) := by
  let m : unitInterval × K → S × unitInterval := fun q =>
    (q.2.1.1, ⟨q.1 * q.2.1.2, unitInterval.mul_mem q.1.2 q.2.1.2.2⟩)
  have hm : Continuous m :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_snd)))) _)
  have hmA : ∀ q, m q ∉ A := fun q hq => hK q.2.1 q.2.2 (m q) hq rfl
  obtain ⟨Θ, hΘ, hΘe, -, -⟩ := exists_log_of_homotopy (H := fun q => f (m q))
    (hf.comp_continuous hm hmA) (fun q => hf0 _ (hmA q)) (θ₀ := fun _ => 0) continuous_const
    (fun x => by
      have h1 : m (0, x) = (x.1.1, 0) := Prod.ext rfl (Subtype.ext (by simp [m]))
      simp only [h1, hf1, Complex.exp_zero])
  classical
  let θ : S × unitInterval → ℂ := fun p => if h : p ∈ K then Θ (1, ⟨p, h⟩) else 0
  have hθ : ∀ (p : S × unitInterval) (hp : p ∈ K), θ p = Θ (1, ⟨p, hp⟩) :=
    fun p hp => by simp only [θ, dif_pos hp]
  refine ⟨θ, ?_, fun p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : K.domRestrict θ = fun p : K => Θ (1, p) := by
      funext p
      exact hθ p.1 p.2
    rw [h1]
    exact hΘ.comp (Continuous.prodMk_right 1)
  · have h1 : m (1, ⟨p, hp⟩) = p := Prod.ext rfl (Subtype.ext (by simp [m]))
    have h2 := hΘe (1, ⟨p, hp⟩)
    simp only [h1] at h2
    rw [hθ p hp]
    exact h2

/-- A closed curve in the punctured plane which winds once around the origin has no continuous
logarithm.  Here `φ` is a continuous function with `φ (2π) = φ 0`; if the points
`exp (φ t) · e^{-it}` all lie in the left half plane, then `exp ∘ φ` follows `t ↦ -e^{it}` once
around the origin, which is absurd. -/
theorem not_continuous_log_of_re_neg {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hper : φ (2 * Real.pi) = φ 0)
    (hneg : ∀ t : ℝ, (Complex.exp (φ t) * Complex.exp (-(t * Complex.I))).re < 0) : False := by
  have hπ := Real.pi_pos
  set u : ℝ → ℝ := fun t => (φ t).im - t with hu
  have huc : Continuous u := (Complex.continuous_im.comp hφ).sub continuous_id
  have hcos : ∀ t, Real.cos (u t) < 0 := by
    intro t
    have h1 := hneg t
    rw [← Complex.exp_add, Complex.exp_re] at h1
    have h2 : (φ t + -(↑t * Complex.I)).im = u t := by
      simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, hu]
      ring
    rw [h2] at h1
    by_contra h3
    exact absurd h1 (not_lt.2 (mul_nonneg (Real.exp_pos _).le (not_lt.1 h3)))
  have hu2 : u (2 * Real.pi) = u 0 - 2 * Real.pi := by simp [hu, hper]
  set k : ℤ := ⌈(u 0 - 2 * Real.pi) / (2 * Real.pi)⌉ with hk
  have hk1 : u 0 - 2 * Real.pi ≤ k * (2 * Real.pi) := by
    have h1 := Int.le_ceil ((u 0 - 2 * Real.pi) / (2 * Real.pi))
    rw [div_le_iff₀ (by positivity)] at h1
    exact h1
  have hk2 : (k : ℝ) * (2 * Real.pi) ≤ u 0 := by
    have h1 := Int.ceil_lt_add_one ((u 0 - 2 * Real.pi) / (2 * Real.pi))
    have h2 : (k : ℝ) * (2 * Real.pi) <
        ((u 0 - 2 * Real.pi) / (2 * Real.pi) + 1) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    have h3 : ((u 0 - 2 * Real.pi) / (2 * Real.pi) + 1) * (2 * Real.pi) = u 0 := by
      field_simp
      ring
    linarith
  have hmem : (k : ℝ) * (2 * Real.pi) ∈ Icc (u (2 * Real.pi)) (u 0) := by
    rw [hu2]
    exact ⟨hk1, hk2⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    huc.continuousOn hmem
  have h1 := hcos t
  rw [ht, Real.cos_int_mul_two_pi] at h1
  exact absurd h1 (by norm_num)

end Virtual
