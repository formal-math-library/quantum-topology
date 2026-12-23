/-
Isotopic tangles are isotopic relative to the boundary once their ends are at the standard places.
-/
import Canon.Lemmas.RefinedNotions.BalancedTangle.Places

/-!
# Tangles with their ends at standard places

Every tangle is moved to one whose ends are at the standard places. The result is unique up to
isotopy relative to the boundary, and isotopic tangles have isotopic results.

## Main definitions and results

* `RefinedNotions.BalancedTangle.IsStandardised`: a tangle with the ends brought to standard places.
* `RefinedNotions.BalancedTangle.joinedRel_of_isotopic`: isotopic tangles, with their ends at the
  standard places, are joined by an ambient isotopy relative to the boundary.
-/

open Set Metric Knot FurtherTheory.TangleClosure
open scoped ContDiff

noncomputable section

namespace RefinedNotions.BalancedTangle

variable {n c : ℕ}

/-- The ends are the points of the tangle in the end discs. -/
theorem range_endPoint (T : BalancedTangle n c) : range (endPoint T) = T.carrier ∩ endDiscs :=
  Subset.antisymm (range_subset_iff.2 fun k =>
    ⟨(mem_carrier_iff_endPoint T (endPoint_mem T k).2).2 ⟨k, rfl⟩, endPoint_mem T k⟩)
    fun _ h => (mem_carrier_iff_endPoint T h.2.2).1 h.1

section Congr

variable {e e' : Fin n × Bool → ℂ × ℝ} {θ δ : ℝ}

/-- Families of different points with the same values differ by a permutation. -/
theorem exists_perm (he : Function.Injective e) (he' : Function.Injective e')
    (h : range e = range e') : ∃ π : Equiv.Perm (Fin n × Bool), ∀ k, e (π k) = e' k :=
  ⟨(Equiv.ofInjective e' he').trans ((Equiv.setCongr h.symm).trans (Equiv.ofInjective e he).symm),
    fun k => by simp [Equiv.apply_ofInjective_symm]⟩

/-- The map depends only on the set of ends. -/
theorem slide_congr {π : Equiv.Perm (Fin n × Bool)} (h : ∀ k, e (π k) = e' k) (s : ℝ) :
    slide e θ δ s = slide e' θ δ s := by
  have hr : ∀ t x, rank e θ δ t x = rank e' θ δ t x := fun t x => by
    rw [rank, rank, ← Equiv.sum_comp π]
    simp only [h]
  funext p
  simp only [slide, slideRe, hr]

/-- Whether the parameters fit depends only on the set of ends. -/
theorem Fits.congr {π : Equiv.Perm (Fin n × Bool)} (h : ∀ k, e (π k) = e' k) (hf : Fits e θ δ) :
    Fits e' θ δ := fun k l h2 hp => by
  rw [← h k, ← h l] at h2 hp ⊢
  exact hf _ _ h2 hp

end Congr

/-- The tangle `R` is `T` with its ends brought to the standard places. -/
def IsStandardised (T R : BalancedTangle n c) : Prop :=
  ∃ θ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, Fits (endPoint T) θ δ ∧
    R.carrier = lift (slide (endPoint T) θ δ 1) '' T.carrier

/-- Whether a tangle is `T` with its ends brought to the standard places depends only on the points
of `T`. -/
theorem IsStandardised.congr {T T' R : BalancedTangle n c} (h : T.carrier = T'.carrier)
    (hR : IsStandardised T R) : IsStandardised T' R := by
  obtain ⟨θ, hθ, δ, hδ, hf, e⟩ := hR
  obtain ⟨π, hπ⟩ := exists_perm (endPoint_injective T) (endPoint_injective T')
    (by rw [range_endPoint, range_endPoint, h])
  exact ⟨θ, hθ, δ, hδ, hf.congr hπ, by rw [e, slide_congr hπ, h]⟩

/-- The ends of a tangle can be brought to the standard places. -/
theorem exists_isStandardised (T : BalancedTangle n c) : ∃ R, IsStandardised T R := by
  obtain ⟨θ, hθ, δ, hδ, hf⟩ := exists_fits (F := fun _ => T)
    (fun i => (T.arc_contDiff i).comp contDiff_snd) fun _ _ _ _ _ _ _ _ _ h => h
  have hf' := hf 0 ⟨le_rfl, zero_le_one⟩
  exact ⟨push T (moves_slide rfl hθ hδ ⟨zero_le_one, le_rfl⟩ hf'), θ, hθ, δ, hδ, hf',
    carrier_push _ _⟩

/-- A smooth path in the interval from `0` to `1`. -/
theorem exists_transition : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ u, σ u ∈ Icc (0 : ℝ) 1) ∧ σ 0 = 0 ∧
    σ 1 = 1 :=
  ⟨Real.smoothTransition, Real.smoothTransition.contDiff,
    fun u => ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩,
    Real.smoothTransition.zero, Real.smoothTransition.one⟩

/-- **Two ways to bring the ends to the standard places** are joined relative to the boundary. -/
theorem joinedRel_of_isStandardised {T R R' : BalancedTangle n c} (h : IsStandardised T R)
    (h' : IsStandardised T R') : JoinedRel R R' := by
  obtain ⟨θ, hθ, δ, hδ, hf, hR⟩ := h
  obtain ⟨θ', hθ', δ', hδ', hf', hR'⟩ := h'
  obtain ⟨σ, hσs, hσ, h0, h1⟩ := exists_transition
  have hmix : ∀ a b : ℝ, ContDiff ℝ ∞ fun u => (1 - σ u) * a + σ u * b := fun a b =>
    ((contDiff_const.sub hσs).mul contDiff_const).add (hσs.mul contDiff_const)
  have hθu : ∀ u, (1 - σ u) * θ + σ u * θ' ∈ Icc (0 : ℝ) 1 := fun u =>
    convex_Icc (0 : ℝ) 1 hθ hθ' (sub_nonneg.2 (hσ u).2) (hσ u).1 (by ring)
  have hδu : ∀ u, 0 < (1 - σ u) * δ + σ u * δ' := fun u =>
    convex_Ioi (0 : ℝ) hδ hδ' (sub_nonneg.2 (hσ u).2) (hσ u).1 (by ring)
  have hfu : ∀ u, Fits (endPoint T) ((1 - σ u) * θ + σ u * θ') ((1 - σ u) * δ + σ u * δ') :=
    fun u k l h2 hp => by
      have h1 := mul_le_mul_of_nonneg_left (hf k l h2 hp) (sub_nonneg.2 (hσ u).2)
      have h3 := mul_le_mul_of_nonneg_left (hf' k l h2 hp) (hσ u).1
      simp only [tilt] at h1 h3 ⊢
      nlinarith
  have hm := fun u => moves_slide (T := T) rfl (hθu u) (hδu u) ⟨zero_le_one, le_rfl⟩ (hfu u)
  have hsm : ∀ a : ℝ → ℂ × ℝ, ContDiff ℝ ∞ a → ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      lift (slide (endPoint T) ((1 - σ q.1) * θ + σ q.1 * θ')
        ((1 - σ q.1) * δ + σ q.1 * δ') 1) (a q.2) := fun a ha =>
    (contDiff_slide (e := fun k _ => endPoint T k) (fun _ => contDiff_const)
      ((hmix θ θ').comp contDiff_fst) ((hmix δ δ').comp contDiff_fst) (fun q => (hδu q.1).ne')
      contDiff_const (ha.comp contDiff_snd)).prodMk (contDiff_snd.comp (ha.comp contDiff_snd))
  have key := joinedRel_of_family (fun u => push T (hm u)) (fun i => hsm _ (T.arc_contDiff i))
    (fun j => hsm _ (T.circle_contDiff j)) fun u v i t ht => by
      obtain ⟨b, rfl⟩ : ∃ b : Bool, (bif b then 1 else 0 : ℝ) = t := by
        rcases ht with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      refine Prod.ext ?_ rfl
      exact (slide_end (fun k => (endPoint_mem T k).2) (hδu u) (hfu u) 1 (i, b)).trans
        (slide_end (fun k => (endPoint_mem T k).2) (hδu v) (hfu v) 1 (i, b)).symm
  refine (joinedRel_of_carrier_eq ?_).trans (key.trans (joinedRel_of_carrier_eq ?_))
  · rw [hR, carrier_push]
    simp [h0]
  · rw [hR', carrier_push]
    simp [h1]

/-- **A deformation in which the ends keep their order**, with the ends brought to the standard
places, is an isotopy relative to the boundary. -/
theorem exists_joinedRel_of_keepsEndOrder {F : ℝ → BalancedTangle n c}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2)
    (hF' : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2)
    (hk : BalancedTangle.KeepsEndOrder F) :
    ∃ R R', IsStandardised (F 0) R ∧ IsStandardised (F 1) R' ∧ JoinedRel R R' := by
  obtain ⟨θ, hθ, δ, hδ, hf⟩ := exists_fits hF hk
  obtain ⟨σ, hσs, hσ, h0, h1⟩ := exists_transition
  have hm := fun u => moves_slide (T := F (σ u)) rfl hθ hδ ⟨zero_le_one, le_rfl⟩ (hf _ (hσ u))
  have hσ1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (σ q.1, q.2) :=
    (hσs.comp contDiff_fst).prodMk contDiff_snd
  have hsm : ∀ a : ℝ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ a → ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      lift (slide (endPoint (F (σ q.1))) θ δ 1) (a (σ q.1, q.2)) := fun a ha => by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => a (σ q.1, q.2) := ha.comp hσ1
    exact (contDiff_slide (e := fun k (q : ℝ × ℝ) => endPoint (F (σ q.1)) k) (θ := fun _ => θ)
      (δ := fun _ => δ) (s := fun _ => 1) (fun k => (contDiff_endPoint hF k).comp
        (hσs.comp contDiff_fst)) contDiff_const contDiff_const (fun _ => hδ.ne') contDiff_const
      h1).prodMk (contDiff_snd.comp h1)
  have key := joinedRel_of_family (fun u => push (F (σ u)) (hm u))
    (fun i => hsm (fun p => (F p.1).arc i p.2) (hF i))
    (fun j => hsm (fun p => (F p.1).circle j p.2) (hF' j)) fun u v i t ht => by
      obtain ⟨b, rfl⟩ : ∃ b : Bool, (bif b then 1 else 0 : ℝ) = t := by
        rcases ht with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      refine Prod.ext ((slide_end (fun k => (endPoint_mem _ k).2) hδ (hf _ (hσ u)) 1 (i, b)).trans
        (Eq.trans ?_ (slide_end (fun k => (endPoint_mem _ k).2) hδ (hf _ (hσ v)) 1 (i, b)).symm))
        (height_endPoint_eq hF (σ u) (σ v) (i, b))
      rw [place_eq hF hk (σ u) (σ v)]
      simp
  refine ⟨_, _, ?_, ?_, key⟩
  · exact IsStandardised.congr (by rw [h0]) ⟨θ, hθ, δ, hδ, hf _ (hσ 0), carrier_push _ _⟩
  · exact IsStandardised.congr (by rw [h1]) ⟨θ, hθ, δ, hδ, hf _ (hσ 1), carrier_push _ _⟩

/-- **Isotopic tangles with their ends at the standard places** are joined by an ambient isotopy
relative to the boundary. -/
theorem joinedRel_of_isotopic {T T' : BalancedTangle n c} (h : T.Isotopic T') :
    ∀ R R', IsStandardised T R → IsStandardised T' R' → JoinedRel R R' := by
  induction h with
  | rel T T' h =>
    obtain ⟨F, hF, hF', h0, h1, hk⟩ := h
    obtain ⟨R₀, R₁, hR₀, hR₁, key⟩ := exists_joinedRel_of_keepsEndOrder hF hF' hk
    exact fun R R' hR hR' => (joinedRel_of_isStandardised hR (hR₀.congr h0)).trans
      (key.trans (joinedRel_of_isStandardised (hR₁.congr h1) hR'))
  | refl T => exact fun R R' => joinedRel_of_isStandardised
  | symm _ _ _ ih => exact fun R R' hR hR' => (ih R' R hR' hR).symm
  | trans T T' T'' _ _ ih ih' =>
    intro R R' hR hR'
    obtain ⟨S, hS⟩ := exists_isStandardised T'
    exact (ih R S hR hS).trans (ih' S R' hS hR')

end RefinedNotions.BalancedTangle
