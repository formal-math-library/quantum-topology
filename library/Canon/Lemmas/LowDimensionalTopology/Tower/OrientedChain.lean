/-
The oriented chain of a complex in space.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TriangleSides
import Canon.Lemmas.SingularHomology.SimplexChain
import Canon.Lemmas.SingularHomology.SmallChainMap
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Well

/-!
# The oriented chain of a complex in space

The tetrahedra of a complex with union `P`, ordered and with the signs of their volumes, form a
singular chain of `P`.  At a triangle off the frontier the two tetrahedra cancel, so the boundary
lies in the frontier.

## Main definitions

* `LowDimensionalTopology.Tower.affineSimplex`: the affine simplex on some points.

## Main results

* `LowDimensionalTopology.Tower.exists_oriented_chain`: the chain.
-/

open Finsupp Set SingularSubdivision

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k : ℕ} {P : Set (EuclideanSpace ℝ (Fin 3))}

/-- The affine simplex on some points of space. -/
def affineSimplex (u : Fin (k + 1) → EuclideanSpace ℝ (Fin 3)) :
    C(Splx k, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun t => ∑ i, t i • u i, continuous_finsetSum _ fun i _ =>
    (Continuous.comp (g := fun t : Fin (k + 1) → ℝ => t i) (continuous_apply i)
      continuous_subtype_val).smul continuous_const⟩

/-- The affine simplex is in the hull of its points. -/
theorem affineSimplex_mem_hull (u : Fin (k + 1) → EuclideanSpace ℝ (Fin 3)) (t : Splx k) :
    affineSimplex u t ∈ convexHull ℝ (range u) :=
  mem_convexHull_of_exists_fintype (fun i => t i) u (fun i => stdSimplex.zero_le t i)
    (stdSimplex.sum_eq_one t) (fun i => mem_range_self i) rfl

/-- The affine simplex on some points whose hull lies in `P`, as a simplex of `P`. -/
def affineSimplexIn (u : Fin (k + 1) → EuclideanSpace ℝ (Fin 3))
    (h : convexHull ℝ (range u) ⊆ P) : C(Splx k, P) :=
  ⟨fun t => ⟨affineSimplex u t, h (affineSimplex_mem_hull u t)⟩,
    (affineSimplex u).continuous.subtype_mk _⟩

/-- The values of the simplex in `P`. -/
theorem affineSimplexIn_apply (u : Fin (k + 1) → EuclideanSpace ℝ (Fin 3))
    (h : convexHull ℝ (range u) ⊆ P) (t : Splx k) :
    (affineSimplexIn u h t : EuclideanSpace ℝ (Fin 3)) = ∑ i, t i • u i :=
  rfl

/-- The corners of the simplex in `P`. -/
theorem affineSimplexIn_vertex (u : Fin (k + 1) → EuclideanSpace ℝ (Fin 3))
    (h : convexHull ℝ (range u) ⊆ P) (i : Fin (k + 1)) :
    (affineSimplexIn u h (stdSimplex.vertex i) : EuclideanSpace ℝ (Fin 3)) = u i := by
  classical
  rw [affineSimplexIn_apply, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The corners determine the simplex. -/
theorem affineSimplexIn_injective {u u' : Fin (k + 1) → EuclideanSpace ℝ (Fin 3)}
    {h : convexHull ℝ (range u) ⊆ P} {h' : convexHull ℝ (range u') ⊆ P}
    (he : affineSimplexIn u h = affineSimplexIn u' h') : u = u' := by
  funext i
  rw [← affineSimplexIn_vertex u h i, he, affineSimplexIn_vertex]

/-- The hull of a face is in that of the simplex. -/
theorem hull_succAbove_subset {u : Fin (k + 2) → EuclideanSpace ℝ (Fin 3)}
    (h : convexHull ℝ (range u) ⊆ P) (i : Fin (k + 2)) :
    convexHull ℝ (range (u ∘ i.succAbove)) ⊆ P :=
  (convexHull_mono (range_comp_subset_range _ u)).trans h

/-- The faces are the simplices of the faces. -/
theorem affineSimplexIn_comp_face {u : Fin (k + 2) → EuclideanSpace ℝ (Fin 3)}
    (h : convexHull ℝ (range u) ⊆ P) (i : Fin (k + 2)) :
    (affineSimplexIn u h).comp (face k i) =
      affineSimplexIn (u ∘ i.succAbove) (hull_succAbove_subset h i) := by
  refine ContinuousMap.ext fun t => Subtype.ext ?_
  rw [ContinuousMap.comp_apply, affineSimplexIn_apply, affineSimplexIn_apply,
    Fin.sum_univ_succAbove _ i]
  have h0 : (face k i t) i = 0 := AlgebraicTopology.stdFace_apply_self i t
  have h1 : ∀ j, (face k i t) (i.succAbove j) = t j :=
    AlgebraicTopology.stdFace_apply_succAbove i t
  simp [h0, h1, Function.comp]

variable {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}

/-- Three of four ordered corners of a tetrahedron, in the one increasing order. -/
theorem comp_succAbove_eq [LinearOrder (EuclideanSpace ℝ (Fin 3))]
    {u : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hu : StrictMono u)
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : StrictMono v) {i : Fin 4}
    (h : range v = insert (v i) (range u)) (hi : v i ∉ range u) : v ∘ i.succAbove = u := by
  refine hv.comp i.strictMono_succAbove |>.range_inj hu |>.1 ?_
  ext z
  refine ⟨fun ⟨j, hj⟩ => ?_, fun hz => ?_⟩
  · obtain h' | h' := (h ▸ mem_range_self (i.succAbove j) : v (i.succAbove j) ∈ _)
    · exact absurd (hv.injective h') (Fin.succAbove_ne i j)
    · exact hj ▸ h'
  · obtain ⟨l, rfl⟩ : z ∈ range v := h ▸ mem_insert_of_mem _ hz
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := l) (y := i) fun e => hi (e ▸ hz)
    exact ⟨j, rfl⟩

/-- Distinct points of an independent set are independent. -/
theorem affineIndependent_of_mem {n : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 3))}
    (hA : AffineIndependent ℝ ((↑) : A → EuclideanSpace ℝ (Fin 3)))
    (w : Fin n → EuclideanSpace ℝ (Fin 3)) (hw : Function.Injective w) (hmem : ∀ i, w i ∈ A) :
    AffineIndependent ℝ w := by
  let f : Fin n ↪ A := ⟨fun i => ⟨w i, hmem i⟩, fun i j h => hw (congrArg Subtype.val h)⟩
  have h := hA.comp_embedding f
  exact h

/-- The sign of the volume of a tetrahedron. -/
def volumeSign (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℤ :=
  if 0 < sideValue (v ∘ Fin.castSucc) (v 3) then 1 else -1

/-- The sign induced on a face is opposite to the side of the corner. -/
theorem volumeSign_mul_pow (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i : Fin 4)
    (h : sideValue (v ∘ i.succAbove) (v i) ≠ 0) :
    volumeSign v * (-1) ^ (i : ℕ) =
      if 0 < sideValue (v ∘ i.succAbove) (v i) then -1 else 1 := by
  rw [sideValue_succAbove] at h ⊢
  have h0 : sideValue (v ∘ Fin.castSucc) (v 3) ≠ 0 := right_ne_zero_of_mul h
  unfold volumeSign
  have hcast : ((-1 : ℝ) ^ (i : ℕ)) = (((-1 : ℤ) ^ (i : ℕ) : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast]
  rcases neg_one_pow_eq_or ℤ (i : ℕ) with e | e <;> rw [e] <;>
    rcases h0.lt_or_gt with hneg | hpos
  · simp [hneg, hneg.not_gt]
  · simp [hpos, hpos.not_gt]
  · simp [hneg.not_gt]
  · simp [hpos]

/-- A triangle of a complex that is not in the frontier has its centre inside. -/
theorem centre_mem_interior
    (hint : ∀ s ∈ T, ∀ r ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (r : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ ((s : Set _) ∩ r))
    (hfr : ∀ x ∈ frontier P, ∃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      frontier P ∧ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    {u : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hu : AffineIndependent ℝ u)
    (hP : convexHull ℝ (range u) ⊆ P) {U : Finset (EuclideanSpace ℝ (Fin 3))} (hUT : U ∈ T)
    (hU : (U : Set _) = range u) (hnf : ¬convexHull ℝ (range u) ⊆ frontier P) :
    (3 : ℝ)⁻¹ • (u 0 + u 1 + u 2) ∈ interior P := by
  by_contra hyi
  obtain ⟨r, hr, hrf, hyr⟩ := hfr _ ⟨subset_closure (hP (centre_mem_hull u)), hyi⟩
  refine hnf ((convexHull_mono ?_).trans hrf)
  exact (range_subset_of_centre_mem hu (A := (r : Set _) ∩ U) (hU ▸ inter_subset_right)
    (hint r hr U hUT ⟨hyr, hU ▸ centre_mem_hull u⟩)).trans inter_subset_left

open scoped Classical in
/-- **The cancelling cofaces.**  An increasing inner triangle is a face of exactly two increasing
tetrahedra, with opposite induced signs. -/
theorem exists_cancelling_cofaces [LinearOrder (EuclideanSpace ℝ (Fin 3))]
    (hT : ∀ s ∈ T, s.card ≤ 4 ∧ AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)))
    (hint : ∀ s ∈ T, ∀ r ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (r : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ ((s : Set _) ∩ r))
    (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    {u : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hmono : StrictMono u) (hu : AffineIndependent ℝ u)
    (hUT : Finset.univ.image u ∈ T) (hy : (3 : ℝ)⁻¹ • (u 0 + u 1 + u 2) ∈ interior P) :
    ∃ (vp vq : Fin 4 → EuclideanSpace ℝ (Fin 3)) (ip iq : Fin 4),
      StrictMono vp ∧ Finset.univ.image vp ∈ T ∧ vp ∘ ip.succAbove = u ∧
        volumeSign vp * (-1) ^ (ip : ℕ) = -1 ∧
      StrictMono vq ∧ Finset.univ.image vq ∈ T ∧ vq ∘ iq.succAbove = u ∧
        volumeSign vq * (-1) ^ (iq : ℕ) = 1 ∧
      ∀ v i, StrictMono v → Finset.univ.image v ∈ T → v ∘ Fin.succAbove i = u →
        (v, i) = (vp, ip) ∨ (v, i) = (vq, iq) := by
  set U := Finset.univ.image u with hUdef
  have hU : (U : Set _) = range u := by simp [hUdef]
  obtain ⟨p, q, hp, hq, hpT, hqT, hsp, hsq, huniq⟩ := exists_two_sides hT hint hP hu hU hUT hy
  have hcard : ∀ w, w ∉ U → (insert w U).card = 4 := fun w hw => by
    rw [Finset.card_insert_of_notMem hw, hUdef, Finset.card_image_of_injective _ hu.injective]
    simp
  have hrange : ∀ w (hw : w ∉ U), range ((insert w U).orderEmbOfFin (hcard w hw)) =
      insert w (range u) := fun w hw => by
    rw [Finset.range_orderEmbOfFin, Finset.coe_insert, hU]
  have himage : ∀ w (hw : w ∉ U),
      Finset.univ.image ((insert w U).orderEmbOfFin (hcard w hw)) = insert w U := fun w hw =>
    Finset.coe_injective (by
      rw [Finset.coe_image, Finset.coe_univ, image_univ, Finset.range_orderEmbOfFin])
  have hplace : ∀ w (hw : w ∉ U), ∃ i, (insert w U).orderEmbOfFin (hcard w hw) i = w ∧
      ⇑((insert w U).orderEmbOfFin (hcard w hw)) ∘ i.succAbove = u := fun w hw => by
    obtain ⟨i, hi⟩ : w ∈ range ((insert w U).orderEmbOfFin (hcard w hw)) :=
      hrange w hw ▸ mem_insert w _
    refine ⟨i, hi, comp_succAbove_eq hmono (Finset.orderEmbOfFin _ _).strictMono ?_ ?_⟩
    · rw [hrange w hw, hi]
    · rw [hi, ← hU]
      exact hw
  obtain ⟨ip, hvp, hup⟩ := hplace p hp
  obtain ⟨iq, hvq, huq⟩ := hplace q hq
  refine ⟨_, _, ip, iq, (Finset.orderEmbOfFin _ _).strictMono, (himage p hp).symm ▸ hpT, hup, ?_,
    (Finset.orderEmbOfFin _ _).strictMono, (himage q hq).symm ▸ hqT, huq, ?_,
    fun v i hv hvT hvu => ?_⟩
  · rw [volumeSign_mul_pow _ _ (by rw [hup, hvp]; exact hsp.ne'), hup, hvp, if_pos hsp]
  · rw [volumeSign_mul_pow _ _ (by rw [huq, hvq]; exact hsq.ne), huq, hvq, if_neg hsq.not_gt]
  have hwU : v i ∉ U := fun h => by
    obtain ⟨j, hj⟩ : v i ∈ range u := hU ▸ Finset.mem_coe.2 h
    rw [← hvu] at hj
    exact Fin.succAbove_ne i j (hv.injective hj)
  have hs : Finset.univ.image v = insert (v i) U := by
    rw [← Finset.insert_erase (Finset.mem_image_of_mem v (Finset.mem_univ i))]
    congr 1
    ext z
    simp only [Finset.mem_erase, hUdef, Finset.mem_image, Finset.mem_univ, true_and, ← hvu]
    refine ⟨fun ⟨hz, l, hl⟩ => ?_, fun ⟨j, hj⟩ => ⟨fun e => ?_, _, hj⟩⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := l) (y := i) fun e => hz (e ▸ hl.symm)
      exact ⟨j, hl⟩
    · exact Fin.succAbove_ne i j (hv.injective (hj.trans e))
  have hveq : ∀ w (hw : w ∉ U), v i = w → v = (insert w U).orderEmbOfFin (hcard w hw) := by
    intro w hw e
    refine Finset.orderEmbOfFin_unique _ (fun l => ?_) hv
    rw [← e, ← hs]
    exact Finset.mem_image_of_mem v (Finset.mem_univ l)
  rcases huniq _ hwU (hs ▸ hvT) with hw | hw
  · have e := hveq p hp hw
    refine Or.inl (Prod.ext e (((insert p U).orderEmbOfFin (hcard p hp)).injective ?_))
    exact (e ▸ hw : _ = p).trans hvp.symm
  · have e := hveq q hq hw
    refine Or.inr (Prod.ext e (((insert q U).orderEmbOfFin (hcard q hq)).injective ?_))
    exact (e ▸ hw : _ = q).trans hvq.symm

/-- The range of a tetrahedron of a complex determines its corners. -/
theorem range_subset_of_range_eq
    (hint : ∀ s ∈ T, ∀ r ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (r : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ ((s : Set _) ∩ r))
    {v w : Fin (k + 1) → EuclideanSpace ℝ (Fin 3)} (hv : AffineIndependent ℝ v)
    {a b : Finset (EuclideanSpace ℝ (Fin 3))} (ha : a ∈ T) (hb : b ∈ T)
    (hav : (a : Set _) = range v) (hbw : (b : Set _) = range w)
    {h : convexHull ℝ (range v) ⊆ P} {h' : convexHull ℝ (range w) ⊆ P}
    (hr : range (affineSimplexIn v h) = range (affineSimplexIn w h')) : range v ⊆ range w := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨t, ht⟩ : affineSimplexIn v h (stdSimplex.vertex i) ∈ range (affineSimplexIn w h') :=
    hr ▸ mem_range_self _
  have hmem : v i ∈ convexHull ℝ ((a : Set _) ∩ b) := hint _ ha _ hb
    ⟨subset_convexHull ℝ _ (hav ▸ mem_range_self i), by
      rw [hbw, ← affineSimplexIn_vertex v h i, ← ht]
      exact affineSimplex_mem_hull w t⟩
  by_contra hzb
  refine hv.notMem_affineSpan_sdiff i univ ?_
  refine affineSpan_mono ℝ ?_ (convexHull_subset_affineSpan _ hmem)
  rintro _ ⟨hza, hzb'⟩
  rw [hav] at hza
  obtain ⟨j, rfl⟩ := hza
  exact ⟨j, ⟨mem_univ _, fun e => hzb (by rw [← mem_singleton_iff.1 e]; exact hbw ▸ hzb')⟩, rfl⟩

/-- The boundary of a signed sum of simplices, simplex by simplex. -/
theorem sbdry_sum_single {X ι : Type*} [TopologicalSpace X] [Fintype ι] (σ : ι → C(Splx 3, X))
    (ε : ι → ℤ) :
    sbdry X 2 (∑ s, single (σ s) (ε s)) =
      ∑ x : ι × Fin 4, single ((σ x.1).comp (face 2 x.2)) (ε x.1 * (-1) ^ (x.2 : ℕ)) := by
  rw [Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← smul_single_one, map_zsmul, sbdry_single, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, smul_single_one]

open scoped Classical in
/-- **The boundary is in the frontier.** -/
theorem exists_of_mem_support_sbdry [LinearOrder (EuclideanSpace ℝ (Fin 3))] {ι : Type*}
    [Fintype ι]
    (hT : ∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧
      AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
      ∀ r ⊆ s, r.Nonempty → r ∈ T)
    (hint : ∀ s ∈ T, ∀ r ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (r : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ ((s : Set _) ∩ r))
    (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hfr : ∀ x ∈ frontier P, ∃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      frontier P ∧ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    {v : ι → Fin 4 → EuclideanSpace ℝ (Fin 3)} (hinj : Function.Injective v)
    (hvP : ∀ s, convexHull ℝ (range (v s)) ⊆ P) (hmono : ∀ s, StrictMono (v s))
    (hvT : ∀ s, Finset.univ.image (v s) ∈ T)
    (hex : ∀ w : Fin 4 → EuclideanSpace ℝ (Fin 3), StrictMono w → Finset.univ.image w ∈ T →
      ∃ s, v s = w)
    {τ : C(Splx 2, P)}
    (hτ : τ ∈ (sbdry P 2
      (∑ s, single (affineSimplexIn (v s) (hvP s)) (volumeSign (v s)))).support) :
    ∃ (u : Fin 3 → EuclideanSpace ℝ (Fin 3)) (h : convexHull ℝ (range u) ⊆ P),
      Finset.univ.image u ∈ T ∧ convexHull ℝ (range u) ⊆ frontier P ∧
        τ = affineSimplexIn u h := by
  rw [sbdry_sum_single] at hτ
  obtain ⟨⟨s₀, i₀⟩, -, h₀⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
  have hτeq := Finset.mem_singleton.1 (Finsupp.support_single_subset h₀)
  set u := v s₀ ∘ i₀.succAbove with hudef
  have hU : ((Finset.univ.image u : Finset _) : Set _) = range u := by simp
  have hUT : Finset.univ.image u ∈ T := (hT _ (hvT s₀)).2.2.2 _
    (fun z hz => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (Finset.univ_nonempty.image u)
  have hvind : AffineIndependent ℝ (v s₀) :=
    affineIndependent_of_mem (hT _ (hvT s₀)).2.2.1 _ (hmono s₀).injective
      fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have huind : AffineIndependent ℝ u :=
    hvind.comp_embedding ⟨_, i₀.succAbove_right_injective⟩
  refine ⟨u, hull_succAbove_subset (hvP s₀) i₀, hUT, ?_,
    hτeq.trans (affineSimplexIn_comp_face (hvP s₀) i₀)⟩
  by_contra hnf
  obtain ⟨vp, vq, ip, iq, hvp, hpT, hup, hsp, hvq, hqT, huq, hsq, hall⟩ :=
    exists_cancelling_cofaces (fun s hs => ⟨(hT s hs).2.1, (hT s hs).2.2.1⟩) hint hP
      ((hmono s₀).comp i₀.strictMono_succAbove) huind hUT
      (centre_mem_interior hint hfr huind (hull_succAbove_subset (hvP s₀) i₀) hUT hU hnf)
  obtain ⟨sp, rfl⟩ := hex vp hvp hpT
  obtain ⟨sq, rfl⟩ := hex vq hvq hqT
  have hne : (sp, ip) ≠ (sq, iq) := fun h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [hsp] at hsq
    norm_num at hsq
  have hface : ∀ (s : ι) (i : Fin 4),
      (affineSimplexIn (v s) (hvP s)).comp (face 2 i) = τ ↔ v s ∘ i.succAbove = u := fun s i => by
    rw [hτeq, affineSimplexIn_comp_face, affineSimplexIn_comp_face]
    exact ⟨affineSimplexIn_injective, fun e => by congr⟩
  refine Finsupp.mem_support_iff.1 hτ ?_
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_add (sp, ip) (sq, iq) hne
    (fun x _ hx => Finsupp.single_eq_of_ne fun h => ?_) (by simp) (by simp),
    (hface sp ip).2 hup, (hface sq iq).2 huq, Finsupp.single_eq_same, Finsupp.single_eq_same,
    hsp, hsq]
  · rfl
  · rcases hall _ x.2 (hmono x.1) (hvT x.1) ((hface x.1 x.2).1 h.symm) with e | e <;>
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exacts [hx.1 (Prod.ext (hinj e₁) e₂), hx.2 (Prod.ext (hinj e₁) e₂)]

open scoped Classical in
/-- **The oriented chain.**  The signed ordered tetrahedra of a complex are a chain whose boundary
lies in the frontier of the union; each tetrahedron occurs once. -/
theorem exists_oriented_chain
    (hT : ∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧
      AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
      ∀ r ⊆ s, r.Nonempty → r ∈ T)
    (hint : ∀ s ∈ T, ∀ r ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (r : Set (EuclideanSpace ℝ (Fin 3))) ⊆ convexHull ℝ ((s : Set _) ∩ r))
    (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (hfr : ∀ x ∈ frontier P, ∃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      frontier P ∧ x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ c : SChain P 3,
      (∀ σ ∈ c.support, ∃ (v : Fin 4 → EuclideanSpace ℝ (Fin 3))
          (h : convexHull ℝ (range v) ⊆ P),
        AffineIndependent ℝ v ∧ Finset.univ.image v ∈ T ∧ σ = affineSimplexIn v h) ∧
      (∀ τ ∈ (sbdry P 2 c).support, ∃ (u : Fin 3 → EuclideanSpace ℝ (Fin 3))
          (h : convexHull ℝ (range u) ⊆ P),
        Finset.univ.image u ∈ T ∧ convexHull ℝ (range u) ⊆ frontier P ∧
          τ = affineSimplexIn u h) ∧
      (∀ s ∈ T, s.card = 4 → ∃ σ ∈ c.support, ∃ (v : Fin 4 → EuclideanSpace ℝ (Fin 3))
          (h : convexHull ℝ (range v) ⊆ P), (s : Set _) = range v ∧ σ = affineSimplexIn v h) ∧
      ∀ σ ∈ c.support, ∀ σ' ∈ c.support, range σ = range σ' → σ = σ' := by
  let : LinearOrder (EuclideanSpace ℝ (Fin 3)) := WellOrderingRel.isWellOrder.linearOrder
  let ι := {s // s ∈ T ∧ s.card = 4}
  have : Fintype ι := Fintype.subtype (T.filter fun s => s.card = 4) (by simp)
  let v : ι → Fin 4 → EuclideanSpace ℝ (Fin 3) := fun s => s.1.orderEmbOfFin s.2.2
  have hvr : ∀ s : ι, range (v s) = (s.1 : Set _) := fun s => Finset.range_orderEmbOfFin _ _
  have hvP : ∀ s : ι, convexHull ℝ (range (v s)) ⊆ P := fun s x hx => by
    rw [hvr] at hx
    rw [hP]
    exact mem_biUnion s.2.1 hx
  have hvi : ∀ s : ι, AffineIndependent ℝ (v s) := fun s =>
    affineIndependent_of_mem (hT _ s.2.1).2.2.1 _ (s.1.orderEmbOfFin s.2.2).injective
      (Finset.orderEmbOfFin_mem _ _)
  let σ : ι → C(Splx 3, P) := fun s => affineSimplexIn (v s) (hvP s)
  have hσinj : Function.Injective σ := fun s s' h => Subtype.ext (Finset.coe_injective (by
    rw [← hvr, ← hvr, affineSimplexIn_injective h]))
  refine ⟨∑ s : ι, single (σ s) (volumeSign (v s)), fun ρ hρ => ?_, fun τ hτ => ?_,
    fun s hs hcard => ?_, fun ρ hρ ρ' hρ' h => ?_⟩
  · obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hρ)
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs)
    refine ⟨v s, hvP s, hvi s, ?_, rfl⟩
    rw [show Finset.univ.image (v s) = s.1 from Finset.coe_injective (by simp [hvr])]
    exact s.2.1
  · refine exists_of_mem_support_sbdry hT hint hP hfr (v := v) (fun a b e => Subtype.ext
      (Finset.coe_injective (by rw [← hvr, ← hvr, e]))) hvP
      (fun s => (s.1.orderEmbOfFin s.2.2).strictMono) (fun s => ?_) (fun w hw hwT => ?_) hτ
    · rw [show Finset.univ.image (v s) = s.1 from Finset.coe_injective (by simp [hvr])]
      exact s.2.1
    · have hc : (Finset.univ.image w).card = 4 := by
        rw [Finset.card_image_of_injective _ hw.injective]
        simp
      exact ⟨⟨_, hwT, hc⟩, (Finset.orderEmbOfFin_unique hc
        (fun l => Finset.mem_image_of_mem w (Finset.mem_univ l)) hw).symm⟩
  · refine ⟨σ ⟨s, hs, hcard⟩, ?_, v _, hvP _, (hvr ⟨s, hs, hcard⟩).symm, rfl⟩
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨s, hs, hcard⟩]
    · rw [Finsupp.single_eq_same]
      unfold volumeSign
      split_ifs <;> decide
    · exact fun s' _ hne => Finsupp.single_eq_of_ne fun h => hne (hσinj h.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  · obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hρ)
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs)
    obtain ⟨s', -, hs'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hρ')
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
    refine congrArg σ (Subtype.ext (Finset.coe_injective ?_))
    rw [← hvr, ← hvr]
    exact Subset.antisymm (range_subset_of_range_eq hint (hvi s) s.2.1 s'.2.1 (hvr s).symm
      (hvr s').symm h) (range_subset_of_range_eq hint (hvi s') s'.2.1 s.2.1 (hvr s').symm
      (hvr s).symm h.symm)

end LowDimensionalTopology.Tower

end
