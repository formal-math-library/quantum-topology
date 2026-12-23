import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreTube
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.EdgeWedge

/-!
# The loop of halves of dual edges round an edge of a core

Let singular tetrahedra form a fundamental cycle of an oriented three-manifold and let one of
their edges run along the axis of a positive tube chart. The loop of the halves of the dual edges
round that edge, weighted as in the boundary of the triangles, has under every cochain without
coboundary off the core minus the value of the triangle loop about the axis when the edge runs
forwards, and that value when it runs backwards.

## Main results

* `Canon.evalChain_centreEdge_loop`
-/

noncomputable section

open Set Module Filter Topology
open scoped Manifold

namespace Canon

/-- An injective open map on an open set carries its subsets homeomorphically. -/
theorem exists_homeomorph_image_openMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {Φ : C(X, Y)} (hopen : IsOpenMap Φ) {V : Set X} (hV : IsOpen V) (hinj : InjOn Φ V) {A : Set X}
    (hA : A ⊆ V) : Nonempty (A ≃ₜ Φ '' A) := by
  have he : IsOpenEmbedding (V.domRestrict Φ) :=
    .of_continuous_injective_isOpenMap (Φ.continuous.comp continuous_subtype_val)
      hinj.injective (hopen.domRestrict hV)
  have hc : IsEmbedding fun a : A ↦ Φ a :=
    (he.isEmbedding.comp (.inclusion hA) : IsEmbedding _)
  exact ⟨hc.toHomeomorph.trans (.setCongr (by ext y; simp))⟩

/-- Cyclic reduced homology passes along a homeomorphism. -/
theorem isAddCyclic_reducedHomology_of_homeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) {n : ℕ} (hX : IsAddCyclic (ReducedHomology X n)) :
    IsAddCyclic (ReducedHomology Y n) :=
  isAddCyclic_of_surjective (reducedMap (h : C(X, Y)) n) fun a ↦
    ⟨reducedMap (h.symm : C(Y, X)) n a, by
      rw [← reducedMap_comp, Homeomorph.toContinuousMap_comp_symm, reducedMap_id]⟩

section Points

variable {ι κ E : Type*} (φ : ι → Fin 4 → κ) (φ' : κ → Fin 3 → E) (e : E) (u : ι → Fin 2 → Fin 4)
  (te : ClosedSimplex 1)

/-- The point at parameter `η` from the point of the edge towards the barycentre of a
tetrahedron. -/
def innerApex (η : unitInterval) (t : ι) : ClosedSimplex 3 :=
  affineSimplex ![stdSimplex.map (u t) te, stdSimplex.barycenter]
    (stdSimplexHomeomorphUnitInterval.symm η)

open Classical in
/-- The point at parameter `η` from the point of the edge towards the barycentre of a triangle
containing it, and the barycentre for the other triangles. -/
def innerFoot (η : unitInterval) (F : κ) : ClosedSimplex 2 :=
  if h : ∃ j, φ' F j = e then
    affineSimplex ![stdSimplex.map h.choose.succAbove te, stdSimplex.barycenter]
      (stdSimplexHomeomorphUnitInterval.symm η)
  else stdSimplex.barycenter

theorem simplexBarycenter_pos {n : ℕ} (l : Fin (n + 1)) :
    (0 : ℝ) < (stdSimplex.barycenter : ClosedSimplex n) l := by
  show (0 : ℝ) < (stdSimplex.barycenter : ClosedSimplex n).val l
  rw [stdSimplex.barycenter_apply]
  positivity

theorem affineSimplex_barycenter_pos {n : ℕ} (P : ClosedSimplex n) {η : unitInterval}
    (hη : η ≠ 0) (l : Fin (n + 1)) :
    0 < affineSimplex ![P, stdSimplex.barycenter] (stdSimplexHomeomorphUnitInterval.symm η) l := by
  rw [affineSimplex_apply, Fin.sum_univ_two]
  have h1 : 0 < stdSimplexHomeomorphUnitInterval.symm η 1 := by
    show (0 : ℝ) < η
    exact η.2.1.lt_of_ne fun h ↦ hη (Subtype.ext h.symm)
  exact add_pos_of_nonneg_of_pos (mul_nonneg ((stdSimplexHomeomorphUnitInterval.symm η).2.1 0)
    (P.2.1 l)) (mul_pos h1 (simplexBarycenter_pos l))

theorem affineSimplex_at_zero {n : ℕ} (P Q : ClosedSimplex n) :
    affineSimplex ![P, Q] (stdSimplexHomeomorphUnitInterval.symm 0) = P := by
  rw [← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply,
    show (⟨_, single_mem_stdSimplex ℝ 0⟩ : stdSimplex ℝ (Fin 2)) = simplexVertex 0 from
      Subtype.ext (funext fun l ↦ by fin_cases l <;> simp [simplexVertex]), affineSimplex_vertex]
  rfl

theorem innerApex_pos {η : unitInterval} (hη : η ≠ 0) (t : ι) (l : Fin 4) :
    0 < innerApex u te η t l :=
  affineSimplex_barycenter_pos _ hη l

theorem innerFoot_pos {η : unitInterval} (hη : η ≠ 0) (F : κ) (l : Fin 3) :
    0 < innerFoot φ' e te η F l := by
  rw [innerFoot]
  split_ifs
  · exact affineSimplex_barycenter_pos _ hη l
  · exact simplexBarycenter_pos l

theorem continuous_innerFoot (F : κ) : Continuous fun η ↦ innerFoot φ' e te η F := by
  classical
  by_cases h : ∃ j, φ' F j = e
  · simp only [innerFoot, dif_pos h]
    fun_prop
  · simp only [innerFoot, dif_neg h]
    fun_prop

variable {φ φ' e u te}

theorem simplexMap_innerFoot_zero (hu : ∀ t k j, φ' (φ t k) j = e → k.succAbove ∘ j.succAbove = u t)
    {t : ι} {k : Fin 4} {j : Fin 3} (h : φ' (φ t k) j = e) :
    stdSimplex.map k.succAbove (innerFoot φ' e te 0 (φ t k)) = stdSimplex.map (u t) te := by
  have h' : ∃ j, φ' (φ t k) j = e := ⟨j, h⟩
  rw [innerFoot, dif_pos h', affineSimplex_at_zero, stdSimplexMap_edgeMap hu h'.choose_spec]

end Points

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : ManifoldOrientation (𝓡 3) M}
  {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq E]
  {n : ι → ℤ} {φ : ι → Fin 4 → κ} {φ' : κ → Fin 3 → E} {e : E} {σ : ι → SingularSimplex M 3}
  {ρ : κ → SingularSimplex M 2} {u : ι → Fin 2 → Fin 4}

/-- The loop of the halves of the dual edges round an edge along the axis of a positive tube chart
has, under cochains without coboundary off the core, minus or plus the value of the triangle about
the axis as the edge runs forwards or backwards. -/
theorem evalChain_centreEdge_loop {Φ : C(ℝ × ℂ, M)} {I : Set ℝ} (hI : Convex ℝ I)
    (hIo : IsOpen I) (hinj : InjOn Φ (I ×ˢ univ)) (hopen : IsOpenMap Φ)
    (hσ : ∀ t k, (σ t).face k = ρ (φ t k))
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if φ t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (hdd : ∀ t, ∑ k : Fin 4, (-1) ^ (k : ℕ) *
      ∑ j : Fin 3, (if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else (0 : ℤ)) = 0)
    (hu : ∀ t k j, φ' (φ t k) j = e → k.succAbove ∘ j.succAbove = u t)
    (hfund : IsFundamentalCycle o (∑ t, n t • SingularSimplex.toChain (σ t)))
    {K : Set M} (hKΦ : ∀ p ∈ I ×ˢ (univ : Set ℂ), Φ p ∈ K ↔ p.2 = 0)
    (hK : ∀ t k j s, φ' (φ t k) j = e → (∀ i, 0 < s (Fin.succAbove k i)) → σ t s ∉ K)
    {g : SingularSimplex M 1 → ℤ}
    (hg : ∀ w ∈ chainsWithin Kᶜ 2, evalChain g (singularBoundary M 1 w) = 0)
    {γ : ClosedSimplex 1 → M}
    (hγ : ∀ t k j P, φ' (φ t k) j = e → σ t (stdSimplex.map (u t) P) = γ P)
    {te : ClosedSimplex 1} (hte : ∀ i, 0 < te i)
    (hq : ∀ t s, σ t s = γ te → s = stdSimplex.map (u t) te ∧
      ∀ k, (∀ i, u t i ≠ k) → ∃ j, φ' (φ t k) j = e)
    {P Q : ClosedSimplex 1} (hP : P 1 < te 1) (hQ : te 1 < Q 1)
    (hPQ : ∀ R : ClosedSimplex 1, P 1 ≤ R 1 → R 1 ≤ Q 1 → γ R ∈ Φ '' (I ×ˢ univ))
    {x a b : ℝ} (hx : γ te = Φ (x, 0)) (ha : γ P = Φ (a, 0)) (hb : γ Q = Φ (b, 0))
    (haI : a ∈ I) (hbI : b ∈ I) (hab : (a - x) * (b - x) < 0)
    (hpos : IsPositiveTubeAt o Φ x) :
    evalChain g (∑ t, ∑ k : Fin 4, dualEdgeWeight n φ φ' e t k •
        SingularSimplex.toChain (centreEdge (σ t) k)) =
      (if a < b then -1 else 1) * evalChain g (coreTriangleLoop Φ ((a + x) / 2)) := by
  have hV : IsOpen (I ×ˢ (univ : Set ℂ)) := hIo.prod isOpen_univ
  have hU : IsOpen (Φ '' (I ×ˢ univ)) := hopen _ hV
  -- Points near the edge lie in the tube.
  let v : unitInterval → ι → Fin 4 → Fin 4 → ClosedSimplex 3 := fun η t k ↦
    ![innerApex u te η t, stdSimplex.map k.succAbove (innerFoot φ' e te η (φ t k)),
      stdSimplex.map (u t) P, stdSimplex.map (u t) Q]
  have hcoord : ∀ (s : ι → Fin 2 → Fin 4) t w, affineSimplex
      ![stdSimplex.map (s t) te, stdSimplex.map (s t) te, stdSimplex.map (s t) P,
        stdSimplex.map (s t) Q] w = stdSimplex.map (s t) (affineSimplex ![te, te, P, Q] w) :=
    fun s t w ↦ by
      rw [map_eq_affineSimplex _ (affineSimplex _ w), affineSimplex_affineSimplex]
      congr 2
      funext l
      fin_cases l <;> exact map_eq_affineSimplex _ _
  have hnear : ∀ᶠ η in 𝓝 (0 : unitInterval), ∀ t k, (∃ j, φ' (φ t k) j = e) →
      ∀ w : ClosedSimplex 3, σ t (affineSimplex (v η t k) w) ∈ Φ '' (I ×ˢ univ) := by
    refine eventually_all.2 fun t ↦ eventually_all.2 fun k ↦ ?_
    by_cases hj : ∃ j, φ' (φ t k) j = e
    swap
    · exact .of_forall fun _ h ↦ absurd h hj
    obtain ⟨j, hj⟩ := hj
    have hc : Continuous fun p : unitInterval × ClosedSimplex 3 ↦
        σ t (affineSimplex (v p.1 t k) p.2) := by
      refine (σ t).continuous.comp (Continuous.subtype_mk ?_ _)
      refine continuous_finsetSum _ fun i _ ↦ Continuous.smul
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)) ?_
      refine continuous_subtype_val.comp ?_
      fin_cases i
      · exact (affineSimplex _).continuous.comp
          (stdSimplexHomeomorphUnitInterval.symm.continuous.comp continuous_fst)
      · exact (stdSimplex.continuous_map _).comp
          ((continuous_innerFoot φ' e te (φ t k)).comp continuous_fst)
      · exact continuous_const
      · exact continuous_const
    refine (IsCompact.eventually_forall_of_forall_eventually
      (P := fun η w ↦ σ t (affineSimplex (v η t k) w) ∈ Φ '' (I ×ˢ univ)) isCompact_univ
      fun w _ ↦ ?_).mono fun η h _ w ↦ h w (mem_univ w)
    refine hc.continuousAt.preimage_mem_nhds (hU.mem_nhds ?_)
    show σ t (affineSimplex (v 0 t k) w) ∈ _
    have hv : v 0 t k = ![stdSimplex.map (u t) te, stdSimplex.map (u t) te,
        stdSimplex.map (u t) P, stdSimplex.map (u t) Q] := by
      funext l
      fin_cases l
      · exact affineSimplex_at_zero _ _
      · exact simplexMap_innerFoot_zero hu hj
      · rfl
      · rfl
    rw [hv, hcoord, hγ t k j _ hj]
    have hs := stdSimplex.sum_eq_one w
    rw [Fin.sum_univ_four] at hs
    have hn : ∀ l, (0 : ℝ) ≤ w l := fun l ↦ w.2.1 l
    have hsP : (w 0 + w 1 + w 2 + w 3) * P 1 = P 1 := by rw [hs, one_mul]
    have hsQ : (w 0 + w 1 + w 2 + w 3) * Q 1 = Q 1 := by rw [hs, one_mul]
    refine hPQ _ ?_ ?_ <;> rw [affineSimplex_apply, Fin.sum_univ_four] <;>
      simp <;> nlinarith [mul_nonneg (add_nonneg (hn 0) (hn 1)) (sub_nonneg.2 hP.le),
        mul_nonneg (add_nonneg (hn 0) (hn 1)) (sub_nonneg.2 hQ.le),
        mul_nonneg (hn 2) (sub_nonneg.2 (hP.trans hQ).le),
        mul_nonneg (hn 3) (sub_nonneg.2 (hP.trans hQ).le)]
  obtain ⟨η, hη0, hη⟩ : ∃ η : unitInterval, η ≠ 0 ∧ ∀ t k, (∃ j, φ' (φ t k) j = e) →
      ∀ w : ClosedSimplex 3, σ t (affineSimplex (v η t k) w) ∈ Φ '' (I ×ˢ univ) := by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    refine ⟨⟨min (δ / 2) 1, by positivity, min_le_right _ _⟩, fun h ↦ ?_, hball ?_⟩
    · have h' : min (δ / 2) 1 = 0 := congrArg Subtype.val h
      have : 0 < min (δ / 2) 1 := by positivity
      linarith
    · rw [Subtype.dist_eq, Set.Icc.coe_zero, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  let T := innerApex u te η
  let f := innerFoot φ' e te η
  have hT : ∀ t l, 0 < T t l := innerApex_pos u te hη0
  have hf : ∀ F l, 0 < f F l := innerFoot_pos φ' e te hη0
  -- The parts of the loop and of the cones lie in the tube minus closed halves of the axis.
  have hmem : ∀ (t : ι) (k : Fin 4) (j : Fin 3), φ' (φ t k) j = e → ∀ w : ClosedSimplex 3,
      σ t (affineSimplex (v η t k) w) ∈ Φ '' slabOffAxis I ∨ w 0 = 0 ∧ w 1 = 0 := by
    intro t k j hj w
    obtain ⟨p, hp, hpe⟩ := hη t k ⟨j, hj⟩ w
    by_cases hw : w 0 = 0 ∧ w 1 = 0
    · exact Or.inr hw
    refine Or.inl ⟨p, ⟨hp.1, fun h0 ↦ ?_⟩, hpe⟩
    refine hK t k j _ hj (fun i ↦ ?_) (hpe ▸ (hKΦ p hp).2 h0)
    rw [affineSimplex_apply, Fin.sum_univ_four]
    have h : ∀ (A : ClosedSimplex 3) l, 0 ≤ w l * A (Fin.succAbove k i) :=
      fun A l ↦ mul_nonneg (w.2.1 l) (A.2.1 _)
    have h0' : 0 < T t (Fin.succAbove k i) := hT t _
    have h1' : 0 < stdSimplex.map k.succAbove (f (φ t k)) (Fin.succAbove k i) :=
      stdSimplexMap_apply_pos (hf _) i
    have h2' := h (stdSimplex.map (u t) P) 2
    have h3' := h (stdSimplex.map (u t) Q) 3
    show 0 < w 0 * T t (Fin.succAbove k i) +
      w 1 * stdSimplex.map k.succAbove (f (φ t k)) (Fin.succAbove k i) +
      w 2 * stdSimplex.map (u t) P (Fin.succAbove k i) +
      w 3 * stdSimplex.map (u t) Q (Fin.succAbove k i)
    rcases (show (0 : ℝ) ≤ w 0 from w.2.1 0).eq_or_lt with h2 | h2
    · have h3 : 0 < w 1 :=
        (show (0 : ℝ) ≤ w 1 from w.2.1 1).lt_of_ne fun h ↦ hw ⟨h2.symm, h.symm⟩
      linarith [mul_pos h3 h1', h (T t) 0]
    · linarith [mul_pos h2 h0', h (stdSimplex.map k.succAbove (f (φ t k))) 1]
  have hsub : ∀ (t : ι) (k : Fin 4) {r : ℕ} (i : Fin (r + 1) → Fin 4) (s : ClosedSimplex r),
      affineSimplex (v η t k ∘ i) s =
        affineSimplex (v η t k) (affineSimplex (simplexVertex ∘ i) s) := fun t k r i s ↦ by
    rw [affineSimplex_affineSimplex]
    congr 2
    funext l
    simp [affineSimplex_vertex]
  have hloop : dualEdgeLoop n φ φ' e σ T f ∈ chainsWithin (Φ '' slabOffAxis I) 1 := by
    refine sum_mem fun t _ ↦ sum_mem fun k _ ↦ ?_
    by_cases hj : ∃ j, φ' (φ t k) j = e
    swap
    · rw [edgeWeight_eq_zero fun j hj' ↦ hj ⟨j, hj'⟩, zero_zsmul]
      exact zero_mem _
    obtain ⟨j, hj⟩ := hj
    refine zsmul_mem (toChain_mem_chainsOf ?_) _
    rintro _ ⟨s, rfl⟩
    show σ t (affineSimplex ![T t, stdSimplex.map k.succAbove (f (φ t k))] s) ∈ _
    rw [show ![T t, stdSimplex.map k.succAbove (f (φ t k))] = v η t k ∘ ![0, 1] from
      funext fun l ↦ by fin_cases l <;> rfl, hsub]
    refine (hmem t k j hj _).resolve_right fun h ↦ ?_
    simp [affineSimplex_apply, Fin.sum_univ_two, simplexVertex] at h
    linarith [(Fin.sum_univ_two _).symm.trans (stdSimplex.sum_eq_one s)]
  have hcone : ∀ (i : Fin 4) (R : ClosedSimplex 1) (c : ℝ), (i = 2 ∧ R = P ∨ i = 3 ∧ R = Q) →
      γ R = Φ (c, 0) → c ∈ I → c ≠ x → dualEdgeCone n φ φ' e σ T f u R ∈
        chainsWithin (Φ '' slabOffHalf I x (c - x)) 2 := by
    intro i R c hi hR hc hcx
    refine sum_mem fun t _ ↦ sum_mem fun k _ ↦ ?_
    by_cases hj : ∃ j, φ' (φ t k) j = e
    swap
    · rw [edgeWeight_eq_zero fun j hj' ↦ hj ⟨j, hj'⟩, zero_zsmul]
      exact zero_mem _
    obtain ⟨j, hj⟩ := hj
    refine zsmul_mem (toChain_mem_chainsOf ?_) _
    rintro _ ⟨s, rfl⟩
    show σ t (affineSimplex ![T t, stdSimplex.map k.succAbove (f (φ t k)),
      stdSimplex.map (u t) R] s) ∈ _
    have hv : ![T t, stdSimplex.map k.succAbove (f (φ t k)), stdSimplex.map (u t) R] =
        v η t k ∘ ![0, 1, i] := by
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact funext fun l ↦ by fin_cases l <;> rfl
    rw [hv, hsub]
    rcases hmem t k j hj (affineSimplex (simplexVertex ∘ ![0, 1, i]) s) with h | h
    · exact image_mono slabOffAxis_subset_slabOffHalf h
    · have hi01 : i ≠ 0 ∧ i ≠ 1 := by rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
      simp [affineSimplex_apply, Fin.sum_univ_three, simplexVertex, hi01.1, hi01.2] at h
      have hs : s 2 = 1 := by
        linarith [(Fin.sum_univ_three _).symm.trans (stdSimplex.sum_eq_one s), h.1, h.2]
      have hsv : s = simplexVertex 2 := by
        refine DFunLike.coe_injective (funext fun l ↦ ?_)
        fin_cases l <;> simp [simplexVertex, h, hs]
      rw [← hsub, ← hv, hsv, affineSimplex_vertex]
      refine ⟨(c, 0), ⟨⟨hc, trivial⟩, Or.inr ?_⟩, ?_⟩
      · exact mul_self_pos.2 (sub_ne_zero.2 hcx)
      · show Φ (c, 0) = σ t (stdSimplex.map (u t) R)
        rw [hγ t k j _ hj, hR]
  have hwedge : dualEdgeWedge n φ φ' e σ T f u P Q ∈ chainsWithin (Φ '' (I ×ˢ univ)) 3 := by
    refine sum_mem fun t _ ↦ sum_mem fun k _ ↦ ?_
    by_cases hj : ∃ j, φ' (φ t k) j = e
    swap
    · rw [edgeWeight_eq_zero fun j hj' ↦ hj ⟨j, hj'⟩, zero_zsmul]
      exact zero_mem _
    refine zsmul_mem (toChain_mem_chainsOf ?_) _
    rintro _ ⟨s, rfl⟩
    exact hη t k hj s
  have hne : a ≠ x ∧ b ≠ x := ⟨fun h ↦ by simp [h] at hab, fun h ↦ by simp [h] at hab⟩
  have hxI : x ∈ I := by
    rcases lt_or_gt_of_ne hne.1 with h | h
    · exact hI.ordConnected.out haI hbI ⟨h.le, by nlinarith⟩
    · exact hI.ordConnected.out hbI haI ⟨by nlinarith, h.le⟩
  obtain ⟨J, hJl, hJb, hJ, hJpos, hJneg⟩ :=
    exists_isHalvesFilling_coreTriangleLoop hI hinj haI hbI hab hpos
  have hfill : IsHalvesFilling (Φ '' (I ×ˢ univ)) (Φ '' slabOffHalf I x (b - x))
      (Φ '' slabOffHalf I x (a - x)) (dualEdgeLoop n φ φ' e σ T f)
      (dualEdgeWedge n φ φ' e σ T f u P Q) :=
    ⟨hwedge, _, hcone 3 Q b (Or.inr ⟨rfl, rfl⟩) hb hbI hne.2, _,
      hcone 2 P a (Or.inl ⟨rfl, rfl⟩) ha haI hne.1, singularBoundary_dualEdgeCone hσ hcyc hdd hu Q,
      singularBoundary_dualEdgeCone hσ hcyc hdd hu P,
        singularBoundary_dualEdgeWedge hσ hcyc hdd hu P Q⟩
  have hLb : singularBoundary M 0 (dualEdgeLoop n φ φ' e σ T f) = 0 := by
    rw [← singularBoundary_dualEdgeCone (T := T) (f := f) hσ hcyc hdd hu P,
      singularBoundary_boundary]
  have hc : ∀ d, d ≠ x → ∀ {A : Set (ℝ × ℂ)}, A = slabOffHalf I x (d - x) → d ∈ I →
      ContractibleSpace ↥(Φ '' A) := by
    rintro d hd A rfl hdI
    have := contractibleSpace_slabOffHalf (x := x) (δ := d - x) hI hdI
      (mul_self_pos.2 (sub_ne_zero.2 hd))
    obtain ⟨h⟩ := exists_homeomorph_image_openMap hopen hV hinj
      (A := slabOffHalf I x (d - x)) fun p hp ↦ hp.1
    exact h.symm.contractibleSpace
  have := hc b hne.2 rfl hbI
  have := hc a hne.1 rfl haI
  have : ContractibleSpace ↥(Φ '' (I ×ˢ univ)) := by
    have := (hI.prod (convex_univ (𝕜 := ℝ) (E := ℂ))).contractibleSpace ⟨(x, 0), hxI, trivial⟩
    obtain ⟨h⟩ := exists_homeomorph_image_openMap hopen hV hinj subset_rfl
    exact h.symm.contractibleSpace
  have hoff : Φ '' slabOffAxis I ⊆ Kᶜ := by
    rintro _ ⟨p, hp, rfl⟩ h
    exact hp.2 ((hKΦ p ⟨hp.1, trivial⟩).1 h)
  have hnot : ∀ d, d ≠ x → Φ (x, 0) ∉ Φ '' slabOffHalf I x (d - x) := by
    rintro d - ⟨p, hp, he⟩
    obtain rfl := hinj hp.1 ⟨hxI, trivial⟩ he
    simpa using hp.2
  have hmult : ∀ m : ℤ, IsNullAway {Φ (x, 0)}
      (m • ∑ t, n t • SingularSimplex.toChain (σ t)) → m = 0 := fun m hm ↦ by
    obtain ⟨τ, s, hτ, hn⟩ := hfund.hasLocalOrientationClass (m := 2) (Φ (x, 0))
    have h0 := hm.sub (hn.zsmul m)
    rw [zsmul_sub, sub_sub_cancel, ← mul_zsmul] at h0
    have h1 := hτ.eq_zero_of_isNullAway_zsmul finrank_euclideanSpace_fin
      BoundarylessManifold.isInteriorPoint h0
    obtain ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hτ <;> simpa using h1
  obtain ⟨s, hs, hs', hJs⟩ : ∃ s : ℤ, s * s = 1 ∧ s = (if a < b then 1 else -1) ∧
      IsNullAway {Φ (x, 0)} (J - s • ∑ t, n t • SingularSimplex.toChain (σ t)) := by
    have hl := hfund.hasLocalOrientationClass (m := 2) (Φ (x, 0))
    split_ifs with hlt
    · refine ⟨1, one_mul 1, rfl, ?_⟩
      rw [one_zsmul]
      exact (hJpos hlt).isNullAway_sub BoundarylessManifold.isInteriorPoint hl
    · refine ⟨-1, by norm_num, rfl, ?_⟩
      have hlt' : b < a := lt_of_le_of_ne (not_lt.1 hlt) fun h ↦ by
        subst h
        nlinarith
      have h := ((hJneg hlt').neg)
      rw [neg_neg] at h
      convert (h.isNullAway_sub BoundarylessManifold.isInteriorPoint hl).neg using 1
      rw [neg_one_zsmul]
      abel
  have hwn : IsNullAway {Φ (x, 0)} (dualEdgeWedge n φ φ' e σ T f u P Q -
      (1 : ℤ) • ∑ t, n t • SingularSimplex.toChain (σ t)) := by
    rw [one_zsmul]
    have := (isNullAway_sum_sub_dualEdgeWedge_between (T := T) (f := f) (q := γ te) hσ hcyc hdd hu
      hte hT hf hq hP hQ).neg
    rw [neg_sub, hx] at this
    exact this
  obtain ⟨hA⟩ := exists_homeomorph_image_openMap hopen hV hinj (A := slabOffAxis I) fun p hp ↦
    ⟨hp.1, trivial⟩
  have key := hfill.eval_eq (image_mono fun p hp ↦ hp.1) (image_mono fun p hp ↦ hp.1)
    (hnot b hne.2) (hnot a hne.1) (image_mono slabOffAxis_subset_slabOffHalf)
    (image_mono slabOffAxis_subset_slabOffHalf)
    (isAddCyclic_reducedHomology_of_homeomorph hA (isAddCyclic_slabOffAxis hI hxI))
    hloop hLb hJl hJb hJ hmult hs hwn hJs (evalChain g)
    fun w hw ↦ hg w (chainsWithin_mono hoff hw)
  rw [evalChain_dualEdgeLoop (T := T) (f := f) hσ hcyc hdd hg hK hT hf, key, hs']
  split_ifs <;> ring

end Canon

end
