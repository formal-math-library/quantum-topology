/-
The local class of a straight tetrahedron of hyperbolic 3-space.
-/
import Canon.Lemmas.SingularHomology.ChainDetection
import Canon.Manifold3.GromovNorm.Proofs.LocalClass.Cone

/-!
# The local class of a straight tetrahedron

At each point of hyperbolic 3-space off the faces of a straight tetrahedron, its class in the
local homology is the sign of the tetrahedron times one class that depends on the point alone.

Route: the class is locally constant in the vertices by the relation among the faces of five
points, changes sign with an exchange of two vertices, and the tetrahedra of positive sign around
the origin form a connected family.

## Main definitions

* `Manifold3.Straighten.localClass`: the class.

## Main results

* `Manifold3.Straighten.relativeClass_finsetSum`: the class of a combination of relative cycles.
* `Manifold3.Straighten.exists_localClass_eq`: the class is the sign times one class.
-/

open Set Finsupp Hyperbolic Hyperbolic.UpperHalfSpace SingularSubdivision Topology
open AlgebraicTopology Filter

noncomputable section

universe u

namespace Manifold3.Straighten

section Chains

variable {Y : Type u} [TopologicalSpace Y] {n : ℕ} {B : Set Y}

/-- A combination of chains with boundary in a set has boundary in it. -/
theorem range_subset_of_mem_support_sbdry_sum {ι : Type*} (s : Finset ι) (a : ι → ℤ)
    (z : ι → SChain Y (n + 1))
    (hz : ∀ i ∈ s, ∀ τ ∈ (sbdry Y n (z i)).support, range τ ⊆ B) :
    ∀ τ ∈ (sbdry Y n (∑ i ∈ s, a i • z i)).support, range τ ⊆ B := by
  classical
  intro τ hτ
  simp only [map_sum, map_zsmul] at hτ
  obtain ⟨i, hi, hiτ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
  exact hz i hi τ (Finsupp.support_smul hiτ)

/-- The class of a multiple of a relative cycle. -/
theorem relativeClass_zsmul (a : ℤ) (z : SChain Y (n + 1))
    (hz : ∀ τ ∈ (sbdry Y n z).support, range τ ⊆ B) :
    relativeClass B (a • z) = a • relativeClass B z := by
  rw [relativeClass, map_zsmul, map_zsmul]
  refine Eq.trans ?_ ((cycleClass_smul ℤ (n + 1) a _ (isCycle_univChain z hz)).trans
    (int_smul_eq_zsmul _ _ _))
  exact congrArg _ (int_smul_eq_zsmul _ _ _).symm

/-- The class of a combination of relative cycles. -/
theorem relativeClass_finsetSum {ι : Type*} (s : Finset ι) (a : ι → ℤ)
    (z : ι → SChain Y (n + 1))
    (hz : ∀ i ∈ s, ∀ τ ∈ (sbdry Y n (z i)).support, range τ ⊆ B) :
    relativeClass B (∑ i ∈ s, a i • z i) = ∑ i ∈ s, a i • relativeClass B (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (relativeClass_eq_zero_iff (B := B) (0 : SChain Y (n + 1)) (by simp)).2
      ⟨0, 0, by simp, by simp⟩
  | insert i s hi ih =>
    have hi' := hz i (Finset.mem_insert_self i s)
    have hs' : ∀ j ∈ s, ∀ τ ∈ (sbdry Y n (z j)).support, range τ ⊆ B := fun j hj =>
      hz j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, relativeClass_add _ _
      (fun τ hτ => hi' τ (Finsupp.support_smul (by rwa [map_zsmul] at hτ)))
      (range_subset_of_mem_support_sbdry_sum s a z hs'), relativeClass_zsmul _ _ hi', ih hs']

/-- The boundary of a simplex consists of its faces. -/
theorem exists_face_of_mem_support_sbdry_single {σ : C(Splx (n + 1), Y)} {τ : C(Splx n, Y)}
    (hτ : τ ∈ (sbdry Y n (single σ 1)).support) : ∃ i, σ.comp (face n i) = τ := by
  classical
  rw [sbdry_single] at hτ
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
  exact ⟨i, (Finset.mem_singleton.1
    (Finsupp.support_single_subset (Finsupp.support_smul hi))).symm⟩

end Chains

variable {v : Fin 4 → UpperHalfSpace} {q : UpperHalfSpace}

/-- The class of a straight tetrahedron modulo the complement of a point. -/
def localClass (q : UpperHalfSpace) (v : Fin 4 → UpperHalfSpace) :
    homologyAlong ℤ ({q} : Set UpperHalfSpace) 3 :=
  relativeClass ({q}ᶜ : Set UpperHalfSpace) (single (straightSimplex v) 1)

/-- A face of a straight simplex is the straight simplex on the other vertices. -/
theorem straightSimplex_comp_face {k : ℕ} (z : Fin (k + 2) → UpperHalfSpace) (i : Fin (k + 2)) :
    (straightSimplex z).comp (face k i) = straightSimplex (z ∘ i.succAbove) :=
  ContinuousMap.ext fun t => straightPoint_map i.succAbove z t

/-- Off its faces a straight tetrahedron is a relative cycle. -/
theorem range_subset_of_avoidsFaces (hv : AvoidsFaces v q) :
    ∀ τ ∈ (sbdry UpperHalfSpace 2 (single (straightSimplex v) 1)).support,
      range τ ⊆ ({q}ᶜ : Set UpperHalfSpace) := by
  intro τ hτ
  obtain ⟨i, rfl⟩ := exists_face_of_mem_support_sbdry_single hτ
  rintro _ ⟨t, rfl⟩
  exact hv i t

/-- A simplex that avoids a point is off the faces there. -/
theorem avoidsFaces_of_notMem (h : q ∉ range (straightSimplex v)) : AvoidsFaces v q :=
  fun _ _ ht => h ⟨_, ht⟩

/-- The class at a point off the tetrahedron vanishes. -/
theorem localClass_eq_zero_of_notMem (h : q ∉ range (straightSimplex v)) : localClass q v = 0 := by
  classical
  refine (relativeClass_eq_zero_iff _ (range_subset_of_avoidsFaces (avoidsFaces_of_notMem h))).2
    ⟨0, single (straightSimplex v) 1, by simp, fun τ hτ => ?_⟩
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)
  exact subset_compl_singleton_iff.2 h

/-- A simplex on vertices of a tetrahedron, one of them left out, lies in a face. -/
theorem notMem_range_comp (hv : AvoidsFaces v q) {k : ℕ} (f : Fin (k + 1) → Fin 4) {i : Fin 4}
    (hf : ∀ l, f l ≠ i) : q ∉ range (straightSimplex (v ∘ f)) := by
  classical
  rintro ⟨w, hw⟩
  rw [straightSimplex_apply, ← straightPoint_map f v w] at hw
  obtain ⟨t, ht⟩ : stdSimplex.map f w ∈ range (stdFace (n := 2) i) := by
    rw [range_stdFace]
    change (stdSimplex.map f w : Fin 4 → ℝ) i = 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun l hl => absurd (Finset.mem_filter.1 hl).2 (hf l)
  exact hv i t ((congrArg (straightPoint v) ht).trans hw)

/-- Three of four indices leave one out. -/
theorem exists_forall_ne (g : Fin 3 → Fin 4) : ∃ i, ∀ l, g l ≠ i := by
  revert g
  decide

/-- The faces of a tetrahedron on vertices of another are avoided where those of the other are. -/
theorem avoidsFaces_comp (hv : AvoidsFaces v q) (f : Fin 4 → Fin 4) : AvoidsFaces (v ∘ f) q := by
  intro j t ht
  obtain ⟨i, hi⟩ := exists_forall_ne (f ∘ j.succAbove)
  refine notMem_range_comp hv (f ∘ j.succAbove) hi ⟨t, ?_⟩
  rw [← Function.comp_assoc, ← straightSimplex_comp_face (v ∘ f) j]
  exact ht

/-- **The relation among five points.** -/
theorem sum_localClass (z : Fin 5 → UpperHalfSpace)
    (hz : ∀ k : Fin 5, AvoidsFaces (z ∘ k.succAbove) q) :
    ∑ k : Fin 5, (-1 : ℤ) ^ (k : ℕ) • localClass q (z ∘ k.succAbove) = 0 := by
  have hcyc : ∀ k ∈ (Finset.univ : Finset (Fin 5)),
      ∀ τ ∈ (sbdry UpperHalfSpace 2 (single (straightSimplex (z ∘ k.succAbove)) 1)).support,
        range τ ⊆ ({q}ᶜ : Set UpperHalfSpace) := fun k _ => range_subset_of_avoidsFaces (hz k)
  refine (relativeClass_finsetSum Finset.univ (fun k : Fin 5 => (-1 : ℤ) ^ (k : ℕ))
    (fun k => single (straightSimplex (z ∘ k.succAbove)) 1) hcyc).symm.trans
      ((relativeClass_eq_zero_iff _ (range_subset_of_mem_support_sbdry_sum _ _ _ hcyc)).2
        ⟨single (straightSimplex z) 1, 0, ?_, by simp⟩)
  rw [add_zero, sbdry_single]
  simp only [straightSimplex_comp_face]

/-- Exchanging the first two vertices changes the sign of the class. -/
theorem localClass_comp_swap (hv : AvoidsFaces v q) :
    localClass q (v ∘ Equiv.swap 0 1) = -localClass q v := by
  let f : Fin 5 → Fin 4 := ![0, 1, 0, 2, 3]
  have h := sum_localClass (v ∘ f) fun k => by
    rw [Function.comp_assoc]
    exact avoidsFaces_comp hv _
  have hmiss : ∀ k : Fin 5, k ≠ 0 → k ≠ 2 → ∃ i, ∀ l, f (k.succAbove l) ≠ i := by decide
  rw [Finset.sum_eq_add (0 : Fin 5) 2 (by decide)
    (fun k _ hk => by
      obtain ⟨i, hi⟩ := hmiss k hk.1 hk.2
      rw [Function.comp_assoc,
        localClass_eq_zero_of_notMem (notMem_range_comp hv (f ∘ k.succAbove) hi)]
      exact zsmul_zero _) (by simp) (by simp)] at h
  rw [Function.comp_assoc, Function.comp_assoc,
    show f ∘ (0 : Fin 5).succAbove = ⇑(Equiv.swap (0 : Fin 4) 1) from by decide,
    show f ∘ (2 : Fin 5).succAbove = id from by decide] at h
  simpa [add_eq_zero_iff_eq_neg] using h

/-- The vertices taken from two tetrahedra. -/
def mixVertices {k : ℕ} (v v₀ : Fin 4 → UpperHalfSpace) (f : Fin k → Fin 4)
    (s : Fin k → Bool) : Fin k → UpperHalfSpace :=
  fun l => if s l then v (f l) else v₀ (f l)

/-- Near a tetrahedron the mixed simplices in its faces avoid the point. -/
theorem eventually_notMem_range_mixVertices (hv : AvoidsFaces v q) {k : ℕ}
    (f : Fin (k + 1) → Fin 4) {i : Fin 4} (hf : ∀ l, f l ≠ i) (s : Fin (k + 1) → Bool) :
    ∀ᶠ v' in 𝓝 v, q ∉ range (straightSimplex (mixVertices v' v f s)) := by
  have hΦ : Continuous fun v' => mixVertices v' v f s := continuous_pi fun l => by
    simp only [mixVertices]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have h0 : mixVertices v v f s = v ∘ f := funext fun l => by simp [mixVertices]
  have hopen : ∀ᶠ x in 𝓝 (v ∘ f), ∀ w ∈ (univ : Set (Splx k)), straightPoint x w ≠ q := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun w _ => ?_
    exact continuous_straightPoint.continuousAt.eventually_ne
      fun h => notMem_range_comp hv f hf ⟨w, h⟩
  filter_upwards [(hΦ.tendsto' v (v ∘ f) h0).eventually hopen] with v' hv'
  rintro ⟨w, hw⟩
  exact hv' w (mem_univ w) hw

/-- **The class is locally constant in the vertices.** -/
theorem eventually_localClass_eq (hv : AvoidsFaces v q) :
    ∀ᶠ v' in 𝓝 v, localClass q v' = localClass q v := by
  have hev3 : ∀ᶠ v' in 𝓝 v, ∀ (g : Fin 3 → Fin 4) (s : Fin 3 → Bool),
      q ∉ range (straightSimplex (mixVertices v' v g s)) :=
    Filter.eventually_all.2 fun g => Filter.eventually_all.2 fun s =>
      (exists_forall_ne g).elim fun i hi => eventually_notMem_range_mixVertices hv g hi s
  have hev4 : ∀ᶠ v' in 𝓝 v, ∀ (g : Fin 4 → Fin 4) (s : Fin 4 → Bool), (∃ i, ∀ l, g l ≠ i) →
      q ∉ range (straightSimplex (mixVertices v' v g s)) :=
    Filter.eventually_all.2 fun g => Filter.eventually_all.2 fun s => by
      by_cases h : ∃ i, ∀ l, g l ≠ i
      · obtain ⟨i, hi⟩ := h
        exact (eventually_notMem_range_mixVertices hv g hi s).mono fun _ hv' _ => hv'
      · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [hev3, hev4] with v' h3 h4
  have havoid : ∀ (g : Fin 4 → Fin 4) (s : Fin 4 → Bool),
      AvoidsFaces (mixVertices v' v g s) q := fun g s j t ht =>
    h3 (g ∘ j.succAbove) (s ∘ j.succAbove) ⟨t, by
      rw [← ht]
      exact (ContinuousMap.congr_fun (straightSimplex_comp_face (mixVertices v' v g s) j) t).symm⟩
  -- moving one vertex
  have step : ∀ j : Fin 4, localClass q (mixVertices v' v id fun l => decide (l.val < j.val + 1)) =
      localClass q (mixVertices v' v id fun l => decide (l.val < j.val)) := by
    intro j
    let f : Fin 5 → Fin 4 := j.predAbove
    let s : Fin 5 → Bool := fun l => decide (l.val < j.val ∨ l.val = j.val + 1)
    have h := sum_localClass (mixVertices v' v f s) fun k =>
      havoid (f ∘ k.succAbove) (s ∘ k.succAbove)
    have hmiss : ∀ (j : Fin 4) (k : Fin 5), k ≠ j.castSucc → k ≠ j.succ →
        ∃ i, ∀ l, j.predAbove (k.succAbove l) ≠ i := by decide
    have hid : ∀ j : Fin 4, (∀ l, j.predAbove (j.castSucc.succAbove l) = l) ∧
        (∀ l, j.predAbove (j.succ.succAbove l) = l) ∧
        (∀ l : Fin 4, ((j.castSucc.succAbove l).val < j.val ∨
          (j.castSucc.succAbove l).val = j.val + 1 ↔ l.val < j.val + 1)) ∧
        ∀ l : Fin 4, ((j.succ.succAbove l).val < j.val ∨
          (j.succ.succAbove l).val = j.val + 1 ↔ l.val < j.val) := by decide
    obtain ⟨h1, h2, h3, h4'⟩ := hid j
    have hA : mixVertices v' v f s ∘ j.castSucc.succAbove =
        mixVertices v' v id fun l => decide (l.val < j.val + 1) :=
      funext fun l => by simp [mixVertices, f, s, h1 l, h3 l]
    have hB : mixVertices v' v f s ∘ j.succ.succAbove =
        mixVertices v' v id fun l => decide (l.val < j.val) :=
      funext fun l => by simp [mixVertices, f, s, h2 l, h4' l]
    rw [Finset.sum_eq_add j.castSucc j.succ Fin.castSucc_lt_succ.ne
      (fun k _ hk => by
        rw [show mixVertices v' v f s ∘ k.succAbove =
          mixVertices v' v (f ∘ k.succAbove) (s ∘ k.succAbove) from rfl,
          localClass_eq_zero_of_notMem
            (h4 (f ∘ k.succAbove) (s ∘ k.succAbove) (hmiss j k hk.1 hk.2))]
        exact zsmul_zero _) (by simp) (by simp)] at h
    rw [hA, hB, Fin.val_castSucc, Fin.val_succ, pow_succ'] at h
    rcases neg_one_pow_eq_or ℤ j.val with hp | hp
    · simpa [hp, add_eq_zero_iff_eq_neg] using h
    · simpa [hp, neg_add_eq_zero] using h
  have hfin : localClass q (mixVertices v' v id fun l => decide (l.val < 4)) =
      localClass q (mixVertices v' v id fun l => decide (l.val < 0)) :=
    (step 3).trans ((step 2).trans ((step 1).trans (step 0)))
  rw [show (mixVertices v' v id fun l => decide (l.val < 4)) = v' from
      funext fun l => by simp [mixVertices],
    show (mixVertices v' v id fun l => decide (l.val < 0)) = v from
      funext fun l => by simp [mixVertices]] at hfin
  exact hfin

/-- An isometry carries the class of a straight tetrahedron to that of the image. -/
theorem map_localClass (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (hv : AvoidsFaces v q) :
    (relativeHomology.map ℤ (isometryMap g) (subset_univ ({q}ᶜ : Set UpperHalfSpace))
      (subset_univ ({g q}ᶜ : Set UpperHalfSpace)) (mapsTo_univ _ _)
      (fun _ hx h => hx (g.injective h)) 3).hom (localClass q v) =
        localClass (g q) fun l => g (v l) := by
  refine (map_relativeClass _ _ _ (range_subset_of_avoidsFaces hv)).trans ?_
  rw [push_single]
  exact congrArg (fun σ => relativeClass _ (single σ 1))
    (ContinuousMap.ext fun t => (straightPoint_isometryEquiv g v t).symm)

/-- Around the origin the class is the sign times one class. -/
theorem exists_localClass_origin_eq :
    ∃ κ : homologyAlong ℤ ({origin} : Set UpperHalfSpace) 3,
      ∀ v, AvoidsFaces v origin → localClass origin v = orientSign v origin • κ := by
  set κ := localClass origin (config 1 1)
  set P : Set ((Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ) :=
    {c : Fin 3 → ℝ | ∀ i, 0 < c i} ×ˢ Matrix.DetPos (Fin 3) with hP
  have hconn : IsPreconnected P := by
    refine IsPreconnected.prod (Convex.isPreconnected ?_)
      Matrix.isPathConnected_detPos.isConnected.isPreconnected
    rw [show {c : Fin 3 → ℝ | ∀ i, 0 < c i} = univ.pi fun _ => Ioi (0 : ℝ) by ext; simp]
    exact convex_pi fun _ _ => convex_Ioi 0
  have hcont : Continuous fun p : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ => config p.1 p.2 := by
    refine continuous_pi fun l => ?_
    refine Fin.cases ?_ (fun i => ?_) l
    · simp only [config, Fin.cons_zero]
      exact continuous_spatialPoint.comp (by fun_prop)
    · simp only [config, Fin.cons_succ]
      exact continuous_spatialPoint.comp (by fun_prop)
  have hsame : ∀ p ∈ P, localClass origin (config p.1 p.2) = κ := by
    intro p hp
    refine (hconn.induction₂' (fun a b : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ =>
      localClass origin (config a.1 a.2) = localClass origin (config b.1 b.2)) (fun a ha => ?_)
      (fun _ _ _ _ _ _ h h' => h.trans h') hp (y := (1, 1)) ?_)
    · have hd : (0 : ℝ) < a.2.det := ha.2
      have hav : AvoidsFaces (config a.1 a.2) origin := avoidsFaces_of_orientSign_ne_zero (by
        rw [orientSign_config ha.1 hd.ne', sign_pos hd]
        exact one_ne_zero)
      filter_upwards [nhdsWithin_le_nhds
        ((hcont.tendsto a).eventually (eventually_localClass_eq hav))] with b hb
      exact ⟨hb.symm, hb⟩
    · exact ⟨fun _ => one_pos, show (0 : ℝ) < (1 : Matrix (Fin 3) (Fin 3) ℝ).det by simp⟩
  refine ⟨κ, fun v hv => ?_⟩
  by_cases h0 : orientSign v origin = 0
  · rw [h0, zero_smul]
    exact localClass_eq_zero_of_notMem fun hq => orientSign_ne_zero_of_mem hv hq h0
  · have hpos : ∀ u : Fin 4 → UpperHalfSpace, orientSign u origin = 1 →
        localClass origin u = κ := by
      intro u hu
      obtain ⟨c, M, hc, hM, rfl⟩ := exists_config_eq (v := u) (by rw [hu]; exact one_ne_zero)
      refine hsame (c, M) ⟨hc, ?_⟩
      rw [orientSign_config hc hM] at hu
      rcases lt_or_gt_of_ne hM with h | h
      · rw [sign_neg h] at hu
        simp at hu
      · exact h
    rcases mul_self_eq_one_iff.1 (orientSign_mul_self h0) with h | h
    · rw [h, one_smul, hpos v h]
    · have hsw := hpos (v ∘ Equiv.swap 0 1) (by
        rw [orientSign_comp_perm, h, Equiv.Perm.sign_swap (by decide)]
        rfl)
      rw [localClass_comp_swap hv] at hsw
      rw [h, neg_one_zsmul, ← hsw, neg_neg]

/-- **The local class of a straight tetrahedron** is its sign times one class at each point. -/
theorem exists_localClass_eq (q : UpperHalfSpace) :
    ∃ κ : homologyAlong ℤ ({q} : Set UpperHalfSpace) 3,
      ∀ v, AvoidsFaces v q → localClass q v = orientSign v q • κ := by
  obtain ⟨s, hs, b, hgq⟩ := exists_similarity_apply_eq origin q
  generalize similarity (LinearIsometryEquiv.refl ℝ ℂ) s hs b = g at hgq
  obtain ⟨d, hd, -, hsign⟩ := exists_orientSign_isometry g
  obtain ⟨κ₀, hκ₀⟩ := exists_localClass_origin_eq
  subst hgq
  set φ := relativeHomology.map ℤ (isometryMap g) (subset_univ ({origin}ᶜ : Set UpperHalfSpace))
      (subset_univ ({g origin}ᶜ : Set UpperHalfSpace)) (mapsTo_univ _ _)
      (fun _ hx h => hx (g.injective h)) 3 with hφ
  refine ⟨(SignType.sign d : ℤ) • φ.hom κ₀, fun v hv => ?_⟩
  obtain ⟨w, rfl⟩ : ∃ w : Fin 4 → UpperHalfSpace, (fun l => g (w l)) = v :=
    ⟨fun l => g.symm (v l), funext fun l => g.apply_symm_apply _⟩
  have hw : AvoidsFaces w origin := fun i t ht => hv i t (by
    rw [straightSimplex_apply, straightPoint_isometryEquiv]
    exact congrArg g ht)
  rw [← map_localClass g hw, ← hφ, hκ₀ w hw, map_zsmul, hsign, smul_smul]
  congr 1
  rcases lt_or_gt_of_ne hd with h | h <;> simp [sign_neg, sign_pos, h]

end Manifold3.Straighten
