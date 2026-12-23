/-
Polygon presentations of the sphere.
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.MarkedSurface.Numbering.Sweep
import Canon.Lemmas.Surface.PolygonSurface.Fold
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Presentations of the sphere

A presentation of the sphere by polygons is connected, and its Euler number is two: otherwise the
edges would contain a circle, and a circle of edges of a one-polygon presentation does not
separate.

* `Surface.PolygonPresentation.isConnected_of_isPreconnected_compl_vertexSet`.
* `Surface.PolygonPresentation.nonempty_homeomorph_sphere_iff`.
-/

open Set Metric Topology
open scoped Real

namespace Surface

/-- A sphere without a point is the plane. -/
theorem exists_homeomorph_compl_singleton {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (p : X) :
    Nonempty (({p}ᶜ : Set X) ≃ₜ ℂ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let s := stereographic' (E := EuclideanSpace ℝ (Fin 3)) 2 (e p)
  have e₀ : ({p}ᶜ : Set X) ≃ₜ ({e p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    e.subtype fun x => by simp
  exact ⟨e₀.trans ((((Homeomorph.setCongr (stereographic'_source (e p)).symm).trans
    s.toHomeomorphSourceTarget).trans ((Homeomorph.setCongr (stereographic'_target (e p))).trans
      (Homeomorph.Set.univ _))).trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm)⟩

/-- The plane without finitely many points is preconnected. -/
theorem isPreconnected_compl_finite_plane {F : Set ℂ} (hF : F.Finite) : IsPreconnected Fᶜ := by
  rw [compl_eq_univ_sdiff]
  exact MarkedSurface.isPreconnected_diff_finite convex_univ (fun _ _ _ _ _ => by simp) hF

/-- A sphere without finitely many points is preconnected. -/
theorem isPreconnected_compl_finite_sphere {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {F : Set X} (hF : F.Finite)
    (hne : F.Nonempty) : IsPreconnected Fᶜ := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ψ⟩ := exists_homeomorph_compl_singleton e p
  have h := (isPreconnected_compl_finite_plane ((hF.preimage Subtype.val_injective.injOn).image
    ψ)).image (fun z => (ψ.symm z : X))
      (continuous_subtype_val.comp ψ.symm.continuous).continuousOn
  convert h using 1
  ext x
  constructor
  · intro hx
    refine ⟨ψ ⟨x, fun h => hx (mem_singleton_iff.1 h ▸ hp)⟩, ?_, by simp⟩
    rintro ⟨y, hy, hyx⟩
    obtain rfl := ψ.injective hyx
    exact hx hy
  · rintro ⟨z, hz, rfl⟩ hzF
    exact hz ⟨ψ.symm z, hzF, ψ.apply_symm_apply z⟩

namespace PolygonPresentation

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type} [Fintype ι]
  (P : PolygonPresentation X ι)

/-- If the space stays preconnected without its vertices, the polygons are joined. -/
theorem isConnected_of_isPreconnected_compl_vertexSet [Nonempty ι]
    (h : IsPreconnected P.vertexSetᶜ) : P.IsConnected := by
  refine ⟨inferInstance, fun i j₀ => ?_⟩
  by_contra hij
  let C : Set ι := {j | Relation.ReflTransGen P.Adjacent i j}
  have hclosed : ∀ S : Set ι, IsClosed (⋃ j ∈ S, P.map j '' closedBall 0 1) := fun S =>
    (toFinite S).isClosed_biUnion fun j _ =>
      ((isCompact_closedBall 0 1).image_of_continuousOn (P.continuousOn j)).isClosed
  have hmeet : ∀ j ∈ C, ∀ j' ∉ C, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ z' ∈ closedBall (0 : ℂ) 1,
      P.map j z = P.map j' z' → P.map j z ∈ P.vertexSet := by
    intro j hj j' hj' z hz z' hz' he
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hz) with h1 | h1
    swap
    · obtain ⟨rfl, -⟩ := P.interior_inj j z (mem_ball_zero_iff.2 h1) j' z' hz' he.symm
      exact (hj' hj).elim
    obtain ⟨T, hT, rfl⟩ := exists_rim_eq (n := P.sides j) (by have := P.two_le j; omega) h1
    obtain ⟨l, hl, u, hu, hu1, rfl⟩ :
        ∃ l : ℕ, l < P.sides j ∧ ∃ u, (0 : ℝ) ≤ u ∧ u < 1 ∧ (l : ℝ) + u = T :=
      ⟨⌊T⌋₊, (Nat.floor_lt hT.1).2 hT.2, T - ⌊T⌋₊, by linarith [Nat.floor_le hT.1],
        by linarith [Nat.lt_floor_add_one T], by ring⟩
    rcases eq_or_lt_of_le hu with rfl | hu0
    · exact P.point_zero_mem ⟨j, ⟨l, hl⟩⟩
    exfalso
    rcases P.side_inj ⟨j, ⟨l, hl⟩⟩ u ⟨hu0, hu1⟩ j' z' hz' he.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hj' hj
    · exact hj' (Relation.ReflTransGen.tail hj ⟨⟨j, ⟨l, hl⟩⟩, rfl, rfl⟩)
  have hmem : ∀ k, P.map k 0 ∈ P.vertexSetᶜ := fun k ⟨r, hr⟩ => by
    have := (P.interior_inj k 0 (mem_ball_self one_pos) r.1 _ (rim_mem_closedBall _ _) hr).2
    simpa using congrArg norm this
  have hdisj : P.vertexSetᶜ ∩ ((⋃ j ∈ C, P.map j '' closedBall 0 1) ∩
      ⋃ j ∈ Cᶜ, P.map j '' closedBall 0 1) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨hx, hA, hB⟩
    simp only [mem_iUnion, mem_image, exists_prop] at hA hB
    obtain ⟨j, hj, z, hz, rfl⟩ := hA
    obtain ⟨j', hj', z', hz', he⟩ := hB
    exact hx (hmeet j hj j' hj' z hz z' hz' he.symm)
  have hcov : P.vertexSetᶜ ⊆ (⋃ j ∈ C, P.map j '' closedBall 0 1) ∪
      ⋃ j ∈ Cᶜ, P.map j '' closedBall 0 1 := fun x _ => by
    obtain ⟨j, z, hz, rfl⟩ := P.cover x
    by_cases hj : j ∈ C
    · exact Or.inl (mem_biUnion hj (mem_image_of_mem _ hz))
    · exact Or.inr (mem_biUnion (show j ∈ Cᶜ from hj) (mem_image_of_mem _ hz))
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 h _ _ (hclosed C) (hclosed Cᶜ) hcov hdisj
    with h' | h'
  · have h1 := h' (hmem j₀)
    simp only [mem_iUnion, mem_image, exists_prop] at h1
    obtain ⟨j, hj, z, hz, he⟩ := h1
    exact hij ((P.interior_inj j₀ 0 (mem_ball_self one_pos) j z hz he).1 ▸ hj)
  · have h1 := h' (hmem i)
    simp only [mem_iUnion, mem_image, exists_prop] at h1
    obtain ⟨j, hj, z, hz, he⟩ := h1
    exact hj ((P.interior_inj i 0 (mem_ball_self one_pos) j z hz he).1 ▸ Relation.ReflTransGen.refl)

/-- A step along a side one way or the other. -/
noncomputable def stepPoint (d : P.Side × Bool) (t : ℝ) : X :=
  P.point d.1 (turnParam d.2 t)

omit [T2Space X] [Fintype ι] in
/-- The steps along one edge have its two ends. -/
theorem ends_of_same_edge {d d' : P.Side × Bool} (h : d'.1 = d.1 ∨ d'.1 = P.partner d.1) :
    (P.stepPoint d' 0 = P.stepPoint d 0 ∧ P.stepPoint d' 1 = P.stepPoint d 1) ∨
      (P.stepPoint d' 0 = P.stepPoint d 1 ∧ P.stepPoint d' 1 = P.stepPoint d 0) := by
  obtain ⟨s, b⟩ := d
  obtain ⟨r, b'⟩ := d'
  simp only [stepPoint]
  rcases h with rfl | rfl
  · cases b <;> cases b' <;> simp [turnParam]
  · rw [P.point_partner s (turnParam_mem_Icc.2 (left_mem_Icc.2 zero_le_one)),
      P.point_partner s (turnParam_mem_Icc.2 (right_mem_Icc.2 zero_le_one))]
    cases b <;> cases b' <;> cases P.flipped s <;> simp [turnParam]

omit [T2Space X] [Fintype ι] in
/-- A circle of distinct edges through distinct vertices does not lie in a one-polygon sphere. -/
theorem false_of_edge_circle [Subsingleton ι]
    (e : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {L : ℕ} (hL : 1 ≤ L)
    (D : ℕ → P.Side × Bool)
    (hnext : ∀ l, l + 1 < L → P.stepPoint (D (l + 1)) 0 = P.stepPoint (D l) 1)
    (hclose : P.stepPoint (D (L - 1)) 1 = P.stepPoint (D 0) 0)
    (hinj : ∀ l < L, ∀ l' < L, P.stepPoint (D l) 0 = P.stepPoint (D l') 0 → l = l')
    (hedge : ∀ l < L, ∀ l' < L, (D l').1 = (D l).1 ∨ (D l').1 = P.partner (D l).1 → l = l') :
    False := by
  set i := (D 0).1.1
  set f : ℝ → X := fun T => if T < L then P.stepPoint (D ⌊T⌋₊) (T - ⌊T⌋₊)
    else P.stepPoint (D 0) 0 with hf
  have hpiece : ∀ l < L, EqOn f (fun T => P.stepPoint (D l) (T - l))
      (Icc (l : ℝ) ((l : ℝ) + 1)) := by
    intro l hl T hT
    rcases eq_or_lt_of_le hT.2 with rfl | h1
    · simp only [add_sub_cancel_left]
      by_cases hl1 : l + 1 < L
      · have hc : (l : ℝ) + 1 < L := by exact_mod_cast hl1
        simp only [hf, if_pos hc]
        rw [show (l : ℝ) + 1 = ((l + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast, sub_self,
          hnext l hl1]
      · have hc : ¬((l : ℝ) + 1 < L) := by
          intro h
          exact hl1 (by exact_mod_cast h)
        simp only [hf, if_neg hc]
        rw [show l = L - 1 by omega, hclose]
    · have hfl : ⌊T⌋₊ = l :=
        (Nat.floor_eq_iff ((Nat.cast_nonneg l).trans hT.1)).2 ⟨hT.1, h1⟩
      have hc : T < L := h1.trans_le (by exact_mod_cast hl)
      simp only [hf, if_pos hc, hfl]
  have hcont : ContinuousOn f (Icc (0 : ℝ) L) := by
    have : ∀ m, m ≤ L → ContinuousOn f (Icc (0 : ℝ) m) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        push_cast
        rw [← Icc_union_Icc_eq_Icc (Nat.cast_nonneg m) (le_add_of_nonneg_right zero_le_one)]
        refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
        refine ContinuousOn.congr (Continuous.continuousOn ?_) (hpiece m (by omega))
        refine (P.continuous_point _).comp ?_
        cases (D m).2
        · simp only [turnParam, Bool.false_eq_true, if_false]; fun_prop
        · simp only [turnParam, if_true]; fun_prop
    exact this L le_rfl
  have hf0 : f 0 = f L := by
    have hc : (0 : ℝ) < L := by exact_mod_cast hL
    simp [hf, hc]
  have hfinj : InjOn f (Ico (0 : ℝ) L) := by
    intro T hT T' hT' h
    have hl := (Nat.floor_lt hT.1).2 hT.2
    have hl' := (Nat.floor_lt hT'.1).2 hT'.2
    simp only [hf, if_pos hT.2, if_pos hT'.2] at h
    set l := ⌊T⌋₊ with hldef
    set l' := ⌊T'⌋₊ with hldef'
    have hu : T - l ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [Nat.floor_le hT.1], by linarith [Nat.lt_floor_add_one T]⟩
    have hu' : T' - l' ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [Nat.floor_le hT'.1], by linarith [Nat.lt_floor_add_one T']⟩
    have hvert : ∀ d : P.Side × Bool, P.stepPoint d 0 ∈ P.vertexSet := fun d => by
      rw [stepPoint]
      cases d.2 <;> simp only [turnParam, Bool.false_eq_true, if_false, if_true, sub_zero]
      exacts [P.point_zero_mem _, P.point_one_mem _]
    have hopen : ∀ (d : P.Side × Bool) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
        P.stepPoint d t ∉ P.vertexSet := fun d t ht =>
      P.point_notMem_vertexSet _ (turnParam_mem_Ioo.2 ht)
    rcases eq_or_lt_of_le hu.1 with h0 | h0 <;> rcases eq_or_lt_of_le hu'.1 with h0' | h0'
    · rw [← h0, ← h0'] at h
      have := hinj _ hl _ hl' h
      rw [this] at h0
      linarith
    · rw [← h0] at h
      exact (hopen _ _ ⟨h0', hu'.2⟩ (h ▸ hvert _)).elim
    · rw [← h0'] at h
      exact (hopen _ _ ⟨h0, hu.2⟩ (h.symm ▸ hvert _)).elim
    · rcases P.point_eq_point (turnParam_mem_Ioo.2 ⟨h0, hu.2⟩)
        (turnParam_mem_Icc.2 ⟨hu'.1, hu'.2.le⟩) h.symm with ⟨h1, h2⟩ | ⟨h1, -⟩
      · have := hedge _ hl _ hl' (Or.inl h1)
        rw [← this] at h2
        have h3 := congrArg (turnParam (D l).2) h2
        simp only [turnParam_self] at h3
        linarith
      · have := hedge _ hl _ hl' (Or.inr h1)
        rw [← this] at h1
        exact (P.partner_ne _ h1.symm).elim
  have hT : (0 : ℝ) < L := by exact_mod_cast hL
  have : Fact (0 < (L : ℝ)) := ⟨hT⟩
  set γ : Circle → X := fun z =>
    AddCircle.liftIco (L : ℝ) 0 f ((AddCircle.homeomorphCircle hT.ne').symm z)
  have hγc : Continuous γ :=
    (AddCircle.liftIco_zero_continuous hf0 hcont).comp
      (AddCircle.homeomorphCircle hT.ne').symm.continuous
  have hrep : ∀ y : AddCircle (L : ℝ), ∃ t ∈ Ico (0 : ℝ) L, (t : AddCircle (L : ℝ)) = y := fun y =>
    ⟨(AddCircle.equivIco (L : ℝ) 0 y).1, by simpa using (AddCircle.equivIco (L : ℝ) 0 y).2,
      AddCircle.coe_equivIco⟩
  have hlift : ∀ t ∈ Ico (0 : ℝ) L, AddCircle.liftIco (L : ℝ) 0 f (t : AddCircle (L : ℝ)) = f t :=
    fun t ht => AddCircle.liftIco_coe_apply (by simpa using ht)
  have hγi : Function.Injective γ := by
    intro z z' h
    refine (AddCircle.homeomorphCircle hT.ne').symm.injective ?_
    obtain ⟨t, ht, htz⟩ := hrep ((AddCircle.homeomorphCircle hT.ne').symm z)
    obtain ⟨t', ht', htz'⟩ := hrep ((AddCircle.homeomorphCircle hT.ne').symm z')
    simp only [γ, ← htz, ← htz', hlift t ht, hlift t' ht'] at h
    rw [← htz, ← htz', hfinj ht ht' h]
  -- the open disc avoids the circle
  have hout : ∀ z ∈ ball (0 : ℂ) 1, P.map i z ∉ range γ := by
    rintro z hz ⟨w, hw⟩
    obtain ⟨t, ht, htw⟩ := hrep ((AddCircle.homeomorphCircle hT.ne').symm w)
    simp only [γ, ← htw] at hw
    rw [hlift t ht] at hw
    simp only [hf, if_pos ht.2] at hw
    have := (P.interior_inj i z hz _ _ (rim_mem_closedBall _ _) hw).2
    rw [← this, mem_ball_zero_iff, norm_rim] at hz
    exact lt_irrefl _ hz
  set p := P.map i 0 with hp
  obtain ⟨ψ⟩ := exists_homeomorph_compl_singleton e p
  have hW : IsPreconnected (P.map i '' (ball (0 : ℂ) 1 \ {0})) :=
    (MarkedSurface.isPreconnected_diff_finite (convex_ball 0 1) (fun x hx y hy _ => by
      rw [isOpen_ball.interior_eq]
      exact (convex_ball 0 1).midpoint_mem hx hy) (finite_singleton 0)).image _
      ((P.continuousOn i).mono (sdiff_subset.trans ball_subset_closedBall))
  have hdense : closure (P.map i '' (ball (0 : ℂ) 1 \ {0})) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨j, w, hw, rfl⟩ := P.cover x
    obtain rfl : j = i := Subsingleton.elim _ _
    have hcl : closure (ball (0 : ℂ) 1 \ {0}) = closedBall 0 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      refine (closure_mono sdiff_subset).antisymm (closure_minimal ?_ isClosed_closure)
      exact (dense_compl_singleton (0 : ℂ)).open_subset_closure_inter isOpen_ball
    exact (hcl.symm ▸ P.continuousOn i).image_closure (mem_image_of_mem _ (hcl.symm ▸ hw))
  have hS : IsPreconnected ({p}ᶜ \ range γ) := by
    refine hW.subset_closure ?_ (by rw [hdense]; exact subset_univ _)
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
    exact ⟨fun h => hz0 (P.interior_inj i 0 (mem_ball_self one_pos) i z
      (ball_subset_closedBall hz) h).2, hout z hz⟩
  have hγp : ∀ w, γ w ∈ ({p}ᶜ : Set X) := fun w hw =>
    hout 0 (mem_ball_self one_pos) ⟨w, hw⟩
  let γ' : Circle → ℂ := fun w => ψ ⟨γ w, hγp w⟩
  refine Jordan.not_isPreconnected_compl_range (γ := γ') (ψ.continuous.comp (hγc.subtype_mk hγp))
    (fun w w' h => hγi (congrArg Subtype.val (ψ.injective h))) ?_
  have h1 : IsPreconnected ((Subtype.val : ({p}ᶜ : Set X) → X) ⁻¹' ({p}ᶜ \ range γ)) :=
    IsInducing.subtypeVal.isPreconnected_image.1 (by
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 sdiff_subset])
  convert h1.image ψ ψ.continuous.continuousOn using 1
  ext z
  constructor
  · intro hz
    refine ⟨ψ.symm z, ⟨(ψ.symm z).2, ?_⟩, ψ.apply_symm_apply z⟩
    rintro ⟨w, hw⟩
    refine hz ⟨w, ?_⟩
    change ψ ⟨γ w, hγp w⟩ = z
    rw [← ψ.apply_symm_apply z]
    exact congrArg ψ (Subtype.ext hw)
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩ ⟨w, hw⟩
    exact hx ⟨w, congrArg Subtype.val (ψ.injective hw)⟩

omit [T2Space X] in
/-- In a one-polygon sphere some side alone starts at its vertex. -/
theorem exists_unique_start_of_sphere [Subsingleton ι] [Nonempty ι]
    (e : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ s : P.Side, ∀ r, P.point r 0 = P.point s 0 → r = s := by
  classical
  by_contra hc
  push Not at hc
  by_cases hloop : ∃ s : P.Side, P.point s 1 = P.point s 0
  · obtain ⟨s, hs⟩ := hloop
    refine P.false_of_edge_circle e (L := 1) le_rfl (fun _ => (s, false)) (fun l hl => by omega) ?_
      (fun l hl l' hl' _ => by omega) (fun l hl l' hl' _ => by omega)
    simpa [stepPoint, turnParam] using hs
  push Not at hloop
  have step : ∀ d : P.Side × Bool, ∃ d' : P.Side × Bool,
      P.stepPoint d' 0 = P.stepPoint d 1 ∧ ¬(d'.1 = d.1 ∨ d'.1 = P.partner d.1) := by
    intro d
    obtain ⟨x, hx⟩ : P.stepPoint d 1 ∈ P.vertexSet := by
      rw [stepPoint]
      cases d.2 <;> simp only [turnParam, Bool.false_eq_true, if_false, if_true, sub_self]
      exacts [P.point_one_mem _, P.point_zero_mem _]
    obtain ⟨r, hr, hrx⟩ := hc x
    obtain ⟨q, hq⟩ := P.next_surjective x
    by_cases h1 : x = d.1 ∨ x = P.partner d.1
    · by_cases h2 : r = d.1 ∨ r = P.partner d.1
      · refine ⟨(q, true), ?_, ?_⟩
        · simp only [stepPoint, turnParam, if_true, sub_zero]
          rw [P.point_one, hq]
          exact hx
        · have hqx : P.point q 1 = P.point x 0 := by rw [P.point_one, hq]
          rintro (h | h)
          · rcases h1 with h1 | h1
            · exact P.next_ne q (by rw [hq, h1]; exact h.symm)
            · rcases h2 with h2 | h2
              · have hqr : q = r := h.trans h2.symm
                rw [hqr] at hqx
                exact hloop r (hqx.trans hr.symm)
              · exact hrx (h2.trans h1.symm)
          · rcases h1 with h1 | h1
            · rcases h2 with h2 | h2
              · exact hrx (h2.trans h1.symm)
              · have hqr : q = r := h.trans h2.symm
                rw [hqr] at hqx
                exact hloop r (hqx.trans hr.symm)
            · exact P.next_ne q (by rw [hq, h1]; exact h.symm)
      · refine ⟨(r, false), ?_, h2⟩
        simp only [stepPoint, turnParam, Bool.false_eq_true, if_false]
        exact hr.trans hx
    · exact ⟨(x, false), by simpa [stepPoint, turnParam] using hx, h1⟩
  choose nxt hnxt using step
  obtain ⟨i⟩ := ‹Nonempty ι›
  let seq : ℕ → P.Side × Bool := fun n =>
    nxt^[n] (⟨i, ⟨0, by have := P.two_le i; omega⟩⟩, false)
  have hseq : ∀ l, P.stepPoint (seq (l + 1)) 0 = P.stepPoint (seq l) 1 ∧
      ¬((seq (l + 1)).1 = (seq l).1 ∨ (seq (l + 1)).1 = P.partner (seq l).1) := fun l => by
    simp only [seq, Function.iterate_succ_apply']
    exact hnxt _
  have hex : ∃ L, 1 ≤ L ∧ ∃ a, P.stepPoint (seq (a + L)) 0 = P.stepPoint (seq a) 0 := by
    have hmem : ∀ n, P.stepPoint (seq n) 0 ∈ P.vertexSet := fun n => by
      rw [stepPoint]
      cases (seq n).2 <;> simp only [turnParam, Bool.false_eq_true, if_false, if_true, sub_zero]
      exacts [P.point_zero_mem _, P.point_one_mem _]
    obtain ⟨a, b, hab, he⟩ :=
      P.finite_vertexSet.exists_lt_map_eq_of_forall_mem hmem
    exact ⟨b - a, by omega, a, by rw [Nat.add_sub_cancel' hab.le, he]⟩
  obtain ⟨hL, a, ha⟩ := Nat.find_spec hex
  set L := Nat.find hex with hLdef
  have hmin : ∀ p q, p < q → q - p < L →
      P.stepPoint (seq q) 0 ≠ P.stepPoint (seq p) 0 := fun p q hpq hlt he =>
    Nat.find_min hex hlt ⟨by omega, p, by rw [Nat.add_sub_cancel' hpq.le, he]⟩
  have hstart : ∀ l l', l ≤ l' → l' < L →
      P.stepPoint (seq (a + l')) 0 = P.stepPoint (seq (a + l)) 0 → l = l' := fun l l' hll hl' he =>
    by_contra fun hne => hmin (a + l) (a + l') (by omega) (by omega) he
  refine P.false_of_edge_circle e hL (fun l => seq (a + l)) (fun l _ => (hseq (a + l)).1) ?_ ?_ ?_
  · rw [← (hseq _).1, show a + (L - 1) + 1 = a + L by omega, ha, add_zero]
  · intro l hl l' hl' he
    rcases le_total l l' with h | h
    · exact hstart l l' h hl' he.symm
    · exact (hstart l' l h hl he).symm
  · suffices h : ∀ l l', l < l' → l' < L →
        ¬((seq (a + l')).1 = (seq (a + l)).1 ∨ (seq (a + l')).1 = P.partner (seq (a + l)).1) by
      intro l hl l' hl' he
      rcases lt_trichotomy l l' with hlt | heq | hgt
      · exact (h l l' hlt hl' he).elim
      · exact heq
      · refine (h l' l hgt hl ?_).elim
        rcases he with he | he
        · exact Or.inl he.symm
        · exact Or.inr (by rw [he, P.partner_partner])
    intro l l' hlt hl' he
    have hs := (hseq (a + l)).1
    have hs' := (hseq (a + l')).1
    rcases P.ends_of_same_edge he with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hmin (a + l) (a + l') (by omega) (by omega) h1
    · rw [← hs] at h1
      rw [← hs'] at h2
      rcases lt_or_eq_of_le (show l + 1 ≤ l' from hlt) with h | h
      · exact hmin (a + l + 1) (a + l') (by omega) (by omega) h1
      · subst h
        exact (hseq (a + l)).2 he

omit [T2Space X] in
/-- A one-polygon presentation of the sphere has Euler number two. -/
theorem eulerNumber_eq_two_of_subsingleton [Subsingleton ι] [Nonempty ι]
    (e : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : P.eulerNumber = 2 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  induction h : P.sides i using Nat.strong_induction_on generalizing ι with
  | _ N ih =>
    subst h
    obtain ⟨s, hs⟩ := P.exists_unique_start_of_sphere e
    have hsi : s.1 = i := Subsingleton.elim _ _
    by_cases h4 : 4 ≤ P.sides i
    · obtain ⟨Q, hQ, hQχ⟩ := P.exists_fold s hs (hsi ▸ h4)
      rw [← hQχ]
      exact ih _ (by rw [← hsi, ← hQ]; omega) Q () rfl
    have hcard : Fintype.card ι = 1 :=
      Fintype.card_eq_one_iff.2 ⟨i, fun x => Subsingleton.elim _ _⟩
    have hsum : ∑ x, P.sides x = P.sides i :=
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        fun x _ hx => (hx (Subsingleton.elim _ _)).elim
    obtain ⟨d, hd⟩ := P.even_sum_sides
    have h2 := P.two_le i
    have hV : P.vertexSet.ncard = 2 := by
      refine le_antisymm (P.ncard_vertexSet_le_sum.trans (by omega)) ?_
      refine (one_lt_ncard P.finite_vertexSet).2
        ⟨_, P.point_zero_mem s, _, P.point_zero_mem (P.next s), ?_⟩
      exact fun h => P.next_ne s (hs _ h.symm)
    simp only [eulerNumber, hcard, hV]
    omega

/-- A space with a presentation is the sphere exactly when the presentation is connected with
Euler number two. -/
theorem nonempty_homeomorph_sphere_iff :
    Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
      P.IsConnected ∧ P.eulerNumber = 2 := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => P.nonempty_homeomorph_sphere_of_eulerNumber_eq_two h.1 h.2⟩
  have hne : Nonempty ι := by
    obtain ⟨i, -⟩ := P.cover (e.symm ⟨EuclideanSpace.single 0 1, by simp⟩)
    exact ⟨i⟩
  obtain ⟨i⟩ := id hne
  have hn := P.two_le i
  have hconn : P.IsConnected := P.isConnected_of_isPreconnected_compl_vertexSet
    (isPreconnected_compl_finite_sphere e P.finite_vertexSet
      ⟨_, P.point_zero_mem ⟨i, ⟨0, by omega⟩⟩⟩)
  obtain ⟨κ, _, Q, hc, hQ⟩ := P.exists_single hconn
  have : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.1 hc.le
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  exact ⟨hconn, hQ ▸ Q.eulerNumber_eq_two_of_subsingleton e⟩

end PolygonPresentation

end Surface
