/-
The pieces of a banded list inject on fundamental groups.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscDatum
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Loops

/-!
# The retraction of a banded list onto a component

A union of components of a list with bands is a retract at the level of edge groups: its steps keep
their values, and on the other members the steps get the differences of a potential, which exists
because such a member meets the component at most in an end of a band, a triangle of a side.  So
paths of the component with one end that are homotopic in the banded list are homotopic in it.

## Main results

* `LowDimensionalTopology.DiscDatum.exists_transport_retraction`.
* `LowDimensionalTopology.DiscDatum.homotopic_of_homotopic_banded`: pieces inject.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (wordGroup wordVal walkVal GenWord)
open NormalSurfaces.Haken (sharesLabel sharesLabel_iff isTetraListTest)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

/-- What the test of the bands says. -/
theorem isBands_iff {P : ℕ × List (List ℕ)} {bands : List (List ℕ)} :
    isBands P bands = true ↔ (∀ q ∈ bands, q.length = 6) ∧ bands.flatten.Nodup ∧
      (∀ t ∈ endTriangles bands, ∃ u ∈ sideList P, t ⊆ u) ∧
      ∀ l ∈ P.2, ∀ i < (endTriangles bands).length, ∀ j < (endTriangles bands).length, i ≠ j →
        ¬ (sharesLabel l ((endTriangles bands).getD i []) = true ∧
          sharesLabel l ((endTriangles bands).getD j []) = true) := by
  have hnd : ((List.range bands.flatten.length).all fun i =>
      decide (bands.flatten.idxOf (bands.flatten.getD i 0) = i)) = true ↔ bands.flatten.Nodup := by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨fun h => List.nodup_iff_injective_getElem.2 fun i j hij => ?_, fun h i hi => ?_⟩
    · have hi := h i i.2
      have hj := h j j.2
      rw [List.getD_eq_getElem _ _ i.2] at hi
      rw [List.getD_eq_getElem _ _ j.2] at hj
      exact Fin.ext (hi.symm.trans ((congrArg (fun a => bands.flatten.idxOf a) hij).trans hj))
    · rw [List.getD_eq_getElem _ _ hi]
      exact h.idxOf_getElem i hi
  simp only [isBands, Bool.and_eq_true, hnd, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, exists_eq_right,
    and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr Iff.rfl ?_
  refine forall_congr' fun l => imp_congr_right fun _ => forall_congr' fun i =>
    imp_congr_right fun _ => forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [not_and_or, ← or_iff_not_imp_left, Bool.not_eq_true, Bool.not_eq_true]

variable {P e : ℕ × List (List ℕ)} {bands : List (List ℕ)}

/-- The two ends of a band are ends. -/
theorem mem_endTriangles_of_mem {q : List ℕ} (hq : q ∈ bands) :
    [q.getD 0 0, q.getD 1 0, q.getD 2 0] ∈ endTriangles bands ∧
      [q.getD 3 0, q.getD 4 0, q.getD 5 0] ∈ endTriangles bands :=
  ⟨List.mem_flatMap.2 ⟨q, hq, by simp⟩, List.mem_flatMap.2 ⟨q, hq, by simp⟩⟩

/-- A label of a member of a prism is a corner of its band. -/
theorem mem_band_of_mem_prism {q m : List ℕ} (hm : m ∈ prism q) {x : ℕ} (hx : x ∈ m) :
    x ∈ [q.getD 0 0, q.getD 1 0, q.getD 2 0] ∨ x ∈ [q.getD 3 0, q.getD 4 0, q.getD 5 0] := by
  simp only [prism, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    <;> tauto

/-- **A potential on the ends seen from a union of components**: on the members outside it, two
labels in one member of it differ by the potential. -/
theorem exists_endPotential (hP : isTetraListTest P = true) (hb : isBands P bands = true)
    (hn : e.1 = P.1) (hsub : ∀ m ∈ e.2, m ∈ P.2)
    (hcl : ∀ m ∈ P.2, ∀ m' ∈ e.2, sharesLabel m m' = true → m ∈ e.2) :
    ∃ g : ℕ → wordGroup (faceWords e), ∀ M ∈ (banded P bands).2, M ∉ e.2 → ∀ x ∈ M, ∀ y ∈ M,
      SameMember e x y → stepVal e x y = (g x)⁻¹ * g y := by
  classical
  obtain ⟨-, -, hside, hmeet⟩ := isBands_iff.1 hb
  let f : List ℕ → ℕ → wordGroup (faceWords e) := fun t x => stepVal e (t.getD 0 0) x
  let g : ℕ → wordGroup (faceWords e) := fun x =>
    if h : ∃ t ∈ endTriangles bands, x ∈ t then f h.choose x else 1
  refine ⟨g, fun M hM hMe x hx y hy hxy => ?_⟩
  obtain ⟨-, -, m, hm, hxm, hym⟩ := hxy
  rcases List.mem_append.1 hM with hMP | hMq
  · exact absurd (hcl M hMP m hm (sharesLabel_iff.2 ⟨x, hx, hxm⟩)) hMe
  obtain ⟨q, hq, hMq⟩ := List.mem_flatMap.1 hMq
  -- a member meets one end at most
  have huniq : ∀ t ∈ endTriangles bands, ∀ t' ∈ endTriangles bands,
      sharesLabel m t = true → sharesLabel m t' = true → t = t' := by
    intro t ht t' ht' h h'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht'
    by_cases hij : i = j
    · subst hij
      rfl
    · exact absurd ⟨by rwa [List.getD_eq_getElem _ _ hi], by rwa [List.getD_eq_getElem _ _ hj]⟩
        (hmeet m (hsub m hm) i hi j hj hij)
  obtain ⟨h0, h1⟩ := mem_endTriangles_of_mem (bands := bands) hq
  have hx' : ∃ t ∈ endTriangles bands, x ∈ t :=
    (mem_band_of_mem_prism hMq hx).elim (fun h => ⟨_, h0, h⟩) fun h => ⟨_, h1, h⟩
  have hy' : ∃ t ∈ endTriangles bands, y ∈ t :=
    (mem_band_of_mem_prism hMq hy).elim (fun h => ⟨_, h0, h⟩) fun h => ⟨_, h1, h⟩
  have hkey : hy'.choose = hx'.choose :=
    huniq _ hy'.choose_spec.1 _ hx'.choose_spec.1 (sharesLabel_iff.2 ⟨y, hym, hy'.choose_spec.2⟩)
      (sharesLabel_iff.2 ⟨x, hxm, hx'.choose_spec.2⟩)
  have hgx : g x = f hx'.choose x := dif_pos hx'
  have hgy : g y = f hx'.choose y := (dif_pos hy').trans (by rw [hkey])
  -- the end lies in a member of the component
  set t := hx'.choose with ht
  obtain ⟨hte, hxt⟩ := hx'.choose_spec
  have hyt : y ∈ t := hkey ▸ hy'.choose_spec.2
  obtain ⟨u, hu, htu⟩ := hside t hte
  obtain ⟨K, hK, huK⟩ := exists_superset_of_mem_sideList hu
  have hKe : K ∈ e.2 := hcl K hK m hm (sharesLabel_iff.2 ⟨x, huK (htu hxt), hxm⟩)
  have h0t : t.getD 0 0 ∈ t := by
    obtain ⟨q', -, hq'⟩ := List.mem_flatMap.1 hte
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with h | h <;> rw [ht, h] <;> simp
  have hle : ∀ z ∈ K, z ≤ e.1 := fun z hz => by
    have h := List.all_eq_true.1 hP K hK
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact hn ▸ (h.2 z hz).2
  rw [hgx, hgy, eq_inv_mul_iff_mul_eq]
  exact stepVal_mul hKe (huK (htu h0t)) (huK (htu hxt)) (huK (htu hyt))
    (hle _ (huK (htu h0t))) (hle _ (huK (htu hxt))) (hle _ (huK (htu hyt)))

/-- **The retraction**: a transport of the banded list with the values of the component on it. -/
theorem exists_transport_retraction (hP : isTetraListTest P = true)
    (hb : isBands P bands = true) (hn : e.1 = P.1) (hsub : ∀ m ∈ e.2, m ∈ P.2)
    (hcl : ∀ m ∈ P.2, ∀ m' ∈ e.2, sharesLabel m m' = true → m ∈ e.2) :
    ∃ τ : PathTransport (tetrahedraSpace (banded P bands)) (wordGroup (faceWords e)),
      ∀ a b (h : SameMember (banded P bands) a b), SameMember e a b →
        τ.toFun (stepPath h) = stepVal e a b := by
  classical
  obtain ⟨g, hg⟩ := exists_endPotential hP hb hn hsub hcl
  let v : ℕ → ℕ → wordGroup (faceWords e) := fun a b =>
    if SameMember e a b then stepVal e a b else (g a)⁻¹ * g b
  have hv : ∀ M ∈ (banded P bands).2, ∀ a ∈ M, ∀ b ∈ M, ∀ d ∈ M, a ≤ P.1 → b ≤ P.1 → d ≤ P.1 →
      v a b * v b d = v a d := by
    intro M hM a ha b hb' d hd h1 h2 h3
    by_cases hMe : M ∈ e.2
    · have hs : ∀ {x y : ℕ}, x ∈ M → y ∈ M → x ≤ P.1 → y ≤ P.1 → SameMember e x y :=
        fun hx hy hx' hy' => ⟨hn ▸ hx', hn ▸ hy', M, hMe, hx, hy⟩
      simp only [v, if_pos (hs ha hb' h1 h2), if_pos (hs hb' hd h2 h3), if_pos (hs ha hd h1 h3)]
      exact stepVal_mul hMe ha hb' hd (hn ▸ h1) (hn ▸ h2) (hn ▸ h3)
    · have hpot : ∀ {x y : ℕ}, x ∈ M → y ∈ M → v x y = (g x)⁻¹ * g y := fun {x y} hx hy => by
        by_cases h : SameMember e x y
        · simp only [v, if_pos h]
          exact hg M hM hMe x hx y hy h
        · simp only [v, if_neg h]
      rw [hpot ha hb', hpot hb' hd, hpot ha hd, mul_assoc, mul_inv_cancel_left]
  let F : wordGroup (faceWords (banded P bands)) →* wordGroup (faceWords e) :=
    PresentedGroup.toGroup (f := fun k => v k.unpair.1 k.unpair.2) fun r hr => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
      obtain ⟨M, hM, a, ha, b, hb', d, hd, ⟨h1, h2, h3⟩, rfl⟩ := mem_faceWords.1 hw
      rw [show FreeGroup.mk (faceWord a b d) = FreeGroup.of (Nat.pair a b) *
        FreeGroup.of (Nat.pair b d) * (FreeGroup.of (Nat.pair a d))⁻¹ from rfl]
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Nat.unpair_pair, mul_inv_eq_one]
      exact hv M hM a ha b hb' d hd h1 h2 h3
  refine ⟨(labelTransport (banded P bands)).map F, fun a b h he => ?_⟩
  show F ((labelTransport (banded P bands)).toFun (stepPath h)) = _
  rw [labelTransport_stepPath, stepVal, PresentedGroup.toGroup.of, Nat.unpair_pair]
  exact if_pos he

/-- The component lies in the banded list. -/
theorem exists_superset_banded (hsub : ∀ m ∈ e.2, m ∈ P.2) :
    ∀ m ∈ e.2, ∃ M ∈ (banded P bands).2, m ⊆ M :=
  fun m hm => ⟨m, List.mem_append_left _ (hsub m hm), List.Subset.refl m⟩

/-- **The components inject**: paths between labels homotopic in the banded list are homotopic in
the component. -/
theorem homotopic_of_homotopic_banded (hP : isTetraListTest P = true)
    (hb : isBands P bands = true) {L : List (List ℕ)} (hsub : ∀ m ∈ L, m ∈ P.2)
    (hcl : ∀ m ∈ P.2, ∀ m' ∈ L, sharesLabel m m' = true → m ∈ L)
    {a b : ℕ} {ha : SameMember (P.1, L) a a} {hb' : SameMember (P.1, L) b b}
    (γ δ : Path (labelVertex ha) (labelVertex hb'))
    (h : (γ.map (continuous_inclusion (tetrahedraSpace_subset (c := banded P bands) (L := L)
        (exists_superset_banded (e := (P.1, L)) hsub)))).Homotopic
      (δ.map (continuous_inclusion (tetrahedraSpace_subset (c := banded P bands) (L := L)
        (exists_superset_banded (e := (P.1, L)) hsub))))) :
    γ.Homotopic δ := by
  obtain ⟨τ, hτ⟩ := exists_transport_retraction (e := (P.1, L)) hP hb rfl hsub hcl
  set i := continuous_inclusion (tetrahedraSpace_subset (c := banded P bands) (L := L)
    (exists_superset_banded (e := (P.1, L)) hsub))
  have key : ∀ γ : Path (labelVertex ha) (labelVertex hb'),
      τ.toFun (γ.map i) = (labelTransport (P.1, L)).toFun γ := by
    intro γ
    obtain ⟨l, hl, hlv⟩ := exists_walk_of_path γ
    obtain ⟨η, hη⟩ := exists_walkPath hl
    have hstep : ∀ x y (hxy : SameMember (P.1, L) x y),
        (τ.comap ⟨_, i⟩).toFun (stepPath hxy) = stepVal (P.1, L) x y := fun x y hxy => by
      obtain ⟨hx, hy, m, hm, hxm, hym⟩ := id hxy
      exact hτ x y ⟨hx, hy, m, List.mem_append_left _ (hsub m hm), hxm, hym⟩ hxy
    have hhom : γ.Homotopic η := homotopic_iff_labelTransport.2
      (hlv.trans (hη (labelTransport (P.1, L)) _ fun _ _ h => labelTransport_stepPath h).symm)
    exact (τ.map_homotopic (hhom.map ⟨_, i⟩)).trans
      ((hη (τ.comap ⟨_, i⟩) _ hstep).trans hlv.symm)
  rw [homotopic_iff_labelTransport, ← key γ, ← key δ, τ.map_homotopic h]

end LowDimensionalTopology.DiscDatum

end
