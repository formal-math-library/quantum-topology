/-
Surgery along a finite family of disjoint spheres.
-/
import Canon.NormalSurfaces.Crushing.Proofs.SurgeryFamily.Basic

/-!
# Surgery along a family of spheres

A surgery along finitely many disjoint bicollared spheres cuts at all of them and closes every new
end by a point.  All components of a space are three-spheres exactly when this holds after such a
surgery and each of the spheres separates the ends of its bicollar.

## Main results

* `NormalSurfaces.FamilySurgery.exists_undo_last`: undoing the surgery at one sphere.
* `NormalSurfaces.FamilySurgery.isSphereUnion_iff`.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace NormalSurfaces

variable {W V : Type} [TopologicalSpace W] [TopologicalSpace V]

/-- A space covered by two second countable open parts is second countable. -/
private theorem secondCountableTopology_of_cover {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] {f : X → W}
    {g : Y → W} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hcov : range f ∪ range g = univ) : SecondCountableTopology W := by
  let U : Bool → Set W := fun b => cond b (range f) (range g)
  have : ∀ b, SecondCountableTopology (U b) := by
    rintro (_ | _)
    · exact hg.isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
    · exact hf.isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (by rintro (_ | _); exacts [hg.isOpen_range, hf.isOpen_range])
    (eq_univ_of_forall fun z => by
      rcases hcov.ge (mem_univ z) with h | h
      exacts [mem_iUnion.2 ⟨true, h⟩, mem_iUnion.2 ⟨false, h⟩])

namespace FamilySurgery

variable {ι : Type} (s : FamilySurgery ι W V)

section Undo

variable {k : ℕ} (s : FamilySurgery (Fin (k + 1)) W V) [T2Space V]

/-- The end of a family surgery without the two centres of the last sphere. -/
private def lastComplement : Set V :=
  {s.cap (Fin.last k) true 0, s.cap (Fin.last k) false 0}ᶜ

/-- The two centres of the last sphere form a closed set. -/
private theorem isOpen_lastComplement : IsOpen (lastComplement s) :=
  (Set.toFinite _).isClosed.isOpen_compl

omit [T2Space V] in
/-- Off all centres one is off those of the last sphere. -/
private theorem mem_lastComplement {y : V} (hy : y ∉ s.centres) : y ∈ lastComplement s :=
  fun h => hy (by
    rcases h with rfl | rfl
    exacts [⟨(Fin.last k, true), rfl⟩, ⟨(Fin.last k, false), rfl⟩])

/-- The middle spheres other than the last. -/
private def restMiddles : Set W :=
  ⋃ i : Fin k, range fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => s.c i.castSucc (v, 0)

omit [T2Space V] in
/-- Off the other middle spheres are the points off all of them and those of the last bicollar. -/
private theorem compl_restMiddles :
    (restMiddles s)ᶜ = s.middlesᶜ ∪ range (s.c (Fin.last k)) := by
  ext x
  constructor
  · intro hx
    by_cases hxm : x ∈ s.middles
    · obtain ⟨i, w, hw⟩ := mem_iUnion.1 hxm
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact (hx (mem_iUnion.2 ⟨j, w, hw⟩)).elim
      · exact .inr ⟨(w, 0), hw⟩
    · exact .inl hxm
  · rintro (hx | hx) hxM
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxM
      exact hx (mem_iUnion.2 ⟨i.castSucc, hi⟩)
    · obtain ⟨i, w, hw⟩ := mem_iUnion.1 hxM
      exact disjoint_left.1 (s.disjoint_c i.castSucc _ i.castSucc_ne_last) ⟨_, hw⟩ hx

variable [T2Space W] [LocallyConnectedSpace V] [CompactSpace V] [SecondCountableTopology V]
  [LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)]

omit [LocallyConnectedSpace V] [SecondCountableTopology V] [T2Space W]
  [LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)] in
/-- A space glued from the end without the last centres and the last bicollar is compact. -/
private theorem compactSpace_glued {Z : Type} [TopologicalSpace Z] {f : lastComplement s → Z}
    {g : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → Z} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (hcov : range f ∪ range g = univ)
    (hglue : ∀ (v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (t : ℝ)
      (h : s.map (s.c (Fin.last k) (v, t)) ∈ lastComplement s), t ≠ 0 →
      f ⟨_, h⟩ = g (v, t)) : CompactSpace Z := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := isCompact_iff_compactSpace.1
      (isCompact_sphere _ _)
  set l := Fin.last k
  let B : Set V := s.cap l true '' ball 0 1 ∪ s.cap l false '' ball 0 1
  have hB : IsClosed Bᶜ :=
    (((s.isOpenEmbedding_cap l true).isOpenMap _ isOpen_ball).union
      ((s.isOpenEmbedding_cap l false).isOpenMap _ isOpen_ball)).isClosed_compl
  have hK : IsCompact (Subtype.val ⁻¹' Bᶜ : Set (lastComplement s)) := by
    rw [(isOpen_lastComplement s).isOpenEmbedding_subtypeVal.isEmbedding.isCompact_iff,
      Subtype.image_preimage_coe, inter_eq_self_of_subset_right]
    · exact hB.isCompact
    · rintro x hx (rfl | rfl)
      exacts [hx (.inl ⟨0, mem_ball_self one_pos, rfl⟩), hx (.inr ⟨0, mem_ball_self one_pos, rfl⟩)]
  refine ⟨?_⟩
  rw [show (univ : Set Z) = f '' (Subtype.val ⁻¹' Bᶜ) ∪ g '' univ ×ˢ Icc (-1) 1 from ?_]
  · exact (hK.image hf.continuous).union ((isCompact_univ.prod isCompact_Icc).image hg.continuous)
  refine (eq_univ_of_forall fun z => ?_).symm
  rcases hcov.ge (mem_univ z) with ⟨⟨y, hy⟩, rfl⟩ | ⟨⟨v, t⟩, rfl⟩
  · by_cases ha : y ∈ B
    · refine .inr ?_
      obtain ⟨b, z, hz, rfl⟩ : ∃ b, ∃ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, s.cap l b z = y
          := by
        rcases ha with ⟨z, hz, h⟩ | ⟨z, hz, h⟩
        exacts [⟨true, z, hz, h⟩, ⟨false, z, hz, h⟩]
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact hy (by cases b <;> simp [l])
      obtain ⟨⟨v, t⟩, ht, hq, hqn⟩ := s.exists_map_c_eq_cap l b hz0
      refine ⟨(v, t), ⟨trivial, abs_le.1 (hqn.le.trans (mem_ball_zero_iff.1 hz).le)⟩, ?_⟩
      rw [← hglue v t (hq ▸ hy) ht]
      exact congrArg f (Subtype.ext hq)
    · exact .inl ⟨⟨y, hy⟩, ha, rfl⟩
  · by_cases ht : |t| ≤ 1
    · exact .inr ⟨(v, t), ⟨trivial, abs_le.1 ht⟩, rfl⟩
    · have ht0 : t ≠ 0 := fun h => ht (by simp [h])
      have hx : s.c l (v, t) ∉ s.middles := mt s.c_mem_middles_iff.1 ht0
      refine .inl ⟨⟨_, mem_lastComplement s (s.map_notMem_centres hx)⟩, ?_, hglue v t _ ht0⟩
      have hne : ∀ b, s.map (s.c l (v, t)) ∉ s.cap l b '' ball 0 1 := by
        rintro b ⟨z, hz, hza⟩
        rcases eq_or_ne z 0 with rfl | hz0
        · exact s.map_notMem_centres hx ⟨(l, b), hza⟩
        obtain ⟨⟨w, u⟩, hu, hq, hqn⟩ := s.exists_map_c_eq_cap l b hz0
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((s.isOpenEmbedding_c l).injective
          (s.injOn_map (mt s.c_mem_middles_iff.1 hu) hx (hq.trans hza)))
        exact ht (hqn.le.trans (mem_ball_zero_iff.1 hz).le)
      exact fun h => h.elim (hne true) (hne false)

/-- **The last sphere glued back**: the end without the centres of the last sphere and the
bicollar of this sphere, glued where they are identified. -/
private theorem exists_gluedAtLast :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (f : lastComplement s → Z)
      (g : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → Z),
      IsOpenEmbedding f ∧ IsOpenEmbedding g ∧ range f ∪ range g = univ ∧
      (∀ (v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (t : ℝ)
        (h : s.map (s.c (Fin.last k) (v, t)) ∈ lastComplement s), t ≠ 0 →
        f ⟨_, h⟩ = g (v, t)) ∧
      (∀ a b, f a = g b → b.2 ≠ 0 ∧ (a : V) = s.map (s.c (Fin.last k) b)) ∧
      CompactSpace Z ∧ T2Space Z ∧ SecondCountableTopology Z ∧ LocallyConnectedSpace Z := by
  classical
  set l := Fin.last k
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := isCompact_iff_compactSpace.1
      (isCompact_sphere _ _)
  let X : Set V := lastComplement s
  have hoff : ∀ {y}, y ∉ s.centres → y ∈ X := fun h => mem_lastComplement s h
  have hX : IsOpen X := isOpen_lastComplement s
  let O : Set ((sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ) := {q | q.2 ≠ 0}
  have hO : IsOpen O := isOpen_ne.preimage continuous_snd
  have hcO : ∀ q : O, s.c l q.1 ∈ s.middlesᶜ := fun q => mt s.c_mem_middles_iff.1 q.2
  let p : O → X := fun q => ⟨s.map (s.c l q.1), hoff (s.map_notMem_centres (hcO q))⟩
  have hp : IsOpenEmbedding p := by
    refine IsOpenEmbedding.of_comp p hX.isOpenEmbedding_subtypeVal ?_
    refine s.isOpenEmbedding_map.comp (IsOpenEmbedding.of_comp
      (fun q : O => (⟨s.c l q.1, hcO q⟩ : (s.middlesᶜ : Set W)))
      s.isClosed_middles.isOpen_compl.isOpenEmbedding_subtypeVal ?_)
    exact (s.isOpenEmbedding_c l).comp hO.isOpenEmbedding_subtypeVal
  have hpmem : ∀ b (z : (EuclideanSpace ℝ (Fin 3))), z ≠ 0 → ∃ q : O, (p q : V) = s.cap l b z :=
    fun b z hz => by
      obtain ⟨q, hq, he, -⟩ := s.exists_map_c_eq_cap l b hz
      exact ⟨⟨q, hq⟩, he⟩
  let near : Set V := s.cap l true '' closedBall 0 1 ∪ s.cap l false '' closedBall 0 1
  have hnear : IsClosed near :=
    (((isCompact_closedBall 0 1).image (s.isOpenEmbedding_cap l true).continuous).union
      ((isCompact_closedBall 0 1).image (s.isOpenEmbedding_cap l false).continuous)).isClosed
  obtain ⟨Z, _, f, g, hf, hg, hcov, hT2, hfg⟩ := KneserMilnor.exists_glued hp
    hO.isOpenEmbedding_subtypeVal fun a ha b hb => by
      have hb0 : b.2 = 0 := by
        by_contra h
        exact hb ⟨⟨b, h⟩, rfl⟩
      refine ⟨Subtype.val ⁻¹' nearᶜ, ((hnear.isOpen_compl.preimage
        continuous_subtype_val).mem_nhds ?_), {q | |q.2| < 1},
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
          (by simp [hb0]), fun q hq hq' => hq ?_⟩
      · rintro (⟨z, -, hz⟩ | ⟨z, -, hz⟩) <;> rcases eq_or_ne z 0 with rfl | hz0
        · exact a.2 (.inl hz.symm)
        · obtain ⟨q, hq⟩ := hpmem true z hz0
          exact ha ⟨q, Subtype.ext (hq.trans hz)⟩
        · exact a.2 (.inr hz.symm)
        · obtain ⟨q, hq⟩ := hpmem false z hz0
          exact ha ⟨q, Subtype.ext (hq.trans hz)⟩
      · obtain ⟨⟨v, t⟩, ht⟩ := q
        have ht1 : |t| < 1 := hq'
        rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h | h
        · refine .inr ⟨(-t) • (v : (EuclideanSpace ℝ (Fin 3))), ?_, (s.map_neg l v t h).symm⟩
          simpa [mem_closedBall_zero_iff, norm_smul] using ht1.le
        · refine .inl ⟨t • (v : (EuclideanSpace ℝ (Fin 3))), ?_, (s.map_pos l v t h).symm⟩
          simpa [mem_closedBall_zero_iff, norm_smul] using ht1.le
  obtain ⟨v₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : Nonempty Z := ⟨g (v₀, 0)⟩
  have hmeet : ∀ a b, f a = g b → b.2 ≠ 0 ∧ (a : V) = s.map (s.c l b) := by
    intro a b h
    obtain ⟨q, rfl, rfl⟩ := (hfg a b).1 h
    exact ⟨q.2, rfl⟩
  have : LocallyConnectedSpace X := hX.locallyConnectedSpace
  have hglue : ∀ (v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (t : ℝ)
      (h : s.map (s.c l (v, t)) ∈ lastComplement s), t ≠ 0 → f ⟨_, h⟩ = g (v, t) :=
    fun v t h ht => (hfg _ _).2 ⟨⟨(v, t), ht⟩, rfl, rfl⟩
  exact ⟨Z, inferInstance, f, g, hf, hg, hcov, hglue, hmeet,
    compactSpace_glued s hf hg hcov hglue, hT2, secondCountableTopology_of_cover hf hg hcov,
    locallyConnectedSpace_of_cover hf hg hcov⟩

variable {s} {Z : Type} [TopologicalSpace Z] {f : lastComplement s → Z}
  {g : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ → Z}
  (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (hcov : range f ∪ range g = univ)
  (hglue : ∀ (v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (t : ℝ)
    (h : s.map (s.c (Fin.last k) (v, t)) ∈ lastComplement s), t ≠ 0 →
    f ⟨_, h⟩ = g (v, t))
  (hmeet : ∀ a b, f a = g b → b.2 ≠ 0 ∧ (a : V) = s.map (s.c (Fin.last k) b))
include hf hg hcov hglue hmeet

omit [T2Space W] [LocallyConnectedSpace V] [CompactSpace V] [SecondCountableTopology V]
  [LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)] in
/-- From the glued space the surgery at the last sphere leads to the end. -/
private theorem exists_sphereSurgery_last :
    ∃ u : SphereSurgery Z V,
      u.top 0 = s.cap (Fin.last k) true 0 ∧ u.bottom 0 = s.cap (Fin.last k) false 0 := by
  classical
  set l := Fin.last k
  let X : Set V := lastComplement s
  have hX : IsOpen X := isOpen_lastComplement s
  have hoff : ∀ {y}, y ∉ s.centres → y ∈ X := fun h => mem_lastComplement s h
  let inv : Z → V := fun z => if h : z ∈ range f then (h.choose : V) else s.cap l true 0
  have hinv : ∀ a, inv (f a) = a := fun a => by
    have h : f a ∈ range f := mem_range_self a
    simp only [inv, dif_pos h]
    exact congrArg Subtype.val (hf.injective h.choose_spec)
  have hrange : range f = (range fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => g (v, 0))ᶜ :=
      by
    ext z
    constructor
    · rintro ⟨a, rfl⟩ ⟨v, hv⟩
      exact (hmeet a (v, 0) hv.symm).1 rfl
    · intro hz
      rcases hcov.ge (mem_univ z) with h | ⟨⟨v, t⟩, rfl⟩
      · exact h
      · have ht : t ≠ 0 := fun h => hz ⟨v, by rw [h]⟩
        exact ⟨⟨_, hoff (s.map_notMem_centres (mt s.c_mem_middles_iff.1 ht))⟩, hglue v t _ ht⟩
  let u : SphereSurgery Z V :=
    { c := g
      top := s.cap l true
      bottom := s.cap l false
      map := inv
      isOpenEmbedding_c := hg
      isOpenEmbedding_top := s.isOpenEmbedding_cap l true
      isOpenEmbedding_bottom := s.isOpenEmbedding_cap l false
      top_ne_bottom := fun hne => Bool.noConfusion
        (congrArg Prod.snd (@s.injective_centre (l, true) (l, false) hne))
      isOpenEmbedding_map := by
        rw [← hrange, show (range f).domRestrict inv =
          Subtype.val ∘ hf.isEmbedding.toHomeomorph.symm from ?_]
        · exact hX.isOpenEmbedding_subtypeVal.comp (Homeomorph.isOpenEmbedding _)
        funext ⟨_, a, rfl⟩
        show inv (f a) = _
        rw [hinv]
        exact (congrArg Subtype.val (hf.isEmbedding.toHomeomorph.symm_apply_apply a)).symm
      image_map := by
        rw [← hrange, ← range_comp, show inv ∘ f = Subtype.val from funext hinv,
          Subtype.range_coe]
        rfl
      map_pos := fun v t ht => by
        rw [← hglue v t (hoff (s.map_notMem_centres (mt s.c_mem_middles_iff.1 ht.ne'))) ht.ne',
          hinv]
        exact s.map_pos l v t ht
      map_neg := fun v t ht => by
        rw [← hglue v t (hoff (s.map_notMem_centres (mt s.c_mem_middles_iff.1 ht.ne))) ht.ne,
          hinv]
        exact s.map_neg l v t ht }
  exact ⟨u, rfl, rfl⟩

omit [LocallyConnectedSpace V] [CompactSpace V] [SecondCountableTopology V]
  [LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)] hcov hglue in
/-- A map to the glued space that agrees with both parts identifies the complement of the other
spheres with an open set. -/
private theorem isOpenEmbedding_rest {m : W → Z}
    (hmc : ∀ q, m (s.c (Fin.last k) q) = g q)
    (hmout : ∀ x ∉ s.middles, ∀ h : s.map x ∈ lastComplement s, m x = f ⟨_, h⟩) :
    IsOpenEmbedding ((restMiddles s)ᶜ.domRestrict m) := by
  set l := Fin.last k
  have hX : IsOpen (lastComplement s) := isOpen_lastComplement s
  have hout : ∀ x (hx : x ∉ s.middles),
      m x = f ⟨_, mem_lastComplement s (s.map_notMem_centres hx)⟩ := fun x hx => hmout x hx _
  have hMc : IsClosed (restMiddles s) := isClosed_iUnion_of_finite fun i =>
    (KneserMilnor.isCompact_range_middle (s.isOpenEmbedding_c _).continuous).isClosed
  let σ : (s.middlesᶜ : Set W) → lastComplement s := fun x =>
    ⟨s.map x, mem_lastComplement s (s.map_notMem_centres x.2)⟩
  have hσ : IsOpenEmbedding σ :=
    IsOpenEmbedding.of_comp σ hX.isOpenEmbedding_subtypeVal s.isOpenEmbedding_map
  have hval := s.isClosed_middles.isOpen_compl.isOpenEmbedding_subtypeVal
  have hmσ : ∀ x : (s.middlesᶜ : Set W), m x = f (σ x) := fun x => hout x x.2
  refine KneserMilnor.isOpenEmbedding_domRestrict hMc.isOpen_compl ?_ ?_ fun T hT hTo => ?_
  · rw [compl_restMiddles s]
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    rcases hx with hx | ⟨q, rfl⟩
    · exact (hval.continuousAt_iff (x := ⟨x, hx⟩)).1
        ((hf.comp hσ).continuous.continuousAt.congr (.of_forall fun y => (hmσ y).symm))
    · rw [← (s.isOpenEmbedding_c l).continuousAt_iff]
      exact hg.continuous.continuousAt.congr (.of_forall fun q => (hmc q).symm)
  · rw [compl_restMiddles s]
    have hkey : ∀ x, x ∉ s.middles → ∀ q, m x = g q → x = s.c l q := fun x hx q h => by
      rw [hout x hx] at h
      obtain ⟨ht, h⟩ := hmeet _ _ h
      exact s.injOn_map hx (mt s.c_mem_middles_iff.1 ht) h
    rintro x (hx | ⟨q, rfl⟩) y (hy | ⟨q', rfl⟩) h
    · rw [hout x hx, hout y hy] at h
      exact s.injOn_map hx hy (congrArg Subtype.val (hf.injective h))
    · exact hkey x hx q' (h.trans (hmc q'))
    · exact (hkey y hy q (h.symm.trans (hmc q))).symm
    · rw [hmc, hmc] at h
      rw [hg.injective h]
  · have himg : m '' T = (f ∘ σ) '' (Subtype.val ⁻¹' T) ∪ g '' (s.c l ⁻¹' T) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases (compl_restMiddles s).subset (hT hx) with h | ⟨q, rfl⟩
        · exact .inl ⟨⟨x, h⟩, hx, (hmσ ⟨x, h⟩).symm⟩
        · exact .inr ⟨q, hx, (hmc q).symm⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨q, hq, rfl⟩)
        exacts [⟨x, hx, hmσ x⟩, ⟨_, hq, hmc q⟩]
    rw [himg]
    exact ((hf.comp hσ).isOpenMap _ (hTo.preimage continuous_subtype_val)).union
      (hg.isOpenMap _ (hTo.preimage (s.isOpenEmbedding_c l).continuous))

omit [LocallyConnectedSpace V] [CompactSpace V] [SecondCountableTopology V]
  [LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)] in
/-- To the glued space leads the surgery at the other spheres. -/
private theorem exists_familySurgery_rest :
    ∃ r : FamilySurgery (Fin k) W Z, ∀ i, r.c i = s.c i.castSucc := by
  classical
  set l := Fin.last k
  let X : Set V := lastComplement s
  have hX : IsOpen X := isOpen_lastComplement s
  have hoff : ∀ {y}, y ∉ s.centres → y ∈ X := fun h => mem_lastComplement s h
  obtain ⟨v₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  set M : Set W := restMiddles s
  let fv : V → Z := fun y => if h : y ∈ X then f ⟨y, h⟩ else g (v₀, 0)
  have hfv : ∀ y (h : y ∈ X), fv y = f ⟨y, h⟩ := fun y h => dif_pos h
  let m : W → Z := extend (s.c l) g fun x => fv (s.map x)
  have hmc : ∀ q, m (s.c l q) = g q := fun q => (s.isOpenEmbedding_c l).injective.extend_apply _ _ q
  have hmout : ∀ x ∉ s.middles, m x = fv (s.map x) := by
    intro x hx
    by_cases h : x ∈ range (s.c l)
    · obtain ⟨⟨v, t⟩, rfl⟩ := h
      have ht : t ≠ 0 := fun h0 => hx (s.c_mem_middles_iff.2 h0)
      rw [hmc, hfv _ (hoff (s.map_notMem_centres hx)), hglue v t _ ht]
    · exact extend_apply' _ _ _ (by simpa [mem_range] using h)
  have hMcompl : Mᶜ = s.middlesᶜ ∪ range (s.c l) := compl_restMiddles s
  have hmo : IsOpenEmbedding (Mᶜ.domRestrict m) :=
    isOpenEmbedding_rest hf hg hmeet hmc fun x hx h => (hmout x hx).trans (hfv _ h)
  have hcapX : ∀ (i : Fin k) b (z : (EuclideanSpace ℝ (Fin 3))), s.cap i.castSucc b z ∈ X := fun i b
      z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rintro (h | h) <;>
        exact i.castSucc_ne_last (congrArg Prod.fst (s.injective_centre
          (a₁ := (i.castSucc, b)) (a₂ := (l, _)) h))
    · exact hoff (s.cap_notMem_centres hz)
  let r : FamilySurgery (Fin k) W Z :=
    { c := fun i => s.c i.castSucc
      cap := fun i b z => f ⟨s.cap i.castSucc b z, hcapX i b z⟩
      map := m
      isOpenEmbedding_c := fun i => s.isOpenEmbedding_c _
      disjoint_c := fun i j h => s.disjoint_c _ _ fun e => h (Fin.castSucc_injective _ e)
      isOpenEmbedding_cap := fun i b => hf.comp
        (IsOpenEmbedding.of_comp _ hX.isOpenEmbedding_subtypeVal (s.isOpenEmbedding_cap _ b))
      injective_centre := fun ⟨i, b⟩ ⟨j, b'⟩ h => by
        have := s.injective_centre (a₁ := (i.castSucc, b)) (a₂ := (j.castSucc, b'))
          (congrArg Subtype.val (hf.injective h))
        simpa using this
      isOpenEmbedding_map := hmo
      image_map := by
        rw [show (⋃ i : Fin k, range fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => s.c
            i.castSucc (v, 0)) = M from rfl]
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩ ⟨⟨i, b⟩, h⟩
          rcases hMcompl.subset hx with hx' | ⟨q, rfl⟩
          · rw [hmout x hx', hfv _ (hoff (s.map_notMem_centres hx'))] at h
            exact s.map_notMem_centres hx'
              ⟨(i.castSucc, b), congrArg Subtype.val (hf.injective h)⟩
          · rw [hmc] at h
            obtain ⟨ht, h⟩ := hmeet _ _ h
            exact s.map_notMem_centres (mt s.c_mem_middles_iff.1 ht) ⟨(i.castSucc, b), h⟩
        · intro hz
          rcases hcov.ge (mem_univ z) with ⟨a, rfl⟩ | ⟨q, rfl⟩
          · have ha : (a : V) ∉ s.centres := by
              rintro ⟨⟨i, b⟩, h⟩
              rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
              · exact hz ⟨(j, b), congrArg f (Subtype.ext h)⟩
              · exact a.2 (h ▸ by cases b <;> simp)
            obtain ⟨x, hx, hxa⟩ := s.image_map.superset (show (a : V) ∈ s.centresᶜ from ha)
            exact ⟨x, hMcompl.superset (.inl hx),
              by rw [hmout x hx, hxa, hfv _ a.2]⟩
          · exact ⟨s.c l q, hMcompl.superset (.inr (mem_range_self q)), hmc q⟩
      map_pos := fun i v t ht => by
        have hnm : s.c i.castSucc (v, t) ∉ s.middles := mt s.c_mem_middles_iff.1 ht.ne'
        rw [hmout _ hnm, hfv _ (hoff (s.map_notMem_centres hnm))]
        exact congrArg f (Subtype.ext (s.map_pos _ v t ht))
      map_neg := fun i v t ht => by
        have hnm : s.c i.castSucc (v, t) ∉ s.middles := mt s.c_mem_middles_iff.1 ht.ne
        rw [hmout _ hnm, hfv _ (hoff (s.map_notMem_centres hnm))]
        exact congrArg f (Subtype.ext (s.map_neg _ v t ht)) }
  exact ⟨r, fun _ => rfl⟩

end Undo

/-- **The surgery at all spheres but the last.**  Undoing the surgery at the last sphere gives a
space from which the last surgery leads to the end. -/
theorem exists_undo_last {k : ℕ} (s : FamilySurgery (Fin (k + 1)) W V) [T2Space W]
    [CompactSpace V] [T2Space V] [SecondCountableTopology V] [LocallyConnectedSpace V]
    [LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)] :
    ∃ (Z : Type) (_ : TopologicalSpace Z), CompactSpace Z ∧ T2Space Z ∧
      SecondCountableTopology Z ∧ LocallyConnectedSpace Z ∧
      (∃ r : FamilySurgery (Fin k) W Z, ∀ i, r.c i = s.c i.castSucc) ∧
      ∃ u : SphereSurgery Z V,
        u.top 0 = s.cap (Fin.last k) true 0 ∧ u.bottom 0 = s.cap (Fin.last k) false 0 := by
  obtain ⟨Z, _, f, g, hf, hg, hcov, hglue, hmeet, hc, ht, hs, hl⟩ := exists_gluedAtLast s
  exact ⟨Z, inferInstance, hc, ht, hs, hl, exists_familySurgery_rest hf hg hcov hglue hmeet,
    exists_sphereSurgery_last hf hg hcov hglue hmeet⟩

/-- The surgery with the spheres numbered anew. -/
def reindex {κ : Type} (e : κ ≃ ι) : FamilySurgery κ W V where
  c i := s.c (e i)
  cap i := s.cap (e i)
  map := s.map
  isOpenEmbedding_c i := s.isOpenEmbedding_c (e i)
  disjoint_c i j h := s.disjoint_c _ _ fun hij => h (e.injective hij)
  isOpenEmbedding_cap i := s.isOpenEmbedding_cap (e i)
  injective_centre := s.injective_centre.comp (e.injective.prodMap injective_id)
  isOpenEmbedding_map := by
    rw [e.surjective.iUnion_comp fun j => range fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =>
        s.c j (v, 0)]
    exact s.isOpenEmbedding_map
  image_map := by
    rw [e.surjective.iUnion_comp fun j => range fun v : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =>
        s.c j (v, 0), s.image_map]
    exact congrArg compl
      ((e.surjective.prodMap surjective_id).range_comp fun q : ι × Bool => s.cap q.1 q.2 0).symm
  map_pos i := s.map_pos (e i)
  map_neg i := s.map_neg (e i)

/-- **Recognition of three-spheres by a surgery along a family of spheres.** -/
theorem isSphereUnion_iff [Finite ι] [CompactSpace W] [T2Space W] [SecondCountableTopology W]
    [LocallyConnectedSpace W] [CompactSpace V] [T2Space V] [SecondCountableTopology V]
    [LocallyConnectedSpace V] :
    IsSphereUnion W ↔ IsSphereUnion V ∧ ∀ i, IsSeparatingBicollar (s.c i) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  suffices h : ∀ (k : ℕ) (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V]
      [SecondCountableTopology V] [LocallyConnectedSpace V] (s : FamilySurgery (Fin k) W V),
      IsSphereUnion W ↔ IsSphereUnion V ∧ ∀ i, IsSeparatingBicollar (s.c i) by
    rw [h k V (s.reindex e.symm)]
    exact and_congr_right fun _ => ⟨fun h i => by simpa [reindex] using h (e i), fun h i => h _⟩
  intro k
  induction k with
  | zero =>
    intro V _ _ _ _ _ s
    simpa using s.isSphereUnion_iff_of_isEmpty
  | succ k ih =>
    intro V _ _ _ _ _ s
    obtain ⟨Z, _, _, _, _, _, ⟨r, hr⟩, u, ht, hb⟩ := s.exists_undo_last
    refine ⟨fun hW => ⟨(u.isSphereUnion_iff.1 ((ih Z r).1 hW).1).1,
      fun i => hW.isSeparatingBicollar (s.isOpenEmbedding_c i)⟩, fun ⟨hV, hsep⟩ => ?_⟩
    refine (ih Z r).2 ⟨u.isSphereUnion_iff.2 ⟨hV, ?_⟩, fun i => by rw [hr]; exact hsep _⟩
    rw [ht, hb]
    exact s.connectedComponent_cap_ne hV (hsep _)

end FamilySurgery

end NormalSurfaces
