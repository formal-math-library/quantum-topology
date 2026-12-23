import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CuttingMap
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.FaceScaling
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement

/-!
# The cutting map of a system of slabs

The complement of the open slabs is a ball. Each half slab is pressed into the cone of this ball
over its face, and so the ball maps onto the whole space, the inner half of each face onto the
middle disc of the slab.

## Main results

* `SlabsInBody.nonempty_cuttingMap`.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ} {e : Fin m → Slab → X}
  {U F : Set X} {c : Fin m → Set X}


/-- A place in the interval beside a face, from the height over the face. -/
theorem faceLevel_mul_mem (b : Bool) : ∀ t ∈ Icc (1 : ℝ) 2,
    (faceLevel b : ℝ) * (2 - t) ∈ Icc (-1 : ℝ) 1 := fun t ht => abs_le.1 (by
  rw [abs_mul, abs_faceLevel, one_mul, abs_of_nonneg (by linarith [ht.2])]
  linarith [ht.1])

/-- Half of a point of the disc is in the disc. -/
theorem half_smul_mem : ∀ z ∈ closedBall (0 : E2) 1, (1 / 2 : ℝ) • z ∈ closedBall (0 : E2) 1 :=
  fun z hz => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 hz, norm_nonneg z]

/-- A point over the face is in the domain of its cone. -/
theorem mk_one_mem_prod {z : E2} (hz : z ∈ closedBall (0 : E2) 1) :
    ((z, 1) : E2 × ℝ) ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 :=
  mk_mem_prod hz (right_mem_Icc.2 zero_le_one)

/-- The ball which is the complement of the open slabs, with the faces in its sphere. -/
structure FacedBall (e : Fin m → Slab → X) (U F : Set X) where
  /-- The parametrisation. -/
  map : E3 → X
  /-- The faces. -/
  face : Fin m × Bool → E2 → E3
  continuousOn_map : ContinuousOn map (closedBall 0 1)
  injOn_map : InjOn map (closedBall 0 1)
  mapsTo_map : MapsTo map (closedBall 0 1) (slabComplement e U)
  surjOn_map : SurjOn map (closedBall 0 1) (slabComplement e U)
  norm_eq_one_of_map_mem : ∀ {v}, v ∈ closedBall (0 : E3) 1 → map v ∈ F → ‖v‖ = 1
  continuousOn_face : ∀ p, ContinuousOn (face p) (closedBall 0 1)
  norm_face : ∀ p, ∀ z ∈ closedBall (0 : E2) 1, ‖face p z‖ = 1
  map_face : ∀ p z (hz : z ∈ closedBall (0 : E2) 1), map (face p z) = slabFace e p ⟨z, hz⟩
  mem_or_exists_face : ∀ u ∈ sphere (0 : E3) 1,
    (u ∈ sphere (0 : E3) 1 ∧ map u ∈ F) ∨ ∃ p, ∃ z ∈ closedBall (0 : E2) 1, u = face p z

/-- The complement of the slabs gives a faced ball. -/
theorem SlabsInBody.nonempty_facedBall (h : SlabsInBody e U F) (hne : U.Nonempty)
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    (hconn : IsPreconnected (F \ ⋃ i, c i))
    (hc : ∀ i, e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i) :
    Nonempty (FacedBall e U F) := by
  classical
  obtain ⟨x₀, hK, ⟨ψ₀⟩⟩ := h.nonempty_homeomorph_slabComplement hne hball hconn hc
  have hslab := h.isEmbedding
  have hdisj := h.disjoint
  have hFC : ∀ p z, slabFace e p z ∈ connectedComponentIn (slabComplement e U) x₀ := fun p z =>
    hK.ge (slabFace_mem_slabComplement hslab h.range_subset hdisj p z)
  -- the ball, into `U`
  set φ : E3 → X := fun v => if hv : v ∈ closedBall (0 : E3) 1 then ψ₀.symm ⟨v, hv⟩ else x₀
  have hφ : ∀ v (hv : v ∈ closedBall (0 : E3) 1), φ v = ψ₀.symm ⟨v, hv⟩ := fun v hv => dif_pos hv
  have hφc : ContinuousOn φ (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (closedBall (0 : E3) 1).domRestrict φ = fun v => (ψ₀.symm v : X) from
        funext fun v => hφ v v.2]
    exact continuous_subtype_val.comp ψ₀.symm.continuous
  have hφC : ∀ v ∈ closedBall (0 : E3) 1, φ v ∈ slabComplement e U := fun v hv => by
    rw [hφ v hv]
    exact connectedComponentIn_subset _ _ (ψ₀.symm ⟨v, hv⟩).2
  have hφi : InjOn φ (closedBall 0 1) := fun v hv w hw hvw => by
    rw [hφ v hv, hφ w hw] at hvw
    exact congrArg Subtype.val (ψ₀.symm.injective (Subtype.ext hvw))
  have hφs : ∀ v ∈ closedBall (0 : E3) 1,
      ‖v‖ = 1 ↔ φ v ∈ F ∨ ∃ p, φ v ∈ range (slabFace e p) := fun v hv => by
    have := h.norm_apply_eq_one_iff ψ₀ (ψ₀.symm ⟨v, hv⟩)
    rw [ψ₀.apply_symm_apply, ← hφ v hv] at this
    exact this
  -- the faces, in the sphere
  set Fd : Fin m × Bool → E2 → E3 := fun p z =>
    if hz : z ∈ closedBall (0 : E2) 1 then ψ₀ ⟨slabFace e p ⟨z, hz⟩, hFC p _⟩ else 0
  have hFd : ∀ p z (hz : z ∈ closedBall (0 : E2) 1),
      Fd p z = ψ₀ ⟨slabFace e p ⟨z, hz⟩, hFC p _⟩ := fun p z hz => dif_pos hz
  have hFdb : ∀ p, MapsTo (Fd p) (closedBall 0 1) (closedBall 0 1) := fun p z hz => by
    rw [hFd p z hz]; exact (ψ₀ _).2
  have hFdc : ∀ p, ContinuousOn (Fd p) (closedBall 0 1) := fun p => by
    rw [continuousOn_iff_continuous_domRestrict,
      show (closedBall (0 : E2) 1).domRestrict (Fd p) =
          fun z => (ψ₀ ⟨slabFace e p z, hFC p z⟩ : E3) from funext fun z => hFd p z z.2]
    exact continuous_subtype_val.comp (ψ₀.continuous.comp
      (((hslab p.1).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _))
  have hφFd : ∀ p z (hz : z ∈ closedBall (0 : E2) 1), φ (Fd p z) = slabFace e p ⟨z, hz⟩ :=
    fun p z hz => by
      rw [hφ _ (hFdb p hz)]
      simp only [hFd p z hz, Subtype.coe_eta, ψ₀.symm_apply_apply]
  have hFdn : ∀ p, ∀ z ∈ closedBall (0 : E2) 1, ‖Fd p z‖ = 1 := fun p z hz =>
    (hφs _ (hFdb p hz)).2 (.inr ⟨p, hφFd p z hz ▸ mem_range_self _⟩)
  have hFdF : ∀ p, ∀ z ∈ closedBall (0 : E2) 1, φ (Fd p z) ∈ F ↔ ‖z‖ = 1 := fun p z hz => by
    rw [hφFd p z hz]; exact h.mem_iff _ _
  have hFdi : ∀ {p q z w}, z ∈ closedBall (0 : E2) 1 → w ∈ closedBall (0 : E2) 1 →
      Fd p z = Fd q w → p = q ∧ z = w := by
    intro p q z w hz hw hzw
    have h1 := congrArg φ hzw
    rw [hφFd p z hz, hφFd q w hw] at h1
    obtain ⟨h2, h3⟩ := slabFace_injective hslab hdisj h1
    exact ⟨h2, congrArg Subtype.val h3⟩
  refine ⟨⟨φ, Fd, hφc, hφi, fun v hv => hφC v hv, fun x hx => ?_,
    fun hv hF => (hφs _ hv).2 (.inl hF), hFdc, hFdn, hφFd, fun u hu => ?_⟩⟩
  · refine ⟨ψ₀ ⟨x, hK.ge hx⟩, (ψ₀ _).2, ?_⟩
    rw [hφ _ (ψ₀ _).2, Subtype.coe_eta, ψ₀.symm_apply_apply]
  · rcases (hφs u (sphere_subset_closedBall hu)).1 (mem_sphere_zero_iff_norm.1 hu) with
      h1 | ⟨p, z, hz⟩
    · exact .inl ⟨hu, h1⟩
    · exact .inr ⟨p, z, z.2, hφi (sphere_subset_closedBall hu) (hFdb p z.2)
        ((hφFd p z z.2).trans hz).symm⟩

namespace FacedBall

variable (B : FacedBall e U F)

omit [T2Space X] in
theorem face_mem_closedBall (p : Fin m × Bool) {z : E2} (hz : z ∈ closedBall (0 : E2) 1) :
    B.face p z ∈ closedBall (0 : E3) 1 :=
  mem_closedBall_zero_iff.2 (B.norm_face p z hz).le

/-- The points of the sphere over `F`. -/
def surfacePoints : Set E3 := {u | u ∈ sphere (0 : E3) 1 ∧ B.map u ∈ F}

/-- The cone under a face. -/
def cone (p : Fin m × Bool) (a : E2 × ℝ) : E3 := a.2 • B.face p a.1

open Classical in
/-- Half of a slab, from the height over its face. -/
def halfSlab (p : Fin m × Bool) (a : E2 × ℝ) : X :=
  if ha : a.1 ∈ closedBall (0 : E2) 1 ∧ (faceLevel p.2 : ℝ) * (2 - a.2) ∈ Icc (-1 : ℝ) 1 then
    e p.1 (⟨a.1, ha.1⟩, ⟨_, ha.2⟩) else B.map 0

/-- The cone under a face and the half slab on it. -/
def stretched (p : Fin m × Bool) (a : E2 × ℝ) : X :=
  if a.2 ≤ 1 then B.map (B.cone p a) else B.halfSlab p a

/-- The cone over the points of the sphere over `F`. -/
def coneBase : Set E3 :=
  insert 0 ((fun q : ℝ × E3 => q.1 • q.2) '' (Icc 0 1 ×ˢ B.surfacePoints))

open Classical in
/-- The map of the ball onto the space. -/
def toFun (v : E3) : X :=
  if v ∈ B.coneBase then B.map v
  else if hq : ∃ p, ∃ a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1, B.cone p a = v then
    B.stretched hq.choose (faceScale hq.choose_spec.choose) else B.map v

omit [T2Space X] in
theorem cone_one (p : Fin m × Bool) (z : E2) : B.cone p (z, 1) = B.face p z := one_smul _ _

omit [T2Space X] in
theorem norm_cone : ∀ p, ∀ a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1, ‖B.cone p a‖ = a.2 :=
  fun p a ha => by
    simp only [cone, norm_smul, B.norm_face p a.1 ha.1, Real.norm_eq_abs, abs_of_nonneg ha.2.1,
      mul_one]

omit [T2Space X] in
theorem cone_mem_closedBall : ∀ p, ∀ a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1,
    B.cone p a ∈ closedBall (0 : E3) 1 := fun p a ha =>
  mem_closedBall_zero_iff.2 ((B.norm_cone p a ha).trans_le ha.2.2)

omit [T2Space X] in
theorem continuousOn_cone : ∀ p, ContinuousOn (B.cone p) (closedBall 0 1 ×ˢ Icc 0 1) := fun p =>
  continuous_snd.continuousOn.smul ((B.continuousOn_face p).comp continuous_fst.continuousOn
    fun _ ha => ha.1)

omit [T2Space X] in
theorem halfSlab_eq : ∀ (p : Fin m × Bool) (a : E2 × ℝ) (ha : a.1 ∈ closedBall (0 : E2) 1)
    (hs : (faceLevel p.2 : ℝ) * (2 - a.2) ∈ Icc (-1 : ℝ) 1),
    B.halfSlab p a = e p.1 (⟨a.1, ha⟩, ⟨_, hs⟩) := by
  intro p a ha hs
  rw [halfSlab, dif_pos (And.intro ha hs)]

omit [T2Space X] in
theorem stretched_of_le : ∀ p, ∀ a : E2 × ℝ, a.2 ≤ 1 → B.stretched p a = B.map (B.cone p a) :=
  fun _ _ ha => if_pos ha

omit [T2Space X] in
theorem apply_of_mem : ∀ v ∈ B.coneBase, B.toFun v = B.map v := fun _ hv => if_pos hv

omit [T2Space X] in
theorem coneBase_subset : B.coneBase ⊆ closedBall (0 : E3) 1 := by
  rintro v (rfl | ⟨q, hq, rfl⟩)
  · simp
  · rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 hq.2.1, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hq.1.1]
    exact hq.1.2

variable (h : SlabsInBody e U F)
include h

omit [T2Space X] in
theorem map_face_mem_iff : ∀ p, ∀ z ∈ closedBall (0 : E2) 1,
    B.map (B.face p z) ∈ F ↔ ‖z‖ = 1 := fun p z hz => by
  rw [B.map_face p z hz]; exact h.mem_iff _ _

omit [T2Space X] in
theorem face_injective {p q : Fin m × Bool} {z w : E2} (hz : z ∈ closedBall (0 : E2) 1)
    (hw : w ∈ closedBall (0 : E2) 1) (hzw : B.face p z = B.face q w) : p = q ∧ z = w := by
  have h1 := congrArg B.map hzw
  rw [B.map_face p z hz, B.map_face q w hw] at h1
  obtain ⟨h2, h3⟩ := slabFace_injective h.isEmbedding h.disjoint h1
  exact ⟨h2, congrArg Subtype.val h3⟩

theorem isClosed_coneBase : IsClosed B.coneBase := by
  have hSc : IsCompact B.surfacePoints := (isCompact_sphere 0 1).of_isClosed_subset
    ((B.continuousOn_map.mono sphere_subset_closedBall).preimage_isClosed_of_isClosed
      isClosed_sphere h.isClosed_surface) fun u hu => hu.1
  rw [coneBase, insert_eq]
  exact isClosed_singleton.union
    ((isCompact_Icc.prod hSc).image (continuous_fst.smul continuous_snd)).isClosed

omit [T2Space X] in
theorem cone_injective {p q : Fin m × Bool} {a b : E2 × ℝ}
    (ha : a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1)
    (hb : b ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1) (hab : B.cone p a = B.cone q b) :
    a.2 = b.2 ∧ (a.2 ≠ 0 → p = q ∧ a = b) := by
  have ht : a.2 = b.2 := by rw [← B.norm_cone p a ha, hab, B.norm_cone q b hb]
  refine ⟨ht, fun hne => ?_⟩
  simp only [cone, ← ht] at hab
  obtain ⟨h1, h2⟩ := B.face_injective h ha.1 hb.1 (smul_right_injective _ hne hab)
  exact ⟨h1, Prod.ext h2 ht⟩

omit [T2Space X] in
theorem continuousOn_halfSlab : ∀ p,
    ContinuousOn (B.halfSlab p) (closedBall 0 1 ×ˢ Icc 1 2) := fun p => by
  rw [continuousOn_iff_continuous_domRestrict,
    show (closedBall (0 : E2) 1 ×ˢ Icc (1 : ℝ) 2).domRestrict (B.halfSlab p) = fun a =>
        e p.1 (⟨a.1.1, a.2.1⟩, ⟨_, faceLevel_mul_mem p.2 _ a.2.2⟩) from
      funext fun a => B.halfSlab_eq p a a.2.1 (faceLevel_mul_mem p.2 _ a.2.2)]
  exact (h.isEmbedding p.1).continuous.comp (((continuous_fst.comp
    continuous_subtype_val).subtype_mk _).prodMk ((continuous_const.mul (continuous_const.sub
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _))

omit [T2Space X] in
theorem continuousOn_stretched : ∀ p,
    ContinuousOn (B.stretched p) (closedBall 0 1 ×ˢ Icc 0 2) := fun p => by
  rw [← Icc_union_Icc_eq_Icc zero_le_one one_le_two, prod_union]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_closedBall.prod isClosed_Icc)
    (isClosed_closedBall.prod isClosed_Icc)
  · exact (B.continuousOn_map.comp (B.continuousOn_cone p) fun a ha =>
      B.cone_mem_closedBall p a ha).congr fun a ha => if_pos ha.2.2
  · refine (B.continuousOn_halfSlab h p).congr fun a ha => ?_
    rcases ha.2.1.lt_or_eq with h1 | h1
    · exact if_neg h1.not_ge
    · simp only [stretched, cone, ← h1, le_refl, if_true, one_smul, B.map_face p a.1 ha.1,
        B.halfSlab_eq p a ha.1 (faceLevel_mul_mem _ _ ha.2)]
      rw [slabFace]
      refine congrArg (e p.1) (Prod.ext rfl (Subtype.ext ?_))
      show (faceLevel p.2 : ℝ) = faceLevel p.2 * (2 - 1)
      ring

omit [T2Space X] in
theorem stretched_notMem : ∀ p, ∀ a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 2, 1 < a.2 →
    B.stretched p a ∉ slabComplement e U := fun p a ha h1 hC => by
  rw [show B.stretched p a = B.halfSlab p a from if_neg h1.not_ge,
    B.halfSlab_eq p a ha.1 (faceLevel_mul_mem _ _ ⟨h1.le, ha.2.2⟩)] at hC
  refine hC.2 ((slab_mem_iUnion_slabInterior_iff h.isEmbedding h.disjoint).2 ?_)
  show |(faceLevel p.2 : ℝ) * (2 - a.2)| < 1
  rw [abs_mul, abs_faceLevel, one_mul, abs_of_nonneg (by linarith [ha.2.2])]
  linarith

omit [T2Space X] in
theorem halfSlab_mem_iff : ∀ p, ∀ a ∈ closedBall (0 : E2) 1 ×ˢ Icc (1 : ℝ) 2,
    B.halfSlab p a ∈ F ↔ ‖a.1‖ = 1 := fun p a ha => by
  rw [B.halfSlab_eq p a ha.1 (faceLevel_mul_mem _ _ ha.2)]
  exact h.mem_iff _ _

omit [T2Space X] in
theorem norm_eq_one_of_cone_mem : ∀ p, ∀ a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1, a.2 ≠ 0 →
    B.cone p a ∈ B.coneBase → ‖a.1‖ = 1 := by
  rintro p a ha hne (h0 | ⟨q, hq, e'⟩)
  · exact absurd ((B.norm_cone p a ha).symm.trans (by rw [h0, norm_zero])) hne
  · have hq1 : q.1 = a.2 := by
      rw [← B.norm_cone p a ha, ← e', norm_smul, mem_sphere_zero_iff_norm.1 hq.2.1, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hq.1.1]
    simp only [cone, hq1] at e'
    exact (B.map_face_mem_iff h p a.1 ha.1).1 (smul_right_injective E3 hne e' ▸ hq.2.2)

omit [T2Space X] in
theorem apply_cone : ∀ p, ∀ a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1,
    B.toFun (B.cone p a) = B.stretched p (faceScale a) := fun p a ha => by

  by_cases hR' : B.cone p a ∈ B.coneBase
  · rw [B.apply_of_mem _ hR']
    by_cases h0 : a.2 = 0
    · have h1 := (faceScale_snd_eq_zero_iff ha.2.1).2 h0
      rw [B.stretched_of_le p _ (by rw [h1]; exact zero_le_one)]
      simp [cone, h0, h1]
    · rw [faceScale_of_norm_eq_one (B.norm_eq_one_of_cone_mem h p a ha h0 hR') ha.2,
        B.stretched_of_le p a ha.2.2]
  · have hq : ∃ q, ∃ b ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1, B.cone q b = B.cone p a :=
      ⟨p, a, ha, rfl⟩
    simp only [toFun, if_neg hR', dif_pos hq]
    obtain ⟨hb, e'⟩ := hq.choose_spec.choose_spec
    obtain ⟨ht, hinj⟩ := B.cone_injective h hb ha e'
    obtain ⟨h1, h2⟩ := hinj fun h0 => hR' (by
      rw [show B.cone p a = 0 from by simp only [cone]; rw [← ht, h0,
        zero_smul]]; exact mem_insert _ _)
    rw [h2, h1]

omit [T2Space X] h in
theorem mem_or_exists_cone : ∀ v ∈ closedBall (0 : E3) 1, v ∈ B.coneBase ∨
    ∃ p, ∃ a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1, B.cone p a = v := fun v hv => by
  by_cases h0 : v = 0
  · exact .inl (h0 ▸ mem_insert _ _)
  have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
  have ht : ‖v‖ ∈ Icc (0 : ℝ) 1 := ⟨hn.le, mem_closedBall_zero_iff.1 hv⟩
  rcases B.mem_or_exists_face (‖v‖⁻¹ • v) (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h0)) with
    h1 | ⟨p, z, hz, h1⟩
  · exact .inl (.inr ⟨(‖v‖, _), ⟨ht, h1⟩, smul_inv_smul₀ hn.ne' v⟩)
  · exact .inr ⟨p, (z, ‖v‖), ⟨hz, ht⟩, by simp only [cone, ← h1, smul_inv_smul₀ hn.ne' v]⟩

theorem continuousOn_toFun : ContinuousOn B.toFun (closedBall 0 1) := by
  set Q : Option (Fin m × Bool) → Set E3 := fun o =>
    o.elim B.coneBase fun p => B.cone p '' (closedBall 0 1 ×ˢ Icc 0 1)
  refine ((locallyFinite_of_finite Q).continuousOn_iUnion (g := B.toFun) (fun o => ?_)
    (fun o => ?_)).mono fun v hv => ?_
  · cases o with
    | none => exact B.isClosed_coneBase h
    | some p => exact (((isCompact_closedBall (0 : E2) 1).prod isCompact_Icc).image_of_continuousOn
        (B.continuousOn_cone p)).isClosed
  · cases o with
    | none => exact (B.continuousOn_map.mono B.coneBase_subset).congr B.apply_of_mem
    | some p =>
      let κ : ↥(closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1) →
          ↥(B.cone p '' (closedBall 0 1 ×ˢ Icc 0 1)) := fun a => ⟨B.cone p a, a, a.2, rfl⟩
      have : CompactSpace ↥(closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1) :=
        isCompact_iff_compactSpace.1 ((isCompact_closedBall _ _).prod isCompact_Icc)
      have hκ : Continuous κ := (B.continuousOn_cone p).domRestrict.subtype_mk _
      have hκs : Surjective κ := fun ⟨_, a, ha, e'⟩ => ⟨⟨a, ha⟩, Subtype.ext e'⟩
      show ContinuousOn B.toFun (B.cone p '' (closedBall 0 1 ×ˢ Icc 0 1))
      rw [continuousOn_iff_continuous_domRestrict,
        (hκ.isClosedMap.isQuotientMap hκ hκs).continuous_iff,
        show (B.cone p '' (closedBall 0 1 ×ˢ Icc 0 1)).domRestrict B.toFun ∘ κ =
            fun a => B.stretched p (faceScale a.1) from funext fun a => B.apply_cone h p a a.2]
      exact ((B.continuousOn_stretched h p).comp
        (continuousOn_faceScale.mono fun a ha => ha.2.1) fun a ha =>
        faceScale_mem ha).domRestrict
  · rcases B.mem_or_exists_cone v hv with h1 | ⟨p, a, ha, e'⟩
    exacts [mem_iUnion.2 ⟨none, h1⟩, mem_iUnion.2 ⟨some p, a, ha, e'⟩]

omit [T2Space X] in
theorem apply_half_face : ∀ p z (hz : z ∈ closedBall (0 : E2) 1),
    B.toFun (B.face p ((1 / 2 : ℝ) • z)) = e p.1 (⟨z, hz⟩, ⟨0, by norm_num⟩) := fun p z hz => by
  rw [← B.cone_one, B.apply_cone h p _ (mk_one_mem_prod (half_smul_mem z hz)),
    faceScale_half (mem_closedBall_zero_iff.1 hz),
    show B.stretched p (z, 2) = B.halfSlab p (z, 2) from if_neg (by norm_num),
    B.halfSlab_eq p (z, 2) hz (faceLevel_mul_mem _ _ ⟨one_le_two, le_rfl⟩)]
  exact congrArg (e p.1) (Prod.ext rfl (Subtype.ext (by simp)))

omit [T2Space X] in
theorem apply_mem_iff : ∀ v ∈ closedBall (0 : E3) 1, B.toFun v ∈ F ↔
    v ∈ sphere (0 : E3) 1 ∧ ∀ p, v ∉ (fun z => B.face p ((1 / 2 : ℝ) • z)) '' ball 0 1 := by
  intro v hv
  refine ⟨fun hF => ?_, fun ⟨hvs, hoff⟩ => ?_⟩
  · have hlow : ∀ p, ∀ a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1, a.2 ≠ 0 →
        B.stretched p (faceScale a) ∈ F → a.2 = 1 ∧ 1 / 2 ≤ ‖a.1‖ := by
      intro p a ha hne hF
      have ha' := faceScale_mem ha
      have hne' : (faceScale a).2 ≠ 0 := fun h0 => hne ((faceScale_snd_eq_zero_iff ha.2.1).1 h0)
      suffices h1 : ‖(faceScale a).1‖ = 1 ∧ 1 ≤ (faceScale a).2 by
        have hun := faceUnscale_of_norm_eq_one h1.1 ⟨h1.2, ha'.2.2⟩
        rw [faceUnscale_faceScale ha.2.1] at hun
        refine ⟨congrArg Prod.snd hun, ?_⟩
        rw [congrArg Prod.fst hun, norm_smul, h1.1, mul_one, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 (zero_lt_one.trans_le h1.2))]
        rw [one_div]
        exact inv_anti₀ (zero_lt_one.trans_le h1.2) ha'.2.2
      by_cases h1 : (faceScale a).2 ≤ 1
      · rw [B.stretched_of_le p _ h1] at hF
        have hb : faceScale a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 :=
          ⟨ha'.1, ha'.2.1, h1⟩
        have hn := B.norm_eq_one_of_map_mem (B.cone_mem_closedBall p _ hb) hF
        rw [B.norm_cone p _ hb] at hn
        simp only [cone, hn, one_smul] at hF
        exact ⟨(B.map_face_mem_iff h p (faceScale a).1 hb.1).1 hF, hn.ge⟩
      · rw [show B.stretched p (faceScale a) = B.halfSlab p (faceScale a) from if_neg h1,
          B.halfSlab_mem_iff h p _ (mk_mem_prod ha'.1 ⟨(not_le.1 h1).le, ha'.2.2⟩)] at hF
        exact ⟨hF, (not_le.1 h1).le⟩
    rcases B.mem_or_exists_cone v hv with h1 | ⟨p, a, ha, rfl⟩
    · rw [B.apply_of_mem v h1] at hF
      refine ⟨mem_sphere_zero_iff_norm.2 (B.norm_eq_one_of_map_mem hv hF), ?_⟩
      rintro p ⟨z, hz, rfl⟩
      have := (B.map_face_mem_iff h p _ (half_smul_mem z (ball_subset_closedBall hz))).1 hF
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at this
      linarith [mem_ball_zero_iff.1 hz]
    · rw [B.apply_cone h p a ha] at hF
      by_cases h0 : a.2 = 0
      · exfalso
        have h1 := (faceScale_snd_eq_zero_iff ha.2.1).2 h0
        rw [B.stretched_of_le p _ (by rw [h1]; exact zero_le_one)] at hF
        simp only [cone, h1, zero_smul] at hF
        have := B.norm_eq_one_of_map_mem (v := 0) (by simp) hF
        simp at this
      obtain ⟨h1, h2⟩ := hlow p a ha h0 hF
      refine ⟨mem_sphere_zero_iff_norm.2 ((B.norm_cone p a ha).trans h1), ?_⟩
      rintro q ⟨z, hz, e'⟩
      simp only [cone, h1, one_smul] at e'
      have := (B.face_injective h (half_smul_mem z (ball_subset_closedBall hz)) ha.1 e').2
      rw [← this, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h2
      linarith [mem_ball_zero_iff.1 hz]
  · rcases B.mem_or_exists_face v hvs with h1 | ⟨p, z, hz, rfl⟩
    · rw [B.apply_of_mem v (.inr ⟨(1, v), ⟨⟨zero_le_one, le_rfl⟩, h1⟩, one_smul _ _⟩)]
      exact h1.2
    · have h2 : 1 / 2 ≤ ‖z‖ := not_lt.1 fun h2 => hoff p ⟨(2 : ℝ) • z, mem_ball_zero_iff.2 (by
        rw [norm_smul, Real.norm_eq_abs, abs_two]; linarith), by simp [smul_smul]⟩
      rw [mem_closedBall_zero_iff] at hz
      have hpos : (0 : ℝ) < ‖z‖ := lt_of_lt_of_le (by norm_num) h2
      have hn : ‖‖z‖⁻¹ • z‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hpos)
      rw [← B.cone_one, B.apply_cone h p _ (mk_one_mem_prod (mem_closedBall_zero_iff.2 hz)),
        faceScale_one h2 hz]
      by_cases h1 : ‖z‖⁻¹ ≤ 1
      · have h1' : ‖z‖⁻¹ = 1 := le_antisymm h1 (one_le_inv_iff₀.2 ⟨hpos, hz⟩)
        rw [B.stretched_of_le p _ h1]
        simp only [cone, h1', one_smul]
        exact (B.map_face_mem_iff h p z (mem_closedBall_zero_iff.2 hz)).2
          (by rwa [inv_eq_one] at h1')
      · rw [show B.stretched p (‖z‖⁻¹ • z, ‖z‖⁻¹) = B.halfSlab p _ from if_neg h1,
          B.halfSlab_mem_iff h p (‖z‖⁻¹ • z, ‖z‖⁻¹) (mk_mem_prod
            (mem_closedBall_zero_iff.2 hn.le) ⟨(not_le.1 h1).le, by
              rw [inv_le_comm₀ hpos two_pos]; linarith⟩)]
        exact hn

omit [T2Space X] in
theorem apply_mem : ∀ v ∈ closedBall (0 : E3) 1, B.toFun v ∈ U := fun v hv => by
  rcases B.mem_or_exists_cone v hv with h1 | ⟨p, a, ha, rfl⟩
  · exact B.apply_of_mem v h1 ▸ (B.mapsTo_map hv).1
  rw [B.apply_cone h p a ha]
  have ha' := faceScale_mem ha
  by_cases h1 : (faceScale a).2 ≤ 1
  · exact B.stretched_of_le p _ h1 ▸ (B.mapsTo_map
      (B.cone_mem_closedBall p _ ⟨ha'.1, ha'.2.1, h1⟩)).1
  · rw [show B.stretched p (faceScale a) = B.halfSlab p (faceScale a) from if_neg h1,
      B.halfSlab_eq p _ ha'.1 (faceLevel_mul_mem _ _ ⟨(not_le.1 h1).le, ha'.2.2⟩)]
    exact h.range_subset _ (mem_range_self _)

omit [T2Space X] in
theorem image_toFun : B.toFun '' closedBall 0 1 = U := by
  refine subset_antisymm (image_subset_iff.2 (B.apply_mem h)) fun x hx => ?_
  by_cases hxC : x ∈ slabComplement e U
  · obtain ⟨v, hv, hvx⟩ := B.surjOn_map hxC
    rcases B.mem_or_exists_cone v hv with h1 | ⟨p, b, hb, hbv⟩
    · exact ⟨v, hv, (B.apply_of_mem v h1).trans hvx⟩
    · have hb2 : b ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 2 :=
        ⟨hb.1, hb.2.1, hb.2.2.trans one_le_two⟩
      refine ⟨B.cone p (faceUnscale b), B.cone_mem_closedBall p _ (faceUnscale_mem hb2), ?_⟩
      rw [B.apply_cone h p _ (faceUnscale_mem hb2), faceScale_faceUnscale hb.2.1,
        B.stretched_of_le p b hb.2.2, hbv, hvx]
  · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 fun hn => hxC ⟨hx, hn⟩)
    obtain ⟨b, hb⟩ : ∃ b, 0 ≤ (faceLevel b : ℝ) * w.2 := by
      rcases le_total 0 (w.2 : ℝ) with h0 | h0
      exacts [⟨true, by simpa [faceLevel] using h0⟩, ⟨false, by simpa [faceLevel] using h0⟩]
    have habs : (faceLevel b : ℝ) * w.2 = |(w.2 : ℝ)| := by
      rw [← abs_of_nonneg hb, abs_mul, abs_faceLevel, one_mul]
    set a : E2 × ℝ := (w.1, 2 - |(w.2 : ℝ)|)
    have hw' : |(w.2 : ℝ)| < 1 := hw
    have ha : a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 2 :=
      ⟨w.1.2, by show 0 ≤ 2 - |(w.2 : ℝ)|; linarith, by
        show 2 - |(w.2 : ℝ)| ≤ 2; linarith [abs_nonneg (w.2 : ℝ)]⟩
    refine ⟨B.cone (i, b) (faceUnscale a), B.cone_mem_closedBall _ _ (faceUnscale_mem ha), ?_⟩
    rw [B.apply_cone h _ _ (faceUnscale_mem ha), faceScale_faceUnscale ha.2.1,
      show B.stretched (i, b) a = B.halfSlab (i, b) a from if_neg (not_le.2 (by
        show 1 < 2 - |(w.2 : ℝ)|; linarith)),
      B.halfSlab_eq (i, b) a ha.1 (faceLevel_mul_mem _ _ ⟨by show 1 ≤ 2 - |(w.2 : ℝ)|; linarith,
        ha.2.2⟩)]
    refine congrArg (e i) (Prod.ext rfl (Subtype.ext ?_))
    show (faceLevel b : ℝ) * (2 - (2 - |(w.2 : ℝ)|)) = w.2
    rw [sub_sub_cancel, ← habs, ← mul_assoc, faceLevel_mul_self, one_mul]

omit [T2Space X] in
theorem eq_or_of_apply_eq {x y : E3} (hx : x ∈ closedBall (0 : E3) 1)
    (hy : y ∈ closedBall (0 : E3) 1) (hxy : B.toFun x = B.toFun y) :
    x = y ∨ ∃ i b z, z ∈ closedBall (0 : E2) 1 ∧ x = B.face (i, b) ((1 / 2 : ℝ) • z) ∧
      y = B.face (i, !b) ((1 / 2 : ℝ) • z) := by
  have mixed : ∀ v ∈ B.coneBase, ∀ p, ∀ a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1,
      B.toFun v = B.toFun (B.cone p a) → v = B.cone p a := by
    intro v hv p a ha hva
    rw [B.apply_of_mem v hv, B.apply_cone h p a ha] at hva
    have ha' := faceScale_mem ha
    by_cases h1 : (faceScale a).2 ≤ 1
    · rw [B.stretched_of_le p _ h1] at hva
      have hb : faceScale a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨ha'.1, ha'.2.1, h1⟩
      have hvb := B.injOn_map (B.coneBase_subset hv) (B.cone_mem_closedBall p _ hb) hva
      by_cases h0 : (faceScale a).2 = 0
      · rw [hvb]; simp [cone, h0, (faceScale_snd_eq_zero_iff ha.2.1).1 h0]
      · have hfix := faceScale_of_norm_eq_one (B.norm_eq_one_of_cone_mem h p _ hb h0
          (hvb ▸ hv)) hb.2
        have := congrArg faceUnscale hfix
        rw [faceUnscale_faceScale hb.2.1, faceUnscale_faceScale ha.2.1] at this
        rwa [this] at hvb
    · exact absurd (hva ▸ B.mapsTo_map (B.coneBase_subset hv))
        (B.stretched_notMem h p _ ha' (not_le.1 h1))
  rcases B.mem_or_exists_cone x hx with hxR | ⟨p, a, ha, rfl⟩ <;>
    rcases B.mem_or_exists_cone y hy with hyR | ⟨q, b, hb, rfl⟩
  · exact .inl (B.injOn_map hx hy (by rwa [B.apply_of_mem x hxR, B.apply_of_mem y hyR] at hxy))
  · exact .inl (mixed x hxR q b hb hxy)
  · exact .inl (mixed y hyR p a ha hxy.symm).symm
  rw [B.apply_cone h p a ha, B.apply_cone h q b hb] at hxy
  have ha' := faceScale_mem ha
  have hb' := faceScale_mem hb
  by_cases h1 : (faceScale a).2 ≤ 1 <;> by_cases h2 : (faceScale b).2 ≤ 1
  · rw [B.stretched_of_le p _ h1, B.stretched_of_le q _ h2] at hxy
    have ha1 : faceScale a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨ha'.1, ha'.2.1, h1⟩
    have hb1 : faceScale b ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hb'.1, hb'.2.1, h2⟩
    obtain ⟨ht, hinj⟩ := B.cone_injective h ha1 hb1
      (B.injOn_map (B.cone_mem_closedBall p _ ha1) (B.cone_mem_closedBall q _ hb1) hxy)
    by_cases h0 : (faceScale a).2 = 0
    · refine .inl ?_
      simp [cone, (faceScale_snd_eq_zero_iff ha.2.1).1 h0,
        (faceScale_snd_eq_zero_iff hb.2.1).1 (ht ▸ h0)]
    · obtain ⟨rfl, hab⟩ := hinj h0
      have := congrArg faceUnscale hab
      rw [faceUnscale_faceScale ha.2.1, faceUnscale_faceScale hb.2.1] at this
      exact .inl (by rw [this])
  · exact absurd (hxy ▸ B.stretched_of_le p _ h1 ▸ B.mapsTo_map
      (B.cone_mem_closedBall p _ ⟨ha'.1, ha'.2.1, h1⟩))
      (B.stretched_notMem h q _ hb' (not_le.1 h2))
  · exact absurd (hxy ▸ B.stretched_of_le q _ h2 ▸ B.mapsTo_map
      (B.cone_mem_closedBall q _ ⟨hb'.1, hb'.2.1, h2⟩))
      (B.stretched_notMem h p _ ha' (not_le.1 h1))
  have hla := faceLevel_mul_mem p.2 _ ⟨(not_le.1 h1).le, ha'.2.2⟩
  have hlb := faceLevel_mul_mem q.2 _ ⟨(not_le.1 h2).le, hb'.2.2⟩
  rw [show B.stretched p (faceScale a) = B.halfSlab p _ from if_neg h1, B.halfSlab_eq p _ ha'.1 hla,
    show B.stretched q (faceScale b) = B.halfSlab q _ from if_neg h2,
      B.halfSlab_eq q _ hb'.1 hlb] at hxy
  obtain ⟨hi, hw⟩ := slab_apply_eq h.isEmbedding h.disjoint hxy
  have hz : (faceScale a).1 = (faceScale b).1 := congrArg (fun w : Slab => (w.1 : E2)) hw
  have hs : (faceLevel p.2 : ℝ) * (2 - (faceScale a).2) =
      faceLevel q.2 * (2 - (faceScale b).2) := congrArg (fun w : Slab => (w.2 : ℝ)) hw
  obtain ⟨i, bp⟩ := p
  obtain ⟨j, bq⟩ := q
  obtain rfl : i = j := hi
  by_cases hbb : bp = bq
  · subst hbb
    have hne : (faceLevel bp : ℝ) ≠ 0 := fun h0 => by simpa [h0] using abs_faceLevel bp
    have ht : (faceScale a).2 = (faceScale b).2 := by linarith [mul_left_cancel₀ hne hs]
    have := congrArg faceUnscale (show faceScale a = faceScale b from Prod.ext hz ht)
    rw [faceUnscale_faceScale ha.2.1, faceUnscale_faceScale hb.2.1] at this
    exact .inl (by rw [this])
  · have h22 : (faceScale a).2 = 2 ∧ (faceScale b).2 = 2 := by
      have := ha'.2.2
      have := hb'.2.2
      cases bp <;> cases bq <;> simp [faceLevel] at hs hbb <;>
        exact ⟨by linarith, by linarith⟩
    obtain rfl : bq = !bp := Bool.eq_not.2 (Ne.symm hbb)
    have hsrc : ∀ a : E2 × ℝ, a ∈ closedBall (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 → (faceScale a).2 = 2 →
        a = ((1 / 2 : ℝ) • (faceScale a).1, 1) := fun a ha h2 => by
      have hm := faceScale_mem ha
      conv_lhs => rw [← faceUnscale_faceScale ha.2.1]
      rw [show faceScale a = ((faceScale a).1, (2 : ℝ)) from Prod.ext rfl h2,
        ← faceScale_half (mem_closedBall_zero_iff.1 hm.1),
        faceUnscale_faceScale zero_le_one, faceScale_half (mem_closedBall_zero_iff.1 hm.1)]
    refine .inr ⟨i, bp, (faceScale a).1, ha'.1, ?_, ?_⟩
    · conv_lhs => rw [hsrc a ha h22.1]
      exact one_smul _ _
    · conv_lhs => rw [hsrc b hb h22.2, ← hz]
      exact one_smul _ _

omit [T2Space X] in
theorem image_rim (hc : ∀ i, e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i)
    (p : Fin m × Bool) :
    B.toFun '' ((fun z => B.face p ((1 / 2 : ℝ) • z)) '' sphere 0 1) = c p.1 := by
  rw [← hc p.1, image_image]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨θ, hθ', rfl⟩
    exact ⟨(⟨θ, sphere_subset_closedBall hθ'⟩, ⟨0, by norm_num⟩),
      ⟨mem_sphere_zero_iff_norm.1 hθ', rfl⟩, (B.apply_half_face h p θ
        (sphere_subset_closedBall hθ')).symm⟩
  · rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    refine ⟨w.1, mem_sphere_zero_iff_norm.2 hw1, (B.apply_half_face h p w.1 w.1.2).trans ?_⟩
    exact congrArg (e p.1) (Prod.ext rfl (Subtype.ext hw2.symm))

omit [T2Space X] h in
theorem norm_collarPoint : ∀ a ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1,
    ‖((1 + a.2) / 2) • a.1‖ = (1 + a.2) / 2 := fun a ha => by
  rw [norm_smul, mem_sphere_zero_iff_norm.1 ha.1, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [ha.2.1])]

omit [T2Space X] h in
theorem collarPoint_mem : ∀ a ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1,
    ((1 + a.2) / 2) • a.1 ∈ closedBall (0 : E2) 1 := fun a ha =>
  mem_closedBall_zero_iff.2 (by rw [norm_collarPoint a ha]; linarith [ha.2.2])

omit [T2Space X] in
theorem collar_notMem : ∀ p, ∀ a ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1, ∀ q,
    B.face p (((1 + a.2) / 2) • a.1) ∉
      (fun z => B.face q ((1 / 2 : ℝ) • z)) '' ball 0 1 := by
  rintro p a ha q ⟨z, hz, e'⟩
  have h1 := congrArg norm
    (B.face_injective h (half_smul_mem z (ball_subset_closedBall hz)) (collarPoint_mem a ha) e').2
  rw [norm_collarPoint a ha, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h1
  linarith [mem_ball_zero_iff.1 hz, ha.2.1]

theorem exists_isOpen_collar (p : Fin m × Bool) : ∃ W : Set E3, IsOpen W ∧
    (fun a : E2 × ℝ => B.face p (((1 + a.2) / 2) • a.1)) '' (sphere 0 1 ×ˢ Ico 0 1) =
      W ∩ (closedBall 0 1 ∩ B.toFun ⁻¹' F) := by
  have hS : IsCompact B.surfacePoints := (isCompact_sphere 0 1).of_isClosed_subset
    ((B.continuousOn_map.mono sphere_subset_closedBall).preimage_isClosed_of_isClosed
      isClosed_sphere h.isClosed_surface) fun u hu => hu.1
  set T : Set E3 := B.surfacePoints ∪ ⋃ q ∈ {q | q ≠ p}, B.face q '' closedBall 0 1
  have hT : IsClosed T := hS.isClosed.union ((Set.toFinite _).isClosed_biUnion fun q _ =>
    ((isCompact_closedBall (0 : E2) 1).image_of_continuousOn (B.continuousOn_face q)).isClosed)
  refine ⟨Tᶜ, hT.isOpen_compl, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨⟨θ, u⟩, ⟨hθ', hu⟩, rfl⟩
    have hm : ((θ, u) : E2 × ℝ) ∈ sphere (0 : E2) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hθ', Ico_subset_Icc_self hu⟩
    refine ⟨?_, B.face_mem_closedBall p (collarPoint_mem _ hm),
      (B.apply_mem_iff h _ (B.face_mem_closedBall p (collarPoint_mem _ hm))).2
      ⟨mem_sphere_zero_iff_norm.2 (B.norm_face p _ (collarPoint_mem _ hm)),
        B.collar_notMem h p _ hm⟩⟩
    rintro (hS | hq)
    · have := (B.map_face_mem_iff h p _ (collarPoint_mem _ hm)).1 hS.2
      rw [norm_collarPoint _ hm] at this
      linarith [hu.2]
    · obtain ⟨q, hq, z, hz, e'⟩ := mem_iUnion₂.1 hq
      exact hq (B.face_injective h hz (collarPoint_mem _ hm) e').1
  · rintro v ⟨hvT, hv, hvF⟩
    obtain ⟨hvs, hoff⟩ := (B.apply_mem_iff h v hv).1 hvF
    rcases B.mem_or_exists_face v hvs with h1 | ⟨q, z, hz, rfl⟩
    · exact absurd (.inl h1) hvT
    obtain rfl : q = p := by_contra fun hne => hvT (.inr (mem_biUnion hne ⟨z, hz, rfl⟩))
    have hlt : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz).lt_of_ne fun h1 =>
      hvT (.inl ⟨hvs, (B.map_face_mem_iff h q z hz).2 h1⟩)
    have h2 : 1 / 2 ≤ ‖z‖ := not_lt.1 fun h2 => hoff q ⟨(2 : ℝ) • z, mem_ball_zero_iff.2 (by
      rw [norm_smul, Real.norm_eq_abs, abs_two]; linarith), by simp [smul_smul]⟩
    have hpos : (0 : ℝ) < ‖z‖ := lt_of_lt_of_le (by norm_num) h2
    refine ⟨(‖z‖⁻¹ • z, 2 * ‖z‖ - 1), ⟨mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (norm_pos_iff.1 hpos)), by linarith, by linarith⟩, ?_⟩
    show B.face q (((1 + (2 * ‖z‖ - 1)) / 2) • ‖z‖⁻¹ • z) = B.face q z
    rw [show (1 + (2 * ‖z‖ - 1)) / 2 = ‖z‖ by ring, smul_inv_smul₀ hpos.ne']

/-- The cutting map of a faced ball. -/
def cuttingMap (hc : ∀ i, e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i) :
    CuttingMap U F c where
  toFun := B.toFun
  disc p z := B.face p ((1 / 2 : ℝ) • z)
  collar p a := B.face p (((1 + a.2) / 2) • a.1)
  subset := h.subset
  continuousOn_toFun := B.continuousOn_toFun h
  image_eq := B.image_toFun h
  continuousOn_disc p :=
    (B.continuousOn_face p).comp (continuous_const_smul _).continuousOn half_smul_mem
  mapsTo_disc p z hz := mem_sphere_zero_iff_norm.2 (B.norm_face p _ (half_smul_mem z hz))
  disc_injective {p q z w} hz hw e' := by
    obtain ⟨h1, h2⟩ := B.face_injective h (half_smul_mem _ hz) (half_smul_mem _ hw) e'
    exact ⟨h1, smul_right_injective E2 (by norm_num : (1 / 2 : ℝ) ≠ 0) h2⟩
  apply_disc i z hz := by rw [B.apply_half_face h (i, true) z hz,
    B.apply_half_face h (i, false) z hz]
  eq_or_of_apply_eq := B.eq_or_of_apply_eq h
  mem_iff hx := B.apply_mem_iff h _ hx
  rim_eq := B.image_rim h hc
  continuousOn_collar p := (B.continuousOn_face p).comp
    (by fun_prop : Continuous fun a : E2 × ℝ => ((1 + a.2) / 2) • a.1).continuousOn collarPoint_mem
  mapsTo_collar p a ha :=
    ⟨B.face_mem_closedBall p (collarPoint_mem a ha),
      (B.apply_mem_iff h _ (B.face_mem_closedBall p (collarPoint_mem a ha))).2
        ⟨mem_sphere_zero_iff_norm.2 (B.norm_face p _ (collarPoint_mem a ha)),
          B.collar_notMem h p a ha⟩⟩
  collar_injective {p q a b} ha hb e' := by
    obtain ⟨h1, h2⟩ := B.face_injective h (collarPoint_mem a ha) (collarPoint_mem b hb) e'
    have h3 : a.2 = b.2 := by
      have := congrArg norm h2
      rw [norm_collarPoint a ha, norm_collarPoint b hb] at this
      linarith
    rw [← h3] at h2
    exact ⟨h1, Prod.ext (smul_right_injective E2
      (by linarith [ha.2.1] : (1 + a.2) / 2 ≠ 0) h2) h3⟩
  collar_zero p θ _ := by simp
  exists_isOpen p := B.exists_isOpen_collar h p

end FacedBall

/-- A body cut by slabs into balls, with connected surface off the middle curves, has a cutting
map along these curves. -/
theorem SlabsInBody.nonempty_cuttingMap (h : SlabsInBody e U F) (hne : U.Nonempty)
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    (hconn : IsPreconnected (F \ ⋃ i, c i))
    (hc : ∀ i, e i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} = c i) :
    Nonempty (CuttingMap U F c) :=
  (h.nonempty_facedBall hne hball hconn hc).elim fun B => ⟨B.cuttingMap h hc⟩

end Canon
