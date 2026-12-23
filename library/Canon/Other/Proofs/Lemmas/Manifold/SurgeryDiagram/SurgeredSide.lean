import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.BallUnion
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement
import Canon.Other.Proofs.Lemmas.Manifold.SideCollarBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.NewTori

/-!
# Surgery along curves pushed into a side

Slabs cut a side of a surface in the sphere into a ball. Let the cores of disjoint bands of the
surface each cross the rim of one of the slabs once and miss the others. After surgery along the
cores pushed into the side and framed along the surface, the side is cut into a ball by slabs
over the cores and the slabs not crossed: a new solid torus is such a slab and a handle, and the
handle, then the crossed slab, is added to the old ball along a disc.

## Main definitions

* `Canon.SurgeryDiagram.CrossesRims`: each band crosses the rim of its slab in a product square,
  made from the single properties by `CrossesRims.ofClauses`;
* `Canon.SurgeryDiagram.newSlab`, `Canon.SurgeryDiagram.newHandle`: the parts of a new solid
  torus.

## Main results

* `Canon.SurgeryDiagram.exists_surgeredSide`;
* `Canon.SurgeryDiagram.isOpenEmbedding_surgeredCollar`: the collar of the surface in it.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.SurgeryDiagram

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- The plane as the complex numbers. -/
private def κ : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

/-- A solid cylinder is a ball, its sphere coming from the bottom, side and top. -/
theorem exists_ball_of_cylinder {X : Type*} [TopologicalSpace X] {f : planeDisc × unitInterval → X}
    (hf : IsEmbedding f) : ∃ φ : closedBall (0 : E3) 1 → X, IsEmbedding φ ∧ range φ = range f ∧
      φ '' {p | ‖p.1‖ = 1} = f '' cylinderFrontier := by
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_cylinder_closedBall
  refine ⟨f ∘ Θ.symm, hf.comp Θ.symm.isEmbedding, Θ.symm.surjective.range_comp f, ?_⟩
  rw [image_comp, show {p : closedBall (0 : E3) 1 | ‖p.1‖ = 1} = Θ '' cylinderFrontier from ?_,
    ← image_comp Θ.symm Θ, Θ.symm_comp_self, image_id]
  ext p
  obtain ⟨q, rfl⟩ := Θ.surjective p
  rw [Θ.injective.mem_set_image, mem_ofPred_eq, hΘ]
  rfl

/-- An injective map of a rectangle is a disc with its edges as rim. -/
theorem exists_disc_of_rectangle {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℝ × ℝ → X}
    {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b')
    (hf : ContinuousOn f (Icc a b ×ˢ Icc a' b')) (hi : InjOn f (Icc a b ×ˢ Icc a' b')) :
    ∃ d : planeDisc → X, IsEmbedding d ∧ range d = f '' (Icc a b ×ˢ Icc a' b') ∧
      d '' {p | ‖p.1‖ = 1} =
        f '' {q ∈ Icc a b ×ˢ Icc a' b' | (q.1 = a ∨ q.1 = b) ∨ (q.2 = a' ∨ q.2 = b')} := by
  obtain ⟨D, hD, -⟩ := exists_homeomorph_square
  let θ := iccHomeoI a b hab
  let θ' := iccHomeoI a' b' hab'
  let K : planeDisc ≃ₜ Icc a b × Icc a' b' :=
    ((κ.symm.toHomeomorph.subtype fun v => by simp).trans D).trans (θ.symm.prodCongr θ'.symm)
  set j : Icc a b × Icc a' b' → ℝ × ℝ := Prod.map Subtype.val Subtype.val
  have hj : Continuous j := by fun_prop
  have hcont : Continuous (f ∘ j ∘ K) :=
    hf.comp_continuous (hj.comp K.continuous) fun p => ⟨(K p).1.2, (K p).2.2⟩
  have hr : range j = Icc a b ×ˢ Icc a' b' := by
    rw [show j = Prod.map Subtype.val Subtype.val from rfl, range_prodMap, Subtype.range_coe,
      Subtype.range_coe]
  refine ⟨f ∘ j ∘ K, (hcont.isClosedEmbedding fun p q h => ?_).isEmbedding, ?_, ?_⟩
  · exact K.injective ((Subtype.val_injective.prodMap Subtype.val_injective)
      (hi ⟨(K p).1.2, (K p).2.2⟩ ⟨(K q).1.2, (K q).2.2⟩ h))
  · rw [range_comp, K.surjective.range_comp, hr]
  have key : ∀ p : planeDisc, ‖p.1‖ = 1 ↔
      (((K p).1 : ℝ) = a ∨ ((K p).1 : ℝ) = b) ∨ (((K p).2 : ℝ) = a' ∨ ((K p).2 : ℝ) = b') := by
    intro p
    rw [show ‖p.1‖ = ‖(κ.symm p.1)‖ from (κ.symm.norm_map p.1).symm]
    refine (hD ⟨κ.symm p.1, by
      rw [mem_closedBall_zero_iff, κ.symm.norm_map]
      exact mem_closedBall_zero_iff.1 p.2⟩).trans ?_
    have e : ∀ {a b : ℝ} (h : a < b) (u : unitInterval),
        (((iccHomeoI a b h).symm u : ℝ) = a ↔ u = 0) ∧
        (((iccHomeoI a b h).symm u : ℝ) = b ↔ u = 1) := fun {a b} h u => by
      simp only [iccHomeoI_symm_apply_coe, Subtype.ext_iff, Icc.coe_zero, Icc.coe_one]
      constructor <;> constructor <;> intro hu
      · nlinarith
      · simp [hu]
      · nlinarith
      · simp [hu]
    exact or_congr (or_congr (e hab _).1.symm (e hab _).2.symm)
      (or_congr (e hab' _).1.symm (e hab' _).2.symm)
  rw [image_comp]
  refine congrArg (f '' ·) (Set.ext fun q => ⟨?_, ?_⟩)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨(K p).1.2, (K p).2.2⟩, (key p).1 hp⟩
  · rintro ⟨hq, hq'⟩
    obtain ⟨p, hp⟩ := K.surjective (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)
    refine ⟨p, (key p).2 ?_, by simp [j, hp]⟩
    rw [hp]
    exact hq'

/-- A slab is a ball, and the part of its sphere off an open square of its side is a disc: the
two faces and the half of the side over the parameters up to one. -/
theorem exists_slab_disc {X : Type*} [TopologicalSpace X] [T2Space X] {f : Slab → X}
    (hf : IsEmbedding f) {q : ℝ → closedBall (0 : E2) 1} (hqc : Continuous q)
    (hq1 : ∀ x, ‖(q x : E2)‖ = 1) (hqp : Periodic q 4)
    (hqi : ∀ x y, q x = q y → ∃ k : ℤ, y = x + 4 * k)
    (hqs : ∀ v : closedBall (0 : E2) 1, ‖(v : E2)‖ = 1 → ∃ x, q x = v) :
    ∃ (φ : closedBall (0 : E3) 1 → X) (d : planeDisc → X), IsEmbedding φ ∧ range φ = range f ∧
      IsEmbedding d ∧ range d ⊆ φ '' {p | ‖p.1‖ = 1} ∧
      range d = f '' {w | |(w.2 : ℝ)| = 1 ∨ ∃ x, |x| ≤ 1 ∧ w.1 = q x} := by
  let θ : Icc (-1 : ℝ) 1 ≃ₜ unitInterval := iccHomeoI (-1) 1 (by norm_num)
  obtain ⟨φ, hφ, hφr, hφS⟩ := exists_ball_of_cylinder
    (f := f ∘ Prod.map id θ.symm) (hf.comp (IsEmbedding.id.prodMap θ.symm.isEmbedding))
  rw [(Surjective.prodMap surjective_id θ.symm.surjective).range_comp] at hφr
  have hS : ∀ y, y ∈ φ '' {p | ‖p.1‖ = 1} ↔
      ∃ w : Slab, (‖w.1.1‖ = 1 ∨ |(w.2 : ℝ)| = 1) ∧ y = f w := by
    intro y
    rw [hφS]
    constructor
    · rintro ⟨⟨v, t⟩, hp, rfl⟩
      refine ⟨(v, θ.symm t), ?_, rfl⟩
      rcases hp with hp | hp | hp
      · exact .inl hp
      all_goals
        simp only at hp
        subst hp
        exact .inr (by simp [θ])
    · rintro ⟨⟨v, t⟩, hw, rfl⟩
      refine ⟨(v, θ t), ?_, by simp⟩
      rcases hw with hw | hw
      · exact .inl hw
      rcases abs_eq zero_le_one |>.1 (show |(t : ℝ)| = 1 from hw) with h | h
      · exact .inr (.inr (Subtype.ext (by rw [iccHomeoI_apply_coe, h]; norm_num)))
      · exact .inr (.inl (Subtype.ext (by rw [iccHomeoI_apply_coe, h]; norm_num)))
  set sq : ℝ × ℝ → X := fun p => f (q p.1, projIcc (-1) 1 (by norm_num) p.2)
  have hsq : ∀ {x : ℝ} {t : Icc (-1 : ℝ) 1}, f (q x, t) = sq (x, t) :=
    fun {x t} => by simp [sq, projIcc_val]
  have hinj : ∀ {x x' : ℝ} {t t' : Icc (-1 : ℝ) 1}, f (q x, t) = f (q x', t') →
      (∃ k : ℤ, x' = x + 4 * k) ∧ t = t' := fun h =>
    ⟨hqi _ _ (congrArg Prod.fst (hf.injective h) :), (congrArg Prod.snd (hf.injective h) :)⟩
  obtain ⟨sqD, hsqD, hsqDr, hsqDrim⟩ := exists_disc_of_rectangle (f := sq) (a := 1) (b := 3)
    (a' := -1) (b' := 1) (by norm_num) (by norm_num)
    (hf.continuous.comp ((hqc.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))).continuousOn
    (fun p hp p' hp' h => by
      obtain ⟨⟨k, hk⟩, ht⟩ := hinj h
      have hk1 : |(k : ℝ)| < 1 := abs_lt.2
        ⟨by linarith [hp.1.2, hp'.1.1], by linarith [hp.1.1, hp'.1.2]⟩
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
      rw [hk0, Int.cast_zero, mul_zero, add_zero] at hk
      rw [projIcc_of_mem _ hp.2, projIcc_of_mem _ hp'.2] at ht
      exact Prod.ext hk.symm (congrArg Subtype.val ht))
  obtain ⟨d, hd, hrim, hint, hun⟩ := exists_disc_complement hφ hsqD (by
    rw [hsqDr]
    rintro _ ⟨p, -, rfl⟩
    exact (hS _).2 ⟨(q p.1, projIcc (-1) 1 (by norm_num) p.2), .inl (hq1 _), rfl⟩)
  have hedge : ∀ {x : ℝ} {t : Icc (-1 : ℝ) 1}, f (q x, t) ∈ sqD '' {p | ‖p.1‖ = 1} →
      (∃ k : ℤ, x = 1 + 4 * k ∨ x = 3 + 4 * k) ∨ |(t : ℝ)| = 1 := by
    intro x t h
    rw [hsqDrim] at h
    obtain ⟨p, ⟨hp, hp'⟩, e'⟩ := h
    obtain ⟨⟨k, hk⟩, ht⟩ := hinj e'
    rw [projIcc_of_mem _ hp.2] at ht
    rcases hp' with (h1 | h1) | (h1 | h1)
    · exact .inl ⟨k, .inl (h1 ▸ hk)⟩
    · exact .inl ⟨k, .inr (h1 ▸ hk)⟩
    all_goals exact .inr (by rw [← ht]; simp [h1])
  refine ⟨φ, d, hφ, hφr, hd, hun ▸ subset_union_right, Subset.antisymm (fun y hy => ?_) ?_⟩
  · obtain ⟨w, hw, rfl⟩ := (hS y).1 (hun ▸ subset_union_right hy)
    refine ⟨w, ?_, rfl⟩
    by_cases hwt : |(w.2 : ℝ)| = 1
    · exact .inl hwt
    obtain ⟨x₀, hx₀⟩ := hqs w.1 (hw.resolve_right hwt)
    obtain ⟨x, hx, hxw⟩ := hqp.exists_mem_Ico (by norm_num) x₀ (-1)
    rcases le_or_gt x 1 with hx1 | hx1
    · exact .inr ⟨x, abs_le.2 ⟨hx.1, hx1⟩, hx₀.symm.trans hxw⟩
    -- inside the free square only its edges are in the other disc
    have hwe : w = (q x, w.2) := Prod.ext (hx₀.symm.trans hxw) rfl
    have hsqw : f w ∈ range sqD := by
      rw [hwe, hsq, hsqDr]
      exact ⟨(x, w.2), ⟨⟨hx1.le, by linarith [hx.2]⟩, w.2.2⟩, rfl⟩
    have hin := hint ⟨hsqw, hy⟩
    rw [hwe] at hin
    obtain ⟨k, hk⟩ := (hedge hin).resolve_right hwt
    have hk0 : k = 0 := by
      rcases hk with hk | hk
      all_goals
        have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
        have h2 : (k : ℝ) < (1 : ℤ) := by push_cast; linarith [hx.2]
        rw [Int.cast_lt] at h1 h2
        omega
    subst hk0
    rcases hk with hk | hk <;> push_cast at hk <;> linarith [hx.2]
  · rintro _ ⟨w, hw, rfl⟩
    have hwS : f w ∈ φ '' {p | ‖p.1‖ = 1} := (hS _).2 ⟨w, by
      rcases hw with hw | ⟨x, -, hx⟩
      exacts [.inr hw, .inl (hx ▸ hq1 x)], rfl⟩
    rcases hun.ge hwS with h | h
    swap
    · exact h
    refine image_subset_range d {p : planeDisc | ‖p.1‖ = 1} ?_
    rw [← hrim, hsqDrim]
    obtain ⟨p, hp, e'⟩ := hsqDr ▸ h
    refine ⟨p, ⟨hp, ?_⟩, e'⟩
    have h' := Prod.ext_iff.1 (hf.injective e')
    simp only [projIcc_of_mem _ hp.2] at h'
    rcases hw with hw | ⟨x, hx, hxw⟩
    · rw [← h'.2] at hw
      exact .inr ((abs_eq zero_le_one).1 hw).symm
    obtain ⟨k, hk⟩ := hqi _ _ (h'.1.trans hxw)
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    have h1 : ((-2 : ℤ) : ℝ) < k := by push_cast; linarith [hp.1.2]
    have h2 : (k : ℝ) < (1 : ℤ) := by push_cast; linarith [hp.1.1]
    rw [Int.cast_lt] at h1 h2
    rcases (show k = -1 ∨ k = 0 by omega) with rfl | rfl <;> push_cast at hk
    · exact .inl (.inr (by linarith [hp.1.2]))
    · exact .inl (.inl (by linarith [hp.1.1]))

variable {F : Type} [TopologicalSpace F] [ChartedSpace E2 F]

/-- Each band meets the rims of the slabs in one square only, on the rim of the slab `σ i`: the
short direction of the band runs along the rim. -/
structure CrossesRims (c : LayerCollar F) {m g : ℕ} (b : Fin m → SignedBand F)
    (e : Fin g → Slab → SphereThree) (σ : Fin m → Fin g) where
  /-- Half the length of the squares. -/
  width : ℝ
  width_pos : 0 < width
  width_lt : width < 1 / 2
  /-- The rim circle as it is read from the band, of period four. -/
  rim : Fin m → ℝ → closedBall (0 : E2) 1
  continuous_rim : ∀ i, Continuous (rim i)
  norm_rim : ∀ i s, ‖(rim i s : E2)‖ = 1
  periodic_rim : ∀ i, Periodic (rim i) 4
  rim_injective_mod : ∀ i s s', rim i s = rim i s' → ∃ k : ℤ, s' = s + 4 * k
  exists_rim_eq : ∀ i (v : closedBall (0 : E2) 1), ‖(v : E2)‖ = 1 → ∃ s, rim i s = v
  apply_eq : ∀ i (t : Icc (-1 : ℝ) 1) (s : ℝ), |s| ≤ 1 →
    toSphereThree (c.toFun ((b i).band (width * t, s), 0)) = e (σ i) (rim i s, t)
  meet : ∀ i j t s, |s| ≤ 1 → toSphereThree (c.toFun ((b i).band (t, s), 0)) ∈ range (e j) →
    j = σ i ∧ ∃ k : ℤ, |t - k| ≤ width

variable {c : LayerCollar F} {m g : ℕ} {b : Fin m → SignedBand F}

/-- Bands cross rims when the squares, the rim circles and the missing of other slabs are
given. -/
def CrossesRims.ofClauses {e : Fin g → Slab → SphereThree} {σ : Fin m → Fin g} {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (ρ : Fin m → ℝ → closedBall (0 : E2) 1)
    (hρ : ∀ i, Continuous (ρ i) ∧ Periodic (ρ i) 4 ∧
      (∀ s t, ρ i s = ρ i t → ∃ k : ℤ, t = s + 4 * k) ∧
      range (ρ i) = {u : closedBall (0 : E2) 1 | ‖(u : E2)‖ = 1})
    (hsquare : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t : Icc (-1 : ℝ) 1,
      sphereCollar c ((b i).band (η * t, s), 0) = e (σ i) (ρ i s, t))
    (hmeet : ∀ i t, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ j,
      sphereCollar c ((b i).band (t, s), 0) ∈ range (e j) → j = σ i ∧ ∃ k : ℤ, |t - k| ≤ η) :
    CrossesRims c b e σ where
  width := η
  width_pos := hη.1
  width_lt := hη.2
  rim := ρ
  continuous_rim i := (hρ i).1
  norm_rim i s := (hρ i).2.2.2.le (mem_range_self s)
  periodic_rim i := (hρ i).2.1
  rim_injective_mod i := (hρ i).2.2.1
  exists_rim_eq i _ hv := (hρ i).2.2.2.ge hv
  apply_eq i t s hs := hsquare i s (abs_le.1 hs) t
  meet i j t s hs := hmeet i t s (abs_le.1 hs) j

/-- The part of a new solid torus over the middle half of the bottom of its groove: a slab. -/
def newSlab {M : Type*} (τ' : Fin m → ℝ × ℂ → M) (i : Fin m) (w : Slab) : M :=
  groovePoint τ' i ⟨(w.2 : ℝ) / 2, -1⟩ (κ.symm w.1.1)

/-- The part of a new solid torus over the rest of the boundary of its groove: a handle. -/
def newHandle {M : Type*} (τ' : Fin m → ℝ × ℂ → M) (i : Fin m) (p : planeDisc × unitInterval) : M :=
  groovePoint τ' i (grooveLoop (3 * (p.2 : ℝ) - 3 / 2)) (κ.symm p.1.1)

theorem grooveNorm_floor {t : ℝ} (ht : |t| ≤ 1) : grooveNorm ⟨t / 2, -1⟩ = 1 := by
  simp only [grooveNorm, neg_neg, abs_div, abs_two]
  exact max_eq_left (by linarith)

theorem handleTime_mem (t : unitInterval) : 3 * (t : ℝ) - 3 / 2 ∈ Icc (-(3 / 2) : ℝ) (3 / 2) :=
  ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

theorem grooveNorm_handleTime (t : unitInterval) :
    grooveNorm (grooveLoop (3 * (t : ℝ) - 3 / 2)) = 1 := by
  have h := handleTime_mem t
  exact grooveNorm_grooveLoop (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)

theorem norm_κ_symm_le (v : planeDisc) : ‖κ.symm v.1‖ ≤ 1 := by
  rw [κ.symm.norm_map]
  exact mem_closedBall_zero_iff.1 v.2

variable {hb : Pairwise (Disjoint on fun i => range (b i).band)}
  {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {ψ : SphereThree → M} {τ' : Fin m → ℝ × ℂ → M}
  (G : (surfaceLink c b hb).toLink.IsSurgeryGluing o (surfaceTube c b) ψ τ')
include G

theorem isEmbedding_newSlab [T2Space M] (i : Fin m) : IsEmbedding (newSlab τ' i) := by
  refine ((continuousOn_groovePoint G i).comp_continuous (f := fun w : Slab =>
    ((⟨(w.2 : ℝ) / 2, -1⟩ : ℂ), κ.symm w.1.1)) ?_ fun w =>
      ne_zero_of_grooveNorm_eq_one (grooveNorm_floor (abs_le.2 w.2.2))).isClosedEmbedding
      (fun w w' h => ?_) |>.isEmbedding
  · exact (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun w : Slab => ((w.2 : ℝ) / 2, (-1 : ℝ)))).prodMk (by fun_prop)
  · obtain ⟨-, h1, h2⟩ := groovePoint_injective G (grooveNorm_floor (abs_le.2 w.2.2))
      (grooveNorm_floor (abs_le.2 w'.2.2)) h
    exact Prod.ext (Subtype.ext (κ.symm.injective h2))
      (Subtype.ext (by simpa using congrArg Complex.re h1))

theorem isEmbedding_newHandle [T2Space M] (i : Fin m) : IsEmbedding (newHandle τ' i) := by
  refine ((continuousOn_groovePoint G i).comp_continuous (f := fun p : planeDisc × unitInterval =>
    (grooveLoop (3 * (p.2 : ℝ) - 3 / 2), κ.symm p.1.1)) ?_ fun p =>
      ne_zero_of_grooveNorm_eq_one (grooveNorm_handleTime p.2)).isClosedEmbedding
      (fun p q h => ?_) |>.isEmbedding
  · exact (continuous_grooveLoop.comp (by fun_prop)).prodMk (by fun_prop)
  · obtain ⟨-, h1, h2⟩ :=
      groovePoint_injective G (grooveNorm_handleTime p.2) (grooveNorm_handleTime q.2) h
    have := grooveLoop_injOn (handleTime_mem p.2) (handleTime_mem q.2) h1
    exact Prod.ext (Subtype.ext (κ.symm.injective h2)) (Subtype.ext (by linarith))

omit G [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The two ends of the handle are the faces of the slab. -/
theorem exists_newHandle_eq_face (i : Fin m) (v : planeDisc) {t : Icc (-1 : ℝ) 1}
    (ht : |(t : ℝ)| = 1) : ∃ p, newHandle τ' i p = newSlab τ' i (v, t) := by
  rcases abs_eq zero_le_one |>.1 ht with h | h
  · refine ⟨(v, 1), ?_⟩
    simp only [newHandle, newSlab, h, Icc.coe_one]
    rw [grooveLoop_of_one_le (by norm_num)]
    norm_num
  · refine ⟨(v, 0), ?_⟩
    simp only [newHandle, newSlab, h, Icc.coe_zero]
    rw [grooveLoop_of_le_neg_one (by norm_num)]
    norm_num

/-- A slab meets a handle just at its ends. -/
theorem abs_eq_one_of_newSlab_eq_newHandle {i j : Fin m} {w : Slab} {p : planeDisc × unitInterval}
    (h : newSlab τ' i w = newHandle τ' j p) : |(w.2 : ℝ)| = 1 := by
  obtain ⟨-, hw, -⟩ := groovePoint_injective G (grooveNorm_floor (abs_le.2 w.2.2))
    (grooveNorm_handleTime p.2) h
  refine (abs_le.2 w.2.2).antisymm (not_lt.1 fun hlt => ?_)
  refine grooveLoop_ne_floor (handleTime_mem p.2) (w := ⟨(w.2 : ℝ) / 2, -1⟩) rfl ?_ hw.symm
  simp only [abs_div, abs_two]
  linarith

omit G [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- Every point of the boundary of a groove has its disc in the slab or in the handle. -/
theorem groovePoint_mem_range {i : Fin m} {w z : ℂ} (hw : grooveNorm w = 1) (hz : ‖z‖ ≤ 1) :
    groovePoint τ' i w z ∈ range (newSlab τ' i) ∪ range (newHandle τ' i) := by
  have hv : κ z ∈ closedBall (0 : E2) 1 := by simpa using hz
  rcases exists_grooveLoop_eq hw with ⟨him, hre⟩ | ⟨x, hx, rfl⟩
  · refine .inl ⟨(⟨κ z, hv⟩, ⟨2 * w.re, by constructor <;> linarith [abs_lt.1 hre]⟩), ?_⟩
    simp only [newSlab, LinearIsometryEquiv.symm_apply_apply,
      mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    rw [← him]
  · refine .inr ⟨(⟨κ z, hv⟩, ⟨(x + 3 / 2) / 3, by
      constructor <;> linarith [hx.1, hx.2]⟩), ?_⟩
    simp only [newHandle, LinearIsometryEquiv.symm_apply_apply]
    congr 2
    ring

variable {W : Set SphereThree} (hside : ∀ p t, toSphereThree (c.toFun (p, t)) ∈ W ↔ 0 ≤ t)
include hside

theorem continuousOn_dentedMap [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] :
    ContinuousOn (ψ ∘ dent b c) W := fun x hx =>
  (G.exterior_localDiffeomorph _ (dent_notMem_sphereImage hside hb hx)).contMDiffAt.continuousAt
    |>.comp_continuousWithinAt (continuousOn_dent hside x hx)

theorem injOn_dentedMap : InjOn (ψ ∘ dent b c) W := fun _ hx _ hy h =>
  injOn_dent hb hx hy (G.exterior_injective (dent_notMem_sphereImage hside hb hx)
    (dent_notMem_sphereImage hside hb hy) h)

/-- A new slab misses the dented side. -/
theorem newSlab_notMem (i : Fin m) (w : Slab) : newSlab τ' i w ∉ (ψ ∘ dent b c) '' W := by
  rintro ⟨x, hx, e⟩
  obtain ⟨u, hre, hw, -, -⟩ := eq_of_dent_eq_groovePoint G hside hx
    (grooveNorm_floor (abs_le.2 w.2.2)) (norm_κ_symm_le w.1) e
  rw [grooveLoop_of_abs_le hre] at hw
  have h := congrArg Complex.im hw
  have := abs_le.2 w.2.2
  simp only [abs_div, abs_two] at h
  linarith

/-- A point of the dented side in a handle comes from the band. -/
theorem exists_band_of_mem_newHandle {x : SphereThree} (hx : x ∈ W) {i : Fin m}
    (h : (ψ ∘ dent b c) x ∈ range (newHandle τ' i)) :
    ∃ u s, |s| ≤ 1 ∧ x = sphereCollar c ((b i).band (u, s), 0) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨u, hre, -, -, rfl⟩ := eq_of_dent_eq_groovePoint G hside hx
    (grooveNorm_handleTime p.2) (norm_κ_symm_le p.1) hp.symm
  exact ⟨u, _, hre, rfl⟩

omit hside in
/-- A band point is on the side of its handle. -/
theorem band_mem_image_cylinderFrontier (i : Fin m) (u : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    (ψ ∘ dent b c) (sphereCollar c ((b i).band (u, s), 0)) ∈
      newHandle τ' i '' cylinderFrontier := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  refine ⟨(⟨κ (Circle.exp (2 * Real.pi * u)), by
      rw [mem_closedBall_zero_iff, κ.norm_map, Circle.norm_coe]⟩,
    ⟨(s + 3 / 2) / 3, by constructor <;> linarith⟩),
    .inl ((κ.norm_map _).trans (Circle.norm_coe _)), ?_⟩
  rw [comp_apply, ← groovePoint_grooveLoop G i u hs]
  simp only [newHandle, LinearIsometryEquiv.symm_apply_apply]
  congr 2
  ring

/-- The surgered side is the dented side with the new slabs and handles. -/
theorem notMem_image_compl_iff (x : M) :
    x ∉ ψ '' Wᶜ ↔ x ∈ (ψ ∘ dent b c) '' W ∨
      ∃ i, x ∈ range (newSlab τ' i) ∪ range (newHandle τ' i) := by
  constructor
  · intro hx
    rcases G.cover x with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    · have hqW : q ∈ W := not_not.1 fun h => hx ⟨q, h, rfl⟩
      by_cases hqd : q ∈ dent b c '' W
      · exact .inl (image_comp ψ (dent b c) W ▸ mem_image_of_mem ψ hqd)
      obtain ⟨i, w, z, hw, hz, e⟩ := exists_groovePoint_eq G hside hqW hq hqd
      exact .inr ⟨i, e ▸ groovePoint_mem_range hw hz⟩
    · set a : ℂ := ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ)
      have hN : 0 < grooveNorm a := grooveNorm_pos (Circle.coe_ne_zero _)
      refine .inr ⟨i, ?_⟩
      have hw : grooveNorm ((grooveNorm a)⁻¹ • a) = 1 := by
        rw [grooveNorm_smul (inv_nonneg.2 hN.le), inv_mul_cancel₀ hN.ne']
      convert groovePoint_mem_range (τ' := τ') (i := i) hw (z := 0) (by simp) using 1
      simp only [groovePoint, mul_zero, Complex.real_smul, Complex.arg_real_mul _ (inv_pos.2 hN),
        a, Circle.exp_arg]
      exact (Link.onSolidTorus_tubeCover (G.solid_periodic i) (t, 0)).symm
  · rintro (⟨y, hy, rfl⟩ | ⟨i, ⟨w, rfl⟩ | ⟨p, rfl⟩⟩)
    · rintro ⟨q, hq, e⟩
      refine hq (G.exterior_injective (disjoint_left.1 (disjoint_sphereImage_surfaceLink c b hb
        hside) (.inl hq)) (dent_notMem_sphereImage hside hb hy) e ▸ ?_)
      exact ((mem_image_dent_iff hside hb).1 ⟨y, hy, rfl⟩).1
    · exact groovePoint_notMem_image_compl G hside (grooveNorm_floor (abs_le.2 w.2.2))
        (norm_κ_symm_le w.1)
    · exact groovePoint_notMem_image_compl G hside (grooveNorm_handleTime p.2)
        (norm_κ_symm_le p.1)

section Grow

variable {e : Fin g → Slab → SphereThree} (he : SlabsInBody e W (middle c))
  {σ : Fin m → Fin g} (hr : CrossesRims c b e σ)

omit G hside in
/-- The ball with some of the handles and crossed slabs. -/
def grownBall (τ' : Fin m → ℝ × ℂ → M) (ψ : SphereThree → M) (c : LayerCollar F)
    (b : Fin m → SignedBand F) (W : Set SphereThree) (e : Fin g → Slab → SphereThree)
    (σ : Fin m → Fin g) (s : Finset (Fin m)) : Set M :=
  (ψ ∘ dent b c) '' slabComplement e W ∪
    ⋃ j ∈ s, range (newHandle τ' j) ∪ (ψ ∘ dent b c) '' range (e (σ j))

omit G hside in
/-- The faces of the crossed slab and the band between them. -/
def seam (ψ : SphereThree → M) (hr : CrossesRims c b e σ) (i : Fin m) : Set M :=
  (ψ ∘ dent b c) '' (e (σ i) '' {w | |(w.2 : ℝ)| = 1} ∪
    (fun q : ℝ × ℝ => sphereCollar c ((b i).band q, 0)) ''
      (Icc hr.width (1 - hr.width) ×ˢ Icc (-1) 1))

omit G hside in
include he hr in
/-- Between the slab's faces a band meets the slabs just in those faces. -/
theorem abs_eq_one_of_band_mem {i : Fin m} {u s : ℝ}
    (hu : u ∈ Icc hr.width (1 - hr.width)) (hs : |s| ≤ 1) {j : Fin g} {w : Slab}
    (h : sphereCollar c ((b i).band (u, s), 0) = e j w) :
    j = σ i ∧ |(w.2 : ℝ)| = 1 := by
  obtain ⟨rfl, k, hk⟩ := hr.meet i j u s hs ⟨w, h.symm⟩
  refine ⟨rfl, ?_⟩
  have hη := hr.width_pos
  obtain ⟨hk1, hk2⟩ := abs_le.1 hk
  have hk0 : k = 0 ∨ k = 1 := by
    have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hu.1]
    have h2 : (k : ℝ) < (2 : ℤ) := by push_cast; linarith [hu.2]
    rw [Int.cast_lt] at h1 h2
    omega
  suffices ∃ t : Icc (-1 : ℝ) 1, |(t : ℝ)| = 1 ∧
      (b i).band (u, s) = (b i).band (hr.width * t, s) by
    obtain ⟨t, ht, e'⟩ := this
    rw [e'] at h
    have := (he.isEmbedding (σ i)).injective ((hr.apply_eq i t s hs).symm.trans h)
    rw [← this]
    exact ht
  rcases hk0 with rfl | rfl
  · exact ⟨⟨1, by norm_num⟩, by norm_num, by
      rw [show u = hr.width by push_cast at hk2; linarith [hu.1]]; simp⟩
  · refine ⟨⟨-1, by norm_num⟩, by norm_num, ?_⟩
    rw [show u = hr.width * (-1) + ((1 : ℤ) : ℝ) by push_cast at hk1 ⊢; linarith [hu.2],
      (b i).isAnnularBand.apply_add_int]

omit G hside in
/-- A band point is between the faces of its slab or inside the slab. -/
theorem band_cases (i : Fin m) (u s : ℝ) :
    (∃ u' ∈ Icc hr.width (1 - hr.width), (b i).band (u, s) = (b i).band (u', s)) ∨
      ∃ t : Icc (-1 : ℝ) 1, (b i).band (u, s) = (b i).band (hr.width * t, s) := by
  have hη := hr.width_pos
  have hper : ∀ k : ℤ, (b i).band (u, s) = (b i).band (u + k, s) := fun k =>
    ((b i).isAnnularBand.apply_add_int u s k).symm
  have hf : u + ((-⌊u⌋ : ℤ) : ℝ) = Int.fract u := by push_cast; exact (sub_eq_add_neg _ _).symm
  rcases lt_or_ge (Int.fract u) hr.width with h | h
  · refine .inr ⟨⟨Int.fract u / hr.width, by
      constructor
      · linarith [div_nonneg (Int.fract_nonneg u) hη.le]
      · exact (div_le_one hη).2 h.le⟩, ?_⟩
    rw [hper (-⌊u⌋), hf, mul_div_cancel₀ _ hη.ne']
  rcases le_or_gt (Int.fract u) (1 - hr.width) with h' | h'
  · exact .inl ⟨_, ⟨h, h'⟩, by rw [hper (-⌊u⌋), hf]⟩
  · refine .inr ⟨⟨(Int.fract u - 1) / hr.width, by
      constructor
      · rw [le_div_iff₀ hη]; linarith
      · rw [div_le_one hη]; linarith [Int.fract_lt_one u]⟩, ?_⟩
    rw [hper (-⌊u⌋ - 1), mul_div_cancel₀ _ hη.ne']
    congr 2
    rw [← hf]; push_cast; ring

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] [T2Space M]

include he hr in
/-- The handle and then the crossed slab join the ball along discs. -/
theorem exists_grownBall_insert (hσ : Injective σ) {i : Fin m} {s : Finset (Fin m)} (his : i ∉ s)
    {χ : closedBall (0 : E3) 1 → M} (hχ : IsEmbedding χ)
    (hχr : range χ = grownBall τ' ψ c b W e σ s)
    (hχS : ∀ j ∉ s, seam ψ hr j ⊆ χ '' {p | ‖p.1‖ = 1}) :
    ∃ χ' : closedBall (0 : E3) 1 → M, IsEmbedding χ' ∧
      range χ' = grownBall τ' ψ c b W e σ (insert i s) ∧
      ∀ j ∉ insert i s, seam ψ hr j ⊆ χ' '' {p | ‖p.1‖ = 1} := by
  set η := hr.width with hη
  have hη0 := hr.width_pos
  have hη2 := hr.width_lt
  set Φ := ψ ∘ dent b c with hΦ
  have hΦc : ContinuousOn Φ W := continuousOn_dentedMap G hside
  have hΦi : InjOn Φ W := injOn_dentedMap G hside
  have heW : ∀ j w, e j w ∈ W := fun j w => he.range_subset j (mem_range_self w)
  have hbW : ∀ (j : Fin m) q, sphereCollar c ((b j).band q, 0) ∈ W := fun j q =>
    (hside _ _).2 le_rfl
  set S : Fin m → ℝ × ℝ → SphereThree := fun j q => sphereCollar c ((b j).band q, 0)
  set R : Set (ℝ × ℝ) := Icc η (1 - η) ×ˢ Icc (-1 : ℝ) 1
  -- the band between the faces
  obtain ⟨f₁, hf₁, hf₁r, -⟩ := exists_disc_of_rectangle (f := Φ ∘ S i) (a := η) (b := 1 - η)
    (a' := -1) (b' := 1) (by linarith) (by norm_num)
    (hΦc.comp ((isOpenEmbedding_sphereCollar c).continuous.comp
      (((b i).isAnnularBand.contMDiff.continuous).prodMk continuous_const)).continuousOn
      fun q _ => hbW i q)
    (fun p hp q hq h => by
      have e₁ := (isOpenEmbedding_sphereCollar c).injective (hΦi (hbW i p) (hbW i q) h)
      obtain ⟨h2, k, hk⟩ := (b i).isAnnularBand.injective_mod p q (Prod.ext_iff.1 e₁).1
      have hk1 : |(k : ℝ)| < 1 := abs_lt.2
        ⟨by linarith [hp.1.2, hq.1.1], by linarith [hp.1.1, hq.1.2]⟩
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
      rw [hk0, Int.cast_zero, add_zero] at hk
      exact Prod.ext hk.symm h2)
  have hf₁S : range f₁ ⊆ χ '' {p | ‖p.1‖ = 1} := by
    rw [hf₁r, image_comp]
    exact (image_mono subset_union_right).trans (hχS i his)
  obtain ⟨φH, hφH, hφHr, hφHS⟩ := exists_ball_of_cylinder (isEmbedding_newHandle G i)
  have hf₁H : range f₁ ⊆ φH '' {p | ‖p.1‖ = 1} := by
    rw [hf₁r, hφHS]
    rintro _ ⟨q, hq, rfl⟩
    exact band_mem_image_cylinderFrontier G i q.1 (abs_le.2 hq.2)
  -- a point of the side in the handle
  have hH : ∀ x ∈ W, Φ x ∈ range (newHandle τ' i) → Φ x ∈ range f₁ ∨
      ∃ (s' : ℝ) (t : Icc (-1 : ℝ) 1), |s'| ≤ 1 ∧ x = e (σ i) (hr.rim i s', t) := by
    intro x hx hxH
    obtain ⟨u, s', hs', rfl⟩ := exists_band_of_mem_newHandle G hside hx hxH
    rcases band_cases hr i u s' with ⟨u', hu', eq⟩ | ⟨t, eq⟩
    · refine .inl (hf₁r ▸ ⟨(u', s'), ⟨hu', abs_le.1 hs'⟩, ?_⟩)
      simp only [S, comp_apply, eq]
    · exact .inr ⟨s', t, hs', by rw [eq]; exact hr.apply_eq i t s' hs'⟩
  -- a handle of another band
  have hother : ∀ j ∈ s, ∀ x ∈ W, Φ x ∈ range (newHandle τ' j) → x ∉ range (e (σ i)) := by
    intro j hj x hx hxH hxe
    obtain ⟨u, s', hs', rfl⟩ := exists_band_of_mem_newHandle G hside hx hxH
    exact his (hσ (hr.meet j (σ i) u s' hs' hxe).1 ▸ hj)
  obtain ⟨χ₁, hχ₁, hχ₁r, hχ₁S⟩ := exists_isEmbedding_union_of_disc hχ hφH hf₁ hf₁S hf₁H (by
    rw [hχr, hφHr]
    rintro _ ⟨hy, p, rfl⟩
    rcases hy with ⟨x, hx, e'⟩ | hy
    · rcases hH x hx.1 ⟨p, e'.symm⟩ with h | ⟨s', t, hs', rfl⟩
      · exact e' ▸ h
      obtain ⟨b', hb'⟩ := (slab_mem_slabComplement_iff he.isEmbedding he.range_subset
        he.disjoint).1 hx
      simp only at hb'
      rw [← e', hf₁r, hb', ← hr.apply_eq i (faceLevel b') s' hs']
      cases b'
      · refine ⟨(1 - η, s'), ⟨⟨by linarith, le_rfl⟩, abs_le.1 hs'⟩, ?_⟩
        simp only [S, comp_apply]
        rw [show (1 - η, s') = (η * (faceLevel false : ℝ) + ((1 : ℤ) : ℝ), s') by
          simp [faceLevel]; ring, (b i).isAnnularBand.apply_add_int]
        rfl
      · refine ⟨(η, s'), ⟨⟨le_rfl, by linarith⟩, abs_le.1 hs'⟩, ?_⟩
        simp [S, faceLevel, sphereCollar, hη, hΦ]
    · obtain ⟨j, hj, ⟨p', hp'⟩ | ⟨x, ⟨w, rfl⟩, e'⟩⟩ := mem_iUnion₂.1 hy
      · exact absurd (groovePoint_injective G (grooveNorm_handleTime p'.2)
          (grooveNorm_handleTime p.2) hp').1 fun h => his (h ▸ hj)
      · obtain ⟨u, s', hs', h⟩ :=
          exists_band_of_mem_newHandle G hside (heW _ w) ⟨p, e'.symm⟩
        exact absurd (hσ (hr.meet i (σ j) u s' hs' ⟨w, h⟩).1) fun h => his (h ▸ hj))
  -- the crossed slab, and the part of its sphere which meets the rest
  obtain ⟨φQ, f₂, hφQ, hQr, hf₂, hf₂Q, hJ₂⟩ := exists_slab_disc (f := Φ ∘ e (σ i))
    ((hΦc.comp_continuous (he.isEmbedding (σ i)).continuous (heW _)).isClosedEmbedding
      fun v w h => (he.isEmbedding (σ i)).injective (hΦi (heW _ v) (heW _ w) h)).isEmbedding
    (hr.continuous_rim i) (hr.norm_rim i) (hr.periodic_rim i) (hr.rim_injective_mod i)
    (hr.exists_rim_eq i)
  rw [range_comp] at hQr
  -- these points are in the sphere of the ball with the handle
  have hcl : IsClosed (χ₁ '' {p | ‖p.1‖ = 1}) :=
    ((isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      hχ₁.continuous).isClosed
  have hfaceB : ∀ {v : closedBall (0 : E2) 1} {t : Icc (-1 : ℝ) 1}, |(t : ℝ)| = 1 →
      Φ (e (σ i) (v, t)) ∈ χ₁ '' {p | ‖p.1‖ = 1} := by
    intro v t ht
    set γ : ℝ → M := fun r => Φ (e (σ i) (⟨(projIcc (0 : ℝ) 1 zero_le_one r : ℝ) • v.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (projIcc (0 : ℝ) 1 zero_le_one r).2.1]
      exact mul_le_one₀ (projIcc (0 : ℝ) 1 zero_le_one r).2.2 (norm_nonneg _)
        (mem_closedBall_zero_iff.1 v.2)⟩, t))
    have hγ : Continuous γ := hΦc.comp_continuous ((he.isEmbedding (σ i)).continuous.comp
      ((((continuous_subtype_val.comp continuous_projIcc).smul continuous_const).subtype_mk
        _).prodMk continuous_const)) fun _ => heW _ _
    have hin : Ico (0 : ℝ) 1 ⊆ γ ⁻¹' (χ₁ '' {p | ‖p.1‖ = 1}) := fun r hr' => by
      refine hχ₁S ⟨.inl (hχS i his (mem_image_of_mem _ (.inl ⟨_, ht, rfl⟩))), ?_⟩
      rw [hf₁r]
      rintro ⟨q, hq, e'⟩
      have h := hΦi (hbW i q) (heW _ _) e'
      have hm : sphereCollar c ((b i).band q, 0) ∈ middle c := ⟨(b i).band q, rfl⟩
      rw [h] at hm
      have hn := (he.mem_iff (σ i) _).1 hm
      simp only [projIcc_of_mem _ (Ico_subset_Icc_self hr'), norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hr'.1] at hn
      nlinarith [mem_closedBall_zero_iff.1 v.2, hr'.2, hr'.1]
    have h1 := closure_minimal hin (hcl.preimage hγ)
      (by rw [closure_Ico (zero_ne_one' ℝ)]; exact ⟨zero_le_one, le_rfl⟩ :
        (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1))
    simpa [γ] using h1
  have hJS : range f₂ ⊆ χ₁ '' {p | ‖p.1‖ = 1} := by
    rw [hJ₂]
    rintro _ ⟨⟨v, t⟩, hw, rfl⟩
    by_cases ht : |(t : ℝ)| = 1
    · exact hfaceB ht
    obtain ⟨x, hx, rfl⟩ := hw.resolve_left ht
    have he' := (hr.apply_eq i t x hx).symm
    refine hχ₁S ⟨.inr ?_, ?_⟩
    · rw [hφHS, comp_apply, he']
      exact band_mem_image_cylinderFrontier G i _ hx
    rw [hf₁r]
    rintro ⟨q, hq, e'⟩
    exact ht (abs_eq_one_of_band_mem he hr hq.1 (abs_le.2 hq.2) (hΦi (hbW i q) (heW _ _) e')).2
  obtain ⟨χ₂, hχ₂, hχ₂r, hχ₂S⟩ := exists_isEmbedding_union_of_disc hχ₁ hφQ hf₂ hJS
    hf₂Q (by
    rw [hχ₁r, hχr, hφHr, hQr, hJ₂]
    rintro _ ⟨hy, _, ⟨w, rfl⟩, rfl⟩
    refine ⟨w, ?_, rfl⟩
    rcases hy with (⟨x, hx, e'⟩ | hy) | hy
    · obtain rfl := hΦi hx.1 (heW _ w) e'
      obtain ⟨b', hb'⟩ := (slab_mem_slabComplement_iff he.isEmbedding he.range_subset
        he.disjoint).1 hx
      exact .inl (hb' ▸ abs_faceLevel b')
    · obtain ⟨j, hj, hy | ⟨_, ⟨w', rfl⟩, e'⟩⟩ := mem_iUnion₂.1 hy
      · exact (hother j hj _ (heW _ w) hy (mem_range_self w)).elim
      · exact absurd (hσ (slab_apply_eq he.isEmbedding he.disjoint
          (hΦi (heW _ _) (heW _ _) e')).1) fun h => his (h ▸ hj)
    · obtain ⟨u, s', hs', h⟩ := exists_band_of_mem_newHandle G hside (heW _ w) hy
      rcases band_cases hr i u s' with ⟨u', hu', eq⟩ | ⟨t, eq⟩
      · rw [eq] at h
        exact .inl (abs_eq_one_of_band_mem he hr hu' hs' h.symm).2
      · rw [eq] at h
        have h' := (he.isEmbedding (σ i)).injective (h.trans (hr.apply_eq i t s' hs'))
        exact .inr ⟨s', hs', congrArg Prod.fst h'⟩)
  refine ⟨χ₂, hχ₂, ?_, fun j hj => ?_⟩
  · rw [hχ₂r, hχ₁r, hχr, hφHr, hQr]
    simp only [grownBall, Finset.set_biUnion_insert]
    ac_rfl
  obtain ⟨hji, hjs⟩ := not_or.1 (Finset.mem_insert.not.1 hj)
  -- the later seams stay in the sphere
  rintro _ ⟨x, hx, rfl⟩
  have hxW : x ∈ W := by
    rcases hx with ⟨w, -, rfl⟩ | ⟨q, -, rfl⟩
    exacts [heW _ w, hbW j q]
  have hxi : x ∉ range (e (σ i)) := by
    rcases hx with ⟨w, -, rfl⟩ | ⟨q, hq, rfl⟩
    · rintro ⟨w', h⟩
      exact hji (hσ (slab_apply_eq he.isEmbedding he.disjoint h).1).symm
    · intro h
      exact hji (hσ (hr.meet j (σ i) q.1 q.2 (abs_le.2 hq.2) h).1).symm
  refine hχ₂S ⟨.inl (hχ₁S ⟨.inl (hχS j hjs (mem_image_of_mem _ hx)), ?_⟩), ?_⟩
  · rw [hf₁r]
    rintro ⟨q, hq, e'⟩
    obtain rfl := hΦi (hbW i q) hxW e'
    rcases hx with ⟨w, -, h⟩ | ⟨q', -, h⟩
    · exact hji (hσ (hr.meet i (σ j) q.1 q.2 (abs_le.2 hq.2) ⟨w, h⟩).1)
    · exact disjoint_left.1 (hb hji) ⟨q', rfl⟩ ⟨q, congrArg Prod.fst
        ((isOpenEmbedding_sphereCollar c).injective h).symm⟩
  · rw [hJ₂]
    rintro ⟨w, -, e'⟩
    exact hxi ⟨w, hΦi (heW _ w) hxW e'⟩

end Grow

section Surgered

variable {e : Fin g → Slab → SphereThree} (he : SlabsInBody e W (middle c))
  (hopen : IsOpen (W \ middle c))

omit G hside in
/-- The collar of the surface in the surgered manifold, its levels squeezed below those of the
link. -/
def surgeredCollar (ψ : SphereThree → M) (c : LayerCollar F) (a : F × ℝ) : M :=
  ψ (sphereCollar c (a.1, Real.arctan a.2 / Real.pi))

omit G hside in
/-- The squeezed levels are below one. -/
theorem arctan_div_pi_lt_one (t : ℝ) : Real.arctan t / Real.pi < 1 := by
  rw [div_lt_one Real.pi_pos]
  linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]

omit G hside [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The squeezed collar is off the link. -/
theorem sphereCollar_arctan_notMem (a : F × ℝ) :
    sphereCollar c (a.1, Real.arctan a.2 / Real.pi) ∉
      (surfaceLink c b hb).toLink.sphereImage := fun h => by
  obtain ⟨y, hy, e'⟩ := h
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
  have h1 := congrArg Prod.snd (c.injective (toSphereThree_injective e'))
  simp only at h1
  linarith [arctan_div_pi_lt_one a.2]

omit hside in
/-- The squeezed collar is an open collar. -/
theorem isOpenEmbedding_surgeredCollar : IsOpenEmbedding (surgeredCollar ψ c) := by
  have := G.t2Space
  let K : F × ℝ → ↥((surfaceLink c b hb).toLink.sphereImage)ᶜ := fun a =>
    ⟨_, sphereCollar_arctan_notMem (hb := hb) a⟩
  have harctan : IsOpenEmbedding Real.arctan :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding
  have hsub : IsOpenEmbedding
      (Subtype.val : ↥((surfaceLink c b hb).toLink.sphereImage)ᶜ → SphereThree) :=
    ((surfaceLink c b hb).toLink.isCompact_image.image
      continuous_toSphereThree).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
  have hK : IsOpenEmbedding K := IsOpenEmbedding.of_comp _ hsub
    ((isOpenEmbedding_sphereCollar c).comp (IsOpenEmbedding.id.prodMap
      ((Homeomorph.mulRight₀ Real.pi⁻¹
        (inv_ne_zero Real.pi_ne_zero)).isOpenEmbedding.comp harctan)))
  obtain ⟨hT, -, -, hm, hE⟩ := G.exists_coresHomeomorph
  exact ((SolidTorusCore.isOpen_coresCompl hT).isOpenEmbedding_subtypeVal.comp
    hE.homeomorph.isOpenEmbedding).comp hK

omit G hside [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The squeezed collar starts at the surface. -/
theorem surgeredCollar_zero (p : F) :
    surgeredCollar ψ c (p, 0) = ψ (toSphereThree (c.toFun (p, 0))) := by
  simp [surgeredCollar, sphereCollar]

/-- The surgered side is the side of non-negative levels. -/
theorem surgeredCollar_mem_iff (a : F × ℝ) :
    surgeredCollar ψ c a ∈ (ψ '' Wᶜ)ᶜ ↔ 0 ≤ a.2 := by
  have hlev : 0 ≤ Real.arctan a.2 / Real.pi ↔ 0 ≤ a.2 := by
    rw [le_div_iff₀ Real.pi_pos, zero_mul, ← Real.arctan_zero,
      Real.arctan_strictMono.le_iff_le, Real.arctan_zero]
  rw [mem_compl_iff, ← hlev, ← hside a.1 (Real.arctan a.2 / Real.pi)]
  refine ⟨fun h => not_not.1 fun hn => h ⟨_, hn, rfl⟩, fun h => ?_⟩
  rintro ⟨q, hq, e'⟩
  exact hq (G.exterior_injective (disjoint_left.1
    (disjoint_sphereImage_surfaceLink c b hb hside) (.inl hq))
    (sphereCollar_arctan_notMem (hb := hb) a) e' ▸ h)

/-- The other side is the side of non-positive levels. -/
theorem surgeredCollar_mem_image_iff (a : F × ℝ) :
    surgeredCollar ψ c a ∈ ψ '' (Wᶜ ∪ middle c) ↔ a.2 ≤ 0 := by
  rw [image_union, mem_union]
  rcases lt_trichotomy a.2 0 with h | h | h
  · refine iff_of_true (.inl (not_not.1 fun hn => ?_)) h.le
    exact h.not_ge ((surgeredCollar_mem_iff G hside a).1 hn)
  · refine iff_of_true (.inr ⟨toSphereThree (c.toFun (a.1, 0)), ⟨a.1, rfl⟩, ?_⟩) h.le
    rw [← surgeredCollar_zero (ψ := ψ) (c := c), ← h]
  · refine iff_of_false (not_or.2 ⟨(surgeredCollar_mem_iff G hside a).2 h.le, ?_⟩) h.not_ge
    rintro ⟨_, ⟨p, rfl⟩, e'⟩
    have := (isOpenEmbedding_surgeredCollar G).injective
      ((surgeredCollar_zero (ψ := ψ) (c := c) p).trans e')
    exact h.ne (congrArg Prod.snd this)

include hopen in
/-- The surgered side is a manifold with boundary the surface. -/
theorem isTopologicalManifoldWithBoundary_surgered [T2Space M] [CompactSpace M] :
    IsTopologicalManifoldWithBoundary 3 ↑((ψ '' Wᶜ)ᶜ) ∧
      Subtype.val '' manifoldBoundary 3 ↑((ψ '' Wᶜ)ᶜ) = ψ '' middle c := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hC := (isOpenEmbedding_surgeredCollar G).comp
    ((Homeomorph.refl F).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding
  have hS : (range fun p : F => (surgeredCollar ψ c ∘
      (Homeomorph.refl F).prodCongr (Homeomorph.neg ℝ)) (p, 0)) = ψ '' middle c := by
    rw [middle, ← range_comp]
    refine congrArg range (funext fun p => ?_)
    simp [surgeredCollar_zero]
  have h := isTopologicalManifoldWithBoundary_of_sideCollar
    manifoldInterior_eq_univ_of_chartedSpace hC (U := (ψ '' Wᶜ)ᶜ) (fun a => ?_) ?_
  · exact ⟨h.1, h.2.trans hS⟩
  · exact (surgeredCollar_mem_iff G hside _).trans neg_nonneg
  · rw [hS, Set.sdiff_eq, ← compl_union, ← image_union]
    refine (IsCompact.image_of_continuousOn ?_ fun q hq =>
      (G.exterior_localDiffeomorph q (disjoint_left.1
        (disjoint_sphereImage_surfaceLink c b hb hside) hq)).contMDiffAt.continuousAt
      |>.continuousWithinAt).isClosed.isOpen_compl
    rw [show Wᶜ ∪ middle c = (W \ middle c)ᶜ by rw [Set.sdiff_eq, compl_inter, compl_compl]]
    exact hopen.isClosed_compl.isCompact

variable {σ : Fin m → Fin g} (hr : CrossesRims c b e σ)
include he hr

omit G hside hopen in
/-- The rims of the slabs not crossed are off the dents. -/
theorem dent_slab_rim (hb : Pairwise (Disjoint on fun i => range (b i).band)) {j : Fin g}
    (hj : j ∉ range σ) {w : Slab} (hw : ‖(w.1 : E2)‖ = 1) :
    ∃ p, e j w = sphereCollar c (p, 0) ∧ tent b p = 0 ∧ dent b c (e j w) = e j w := by
  obtain ⟨p, hp⟩ := (he.mem_iff j w).2 hw
  have ht : tent b p = 0 := by
    refine le_antisymm (not_lt.1 fun hpos => ?_) (tent_mem_Icc hb p).1
    obtain ⟨i, q, rfl, hq, -⟩ := exists_of_tent_pos hb hpos
    exact hj ⟨i, (hr.meet i j q.1 q.2 hq.le ⟨w, hp.symm⟩).1.symm⟩
  refine ⟨p, hp.symm, ht, ?_⟩
  rw [show e j w = sphereCollar c (p, 0) from hp.symm, dent_apply, ht]
  simp [lift]

end Surgered

omit G hside in
/-- Surgery along band cores pushed into a side gives a side cut into a ball by slabs over the
cores and the slabs not crossed. -/
theorem exists_surgeredSide [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] [T2Space M]
    [CompactSpace M] (hb : Pairwise (Disjoint on fun i => range (b i).band))
    (hM : (surfaceLink c b hb).IsSurgeryPresentation o) {W : Set SphereThree}
    (hside : ∀ p t, toSphereThree (c.toFun (p, t)) ∈ W ↔ 0 ≤ t)
    (hopen : IsOpen (W \ middle c)) {e : Fin g → Slab → SphereThree}
    (he : SlabsInBody e W (middle c))
    (hball : Nonempty (slabComplement e W ≃ₜ closedBall (0 : E3) 1))
    {σ : Fin m → Fin g} (hσ : Injective σ) (hr : CrossesRims c b e σ) :
    ∃ (ψ : SphereThree → M) (τ' : Fin m → ℝ × ℂ → M) (e' : Fin g → Slab → M),
      (surfaceLink c b hb).toLink.IsSurgeryGluing o (surfaceTube c b) ψ τ' ∧
      SlabsInBody e' (ψ '' Wᶜ)ᶜ (ψ '' middle c) ∧
      Nonempty (slabComplement e' (ψ '' Wᶜ)ᶜ ≃ₜ closedBall (0 : E3) 1) ∧
      (∀ i, e' (σ i) '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
        ψ '' ((fun p => toSphereThree (c.toFun (p, 0))) '' (b i).core.range)) ∧
      ∀ j ∉ range σ, e' j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} =
        ψ '' (e j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0}) := by
  classical
  obtain ⟨ψ, τ', G⟩ : ∃ (ψ : SphereThree → M) (τ' : Fin m → ℝ × ℂ → M),
      (surfaceLink c b hb).toLink.IsSurgeryGluing o (surfaceTube c b) ψ τ' :=
    hM.exists_gluing_along (hasTubeFramings_surfaceTube c b hb)
  set Φ := ψ ∘ dent b c
  have hΦc : ContinuousOn Φ W := continuousOn_dentedMap G hside
  have hΦi : InjOn Φ W := injOn_dentedMap G hside
  have heW : ∀ j w, e j w ∈ W := fun j w => he.range_subset j (mem_range_self w)
  have hmidL := disjoint_sphereImage_surfaceLink c b hb hside
  set e' : Fin g → Slab → M := extend σ (newSlab τ') fun j => Φ ∘ e j
  have heσ : ∀ i, e' (σ i) = newSlab τ' i := fun i => hσ.extend_apply _ _ i
  have heo : ∀ j, j ∉ range σ → e' j = Φ ∘ e j := fun j hj => extend_apply' _ _ _ hj
  -- membership in the new side
  have hW' : ∀ x, x ∈ (ψ '' Wᶜ)ᶜ ↔ x ∈ Φ '' W ∨
      ∃ i, x ∈ range (newSlab τ' i) ∪ range (newHandle τ' i) := fun x =>
    notMem_image_compl_iff G hside x
  obtain ⟨hman, hbd⟩ := isTopologicalManifoldWithBoundary_surgered G hside hopen
  have hcpt : IsCompact (ψ '' Wᶜ)ᶜ := by
    refine IsClosed.isCompact ?_
    rw [show (ψ '' Wᶜ)ᶜ = Φ '' W ∪ ⋃ i, range (newSlab τ' i) ∪ range (newHandle τ' i) from
      Set.ext fun x => (hW' x).trans (by simp)]
    exact (he.isCompact.image_of_continuousOn hΦc).isClosed.union
      (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (isEmbedding_newSlab G i).continuous).isClosed.union
        (isCompact_range (isEmbedding_newHandle G i).continuous).isClosed)
  have hemb : ∀ j, IsEmbedding (e' j) := fun j => by
    by_cases hj : j ∈ range σ
    · obtain ⟨i, rfl⟩ := hj
      exact heσ i ▸ isEmbedding_newSlab G i
    · rw [heo j hj]
      exact ((hΦc.comp_continuous (he.isEmbedding j).continuous (heW j)).isClosedEmbedding
        fun v w h => (he.isEmbedding j).injective (hΦi (heW j v) (heW j w) h)).isEmbedding
  have hmem : ∀ j w, e' j w ∈ ψ '' middle c ↔ ‖(w.1 : E2)‖ = 1 := fun j w => by
    by_cases hj : j ∈ range σ
    · obtain ⟨i, rfl⟩ := hj
      simp only [heσ, newSlab]
      rw [groovePoint_mem_middle_iff G hside (grooveNorm_floor (abs_le.2 w.2.2))
        (norm_κ_symm_le w.1)]
      simp [κ.symm.norm_map]
    rw [heo j hj]
    constructor
    · rintro ⟨y, hy, e'⟩
      obtain rfl := G.exterior_injective (disjoint_left.1 hmidL (.inr hy))
        (dent_notMem_sphereImage hside hb (heW j w)) e'
      obtain ⟨p, hp, -⟩ := (dent_mem_middle_iff hside hb (heW j w)).1 hy
      exact (he.mem_iff j w).1 (hp ▸ ⟨p, rfl⟩)
    · intro hw
      obtain ⟨p, -, -, hfix⟩ := dent_slab_rim he hr hb hj hw
      exact ⟨e j w, (he.mem_iff j w).2 hw, congrArg ψ hfix.symm⟩
  have hdisj : ∀ j k v w, e' j v = e' k w → j = k := by
    intro j k v w h
    by_cases hj : j ∈ range σ <;> by_cases hk : k ∈ range σ
    · obtain ⟨i, rfl⟩ := hj
      obtain ⟨l, rfl⟩ := hk
      rw [heσ, heσ] at h
      exact congrArg σ (groovePoint_injective G (grooveNorm_floor (abs_le.2 v.2.2))
        (grooveNorm_floor (abs_le.2 w.2.2)) h).1
    · obtain ⟨i, rfl⟩ := hj
      rw [heσ, heo k hk] at h
      exact (newSlab_notMem G hside i v ⟨_, heW k w, h.symm⟩).elim
    · obtain ⟨l, rfl⟩ := hk
      rw [heσ, heo j hj] at h
      exact (newSlab_notMem G hside l w ⟨_, heW j v, h⟩).elim
    · rw [heo j hj, heo k hk] at h
      exact (slab_apply_eq he.isEmbedding he.disjoint (hΦi (heW j v) (heW k w) h)).1
  have hslabs : SlabsInBody e' (ψ '' Wᶜ)ᶜ (ψ '' middle c) :=
    { isManifold := hman
      isCompact := hcpt
      boundary_eq := hbd
      isEmbedding := hemb
      range_subset := fun j => by
        rintro _ ⟨w, rfl⟩
        by_cases hj : j ∈ range σ
        · obtain ⟨i, rfl⟩ := hj
          exact (hW' _).2 (.inr ⟨i, .inl ⟨w, (congrFun (heσ i) w).symm⟩⟩)
        · exact (hW' _).2 (.inl ⟨_, heW j w, (congrFun (heo j hj) w).symm⟩)
      mem_iff := hmem
      disjoint := fun j k hne => disjoint_left.2 fun _ ⟨v, hv⟩ ⟨w, hw⟩ =>
        hne (hdisj j k v w (hv.trans hw.symm)) }
  -- the complement of the new slabs
  have hK : slabComplement e' (ψ '' Wᶜ)ᶜ = grownBall τ' ψ c b W e σ Finset.univ := by
    ext x
    have hint : ∀ {j}, j ∉ range σ → ∀ w : Slab, |(w.2 : ℝ)| < 1 →
        Φ (e j w) ∈ ⋃ k, slabInterior e' k := fun {j} hj w hw =>
      mem_iUnion.2 ⟨j, w, hw, congrFun (heo j hj) w⟩
    constructor
    · rintro ⟨hx, hxI⟩
      rcases (hW' x).1 hx with ⟨y, hy, rfl⟩ | ⟨i, ⟨w, rfl⟩ | hx⟩
      · by_cases hyB : y ∈ slabComplement e W
        · exact .inl ⟨y, hyB, rfl⟩
        obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 (not_not.1 fun h => hyB ⟨hy, h⟩)
        by_cases hj : j ∈ range σ
        · obtain ⟨i, rfl⟩ := hj
          exact .inr (mem_iUnion₂.2 ⟨i, Finset.mem_univ i, .inr ⟨_, mem_range_self w, rfl⟩⟩)
        · exact absurd (hint hj w hw) hxI
      · refine .inr (mem_iUnion₂.2 ⟨i, Finset.mem_univ i, .inl ?_⟩)
        have hw : |(w.2 : ℝ)| = 1 := (abs_le.2 w.2.2).antisymm (not_lt.1 fun hw =>
          hxI (mem_iUnion.2 ⟨σ i, w, hw, congrFun (heσ i) w⟩))
        exact exists_newHandle_eq_face i w.1 hw
      · exact .inr (mem_iUnion₂.2 ⟨i, Finset.mem_univ i, .inl hx⟩)
    · intro hx
      refine ⟨(hW' x).2 ?_, ?_⟩
      · rcases hx with ⟨y, hy, rfl⟩ | hx
        · exact .inl ⟨y, hy.1, rfl⟩
        obtain ⟨i, -, hx | ⟨_, ⟨w, rfl⟩, rfl⟩⟩ := mem_iUnion₂.1 hx
        · exact .inr ⟨i, .inr hx⟩
        · exact .inl ⟨_, heW _ w, rfl⟩
      · intro hxI
        obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hxI
        by_cases hj : j ∈ range σ
        · obtain ⟨i, rfl⟩ := hj
          rw [heσ] at hx
          rcases hx with ⟨y, hy, h⟩ | hx
          · exact newSlab_notMem G hside i w ⟨y, hy.1, h⟩
          obtain ⟨l, -, ⟨p, hp⟩ | ⟨y, hy, h⟩⟩ := mem_iUnion₂.1 hx
          · exact (hw.trans_eq (abs_eq_one_of_newSlab_eq_newHandle G hp.symm).symm).false
          · exact newSlab_notMem G hside i w ⟨y, he.range_subset _ hy, h⟩
        · rw [heo j hj] at hx
          rcases hx with ⟨y, hy, h⟩ | hx
          · obtain rfl := hΦi hy.1 (heW j w) h
            exact hy.2 (mem_iUnion.2 ⟨j, w, hw, rfl⟩)
          obtain ⟨l, -, hp | ⟨_, ⟨v, rfl⟩, h⟩⟩ := mem_iUnion₂.1 hx
          · obtain ⟨u, s, hs, h⟩ := exists_band_of_mem_newHandle G hside (heW j w) hp
            exact hj ⟨l, (hr.meet l j u s hs ⟨w, h⟩).1.symm⟩
          · exact hj ⟨l, (slab_apply_eq he.isEmbedding he.disjoint
              (hΦi (heW _ v) (heW j w) h)).1⟩
  -- the old ball
  obtain ⟨h₀⟩ := hball
  have hgrow : ∀ s : Finset (Fin m), ∃ χ : closedBall (0 : E3) 1 → M, IsEmbedding χ ∧
      range χ = grownBall τ' ψ c b W e σ s ∧ ∀ j ∉ s, seam ψ hr j ⊆ χ '' {p | ‖p.1‖ = 1} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun p => Φ (h₀.symm p).1, ((hΦc.comp_continuous
        (continuous_subtype_val.comp h₀.symm.continuous) fun p => (h₀.symm p).2.1
        ).isClosedEmbedding fun p q h => h₀.symm.injective
          (Subtype.ext (hΦi (h₀.symm p).2.1 (h₀.symm q).2.1 h))).isEmbedding, ?_, fun j _ => ?_⟩
      · rw [show (fun p => Φ (h₀.symm p).1) = Φ ∘ Subtype.val ∘ h₀.symm from rfl, range_comp,
          h₀.symm.surjective.range_comp, Subtype.range_coe]
        simp [grownBall, Φ]
      rintro _ ⟨x, hx, rfl⟩
      have hxB : x ∈ slabComplement e W ∧
          (x ∈ middle c ∨ ∃ p, x ∈ range (slabFace e p)) := by
        rcases hx with ⟨w, hw, rfl⟩ | ⟨q, hq, rfl⟩
        · obtain ⟨b', hb'⟩ := exists_eq_faceLevel hw
          exact ⟨(slab_mem_slabComplement_iff he.isEmbedding he.range_subset he.disjoint).2
            ⟨b', hb'⟩, .inr ⟨(σ j, b'), w.1, congrArg (e (σ j)) (Prod.ext rfl hb'.symm)⟩⟩
        · refine ⟨⟨(hside _ _).2 le_rfl, fun h => ?_⟩, .inl ⟨(b j).band q, rfl⟩⟩
          obtain ⟨k, w, hw, h'⟩ := mem_iUnion.1 h
          exact (abs_eq_one_of_band_mem he hr hq.1 (abs_le.2 hq.2) h'.symm).2.not_lt hw
      have hconn : IsPreconnected (slabComplement e W) := by
        have : PreconnectedSpace (closedBall (0 : E3) 1) :=
          Subtype.preconnectedSpace (convex_closedBall (0 : E3) 1).isPreconnected
        simpa [h₀.symm.surjective.range_comp] using
          isPreconnected_range (continuous_subtype_val.comp h₀.symm.continuous)
      have heq : connectedComponentIn (slabComplement e W) x = slabComplement e W :=
        hconn.connectedComponentIn hxB.1
      have h := (he.norm_apply_eq_one_iff ((Homeomorph.setCongr heq).trans h₀)
        ⟨x, heq.symm ▸ hxB.1⟩).2 hxB.2
      exact ⟨h₀ ⟨x, hxB.1⟩, h, by simp [Φ]⟩
    | insert i s his ih =>
      obtain ⟨χ, hχ, hχr, hχS⟩ := ih
      exact exists_grownBall_insert G hside he hr hσ his hχ hχr hχS
  obtain ⟨χ, hχ, hχr, -⟩ := hgrow Finset.univ
  refine ⟨ψ, τ', e', G, hslabs,
    ⟨(hχ.toHomeomorph.trans (Homeomorph.setCongr (hχr.trans hK.symm))).symm⟩, fun i => ?_,
    fun j hj => ?_⟩
  · -- the rim over the core
    have hfloor : (⟨0 / 2, -1⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.im h
    have key : ∀ u, groovePoint τ' i ⟨0 / 2, -1⟩ (Circle.exp (2 * Real.pi * u) : ℂ) =
        ψ (toSphereThree (c.toFun ((b i).core u, 0))) := fun u => by
      have h := groovePoint_eq G i hfloor u one_pos
      rw [Complex.ofReal_one, one_mul] at h
      rw [h]
      simp [sphereCollar, SignedBand.core]
    rw [heσ]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
      obtain ⟨r, u, hr', e'⟩ := exists_polar_time (z := κ.symm v.1) fun h => by
        simp [← κ.symm.norm_map, h] at hv
      obtain rfl : r = 1 := by
        rw [← norm_radius_mul hr' (Circle.exp (2 * Real.pi * u)), ← e', κ.symm.norm_map]
        exact hv
      rw [Complex.ofReal_one, one_mul] at e'
      simp only [newSlab, e', show (t : ℝ) = 0 from ht, key u]
      exact mem_image_of_mem ψ (mem_image_of_mem _ (mem_range_self u))
    · rintro _ ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(⟨κ (Circle.exp (2 * Real.pi * u)), by
        rw [mem_closedBall_zero_iff, κ.norm_map, Circle.norm_coe]⟩, ⟨0, by norm_num⟩),
        ⟨(κ.norm_map _).trans (Circle.norm_coe _), rfl⟩, ?_⟩
      simp only [newSlab, LinearIsometryEquiv.symm_apply_apply]
      exact key u
  · rw [heo j hj, image_image]
    refine image_congr fun w hw => ?_
    obtain ⟨p, -, -, hfix⟩ := dent_slab_rim he hr hb hj hw.1
    exact congrArg ψ hfix

end Canon.SurgeryDiagram
