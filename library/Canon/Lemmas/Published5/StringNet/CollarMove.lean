import Canon.Lemmas.FurtherTheorems.AnnularNets.HeightMap
import Canon.Lemmas.Published5.StringNet.CollarMap
import Canon.Lemmas.Published5.StringNet.DiscMove
import Canon.Lemmas.Published5.StringNet.Slide

/-!
# Changes of the height on collars keep the class of a graph

A change of the height on the collars of a surface that moves nothing near the boundary circles and
far from them is composed of slides of discs. So it keeps the class of every graph.

## Main definitions

* `Published5.StringNet.cylinderSlide`: the slides of the cylinder.

## Main results

* `Published5.StringNet.Collars.exists_mk_eq_of_heightMap`: the class is kept.
-/

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet

/-- The slide of the cylinder that moves the points upwards as `f` does, but by at most `ρ`. -/
noncomputable def cylinderSlide (f : ℝ ≃o ℝ) (ρ : AddCircle (1 : ℝ) → ℝ) : Cylinder ≃ Cylinder where
  toFun x := (x.1, minIso f (OrderIso.addRight (ρ x.1)) x.2)
  invFun x := (x.1, (minIso f (OrderIso.addRight (ρ x.1))).symm x.2)
  left_inv _ := Prod.ext rfl (OrderIso.symm_apply_apply _ _)
  right_inv _ := Prod.ext rfl (OrderIso.apply_symm_apply _ _)

/-- A function on the circle that vanishes near a point and has finitely many affine pieces. -/
def IsCutoff (ρ : AddCircle (1 : ℝ) → ℝ) : Prop :=
  ∃ (x₀ δ : ℝ) (r : ℝ → ℝ), 0 < δ ∧ δ < 1 / 2 ∧ Continuous r ∧ (∀ x, 0 ≤ r x) ∧
    HasPieces (fun _ => True) r ∧ (∀ x ∈ Ico x₀ (x₀ + 1), ρ x = r x) ∧
      ∀ x, x < x₀ + δ ∨ x₀ + 1 - δ < x → r x = 0

/-- A function of the distance to a point that vanishes for small distances and is large for large
ones. -/
noncomputable def ramp (M u : ℝ) : ℝ :=
  max 0 (8 * M * u - M)

theorem continuous_ramp (M : ℝ) : Continuous (ramp M) := by
  unfold ramp
  fun_prop

theorem ramp_nonneg (M u : ℝ) : 0 ≤ ramp M u :=
  le_max_left _ _

theorem ramp_eq_zero {M u : ℝ} (hM : 0 ≤ M) (hu : u ≤ 1 / 8) : ramp M u = 0 :=
  max_eq_left (by nlinarith)

theorem le_ramp {M u : ℝ} (hM : 0 ≤ M) (hu : 1 / 4 ≤ u) : M ≤ ramp M u :=
  le_max_of_le_right (by nlinarith)

theorem hasPieces_ramp (M : ℝ) : HasPieces (fun _ => True) (ramp M) :=
  .max (.of_affine (α := 0) (β := 0) trivial fun y => by ring)
    (.of_affine (α := 8 * M) (β := -M) trivial fun y => by ring)

/-- The distance of a point of the circle to the base point. -/
theorem norm_coe_eq_min {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    ‖(x : AddCircle (1 : ℝ))‖ = min x (1 - x) := by
  rcases le_total x (1 / 2) with h | h
  · rw [min_eq_left (by linarith), (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2
      (by rw [abs_of_nonneg hx.1, abs_one]; exact h), abs_of_nonneg hx.1]
  · have e : (x : AddCircle (1 : ℝ)) = ((x - 1 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [e, min_eq_right (by linarith), (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2
      (by rw [abs_of_neg (by linarith [hx.2]), abs_one]; linarith), abs_of_neg (by linarith [hx.2])]
    ring

variable {M : ℝ}

theorem hasPieces_min_sub (a : ℝ) :
    HasPieces (fun _ => True) fun x => min (x - a) (1 - (x - a)) :=
  .min (.of_affine (α := 1) (β := -a) trivial fun y => by ring)
    (.of_affine (α := -1) (β := 1 + a) trivial fun y => by ring)

/-- A cut-off near the base point. -/
theorem isCutoff_ramp (hM : 0 ≤ M) (a : ℝ) :
    IsCutoff fun θ => ramp M ‖θ - (a : AddCircle (1 : ℝ))‖ := by
  refine ⟨a, 1 / 8, fun x => ramp M (min (x - a) (1 - (x - a))), by norm_num, by norm_num,
    (continuous_ramp M).comp (by fun_prop), fun x => ramp_nonneg _ _,
    (hasPieces_ramp M).comp (hasPieces_min_sub a) fun _ _ _ _ => trivial, fun x hx => ?_,
    fun x hx => ramp_eq_zero hM ?_⟩
  · simp only
    rw [← AddCircle.coe_sub, norm_coe_eq_min ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  · rcases hx with hx | hx
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

/-- The smaller one of two cut-offs. -/
theorem isCutoff_min (hM : 0 ≤ M) :
    IsCutoff fun θ => min (ramp M ‖θ - ((0 : ℝ) : AddCircle (1 : ℝ))‖)
      (ramp M ‖θ - ((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖) := by
  refine ⟨0, 1 / 8, fun x => min (ramp M (min (x - 0) (1 - (x - 0)))) (ramp M |x - 1 / 2|),
    by norm_num, by norm_num, ((continuous_ramp M).comp (by fun_prop)).min
      ((continuous_ramp M).comp (by fun_prop)), fun x => le_min (ramp_nonneg _ _) (ramp_nonneg _ _),
    ((hasPieces_ramp M).comp (hasPieces_min_sub 0) fun _ _ _ _ => trivial).min
      ((hasPieces_ramp M).comp (Q := fun _ => True) ?_ fun _ _ _ _ => trivial), fun x hx => ?_,
    fun x hx => ?_⟩
  · exact (HasPieces.of_affine (α := 1) (β := -(1 / 2)) trivial fun y => by ring).max
      (.of_affine (α := -1) (β := 1 / 2) trivial fun y => by ring)
  · simp only
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, norm_coe_eq_min ⟨by linarith [hx.1],
      by linarith [hx.2]⟩, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2]
    rw [abs_one]
    exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · simp only
    rw [ramp_eq_zero hM, min_eq_left (ramp_nonneg _ _)]
    rcases hx with hx | hx
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

/-- Three slides make up a change of the height. -/
theorem cylinderSlide_comp {f : ℝ ≃o ℝ} (hM : 0 ≤ M) (hf : ∀ y, f y ≤ y + M) (x : Cylinder) :
    cylinderSlide f (fun θ => ramp M ‖θ - ((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖)
      ((cylinderSlide f fun θ => min (ramp M ‖θ - ((0 : ℝ) : AddCircle (1 : ℝ))‖)
        (ramp M ‖θ - ((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖)).symm
          (cylinderSlide f (fun θ => ramp M ‖θ - ((0 : ℝ) : AddCircle (1 : ℝ))‖) x)) =
      heightMap f x := by
  obtain ⟨θ, y⟩ := x
  have key : ∀ r, M ≤ r → minIso f (OrderIso.addRight r) = f := fun r hr =>
    OrderIso.ext (funext fun y => min_eq_left ((hf y).trans (by simpa using hr)))
  have h : 1 / 4 ≤ ‖θ - ((0 : ℝ) : AddCircle (1 : ℝ))‖ ∨
      1 / 4 ≤ ‖θ - ((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ := by
    by_contra! h
    have h1 := norm_sub_le_norm_sub_add_norm_sub ((0 : ℝ) : AddCircle (1 : ℝ)) θ
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
    have h2 : ‖((0 - 1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ = 1 / 2 :=
      ((AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by norm_num)).trans (by norm_num)
    rw [← AddCircle.coe_sub, h2, norm_sub_rev] at h1
    linarith [h.1, h.2]
  refine Prod.ext rfl ?_
  set r₁ := ramp M ‖θ - ((0 : ℝ) : AddCircle (1 : ℝ))‖
  set r₂ := ramp M ‖θ - ((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖
  change minIso f (OrderIso.addRight r₂) ((minIso f (OrderIso.addRight (min r₁ r₂))).symm
    (minIso f (OrderIso.addRight r₁) y)) = f y
  rcases le_total r₁ r₂ with h12 | h12
  · rw [min_eq_left h12, OrderIso.symm_apply_apply, key]
    exact h.elim (fun h => (le_ramp hM h).trans h12) (le_ramp hM)
  · rw [min_eq_right h12, OrderIso.apply_symm_apply, key]
    exact h.elim (le_ramp hM) fun h => (le_ramp hM h).trans h12

namespace Collars

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {σ : SurfaceOrientation S} {A : Type}
  (c : Collars σ A)

/-- Maps along the collars are composed collar by collar. -/
theorem extend_comp (f g : A → Cylinder → Cylinder) :
    c.extend f ∘ c.extend g = c.extend fun a => f a ∘ g a := by
  funext x
  rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h
  · simp only [comp_apply, extend_map]
  · simp only [comp_apply, c.extend_of_forall _ h]

theorem extend_id : c.extend (fun _ => id) = id := by
  funext x
  rcases c.exists_or_forall x with ⟨a, y, rfl⟩ | h
  · exact c.extend_map _ a y
  · exact c.extend_of_forall _ h

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {L : LegFamily C c.interior}

/-- A slide along one collar is a move of a disc. -/
theorem exists_discMap_eq [DecidableEq A] (a : A) {f : ℝ ≃o ℝ} (hf : HasPieces (0 < ·) f) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (hid : ∀ y ∉ Icc s t, f y = y) (hle : ∀ y, y ≤ f y)
    {ρ : AddCircle (1 : ℝ) → ℝ} (hρ : IsCutoff ρ) :
    ∃ h, IsEmbeddedDisc σ c.interior h ∧ ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧ ∃ K : Set ℂ, IsCompact K ∧
      K ⊆ openUnitSquare ∧ (∀ x ∉ K, F x = x) ∧
        discMap h F = c.extend (update (fun _ => id) a (cylinderSlide f ρ)) := by
  obtain ⟨x₀, δ, r, hδ, hδ1, hr, hr0, hrp, hρr, hrz⟩ := hρ
  obtain ⟨B, hB, hBdet⟩ := exists_affineEquiv
    (rectMap (x₀ + δ / 2) (x₀ + 1 - δ / 2) (s / 2) (t + 1))
    (by rw [det_rectMap]; exact mul_pos (by linarith) (by linarith))
  have hBz : ∀ z, B z = ⟨x₀ + δ / 2 + (1 - δ) * z.re, s / 2 + (t + 1 - s / 2) * z.im⟩ := fun z =>
    (DFunLike.congr_fun hB z).trans ((rectMap_apply _ _ _ _ z).trans (by congr 2; ring))
  set R : Set ℂ := Icc (x₀ + δ) (x₀ + 1 - δ) ×ℂ Icc s t with hR
  have hmin : ∀ x y : ℝ, ¬(x ∈ Icc (x₀ + δ) (x₀ + 1 - δ) ∧ y ∈ Icc s t) → min (f y) (y + r x) = y :=
    fun x y h => by
      by_cases hy : y ∈ Icc s t
      · have hx : x < x₀ + δ ∨ x₀ + 1 - δ < x := by
          by_contra hx
          exact h ⟨⟨not_lt.1 fun h => hx (.inl h), not_lt.1 fun h => hx (.inr h)⟩, hy⟩
        rw [hrz x hx, add_zero, min_eq_right (hle y)]
      · rw [hid y hy, min_eq_left (by linarith [hr0 x])]
  have hfix : ∀ z ∉ R, slide f hr z = z := fun z hz => Complex.ext rfl (hmin z.re z.im hz)
  have hRB : R ⊆ B '' openUnitSquare := fun z hz => by
    refine ⟨B.symm z, ?_, B.apply_symm_apply z⟩
    have e := hBz (B.symm z)
    rw [B.apply_symm_apply] at e
    rw [e] at hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    simp only at h1 h2 h3 h4
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  obtain ⟨F, hF, hBF⟩ := exists_isPlaneAut_conj B (exists_selection_slide hf hr hrp)
    fun z hz => hfix z fun h => hz (hRB h)
  have hd : IsEmbeddedDisc σ c.interior
      (c.map a ∘ patch (x₀ + δ / 2) (x₀ + 1 - δ / 2) (s / 2) (t + 1)) :=
    ((c.isSurfaceEmbedding a).disc (U := {x : Cylinder | 0 < x.2})
      (isEmbeddedDisc_patch (by linarith)
      (by linarith) (by linarith) fun x _ y hy => (half_pos hs).trans_le hy.1)).mono
        (image_subset_iff.2 fun y hy => (c.map_mem_interior a y).2 hy)
  refine ⟨_, hd, F, hF, B.symm '' R, (isCompact_Icc.reProdIm isCompact_Icc).image
    (B.symm : ℂ →ᵃ[ℝ] ℂ).continuous_of_finiteDimensional, ?_, fun x hx => B.injective ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hRB hz
    rwa [B.symm_apply_apply]
  · rw [hBF, hfix _ fun h => hx ⟨_, h, B.symm_apply_apply x⟩]
  have hB' : ∀ z, B z = rectMap (x₀ + δ / 2) (x₀ + 1 - δ / 2) (s / 2) (t + 1) z :=
    DFunLike.congr_fun hB
  funext x
  rcases c.exists_or_forall x with ⟨b, y, rfl⟩ | hx
  swap
  · rw [c.extend_of_forall _ hx]
    exact discMap_of_notMem fun ⟨z, _, e⟩ => hx a ⟨_, e⟩
  rw [c.extend_map]
  by_cases hb : b = a
  swap
  · rw [update_of_ne hb]
    refine discMap_of_notMem fun ⟨z, _, e⟩ => hb ?_
    exact (c.eq_of_map_eq e).1.symm
  subst hb
  rw [update_self]
  -- the point in the plane
  obtain ⟨w, rfl⟩ := surjective_proj y
  obtain ⟨w, hw, e⟩ : ∃ w' : ℂ, w'.re ∈ Ico x₀ (x₀ + 1) ∧ proj w' = proj w :=
    ⟨⟨toIcoMod one_pos x₀ w.re, w.im⟩, toIcoMod_mem_Ico one_pos x₀ w.re,
      proj_eq_iff.2 ⟨⟨-toIcoDiv one_pos x₀ w.re, by simp [toIcoMod]⟩, rfl⟩⟩
  rw [← e]
  have hslide : cylinderSlide f ρ (proj w) = proj (slide f hr w) :=
    Prod.ext rfl (congrArg (fun x => min (f w.im) (w.im + x)) (hρr _ hw))
  rw [hslide]
  by_cases hwB : w ∈ B '' unitSquare
  · obtain ⟨z, hz, rfl⟩ := hwB
    rw [← hBF, hB' z, hB' (F z)]
    exact discMap_apply hd F hz
  · rw [hfix w fun h => hwB (image_mono openUnitSquare_subset (hRB h))]
    refine discMap_of_notMem ?_
    rintro ⟨z, hz, e⟩
    obtain ⟨⟨m, hm⟩, him⟩ := proj_eq_iff.1
      ((congrArg proj (hB' z)).trans (c.eq_of_map_eq e).2 : proj (B z) = proj w)
    refine hwB ⟨z, hz, Complex.ext ?_ him⟩
    have h1 : (B z).re = x₀ + δ / 2 + (1 - δ) * z.re := congrArg Complex.re (hBz z)
    obtain ⟨⟨h2, h3⟩, -⟩ := hz
    have h4 : (m : ℝ) < 1 := by nlinarith [hw.1]
    have h5 : (-1 : ℝ) < m := by nlinarith [hw.2]
    norm_cast at h4 h5
    obtain rfl : m = 0 := by omega
    simpa [sub_eq_zero] using hm

/-- A slide along one collar and its inverse keep the class of a graph. -/
theorem exists_mk_eq_of_slide (hC : IsUnitCentral C) [DecidableEq A] (a : A) {f : ℝ ≃o ℝ}
    (hf : HasPieces (0 < ·) f) {s t : ℝ} (hs : 0 < s) (hst : s < t) (hid : ∀ y ∉ Icc s t, f y = y)
    (hle : ∀ y, y ≤ f y) {ρ : AddCircle (1 : ℝ) → ℝ} (hρ : IsCutoff ρ)
    (Γ : GraphWithLegs σ c.interior L) :
    (∃ Γ' : GraphWithLegs σ c.interior L, Γ'.toGraphData =
      mapData (c.extend (update (fun _ => id) a (cylinderSlide f ρ))) Γ.toGraphData ∧
        SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ') ∧
    ∃ Γ' : GraphWithLegs σ c.interior L, Γ'.toGraphData =
      mapData (c.extend (update (fun _ => id) a (cylinderSlide f ρ).symm)) Γ.toGraphData ∧
        SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ' := by
  have := σ.t2Space
  obtain ⟨h, hd, F, hF, K, hK, hKU, hfix, e⟩ := c.exists_discMap_eq a hf hs hst hid hle hρ
  have hd' := hd.mono (subset_univ _)
  have e' : discMap h F.symm = c.extend (update (fun _ => id) a (cylinderSlide f ρ).symm) := by
    obtain ⟨φ, -, hφ⟩ := exists_surfaceAut_discMap hd' hF
    refine (hφ ▸ φ.injective : Injective (discMap h F)).comp_left (?_ : discMap h F ∘ _ = _ ∘ _)
    have h1 : discMap h F ∘ discMap h F.symm = id := by
      rw [← discMap_refl hd', ← F.symm_trans_self]
      exact funext fun x => (discMap_trans hd' hF.symm F x).symm
    rw [h1, e, c.extend_comp, ← c.extend_id]
    refine congrArg c.extend (funext fun b => ?_)
    by_cases hb : b = a
    · subst hb
      simp only [update_self]
      exact (cylinderSlide f ρ).self_comp_symm.symm
    · simp only [update_of_ne hb, comp_id]
  exact ⟨e ▸ exists_mk_eq_of_discMap hC hd hF hK hKU hfix Γ, e' ▸ exists_mk_eq_of_discMap hC hd
    hF.symm hK hKU (fun x hx => F.symm_apply_eq.2 (hfix x hx).symm) Γ⟩

/-- A change of the height on one collar keeps the class of a graph. -/
theorem exists_mk_eq_of_heightMap_one (hC : IsUnitCentral C) [DecidableEq A] (a : A) {f : ℝ ≃o ℝ}
    (hf : HasPieces (0 < ·) f) {s t : ℝ} (hs : 0 < s) (hst : s < t) (hid : ∀ y ∉ Icc s t, f y = y)
    (hle : ∀ y, y ≤ f y) (Γ : GraphWithLegs σ c.interior L) :
    ∃ Γ' : GraphWithLegs σ c.interior L, Γ'.toGraphData =
      mapData (c.extend (update (fun _ => id) a (heightMap f))) Γ.toGraphData ∧
        SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ' := by
  have hM : 0 ≤ t + 1 - s := by linarith
  have hfM : ∀ y, f y ≤ y + (t + 1 - s) := fun y => by
    by_cases hy : y ∈ Icc s t
    · have h1 : f (t + 1) = t + 1 := hid _ fun h => by linarith [h.2]
      have h2 : f y ≤ f (t + 1) := f.monotone (by linarith [hy.2])
      linarith [hy.1]
    · rw [hid y hy]
      linarith
  obtain ⟨Γ₁, e₁, h₁⟩ := (c.exists_mk_eq_of_slide (k := k) hC a hf hs hst hid hle
    (isCutoff_ramp hM 0) Γ).1
  obtain ⟨Γ₂, e₂, h₂⟩ := (c.exists_mk_eq_of_slide (k := k) hC a hf hs hst hid hle
    (isCutoff_min hM) Γ₁).2
  obtain ⟨Γ₃, e₃, h₃⟩ := (c.exists_mk_eq_of_slide (k := k) hC a hf hs hst hid hle
    (isCutoff_ramp hM (1 / 2)) Γ₂).1
  refine ⟨Γ₃, ?_, h₁.trans (h₂.trans h₃)⟩
  rw [e₃, e₂, e₁]
  refine congrArg (fun φ => mapData φ Γ.toGraphData) ((congrArg _ (c.extend_comp _ _)).trans
    ((c.extend_comp _ _).trans (congrArg c.extend (funext fun b => ?_))) :
      c.extend _ ∘ c.extend _ ∘ c.extend _ = _)
  by_cases hb : b = a
  · subst hb
    simp only [update_self]
    exact funext (cylinderSlide_comp hM hfM)
  · simp only [update_of_ne hb, comp_id]

/-- **A change of the height on the collars keeps the class of a graph** if it moves nothing near
the boundary circles and far from them. -/
theorem exists_mk_eq_of_heightMap [Fintype A] (hC : IsUnitCentral C) {f : ℝ ≃o ℝ}
    (hf : HasPieces (0 < ·) f) {s t : ℝ} (hs : 0 < s) (hst : s < t) (hid : ∀ y ∉ Icc s t, f y = y)
    (hle : ∀ y, y ≤ f y) (Γ : GraphWithLegs σ c.interior L) :
    ∃ Γ' : GraphWithLegs σ c.interior L, Γ'.toGraphData =
      mapData (c.shift f) Γ.toGraphData ∧
        SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ' := by
  classical
  suffices h : ∀ s : Finset A, ∃ Γ' : GraphWithLegs σ c.interior L, Γ'.toGraphData =
      mapData (c.extend fun a => if a ∈ s then heightMap f else id) Γ.toGraphData ∧
        SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ' by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Γ, by simp only [Finset.notMem_empty, if_false, c.extend_id]; rfl, rfl⟩
  | insert a s has ih =>
    obtain ⟨Γ₁, e₁, h₁⟩ := ih
    obtain ⟨Γ₂, e₂, h₂⟩ := c.exists_mk_eq_of_heightMap_one (k := k) hC a hf hs hst hid hle Γ₁
    refine ⟨Γ₂, ?_, h₁.trans h₂⟩
    rw [e₂, e₁]
    change mapData (c.extend (update (fun _ => id) a (heightMap f)) ∘
      c.extend fun a => if a ∈ s then heightMap f else id) Γ.toGraphData = _
    rw [c.extend_comp]
    refine congrArg (fun φ => mapData (c.extend φ) Γ.toGraphData) (funext fun b => ?_)
    by_cases hb : b = a
    · subst hb
      simp [has]
    · simp [hb]

end Collars

end Published5.StringNet
