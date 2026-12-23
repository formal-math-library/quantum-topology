import Canon.Lemmas.Published5.StringNet.LegTransport
import Canon.Lemmas.Published5.StringNet.Slide
import Canon.Lemmas.Published5.StringNet.SquareCollar

/-!
# The legs on the standard collars end in the centres of the discs

A surface with standard collars is a surface without small squares in disjoint discs. The legs of
the boundary values with one point on every circle end near these squares. Here they are lengthened
to the centres of the discs, so that the string nets of the surface with collars are string nets of
the whole surface with legs that end in the centres.

## Main results

* `Published5.StringNet.exists_surfaceAut_family`: one move of the square in each of disjoint discs.
* `Published5.StringNet.exists_lengthening`: the move that lengthens the legs.
* `Published5.StringNet.exists_squareCollarsEquiv`: the isomorphism of the string-net spaces.
-/

open CategoryTheory MonoidalCategory Set Function Topology
open BordismPresentation.StringNet BordismPresentation.StringNets Supplements.StringNet
open FurtherTheorems.AnnularNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet

/-- A move of the plane near the centre of the square that slides a point above the centre down to
it, along the vertical line. -/
theorem exists_drop : ∃ (F : ℂ ≃ₜ ℂ) (m : ℝ ≃o ℝ), IsPlaneAut F ∧
    (∀ z ∉ centredBox squareCentre (7 / 64), F z = z) ∧ (∀ y, F ⟨1 / 2, y⟩ = ⟨1 / 2, m y⟩) ∧
      m (77 / 128) = 1 / 2 ∧ ∀ y, 39 / 64 ≤ y → m y = y := by
  let f := maxIso (OrderIso.refl ℝ) (minIso
    (affineIso (α := 27 / 14) (by norm_num) (77 / 128 - 27 / 28))
    (affineIso (α := 1 / 14) (by norm_num) (77 / 128 - 1 / 28)))
  have hf : ∀ y, f y = max y (min (27 / 14 * y + (77 / 128 - 27 / 28)) (1 / 14 * y +
    (77 / 128 - 1 / 28))) := fun y => rfl
  have hfp : HasPieces (0 < ·) f := .max hasPieces_refl (.min (hasPieces_affineIso _ _)
    (hasPieces_affineIso _ _))
  have hle : ∀ y, y ≤ f y := fun y => le_max_left _ _
  have hle' : ∀ y, f y ≤ y + 7 / 64 := fun y => by
    rw [hf]
    refine max_le (by linarith) ?_
    rcases le_total y (1 / 2) with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hid : ∀ y ∉ Icc (25 / 64 : ℝ) (39 / 64), f y = y := fun y hy => by
    rw [hf]
    refine max_eq_left ?_
    rcases lt_or_ge y (25 / 64) with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith [lt_of_not_ge fun h' => hy ⟨h, h'⟩])
  let r : ℝ → ℝ := fun x => max 0 (min (x - 25 / 64) (39 / 64 - x))
  have hr : Continuous r := by fun_prop
  have hrp : HasPieces (fun _ => True) r :=
    .max (.of_affine (α := 0) (β := 0) trivial fun y => by ring)
      (.min (.of_affine (α := 1) (β := -(25 / 64)) trivial fun y => by ring)
        (.of_affine (α := -1) (β := 39 / 64) trivial fun y => by ring))
  have hfix : ∀ z ∉ centredBox squareCentre (7 / 64), slide f hr z = z := fun z hz => by
    refine Complex.ext rfl (show min (f z.im) (z.im + r z.re) = z.im from ?_)
    by_cases h : z.im ∈ Icc (25 / 64 : ℝ) (39 / 64)
    · have : r z.re = 0 := by
        refine max_eq_left ?_
        by_contra! h'
        obtain ⟨h1, h2⟩ := lt_min_iff.1 h'
        refine hz ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [squareCentre] <;> linarith [h.1, h.2]
      rw [this, add_zero, min_eq_right (hle _)]
    · rw [hid _ h]
      exact min_eq_left (le_add_of_nonneg_right (le_max_left _ _))
  have hF : IsPlaneAut (slide f hr) := ⟨fun z hz => hfix z fun h => hz
    ⟨⟨by have := h.1.1; norm_num [squareCentre] at this; linarith,
      by have := h.1.2; norm_num [squareCentre] at this; linarith⟩,
      by have := h.2.1; norm_num [squareCentre] at this; linarith,
      by have := h.2.2; norm_num [squareCentre] at this; linarith⟩,
    exists_selection_slide hfp hr hrp⟩
  have hs : ∀ y, slide f hr ⟨1 / 2, y⟩ = ⟨1 / 2, f y⟩ := fun y => by
    refine Complex.ext rfl (show min (f y) (y + r (1 / 2)) = f y from min_eq_left ?_)
    have : r (1 / 2) = 7 / 64 := by norm_num [r]
    rw [this]
    exact hle' y
  refine ⟨(slide f hr).symm, f.symm, hF.symm, fun z hz => ?_, fun y => ?_, ?_, fun y hy => ?_⟩
  · exact (slide f hr).symm_apply_eq.2 (hfix z hz).symm
  · exact (slide f hr).symm_apply_eq.2 (by rw [hs, f.apply_symm_apply])
  · refine f.symm_apply_eq.2 ?_
    rw [hf]
    norm_num
  · refine f.symm_apply_eq.2 ?_
    rcases hy.eq_or_lt with rfl | h
    · rw [hf]
      norm_num
    · exact (hid y fun h' => h'.2.not_gt h).symm

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type*} [Fintype A]
  {g : A → ℂ → S}

/-- One move of the square in each of disjoint discs. -/
theorem exists_surfaceAut_family (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare)) {F : ℂ ≃ₜ ℂ}
    (hF : IsPlaneAut F) : ∃ R : S ≃ₜ S, IsSurfaceAut σ R ∧
      (∀ x, (∀ a, x ∉ g a '' unitSquare) → R x = x) ∧
        ∀ a, ∀ z ∈ unitSquare, R (g a z) = g a (F z) := by
  classical
  have := σ.t2Space
  suffices h : ∀ s : Finset A, ∃ R : S ≃ₜ S, IsSurfaceAut σ R ∧
      (∀ x, (∀ a ∈ s, x ∉ g a '' unitSquare) → R x = x) ∧
        ∀ a ∈ s, ∀ z ∈ unitSquare, R (g a z) = g a (F z) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl S, .refl, fun _ _ => rfl, by simp⟩
  | insert a s has ih =>
    obtain ⟨R, hR, h1, h2⟩ := ih
    obtain ⟨D, hD, e⟩ := exists_surfaceAut_discMap (hd a) hF
    have hne : ∀ b ∈ s, a ≠ b := fun b hb h => has (h ▸ hb)
    refine ⟨R.trans D, hR.trans hD, fun x hx => ?_, fun b hb z hz => ?_⟩
    · rw [Homeomorph.trans_apply, h1 x fun b hb => hx b (Finset.mem_insert_of_mem hb), e]
      exact discMap_of_notMem (hx a (Finset.mem_insert_self a s))
    · rw [Homeomorph.trans_apply, e]
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [h1 _ fun b hb h => disjoint_left.1 (hg (hne b hb)) (mem_image_of_mem _ hz) h,
          discMap_apply (hd b) F hz]
      · rw [h2 b hb z hz]
        exact discMap_of_notMem fun h => disjoint_left.1 (hg (hne b hb)) h
          (mem_image_of_mem _ (hF.mapsTo_unitSquare hz))

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [Fintype A] in
/-- Strands with other times. -/
theorem strands_map_agreeOutside {l : List A} {γ γ' : A → ℝ → S} {X : A → C} (ψ : ℝ ≃o ℝ)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) (h : ∀ a, EqOn (γ' a ∘ ψ) (γ a) (Icc 0 1)) (K : Set S) :
    (strands (l.map fun a => (γ a, X a))).AgreeOutside
      (strands (l.map fun a => (γ' a, X a))) K := by
  have h0' : ψ.symm 0 = 0 := ψ.symm_apply_eq.2 h0.symm
  have h1' : ψ.symm 1 = 1 := ψ.symm_apply_eq.2 h1.symm
  constructor <;> refine strands_occursOutside_of_eqOn fun p hp s t hs hst ht _ => ?_ <;>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  · exact ⟨_, List.mem_map_of_mem ha, rfl, ψ, h a, h0 ▸ ψ.monotone hs, h1 ▸ ψ.monotone ht,
      fun _ => h0, fun _ => h1⟩
  · refine ⟨_, List.mem_map_of_mem ha, rfl, ψ.symm, fun t ht => ?_, h0' ▸ ψ.symm.monotone hs,
      h1' ▸ ψ.symm.monotone ht, fun _ => h0', fun _ => h1'⟩
    have := h a (x := ψ.symm t) ⟨h0' ▸ ψ.symm.monotone ht.1, h1' ▸ ψ.symm.monotone ht.2⟩
    simpa using this.symm

/-- The rays straight up in the discs, from a place on. -/
def upperRays (g : A → ℂ → S) (q : ℝ) : Set S :=
  ⋃ a, g a '' ((fun y : ℝ => (⟨1 / 2, y⟩ : ℂ)) '' Icc q 1)

omit [Fintype A] in
theorem isCompact_upperRays [Finite A] (hd : ∀ a, IsEmbeddedDisc σ univ (g a)) {q : ℝ}
    (hq : 0 ≤ q) : IsCompact (upperRays g q) :=
  isCompact_iUnion fun a => (isCompact_Icc.image (Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk continuous_id))).image_of_continuousOn
      ((continuousOn_disc (hd a)).mono (by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨⟨by norm_num, by norm_num⟩, hq.trans hy.1, hy.2⟩))

omit [Fintype A] in
theorem upperRays_subset (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare)) {q s : ℝ}
    (hs : s ∈ Icc 0 (1 / 2)) (hq : 1 / 2 + s < q) :
    upperRays g q ⊆ (⋃ a, g a '' centredBox squareCentre s)ᶜ := by
  intro x hx hx'
  obtain ⟨a, _, ⟨y, hy, rfl⟩, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨b, z, hz, e⟩ := mem_iUnion.1 hx'
  have hy' : (⟨1 / 2, y⟩ : ℂ) ∈ unitSquare :=
    ⟨⟨by norm_num, by norm_num⟩, by linarith [hy.1, hs.1], hy.2⟩
  have hz' := centredBox_subset_unitSquare hs.2 hz
  obtain rfl : b = a := by
    by_contra hab
    exact disjoint_left.1 (hg hab) (mem_image_of_mem _ hz') (e ▸ mem_image_of_mem _ hy')
  obtain rfl := (hd b).injOn hz' hy' e
  have := hz.2.2
  norm_num [squareCentre] at this
  linarith [hy.1]

omit [Fintype A] in
theorem compl_boxes_nonempty [Nonempty S] (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare)) :
    (⋃ a, g a '' centredBox squareCentre (1 / 8))ᶜ.Nonempty := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
  · exact ‹Nonempty S›.elim fun x => ⟨x, fun h => (mem_iUnion.1 h).elim fun a => hA.elim a⟩
  · exact ⟨_, upperRays_subset hd hg (q := 1) ⟨by norm_num, by norm_num⟩ (by norm_num)
      (mem_iUnion.2 ⟨a, _, mem_image_of_mem _ ⟨le_rfl, le_rfl⟩, rfl⟩)⟩

/-- The surface without the small squares is not empty. -/
theorem nonempty_holedSurface {A : Type} [Fintype A] {g : A → ℂ → S} [Nonempty S]
    (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare)) :
    Nonempty (holedSurface hd) :=
  let ⟨x, hx⟩ := compl_boxes_nonempty hd hg
  ⟨⟨x, fun h => hx (iUnion_mono (fun a => image_mono (centredBox_subset (by norm_num)
    (by norm_num))) h)⟩⟩

/-- **The vertical strands on the standard collars are lengthened to the centres of the discs.** -/
theorem exists_lengthening {A : Type} [Fintype A] {g : A → ℂ → S}
    (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare)) :
    ∃ R : S ≃ₜ S, IsSurfaceAut σ R ∧ (∀ x ∉ ⋃ a, g a '' centredBox squareCentre (1 / 8), R x = x) ∧
      ∀ {q y : ℝ} (hy : -1 < y), y ∈ Icc 0 2 → q = 5 / 8 + 3 / 128 * y → ∀ (X : A → C)
        (W : A → CircleValue C), (∀ a, (W a).points = [(0, X a)]) →
        (mapData (R ∘ Subtype.val) (strands ((squareCollars hd hg).fallingStrands W
          (straightFall hy)))).AgreeOutside (strands (Finset.univ.toList.map fun a =>
            (fun t : ℝ => g a ⟨1 / 2, 1 - t / 2⟩, X a))) (upperRays g q) := by
  obtain ⟨F, m, hF, hFfix, hFm, hm0, hm1⟩ := exists_drop
  obtain ⟨R, hR, hR1, hR2⟩ := exists_surfaceAut_family hd hg hF
  refine ⟨R, hR, fun x hx => ?_, fun {q y} hy hy' hq X W hW => ?_⟩
  · by_cases h : ∃ a, x ∈ g a '' unitSquare
    · obtain ⟨a, z, hz, rfl⟩ := h
      rw [hR2 a z hz, hFfix z fun h => hx (mem_iUnion.2 ⟨a, z, ⟨⟨by linarith [h.1.1],
        by linarith [h.1.2]⟩, by linarith [h.2.1], by linarith [h.2.2]⟩, rfl⟩)]
    · exact hR1 x fun a ha => h ⟨a, ha⟩
  have hq0 : 5 / 8 ≤ q := by linarith [hy'.1]
  have hL : mapData (R ∘ Subtype.val) (strands ((squareCollars hd hg).fallingStrands W
      (straightFall hy))) = strands (Finset.univ.toList.map fun a => (fun t : ℝ =>
        R (g a (squareRing (proj ⟨0, y + t * (-1 - y)⟩))), X a)) := by
    refine (mapData_strands _ _).trans (congrArg strands ?_)
    simp only [Collars.fallingStrands, List.map_flatMap, hW, List.map_cons, List.map_nil]
    exact List.flatMap_pure_eq_map _ _
  have hleg : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, R (g a (squareRing (proj ⟨0, y + t * (-1 - y)⟩))) =
      g a ⟨1 / 2, m (q - (q - 77 / 128) * t)⟩ := fun a t ht => by
    rw [hR2 a _ (openUnitSquare_subset (squareRing_mem _)), squareRing_proj_zero,
      ringRadius_eq ⟨by nlinarith [ht.1, ht.2, hy'.1, hy'.2],
        by nlinarith [ht.1, ht.2, hy'.1, hy'.2]⟩, hFm]
    congr 3
    rw [hq]
    ring
  let n : ℝ ≃o ℝ :=
    { toFun := fun y => -m (-y)
      invFun := fun y => -m.symm (-y)
      left_inv := fun y => by simp
      right_inv := fun y => by simp
      map_rel_iff' := by simp }
  have hpos : 0 < q - 1 / 2 := by linarith
  let ψ : ℝ ≃o ℝ := ((affineIso (α := q - 77 / 128) (by linarith) (-q)).trans n).trans
    (affineIso (α := (q - 1 / 2)⁻¹) (inv_pos.2 hpos) ((q - 1 / 2)⁻¹ * q))
  have hψ : ∀ t, ψ t = (q - 1 / 2)⁻¹ * (q - m (q - (q - 77 / 128) * t)) := fun t => by
    show (q - 1 / 2)⁻¹ * -m (-((q - 77 / 128) * t + -q)) + (q - 1 / 2)⁻¹ * q = _
    rw [show -((q - 77 / 128) * t + -q) = q - (q - 77 / 128) * t by ring]
    ring
  have key₁ := strands_map_agreeOutside (l := Finset.univ.toList) (X := X)
    (γ := fun a t => R (g a (squareRing (proj ⟨0, y + t * (-1 - y)⟩))))
    (γ' := fun a t => g a ⟨1 / 2, q - (q - 1 / 2) * t⟩) ψ
    (by rw [hψ, mul_zero, sub_zero, hm1 _ (by linarith), sub_self, mul_zero])
    (by rw [hψ, mul_one, sub_sub_cancel, hm0, inv_mul_cancel₀ hpos.ne'])
    (fun a t ht => by
      refine Eq.trans ?_ (hleg a t ht).symm
      rw [Function.comp_apply, hψ]
      congr 2
      rw [mul_inv_cancel_left₀ hpos.ne', sub_sub_cancel]) ∅
  have key₂ : (strands (Finset.univ.toList.map fun a =>
      (fun t : ℝ => g a ⟨1 / 2, q - (q - 1 / 2) * t⟩, X a))).AgreeOutside
        (strands (Finset.univ.toList.map fun a => (fun t : ℝ => g a ⟨1 / 2, 1 - t / 2⟩, X a)))
          (upperRays g q) := by
    have hq1 : q < 1 := by linarith [hy'.2]
    let θ : ℝ ≃o ℝ := affineIso (α := 2 * q - 1) (by linarith) (2 - 2 * q)
    have hθ : ∀ t, θ t = (2 * q - 1) * t + (2 - 2 * q) := fun _ => rfl
    have hθ' : ∀ a t, g a ⟨1 / 2, 1 - θ t / 2⟩ = g a ⟨1 / 2, q - (q - 1 / 2) * t⟩ := fun a t => by
      rw [hθ]
      congr 2
      ring
    have hmem : ∀ a, ∀ y ∈ Icc q 1, g a ⟨1 / 2, y⟩ ∈ upperRays g q := fun a y hy =>
      mem_iUnion.2 ⟨a, _, mem_image_of_mem _ hy, rfl⟩
    constructor <;> refine strands_occursOutside fun p hp s t hs hst ht hn => ?_ <;>
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    · refine ⟨_, List.mem_map_of_mem ha, rfl, θ, hθ' a, ?_, ?_, fun h => ?_, fun _ => ?_⟩
      · rw [hθ]
        nlinarith
      · rw [hθ]
        nlinarith
      · subst h
        exact (hn 0 ⟨le_rfl, hst⟩ (hmem a _ ⟨by linarith, by linarith⟩)).elim
      · rw [hθ]
        ring
    · have hs' : 2 - 2 * q < s := by
        by_contra! h
        exact hn s ⟨le_rfl, hst⟩ (hmem a _ ⟨by linarith, by linarith⟩)
      refine ⟨_, List.mem_map_of_mem ha, rfl, θ.symm, fun t => ?_, ?_, ?_, fun h => ?_, fun _ => ?_⟩
      · have := hθ' a (θ.symm t)
        rw [θ.apply_symm_apply] at this
        exact this.symm
      · rw [θ.le_symm_apply, hθ]
        linarith
      · rw [θ.symm_apply_le, hθ]
        linarith
      · linarith
      · rw [θ.symm_apply_eq, hθ]
        ring
  rw [hL]
  exact AgreeOutside.trans (agreeOutside_mono (empty_subset _) key₁) key₂

/-- **The legs on the standard collars, lengthened to the centres of the discs.** -/
theorem exists_squareCollarsEquiv {A : Type} [Fintype A] {g : A → ℂ → S}
    (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C]
    (hd : ∀ a, IsEmbeddedDisc σ univ (g a))
    (hg : Pairwise fun a b => Disjoint (g a '' unitSquare) (g b '' unitSquare))
    [Nonempty S] (X : A → C) {W : A → CircleValue C}
    (hW : ∀ a, (W a).points = [(0, X a)])
    {U' : Set S} (hU' : U' = (⋃ a, g a '' centredBox squareCentre (1 / 8))ᶜ) {V : LegFamily C U'}
    (hV : V.1 = Finset.univ.toList.map fun a => (fun t : ℝ => g a ⟨1 / 2, 1 - t / 2⟩, X a)) :
    ∃ (e : SpaceWithLegs k (openOrientation σ (holedSurface hd)) (squareCollars hd hg).interior
        ((squareCollars hd hg).value W) ≃ₗ[k] SpaceWithLegs k σ U' V) (R : S ≃ₜ S),
      (∀ x ∈ U', R x = x) ∧ ∀ Γ, ∃ Γ', Γ'.toGraphData = mapData (R ∘ Subtype.val) Γ.toGraphData ∧
        e (SpaceWithLegs.mk k Γ) = SpaceWithLegs.mk k Γ' := by
  subst hU'
  obtain ⟨R, hR, hRU, hleg⟩ := exists_lengthening (C := C) hd hg
  have himage : (R ∘ Subtype.val) '' (squareCollars hd hg).interior =
      (⋃ a, g a '' centredBox squareCentre (1 / 8))ᶜ := by
    rw [image_comp, image_interior_squareCollars hd hg]
    exact (image_congr fun x hx => hRU x hx).trans (image_id' _)
  have := nonempty_holedSurface hd hg
  obtain ⟨e, he⟩ := exists_imageEquiv k (isSurfaceEmbedding_val σ (holedSurface hd)) hR himage
    (compl_boxes_nonempty hd hg) (isCompact_upperRays hd (by norm_num))
    (upperRays_subset hd hg (q := 323 / 512) ⟨by norm_num, by norm_num⟩ (by norm_num))
    (V := (squareCollars hd hg).value W) (V' := V) (by
      have := hleg (q := 323 / 512) (show (-1 : ℝ) < 1 / 4 by norm_num) ⟨by norm_num, by norm_num⟩
        (by norm_num) X W hW
      rwa [← Collars.legs_eq, ← hV] at this)
  exact ⟨e, R, hRU, he⟩

end Published5.StringNet
