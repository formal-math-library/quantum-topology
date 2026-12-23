/-
The distance to the origin in the collars of discs in a surface.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.RadialMove

/-!
# The radius in collars

The collars of disjoint discs in a surface have a radius, which says how far graphs that are pushed
inwards along them reach.

## Main definitions and results

* `Links5.StringNet.collarRadius`: the radius, with the value `1` off the collars.
* `Links5.StringNet.offDiscs`: the surface with its boundary circles.
* `Links5.StringNet.continuousOn_collarShrink`, `Links5.StringNet.injOn_collarShrink`: pushing
  inwards is continuous and injective there.
-/

open CategoryTheory MonoidalCategory Set Metric

noncomputable section

namespace Links5.StringNet

open Canon.StringNet

section Annulus

theorem annulusPoint_mem (u : Circle) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    annulusPoint u τ ∈ closedAnnulus := by
  rw [closedAnnulus, mem_ofPred, norm_annulusPoint _ (hτ.2.trans one_le_two)]
  constructor <;> linarith [hτ.1, hτ.2]

theorem norm_outerRadius_mem {z : ℂ} (hz : z ∈ annulus) :
    ‖radialMap outerRadius z‖ ∈ Ioo (7 / 4 : ℝ) 2 :=
  norm_radialMap isRadiusChange_outerRadius z ▸ outerRadius_mem.2.1 hz

theorem mapsTo_outerRadius : MapsTo (radialMap outerRadius) closedAnnulus closedAnnulus :=
  fun z hz => by
    have := outerRadius_mem.1 hz
    rw [← norm_radialMap isRadiusChange_outerRadius] at this
    exact ⟨le_trans (by norm_num) this.1, this.2⟩

end Annulus

section Radius

variable {S : Type*} {δ : Type} {c : δ → ℂ → S}

open Classical in
variable (c) in
/-- The distance to the origin in the coordinates of the collars, and `1` off them. -/
def collarRadius (x : S) : ℝ :=
  if h : ∃ a z, z ∈ closedAnnulus ∧ c a z = x then ‖h.choose_spec.choose‖ else 1

theorem exists_of_collarRadius_ne {x : S} (h : collarRadius c x ≠ 1) :
    ∃ a, ∃ z ∈ closedAnnulus, c a z = x ∧ ‖z‖ = collarRadius c x := by
  rw [collarRadius] at h ⊢
  split_ifs at h ⊢ with h'
  exacts [⟨_, _, h'.choose_spec.choose_spec.1, h'.choose_spec.choose_spec.2, rfl⟩, (h rfl).elim]

variable (hc : InjOn (fun x : δ × ℂ => c x.1 x.2) (univ ×ˢ closedAnnulus))
include hc

theorem collarRadius_apply (a : δ) {z : ℂ} (hz : z ∈ closedAnnulus) :
    collarRadius c (c a z) = ‖z‖ := by
  have h : ∃ b w, w ∈ closedAnnulus ∧ c b w = c a z := ⟨a, z, hz, rfl⟩
  rw [collarRadius, dif_pos h]
  exact congrArg (fun x : δ × ℂ => ‖x.2‖) (hc (x₁ := (h.choose, h.choose_spec.choose))
    (x₂ := (a, z)) ⟨mem_univ _, h.choose_spec.choose_spec.1⟩ ⟨mem_univ _, hz⟩
      h.choose_spec.choose_spec.2)

theorem collarRadius_collarShrink (x : S) :
    collarRadius c (collarShrink c x) = innerRadius (collarRadius c x) := by
  by_cases h : ∃ a z, z ∈ closedAnnulus ∧ c a z = x
  · obtain ⟨a, z, hz, rfl⟩ := h
    have hn := innerRadius_mem.1 hz
    rw [← norm_radialMap isRadiusChange_innerRadius] at hn
    rw [collarShrink_apply hc a hz, collarRadius_apply hc a hz, collarRadius_apply hc a
      ⟨hn.1, hn.2.trans (by norm_num)⟩, norm_radialMap isRadiusChange_innerRadius]
  · rw [collarShrink, dif_neg h, collarRadius, dif_neg h, (innerRadius_mem (r := 1)).2.2.1]

/-- The pushed graph reaches at most to the radius `3 / 2`. -/
theorem collarRadius_collarShrink_le (x : S) : collarRadius c (collarShrink c x) ≤ 3 / 2 := by
  rw [collarRadius_collarShrink hc]
  refine (innerRadius_mem.1 ?_).2
  rw [collarRadius]
  split_ifs with h
  exacts [h.choose_spec.choose_spec.1, by norm_num]

end Radius

variable {T : Type*} [TopologicalSpace T] {o : Canon.SurfaceOrientation T} {A : Type}
  {d : DiscFamily o A}

theorem collar_mem_holed_iff (a : A) {z : ℂ} (hz : z ∈ closedAnnulus) :
    d.collar a z ∈ d.holed ↔ ‖z‖ < 2 := by
  have hz0 : 0 < ‖z‖ := one_pos.trans_le hz.1
  have hn : 2 / z ∈ closedBall (0 : ℂ) 1 ↔ 2 ≤ ‖z‖ := by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat, div_le_one hz0]
  rw [← not_le, ← hn, DiscFamily.holed, mem_compl_iff, not_iff_not, mem_iUnion]
  refine ⟨fun ⟨b, w, hw, h⟩ => ?_, fun h => ⟨a, _, h, rfl⟩⟩
  exact mem_of_eq_of_mem (congrArg Prod.snd (d.injOn (mk_mem_prod (mem_univ b)
    (closedBall_subset_closedBall one_le_two hw)) (mk_mem_prod (mem_univ a)
      (div_mem_closedBall hz)) h)).symm hw

theorem collarRadius_lt_two {x : T} (hx : x ∈ d.holed) : collarRadius d.collar x < 2 := by
  by_contra h
  obtain ⟨a, z, hz, rfl, h'⟩ := exists_of_collarRadius_ne (c := d.collar) (x := x) (by linarith)
  exact h (h' ▸ (collar_mem_holed_iff a hz).1 hx)

theorem collarRadius_collarShrink_lt {x : T} (hx : x ∈ d.holed) :
    collarRadius d.collar (collarShrink d.collar x) < 3 / 2 := by
  rw [collarRadius_collarShrink (injOn_collar d), ← (innerRadius_mem (r := 1)).2.2.2]
  exact isRadiusChange_innerRadius.strictMono (collarRadius_lt_two hx)

theorem collarRadius_annulusPoint (a : A) (u : Circle) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    collarRadius d.collar (d.collar a (annulusPoint u τ)) = 2 - τ := by
  rw [collarRadius_apply (injOn_collar d) a (annulusPoint_mem u hτ),
    norm_annulusPoint u (hτ.2.trans one_le_two)]

theorem collarRadius_outer (a : A) {z : ℂ} (hz : z ∈ annulus) :
    collarRadius d.collar (d.collar a (radialMap outerRadius z)) ∈ Ioo (7 / 4 : ℝ) 2 := by
  rw [collarRadius_apply (injOn_collar d) a (mapsTo_outerRadius ⟨hz.1.le, hz.2.le⟩)]
  exact norm_outerRadius_mem hz

theorem collarShrink_mem_holed {x : T} (hx : x ∈ d.holed) : collarShrink d.collar x ∈ d.holed := by
  by_cases h : ∃ a z, z ∈ closedAnnulus ∧ d.collar a z = x
  · obtain ⟨a, z, hz, rfl⟩ := h
    have hn := innerRadius_mem.1 hz
    rw [← norm_radialMap isRadiusChange_innerRadius] at hn
    rw [collarShrink_apply (injOn_collar d) a hz, collar_mem_holed_iff a
      ⟨hn.1, hn.2.trans (by norm_num)⟩]
    exact hn.2.trans_lt (by norm_num)
  · rwa [collarShrink, dif_neg h]

theorem eq_of_outer_eq {a a' : A} {z w : ℂ} (hz : z ∈ closedAnnulus) (hw : w ∈ closedAnnulus)
    (h : d.collar a (radialMap outerRadius z) = d.collar a' (radialMap outerRadius w)) :
    a = a' ∧ z = w := by
  have := Prod.mk.inj (injOn_collar d (mk_mem_prod (mem_univ a) (mapsTo_outerRadius hz))
    (mk_mem_prod (mem_univ a') (mapsTo_outerRadius hw)) h)
  exact ⟨this.1, radialMap_injective isRadiusChange_outerRadius this.2⟩

theorem eq_of_annulusPoint_eq {C : Type*} {V : A → BoundaryValue Circle C}
    {x x' : Σ a, Fin (V a).size} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (h : d.collar x.1 (annulusPoint ((V x.1).point x.2) τ) =
      d.collar x'.1 (annulusPoint ((V x'.1).point x'.2) τ)) : x = x' := by
  obtain ⟨a, i⟩ := x
  obtain ⟨a', i'⟩ := x'
  obtain ⟨rfl, h⟩ := Prod.mk.inj (injOn_collar d (mk_mem_prod (mem_univ a) (annulusPoint_mem _ hτ))
    (mk_mem_prod (mem_univ a') (annulusPoint_mem _ hτ)) h)
  exact congrArg (Sigma.mk a)
    ((V a).point_injective (annulusPoint_injective (hτ.2.trans_lt one_lt_two) h))

variable (d) in
/-- The points off the open discs: the surface that is left with its boundary circles. -/
def offDiscs : Set T := {x | ∀ a, ∀ z ∈ ball (0 : ℂ) 1, d.disc a z ≠ x}

theorem holed_subset_offDiscs : d.holed ⊆ offDiscs d := fun _ hx a z hz h =>
  hx (mem_iUnion.2 ⟨a, z, ball_subset_closedBall hz, h⟩)

theorem collar_mem_offDiscs (a : A) {z : ℂ} (hz : z ∈ closedAnnulus) :
    d.collar a z ∈ offDiscs d := fun b w hw h => by
  obtain rfl := congrArg Prod.snd (d.injOn (mk_mem_prod (mem_univ b)
    ((ball_subset_ball one_le_two).trans ball_subset_closedBall hw)) (mk_mem_prod (mem_univ a)
      (div_mem_closedBall hz)) h)
  rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat, div_lt_one (one_pos.trans_le hz.1)] at hw
  exact hw.not_ge hz.2

variable [Fintype A] [T2Space T]

theorem continuousOn_collarShrink : ContinuousOn (collarShrink d.collar) (offDiscs d) := by
  obtain ⟨H, hH, h⟩ := exists_isMoveFamily_collarShrink d
  exact (hH.isMove 1).continuous.continuousOn.congr fun x hx => (h x hx).symm

theorem injOn_collarShrink : InjOn (collarShrink d.collar) (offDiscs d) := by
  obtain ⟨H, hH, h⟩ := exists_isMoveFamily_collarShrink d
  exact fun x hx y hy hxy => (hH.isMove 1).injective ((h x hx).trans (hxy.trans (h y hy).symm))

end Links5.StringNet

end
