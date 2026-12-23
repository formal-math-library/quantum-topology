import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.CycleDisc.Stretch
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Knot.Sphere.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The plane of a disc face with its corners in a tube

A disc in a collared sphere that fills, in vertex discs of half the radius of a tube, finitely many
sectors, whose rim runs through these corners and along a set `A` and whose interior meets `A` only
away from the rim, gives an open plane with a product neighbourhood: stretch the vertex discs down
to the core. Beside an arc of the rim in `A` a path in the plane misses `A`.

## Main definitions

* `Canon.PropertyR.sector`
* `Canon.PropertyR.FaceDisc`

## Main results

* `Canon.PropertyR.FaceDisc.exists_plane`
* `Canon.PropertyR.FaceDisc.exists_edge_path`
-/

noncomputable section

open Set Metric Topology Filter Function

namespace Canon.PropertyR

local instance : Nonempty (TwoSphere × ℝ) := ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩

/-- The open sector between two angles, as a set of points of the plane. -/
def sector (lo hi : ℝ) : Set ℂ :=
  (fun q : ℝ × ℝ => (q.1 : ℂ) * Circle.exp q.2) '' Ioi 0 ×ˢ Ioo lo hi

/-- The points in the sectors with the given pairs of angles. -/
def sectors (angles : Finset (ℝ × ℝ)) : Set ℂ := ⋃ q ∈ angles, sector q.1 q.2

theorem mem_sectors {s : Finset (ℝ × ℝ)} {w : ℂ} :
    w ∈ sectors s ↔ ∃ q ∈ s, w ∈ sector q.1 q.2 := by simp [sectors]

variable (f : Circle × ℂ → SphereThree) (A : Set SphereThree)

/-- A disc in a collared sphere with its corners in the sectors `angles z` of the meridian discs
over the points `z` of `corners`, and the rest of its rim in `A`. -/
structure FaceDisc (c : TwoSphere × ℝ → SphereThree) (corners : Finset Circle)
    (angles : Circle → Finset (ℝ × ℝ)) where
  /-- Beside every corner the rim lies in `A`. -/
  end_mem : ∀ z ∈ corners, ∀ q ∈ angles z, ∀ r ∈ Ioc (0 : ℝ) 1,
    f (z, (r : ℂ) * Circle.exp q.1) ∈ A ∧ f (z, (r : ℂ) * Circle.exp q.2) ∈ A
  /-- The points of the core on the sphere. -/
  level : Finset Circle
  tube_mem_level : ∀ z w, ‖w‖ < 1 → f (z, w) ∈ range (fun x => c (x, 0)) → z ∈ level
  tube_mem : ∀ z ∈ corners, ∀ w, ‖w‖ ≤ 1 → f (z, w) ∈ range fun x => c (x, 0)
  /-- The face. -/
  disc : ℂ → TwoSphere
  continuousOn_disc : ContinuousOn disc (closedBall 0 1)
  injOn_disc : InjOn disc (closedBall 0 1)
  disc_tube : ∀ x ∈ ball (0 : ℂ) 1, ∀ z w, ‖w‖ < 1 → c (disc x, 0) = f (z, w) →
    z ∈ corners ∧ w ∈ sectors (angles z) ∧ 1 / 2 < ‖w‖
  tube_disc : ∀ z ∈ corners, ∀ w ∈ sectors (angles z), 1 / 2 < ‖w‖ → ‖w‖ < 1 →
    f (z, w) ∈ (fun x => c (disc x, 0)) '' ball 0 1
  disc_rim : ∀ x ∈ sphere (0 : ℂ) 1, c (disc x, 0) ∈ A ∨
    ∃ z ∈ corners, ∃ w, ‖w‖ < 1 ∧ c (disc x, 0) = f (z, w)
  disc_circles : ∀ x ∈ sphere (0 : ℂ) 1,
    x ∉ closure (ball 0 1 ∩ (fun y => c (disc y, 0)) ⁻¹' A)
  /-- The levels of the sphere all increase or all decrease along the core at the corners. -/
  side :
    (∀ z ∈ corners, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, c q = f (z * Circle.exp t, 0) →
      (0 ≤ q.2 ↔ 0 ≤ t)) ∨
    ∀ z ∈ corners, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, c q = f (z * Circle.exp t, 0) →
      (q.2 ≤ 0 ↔ 0 ≤ t)

variable {f A}

/-- A sector is a cone. -/
theorem smul_mem_sector {lo hi : ℝ} {w : ℂ} (hw : w ∈ sector lo hi) {a : ℝ} (ha : 0 < a) :
    a • w ∈ sector lo hi := by
  obtain ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩ := hw
  exact ⟨(a * r, θ), ⟨mul_pos ha hr, hθ⟩, by simp [Complex.real_smul, mul_assoc]⟩

theorem smul_mem_sectors {s : Finset (ℝ × ℝ)} {w : ℂ} (hw : w ∈ sectors s) {a : ℝ}
    (ha : 0 < a) : a • w ∈ sectors s := by
  simp only [sectors, mem_iUnion] at hw ⊢
  exact hw.imp fun _ h => h.imp fun _ h => smul_mem_sector h ha

theorem ofReal_mul_exp_mem_sector {lo hi r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo lo hi) :
    (r : ℂ) * Circle.exp θ ∈ sector lo hi :=
  ⟨(r, θ), ⟨hr, hθ⟩, rfl⟩

theorem norm_ofReal_mul_exp {r θ : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ) * Circle.exp θ‖ = r := by
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]

namespace FaceDisc

variable {c c' : TwoSphere × ℝ → SphereThree} {corners : Finset Circle}
  {angles : Circle → Finset (ℝ × ℝ)}

/-- A product neighbourhood `p` of the plane of a face disc: its level zero meets the open tube in
the sectors, the levels change sign there with the angle along the core, and only points of the
core and of `A` are added by closure. -/
structure IsPlane (D : FaceDisc f A c corners angles) (p : ℂ × ℝ → SphereThree) : Prop where
  plane_tube : ∀ x z w, ‖w‖ < 1 → p (x, 0) = f (z, w) → z ∈ corners ∧ w ∈ sectors (angles z)
  tube_plane : ∀ z ∈ corners, ∀ w ∈ sectors (angles z), ‖w‖ < 1 →
    f (z, w) ∈ p '' (univ ×ˢ {0})
  plane_side : ∀ x z w, ‖w‖ < 1 → p (x, 0) = f (z, w) →
    ∀ᶠ v in 𝓝 (z, w), ∀ q, p q = f v →
      (0 ≤ q.2 ↔ 0 ≤ ((v.1 : ℂ) / (z : ℂ)).arg) ∧ (q.2 = 0 ↔ ((v.1 : ℂ) / (z : ℂ)).arg = 0)
  closure_plane : closure (p '' (univ ×ˢ {0})) ⊆ p '' (univ ×ˢ {0}) ∪ coreCircle f ∪ A
  disc_subset : (fun x => c (D.disc x, 0)) '' ball 0 1 ⊆ p '' (univ ×ˢ {0})

/-- The disc stretched down to the knot at the corners. -/
private theorem exists_stretched (hf : IsOpenEmbedding f) (hc : IsOpenEmbedding c)
    (D : FaceDisc f A c corners angles) :
    ∃ e : ℂ → TwoSphere, IsOpenEmbedding e ∧ ∀ y, y ∈ range e ↔ y ∈ D.disc '' ball 0 1 ∨
      ∃ z ∈ corners, ∃ w ∈ sectors (angles z), ‖w‖ < 1 ∧ c (y, 0) = f (z, w) := by
  set π : corners → ℂ → TwoSphere := fun z w => (invFun c (f (z, w))).1
  have hπ : ∀ (z : corners) w, ‖w‖ ≤ 1 → c (π z w, 0) = f (z, w) := fun z w hw => by
    obtain ⟨x, hx⟩ := D.tube_mem z z.2 w hw
    simp only [π, ← hx, leftInverse_invFun hc.injective _]
  have htube := hf
  have hc0 : IsEmbedding fun x => c (x, 0) := hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hπc : ∀ z, ContinuousOn (π z) (closedBall 0 1) := fun z => by
    refine hc0.isInducing.continuousOn_iff.2 ((htube.continuous.comp
      (Continuous.prodMk_right (z : Circle))).continuousOn.congr fun w hw => ?_)
    exact hπ z w (mem_closedBall_zero_iff.1 hw)
  have hπeq : ∀ {i j : corners} {v w}, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → π i v = π j w → i = j ∧ v = w :=
    fun {i j v w} hv hw he => by
      have h := (hπ i v hv).symm.trans ((congrArg (fun y => c (y, 0)) he).trans (hπ j w hw))
      simp only [htube.injective.eq_iff, Prod.mk.injEq] at h
      exact ⟨Subtype.ext h.1, h.2⟩
  obtain ⟨e, he, hr⟩ := exists_isOpenEmbedding_stretch hπc
    (fun z v hv w hw h => (hπeq (mem_closedBall_zero_iff.1 hv) (mem_closedBall_zero_iff.1 hw) h).2)
    (fun i j hij => disjoint_left.2 fun y ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩ => hij
      (hπeq (mem_closedBall_zero_iff.1 hv) (mem_closedBall_zero_iff.1 hw) (hv'.trans hw'.symm)).1)
    (D.continuousOn_disc.mono ball_subset_closedBall) (D.injOn_disc.mono ball_subset_closedBall)
    fun x hx i w hw he => by
      have := (D.disc_tube x hx i w (by linarith) (by rw [← he]; exact hπ i w (by linarith))).2.2
      linarith
  refine ⟨e, he, fun y => ?_⟩
  rw [hr]
  constructor
  · rintro (⟨hy, -⟩ | hy)
    · exact Or.inl hy
    obtain ⟨i, _, ⟨w, ⟨hw, x, hx, hxw⟩, rfl⟩, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨-, hsec, hgt⟩ := D.disc_tube x hx i w hw (by rw [hxw]; exact hπ i w hw.le)
    have hlt : ‖stretch w‖ < 1 := by rw [norm_stretch hgt]; linarith
    have h2 : ‖w‖⁻¹ < 2 := by rw [inv_lt_comm₀ (by linarith) two_pos]; linarith
    exact Or.inr ⟨i, i.2, stretch w, smul_mem_sectors hsec (by linarith), hlt, hπ i _ hlt.le⟩
  · suffices h : ∀ z ∈ corners, ∀ w ∈ sectors (angles z), ‖w‖ < 1 → c (y, 0) = f (z, w) →
        y ∈ ⋃ i, π i '' (stretch '' {w | ‖w‖ < 1 ∧ π i w ∈ D.disc '' ball 0 1}) by
      rintro (⟨x, hx, rfl⟩ | ⟨z, hz, w, hw, hw1, hy⟩)
      · by_cases hi : ∃ i, D.disc x ∈ π i '' ball 0 1
        · obtain ⟨i, w, hw, hwe⟩ := hi
          have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
          have hy : c (D.disc x, 0) = f (i, w) := by rw [← hwe]; exact hπ i w hw1.le
          exact Or.inr (h i i.2 w (D.disc_tube x hx i w hw1 hy).2.1 hw1 hy)
        · exact Or.inl ⟨⟨x, hx, rfl⟩, by simpa using hi⟩
      · exact Or.inr (h z hz w hw hw1 hy)
    intro z hz w hw hw1 hy
    obtain ⟨a, ha, ⟨r, θ⟩, ⟨hr0, hθ⟩, rfl⟩ := mem_sectors.1 hw
    simp only [mem_Ioi] at hr0
    rw [norm_ofReal_mul_exp hr0.le] at hw1
    set v : ℂ := (((1 + r) / 2 : ℝ) : ℂ) * Circle.exp θ
    have hv : ‖v‖ = (1 + r) / 2 := norm_ofReal_mul_exp (by linarith)
    obtain ⟨x, hx, hxv⟩ := D.tube_disc z hz v (mem_sectors.2 ⟨a, ha,
      ofReal_mul_exp_mem_sector (by linarith) hθ⟩)
      (by linarith) (by linarith)
    have hsv : stretch v = (r : ℂ) * Circle.exp θ := by
      have : 1 + (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + r : ℝ) ≠ 0)
      rw [stretch, hv, Complex.real_smul]
      push_cast
      simp only [v]
      push_cast
      field_simp
      ring
    refine mem_iUnion.2 ⟨⟨z, hz⟩, stretch v, ⟨v, ⟨by linarith, x, hx, ?_⟩, rfl⟩, ?_⟩
    · exact (Prod.ext_iff.1 (hc.injective (hxv.trans (hπ ⟨z, hz⟩ v (by linarith)).symm))).1
    · rw [hsv]
      exact (Prod.ext_iff.1 (hc.injective ((hπ ⟨z, hz⟩ _
        (by rw [norm_ofReal_mul_exp hr0.le]; linarith)).trans hy.symm))).1

/-- Near a corner the level of the collar has the sign of the angle along the knot. -/
private theorem exists_side (hf : IsOpenEmbedding f) (hc : IsOpenEmbedding c')
    (D : FaceDisc f A c corners angles)
    (h0 : ∀ x, c' (x, 0) = c (x, 0)) {z : Circle} (hz : z ∈ corners)
    (hrise : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, c' q = f (z * Circle.exp t, 0) → (0 ≤ q.2 ↔ 0 ≤ t))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) : ∃ δ > 0, ∀ t, |t| < δ → ∀ w : ℂ, ‖w‖ ≤ r → ∀ q,
      c' q = f (z * Circle.exp t, w) → (0 ≤ q.2 ↔ 0 ≤ t) ∧ (q.2 = 0 ↔ t = 0) := by
  have htube := hf
  set τ : ℝ × ℂ → SphereThree := fun v => f (z * Circle.exp v.1, v.2)
  have hτ : Continuous τ := htube.continuous.comp
    ((continuous_const.mul (Circle.exp.continuous.comp continuous_fst)).prodMk continuous_snd)
  obtain ⟨U, V, hU, -, h0U, hV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_closedBall (0 : ℂ) r) (hc.isOpen_range.preimage hτ) fun v hv => by
      obtain ⟨x, hx⟩ := D.tube_mem z hz v.2 ((mem_closedBall_zero_iff.1 hv.2).trans hr.le)
      refine ⟨(x, 0), ?_⟩
      simp only [τ, mem_singleton_iff.1 hv.1, Circle.exp_zero, mul_one]
      exact (h0 x).trans hx
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), z * Circle.exp t ∉ D.level := by
    have hfin : ∀ ζ ∈ D.level, ∀ᶠ t in 𝓝[≠] (0 : ℝ), z * Circle.exp t ≠ ζ := fun ζ _ => by
      rcases eq_or_ne ζ z with rfl | hne
      · have hpi : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ Ioo (-Real.pi) Real.pi :=
          nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
        filter_upwards [hpi, self_mem_nhdsWithin] with t ht ht0 he
        obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (mul_eq_left.1 he)
        obtain ⟨h₁, h₂⟩ := ht
        have hm0 : m = 0 := by
          have h₃ : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
          have h₄ : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
          have h₃' : m < 1 := by exact_mod_cast h₃
          have h₄' : -1 < m := by exact_mod_cast h₄
          omega
        exact ht0 (by simpa [hm0] using hm)
      · refine nhdsWithin_le_nhds (ContinuousAt.eventually_ne ?_ (by simpa using hne.symm))
        exact (continuous_const.mul Circle.exp.continuous).continuousAt
    filter_upwards [(eventually_all_finset D.level).2 hfin] with t ht hmem using ht _ hmem rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hU.eventually_mem (h0U rfl)).and (hrise.and (eventually_nhdsWithin_iff.1 hne)))
  refine ⟨δ, hδ, fun t ht w hw q hq => ?_⟩
  have hw1 : ‖w‖ < 1 := hw.trans_lt hr
  rcases eq_or_ne t 0 with rfl | ht0
  · obtain ⟨x, hx⟩ := D.tube_mem z hz w hw1.le
    rw [Circle.exp_zero, mul_one, ← hx] at hq
    simp [hc.injective (hq.trans (h0 x).symm)]
  set G : ℂ → ℝ := fun v => (invFun c' (τ (t, v))).2
  have hmem : ∀ v ∈ closedBall (0 : ℂ) r, τ (t, v) ∈ range c' := fun v hv =>
    hUV (mk_mem_prod (hball (y := t) (by simpa [Real.dist_eq] using ht)).1 (hV hv))
  have hG : ContinuousOn G (closedBall 0 r) := by
    refine continuous_snd.comp_continuousOn (hc.isEmbedding.isInducing.continuousOn_iff.2 ?_)
    exact (hτ.comp (Continuous.prodMk_right t)).continuousOn.congr fun v hv =>
      invFun_eq (hmem v hv)
  have hG0 : ∀ v ∈ closedBall (0 : ℂ) r, G v ≠ 0 := fun v hv hv0 => by
    have he : c' (invFun c' (τ (t, v))) = τ (t, v) := invFun_eq (hmem v hv)
    refine (hball (y := t) (by simpa [Real.dist_eq] using ht)).2.2 ht0
      (D.tube_mem_level _ v ((mem_closedBall_zero_iff.1 hv).trans_lt hr)
        ⟨(invFun c' (τ (t, v))).1, ?_⟩)
    show c _ = τ (t, v)
    have h2 : ((invFun c' (τ (t, v))).1, (0 : ℝ)) = invFun c' (τ (t, v)) := Prod.ext rfl hv0.symm
    exact (h0 _).symm.trans ((congrArg c' h2).trans he)
  have hq2 : G w = q.2 := by
    simp only [G, τ, ← hq, leftInverse_invFun hc.injective _]
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr0
  have hcore : 0 ≤ G 0 ↔ 0 ≤ t :=
    (hball (y := t) (by simpa [Real.dist_eq] using ht)).2.1 _ (invFun_eq (hmem 0 h00))
  have hwr : w ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.2 hw
  have hconn := ((convex_closedBall (0 : ℂ) r).isPreconnected.image G hG).ordConnected
  refine ⟨?_, iff_of_false (hq2 ▸ hG0 w hwr) ht0⟩
  rw [← hcore, ← hq2]
  by_contra hsign
  rw [iff_iff_and_or_not_and_not] at hsign
  simp only [not_le, not_or, not_and, not_lt] at hsign
  rcases le_or_gt 0 (G w) with h | h
  · obtain ⟨v, hv, hv0⟩ := hconn.out (mem_image_of_mem G h00) (mem_image_of_mem G hwr)
      ⟨(hsign.1 h).le, h⟩
    exact hG0 v hv hv0
  · obtain ⟨v, hv, hv0⟩ := hconn.out (mem_image_of_mem G hwr) (mem_image_of_mem G h00)
      ⟨h.le, hsign.2 h⟩
    exact hG0 v hv hv0

/-- Beside an arc of the rim in an open set `U` a path in the open disc stays in `U` and off `A`,
from near the end of one corner to near the beginning of another one. -/
theorem exists_edge_path (hf : IsOpenEmbedding f) (hc : IsOpenEmbedding c)
    (D : FaceDisc f A c corners angles) {U : Set SphereThree} (hU : IsOpen U) {α β : ℝ}
    (hAU : ∀ t ∈ uIcc α β, c (D.disc (Circle.exp t : ℂ), 0) ∈ U)
    {z z' : Circle} {φ φ' : ℝ} {q q' : ℝ × ℝ} (hz : z ∈ corners) (hq : q ∈ angles z)
    (hφ : φ = q.2) (hz' : z' ∈ corners) (hq' : q' ∈ angles z') (hφ' : φ' = q'.1)
    (hlq : q.1 < q.2) (hlq' : q'.1 < q'.2)
    (hα : c (D.disc (Circle.exp α : ℂ), 0) = f (z, ((1 / 2 : ℝ) : ℂ) * Circle.exp φ))
    (hβ : c (D.disc (Circle.exp β : ℂ), 0) = f (z', ((1 / 2 : ℝ) : ℂ) * Circle.exp φ'))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ θ ∈ Ioo (φ - ε) φ, ∃ θ' ∈ Ioo φ' (φ' + ε),
      ∃ r ∈ Ioo (0 : ℝ) 1, ∃ r' ∈ Ioo (0 : ℝ) 1,
        JoinedIn ((fun x => c (D.disc x, 0)) '' ball 0 1 ∩ (U \ A))
          (f (z, (r : ℂ) * (Circle.exp θ : ℂ))) (f (z', (r' : ℂ) * (Circle.exp θ' : ℂ))) := by
  set G : ℂ → SphereThree := fun x => c (D.disc x, 0)
  have hG : ContinuousOn G (closedBall 0 1) :=
    hc.continuous.comp_continuousOn (D.continuousOn_disc.prodMk continuousOn_const)
  set E : Set ℂ := (fun t : ℝ => (Circle.exp t : ℂ)) '' uIcc α β
  have hAs : ∀ {t : ℝ}, (Circle.exp t : ℂ) ∈ sphere (0 : ℂ) 1 := fun {t} => by simp
  have hAc : IsCompact E :=
    isCompact_uIcc.image (continuous_subtype_val.comp Circle.exp.continuous)
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hG _ hU
  obtain ⟨η, hη, hηA⟩ := hAc.exists_thickening_subset_open
    (hO.inter (isClosed_closure (s := ball (0 : ℂ) 1 ∩ G ⁻¹' A)).isOpen_compl) <| by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨(hOeq.subset ⟨hAU t ht, sphere_subset_closedBall hAs⟩).1, ?_⟩
      exact D.disc_circles _ hAs
  set T := thickening η E ∩ ball (0 : ℂ) 1
  have hT : ∀ x ∈ T, G x ∈ G '' ball 0 1 ∩ (U \ A) := by
    rintro x ⟨hxA, hx⟩
    obtain ⟨hxO, hxc⟩ := hηA hxA
    exact ⟨mem_image_of_mem G hx, (hOeq.superset ⟨hxO, ball_subset_closedBall hx⟩).1,
      fun hxA' => hxc (subset_closure ⟨hx, hxA'⟩)⟩
  set δ := min (η / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδη : δ < η := (min_le_left _ _).trans_lt (by linarith)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  set ρ : ℝ → ℂ := fun t => ((1 - δ : ℝ) : ℂ) * Circle.exp t
  have hanorm : ∀ t, ρ t ∈ ball (0 : ℂ) 1 := fun t => mem_ball_zero_iff.2 <| by
    rw [norm_ofReal_mul_exp (by linarith)]; linarith
  have hadist : ∀ t, dist (ρ t) (Circle.exp t : ℂ) = δ := fun t => by
    rw [Complex.dist_eq, show ρ t - (Circle.exp t : ℂ) = ((-δ : ℝ) : ℂ) * Circle.exp t by
      simp only [ρ]; push_cast; ring, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_pos hδ0]
  -- along the edge
  have hmid : JoinedIn T (ρ α) (ρ β) := by
    refine JoinedIn.ofLine (f := fun s => ρ ((1 - s) * α + s * β)) (by fun_prop) (by simp) (by simp)
      ?_
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨mem_thickening_iff.2 ⟨_, mem_image_of_mem _ ?_, (hadist _).trans_lt hδη⟩, hanorm _⟩
    rw [← segment_eq_uIcc]
    exact ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, by simp⟩
  -- to a point of a corner near an end of the edge
  have hend : ∀ (ζ : Circle) (t φ σ : ℝ) (a : ℝ × ℝ), ζ ∈ corners → a ∈ angles ζ → t ∈ uIcc α β →
      G (Circle.exp t : ℂ) = f (ζ, ((1 / 2 : ℝ) : ℂ) * Circle.exp φ) →
      (∀ᶠ s in 𝓝[>] (0 : ℝ), φ + σ * s ∈ Ioo a.1 a.2) →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ x, G x = f (ζ, ((1 / 2 + s : ℝ) : ℂ) * Circle.exp (φ + σ * s)) ∧
        JoinedIn T x (ρ t) := by
    intro ζ t φ σ a hζ ha ht htG hφ
    set γ : ℝ → SphereThree := fun s =>
      f (ζ, ((1 / 2 + s : ℝ) : ℂ) * Circle.exp (φ + σ * s))
    have hγ : Continuous γ :=
      hf.continuous.comp (continuous_const.prodMk (by fun_prop))
    have hfar : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        γ s ∉ G '' (closedBall 0 1 \ ball (Circle.exp t : ℂ) η) := by
      refine nhdsWithin_le_nhds (hγ.continuousAt.eventually_mem
        ((((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
          (hG.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds ?_))
      rintro ⟨x, ⟨hx, hxne⟩, hxe⟩
      have : G x = G (Circle.exp t : ℂ) := hxe.trans (Eq.trans (by simp [γ]) htG.symm)
      rw [D.injOn_disc hx (sphere_subset_closedBall hAs) (Prod.ext_iff.1 (hc.injective this)).1]
        at hxne
      exact hxne (mem_ball_self hη)
    filter_upwards [hfar, hφ, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 2))] with s hs hφs hs0 hs1
    rw [mem_Ioi] at hs0
    rw [mem_Iio] at hs1
    obtain ⟨x, hx, hxs⟩ := D.tube_disc ζ hζ (((1 / 2 + s : ℝ) : ℂ) * Circle.exp (φ + σ * s))
      (mem_sectors.2 ⟨a, ha, ofReal_mul_exp_mem_sector (by linarith) hφs⟩)
      (by rw [norm_ofReal_mul_exp (by linarith)]; linarith)
      (by rw [norm_ofReal_mul_exp (by linarith)]; linarith)
    refine ⟨x, hxs, ?_⟩
    have hxb : x ∈ ball (Circle.exp t : ℂ) η := by
      by_contra hne
      exact hs ⟨x, ⟨ball_subset_closedBall hx, hne⟩, hxs⟩
    refine (JoinedIn.ofLine (f := fun u => (1 - u) • x + u • ρ t) (by fun_prop) (by simp)
      (by simp) ?_)
    rintro _ ⟨u, hu, rfl⟩
    have h := ((convex_ball (Circle.exp t : ℂ) η).inter (convex_ball (0 : ℂ) 1)) ⟨hxb, hx⟩
      ⟨mem_ball.2 ((hadist t).trans_lt hδη), hanorm t⟩ (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)
      hu.1 (by ring)
    exact ⟨mem_thickening_iff.2 ⟨_, mem_image_of_mem _ ht, mem_ball.1 h.1⟩, h.2⟩
  have hs1 := hend z α φ (-1) q hz hq left_mem_uIcc hα <| by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < q.2 - q.1 by linarith)] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hs2 := hend z' β φ' 1 q' hz' hq' right_mem_uIcc hβ <| by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < q'.2 - q'.1 by linarith)] with s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨s, ⟨x, hx, hjx⟩, ⟨y, hy, hjy⟩, hs0, hs1, hsε⟩ :=
    (hs1.and (hs2.and (((eventually_mem_nhdsWithin (a := (0 : ℝ))).and
      (((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).and
        (eventually_lt_nhds hε)).filter_mono nhdsWithin_le_nhds))))).exists
  rw [mem_Ioi] at hs0
  have hj : JoinedIn T x y := hjx.trans (hmid.trans hjy.symm)
  refine ⟨φ + -1 * s, ⟨by linarith, by linarith⟩, φ' + 1 * s, ⟨by linarith, by linarith⟩,
    1 / 2 + s, ⟨by linarith, by linarith⟩, 1 / 2 + s, ⟨by linarith, by linarith⟩, ?_⟩
  rw [← hx, ← hy]
  refine ⟨hj.somePath.map' (hG.mono ?_), fun u => hT _ (hj.somePath_mem u)⟩
  exact range_subset_iff.2 fun u => ball_subset_closedBall (hj.somePath_mem u).2

/-- The plane, for a collar whose levels increase along the knot at the corners. -/
private theorem exists_plane_of_rise (hf : IsOpenEmbedding f) (hc : IsOpenEmbedding c)
    (hc' : IsOpenEmbedding c') (D : FaceDisc f A c corners angles)
    (h0 : ∀ x, c' (x, 0) = c (x, 0))
    (hrise : ∀ z ∈ corners, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q, c' q = f (z * Circle.exp t, 0) →
      (0 ≤ q.2 ↔ 0 ≤ t)) :
    ∃ p : ℂ × ℝ → SphereThree, IsOpenEmbedding p ∧ D.IsPlane p := by
  obtain ⟨e, he, hr⟩ := D.exists_stretched hf hc
  have htube := hf
  have himg : (fun q : ℂ × ℝ => c' (e q.1, q.2)) '' (univ ×ˢ {0}) =
      (fun y => c (y, 0)) '' range e := by
    ext p
    constructor
    · rintro ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩
      rw [mem_singleton_iff] at hs
      subst hs
      exact ⟨e x, mem_range_self x, (h0 _).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨(x, 0), by simp, h0 _⟩
  have hc0 : IsClosedEmbedding fun y => c (y, 0) :=
    (hc.continuous.comp (Continuous.prodMk_left 0)).isClosedEmbedding
      (hc.injective.comp fun _ _ h => (Prod.ext_iff.1 h).1)
  have hinj : ∀ {z ζ : Circle} {w v : ℂ}, f (z, w) = f (ζ, v) → z = ζ ∧ w = v :=
    fun h => Prod.ext_iff.1 (htube.injective h)
  refine ⟨fun q => c' (e q.1, q.2), hc'.comp (he.prodMap IsOpenEmbedding.id),
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x z w hw hxw
    rw [h0] at hxw
    rcases (hr _).1 (mem_range_self x) with ⟨v, hv, hve⟩ | ⟨ζ, hζ, v, hv, -, hζv⟩
    · obtain ⟨hz, hsec, -⟩ := D.disc_tube v hv z w hw (by rw [hve]; exact hxw)
      exact ⟨hz, hsec⟩
    · obtain ⟨rfl, rfl⟩ := hinj (hxw.symm.trans hζv)
      exact ⟨hζ, hv⟩
  · intro z hz w hw hw1
    obtain ⟨y, hy⟩ := D.tube_mem z hz w hw1.le
    rw [himg]
    exact ⟨y, (hr y).2 (Or.inr ⟨z, hz, w, hw, hw1, hy⟩), hy⟩
  · intro x z w hw hxw
    have hz : z ∈ corners := by
      rw [h0] at hxw
      rcases (hr _).1 (mem_range_self x) with ⟨v, hv, hve⟩ | ⟨ζ, hζ, v, -, -, hζv⟩
      · exact (D.disc_tube v hv z w hw (by rw [hve]; exact hxw)).1
      · exact (hinj (hxw.symm.trans hζv)).1 ▸ hζ
    obtain ⟨δ, hδ, hside⟩ := D.exists_side hf hc' h0 hz (hrise z hz)
      (r := (‖w‖ + 1) / 2) (by positivity) (by linarith)
    have hdiv : ∀ v : Circle × ℂ, (v.1 : ℂ) / (z : ℂ) = ((v.1 / z : Circle) : ℂ) := fun v =>
      (Circle.coe_div _ _).symm
    have harg : ContinuousAt (fun v : Circle × ℂ => ((v.1 : ℂ) / (z : ℂ)).arg) (z, w) :=
      (Complex.continuousAt_arg (by simp)).comp
        (by fun_prop)
    have h1 : ∀ᶠ v in 𝓝 (z, w), |((v.1 : ℂ) / (z : ℂ)).arg| < δ :=
      harg.abs.eventually_lt continuousAt_const (by simpa using hδ)
    have h2 : ∀ᶠ v in 𝓝 (z, w), ‖(v : Circle × ℂ).2‖ < (‖w‖ + 1) / 2 :=
      (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
        (show ‖w‖ < (‖w‖ + 1) / 2 by linarith)
    filter_upwards [h1, h2] with v hv1 hv2 q hq
    have hv : z * Circle.exp ((v.1 : ℂ) / (z : ℂ)).arg = v.1 := by
      rw [hdiv, Circle.exp_arg, mul_div_cancel]
    exact hside _ hv1 v.2 hv2.le (e q.1, q.2) (by rw [hv]; exact hq)
  · rw [himg, hc0.closure_image_eq]
    rintro _ ⟨y, hy, rfl⟩
    -- in the disc of a corner
    have hcor : ∀ z ∈ corners, ∀ w, ‖w‖ < 1 → c (y, 0) = f (z, w) →
        c (y, 0) ∈ (fun x => c (x, 0)) '' range e ∪ coreCircle f ∪ A := by
      intro z hz w hw hyw
      set C : Set ℂ := ⋃ a ∈ angles z, (fun q : ℝ × ℝ => (q.1 : ℂ) * Circle.exp q.2) ''
        Icc 0 1 ×ˢ Icc a.1 a.2
      have hC : IsCompact C := (angles z).isCompact_biUnion fun a _ =>
        (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
      have hCcl : IsClosed (f '' ({z} ×ˢ C)) :=
        ((isCompact_singleton.prod hC).image htube.continuous).isClosed
      have hN : IsOpen (f '' (univ ×ˢ ball (0 : ℂ) 1)) :=
        htube.isOpenMap _ (isOpen_univ.prod isOpen_ball)
      have hrest : IsClosed {v : Circle × ℂ | v.1 = z}ᶜᶜ := by
        rw [compl_compl]
        exact isClosed_eq continuous_fst continuous_const
      have hlev : ∀ᶠ p in 𝓝 (c (y, 0)), ∀ v, p = f v → ‖v.2‖ < 1 ∧
          (v.1 ∈ corners → v.1 = z) := by
        have hfin : IsClosed (((corners : Set Circle) \ {z}) ×ˢ (univ : Set ℂ)) :=
          (corners.finite_toSet.sdiff).isClosed.prod isClosed_univ
        have hopen : IsOpen (f '' ((univ ×ˢ ball (0 : ℂ) 1) ∩
            (((corners : Set Circle) \ {z}) ×ˢ (univ : Set ℂ))ᶜ)) :=
          htube.isOpenMap _ ((isOpen_univ.prod isOpen_ball).inter hfin.isOpen_compl)
        filter_upwards [hopen.mem_nhds ⟨(z, w), ⟨⟨mem_univ _, mem_ball_zero_iff.2 hw⟩,
          by simp⟩, hyw.symm⟩] with p hp v hpv
        obtain ⟨v', ⟨⟨-, hb⟩, hne⟩, rfl⟩ := hp
        obtain rfl := htube.injective hpv
        exact ⟨mem_ball_zero_iff.1 hb, fun hv => by_contra fun h => hne ⟨⟨hv, h⟩, mem_univ _⟩⟩
      have hmem : c (y, 0) ∈ f '' ({z} ×ˢ C) := by
        refine hCcl.closure_eq ▸ ?_
        have hyc : c (y, 0) ∈ closure ((fun x => c (x, 0)) '' range e) :=
          hc0.closure_image_eq _ ▸ mem_image_of_mem _ hy
        refine mem_closure_iff_nhds.2 fun U hU => ?_
        obtain ⟨p, ⟨hpU, hpN, hpl⟩, _, ⟨x, rfl⟩, hpx⟩ := mem_closure_iff_nhds.1 hyc _
          (inter_mem hU (inter_mem (hN.mem_nhds ⟨(z, w), ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩,
            hyw.symm⟩) hlev))
        obtain ⟨⟨ζ, v⟩, ⟨-, hv⟩, rfl⟩ := hpN
        rw [mem_ball_zero_iff] at hv
        have hsec : ζ ∈ corners ∧ v ∈ sectors (angles ζ) := by
          rcases (hr _).1 (mem_range_self x) with ⟨u, hu, hue⟩ | ⟨ζ', hζ', u, hu, -, he'⟩
          · obtain ⟨h₁, h₂, -⟩ := D.disc_tube u hu ζ v hv (by rw [hue]; exact hpx)
            exact ⟨h₁, h₂⟩
          · obtain ⟨rfl, rfl⟩ := hinj (hpx.symm.trans he')
            exact ⟨hζ', hu⟩
        obtain rfl : ζ = z := (hpl _ rfl).2 hsec.1
        obtain ⟨a, ha, ⟨r, θ⟩, ⟨hr0, hθ⟩, hrθ⟩ := mem_sectors.1 hsec.2
        refine ⟨_, hpU, ⟨(ζ, v), ⟨rfl, mem_biUnion ha ⟨(r, θ), ⟨⟨le_of_lt hr0, ?_⟩,
          Ioo_subset_Icc_self hθ⟩, hrθ⟩⟩, rfl⟩⟩
        rw [← norm_ofReal_mul_exp (le_of_lt hr0) (θ := θ)]
        exact (congrArg norm hrθ).trans_le hv.le
      obtain ⟨⟨ζ, v⟩, ⟨hζ, hv⟩, hp⟩ := hmem
      obtain ⟨a, ha, ⟨r, θ⟩, ⟨hr0, hθ⟩, rfl⟩ := mem_iUnion₂.1 hv
      rw [mem_singleton_iff] at hζ
      subst hζ
      obtain ⟨-, rfl⟩ := hinj (hp.trans hyw)
      rcases hr0.1.eq_or_lt with rfl | hr0'
      · exact Or.inl (Or.inr ⟨_, by simpa using hp⟩)
      have hend := D.end_mem _ hz a ha r ⟨hr0', hr0.2⟩
      rcases eq_or_ne θ a.1 with rfl | hlo
      · exact Or.inr (hp ▸ hend.1)
      rcases eq_or_ne θ a.2 with rfl | hhi
      · exact Or.inr (hp ▸ hend.2)
      exact Or.inl (Or.inl ⟨y, (hr y).2 (Or.inr ⟨_, hz, _, mem_sectors.2 ⟨a, ha,
        ofReal_mul_exp_mem_sector hr0' ⟨lt_of_le_of_ne hθ.1 (Ne.symm hlo),
          lt_of_le_of_ne hθ.2 hhi⟩⟩, hw, hyw⟩), rfl⟩)
    by_cases hd : ∃ z ∈ corners, ∃ w, ‖w‖ < 1 ∧ c (y, 0) = f (z, w)
    · obtain ⟨z, hz, w, hw, hyw⟩ := hd
      exact hcor z hz w hw hyw
    have hK : IsClosed ((fun x => c (x, 0)) ⁻¹'
        (f '' ((corners : Set Circle) ×ˢ closedBall (0 : ℂ) (3 / 4)))) :=
      ((corners.finite_toSet.isCompact.prod (isCompact_closedBall _ _)).image
        htube.continuous).isClosed.preimage hc0.continuous
    have hyK : y ∈ closure (range e \ (fun x => c (x, 0)) ⁻¹'
        (f '' ((corners : Set Circle) ×ˢ closedBall (0 : ℂ) (3 / 4)))) := by
      rw [Set.sdiff_eq, inter_comm]
      refine hK.isOpen_compl.inter_closure ⟨?_, hy⟩
      rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, he'⟩
      exact hd ⟨z, hz, w, by linarith [mem_closedBall_zero_iff.1 hw], he'.symm⟩
    have hsub : range e \ (fun x => c (x, 0)) ⁻¹'
        (f '' ((corners : Set Circle) ×ˢ closedBall (0 : ℂ) (3 / 4))) ⊆
        D.disc '' closedBall 0 1 := by
      rintro p ⟨hp, hpK⟩
      rcases (hr p).1 hp with h | ⟨z, hz, w, hw, hw1, hpw⟩
      · exact image_mono ball_subset_closedBall h
      have hgt : 3 / 4 < ‖w‖ := not_le.1 fun hle =>
        hpK ⟨(z, w), ⟨hz, mem_closedBall_zero_iff.2 hle⟩, hpw.symm⟩
      obtain ⟨x, hx, hxw⟩ := D.tube_disc z hz w hw (by linarith) hw1
      exact ⟨x, ball_subset_closedBall hx,
        (Prod.ext_iff.1 (hc.injective (hxw.trans hpw.symm))).1⟩
    obtain ⟨x, hx, rfl⟩ := closure_minimal hsub
      ((isCompact_closedBall _ _).image_of_continuousOn D.continuousOn_disc).isClosed hyK
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hlt | heq
    · exact Or.inl (Or.inl ⟨_, (hr _).2 (Or.inl ⟨x, mem_ball_zero_iff.2 hlt, rfl⟩), rfl⟩)
    · rcases D.disc_rim x (mem_sphere_zero_iff_norm.2 heq) with h | h
      · exact Or.inr h
      · exact absurd h hd
  · rw [himg]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, (hr _).2 (Or.inl ⟨x, hx, rfl⟩), rfl⟩

/-- **The plane of a face disc.** -/
theorem exists_plane (hf : IsOpenEmbedding f) (hc : IsOpenEmbedding c)
    (D : FaceDisc f A c corners angles) :
    ∃ p : ℂ × ℝ → SphereThree, IsOpenEmbedding p ∧ D.IsPlane p := by
  rcases D.side with h | h
  · exact D.exists_plane_of_rise hf hc hc (fun _ => rfl) h
  · refine D.exists_plane_of_rise hf hc (c' := fun q => c (q.1, -q.2))
      (hc.comp (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)) (fun x => by simp)
      fun z hz => ?_
    filter_upwards [h z hz] with t ht q hq
    exact (neg_nonpos (a := q.2)).symm.trans (ht _ hq)

end FaceDisc

end Canon.PropertyR
