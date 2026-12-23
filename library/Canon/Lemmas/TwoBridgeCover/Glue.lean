/-
Plats glued from two balls with two chords each, and homeomorphisms between them.
-/
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.Topology.Isotopy
import Canon.Lemmas.Topology.SphereCone
import Canon.Lemmas.Topology.SphereIsotopyOrientation
import Canon.Lemmas.TwoBridgeCover.Extends
import Canon.Lemmas.TwoBridgeCover.LensCover
import Canon.Lemmas.TwoBridgeCover.Twist

/-!
# Gluing the sphere from two balls

Two homeomorphisms of the closed ball which agree on its boundary give a homeomorphism of the
3-sphere that preserves both hemispheres.  If their common boundary value is isotopic to the
identity, so is the glued homeomorphism: cone the isotopy and apply the Alexander trick.

A plat is the union of two chords in either hemisphere, placed by two homeomorphisms `u` and `l`
of the ball.  If `A ∘ (u⁻¹ l) = (u'⁻¹ l') ∘ B` on the boundary, where `A` and `B` extend over the
ball with its chords, the plats of `(u, l)` and `(u', l')` differ by a glued homeomorphism.

## Main definitions and results

* `Knot.TwoBridgeCover.plat`
* `Knot.TwoBridgeCover.exists_isotopicB_refl_plat_apply`,
  `Knot.TwoBridgeCover.exists_isotopicB_refl_image_plat`
* `Knot.TwoBridgeCover.exists_isotopicB_refl_image_plat_swap`
* `Knot.TwoBridgeCover.isOrientationPreserving_of_isotopicB_refl`
-/

open Metric Set Function
open scoped unitInterval

noncomputable section

namespace Knot.TwoBridgeCover

/-- The projection of the 3-sphere onto the ball along the third coordinate. -/
def ballProj (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨vec (x.1 0) (x.1 1) (x.1 3), by
    have h := sum_sq_eq_one x
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_eq]
    simp only [vec_apply_zero, vec_apply_one, vec_apply_two]
    nlinarith [sq_nonneg (x.1 2)]⟩

/-- The projection of the three-sphere to the ball is continuous. -/
theorem continuous_ballProj : Continuous ballProj := by
  have h : ∀ i : Fin 4, Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => x.1 i :=
    fun i => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_subtype_val
  exact (continuous_vec (h 0) (h 1) (h 3)).subtype_mk _

/-- Projecting a hemisphere point gives back the point of the ball. -/
theorem ballProj_hemisphere {e : ℝ} (he : e ^ 2 = 1)
    (q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : ballProj (hemisphere e he q) = q := by
  refine Subtype.ext ?_
  change vec (q.1 0) (q.1 1) (q.1 2) = q.1
  exact (eq_vec q.1).symm

/-- A point on the side of `e` is the hemisphere point of its projection. -/
theorem hemisphere_ballProj {e : ℝ} (he : e ^ 2 = 1) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : 0 ≤ e * x.1 2) : hemisphere e he (ballProj x) = x := by
  obtain ⟨q, rfl⟩ := exists_hemisphere_eq he hx
  rw [ballProj_hemisphere]

/-- The projection of the equator is the boundary of the ball. -/
theorem ballProj_equator (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ballProj (equator q) = toBall q := by
  refine Subtype.ext ?_
  change vec (q.1 0) (q.1 1) (q.1 2) = q.1
  exact (eq_vec q.1).symm

/-- The two hemispheres: `+1` the upper, `-1` the lower. -/
abbrev upper (q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  hemisphere 1 (one_pow 2) q

/-- The lower hemisphere. -/
abbrev lower (q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  hemisphere (-1) neg_one_sq q

/-- The map of the sphere that is `e` on the upper and `e'` on the lower hemisphere. -/
def glueFun (e e' : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if 0 ≤ x.1 2 then upper (e (ballProj x)) else lower (e' (ballProj x))

/-- A map of the ball that carries the boundary sphere into itself. -/
def KeepsBoundary (e : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∀ q, ∃ q', e (toBall q) = toBall q'

variable {e e' d d' : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-- The glued map is the first map on the upper hemisphere. -/
theorem glueFun_upper (q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    glueFun e e' (upper q) = upper (e q) := by
  have h2 : 0 ≤ (upper q).1 2 := by simp [hemisphere_apply_two]
  rw [glueFun, if_pos h2, ballProj_hemisphere]

/-- The glued map is the second map on the lower hemisphere when the two agree on the boundary. -/
theorem glueFun_lower (he : KeepsBoundary e) (h : ∀ q, e (toBall q) = e' (toBall q))
    (q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    glueFun e e' (lower q) = lower (e' q) := by
  by_cases h2 : 0 ≤ (lower q).1 2
  · have h0 : (lower q).1 2 = 0 := le_antisymm (by simp [hemisphere_apply_two]) h2
    obtain ⟨p, hp⟩ := exists_equator_eq h0
    have hq : q = toBall p := by
      rw [← ballProj_equator, hp, ballProj_hemisphere]
    subst hq
    obtain ⟨p', hp'⟩ := he p
    rw [glueFun, if_pos h2, ballProj_hemisphere, ← h, hp']
    exact (hemisphere_of_norm_eq_one _ rfl).trans (hemisphere_of_norm_eq_one _ rfl).symm
  · rw [glueFun, if_neg h2, ballProj_hemisphere]

/-- Every point of the sphere is in the upper or the lower hemisphere. -/
theorem exists_upper_or_lower_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (∃ q, upper q = x) ∨ ∃ q, lower q = x := by
  rcases le_total 0 (x.1 2) with h | h
  · exact Or.inl ⟨_, hemisphere_ballProj _ (by simpa using h)⟩
  · exact Or.inr ⟨_, hemisphere_ballProj _ (by simpa using h)⟩

/-- Gluing left inverses gives a left inverse of the glued map. -/
theorem glueFun_glueFun (he : KeepsBoundary e) (h : ∀ q, e (toBall q) = e' (toBall q))
    (hd : KeepsBoundary d) (h' : ∀ q, d (toBall q) = d' (toBall q))
    (hde : ∀ q, d (e q) = q) (hde' : ∀ q, d' (e' q) = q)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : glueFun d d' (glueFun e e' x) = x := by
  rcases exists_upper_or_lower_eq x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [glueFun_upper, glueFun_upper, hde]
  · rw [glueFun_lower he h, glueFun_lower hd h', hde']

/-- A glued family of maps is continuous. -/
theorem continuous_glueFun {T : Type*} [TopologicalSpace T]
    {E E' : T → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hE : Continuous (uncurry E)) (hE' : Continuous (uncurry E'))
    (hk : ∀ t, KeepsBoundary (E t)) (h : ∀ t q, E t (toBall q) = E' t (toBall q)) :
    Continuous fun p : T × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      glueFun (E p.1) (E' p.1) p.2 := by
  have hc : ∀ {F : T → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}, Continuous (uncurry F) → ∀ (ε : ℝ) (hε : ε ^ 2 = 1),
      Continuous fun p : T × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        hemisphere ε hε (F p.1 (ballProj p.2)) := fun {F} hF ε hε =>
    (continuous_hemisphere hε).comp
      (hF.comp (continuous_fst.prodMk (continuous_ballProj.comp continuous_snd)))
  refine Continuous.if_le (hc hE 1 (one_pow 2)) (hc hE' (-1) neg_one_sq) continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2).comp
      (continuous_subtype_val.comp continuous_snd)) fun p hp => ?_
  obtain ⟨q, hq⟩ := exists_equator_eq hp.symm
  rw [← hq, ballProj_equator]
  obtain ⟨q', hq'⟩ := hk p.1 q
  rw [hq', ← h p.1 q, hq']
  exact (hemisphere_of_norm_eq_one _ rfl).trans (hemisphere_of_norm_eq_one _ rfl).symm

/-- Two homeomorphisms of the ball with a common boundary value isotopic to the identity glue to a
homeomorphism of the sphere isotopic to the identity. -/
theorem exists_isotopicB_refl_glue
    (e e' : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (he : ∀ q, e (toBall q) = toBall (A q)) (he' : ∀ q, e' (toBall q) = toBall (A q))
    (hA : A.IsotopicB (Homeomorph.refl _)) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      h.IsotopicB (Homeomorph.refl _) ∧ (∀ q, h (upper q) = upper (e q)) ∧
        ∀ q, h (lower q) = lower (e' q) := by
  obtain ⟨H, hH0, hH1, hHh⟩ := Homeomorph.isotopic_iff.1 hA.symm
  -- the cone of the isotopy, and the rest, which fixes the boundary
  have hcone : ∀ (f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1), (∀ q, f (toBall q) = toBall (A q)) →
      ∃ E : I → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Continuous (uncurry E) ∧ (∀ t, IsHomeomorph (E t)) ∧ E 0 = id ∧ E 1 = f ∧
          ∀ t q, E t (toBall q) = toBall (H (t, q)) := by
    intro f hf
    set Ã := Homeomorph.SphereCone.coneHomeomorph A
    have hÃ : ∀ q, Ã (toBall q) = toBall (A q) := fun q =>
      Subtype.ext (Homeomorph.SphereCone.cone_of_norm_eq_one _ (mem_sphere_zero_iff_norm.1 q.2))
    obtain ⟨K, hK0, hK1, hKh, hKfix⟩ :=
      Homeomorph.exists_isotopy_of_forall_norm_eq_one (f.trans Ã.symm) fun x hx => by
        obtain ⟨q, rfl⟩ : ∃ q, toBall q = x := ⟨⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
        rw [Homeomorph.trans_apply, hf, ← hÃ, Ã.symm_apply_apply]
    let C : I → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun t x =>
      ⟨Homeomorph.SphereCone.cone (fun u => H (t, u)) x.1,
        Homeomorph.SphereCone.cone_mem_closedBall _ x.2⟩
    have hC : Continuous (uncurry C) :=
      ((Homeomorph.SphereCone.continuous_cone_family H.continuous).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    have hCt : ∀ t, IsHomeomorph (C t) := fun t => by
      convert (Homeomorph.SphereCone.coneHomeomorph ((hHh t).homeomorph _)).isHomeomorph using 1
      rfl
    have hC0 : ∀ x, C 0 x = x := fun x => Subtype.ext (by
      show Homeomorph.SphereCone.cone (fun u => H (0, u)) x.1 = x.1
      simp only [hH0]
      exact Homeomorph.SphereCone.cone_id _)
    have hC1 : ∀ x, C 1 x = Ã x := fun x => Subtype.ext (by
      show Homeomorph.SphereCone.cone (fun u => H (1, u)) x.1 = _
      simp only [hH1]
      rfl)
    refine ⟨fun t => C t ∘ fun x => K (t, x), hC.comp (continuous_fst.prodMk K.continuous),
      fun t => (hCt t).comp (hKh t), funext fun x => ?_, funext fun x => ?_, fun t q => ?_⟩
    · simp only [comp_apply, hK0, hC0, id_eq]
    · simp only [comp_apply, hK1, hC1, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    · simp only [comp_apply]
      rw [hKfix t (toBall q) (mem_sphere_zero_iff_norm.1 q.2)]
      exact Subtype.ext (Homeomorph.SphereCone.cone_of_norm_eq_one (fun u => H (t, u))
        (mem_sphere_zero_iff_norm.1 q.2))
  obtain ⟨E, hE, hEh, hE0, hE1, hEb⟩ := hcone e he
  obtain ⟨E', hE', hEh', hE0', hE1', hEb'⟩ := hcone e' he'
  have hk : ∀ t, KeepsBoundary (E t) := fun t q => ⟨_, hEb t q⟩
  have heq : ∀ t q, E t (toBall q) = E' t (toBall q) := fun t q => by rw [hEb, hEb']
  set G : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => glueFun (E p.1) (E' p.1) p.2 with hG
  have hGc : Continuous G := continuous_glueFun hE hE' hk heq
  have hGh : ∀ t, IsHomeomorph fun x => G (t, x) := by
    intro t
    set f := (hEh t).homeomorph
    set f' := (hEh' t).homeomorph
    have hkd : KeepsBoundary f.symm := fun q => by
      obtain ⟨q', hq'⟩ := (hHh t).surjective q
      exact ⟨q', by rw [Homeomorph.symm_apply_eq]; exact ((hEb t q').trans (congrArg toBall hq')).symm⟩
    have heqd : ∀ q, f.symm (toBall q) = f'.symm (toBall q) := fun q => by
      obtain ⟨q', hq'⟩ := (hHh t).surjective q
      rw [f.symm_apply_eq.2 ((hEb t q').trans (congrArg toBall hq')).symm,
        f'.symm_apply_eq.2 ((hEb' t q').trans (congrArg toBall hq')).symm]
    refine isHomeomorph_iff_continuous_bijective.2 ⟨hGc.comp (Continuous.prodMk_right t),
      bijective_iff_has_inverse.2 ⟨glueFun f.symm f'.symm, fun x => ?_, fun x => ?_⟩⟩
    · exact glueFun_glueFun (hk t) (heq t) hkd heqd f.symm_apply_apply f'.symm_apply_apply x
    · exact glueFun_glueFun hkd heqd (hk t) (heq t) f.apply_symm_apply f'.apply_symm_apply x
  refine ⟨(hGh 1).homeomorph _, Homeomorph.IsotopicB.symm (Homeomorph.isotopic_iff.2
    ⟨⟨G, hGc⟩, fun x => ?_, fun _ => rfl, hGh⟩), fun q => ?_, fun q => ?_⟩
  · rcases exists_upper_or_lower_eq x with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact (glueFun_upper q).trans (by rw [hE0]; rfl)
    · exact (glueFun_lower (hk 0) (heq 0) q).trans (by rw [hE0']; rfl)
  · exact (glueFun_upper q).trans (by rw [hE1])
  · exact (glueFun_lower (hk 1) (heq 1) q).trans (by rw [hE1'])

/-! ### Plats -/

/-- The plat of two homeomorphisms of the ball: the chords placed by `u` in the upper hemisphere
and those placed by `l` in the lower one. -/
def plat (u l : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  upper '' (u '' ballChords) ∪ lower '' (l '' ballChords)

variable {u l u' l' : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {U L U' L' A B : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-- If the boundary values of `u, l, u', l'` are `U, L, U', L'`, those of `a` and `b` are `A` and
`B`, and `U' A U⁻¹ = L' B L⁻¹` is isotopic to the identity, then a homeomorphism of the sphere
isotopic to the identity is `u' a u⁻¹` on the upper and `l' b l⁻¹` on the lower hemisphere. -/
theorem exists_isotopicB_refl_plat_apply (hu : ∀ q, u (toBall q) = toBall (U q))
    (hl : ∀ q, l (toBall q) = toBall (L q)) (hu' : ∀ q, u' (toBall q) = toBall (U' q))
    (hl' : ∀ q, l' (toBall q) = toBall (L' q))
    {a b : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (ha : ∀ q, a (toBall q) = toBall (A q)) (hb : ∀ q, b (toBall q) = toBall (B q))
    (hAB : ∀ q, U' (A (U.symm q)) = L' (B (L.symm q)))
    (hiso : (U.symm.trans (A.trans U')).IsotopicB (Homeomorph.refl _)) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      h.IsotopicB (Homeomorph.refl _) ∧ (∀ x, h (upper (u x)) = upper (u' (a x))) ∧
        ∀ x, h (lower (l x)) = lower (l' (b x)) := by
  have key : ∀ {v v' f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} {V V' F : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
        ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}, (∀ q, v (toBall q) = toBall (V q)) →
      (∀ q, v' (toBall q) = toBall (V' q)) → (∀ q, f (toBall q) = toBall (F q)) →
      ∀ q, (v.symm.trans (f.trans v')) (toBall q) = toBall (V' (F (V.symm q))) := by
    intro v v' f V V' F hv hv' hf q
    have h1 : v.symm (toBall q) = toBall (V.symm q) := by
      rw [Homeomorph.symm_apply_eq, hv, V.apply_symm_apply]
    simp only [Homeomorph.trans_apply, h1, hf, hv']
  obtain ⟨h, hh, hup, hlo⟩ := exists_isotopicB_refl_glue (u.symm.trans (a.trans u'))
    (l.symm.trans (b.trans l')) (A := U.symm.trans (A.trans U')) (key hu hu' ha)
    (fun q => by rw [key hl hl' hb q, ← hAB]; rfl) hiso
  exact ⟨h, hh, fun x => by simp [hup], fun x => by simp [hlo]⟩

/-- If the boundary values of `u, l, u', l'` are `U, L, U', L'`, the maps `A` and `B` extend over
the ball, `U' A U⁻¹ = L' B L⁻¹` and this map is isotopic to the identity, then the two plats differ
by a homeomorphism of the sphere isotopic to the identity. -/
theorem exists_isotopicB_refl_image_plat (hu : ∀ q, u (toBall q) = toBall (U q))
    (hl : ∀ q, l (toBall q) = toBall (L q)) (hu' : ∀ q, u' (toBall q) = toBall (U' q))
    (hl' : ∀ q, l' (toBall q) = toBall (L' q)) (hA : ExtendsOverBall A) (hB : ExtendsOverBall B)
    (hAB : ∀ q, U' (A (U.symm q)) = L' (B (L.symm q)))
    (hiso : (U.symm.trans (A.trans U')).IsotopicB (Homeomorph.refl _)) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      h.IsotopicB (Homeomorph.refl _) ∧ h '' plat u l = plat u' l' := by
  obtain ⟨a, ha, hac⟩ := hA
  obtain ⟨b, hb, hbc⟩ := hB
  obtain ⟨h, hh, hup, hlo⟩ := exists_isotopicB_refl_plat_apply hu hl hu' hl' ha hb hAB hiso
  refine ⟨h, hh, ?_⟩
  rw [plat, plat, image_union]
  refine congrArg₂ (· ∪ ·) ?_ ?_
  · conv_rhs => rw [← hac]
    simp only [image_image, hup]
  · conv_rhs => rw [← hbc]
    simp only [image_image, hlo]

/-! ### Exchanging the two balls -/

/-- The reflection of the ball in the plane of the chords. -/
def ballFlip :
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  have hmem : ∀ q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      vec (q.1 0) (q.1 1) (-q.1 2) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun q => by
    have h : ‖vec (q.1 0) (q.1 1) (-q.1 2)‖ = ‖q.1‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq q.1]
      simp
    rw [mem_closedBall_zero_iff, h]
    exact mem_closedBall_zero_iff.1 q.2
  have hinv : Function.Involutive fun q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (⟨_, hmem q⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun q => by
    refine Subtype.ext ?_
    simp only [vec_apply_zero, vec_apply_one, vec_apply_two, neg_neg]
    exact (eq_vec q.1).symm
  have h : ∀ i : Fin 3, Continuous fun q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 => q.1 i :=
    fun i => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val
  Continuous.homeoOfEquivCompactToT2 (f := hinv.toPerm _)
    ((continuous_vec (h 0) (h 1) (h 2).neg).subtype_mk hmem)

/-- The flip of the ball negates the last coordinate. -/
theorem coe_ballFlip (q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (ballFlip q).1 = vec (q.1 0) (q.1 1) (-q.1 2) := rfl

/-- The flip of the ball keeps the two chords. -/
theorem ballFlip_image_ballChords : ballFlip '' ballChords = ballChords := by
  have hinv : ∀ q, ballFlip (ballFlip q) = q := fun q => Subtype.ext (by
    simp only [coe_ballFlip, vec_apply_zero, vec_apply_one, vec_apply_two, neg_neg]
    exact (eq_vec q.1).symm)
  have hmem : ∀ q ∈ ballChords, ballFlip q ∈ ballChords := fun q hq => by
    simp only [ballChords, chords, mem_preimage, Set.mem_ofPred_eq, coe_ballFlip, vec_apply_zero,
      vec_apply_one, vec_apply_two, neg_eq_zero] at hq ⊢
    exact hq
  ext q
  exact ⟨fun ⟨p, hp, e⟩ => e ▸ hmem p hp, fun hq => ⟨_, hmem q hq, hinv q⟩⟩

/-- The boundary value of `ballFlip`. -/
def sphereFlip :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  have hmem : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      vec (q.1 0) (q.1 1) (-q.1 2) ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun q => by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_eq]
    simpa using sum_sq_sphere q
  have hinv : Function.Involutive fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (⟨_, hmem q⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun q => by
    refine Subtype.ext ?_
    simp only [vec_apply_zero, vec_apply_one, vec_apply_two, neg_neg]
    exact (eq_vec q.1).symm
  Continuous.homeoOfEquivCompactToT2 (f := hinv.toPerm _)
    ((continuous_vec (continuous_coord_sphere 0) (continuous_coord_sphere 1)
      (continuous_coord_sphere 2).neg).subtype_mk hmem)

/-- On the boundary the flip of the ball is that of the sphere. -/
theorem ballFlip_toBall (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ballFlip (toBall q) = toBall (sphereFlip q) := rfl

/-- The flip of the sphere is an involution. -/
theorem sphereFlip_sphereFlip (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereFlip (sphereFlip q) = q :=
  Subtype.ext (show vec (q.1 0) (q.1 1) (- -q.1 2) = q.1 by rw [neg_neg]; exact (eq_vec q.1).symm)

/-- The turn of the last two coordinates of the sphere through the angle `t`. -/
def lastTurn (t : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[x.1 0, x.1 1, Real.cos t * x.1 2 - Real.sin t * x.1 3,
    Real.sin t * x.1 2 + Real.cos t * x.1 3], mem_sphere_four (by
      linear_combination sum_sq_eq_one x +
        (x.1 2 ^ 2 + x.1 3 ^ 2) * Real.sin_sq_add_cos_sq t)⟩

/-- The turns in the last two coordinates form a continuous family. -/
theorem continuous_lastTurn : Continuous (uncurry lastTurn) := by
  have h : ∀ i : Fin 4,
      Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => p.2.1 i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp
      (continuous_subtype_val.comp continuous_snd)
  have hc : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Real.cos p.1 :=
    Real.continuous_cos.comp continuous_fst
  have hs : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Real.sin p.1 :=
    Real.continuous_sin.comp continuous_fst
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  exacts [h 0, h 1, (hc.mul (h 2)).sub (hs.mul (h 3)), (hs.mul (h 2)).add (hc.mul (h 3))]

/-- Points of the three-sphere with equal coordinates are equal. -/
theorem sphere_four_eq {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h0 : x.1 0 = y.1 0)
    (h1 : x.1 1 = y.1 1) (h2 : x.1 2 = y.1 2) (h3 : x.1 3 = y.1 3) : x = y :=
  Subtype.ext (by
    ext i
    fin_cases i
    exacts [h0, h1, h2, h3])

/-- Turns in the last two coordinates add up. -/
theorem lastTurn_lastTurn (s t : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    lastTurn s (lastTurn t x) = lastTurn (s + t) x := by
  refine sphere_four_eq ?_ ?_ ?_ ?_ <;>
    simp only [lastTurn, Matrix.cons_val, Real.cos_add, Real.sin_add] <;> ring

/-- The turn by zero is the identity. -/
theorem lastTurn_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : lastTurn 0 x = x := by
  refine sphere_four_eq ?_ ?_ ?_ ?_ <;> simp [lastTurn]

/-- Every turn is bijective. -/
theorem bijective_lastTurn (t : ℝ) : Bijective (lastTurn t) :=
  bijective_iff_has_inverse.2 ⟨lastTurn (-t),
    fun x => by rw [lastTurn_lastTurn, neg_add_cancel, lastTurn_zero],
    fun x => by rw [lastTurn_lastTurn, add_neg_cancel, lastTurn_zero]⟩

/-- The half turn takes one hemisphere to the other through the flip of the ball. -/
theorem lastTurn_pi_hemisphere {ε ε' : ℝ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1) (h : ε' = -ε)
    (q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    lastTurn Real.pi (hemisphere ε hε q) = hemisphere ε' hε' (ballFlip q) := by
  have hn : ‖(ballFlip q).1‖ ^ 2 = ‖q.1‖ ^ 2 := by
    rw [coe_ballFlip, norm_sq_eq, norm_sq_eq q.1]
    simp
  refine sphere_four_eq ?_ ?_ ?_ ?_ <;>
    simp only [lastTurn, hemisphere, hn, h, Real.cos_pi, Real.sin_pi, Matrix.cons_val] <;>
    simp [coe_ballFlip]

/-- A half turn exchanges the two balls: it carries the plat of `(u, l)` to the plat of
`(σ l σ, σ u σ)` for the reflection `σ` of the ball in the plane of the chords. -/
theorem exists_isotopicB_refl_image_plat_swap
    (u l : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      h.IsotopicB (Homeomorph.refl _) ∧
        h '' plat u l = plat (ballFlip.trans (l.trans ballFlip)) (ballFlip.trans (u.trans ballFlip)) ∧
        ∀ x, h x = lastTurn Real.pi x := by
  have hRh : ∀ t, IsHomeomorph (lastTurn t) := fun t => isHomeomorph_iff_continuous_bijective.2
    ⟨continuous_lastTurn.comp (Continuous.prodMk_right t), bijective_lastTurn t⟩
  refine ⟨(hRh Real.pi).homeomorph _, Homeomorph.IsotopicB.symm (Homeomorph.isotopic_iff.2
    ⟨⟨fun p : I × _ => lastTurn ((p.1 : ℝ) * Real.pi) p.2, continuous_lastTurn.comp
      (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk continuous_snd)⟩,
      fun x => ?_, fun x => ?_, fun t => hRh ((t : ℝ) * Real.pi)⟩), ?_, fun _ => rfl⟩
  · show lastTurn (((0 : I) : ℝ) * Real.pi) x = x
    rw [Set.Icc.coe_zero, zero_mul, lastTurn_zero]
  · show lastTurn (((1 : I) : ℝ) * Real.pi) x = lastTurn Real.pi x
    rw [Set.Icc.coe_one, one_mul]
  · have hu : ∀ q, lastTurn Real.pi (upper q) = lower (ballFlip q) :=
      lastTurn_pi_hemisphere (ε := 1) (ε' := -1) (one_pow 2) neg_one_sq rfl
    have hl : ∀ q, lastTurn Real.pi (lower q) = upper (ballFlip q) :=
      lastTurn_pi_hemisphere (ε := -1) (ε' := 1) neg_one_sq (one_pow 2) (neg_neg (1 : ℝ)).symm
    have hff : ∀ q, ballFlip (ballFlip q) = q := fun q => Subtype.ext (by
      simp only [coe_ballFlip, vec_apply_zero, vec_apply_one, vec_apply_two, neg_neg]
      exact (eq_vec q.1).symm)
    change lastTurn Real.pi '' plat u l = _
    rw [plat, plat, image_union, union_comm]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · conv_rhs => rw [← ballFlip_image_ballChords]
      simp only [image_image, hl, Homeomorph.trans_apply, hff]
    · conv_rhs => rw [← ballFlip_image_ballChords]
      simp only [image_image, hu, Homeomorph.trans_apply, hff]

/-- A homeomorphism of the sphere isotopic to the identity preserves orientation. -/
theorem isOrientationPreserving_of_isotopicB_refl
    {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hh : h.IsotopicB (Homeomorph.refl _)) {U V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hU : IsOpen U) {f : U → V} (hf : ∀ p : U, (f p).1 = h p) :
    Sphere.IsOrientationPreserving f := by
  obtain ⟨H, h0, h1, hH⟩ := Homeomorph.isotopic_iff.1 hh.symm
  exact Sphere.isOrientationPreserving_of_isotopy hU (h := fun p => H (p.2, p.1))
    (H.continuous.comp continuous_swap) (fun t => (hH t).injective) h0
    fun p => (hf p).trans (h1 _).symm

end Knot.TwoBridgeCover
