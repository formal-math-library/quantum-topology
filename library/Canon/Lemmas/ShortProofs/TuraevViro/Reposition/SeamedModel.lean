/-
Planar models of two bordisms glued with a cylinder at the seam.
-/
import Canon.Lemmas.Bordism.AxialModel
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.Oriented.TwoClassUnitRight
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Halves

/-!
# Planar models of seamed gluings

Two bordisms glued with a cylinder at the seam are identified with their gluing by squeezing the
first along its outgoing collar.  An axial model of the gluing read through this is an axial model
of the seamed gluing, and a disc with holes on the axis.  Only the ends of the outer pieces lie on
its circles.  An isomorphism between two such models which commutes with complex conjugation keeps
the closed lower half.

## Main definitions

* `seamedDiffeo f g`: the squeeze.

## Main results

* `isAxialModel_comp`, `isHoledDisc_of_isAxialModel`: the models.
* `mem_rimPoints_iff_of_isAxialModel`: the circles are the two ends.
* `lower_of_reflected`: the lower halves are kept.
-/

open Set Function Manifold BordismB PlanarDomain
open Unoriented.BordismB (stdShift stdReparam)
open scoped ComplexConjugate

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Seam

variable {n : ℕ} {L M N : ClosedOrientedManifold n}

/-- Two bordisms glued with a cylinder at the seam, read as their gluing by the squeeze of the
first along its outgoing collar. -/
def seamedDiffeo (f : BordismB L M) (g : BordismB M N) :
    CollarDiffeo (glue (glue f (cylinder M)) g) (glue f g) :=
  glueDiffeo (rightUnitDiffeo f 1 one_pos) (CollarDiffeo.refl g)

variable (f : BordismB L M) (g : BordismB M N)

/-- The second piece is unmoved. -/
theorem seamedDiffeo_glueR (w : g.carrier) :
    seamedDiffeo f g (glueR (glue f (cylinder M)) g w) = glueR f g w :=
  (glueDiffeo_glueR _ _ w).trans (congrArg _ (CollarDiffeo.refl_apply w))

/-- The first piece is unmoved off its outgoing collar, whose lines stay. -/
theorem seamedDiffeo_glueL (w : f.carrier) :
    seamedDiffeo f g (glueL (glue f (cylinder M)) g (glueL f (cylinder M) w)) = glueL f g w ∨
      ∃ s s' y, w = f.outCollar (s, y) ∧
        seamedDiffeo f g (glueL (glue f (cylinder M)) g (glueL f (cylinder M) w)) =
          glueL f g (f.outCollar (s', y)) := by
  have e : seamedDiffeo f g (glueL (glue f (cylinder M)) g (glueL f (cylinder M) w)) =
      glueL f g (collarTwist (shrunkCollar f.outCollar 1) stdShift w) :=
    (glueDiffeo_glueL _ _ _).trans (congrArg _ (rightUnitDiffeo_glueL f one_pos w))
  by_cases hw : w ∈ range (shrunkCollar f.outCollar 1)
  · obtain ⟨⟨t, y⟩, rfl⟩ := hw
    rw [collarTwist_apply (injective_shrunkCollar f.injective_outCollar one_pos)] at e
    exact Or.inr ⟨_, _, y, rfl, e⟩
  · rw [collarTwist_of_notMem_range hw] at e
    exact Or.inl e

/-- The cylinder at the seam goes into the lines of the outgoing collar of the first piece. -/
theorem seamedDiffeo_seam (c : (cylinder M).carrier) :
    ∃ s, seamedDiffeo f g (glueL (glue f (cylinder M)) g (glueR f (cylinder M) c)) =
      glueL f g (f.outCollar (s, (cylinderDiffeomorph M c).2)) :=
  ⟨_, (glueDiffeo_glueL _ _ _).trans (congrArg _ (rightUnitDiffeo_glueR f one_pos c))⟩

/-- Of the first piece only the incoming end lies on the incoming end of the whole. -/
theorem glueL_glueL_eq_end {w : f.carrier}
    (h : (∃ y, glueL (glue f (cylinder M)) g (glueL f (cylinder M) w) =
        (glue (glue f (cylinder M)) g).inCollar (halfLineMk 0, y)) ∨
      ∃ z, glueL (glue f (cylinder M)) g (glueL f (cylinder M) w) =
        (glue (glue f (cylinder M)) g).outCollar (halfLineMk 0, z)) :
    ∃ y, w = f.inCollar (halfLineMk 0, y) := by
  rcases h with ⟨y, hy⟩ | ⟨z, hz⟩
  · exact ⟨y, (isGluing_glueL_glueR f _).injective_left
      ((isGluing_glueL_glueR _ g).injective_left hy)⟩
  · obtain ⟨_, -, h₂⟩ := ((isGluing_glueL_glueR _ g).eq_iff _ _).1 hz
    exact absurd h₂.symm (g.inCollar_ne_outCollar _ _)

/-- The cylinder at the seam misses both ends. -/
theorem glueL_glueR_ne_end (c : (cylinder M).carrier) :
    (∀ y, glueL (glue f (cylinder M)) g (glueR f (cylinder M) c) ≠
        (glue (glue f (cylinder M)) g).inCollar (halfLineMk 0, y)) ∧
      ∀ z, glueL (glue f (cylinder M)) g (glueR f (cylinder M) c) ≠
        (glue (glue f (cylinder M)) g).outCollar (halfLineMk 0, z) := by
  refine ⟨fun y hy => ?_, fun z hz => ?_⟩
  · obtain ⟨_, h₁, -⟩ := ((isGluing_glueL_glueR f _).eq_iff _ _).1
      ((isGluing_glueL_glueR _ g).injective_left hy).symm
    exact f.inCollar_ne_outCollar _ _ h₁
  · obtain ⟨_, -, h₂⟩ := ((isGluing_glueL_glueR _ g).eq_iff _ _).1 hz
    exact g.inCollar_ne_outCollar _ _ h₂.symm

/-- Of the second piece only the outgoing end lies on the outgoing end of the whole. -/
theorem glueR_eq_end {w : g.carrier}
    (h : (∃ y, glueR (glue f (cylinder M)) g w =
        (glue (glue f (cylinder M)) g).inCollar (halfLineMk 0, y)) ∨
      ∃ z, glueR (glue f (cylinder M)) g w =
        (glue (glue f (cylinder M)) g).outCollar (halfLineMk 0, z)) :
    ∃ z, w = g.outCollar (halfLineMk 0, z) := by
  rcases h with ⟨y, hy⟩ | ⟨z, hz⟩
  · obtain ⟨_, h₁, -⟩ := ((isGluing_glueL_glueR _ g).eq_iff _ _).1 hy.symm
    obtain ⟨_, h₂, -⟩ := ((isGluing_glueL_glueR f _).eq_iff _ _).1 h₁
    exact absurd h₂ (f.inCollar_ne_outCollar _ _)
  · exact ⟨z, (isGluing_glueL_glueR _ g).injective_right hz⟩

end Seam

section Model

variable {M : ClosedOrientedManifold 1} {S T : BordismB M circle} {κ : S.carrier → ℂ}
  {κ' : T.carrier → ℂ} {cen cen' : M.carrier → ℂ} {dir dir' : M.carrier → Circle} {r r' : ℝ}
  {k : ℕ} {c c' : Fin k → ℝ} {idx idx' : M.carrier → Fin k}

/-- An axial model read through an isomorphism of bordisms is an axial model. -/
theorem isAxialModel_comp (h : IsAxialModel T κ' cen' dir' r') (q : CollarDiffeo S T) :
    IsAxialModel S (κ' ∘ q) cen' dir' r' where
  isPlanarEmbedding := h.isPlanarEmbedding.comp_diffeomorph q.toDiffeomorph q.preserves
  range_eq := (q.toDiffeomorph.surjective.range_comp κ').trans h.range_eq
  inside := h.inside
  conj_cen := h.conj_cen
  inCollar_eq := by
    obtain ⟨ε, hε, he⟩ := h.inCollar_eq
    obtain ⟨δ, hδ, hd⟩ := q.inCollar
    exact ⟨min ε δ, lt_min hε hδ, fun s y hs =>
      (congrArg κ' (hd (s, y) (hs.trans_le (min_le_right _ _)))).trans
        (he s y (hs.trans_le (min_le_left _ _)))⟩
  outCollar_eq := by
    obtain ⟨ε, hε, he⟩ := h.outCollar_eq
    obtain ⟨δ, hδ, hd⟩ := q.outCollar
    exact ⟨min ε δ, lt_min hε hδ, fun s w hs =>
      (congrArg κ' (hd (s, w) (hs.trans_le (min_le_right _ _)))).trans
        (he s w (hs.trans_le (min_le_left _ _)))⟩

/-- The outgoing end of an axial model is the unit circle. -/
theorem outCollar_zero_of_isAxialModel (h : IsAxialModel S κ cen dir r) (w : Circle) :
    κ (S.outCollar (halfLineMk 0, w)) = w := by
  obtain ⟨ε, hε, he⟩ := h.outCollar_eq
  have h0 : halfLineCoord (halfLineMk 0) = 0 := by simp
  rw [he _ w (show halfLineCoord (halfLineMk 0) < ε by rwa [h0]), h0, neg_zero,
    polar_zero_one_zero]

/-- An axial model is a disc with holes on the axis. -/
theorem isHoledDisc_of_isAxialModel (h : IsAxialModel S κ cen dir r)
    (hcen : ∀ y, cen y = c (idx y)) (hidx : Surjective idx) (hr : 0 < r)
    (hapart : ∀ i j, i ≠ j → r + r ≤ |c i - c j|) :
    IsHoledDisc κ c fun _ => r where
  continuous := h.isPlanarEmbedding.2.1.continuous
  injective := h.isPlanarEmbedding.1
  inside i := by
    obtain ⟨y, rfl⟩ := hidx i
    have hy := h.inside y
    rw [hcen, Complex.norm_real, Real.norm_eq_abs] at hy
    exact ⟨hr, hy⟩
  apart := hapart
  range_eq := by
    rw [h.range_eq]
    ext z
    simp only [mem_sdiff, mem_closedBall_zero_iff, mem_iUnion, Metric.mem_ball,
      dist_eq_norm, not_exists, not_lt, hcen, mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun hz i => ?_, fun hz y => hz (idx y)⟩
    obtain ⟨y, rfl⟩ := hidx i
    exact hz y

/-- The circles of an axial model are the two ends. -/
theorem mem_rimPoints_iff_of_isAxialModel (h : IsAxialModel S κ cen dir r)
    (hcen : ∀ y, cen y = c (idx y)) (hr : 0 < r)
    (hdir : ∀ i (z : Circle), ∃ y, idx y = i ∧ dir y = z) (x : S.carrier) :
    x ∈ rimPoints κ c (fun _ => r) ↔
      (∃ y, x = S.inCollar (halfLineMk 0, y)) ∨ ∃ w, x = S.outCollar (halfLineMk 0, w) := by
  constructor
  · intro hx
    have hm : κ x ∈ range κ := mem_range_self x
    rw [h.range_eq] at hm
    rcases (mem_closedBall_zero_iff.1 hm.1).eq_or_lt with h1 | h1
    · let w : Circle := ⟨κ x, mem_sphere_zero_iff_norm.2 h1⟩
      exact Or.inr ⟨w, h.isPlanarEmbedding.1 (outCollar_zero_of_isAxialModel h w).symm⟩
    obtain ⟨i, hi⟩ : ∃ i, ‖κ x - c i‖ ≤ r := by
      by_contra! hall
      exact hx ⟨h1, hall⟩
    obtain ⟨y, rfl, -⟩ := hdir i 1
    have he : ‖κ x - c (idx y)‖ = r :=
      le_antisymm hi (hcen y ▸ h.le_norm_sub x y)
    have hu : ‖(r : ℂ)⁻¹ * (κ x - c (idx y))‖ = 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, he,
        inv_mul_cancel₀ hr.ne']
    obtain ⟨y', hy', hdy⟩ := hdir (idx y) ⟨_, mem_sphere_zero_iff_norm.2 hu⟩
    refine Or.inl ⟨y', h.isPlanarEmbedding.1 ?_⟩
    rw [h.inCollar_zero, hcen, hy', hdy]
    change κ x = _ + (r : ℂ) * ((r : ℂ)⁻¹ * (κ x - c (idx y)))
    rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel]
  · rintro (⟨y, rfl⟩ | ⟨w, rfl⟩) hx
    · have := hx.2 (idx y)
      rw [h.inCollar_zero, hcen, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.le] at this
      exact lt_irrefl _ this
    · exact absurd hx.1 (le_of_eq ((congrArg norm (outCollar_zero_of_isAxialModel h w)).trans
        (Circle.norm_coe _)).symm).not_gt

/-- An isomorphism between axial models which commutes with complex conjugation keeps the inner
points of the closed lower half, if a point of the incoming end is below the axis in both. -/
theorem lower_of_reflected (h : IsAxialModel S κ cen dir r) (h' : IsAxialModel T κ' cen' dir' r')
    (hcen : ∀ y, cen y = c (idx y)) (hcen' : ∀ y, cen' y = c' (idx' y))
    (hidx : Surjective idx) (hr : 0 < r) (hr' : 0 < r')
    (hapart : ∀ i j, i ≠ j → r + r ≤ |c i - c j|)
    (hdir : ∀ i (z : Circle), ∃ y, idx y = i ∧ dir y = z)
    (hdir' : ∀ i (z : Circle), ∃ y, idx' y = i ∧ dir' y = z)
    {y : M.carrier} (hy : ((dir y : ℂ)).im < 0) (hy' : ((dir' y : ℂ)).im < 0)
    (q : CollarDiffeo S T) {F : ℂ → ℂ} (hF : ∀ z, F (conj z) = conj (F z))
    (hq : ∀ x, κ' (q x) = F (κ x)) {x : S.carrier}
    (hx : x ∉ rimPoints κ c fun _ => r) (him : (κ x).im ≤ 0) :
    q x ∉ rimPoints κ' c' (fun _ => r') ∧ (κ' (q x)).im ≤ 0 := by
  obtain ⟨τ, hτ⟩ := h.exists_reflection
  obtain ⟨τ', hτ'⟩ := h'.exists_reflection
  have hcomm : ∀ z, q (τ z) = τ' (q z) := fun z =>
    h'.isPlanarEmbedding.1 (by rw [hτ', hq, hq, hτ, hF])
  obtain ⟨ε, hε, he⟩ := h.inCollar_eq
  obtain ⟨ε', hε', he'⟩ := h'.inCollar_eq
  obtain ⟨δ, hδ, hd⟩ := q.inCollar
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min (lt_min hε hε') hδ)
  let t := halfLineMk b
  have ht : halfLineCoord t = b := halfLineCoord_mk_of_nonneg hb.le
  have hlt : t.1 0 < min (min ε ε') δ := lt_of_eq_of_lt ht hb'
  let p := S.inCollar (t, y)
  have hpim : (κ p).im < 0 := by
    rw [he t y (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
    simp only [polar, hcen, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
    exact mul_neg_of_pos_of_neg (mul_pos hr (kappa_pos _)) hy
  have hpim' : (κ' (q p)).im < 0 := by
    rw [hd (t, y) (hlt.trans_le (min_le_right _ _)),
      he' t y (hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
    simp only [polar, hcen', Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
    exact mul_neg_of_pos_of_neg (mul_pos hr' (kappa_pos _)) hy'
  have hp : p ∉ rimPoints κ c fun _ => r := fun hp => by
    rcases (mem_rimPoints_iff_of_isAxialModel h hcen hr hdir _).1 hp with ⟨z, hz⟩ | ⟨z, hz⟩
    · have := congrArg (fun a => halfLineCoord a.1) (S.injective_inCollar hz)
      simp only [ht, halfLineCoord_mk_of_nonneg le_rfl] at this
      exact hb.ne' this
    · exact S.inCollar_ne_outCollar _ _ hz
  refine ⟨fun hqx => hx ?_, (isHoledDisc_of_isAxialModel h hcen hidx hr hapart).im_map_nonpos
    h'.isPlanarEmbedding.2.1.continuous h'.isPlanarEmbedding.1 q.toDiffeomorph.continuous
    q.toDiffeomorph.injective hτ hτ' hcomm hp hpim hpim' hx him⟩
  refine (mem_rimPoints_iff_of_isAxialModel h hcen hr hdir x).2 ?_
  rcases (mem_rimPoints_iff_of_isAxialModel h' hcen' hr' hdir' _).1 hqx with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact Or.inl ⟨z, q.toDiffeomorph.injective (hz.trans (hd (halfLineMk 0, z)
      (show halfLineCoord (halfLineMk 0) < δ by simpa using hδ)).symm)⟩
  · obtain ⟨η, hη, he⟩ := q.outCollar
    exact Or.inr ⟨z, q.toDiffeomorph.injective (hz.trans (he (halfLineMk 0, z)
      (show halfLineCoord (halfLineMk 0) < η by simpa using hη)).symm)⟩

end Model

end ShortProofs.TuraevViroExtended

end
