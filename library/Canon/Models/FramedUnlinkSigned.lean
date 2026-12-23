import Canon.Models.FramedUnlink

/-!
# Mirror images of bands and unlinks with framings of both signs

The mirror image of a band in the horizontal plane has the opposite self-linking number. The
mirror image of the round unknot of framing `1` has framing `-1`, and together with the round
unknot of framing `1` at another height it forms an unlink with linking matrix `diag(1, -1)`.

## Main results

* `FramedUnlink.isSelfLinkingNumber_flipBand`: mirroring negates the self-linking number.
* `FramedUnlink.isFramingNumber_negativeUnknot`: the mirrored round unknot has framing `-1`.
* `FramedUnlink.isLinkingMatrix_mixedPair`: the linking matrix of the mixed pair.
-/

open Set Function
open scoped unitInterval ContDiff

noncomputable section

namespace FramedUnlink

/-- The reflection `(x, y, z) ↦ (x, y, -z)`. -/
def flip : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
    (2 : ℝ) • (EuclideanSpace.proj 2).smulRight (!₂[0, 0, 1] : (EuclideanSpace ℝ (Fin 3)))

/-- The first coordinate is kept by the reflection. -/
@[simp] theorem flip_zero (x : EuclideanSpace ℝ (Fin 3)) : flip x 0 = x 0 := by simp [flip]

/-- The second coordinate is kept by the reflection. -/
@[simp] theorem flip_one (x : EuclideanSpace ℝ (Fin 3)) : flip x 1 = x 1 := by simp [flip]

/-- The height is negated by the reflection. -/
@[simp] theorem flip_two (x : EuclideanSpace ℝ (Fin 3)) : flip x 2 = -x 2 := by simp [flip]; ring

/-- The reflection is an involution. -/
theorem flip_flip (x : EuclideanSpace ℝ (Fin 3)) : flip (flip x) = x := by
  ext i; fin_cases i <;> simp

/-- The reflection is injective. -/
theorem flip_injective : Injective flip :=
  Function.LeftInverse.injective flip_flip

/-- The mirror image of a band. -/
def flipBand (b : KnottedBand) : KnottedBand where
  toFun p := flip (b.toFun p)
  contDiff' := flip.contDiff.comp b.contDiff'
  injOn' p hp q hq h := b.injOn' hp hq (flip_injective h)
  linearIndependent' t u hu := by
    have hd : Differentiable ℝ fun p : ℝ × ℝ => b.toFun (Circle.exp p.1, p.2) :=
      b.contDiff'.differentiable (by simp)
    have h1 : DifferentiableAt ℝ (fun t => b.toFun (Circle.exp t, u)) t :=
      hd.comp (differentiable_id.prodMk (differentiable_const u)) t
    have h2 : DifferentiableAt ℝ (fun u => b.toFun (Circle.exp t, u)) u :=
      hd.comp ((differentiable_const t).prodMk differentiable_id) u
    have e1 : deriv (fun t => flip (b.toFun (Circle.exp t, u))) t =
        flip (deriv (fun t => b.toFun (Circle.exp t, u)) t) :=
      (flip.hasFDerivAt.comp_hasDerivAt t h1.hasDerivAt).deriv
    have e2 : deriv (fun u => flip (b.toFun (Circle.exp t, u))) u =
        flip (deriv (fun u => b.toFun (Circle.exp t, u)) u) :=
      (flip.hasFDerivAt.comp_hasDerivAt u h2.hasDerivAt).deriv
    rw [e1, e2]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    refine LinearIndependent.pair_iff.1 (b.linearIndependent' t u hu) x y (flip_injective ?_)
    rw [map_add, map_smul, map_smul, map_zero]
    exact hxy

/-- The mirror image of a spanning disk spans the mirror image of the core. -/
def flipDisk (b : KnottedBand) (D : b.core.SpanningDisk) : (flipBand b).core.SpanningDisk where
  toFun w := flip (D.toFun w)
  contDiff' := flip.contDiff.comp D.contDiff'
  injective_fderiv' w hw := by
    have e : fderiv ℝ (fun w => flip (D.toFun w)) w = flip.comp (fderiv ℝ D.toFun w) :=
      (flip.hasFDerivAt.comp w ((D.contDiff'.differentiable (by simp)) w).hasFDerivAt).fderiv
    rw [e]
    exact flip_injective.comp (D.injective_fderiv' w hw)
  boundary' z := congrArg flip (D.boundary' z)

/-- The velocity of a knot has period `2π`. -/
theorem velocity_add_int (K : ParametrizedKnot) (t : ℝ) (m : ℤ) :
    K.velocity (t + m * (2 * Real.pi)) = K.velocity t := by
  have h : (fun s => K (Circle.exp (s + m * (2 * Real.pi)))) = fun s => K (Circle.exp s) := by
    funext s
    rw [Circle.exp_eq_exp.2 ⟨m, rfl⟩]
  rw [ParametrizedKnot.velocity, ← deriv_comp_add_const (fun s => K (Circle.exp s))]
  rw [h, ParametrizedKnot.velocity]

/-- The frame determinants at two parameters of one intersection point agree. -/
theorem frameDet_eq_of_meet {A : ParametrizedKnot} (D : A.SpanningDisk) (B : ParametrizedKnot)
    {w : ℂ} {t t' : ℝ} (h : D.toFun w = B (Circle.exp t)) (h' : D.toFun w = B (Circle.exp t')) :
    D.frameDet B w t = D.frameDet B w t' := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 (B.injective' (h.symm.trans h'))
  rw [ParametrizedKnot.SpanningDisk.frameDet, ParametrizedKnot.SpanningDisk.frameDet,
    velocity_add_int]

/-- Mirroring a band negates its self-linking number. -/
theorem isSelfLinkingNumber_flipBand {b : KnottedBand} {n : ℤ} (h : b.IsSelfLinkingNumber n) :
    (flipBand b).IsSelfLinkingNumber (-n) := by
  obtain ⟨hdisj, D, hT, hn⟩ := h
  set B := b.pushoff
  set B' := (flipBand b).pushoff
  set E := flipDisk b D
  have happ : ∀ z, B' z = flip (B z) := fun _ => rfl
  have hint : E.intersections B' = D.intersections B := Set.ext fun w => and_congr_right fun _ =>
    exists_congr fun z => flip_injective.eq_iff
  have hmeet : ∀ w t, E.toFun w = B' (Circle.exp t) ↔ D.toFun w = B (Circle.exp t) :=
    fun w t => flip_injective.eq_iff
  have hv : ∀ t, B'.velocity t = flip (B.velocity t) := fun t =>
    (flip.hasFDerivAt.comp_hasDerivAt t
      ((B.contDiff'.differentiable (by simp)) t).hasDerivAt).deriv
  have hdet : ∀ w t, E.frameDet B' w t = -D.frameDet B w t := fun w t => by
    have hw : fderiv ℝ E.toFun w = flip.comp (fderiv ℝ D.toFun w) :=
      (flip.hasFDerivAt.comp w ((D.contDiff'.differentiable (by simp)) w).hasFDerivAt).fderiv
    simp only [ParametrizedKnot.SpanningDisk.frameDet, hv, hw, ContinuousLinearMap.comp_apply,
      Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, flip_zero, flip_one, flip_two]
    ring
  refine ⟨Set.disjoint_left.2 ?_, E, ⟨hint ▸ hT.1, fun w hw t ht => ?_⟩, ?_⟩
  · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    exact disjoint_left.1 hdisj ⟨z, rfl⟩ ⟨z', flip_injective hz'⟩
  · rw [hdet, neg_ne_zero]
    exact hT.2 w (hint ▸ hw) t ((hmeet w t).1 ht)
  · simp only [ParametrizedKnot.SpanningDisk.intersectionNumber] at hn ⊢
    rw [← hn, hint, ← finsum_mem_neg_distrib _ hT.1]
    refine finsum_mem_congr rfl fun w hw => ?_
    obtain ⟨z, hz⟩ := hw.2
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    have hne := hT.2 w hw t hz.symm
    have hun : ∀ s, D.toFun w = B (Circle.exp s) → D.frameDet B w s = D.frameDet B w t :=
      fun s hs => frameDet_eq_of_meet D B hs hz.symm
    have p1 : (∃ s, E.toFun w = B' (Circle.exp s) ∧ 0 < E.frameDet B' w s) ↔
        D.frameDet B w t < 0 :=
      ⟨fun ⟨s, hs, hp⟩ => by linarith [hun s ((hmeet w s).1 hs), hdet w s],
        fun hp => ⟨t, (hmeet w t).2 hz.symm, by linarith [hdet w t]⟩⟩
    have p2 : (∃ s, E.toFun w = B' (Circle.exp s) ∧ E.frameDet B' w s < 0) ↔
        0 < D.frameDet B w t :=
      ⟨fun ⟨s, hs, hp⟩ => by linarith [hun s ((hmeet w s).1 hs), hdet w s],
        fun hp => ⟨t, (hmeet w t).2 hz.symm, by linarith [hdet w t]⟩⟩
    have q1 : (∃ s, D.toFun w = B (Circle.exp s) ∧ 0 < D.frameDet B w s) ↔
        0 < D.frameDet B w t :=
      ⟨fun ⟨s, hs, hp⟩ => hun s hs ▸ hp, fun hp => ⟨t, hz.symm, hp⟩⟩
    have q2 : (∃ s, D.toFun w = B (Circle.exp s) ∧ D.frameDet B w s < 0) ↔
        D.frameDet B w t < 0 :=
      ⟨fun ⟨s, hs, hp⟩ => hun s hs ▸ hp, fun hp => ⟨t, hz.symm, hp⟩⟩
    rw [ParametrizedKnot.SpanningDisk.localSign, ParametrizedKnot.SpanningDisk.localSign]
    classical
    refine (if_congr p1 rfl (if_congr p2 rfl rfl)).trans ?_
    simp only [q1, q2]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [if_pos hlt, if_neg (not_lt.2 hlt.le), if_pos hlt]
      norm_num
    · rw [if_neg (not_lt.2 hgt.le), if_pos hgt, if_pos hgt]

/-- A band whose coordinates are those of the ribbon of a component gives its framing number. -/
theorem isFramingNumber_of_band {L : FramedLink (ℝ × ℝ × ℝ)} {k : L.ι} {n : ℤ} (b : KnottedBand)
    (h : b.IsSelfLinkingNumber n) (hb : ∀ (z : Circle) (s : I),
      (b.toFun (z, s) 0, b.toFun (z, s) 1, b.toFun (z, s) 2) = L.ribbonMap (k, z, s)) :
    L.IsFramingNumber k n := by
  refine ⟨b, h, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨z, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨(z, ⟨s, hs⟩), (hb z ⟨s, hs⟩).symm⟩
  · rintro ⟨⟨z, s⟩, rfl⟩
    exact ⟨(z, (s : ℝ)), ⟨mem_univ _, s.2⟩, hb z s⟩

/-- The reflection `(x, y, z) ↦ (x, y, -z)` in product coordinates, for the upper component
only. -/
def reflectIf (k : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if k then (p.1, p.2.1, -p.2.2) else p

/-- The unlink of a round unknot of framing `1` at the height `1/2` and of its mirror image at the
height `5/2`. -/
def mixedPair : FramedLink (ℝ × ℝ × ℝ) where
  ι := Bool
  toFun k := ⟨fun x => reflectIf k (FramedLink.positiveUnknot.toFun () x) + (0, 0, height k), by
    cases k <;> simp only [reflectIf, Bool.false_eq_true, if_false, if_true] <;> fun_prop⟩
  injective := by
    rintro ⟨k, x⟩ ⟨k', x'⟩ h
    have hz := congrArg (fun p => p.2.2) h
    simp only [ContinuousMap.coe_mk, Prod.snd_add, height] at hz
    have h1 := abs_lt.1 (abs_height_positiveUnknot_lt x)
    have h2 := abs_lt.1 (abs_height_positiveUnknot_lt x')
    obtain rfl : k = k' := by
      cases k <;> cases k' <;> first
        | rfl
        | (exfalso
           simp only [reflectIf, Bool.false_eq_true, if_false, if_true] at hz
           linarith)
    have hinj : FramedLink.positiveUnknot.toFun () x = FramedLink.positiveUnknot.toFun () x' := by
      have e := add_right_cancel h
      cases k <;> simpa [reflectIf, Prod.ext_iff] using e
    exact Prod.ext rfl (Prod.mk.inj (@FramedLink.positiveUnknot.injective ((), x) ((), x') hinj)).2

/-- The band of a component of `mixedPair`. -/
def mixedBand (k : Bool) : KnottedBand :=
  if k then shiftBand (flipBand SlabUnknotModel.slabBand) !₂[0, 0, 3]
  else shiftBand SlabUnknotModel.slabBand (lift false)

/-- The band of a component is its ribbon. -/
theorem mixedBand_eq_ribbonMap (k : Bool) (z : Circle) (s : I) :
    ((mixedBand k).toFun (z, s) 0, (mixedBand k).toFun (z, s) 1, (mixedBand k).toFun (z, s) 2) =
      mixedPair.ribbonMap (k, z, s) := by
  have h := SlabUnknotModel.bandMap_eq_toFun z s
  simp only [Prod.ext_iff, SlabUnknotModel.liftedUnknot, ContinuousMap.coe_mk, Prod.fst_add,
    Prod.snd_add] at h
  obtain ⟨h0, h1, h2⟩ := h
  cases k <;> simp [Prod.ext_iff, FramedLink.ribbonMap, mixedPair, mixedBand, reflectIf, shiftBand,
    flipBand, lift, height, SlabUnknotModel.slabBand, h0, h1, h2]
  all_goals ring

/-- The components of `mixedPair` have the framings `1` and `-1`. -/
theorem isFramingNumber_mixedPair (k : mixedPair.ι) :
    mixedPair.IsFramingNumber k (cond (α := ℤ) k (-1) 1) := by
  refine isFramingNumber_of_band (mixedBand k) ?_ (mixedBand_eq_ribbonMap k)
  cases k
  · exact isSelfLinkingNumber_shiftBand _ SlabUnknotModel.isSelfLinkingNumber_slabBand
  · exact isSelfLinkingNumber_shiftBand _
      (isSelfLinkingNumber_flipBand SlabUnknotModel.isSelfLinkingNumber_slabBand)

/-- The cores of `mixedPair` are those of `splitPair`. -/
theorem coreKnot_coords_mixed (k : Bool) (z : Circle) :
    (coreKnot k z 0, coreKnot k z 1, coreKnot k z 2) =
      mixedPair.ribbonMap (k, z, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  rw [coreKnot_coords]
  cases k <;> simp [FramedLink.ribbonMap, splitPair, mixedPair, reflectIf, Prod.ext_iff,
    FramedLink.positiveUnknot, FramedLink.band]
  all_goals ring

/-- The constant homotopy of a core of `mixedPair` stays in its ribbon. -/
theorem coreKnot_homotopy_mixed (k : Bool) : ∃ H : C(I × Circle, ℝ × ℝ × ℝ),
    (∀ θ : Circle, H (0, θ) = (coreKnot k θ 0, coreKnot k θ 1, coreKnot k θ 2)) ∧
      (∀ θ : Circle, H (1, θ) = mixedPair.toFun k (θ, ⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 2, by norm_num, by norm_num⟩)) ∧
      range H ⊆ range fun p : Circle × I => mixedPair.ribbonMap (k, p) := by
  have hb : FramedLink.band ⟨1 / 2, by norm_num, by norm_num⟩ =
      ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext (by norm_num [FramedLink.band])
  refine ⟨⟨fun p => mixedPair.toFun k (p.2, ⟨1 / 2, by norm_num, by norm_num⟩,
    ⟨1 / 2, by norm_num, by norm_num⟩), by fun_prop⟩, fun θ => ?_, fun _ => rfl, ?_⟩
  · rw [coreKnot_coords_mixed, FramedLink.ribbonMap, hb]; rfl
  · rintro _ ⟨⟨t, θ⟩, rfl⟩
    exact ⟨(θ, ⟨1 / 2, by norm_num, by norm_num⟩), by simp only [FramedLink.ribbonMap, hb]; rfl⟩

open scoped Classical in
/-- The matrix `diag(1, -1)` is a linking matrix of the mixed pair. -/
theorem isLinkingMatrix_mixedPair :
    mixedPair.IsLinkingMatrix (Matrix.diagonal fun k : mixedPair.ι => cond (α := ℤ) k (-1) 1) := by
  refine ⟨fun k => by rw [Matrix.diagonal_apply_eq]; exact isFramingNumber_mixedPair k,
    fun j k hjk => ?_⟩
  have hsub : ∀ b : Bool, range (fun θ : Circle =>
      (coreKnot b θ 0, coreKnot b θ 1, coreKnot b θ 2)) ⊆
      range fun p : Circle × I => mixedPair.ribbonMap (b, p) := fun b => by
    rintro _ ⟨θ, rfl⟩
    exact ⟨(θ, ⟨1 / 2, by norm_num, by norm_num⟩), (coreKnot_coords_mixed b θ).symm⟩
  refine ⟨coreKnot j, coreKnot k, ?_, hsub j, coreKnot_homotopy_mixed j, hsub k,
    coreKnot_homotopy_mixed k⟩
  rw [Matrix.diagonal_apply_ne _ hjk]
  exact isLinkingNumber_coreKnot hjk

/-- The round unknot of framing `-1`: the upper component of `mixedPair`. -/
def negativeUnknot : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun _ := mixedPair.toFun true
  injective p q h := by
    obtain ⟨⟨⟩, x⟩ := p
    obtain ⟨⟨⟩, y⟩ := q
    exact Prod.ext rfl (Prod.mk.inj (@mixedPair.injective (true, x) (true, y) h)).2

/-- The mirrored round unknot has framing number `-1`. -/
theorem isFramingNumber_negativeUnknot (k : negativeUnknot.ι) :
    negativeUnknot.IsFramingNumber k (-1) :=
  isFramingNumber_of_band (L := negativeUnknot) (k := k) (mixedBand true)
    (isSelfLinkingNumber_shiftBand _
      (isSelfLinkingNumber_flipBand SlabUnknotModel.isSelfLinkingNumber_slabBand))
    fun z s => mixedBand_eq_ribbonMap true z s

end FramedUnlink
