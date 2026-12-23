import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.PathClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LayeredSetting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideHeight
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.VertexMap

/-!
# The turned-over setting

A collar read downwards makes the upper side of a setting the lower one. A word becomes its
reverse with every band turned over and every sign kept; its twists compose to the inverse
diffeomorphism and its layered link is isotopic to the old one. So what is known at the lower end
of words holds at the upper end.

## Main definitions

* `SignedBand.flip`: a band with its width reversed;
* `LayerCollar.turnOver`: the collar read downwards;
* `TwistWord.turnOver`: the reversed word of turned bands;
* `LayeredSetting.turnOver`: the setting with the two sides and systems exchanged.

## Main results

* `TwistWord.toDiffeomorph_turnOver`;
* `LayerCollar.equivalent_turnOver_iff`: equivalence of words does not see the turn.
-/

noncomputable section

open Set Function Real Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

namespace SignedBand

/-- The reversal of the width of a strip. -/
def widthNeg : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)

/-- The same band with its width reversed, and the same sign. -/
def flip (b : SignedBand F) : SignedBand F where
  band q := b.band (q.1, -q.2)
  isAnnularBand :=
    { contMDiff := b.isAnnularBand.contMDiff.comp widthNeg.contDiff.contMDiff
      periodic := fun x s => b.isAnnularBand.periodic x (-s)
      injective_mod := fun p q h => by
        obtain ⟨h₂, m, h₁⟩ := b.isAnnularBand.injective_mod _ _ h
        exact ⟨neg_injective h₂, m, h₁⟩
      bijective_mfderiv := fun q => by
        change Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (b.band ∘ widthNeg) q)
        rw [mfderiv_comp q (b.isAnnularBand.contMDiff.mdifferentiableAt (by simp))
          widthNeg.differentiableAt.mdifferentiableAt,
          mfderiv_eq_fderiv, widthNeg.hasFDerivAt.fderiv]
        exact (b.isAnnularBand.bijective_mfderiv _).comp widthNeg.bijective }
  sign := b.sign

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The core stays. -/
@[simp] theorem range_core_flip (b : SignedBand F) : b.flip.core.range = b.core.range := by
  refine Set.ext fun p => ⟨?_, ?_⟩ <;> rintro ⟨t, rfl⟩ <;> exact ⟨t, by simp [core, flip]⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Reversing the width twice gives back the band. -/
@[simp] theorem flip_flip (b : SignedBand F) : b.flip.flip = b :=
  SignedBand.ext (funext fun q => by simp [flip]) rfl

omit [IsManifold (𝓡 2) ∞ F] in
/-- Reversing the width reverses the twist. -/
theorem twist_flip_apply (b : SignedBand F) (p : F) : b.flip.twist p = b.inverse.twist p := by
  change Band.twist b.flip.band (b.sign : ℤ) p = Band.twist b.band ((-b.sign : ℤˣ) : ℤ) p
  by_cases hp : p ∈ range b.band
  · obtain ⟨⟨t, s⟩, rfl⟩ := hp
    have e : b.band (t, s) = b.flip.band (t, -s) := by simp [flip]
    conv_lhs => rw [e, Band.twist_apply b.flip.isAnnularBand]
    rw [Band.twist_apply b.isAnnularBand]
    simp only [flip, Band.shear, Band.step_neg, neg_neg, Units.val_neg, Int.cast_neg, neg_mul]
    rw [show t + ((b.sign : ℤ) : ℝ) * (1 - Band.step s) =
      t + -(((b.sign : ℤ) : ℝ) * Band.step s) + ((b.sign : ℤ) : ℝ) by ring]
    exact b.isAnnularBand.apply_add_int _ _ _
  · rw [Band.twist_of_notMem hp, Band.twist_of_notMem]
    rintro ⟨q, rfl⟩
    exact hp ⟨(q.1, -q.2), rfl⟩

omit [T2Space F] in
/-- A band positive for an orientation is, turned over, positive for the other one. -/
theorem IsPositive.flip {o : ManifoldOrientation (𝓡 2) F} {b : SignedBand F}
    (hb : b.IsPositive o) : b.flip.IsPositive (-o) := fun p => by
  have hn : PreservesOrientation (fderiv ℝ (fun s : ℝ => -s) p.2).toLinearMap realOrientation
      (-realOrientation) := by
    have h := preservesOrientationAt_neg_real p.2
    rwa [PreservesOrientationAt, differential, mfderiv_eq_fderiv] at h
  have h := (preservesOrientation_id realOrientation).prodMap hn
  rw [prodOrientation_neg_right] at h
  have hw : (fderiv ℝ (fun q : ℝ × ℝ => (q.1, -q.2)) p).toLinearMap =
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (fderiv ℝ (fun s : ℝ => -s) p.2).toLinearMap := by
    rw [show (fun q : ℝ × ℝ => (q.1, -q.2)) = widthNeg from rfl,
      (widthNeg.hasFDerivAt (x := p)).fderiv]
    refine LinearMap.ext fun v => Prod.ext rfl ?_
    simp [widthNeg]
  have hd : differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.flip.band p =
      (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) b.band (p.1, -p.2)).comp
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1, -q.2)) p) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp p (b.isAnnularBand.contMDiff.mdifferentiableAt (by simp))
      (widthNeg.differentiableAt.mdifferentiableAt)
  rw [ManifoldOrientation.neg_orient, hd, ContinuousLinearMap.toLinearMap_comp, hw]
  refine h.comp ?_
  exact preservesOrientation_neg_iff.2 (hb (p.1, -p.2))

end SignedBand

/-- The reversed word of turned bands. -/
def TwistWord.turnOver (w : List (SignedBand F)) : List (SignedBand F) :=
  w.reverse.map SignedBand.flip

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Turning over twice gives back the word. -/
@[simp] theorem TwistWord.turnOver_turnOver (w : List (SignedBand F)) :
    TwistWord.turnOver (TwistWord.turnOver w) = w := by
  simp [turnOver, List.map_reverse, List.map_map, Function.comp_def]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Turning over reverses concatenations. -/
theorem TwistWord.turnOver_append (u v : List (SignedBand F)) :
    TwistWord.turnOver (u ++ v) = TwistWord.turnOver v ++ TwistWord.turnOver u := by
  simp [turnOver]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The twists of the turned word compose to the inverse. -/
theorem TwistWord.toDiffeomorph_turnOver (w : List (SignedBand F)) (p : F) :
    TwistWord.toDiffeomorph (TwistWord.turnOver w) p = (TwistWord.toDiffeomorph w).symm p := by
  rw [← toDiffeomorph_reverse, turnOver]
  induction w.reverse generalizing p with
  | nil => rfl
  | cons b v ih =>
    change toDiffeomorph _ (b.flip.twist p) = toDiffeomorph _ (b.inverse.twist p)
    rw [ih, b.twist_flip_apply]

namespace LayerCollar

variable (c : LayerCollar F)

/-- The collar read downwards. -/
def turnOver : LayerCollar F where
  toFun z := c.toFun (z.1, -z.2)
  isLocalDiffeomorph z :=
    ((collarTurn (Diffeomorph.refl (𝓡 2) F ∞)).isLocalDiffeomorph z).comp _ _
      (c.isLocalDiffeomorph _)
  injective _ _ h := (collarTurn (Diffeomorph.refl (𝓡 2) F ∞)).injective (c.injective h)

omit [T2Space F] in
/-- Read downwards, a positively oriented collar is one for the other orientation of the surface. -/
theorem isOrientationPreserving_turnOver {o : ManifoldOrientation (𝓡 2) F}
    {oX : ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hc : IsOrientationPreserving (o.prod ManifoldOrientation.real) oX c.toFun) :
    IsOrientationPreserving ((-o).prod ManifoldOrientation.real) oX c.turnOver.toFun := fun z => by
  set T := collarTurn (Diffeomorph.refl (𝓡 2) F ∞)
  have h := preservesOrientationAt_collarTurn (φ := Diffeomorph.refl (𝓡 2) F ∞)
    (isOrientationPreserving_id (-o)) z
  refine PreservesOrientationAt.comp (g := c.toFun) (f := T) (hc _) ?_
    (c.isLocalDiffeomorph.mdifferentiable (by simp) _) (T.mdifferentiable (by simp) _)
  change PreservesOrientation _ _ ((o.prod ManifoldOrientation.real).orient (T z))
  rw [show (o.prod ManifoldOrientation.real).orient (T z) =
      (-((-o).prod ManifoldOrientation.real)).orient (T z) by
    rw [ManifoldOrientation.neg_orient, ManifoldOrientation.prod_orient,
      ManifoldOrientation.prod_orient, ManifoldOrientation.neg_orient, prodOrientation_neg_left]
    exact (neg_neg (prodOrientation (o.orient (T z).1)
      (ManifoldOrientation.real.orient (T z).2))).symm]
  exact h

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A quarter turn round the core, begun at any angle, frames the core of a thickened band. -/
theorem isFraming_rotatedTurn (b : SignedBand F) (z a : ℝ) :
    IsFraming (fun t => c.thickBand b z ((t, 0), 0))
      (fun t => fderiv ℝ (c.thickBand b z) ((t, 0), 0)
        ((0, cos (2 * π * t + a)), -((b.sign : ℤ) : ℝ) * sin (2 * π * t + a))) := by
  refine ⟨?_, fun t => ?_, fun t r h => ?_⟩
  · exact (((c.contDiff_thickBand b z).fderiv_right le_rfl).comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).clm_apply
      ((contDiff_const.prodMk ((contDiff_const.mul contDiff_id).add contDiff_const).cos).prodMk
        (contDiff_const.mul ((contDiff_const.mul contDiff_id).add contDiff_const).sin))
  · have e : fderiv ℝ (c.thickBand b z) ((t + 1, 0), 0) =
        fderiv ℝ (c.thickBand b z) ((t, 0), 0) := by
      simpa using c.fderiv_thickBand_add_int b z ((t, 0), 0) 1
    simp only [e, show 2 * π * (t + 1) + a = 2 * π * t + a + 2 * π by ring, cos_add_two_pi,
      sin_add_two_pi]
  · rw [(c.hasDerivAt_thickBand b z t).deriv, ← map_smul] at h
    have h' := Prod.ext_iff.1 (c.injective_fderiv_thickBand _ _ _ h)
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_zero, neg_eq_zero, mul_eq_zero,
      Int.cast_eq_zero, Units.ne_zero, false_or] at h'
    have := sin_sq_add_cos_sq (2 * π * t + a)
    rw [h'.1.2, h'.2] at this
    norm_num at this

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A thickened band of the turned collar is one of the collar read downwards. -/
theorem thickBand_turnOver_flip (b : SignedBand F) (z : ℝ) (q : (ℝ × ℝ) × ℝ) :
    c.turnOver.thickBand b.flip z q = c.thickBand b (-z) ((q.1.1, -q.1.2), -q.2) := by
  simp [thickBand, turnOver, SignedBand.flip, neg_add_rev, add_comm]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The layered link of a word is isotopic to that of the turned word along the turned collar. -/
theorem isIsotopic_turnOver (w : List (SignedBand F)) :
    (c.layeredLink w).IsIsotopic (c.turnOver.layeredLink (TwistWord.turnOver w)) := by
  have hl : (TwistWord.turnOver w).length = w.length := by simp [TwistWord.turnOver]
  set e : Fin w.length ≃ Fin (TwistWord.turnOver w).length :=
    Fin.revPerm.trans (finCongr hl.symm) with he
  have hv : ∀ i : Fin w.length, (e i : ℕ) = w.length - (i + 1) := fun i => rfl
  have hget : ∀ i : Fin w.length, (TwistWord.turnOver w)[(e i : ℕ)] = w[(i : ℕ)].flip := fun i => by
    have := i.2
    simp only [TwistWord.turnOver, List.getElem_map, List.getElem_reverse]
    congr 2
    have := hv i
    omega
  have hlev : ∀ i : Fin w.length, ((e i : ℕ) : ℝ) = (w.length : ℝ) - 1 - i := fun i => by
    rw [hv, Nat.cast_sub (show (i : ℕ) + 1 ≤ w.length from i.2)]
    push_cast
    ring
  refine ⟨e, SpatialFramedLink.isIsotopicVia_of_family (F := c.layeredLink w)
    (G := c.turnOver.layeredLink (TwistWord.turnOver w)) e
    (H := fun (i : Fin w.length) u t =>
      c.thickBand w[i] ((i : ℕ) - u * ((w.length : ℝ) - 1)) ((t, 0), 0))
    (W := fun (i : Fin w.length) u t =>
      fderiv ℝ (c.thickBand w[i] ((i : ℕ) - u * ((w.length : ℝ) - 1)))
      ((t, 0), 0) ((0, cos (2 * π * t + u * π)),
        -((w[i].sign : ℤ) : ℝ) * sin (2 * π * t + u * π)))
    (fun i => ?_) (fun i => ?_) (fun i u => c.periodic_thickBand _ _)
    (fun i u => c.deriv_thickBand_ne_zero _ _) (fun u i j s t h => ?_)
    (fun i u => c.isFraming_rotatedTurn _ _ _) (fun i => ?_) (fun i => ?_)
    (fun (i : Fin w.length) => ?_) fun (i : Fin w.length) => ?_⟩
  · exact (c.contDiff_thickBand_family (B := fun _ => w[i])
      (z := fun u => (i : ℕ) - u * ((w.length : ℝ) - 1))
      (w[i].isAnnularBand.contMDiff.comp contMDiff_snd)
      (contDiff_const.sub (contDiff_id.mul contDiff_const))).comp
      (contDiff_fst.prodMk ((contDiff_snd.prodMk contDiff_const).prodMk contDiff_const))
  · refine ContDiff.clm_apply ?_ ?_
    · exact ContDiff.fderiv
        (f := fun (p : ℝ × ℝ) q =>
          c.thickBand w[i] ((i : ℕ) - p.1 * ((w.length : ℝ) - 1)) q)
        (g := fun p : ℝ × ℝ => ((p.2, (0 : ℝ)), (0 : ℝ))) (m := ∞) (n := ∞)
        ((c.contDiff_thickBand_family (B := fun _ => w[i])
          (z := fun u => (i : ℕ) - u * ((w.length : ℝ) - 1))
          (w[i].isAnnularBand.contMDiff.comp contMDiff_snd)
          (contDiff_const.sub (contDiff_id.mul contDiff_const))).comp
          ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
        ((contDiff_snd.prodMk contDiff_const).prodMk contDiff_const) (by simp)
    · have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * π * p.2 + p.1 * π :=
        (contDiff_const.mul contDiff_snd).add (contDiff_fst.mul contDiff_const)
      exact (contDiff_const.prodMk ha.cos).prodMk (contDiff_const.mul ha.sin)
  · obtain ⟨hp, hz⟩ := Prod.ext_iff.1 (c.injective h)
    simp only [add_zero, sub_left_inj, Nat.cast_inj] at hz
    obtain rfl : i = j := Fin.ext hz
    exact ⟨rfl, (w[i].isAnnularBand.injective_mod _ _ hp).2⟩
  · funext t
    simp [layeredLink]
    rfl
  · funext t
    simp [layeredLink, turn]
    rfl
  · funext t
    change _ = c.turnOver.thickBand (TwistWord.turnOver w)[(e i : ℕ)] (e i : ℕ) ((t, 0), 0)
    rw [hget, hlev, thickBand_turnOver_flip]
    congr 1
    · ring
    · simp
  · funext t
    change _ = fderiv ℝ (c.turnOver.thickBand (TwistWord.turnOver w)[(e i : ℕ)] (e i : ℕ))
      ((t, 0), 0)
      (turn (TwistWord.turnOver w)[(e i : ℕ)].sign t)
    rw [hget, hlev]
    set z := ((i : ℕ) : ℝ) - 1 * ((w.length : ℝ) - 1) with hzd
    have hfun : c.turnOver.thickBand w[(i : ℕ)].flip ((w.length : ℝ) - 1 - (i : ℕ)) =
        c.thickBand w[(i : ℕ)] z ∘
          (SignedBand.widthNeg.prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ))) := by
      funext q
      rw [thickBand_turnOver_flip, hzd]
      simp only [comp_apply]
      congr 1
      ring
    rw [hfun, ContinuousLinearEquiv.comp_right_fderiv]
    simp [SignedBand.widthNeg, SignedBand.flip, turn, cos_add_pi, sin_add_pi]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Words are equivalent along a collar exactly when the turned words are along the turned
collar. -/
theorem equivalent_turnOver_iff (v w : List (SignedBand F)) :
    c.turnOver.Equivalent (TwistWord.turnOver v) (TwistWord.turnOver w) ↔ c.Equivalent v w := by
  have h : ∀ x, (c.layeredLink x).IsKirbyEquivalent
      (c.turnOver.layeredLink (TwistWord.turnOver x)) := fun x =>
    .rel _ _ (.inl (c.isIsotopic_turnOver x).isIsotopicUnoriented)
  exact ⟨fun e => .trans _ _ _ (h v) (.trans _ _ _ e (.symm _ _ (h w))),
    fun e => .trans _ _ _ (.symm _ _ (h v)) (.trans _ _ _ e (h w))⟩

end LayerCollar

namespace LayeredSetting

variable {g : ℕ} (s : LayeredSetting g)

/-- The surface of a setting with the other orientation. -/
abbrev turnedSurface : ClosedOrientedManifold 2 :=
  { s.surface with orientation := -s.surface.orientation }

/-- The setting with the collar read downwards: the sides and the systems are exchanged. -/
def turnOver : LayeredSetting g where
  surface := s.turnedSurface
  connectedSpace := s.connectedSpace
  collar := s.collar.turnOver
  preservesOrientation := s.collar.isOrientationPreserving_turnOver s.preservesOrientation
  lowSide := (closure s.lowSide)ᶜ
  isSideCollar := s.isSideCollar.turn
  low := s.high
  high := s.low
  boundDisjointDiscsIn_low := by
    simpa [LayerCollar.turnOver] using s.boundDisjointDiscsIn_high
  boundDisjointDiscsIn_high := by
    obtain ⟨W, hW, h⟩ := s.boundDisjointDiscsIn_low
    refine ⟨W, hW, fun i => ⟨by simpa [LayerCollar.turnOver] using (h i).1, ?_⟩⟩
    obtain ⟨d, hd, hi, hj, hrim, hin⟩ := (h i).2
    refine ⟨d, hd, hi, hj, by simpa [LayerCollar.turnOver] using hrim,
      hin.trans (inter_subset_inter_left _ ?_)⟩
    rw [closure_compl, compl_compl]
    exact interior_maximal subset_closure s.isSideCollar.isOpen
  meetsOnce i := (s.meetsOnce i).symm
  disjoint i j hij := (s.disjoint j i hij.symm).symm

end LayeredSetting

end Canon
