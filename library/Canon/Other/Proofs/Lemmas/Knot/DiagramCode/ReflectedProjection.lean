import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Reflected
import Canon.Other.Proofs.Lemmas.Knot.FramedMirror
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.Knot.TorusLinkSymmetry

/-!
# The reflected diagram of a mirror image

Half a turn about the first axis shows the mirror image of a link as the diagram reflected in
that axis, with the same upper strands. So the reflected diagram of a diagram of a framed link
represents the mirror image of the framed link.
-/

noncomputable section

open scoped ContDiff Real

namespace Canon

namespace SpatialFramedLink

variable {F G : SpatialFramedLink}

/-- Mirror images of isotopic framed links are isotopic. -/
theorem IsIsotopic.mirrorImage (h : F.IsIsotopic G) :
    F.mirrorImage.IsIsotopic G.mirrorImage := by
  obtain ⟨e, ψ, g, H, K⟩ := h
  obtain ⟨R, hR⟩ := Link.zReflection_eq_linear
  have hinv : ∀ x, R (R x) = x := fun x => by rw [hR, Link.zReflection_zReflection]
  let φ : AmbientIsotopy :=
    { toFun := fun t x => R (ψ.toFun t (R x))
      invFun := fun t x => R (ψ.invFun t (R x))
      smooth := R.contDiff.comp
        (ψ.smooth.comp (contDiff_fst.prodMk (R.contDiff.comp contDiff_snd)))
      smooth_inv := R.contDiff.comp
        (ψ.smooth_inv.comp (contDiff_fst.prodMk (R.contDiff.comp contDiff_snd)))
      left_inv := fun t x => by simp [hinv, ψ.left_inv]
      right_inv := fun t x => by simp [hinv, ψ.right_inv]
      map_zero := fun x => by simp [hinv, ψ.map_zero] }
  have hdφ : ∀ x, fderiv ℝ (φ.toFun 1) x = R.comp ((fderiv ℝ (ψ.toFun 1) (R x)).comp R) :=
    fun x => (R.hasFDerivAt.comp x
      (((ψ.smooth_at 1).differentiable (by simp) (R x)).hasFDerivAt.comp x R.hasFDerivAt)).fderiv
  refine ⟨e, φ, g, ?_, ?_⟩
  · show ∀ (i : Fin F.numComponents) (t : ℝ),
      R (ψ.toFun 1 (R (Link.zReflection (F.curve i t)))) =
        Link.zReflection (G.curve (e i) ((g i).toFun t))
    intro i t
    rw [← hR, hinv, H i t]
  · intro (i : Fin F.numComponents)
    show AreFramingsHomotopic (fun t => Link.zReflection (G.curve (e i) ((g i).toFun t)))
      (fun t => fderiv ℝ (φ.toFun 1) (Link.zReflection (F.curve i t))
        (Link.zReflection (F.framing i t)))
      (fun t => Link.zReflection (G.framing (e i) ((g i).toFun t)))
    have := (K i).map (f := R) (g := R) R.contDiff R.contDiff hinv
      ((G.smooth (e i)).comp (g i).smooth)
      (fun t => by simp [(g i).map_add_one, G.periodic (e i) _])
    simp only [R.fderiv] at this
    simp only [hdφ, ContinuousLinearMap.comp_apply, ← hR, hinv]
    exact this

/-- Reversal of components commutes with the mirror image. -/
theorem mirrorImage_reverseComponents (F : SpatialFramedLink)
    (r : Fin F.numComponents → Bool) :
    (F.reverseComponents r).mirrorImage = F.mirrorImage.reverseComponents r := by
  obtain ⟨⟨n, c, _, _, _, _⟩, w, _⟩ := F
  exact mk_congr (fun (i : Fin n) t => apply_ite Link.zReflection (r i = true) _ _)
    (fun (i : Fin n) t => apply_ite Link.zReflection (r i = true) _ _) ..

/-- Mirror images of framed links isotopic as unoriented ones are so isotopic. -/
theorem IsIsotopicUnoriented.mirrorImage (h : F.IsIsotopicUnoriented G) :
    F.mirrorImage.IsIsotopicUnoriented G.mirrorImage := by
  obtain ⟨r, h⟩ := h
  exact ⟨r, F.mirrorImage_reverseComponents r ▸ h.mirrorImage⟩

end SpatialFramedLink

namespace Link

variable (L : Link)

/-- The mirror image turned by half a turn about the first axis: the link reflected in the
vertical plane through that axis. -/
def turnedMirror : Link := L.mirror.move (rotationIsotopy π)

lemma turnedMirror_curve (i : Fin L.numComponents) (t : ℝ) :
    L.turnedMirror.curve i t = !₂[L.curve i t 0, -L.curve i t 1, L.curve i t 2] := by
  show (rotationIsotopy π).toFun 1 (zReflection (L.curve i t)) = _
  rw [rotationIsotopy_one]
  ext j
  fin_cases j <;> simp [rotateFirstAxis, zReflection]

lemma turnedMirror_shadow (i : Fin L.numComponents) (t : ℝ) :
    L.turnedMirror.shadow i t = ((L.shadow i t).1, -(L.shadow i t).2) := by
  simp [shadow, turnedMirror_curve]

lemma deriv_turnedMirror_shadow (i : Fin L.numComponents) (t : ℝ) :
    deriv (L.turnedMirror.shadow i) t =
      ((deriv (L.shadow i) t).1, -(deriv (L.shadow i) t).2) := by
  have hd := (((L.contDiff_shadow_infty i).differentiable (by simp)) t).hasDerivAt
  have h : HasDerivAt (fun t => ((L.shadow i t).1, -(L.shadow i t).2))
      ((deriv (L.shadow i) t).1, -(deriv (L.shadow i) t).2) t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).fun_neg
  exact (funext (L.turnedMirror_shadow i)).symm ▸ h.deriv

lemma planeCross_turnedMirror (i j : Fin L.numComponents) (s t : ℝ) :
    planeCross (deriv (L.turnedMirror.shadow i) s) (deriv (L.turnedMirror.shadow j) t) =
      -planeCross (deriv (L.shadow i) s) (deriv (L.shadow j) t) := by
  simp only [deriv_turnedMirror_shadow, planeCross]
  ring

lemma turnedMirror_shadow_eq_iff (i j : Fin L.numComponents) (s t : ℝ) :
    L.turnedMirror.shadow i s = L.turnedMirror.shadow j t ↔ L.shadow i s = L.shadow j t := by
  simp [turnedMirror_shadow, Prod.ext_iff]

lemma isDoublePoint_turnedMirror (p : Fin L.numComponents × ℝ) :
    L.turnedMirror.IsDoublePoint p ↔ L.IsDoublePoint p :=
  exists_congr fun _ : Fin L.numComponents × ℝ => and_congr_right fun _ => and_congr_right fun _ =>
    L.turnedMirror_shadow_eq_iff _ _ _ _

lemma IsGeneric.turnedMirror {L : Link} (h : L.IsGeneric) : L.turnedMirror.IsGeneric := by
  refine ⟨fun (i : Fin L.numComponents) t h0 => h.immersed i t ?_,
    fun (p q r : Fin L.numComponents × ℝ) hp hq hr e₁ e₂ => h.double p q r hp hq hr
      ((L.turnedMirror_shadow_eq_iff _ _ _ _).1 e₁)
      ((L.turnedMirror_shadow_eq_iff _ _ _ _).1 e₂),
    fun (p q : Fin L.numComponents × ℝ) hp hq hne e h0 => h.transverse p q hp hq hne
      ((L.turnedMirror_shadow_eq_iff _ _ _ _).1 e) ?_⟩
  · rw [deriv_turnedMirror_shadow, Prod.mk_eq_zero, neg_eq_zero] at h0
    exact Prod.ext h0.1 h0.2
  · rwa [planeCross_turnedMirror, neg_eq_zero] at h0

/-- Turning the mirror image carries the mirrored blackboard framing to the blackboard framing,
up to deformation. -/
theorem mirrorImage_blackboard_isIsotopic (h : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (h' : ∀ i t, deriv (L.turnedMirror.shadow i) t ≠ 0) :
    (L.blackboard h).mirrorImage.IsIsotopic (L.turnedMirror.blackboard h') := by
  refine ⟨Equiv.refl _, rotationIsotopy π, fun _ => .id, fun _ _ => rfl,
    fun (i : Fin L.numComponents) => ?_⟩
  have hi := Link.isShadowImmersed h' i
  set γ := L.turnedMirror.curve i with hγ
  show AreFramingsHomotopic γ
    (fun t => fderiv ℝ ((rotationIsotopy π).toFun 1) (zReflection (L.curve i t))
      (zReflection (blackboardField (L.curve i) t)))
    (fun t => blackboardField γ t)
  have hd : ∀ t, deriv γ t 0 = deriv (L.curve i) t 0 ∧ deriv γ t 1 = -deriv (L.curve i) t 1 := by
    intro t
    have e := (L.turnedMirror.deriv_shadow i t).symm.trans (L.deriv_turnedMirror_shadow i t)
    rw [L.deriv_shadow, Prod.ext_iff] at e
    exact e
  have hrot : ∀ x v, fderiv ℝ ((rotationIsotopy π).toFun 1) x v =
      (!₂[v 0, -v 1, -v 2] : EuclideanSpace ℝ (Fin 3)) := by
    intro x v
    let l : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => !₂[v 0, -v 1, -v 2]
          map_add' := fun u w => by ext j; fin_cases j <;> simp <;> ring
          map_smul' := fun c u => by ext j; fin_cases j <;> simp }
    have he : (rotationIsotopy π).toFun 1 = l := by
      funext p
      rw [rotationIsotopy_one]
      ext j
      fin_cases j <;> simp [rotateFirstAxis, l]
    rw [he, l.fderiv]
    rfl
  have hturn : (fun t => fderiv ℝ ((rotationIsotopy π).toFun 1) (zReflection (L.curve i t))
      (zReflection (blackboardField (L.curve i) t))) = turnedField γ fun _ => π := by
    funext t
    ext m
    fin_cases m <;>
      simp [hrot, turnedField, normalField, blackboardField, zReflection, (hd t).1, (hd t).2]
  have hzero : blackboardField γ =
      normalField γ (fun t => Real.exp 0 * Real.cos 0) fun t => Real.exp 0 * Real.sin 0 := by
    funext t
    simp [normalField]
  rw [hturn, hzero]
  exact (hi.areFramingsHomotopic_turnedField (r := fun _ => 0) (φ := fun _ => 0) (k := 0)
    contDiff_const (fun _ => rfl) contDiff_const contDiff_const (by simp) (by simp)).symm

end Link

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link} {F : SpatialFramedLink}

/-- The mirror image turned about the first axis projects to the reflected diagram. -/
theorem IsProjectionOf.reflect (hD : D.IsProjectionOf L) :
    D.reflect.IsProjectionOf L.turnedMirror := by
  obtain ⟨hg, s, hinj, hrange, hcross, hedge, hcirc⟩ := hD
  refine ⟨hg.turnedMirror, s, hinj, fun p => ?_, fun c => ?_, fun c b => ?_, hcirc⟩
  · exact (hrange p).trans (and_congr_right fun _ => (L.isDoublePoint_turnedMirror p).symm)
  · obtain ⟨h₁, h₂, h₃⟩ := hcross c
    refine ⟨(L.turnedMirror_shadow_eq_iff _ _ _ _).2 h₁, ?_, ?_⟩
    · rw [L.turnedMirror_curve, L.turnedMirror_curve]
      exact h₂
    · have hne := hg.transverse (s (c, true)) (s (c, false))
        ((hrange _).1 ⟨_, rfl⟩).1 ((hrange _).1 ⟨_, rfl⟩).1
        (hinj.ne fun h => by simpa using congrArg Prod.snd h) h₁
      show (!D.isPositive c) = true ↔ _
      rw [L.planeCross_turnedMirror, Left.neg_pos_iff, Bool.not_eq_true', ← Bool.not_eq_true, h₃,
        not_lt]
      exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
  · obtain ⟨c', b', h₁, h₂, δ, h₃, h₄, h₅, h₆⟩ := hedge c b
    refine ⟨c', b', ?_, h₂, δ, h₃, h₄, h₅,
      fun u hu h => h₆ u hu ((L.isDoublePoint_turnedMirror _).1 h)⟩
    have ho : ∀ (c : Fin D.numCrossings) b, -D.reflect.outSlot c b = D.outSlot c b := fun c b => by
      rcases hb : D.isPositive c <;> cases b <;> simp [outSlot, LinkDiagram.reflect, hb] <;> decide
    have hi : ∀ (c : Fin D.numCrossings) b, -D.inSlot c b = D.reflect.inSlot c b := fun c b => by
      rcases hb : D.isPositive c <;> cases b <;> simp [inSlot, LinkDiagram.reflect, hb] <;> decide
    refine (D.reflect_edge (c, D.reflect.outSlot c b)).trans ?_
    exact (congrArg (fun z => Prod.map id (fun s => -s) (D.edge (c, z))) (ho c b)).trans
      ((congrArg (Prod.map id fun s => -s) h₁).trans (Prod.ext rfl (hi c' b')))

/-- The reflected diagram of a framed link represents its mirror image. -/
theorem RepresentsFramed.reflect (hD : D.RepresentsFramed F) :
    D.reflect.RepresentsFramed F.mirrorImage :=
  let ⟨L, hL, hF⟩ := hD
  ⟨L.turnedMirror, hL.reflect,
    (L.mirrorImage_blackboard_isIsotopic hL.1.immersed _).symm.trans hF.mirrorImage⟩

/-- The reversed diagram of a framed link represents it with every component reversed. -/
theorem RepresentsFramed.reverse (hD : D.RepresentsFramed F) :
    D.reverse.RepresentsFramed (F.reverseComponents fun _ => true) := by
  obtain ⟨L, hL, hF⟩ := hD
  obtain ⟨e, he⟩ := hF.reverseComponents_comp
  exact ⟨L.reverse, hL.reverse,
    (L.blackboard_reverseComponents_isIsotopic _ hL.1.immersed _).trans (he fun _ => true)⟩

end LinkDiagram

end Canon

end
