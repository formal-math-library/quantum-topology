/-
The class of the framed tangle of a Kirby tangle that a diagram draws.
-/
import Canon.Lemmas.StatementNotions.KirbyDrawing.Pieces
import Canon.Lemmas.StatementNotions.KirbyDrawing.Ring
import Canon.Lemmas.StatementNotions.KirbyDrawing.SimpleCrossings
import Canon.Lemmas.StatementNotions.RelativeCobordism.RingClass

/-!
# The class of a drawn Kirby tangle without its dots

When a diagram draws a Kirby tangle, it draws the class of this tangle without its dots.

## Main results

* `StatementNotions.Draws.exists_drawsClass`.
-/

open CategoryTheory MonoidalCategory Kirby Set TangleB
open scoped Real

noncomputable section

namespace StatementNotions

variable {a c m : ℕ}

namespace KirbyTangle

variable {K K' : KirbyTangle a c m}

/-- Rescaled Kirby tangles are isotopic without their dots. -/
theorem IsRescaling.freeEndIsotopic_eraseDots (h : K.IsRescaling K') :
    K.eraseDots.FreeEndIsotopic K'.eraseDots := by
  obtain ⟨f, g, h, hd⟩ := h
  have hf := h.diffeo_fst
  have hg := h.diffeo_snd
  refine FramedTangleB.IsotopicB.freeEndIsotopic
    ⟨K.eraseDots.rescale f g hf hg h.fst_zero h.snd_zero,
    FramedTangleB.isRescaling_rescale _ hf hg h.fst_zero h.snd_zero,
    (FramedTangleB.isReparam_of_eqOn ?_ ?_ ?_ ?_ ?_ ?_).fixedEndIsotopic⟩
  · exact h.fst_width
  · exact h.snd_height
  · exact fun i t _ => h.arc_eq i t
  · intro j t
    induction j using Fin.addCases with
    | left j =>
      simpa [eraseDots, withBoundaries, FramedTangleB.rescale, TangleB.rescale]
        using h.circle_eq j t
    | right j =>
      simpa [eraseDots, withBoundaries, FramedTangleB.rescale, TangleB.rescale] using hd j _
  · intro i t ht
    show K'.arcFrame i t = (deriv f (K.arc i t).1 * (K.arcFrame i t).1, (K.arcFrame i t).2.1,
      deriv g (K.arc i t).2.2 * (K.arcFrame i t).2.2)
    simp [K.isBlackboard.1 i t ht, K'.isBlackboard.1 i t ht]
  · intro j t
    induction j using Fin.addCases with
    | left j =>
      simp [eraseDots, withBoundaries, FramedTangleB.rescale, K.isBlackboard.2, K'.isBlackboard.2]
    | right j =>
      have hD := (K.areSpanningDisks.1 j).differentiable (by simp)
      simp only [eraseDots, withBoundaries, FramedTangleB.rescale, Fin.append_right,
        funext (hd j)]
      exact fderiv_rescaled (hf.1.differentiable (by simp)) (hg.1.differentiable (by simp)) hD _ _

/-- Kirby tangles with isotopic planar diagrams are isotopic without their dots. -/
theorem IsPlanarIsotopic.freeEndIsotopic_eraseDots (h : K.IsPlanarIsotopic K') :
    K.eraseDots.FreeEndIsotopic K'.eraseDots := by
  obtain ⟨K₁, T, hr, hT, hd, -, h0, hd0, h1, hd1⟩ := h
  exact FramedTangleB.freeEndIsotopic_equivalence.trans hr.freeEndIsotopic_eraseDots
    ⟨K₁.eraseDots, FramedTangleB.IsRescaling.refl _, _, isSmoothFamily_eraseDots hT hd,
      isReparam_eraseDots_of_isReparam h0 hd0, isReparam_eraseDots_of_isReparam h1 hd1⟩

end KirbyTangle

theorem drawsClass_strands {p q : ℕ} (h : p = q) {v : List Bool} (hv : v.length = p) :
    DrawsClass (KirbyDiagram.strands h) (𝟙 (FT.of v)) := by
  subst h hv
  exact .id v

/-- An undotted circle round strands draws the class of the encircled strands. -/
theorem drawsClass_meridianCircle (v : List Bool) :
    DrawsClass (KirbyDiagram.meridianCircle v.length) (encircledStrands v) := by
  have h1 := (drawsClass_strands (show v.length = 0 + v.length by omega) rfl).comp
    ((DrawsClass.cup true).tensor (.id v))
  have h2 := h1.comp (drawsClass_strands (show 2 + v.length = 1 + (1 + v.length) by omega)
    (v := [true, false] ++ v) (by simp; omega))
  have h3 := (((DrawsClass.id [true]).tensor ((DrawsClass.crossing [false] v).comp
    (.crossing v [false]))).comp (drawsClass_strands
      (show 1 + (1 + v.length) = 2 + v.length by omega) (v := [true, false] ++ v)
        (by simp; omega)))
  have h4 := ((DrawsClass.cap false).tensor (.id v)).comp
    (drawsClass_strands (Nat.zero_add v.length) (v := v) (by simp))
  have h5 := (h2.comp h3).comp h4
  refine Eq.mpr (congrArg (DrawsClass (v := FT.of v) (w := FT.of v) _) ?_) h5
  have key : ∀ {A B : FT} (f : A ⟶ B) (g : B ⟶ B) (h : B ⟶ A),
      𝟙 A ≫ f ≫ 𝟙 B ≫ g ≫ 𝟙 B ≫ h ≫ 𝟙 A = (((𝟙 A ≫ f) ≫ 𝟙 B) ≫ g ≫ 𝟙 B) ≫ h ≫ 𝟙 A := by
    intros
    simp
  exact key (A := FT.of v) (B := FT.of ([true, false] ++ v)) _ _ _

/-- A Kirby tangle whose dots are erased has the class of its undotted part if it has no dots. -/
theorem isMember_eraseDots {K : KirbyTangle a c 0} {v w : FT} {F : v ⟶ w}
    (h : FT.IsMember F K.toFramedTangleB) : FT.IsMember F K.eraseDots :=
  h.of_freeEndIsotopic K.isReparam_eraseDots.fixedEndIsotopic.isotopic.freeEndIsotopic

/-- The derivative of the disk pierced by vertical strands. -/
theorem fderiv_disk_ring (v : List Bool) (s : Bool) (i : Fin 1) (w u : ℂ) :
    fderiv ℝ ((KirbyTangle.ring v s).disk i) w u =
      ((max 1 (v.length : ℝ) / 2 - 1 / 4) * u.re, cond s u.im (-u.im) / 2,
        cond s u.im (-u.im) / 4) := by
  obtain ⟨e, hs⟩ : ∃ e : ℝ, ∀ y : ℝ, cond s y (-y) = e * y := by
    cases s
    exacts [⟨-1, by simp⟩, ⟨1, by simp⟩]
  have hre := Complex.reCLM.hasFDerivAt (x := w)
  have him := Complex.imCLM.hasFDerivAt (x := w)
  have h := ((hre.const_mul (max 1 (v.length : ℝ) / 2 - 1 / 4)).const_add
    (max 1 (v.length : ℝ) / 2)).prodMk (((him.const_mul e).mul_const (2 : ℝ)⁻¹).prodMk
      (((him.const_mul e).mul_const (4 : ℝ)⁻¹).const_add (1 / 2)))
  refine (congrArg (fun f => fderiv ℝ f w u) ?_).trans ((DFunLike.congr_fun h.fderiv u).trans ?_)
  · funext x
    rw [KirbyTangle.disk_ring]
    simp [div_eq_mul_inv, hs]
  · simp [div_eq_inv_mul, hs]

theorem circleMap_re (θ : ℝ) : (circleMap 0 1 θ).re = Real.cos θ := by
  simp [circleMap, Complex.exp_ofReal_mul_I_re]

theorem circleMap_im (θ : ℝ) : (circleMap 0 1 θ).im = Real.sin θ := by
  simp [circleMap, Complex.exp_ofReal_mul_I_im]

/-- The dotted unknot round vertical strands. -/
theorem circle_eraseDots_ring (v : List Bool) (s : Bool) (j : Fin 1) (t : ℝ) :
    (KirbyTangle.ring v s).eraseDots.circle j t =
      (max 1 (v.length : ℝ) / 2 + (max 1 (v.length : ℝ) / 2 - 1 / 4) * Real.cos (2 * π * t),
        cond s (Real.sin (2 * π * t)) (-Real.sin (2 * π * t)) / 2,
        1 / 2 + cond s (Real.sin (2 * π * t)) (-Real.sin (2 * π * t)) / 4) := by
  rw [Subsingleton.elim j 0]
  refine (KirbyTangle.disk_ring v s 0 _).trans ?_
  simp only [circleMap_re, circleMap_im]

/-- The framing of the dotted unknot round vertical strands. -/
theorem circleFrame_eraseDots_ring (v : List Bool) (s : Bool) (j : Fin 1) (t : ℝ) :
    (KirbyTangle.ring v s).eraseDots.circleFrame j t =
      ((max 1 (v.length : ℝ) / 2 - 1 / 4) * Real.cos (2 * π * t),
        cond s (Real.sin (2 * π * t)) (-Real.sin (2 * π * t)) / 2,
        cond s (Real.sin (2 * π * t)) (-Real.sin (2 * π * t)) / 4) := by
  rw [Subsingleton.elim j 0]
  refine (fderiv_disk_ring v s 0 _ _).trans ?_
  simp only [circleMap_re, circleMap_im]

/-- The strands through the disk of one dotted unknot become encircled strands. -/
theorem isMember_eraseDots_ring (v : List Bool) :
    FT.IsMember (encircledStrands v) (KirbyTangle.ring v true).eraseDots :=
  isMember_encircledStrands v rfl rfl rfl rfl (circle_eraseDots_ring v true 0) (fun _ _ => rfl)
    (circleFrame_eraseDots_ring v true 0)

/-- Reversing the orientation of the disk reverses the dotted unknot. -/
theorem isReparam_reverse_eraseDots_ring (v : List Bool) (r : Fin 1 → Bool) :
    ((KirbyTangle.ring v true).eraseDots.reverse (fun _ => false) r).IsReparam
      (KirbyTangle.ring v !(r 0)).eraseDots := by
  refine FramedTangleB.isReparam_of_eqOn rfl rfl (fun _ _ _ => rfl) (fun j t => ?_)
    (fun _ _ _ => rfl) fun j t => ?_
  · refine (circle_eraseDots_ring v _ j t).trans ((circle_eraseDots_ring v true j _).trans ?_).symm
    rw [Subsingleton.elim (α := Fin 1) j 0]
    cases r 0 <;> simp [TangleB.negParam]
  · refine (circleFrame_eraseDots_ring v _ j t).trans
      ((circleFrame_eraseDots_ring v true j _).trans ?_).symm
    rw [Subsingleton.elim (α := Fin 1) j 0]
    cases r 0 <;> simp [TangleB.negParam]

/-- A product of members of two classes is a member of the composite. -/
theorem isMember_comp {u v w : FT} {F : u ⟶ v} {G : v ⟶ w} {a₁ c₁ a₂ c₂ : ℕ}
    {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c}
    (hS : FT.IsMember F S) (hT : FT.IsMember G T) (h : T.IsProduct S U) : FT.IsMember (F ≫ G) U :=
  have hU := h.hasEnds hS.1 hT.1
  ⟨hU, ((FramedHom.isComp_iff F G _).1
    ⟨_, _, _, _, _, _, _, _, _, hS, hT, FramedHom.isClassOf_mk _ hU, h⟩).symm⟩

/-- Members of two classes side by side are a member of the tensor product. -/
theorem isMember_tensor {v w v' w' : FT} {F : v ⟶ w} {G : v' ⟶ w'} {a₁ c₁ a₂ c₂ : ℕ}
    {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c}
    (hS : FT.IsMember F S) (hT : FT.IsMember G T) (h : S.IsTensor T U) :
    FT.IsMember (F ⊗ₘ G) U := by
  obtain ⟨hS, rfl⟩ := hS
  obtain ⟨hT, rfl⟩ := hT
  have hU := h.hasEnds hS hT
  exact ⟨hU, FramedHom.tensor_mk hS hT h hU⟩

/-- **A diagram that draws a Kirby tangle draws its class without the dots**, up to the directions
of closed curves. -/
theorem Draws.exists_drawsClass {p q : ℕ} {D : KirbyDiagram p q} {K : KirbyTangle a c m}
    (h : Draws D K) : ∃ (v w : FT) (F F' : v ⟶ w), DrawsClass D F ∧ FramedHom.HasSameFraming F F' ∧
      FT.IsMember F' K.eraseDots := by
  have hp {a c p q : ℕ} {D : KirbyDiagram p q} {K : KirbyTangle a c 0} (h : IsPiece D K) :
      ∃ (v w : FT) (F F' : v ⟶ w), DrawsClass D F ∧ FramedHom.HasSameFraming F F' ∧
        FT.IsMember F' K.eraseDots := by
    obtain ⟨-, -, -, v, w, F, hF, hK⟩ := h
    exact ⟨v, w, F, F, hF, .refl _, isMember_eraseDots hK⟩
  induction h with
  | id v h => exact hp (isPiece_strands h)
  | crossing o s t h => exact hp (isPiece_crossing h)
  | cup s h => exact hp (isPiece_cup h)
  | cap s h => exact hp (isPiece_cap h)
  | ring v s =>
    have h := isMember_eraseDots_ring v
    have hF := FramedHom.isClassOf_mk (KirbyTangle.ring v s).eraseDots (v := v) (w := v) h.1
    have hr := isReparam_reverse_eraseDots_ring v fun _ => !s
    rw [Bool.not_not] at hr
    exact ⟨_, _, _, _, (drawsClass_meridianCircle v).ring,
      FramedHom.hasSameFraming_of_isClassOf_reverse h
        (hF.of_freeEndIsotopic hr.symm.fixedEndIsotopic.isotopic.freeEndIsotopic), hF⟩
  | bundleCrossing o m n _ ih =>
    obtain ⟨v, w, F, F', hF, hs, hK⟩ := ih
    obtain ⟨G, hG, hG'⟩ := hF.of_simpleCrossings
    exact ⟨v, w, G, F', hG, hG'.trans hs, hK⟩
  | comp _ _ h hd _ ih₁ ih₂ =>
    obtain ⟨u, v, F, F', hF, hs₁, h₁⟩ := ih₁
    obtain ⟨v', w, G, G', hG, hs₂, h₂⟩ := ih₂
    have hP := KirbyTangle.isProduct_eraseDots h hd
    obtain rfl : v = v' := h₁.1.2.symm.trans (hP.1.botWord_eq_topWord.symm.trans h₂.1.1)
    exact ⟨u, w, F ≫ G, F' ≫ G', hF.comp hG, hs₁.comp hs₂, isMember_comp h₁ h₂ hP⟩
  | tensor _ _ h hd _ ih₁ ih₂ =>
    obtain ⟨u, v, F, F', hF, hs₁, h₁⟩ := ih₁
    obtain ⟨u', v', G, G', hG, hs₂, h₂⟩ := ih₂
    exact ⟨_, _, _, F' ⊗ₘ G', hF.tensor hG, hs₁.tensor hs₂,
      isMember_tensor h₁ h₂ (KirbyTangle.isTensor_eraseDots h hd)⟩
  | planarIsotopy _ h ih =>
    obtain ⟨v, w, F, F', hF, hs, hK⟩ := ih
    exact ⟨v, w, F, F', hF, hs, hK.of_freeEndIsotopic h.freeEndIsotopic_eraseDots⟩

end StatementNotions

end
