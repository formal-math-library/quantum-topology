/-
Fusions of defects whose maps are all injective.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalUpper
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorFaithful
import Canon.Lemmas.VonNeumann.ConnesFusion.Faithful

/-!
# Fusions of defects whose maps are all injective

The maps of a defect between genuinely bicoloured intervals are injective, those of white and of
black intervals may have kernels. Defects without such kernels are closed under fusion: the middle
net acts faithfully on the vacuum sectors of both, so each of the two defects acts faithfully on
the fusion of these sectors.

## Main results

* `RefinedNotions.ConformalNets.left_injective`, `RefinedNotions.ConformalNets.right_injective`: a defect
  maps injectively to its fusion with one that has no kernels on the middle net.
* `RefinedNotions.ConformalNets.white_injective`, `RefinedNotions.ConformalNets.black_injective`: the maps
  of white and of black intervals to a fusion.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.BiInterval FieldTheoryResults.ConformalNets

noncomputable section

namespace RefinedNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C} {F : BicolouredNet A C}

/-- White intervals act faithfully on a vacuum sector of a defect whose white maps are
injective. -/
theorem vacuum_white_injective {K : Sector E E} (hK : K.IsVacuum) (hB : B.IsConformal)
    (hC : C.IsConformal) (hE : E.IsDefect)
    (h : ∀ {J : Interval} {I : BiInterval} (g : WhiteEmb J I), Function.Injective (E.white g))
    (J : Interval) (hJ : J.IsWhite) : Function.Injective (K.white J hJ) := by
  let I : BiInterval := ⟨⟨J.lo, 1, J.lt.trans (hJ.2.trans one_pos)⟩, J.lt.trans hJ.2, one_pos, true⟩
  have hI : I.IsUpper := ⟨rfl, hJ.1, show (1 : ℝ) < 2 by norm_num⟩
  intro x y hxy
  refine h (WhiteEmb.incl (J := J) (I := I) le_rfl hJ.2)
    (injective_upper_of_both hK hB hC hE hI ?_)
  rw [K.upper_white hJ hI le_rfl, K.upper_white hJ hI le_rfl, hxy]

/-- Black intervals act faithfully on a vacuum sector of a defect whose black maps are
injective. -/
theorem vacuum_black_injective {H : Sector D D} (hH : H.IsVacuum) (hA : A.IsConformal)
    (hB : B.IsConformal) (hD : D.IsDefect)
    (h : ∀ {J : Interval} {I : BiInterval} (g : BlackEmb J I), Function.Injective (D.black g))
    (J : Interval) (hJ : J.IsBlack) : Function.Injective (H.black J hJ) := by
  let I : BiInterval :=
    ⟨⟨-1, J.hi, (neg_one_lt_zero.trans hJ.1).trans J.lt⟩, neg_one_lt_zero, hJ.1.trans J.lt, true⟩
  have hI : I.IsUpper := ⟨rfl, show (-2 : ℝ) < -1 by norm_num, hJ.2⟩
  intro x y hxy
  refine h (BlackEmb.incl (J := J) (I := I) hJ.1 le_rfl)
    (injective_upper_of_both hH hA hB hD hI ?_)
  rw [H.upper_black hJ hI le_rfl, H.upper_black hJ hI le_rfl, hxy]

/-- **The first defect maps injectively to the fusion** if the white maps of the second one are
injective. -/
theorem left_injective (φ : BicolouredNet.Fusion D E F) (hB : B.IsConformal) (hC : C.IsConformal)
    (hE : E.IsDefect)
    (h : ∀ {J : Interval} {I : BiInterval} (g : WhiteEmb J I), Function.Injective (E.white g))
    (I : BiInterval) : Function.Injective (φ.left I).toStarAlgHom := by
  have hst : Function.Injective (φ.left standard).toStarAlgHom := by
    obtain ⟨H, K, hH, hK, G, π, -, -, hl, -⟩ := φ.realised
    have hY : Function.Injective K.secondBimodule.left :=
      (vacuum_white_injective hK hB hC hE h _ isWhite_gluingWhite).comp (B.map_injective _)
    intro x y hxy
    have hx := eq_mapFirst_of_actsOnFirst G (upper_leftPart_comp_right H isUpper_standard x) (hl x)
    have hy := eq_mapFirst_of_actsOnFirst G (upper_leftPart_comp_right H isUpper_standard y) (hl y)
    have hu := G.product.mapFirst_injective G.product hY
      (hx.symm.trans ((congrArg π hxy).trans hy))
    refine D.map_injective (Emb.incl (I := standard.leftPart) (J := standard) le_rfl
      (show (1 / 3 : ℝ) ≤ 1 by norm_num)) (hH.left_injective ?_)
    exact (H.upper_incl _ isUpper_standard _ _ x).trans
      (hu.trans (H.upper_incl _ isUpper_standard _ _ y).symm)
  obtain ⟨f⟩ := I.nonempty_emb (J := standard) (le_refl (-1 : ℝ)) (le_refl (1 : ℝ))
  obtain ⟨f₁, hf₁⟩ := f.exists_isLeftContinuation
  intro x y hxy
  exact D.map_injective f₁ (hst ((φ.left_natural f f₁ hf₁ x).trans
    ((congrArg (F.map f) hxy).trans (φ.left_natural f f₁ hf₁ y).symm)))

/-- **The second defect maps injectively to the fusion** if the black maps of the first one are
injective. -/
theorem right_injective (φ : BicolouredNet.Fusion D E F) (hA : A.IsConformal) (hB : B.IsConformal)
    (hD : D.IsDefect)
    (h : ∀ {J : Interval} {I : BiInterval} (g : BlackEmb J I), Function.Injective (D.black g))
    (I : BiInterval) : Function.Injective (φ.right I).toStarAlgHom := by
  have hst : Function.Injective (φ.right standard).toStarAlgHom := by
    obtain ⟨H, K, hH, hK, G, π, -, -, -, hr⟩ := φ.realised
    have hX : Function.Injective H.firstBimodule.right := fun a b hab =>
      B.map_injective _ (vacuum_black_injective hH hA hB hD h _ isBlack_gluingBlack
        (congrArg MulOpposite.unop hab))
    intro x y hxy
    have key : ∀ z, π (φ.right standard z) = G.product.mapSecond G.product
        (K.upper _ (IsUpper.rightPart isUpper_standard) z)
        (upper_rightPart_comp_left K isUpper_standard z) := fun z =>
      G.actsOnSecond_unique (hr z) fun ξ η => G.product.mapSecond_tmul G.product _ _ ξ η
    have hu := G.product.mapSecond_injective G.product hX
      ((key x).symm.trans ((congrArg π hxy).trans (key y)))
    refine E.map_injective (Emb.incl (I := standard.rightPart) (J := standard)
      (show (-1 : ℝ) ≤ -(1 / 3) by norm_num) le_rfl) (hK.left_injective ?_)
    exact (K.upper_incl _ isUpper_standard _ _ x).trans
      (hu.trans (K.upper_incl _ isUpper_standard _ _ y).symm)
  obtain ⟨f⟩ := I.nonempty_emb (J := standard) (le_refl (-1 : ℝ)) (le_refl (1 : ℝ))
  obtain ⟨f₁, hf₁⟩ := f.exists_isRightContinuation
  intro x y hxy
  exact E.map_injective f₁ (hst ((φ.right_natural f f₁ hf₁ x).trans
    ((congrArg (F.map f) hxy).trans (φ.right_natural f f₁ hf₁ y).symm)))

/-- **A fusion of two defects whose white maps are injective has injective white maps.** -/
theorem white_injective (φ : BicolouredNet.Fusion D E F) (hB : B.IsConformal) (hC : C.IsConformal)
    (hE : E.IsDefect)
    (h : ∀ {J : Interval} {I : BiInterval} (g : WhiteEmb J I), Function.Injective (D.white g))
    (h' : ∀ {J : Interval} {I : BiInterval} (g : WhiteEmb J I), Function.Injective (E.white g))
    {J : Interval} {I : BiInterval} (g : WhiteEmb J I) : Function.Injective (F.white g) :=
  fun x y hxy => h (FusionAxioms.inLeftPart g) (left_injective φ hB hC hE h' I
    ((FusionAxioms.white_eq φ g x).symm.trans (hxy.trans (FusionAxioms.white_eq φ g y))))

/-- **A fusion of two defects whose black maps are injective has injective black maps.** -/
theorem black_injective (φ : BicolouredNet.Fusion D E F) (hA : A.IsConformal) (hB : B.IsConformal)
    (hD : D.IsDefect)
    (h : ∀ {J : Interval} {I : BiInterval} (g : BlackEmb J I), Function.Injective (D.black g))
    (h' : ∀ {J : Interval} {I : BiInterval} (g : BlackEmb J I), Function.Injective (E.black g))
    {J : Interval} {I : BiInterval} (g : BlackEmb J I) : Function.Injective (F.black g) :=
  fun x y hxy => h' (FusionAxioms.inRightPart g) (right_injective φ hA hB hD h I
    ((FusionAxioms.black_eq φ g x).symm.trans (hxy.trans (FusionAxioms.black_eq φ g y))))

end RefinedNotions.ConformalNets
