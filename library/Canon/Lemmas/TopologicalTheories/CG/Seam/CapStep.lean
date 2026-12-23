/-
A bounding manifold capped off by copies of a topological piece with infinite cyclic covering.
-/
import Canon.Lemmas.CassonGordon.Uniqueness.EvaluatedMatrix
import Canon.Lemmas.CassonGordon.Uniqueness.PieceSignature
import Canon.Lemmas.TopologicalTheories.CG.Locality.FreeSignature
import Canon.Lemmas.TopologicalTheories.CG.Seam.Cocycle
import Canon.Lemmas.TopologicalTheories.CG.Seam.Pieces
import Canon.Lemmas.TopologicalTheories.CG.Seam.WeightedCut

/-!
# Capping off a bounding manifold

Let the boundary of a bounding manifold be `r` copies of `N`, which bounds a topological piece,
and let a degree cocycle of the piece agree on loops of `N` with that of the manifold.  In the
finite cyclic covers of the glued manifold all weights see one signature.  So the twisted
signature of the manifold at a generic root of unity minus `r` times that of the piece does not
depend on the root of unity.

## Main results

* `FarTopology.CG.exists_forall_signature_eq_of_cap`: the piece enters through its weighted
  signatures over a copy in a closed manifold.
-/

open scoped Manifold ContDiff LaurentPolynomial ComplexConjugate
open Set Function Topology AlgebraicTopology SingularSimplex
open TopManifold TopManifold.IsRhoInvariant
open Knot.CassonGordon Knot.IsTwistedIntersectionMatrix
open Knot.IsCassonGordonSignature (hermitianSignature)

noncomputable section

namespace FarTopology.CG

/-- A root of unity is the value of the standard character at a generator. -/
theorem exists_stdAddChar_eq_of_orderOf {ζ : Circle} {L : ℕ} [NeZero L] (hL : orderOf ζ = L) :
    ∃ κ : ZMod L, ZMod.stdAddChar κ = (ζ : ℂ) ∧ AddSubgroup.zmultiples κ = ⊤ := by
  have h1 : (ζ : ℂ) ^ L = 1 := by
    rw [← Circle.coe_pow, ← hL, pow_orderOf_eq_one, Circle.coe_one]
  obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp L (NeZero.ne _)).eq_pow_of_pow_eq_one h1
  refine ⟨((i : ℤ) : ZMod L), ?_, ?_⟩
  · rw [ZMod.stdAddChar_coe, ← hi, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · set κ : ZMod L := ((i : ℤ) : ZMod L) with hκdef
    have hκ : ZMod.stdAddChar κ = (ζ : ℂ) := by
      rw [hκdef, ZMod.stdAddChar_coe, ← hi, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hdvd : L ∣ addOrderOf κ := by
      refine hL.symm.dvd.trans (orderOf_dvd_of_pow_eq_one (Subtype.ext ?_))
      rw [Circle.coe_pow, Circle.coe_one, ← hκ, ← AddChar.map_nsmul_eq_pow,
        addOrderOf_nsmul_eq_zero, AddChar.map_zero_eq_one]
    have hle : L ≤ addOrderOf κ := Nat.le_of_dvd (addOrderOf_pos κ) hdvd
    refine AddSubgroup.eq_top_of_card_eq _ (le_antisymm (AddSubgroup.card_le_card_addGroup _) ?_)
    rw [Nat.card_zmultiples, Nat.card_zmod]
    exact hle

/-- The multipliers of a degree cocycle at a root of unity. -/
theorem evalMultiplier_eq_charMultiplier_smul {X : Type} [TopologicalSpace X] {m L : ℕ}
    [NeZero L] {ζ : Circle} {κ : ZMod L} (hκ : ZMod.stdAddChar κ = (ζ : ℂ))
    {a : singularCochain X (ZMod m × ℤ) 1} (ha : ∀ e, (a e).1 = 0) :
    evalMultiplier a (Circle.toUnits ζ) =
      charMultiplier ZMod.stdAddChar fun e => (a e).2 • κ := funext fun e => by
  show evalUnit (Circle.toUnits ζ) (monomial (a e)) = ZMod.stdAddChar ((a e).2 • κ)
  rw [AddChar.map_zsmul_eq_zpow, hκ, monomial, ha, ZMod.val_zero, Nat.cast_zero, mul_zero,
    zero_div, Complex.exp_zero, map_one, one_mul, evalUnit, LaurentPolynomial.eval₂_T,
    Units.val_zpow_eq_zpow_val]
  rfl

variable {W N P : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [CompactSpace N] [TopologicalSpace P]
  [CompactSpace P]

/-- **The cap step.**  The twisted signature of the manifold minus that of the copies of the
piece is the ordinary one minus that of the copies of the piece at the trivial character, at all
roots of unity off the zeros of a nonzero polynomial. -/
theorem exists_forall_signature_eq_of_cap {r : ℕ} {g : Fin r → C(N, W)}
    (hginj : Injective fun x : Fin r × N => g x.1 x.2)
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z b : singularChain W 4}
    (hb : b ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4) {zN : singularChain N 3}
    (hzb : singularChainBoundary W 4 z =
      ∑ j, singularChainPush 3 (g j) zN + singularChainBoundary W 4 b)
    {m : ℕ} {a : singularCochain W (ZMod m × ℤ) 1} (ha : ∀ e, (a e).1 = 0) {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]} (hA : Knot.IsTwistedIntersectionMatrix oW a z A)
    {sW : ℤ} (hsW : Manifold.IsSignature 1 oW sW)
    (hP : IsTopologicalManifold 4 P) {iN : C(N, P)} (hi : IsEmbedding iN)
    (hib : range iN = boundary 4 P) {zP bP : singularChain P 4}
    (hzP : IsRelativeFundamentalCycle zP) (hbP : bP ∈ singularChainsIn P (boundary 4 P) 4)
    (heP : singularChainBoundary P 4 zP =
      singularChainPush 3 iN zN + singularChainBoundary P 4 bP)
    {aP : singularCochain P ℤ 1} (haP : aP ∈ singularCocyclesB ℤ P ℤ 1)
    (hagree : ∀ j (x : N) (γ : Path x x),
      (a (singularSimplexMap 1 (g j) (ofPath γ))).2 = aP (singularSimplexMap 1 iN (ofPath γ)))
    {F : ℂ[T;T⁻¹]} (hF : F ≠ 0) (s₁ : ℤ) (sG : Circle → ℤ)
    (hcap : ∀ (L : ℕ) [NeZero L] (κ : ZMod L) (ζ : Circle), ZMod.stdAddChar κ = (ζ : ℂ) →
      AddSubgroup.zmultiples κ = ⊤ → ZMod.stdAddChar (κ + κ) ≠ (1 : ℂ) →
      evalUnit (Circle.toUnits ζ) F ≠ 0 →
      ∀ (X Y : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [TopologicalSpace Y]
        [T2Space Y] [CompactSpace Y] [MulAction (Multiplicative (ZMod L)) Y]
        [ContinuousConstSMul (Multiplicative (ZMod L)) Y] (aX : singularCochain X (ZMod L) 1)
        (q : C(Y, X)) (c : Y → ZMod L), IsCocycleCover aX q c → ∀ hc : IsCoveringMap q,
      (∀ (γ : Multiplicative (ZMod L)) y, q (γ • y) = q y) →
      (∀ (γ : Multiplicative (ZMod L)) y, c (γ • y) = γ.toAdd + c y) →
      ∀ (e₀ : C(P, X)), IsEmbedding e₀ → IsOpen (e₀ '' (range iN)ᶜ) →
      ∀ κP : P → ZMod L, (∀ e, aX (singularSimplexMap 1 e₀ e) = aP e • κ +
        (κP (toMap e (stdSimplex.vertex 1)) - κP (toMap e (stdSimplex.vertex 0)))) →
      ∀ (OX : singularChain X 4 → X → Prop) (hOX : IsOrientation OX),
      (∀ x ∉ range iN, OX (-singularChainPush 4 e₀ zP) (e₀ x)) →
      ∀ (q₀ q₁ : MonoidAlgebra ℚ (Multiplicative (ZMod L))), q₀.mapDomain (·⁻¹) = q₀ →
        q₁.mapDomain (·⁻¹) = q₁ →
      (∀ (U : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
        (C : LinearMap.BilinForm ℝ U) (τ : Representation ℝ (Multiplicative (ZMod L)) U),
        C.IsSymm → (∀ g x y, C (τ g x) (τ g y) = C x y) →
          LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
              (MonoidAlgebra.mapRingHom _ (Rat.castHom ℝ) q₀))) ⊤ =
            C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart
              (ZMod.toCircle (N := L)).toMonoidHom τ 0)) →
      (∀ (U : Type) [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
        (C : LinearMap.BilinForm ℝ U) (τ : Representation ℝ (Multiplicative (ZMod L)) U),
        C.IsSymm → (∀ g x y, C (τ g x) (τ g y) = C x y) →
          LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
              (MonoidAlgebra.mapRingHom _ (Rat.castHom ℝ) q₁))) ⊤ =
            C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart
              (ZMod.toCircle (N := L)).toMonoidHom τ 1)) →
      let B := Oriented.selfPairing (hOX.pullback hc.isLocalHomeomorph) (k := 2) rfl
      let ρ := cohomologyRep (Multiplicative (ZMod L)) Y 2
      let U := q ⁻¹' (e₀ '' (range iN)ᶜ)
      (B.weighted ρ q₀).signatureOn (classesIn U 2) = B.signatureOn (classesIn U 2) + 2 * s₁ ∧
        (B.weighted ρ q₁).signatureOn (classesIn U 2) =
          B.signatureOn (classesIn U 2) + 4 * sG ζ) :
    ∃ q : ℂ[T;T⁻¹], q ≠ 0 ∧ ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 →
      evalUnit (Circle.toUnits ζ) q ≠ 0 →
        hermitianSignature (A.map (evalUnit (Circle.toUnits ζ))) - r * sG ζ = sW - r * s₁ := by
  classical
  obtain ⟨s, hs, hev⟩ := exists_forall_evaluated hA
  have hT2 : (LaurentPolynomial.T 2 - 1 : ℂ[T;T⁻¹]) ≠ 0 := fun h => by
    have := congrArg (evalUnit (Units.mk0 (2 : ℂ) two_ne_zero)) h
    simp [evalUnit, LaurentPolynomial.eval₂_T] at this
    norm_num at this
  refine ⟨s * F * (LaurentPolynomial.T 2 - 1), mul_ne_zero (mul_ne_zero hs hF) hT2,
    fun L₀ ζ hL₀ hζL hne => ?_⟩
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hne
  obtain ⟨⟨hnes, hneF⟩, hne2⟩ := hne
  obtain ⟨φ, hφ, hspan, hval⟩ := hev ζ hnes
  set L := orderOf ζ with hLdef
  have : NeZero L := ⟨(orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨L₀, hL₀, hζL⟩)).ne'⟩
  obtain ⟨κ, hκ, hgen⟩ := exists_stdAddChar_eq_of_orderOf (L := L) rfl
  have hκ2 : ZMod.stdAddChar (κ + κ) ≠ (1 : ℂ) := by
    rw [AddChar.map_add_eq_mul, hκ]
    intro h
    apply hne2
    rw [map_sub, map_one, evalUnit, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
      zpow_two]
    exact sub_eq_zero.2 h
  rw [evalMultiplier_eq_charMultiplier_smul hκ ha] at hφ hspan hval
  obtain ⟨-, -, hz, -, hac, -⟩ := id hA
  -- the gluing and its cocycle
  obtain ⟨X, _, _, _, -, S, zX, hzX, -, hOX, hzl⟩ :=
    exists_gluedCopies hginj hgr hz hb hzb hP hi hib hzP hbP heP
  have haW : (fun e => (a e).2 • κ) ∈ singularCocyclesB ℤ W (ZMod L) 1 :=
    comp_mem_singularCocycles hac ((zmultiplesHom (ZMod L) κ).comp (AddMonoidHom.snd _ _))
  let sndP : C(Fin r × P, P) := ⟨Prod.snd, continuous_snd⟩
  have haR : (fun e => aP (singularSimplexMap 1 sndP e) • κ) ∈
      singularCocyclesB ℤ (Fin r × P) (ZMod L) 1 :=
    mem_singularCocycles_iff.2 (funext fun τ => by
      have h := congrFun (mem_singularCocycles_iff.1
        (singularCocycleMap ℤ ℤ 1 sndP ⟨aP, haP⟩).2) τ
      rw [coe_singularCocycleMap, singularCoboundary_apply_eq_sum] at h
      simp only [singularCochainMap_apply, Pi.zero_apply] at h
      have h' := congrArg (· • κ) h
      simp only [Finset.sum_smul, smul_assoc, zero_smul] at h'
      rwa [singularCoboundary_apply_eq_sum, Pi.zero_apply])
  obtain ⟨aX, haX, κW, κR, hleft, hright⟩ := exists_glued_cocycle S haW haR fun x γ => by
    obtain ⟨j, y⟩ := x
    let γ' : Path y y := γ.map continuous_snd
    have hfst : ∀ t, (γ t).1 = j := fun t => by
      have h := ((IsLocallyConstant.of_discrete (fun i : Fin r => i)).comp_continuous
        (continuous_fst.comp γ.continuous)).apply_eq_of_preconnectedSpace t 0
      simpa using h
    have e1 : singularSimplexMap 1 (familyMap g) (ofPath γ) =
        singularSimplexMap 1 (g j) (ofPath γ') := ext_toMap fun t => by
      simp [toMap_singularSimplexMap, toMap_ofPath, γ', hfst]
    have e2 : singularSimplexMap 1 sndP (singularSimplexMap 1
        ((ContinuousMap.id (Fin r)).prodMap iN) (ofPath γ)) =
        singularSimplexMap 1 iN (ofPath γ') := ext_toMap fun t => by
      simp [toMap_singularSimplexMap, toMap_ofPath, γ', sndP]
    show (a _).2 • κ = aP _ • κ
    rw [e1, e2, hagree]
  choose e he using S.exists_chart
  let csX : ChartedSpace (EuclideanSpace ℝ (Fin 4)) X :=
    { atlas := range e, chartAt := e, mem_chart_source := he,
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  have hXm := convexModel_manifold (M := X) (𝓡 4)
  have := locallyPathConnectedSpace_of_convexModel hXm
  -- the cover
  obtain ⟨Y, _, _, q, c₀, hq, hp, hbt₀⟩ :=
    exists_isCocycleCover haX (exists_primitive_near hXm haX)
  have hqm := hq.toMultiplicative
  have hc : IsCoveringMap q := hqm.isCoveringMap
  have : T2Space Y := hc.t2Space
  have : CompactSpace Y := hqm.compactSpace_of_finite
  have : ContinuousConstSMul (Multiplicative (ZMod L)) Y :=
    ⟨fun γ => hq.continuous_const_vadd γ.toAdd⟩
  have hqt : ∀ (γ : Multiplicative (ZMod L)) (y : Y), q (γ • y) = q y := fun γ y =>
    hq.apply_eq_iff_mem_orbit.2 ⟨γ.toAdd, rfl⟩
  have hbt : ∀ (γ : Multiplicative (ZMod L)) (y : Y), c₀ (γ • y) = γ.toAdd + c₀ y :=
    fun γ y => hbt₀ γ.toAdd y
  have hfree : ∀ (γ : Multiplicative (ZMod L)) (y : Y), γ • y = y → γ = 1 := fun γ y hy => by
    have h := hbt γ y
    rw [hy] at h
    exact Multiplicative.toAdd.injective (by simpa using h)
  set OX : singularChain X 4 → X → Prop := fun c x => HomologousRel {x}ᶜ c zX with hOXdef
  have hOY : IsOrientation (pullbackOrientation q OX) := hOX.pullback hc.isLocalHomeomorph
  have hgO : ∀ γ : Multiplicative (ZMod L), MapsOrientation ((Homeomorph.smul γ : Y ≃ₜ Y) :
      C(Y, Y)) (pullbackOrientation q OX) (pullbackOrientation q OX) := fun γ =>
    mapsOrientation_pullbackOrientation_of_comp_eq (Homeomorph.smul γ).injective
      (Homeomorph.smul γ).isOpenMap fun y => hqt γ y
  -- the character and the weights
  let χc : Multiplicative (ZMod L) →* Circle := (ZMod.toCircle (N := L)).toMonoidHom
  have hχc : ∀ γ : Multiplicative (ZMod L), (χc γ : ℂ) = ZMod.stdAddChar γ.toAdd := fun γ => rfl
  have hχinj : Injective χc := fun x y h => Multiplicative.toAdd.injective
    (ZMod.injective_stdAddChar (congrArg (fun u : Circle => (u : ℂ)) h))
  have hcard : 1 < Fintype.card (Multiplicative (ZMod L)) := by
    refine Fintype.one_lt_card_iff.2 ⟨1, Multiplicative.ofAdd κ, fun h => hκ2 ?_⟩
    rw [show κ = 0 from (congrArg Multiplicative.toAdd h).symm, add_zero, AddChar.map_zero_eq_one]
  obtain ⟨q₀, hu₀, he₀, hc₀, hq₀⟩ :=
    LinearMap.BilinForm.exists_weight_eigenPart χc hχinj (j := 0) Fintype.card_pos
  obtain ⟨q₁, hu₁, he₁, hc₁, hq₁⟩ :=
    LinearMap.BilinForm.exists_weight_eigenPart χc hχinj (j := 1) hcard
  rw [MonoidAlgebra.eigenMultiplicity_zero] at hc₀
  rw [show MonoidAlgebra.eigenMultiplicity χc 1 = 2 from if_neg fun h => hκ2 (by
    have h1 := h (Multiplicative.ofAdd κ)
    rwa [hχc, mul_one, _root_.sq, ← AddChar.map_add_eq_mul] at h1)] at hc₁
  -- the pieces
  have hBset : S.seam.Bᶜ = S.eA '' ((𝓡∂ 4).boundary W)ᶜ := by
    rw [compl_seamB, ← hgr]
    rfl
  obtain ⟨hAset, hAopen, hAdisj⟩ := compl_seamA_copies S
  have hAm : (A.map (evalUnit (Circle.toUnits ζ))).IsHermitian :=
    Knot.IsTwistedIntersectionMatrix.isHermitian_map_eval
      (Knot.IsTwistedIntersectionMatrix.isHermitian hA.2.2.1.2.1 hA.2.2.2) ζ
  obtain ⟨hl₀, hl₁⟩ := signatureOn_copy hginj hgr hz hsW hp hc hqt hbt S.isEmbedding_eA
    (by rw [← hBset]; exact S.seam.isClosed_B.isOpen_compl) (a₁ := fun e => (a e).2 • κ) κW
    hleft hOX hzl χc hχc hκ2 hAm φ hφ hspan hval he₀ he₁ hq₀ hq₁
  have hr := fun j : Fin r => hcap L κ ζ hκ hgen hκ2 hneF X Y aX q c₀ hp hc hqt hbt
    (S.eB.comp (copyIncl r P j))
    (S.isEmbedding_eB.comp (isOpenEmbedding_copyIncl j).isEmbedding) (hAopen j)
    (fun x => κR (j, x)) (fun e => by
      rw [singularSimplexMap_comp, hright]
      have hsnd : singularSimplexMap 1 sndP (singularSimplexMap 1 (copyIncl r P j) e) = e :=
        ext_toMap fun t => by simp [toMap_singularSimplexMap, sndP, copyIncl]
      rw [hsnd]
      simp [toMap_singularSimplexMap, copyIncl])
    OX hOX (fun x hx => ?_) q₀ q₁ he₀ he₁ hq₀ hq₁
  swap
  · have hne : S.eB (j, x) ∉ range S.seam.mid := by
      rw [← S.eB_comp]
      rintro ⟨⟨i, y⟩, hy⟩
      exact hx ⟨y, congrArg Prod.snd (S.isEmbedding_eB.injective hy)⟩
    have havoid : ∀ w, S.eA w ≠ S.eB (j, x) := fun w h => hne <| by
      rw [← S.seam.inter_eq, ← S.range_eA, ← S.range_eB]
      exact ⟨⟨w, h⟩, mem_range_self _⟩
    show HomologousRel {S.eB (j, x)}ᶜ (-singularChainPush 4 (S.eB.comp (copyIncl r P j)) zP) zX
    refine HomologousRel.of_sub (HomologousRel.of_mem ?_)
    rw [hzX, copiesChain, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    simp only [map_sub, map_add, map_sum, ← singularChainPush_comp]
    rw [show ∀ A B C D E : singularChain X 4, A - B - (C + D - E) - -D = A - B - C + E from
      fun A B C D E => by abel]
    refine add_mem (sub_mem (sub_mem ?_ ?_) ?_) ?_
    · exact singularChainPush_mem_singularChainsIn_of_forall 4 _ havoid _
    · exact singularChainPush_mem_singularChainsIn_of_forall 4 _ havoid _
    · exact Submodule.sum_mem _ fun i hij => singularChainPush_mem_singularChainsIn_of_forall
        (T := {S.eB (j, x)}ᶜ) 4 (S.eB.comp (copyIncl r P i))
        (fun w h => Finset.ne_of_mem_erase hij
          (congrArg Prod.fst (S.isEmbedding_eB.injective h))) _
    · refine singularChainPush_mem_singularChainsIn (T := {S.eB (j, x)}ᶜ) 4 S.eB ?_
        (copiesChain_mem hbP)
      rintro ⟨i, w⟩ ⟨-, hw⟩ h
      exact hx (hib ▸ (show w = x from congrArg Prod.snd (S.isEmbedding_eB.injective h)) ▸ hw)
  set B := Oriented.selfPairing hOY (k := 2) rfl
  set ρ := cohomologyRep (Multiplicative (ZMod L)) Y 2
  have hcut : ∀ w : MonoidAlgebra ℚ (Multiplicative (ZMod L)), IsUnit w →
      w.mapDomain (·⁻¹) = w → (B.weighted ρ w).signatureOn ⊤ =
        (B.weighted ρ w).signatureOn (classesIn (q ⁻¹' (S.eA '' ((𝓡∂ 4).boundary W)ᶜ)) 2) +
          ∑ j, (B.weighted ρ w).signatureOn
            (classesIn (q ⁻¹' (S.eB.comp (copyIncl r P j) '' (range iN)ᶜ)) 2) := fun w hu hw => by
    rw [signatureOn_weighted_of_seam S.seam q (fun x _ => hc x) hqt hOY hgO hu hw, hBset, hAset,
      preimage_iUnion, signatureOn_weighted_classesIn_iUnion hOY hgO hw
        (fun j => (hAopen j).preimage q.continuous) (fun i j hij => (hAdisj hij).preimage q)
        fun j a => smul_preimage_of_invariant hqt a _]
  have hone := hcut 1 isUnit_one (by simp [MonoidAlgebra.one_def])
  rw [LinearMap.BilinForm.weighted_one] at hone
  have hA₀ := card_mul_signatureOn_weighted_of_free hχinj hOY hgO hfree he₀
  have hA₁ := card_mul_signatureOn_weighted_of_free hχinj hOY hgO hfree he₁
  rw [hc₀, hcut _ hu₀ he₀, hl₀, Finset.sum_congr rfl fun j _ => (hr j).1] at hA₀
  rw [hc₁, hcut _ hu₁ he₁, hl₁, Finset.sum_congr rfl fun j _ => (hr j).2] at hA₁
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hA₀ hA₁
  have hLne : (4 * Fintype.card (Multiplicative (ZMod L)) : ℤ) ≠ 0 := by positivity
  refine mul_left_cancel₀ hLne ?_
  push_cast at hA₀ hA₁ ⊢
  linear_combination 2 * hA₀ - hA₁ + (Fintype.card (Multiplicative (ZMod L)) : ℤ) * hone

end FarTopology.CG

end
