import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.Knot.SplitUnionProjection
import Canon.Other.Proofs.Lemmas.Knot.TwistedUnknotDiagram
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A diagram of a blow-up

The circle that a blow-up adds shrinks, leaves the other components along a ray that misses them
and expands again far away, where its shadow is apart from theirs. So some diagram of the blown-up
link is the split union of one of the link and a curl.

## Main results

* `Canon.SpatialFramedLink.IsUnitCircleAdded.exists_join`
* `Canon.SpatialFramedLink.join_isIsotopic_join_moved`
* `Canon.SpatialFramedLink.IsUnitCircleAdded.exists_split_of_representsFramed`
-/

noncomputable section

open scoped ContDiff
open Function Set Metric Filter

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Every component of a projection has a point that is no double point. -/
theorem LinkDiagram.IsProjectionOf.exists_simple_point {D : LinkDiagram} {L : Link}
    (hD : D.IsProjectionOf L) (i : Fin L.numComponents) :
    ∃ t₀, ∀ s, L.shadow i s = L.shadow i t₀ → ∃ k : ℤ, s = t₀ + k := by
  obtain ⟨-, f, -, hrange, -⟩ := hD
  obtain ⟨t₀, ht, hnot⟩ := (Ico_infinite (zero_lt_one : (0 : ℝ) < 1)).exists_notMem_finite
    ((finite_range f).image Prod.snd)
  refine ⟨t₀, fun s hs => ?_⟩
  by_contra hne
  refine hnot ⟨(i, t₀), (hrange _).2 ⟨ht, ⟨(i, Int.fract s), ⟨Int.fract_nonneg s,
    Int.fract_lt_one s⟩, ?_, ?_⟩⟩, rfl⟩
  · rintro ⟨-, k, hk⟩
    refine hne ⟨⌊s⌋ - k, ?_⟩
    have := Int.fract_add_floor s
    push_cast
    linarith [show t₀ = Int.fract s + k from hk]
  · show L.shadow i (Int.fract s) = L.shadow i t₀
    rw [← hs, ← Link.shadow_add_int L i (Int.fract s) ⌊s⌋, Int.fract_add_floor]

namespace SpatialFramedLink

open CircleFraming

/-- A knot framed `n` on the standard circle is drawn by every diagram that draws another one. -/
private theorem representsFramed_circle {U P : SpatialFramedLink} {D : LinkDiagram}
    (hU : U.toLink = Link.unlink 1) (hP : P.toLink = Link.unlink 1)
    (hn : ∀ i j, U.framingNumber i = P.framingNumber j) (hD : D.RepresentsFramed P) :
    D.RepresentsFramed U := by
  obtain ⟨C, hC, hiso⟩ := hD
  obtain ⟨e, he⟩ := hiso.exists_framingNumber_eq
  refine ⟨C, hC, (isIsotopic_blackboard_of_framingNumber_eq hC.1.immersed ?_
    hC.exists_simple_point fun i j => ?_).symm⟩
  · rw [hU, ← hP]
    exact hiso.toLink.symm
  · rw [← he j]
    exact hn i (e j)

lemma moved_one_zero (F : SpatialFramedLink) :
    F.moved one_ne_zero (0 : E) = F := by
  obtain ⟨⟨n, c, _, _, _, _⟩, w, _⟩ := F
  exact mk_congr (fun i t => by simp) (fun _ _ => rfl) ..

lemma join_congr_left {F F' G : SpatialFramedLink} (h : F = F') (h₁ : F.IsApart G)
    (h₂ : F'.IsApart G) : F.join G h₁ = F'.join G h₂ := by
  subst h; rfl

lemma join_congr_right {F G G' : SpatialFramedLink} (h : G = G') (h₁ : F.IsApart G)
    (h₂ : F.IsApart G') : F.join G h₁ = F.join G' h₂ := by
  subst h; rfl

private lemma moved_congr {F : SpatialFramedLink} {a b : ℝ} {c d : E} (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : a = b) (h₂ : c = d) : F.moved ha c = F.moved hb d := by
  subst h₁ h₂; rfl

/-- The framing numbers of the right half of a split link. -/
lemma framingNumber_join_right {F G : SpatialFramedLink} (h : F.IsApart G)
    (i : Fin G.numComponents) :
    (F.join G h).framingNumber (Fin.natAdd F.numComponents i) = G.framingNumber i := by
  have hp : (F.join G h).pushOff (Fin.natAdd F.numComponents i) = G.pushOff i :=
    funext₂ fun ε t => by simp [pushOff]
  simp only [framingNumber, hp, join_curve_right]

/-- The framing numbers of the left half of a split link. -/
lemma framingNumber_join_left {F G : SpatialFramedLink} (h : F.IsApart G)
    (i : Fin F.numComponents) :
    (F.join G h).framingNumber (Fin.castAdd G.numComponents i) = F.framingNumber i := by
  have hp : (F.join G h).pushOff (Fin.castAdd G.numComponents i) = F.pushOff i :=
    funext₂ fun ε t => by simp [pushOff]
  simp only [framingNumber, hp, join_curve_left]

private lemma framingNumber_eq_of_isIsotopicVia {F G : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (h : F.IsIsotopicVia G e)
    (i : Fin F.numComponents) : G.framingNumber (e i) = F.framingNumber i :=
  let ⟨ψ, g, H, K⟩ := h
  framingNumber_eq_of_isotopy e ψ g H K i

private lemma horizontalCircle_smooth :
    ContDiff ℝ ∞ HopfPair.horizontalCircle ∧ (∀ t, deriv HopfPair.horizontalCircle t ≠ 0) ∧
      ∀ s t, HopfPair.horizontalCircle s = HopfPair.horizontalCircle t → ∃ k : ℤ, t = s + k := by
  have e := curve_unlink_one ⟨0, Nat.zero_lt_one⟩
  exact ⟨e ▸ (Link.unlink 1).smooth _, fun t => e ▸ (Link.unlink 1).deriv_ne_zero _ t,
    fun s t h => ((Link.unlink 1).eq_imp _ _ s t (e.symm ▸ h)).2⟩

/-- A framed link with a component on the standard circle is the union of the others and that
circle. -/
private theorem exists_isIsotopicVia_join {A B : SpatialFramedLink}
    (e : Option (Fin A.numComponents) ≃ Fin B.numComponents) (g : CircleReparam)
    (hj : ∀ t, B.curve (e none) t = HopfPair.horizontalCircle (g.toFun t))
    (hc : ∀ k, B.curve (e (some k)) = A.curve k)
    (hw : ∀ k, B.framing (e (some k)) = A.framing k) (hout : ∀ k t, 2 < ‖A.curve k t‖) :
    ∃ (U : SpatialFramedLink) (hap : A.IsApart U)
      (ε : Fin B.numComponents ≃ Fin (A.join U hap).numComponents),
      U.toLink = Link.unlink 1 ∧ B.IsIsotopicVia (A.join U hap) ε ∧
      ∀ i, U.framingNumber i = B.framingNumber (e none) := by
  classical
  obtain ⟨hsm, -, -⟩ := horizontalCircle_smooth
  let w : ℝ → E := fun t => B.framing (e none) (g.symm.toFun t)
  have hwf : IsFraming HopfPair.horizontalCircle w := by
    have h1 := (B.isFraming (e none)).comp (h := g.symm.toFun) g.symm.smooth
      (fun t => ⟨1, by simp [g.symm.map_add_one]⟩) (B.smooth (e none))
    have e1 : B.curve (e none) ∘ g.symm.toFun = HopfPair.horizontalCircle := funext fun t => by
      simp [hj, CircleReparam.symm, CircleReparam.toFun_symm]
    exact e1 ▸ h1
  let U : SpatialFramedLink := ⟨Link.unlink 1, fun _ => w, fun i => curve_unlink_one i ▸ hwf⟩
  have hU : ∀ i, U.curve i = HopfPair.horizontalCircle := curve_unlink_one
  have hap : A.IsApart U := fun i j' s t h' => by
    have h2 := hout i s
    rw [h', hU, HopfPair.horizontalCircle, EuclideanSpace.norm_eq, Fin.sum_univ_three] at h2
    simp [sq_abs] at h2
  have hid : ∀ t, g.symm.toFun (g.toFun t) = t := fun t => by
    simp [CircleReparam.symm, CircleReparam.toOrderIso]
  have hwid : (fun t => w (g.toFun t)) = B.framing (e none) := funext fun t => by simp [w, hid]
  let oe : Option (Fin A.numComponents) ≃ Fin (A.numComponents + 1) :=
    finSuccEquivLast.symm
  let ε : Fin B.numComponents ≃ Fin (A.join U hap).numComponents := e.symm.trans oe
  have hen : ε (e none) = Fin.natAdd A.numComponents (0 : Fin 1) :=
    (congrArg oe (e.symm_apply_apply none)).trans (by simp [oe, finSuccEquivLast_symm_none]; rfl)
  have hes : ∀ k, ε (e (some k)) = Fin.castAdd 1 k := fun k =>
    (congrArg oe (e.symm_apply_apply (some k))).trans
      (by simp [oe, finSuccEquivLast_symm_some]; rfl)
  let gs : Fin B.numComponents → CircleReparam := fun i => if i = e none then g else .id
  have hgn : gs (e none) = g := if_pos rfl
  have hgk : ∀ k, gs (e (some k)) = .id := fun k =>
    if_neg (e.injective.ne (Option.some_ne_none k))
  have hiso : B.IsIsotopicVia (A.join U hap) ε := by
    refine ⟨.refl, gs, fun i t => ?_, fun i => ?_⟩
    · obtain ⟨o, rfl⟩ := e.surjective i
      cases o with
      | none =>
        erw [hen, hgn, join_curve_right, hU]
        exact hj t
      | some k =>
        erw [hes, hgk, join_curve_left]
        exact congrFun (hc k) t
    · obtain ⟨o, rfl⟩ := e.surjective i
      simp only [AmbientIsotopy.refl, fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq]
      cases o with
      | none =>
        erw [hen, hgn, join_curve_right, join_framing_right, hU]
        have h1 := (B.isFraming (e none)).homotopic_refl
        rw [funext hj] at h1
        exact (congrArg (AreFramingsHomotopic _ _) hwid).mpr h1
      | some k =>
        erw [hes, hgk, join_curve_left, join_framing_left, hw]
        exact (A.isFraming k).homotopic_refl
  refine ⟨U, hap, ε, rfl, hiso, fun i => ?_⟩
  have h := framingNumber_eq_of_isIsotopicVia hiso (e none)
  erw [hen, framingNumber_join_right hap] at h
  change Fin 1 at i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact h

/-- The link of a blow-up is that of the added circle, set beside the others. -/
theorem IsUnitCircleAdded.exists_join {A B : SpatialFramedLink} (h : A.IsUnitCircleAdded B) :
    ∃ (U : SpatialFramedLink) (hap : A.IsApart U), U.toLink = Link.unlink 1 ∧
      ((∀ i, U.framingNumber i = 1) ∨ (∀ i, U.framingNumber i = -1)) ∧
      (∀ k t, 2 < ‖A.curve k t‖) ∧ B.IsIsotopicUnoriented (A.join U hap) := by
  classical
  obtain ⟨e, hK, hf, hk⟩ := h
  obtain ⟨hsm, hd, hi⟩ := horizontalCircle_smooth
  obtain ⟨r, g, hg⟩ := exists_circleReparam (B.smooth (e none)) hsm (B.periodic _)
    HopfPair.periodic_horizontalCircle (B.deriv_ne_zero _) hd
    (fun s t h => (B.eq_imp _ _ s t h).2) hi
    (by rw [hK, SurgeryExamples.range_horizontalCircle]; rfl)
  let r' : Fin B.numComponents → Bool := fun i => if i = e none then r else false
  have hne : ∀ k, r' (e (some k)) = false := fun k =>
    if_neg (e.injective.ne (Option.some_ne_none k))
  obtain ⟨U, hap, ε, hU, hiso, hnum⟩ := exists_isIsotopicVia_join (B := B.reverseComponents r') e g
    (fun t => by
      rw [← hg]
      show (if r' (e none) then B.curve (e none) (-t) else B.curve (e none) t) = _
      simp only [r', if_true]
      cases r <;> rfl)
    (fun k => funext fun t => by
      show (if r' (e (some k)) then _ else B.curve (e (some k)) t) = _
      simp [hne k, (hk k).1])
    (fun k => funext fun t => by
      show (if r' (e (some k)) then _ else B.framing (e (some k)) t) = _
      simp [hne k, (hk k).2.1])
    fun k => (hk k).2.2
  refine ⟨U, hap, hU, ?_, fun k => (hk k).2.2, r', ε, hiso⟩
  have hrev : (B.reverseComponents r').framingNumber (e none) = B.framingNumber (e none) :=
    B.framingNumber_reverseComponents r' _
  exact hf.imp (fun hf i => ((hnum i).trans hrev).trans hf)
    fun hf i => ((hnum i).trans hrev).trans hf

/-- Any open set of directions has one whose line through the origin misses a link that keeps
off the origin. -/
theorem exists_line_avoiding {A : SpatialFramedLink} (hout : ∀ k t, 2 < ‖A.curve k t‖) {O : Set E}
    (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ v ∈ O, ∀ (x : ℝ) k t, A.curve k t ≠ x • v := by
  have hd : Dense (⋃ k, range fun z : ℝ × ℝ => z.2 • A.curve k z.1)ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun k => ?_) (show (2 : ENNReal) < _ by simp; norm_num)
    refine le_trans (ContDiff.dimH_range_le ?_) (le_of_eq (by simp))
    exact contDiff_snd.smul (((A.smooth k).of_le (by simp)).comp contDiff_fst)
  obtain ⟨v, hv, hv0⟩ := hd.exists_mem_open hO hne
  refine ⟨v, hv0, fun x k t hx => hv (mem_iUnion.2 ⟨k, (t, x⁻¹), ?_⟩)⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · have := hout k t
    rw [hx, zero_smul, norm_zero] at this
    norm_num at this
  · simp [hx, smul_smul, hx0]

/-- The union of two blackboard framed links with shadows apart is drawn by the split union of
their diagrams. -/
theorem representsFramed_disjointUnion {D D' : LinkDiagram} {L L' : Link} (c : E)
    (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L')
    (hap : (L.blackboard hD.1.immersed).IsApart
      ((L'.blackboard hD'.1.immersed).moved one_ne_zero c))
    (hsep : ∀ i j s t, L.curve i s 0 ≠ c 0 + L'.curve j t 0) :
    (D.disjointUnion D').RepresentsFramed
      ((L.blackboard hD.1.immersed).join ((L'.blackboard hD'.1.immersed).moved one_ne_zero c)
        hap) := by
  set F := L.blackboard hD.1.immersed
  set G := (L'.blackboard hD'.1.immersed).moved one_ne_zero c
  have hG : D'.IsProjectionOf G.toLink :=
    hD'.of_curve_eq_add (Equiv.refl _) c fun i t => by simp [G, moved, Link.blackboard]; rfl
  have hU : (D.disjointUnion D').IsProjectionOf (F.join G hap).toLink :=
    LinkDiagram.IsProjectionOf.disjointUnion hD hG finSumFinEquiv
      (fun i => join_curve_left hap i) (fun j => join_curve_right hap j)
      fun i j s t h => hsep i j s t <| by
        simpa [Link.shadow, G, moved, Link.blackboard] using congrArg Prod.fst h
  refine ⟨(F.join G hap).toLink, hU, Equiv.refl _, .refl, fun _ => .id, fun _ _ => rfl,
    fun i => ?_⟩
  have hfr : (F.join G hap).framing i = blackboardField ((F.join G hap).curve i) := by
    change Fin (F.numComponents + G.numComponents) at i
    induction i using Fin.addCases with
    | left k => rw [join_curve_left, join_framing_left]; rfl
    | right k =>
      rw [join_curve_right, join_framing_right]
      funext t
      simp [G, moved, Link.blackboard, blackboardField, deriv_const_add]
  simp only [AmbientIsotopy.refl, CircleReparam.id, fderiv_fun_id, ContinuousLinearMap.coe_id',
    id_eq]
  show AreFramingsHomotopic ((F.join G hap).curve i) (blackboardField ((F.join G hap).curve i))
    ((F.join G hap).framing i)
  rw [← hfr]
  exact ((F.join G hap).isFraming i).homotopic_refl

/-- A unit circle among components outside the ball of radius two shrinks, leaves along a segment
that misses them and grows again at the far end. -/
theorem join_isIsotopic_join_moved {A U : SpatialFramedLink} (hap : A.IsApart U)
    (hcirc : ∀ i t, ‖U.curve i t‖ = 1) (hout : ∀ k t, 2 < ‖A.curve k t‖) {c : E}
    (hseg : ∀ x ∈ Icc (0 : ℝ) 1, ∀ k t, A.curve k t ≠ x • c) {R : ℝ}
    (hR : ∀ k t, ‖A.curve k t‖ ≤ R) (hc : R + 1 < ‖c‖) :
    ∃ h : A.IsApart (U.moved one_ne_zero c),
      (A.join U hap).IsIsotopic (A.join (U.moved one_ne_zero c) h) := by
  have hfar : ∀ (x : E) (a : ℝ), 0 ≤ a → a ≤ 1 → ‖x‖ ≤ 1 → ∀ k t, A.curve k t ≠ c + a • x := by
    intro x a ha ha' hx k t e
    have h2 : ‖a • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      exact mul_le_one₀ ha' (norm_nonneg _) hx
    have h3 := norm_sub_le_norm_add c (a • x)
    have h4 := hR k t
    rw [e] at h4
    linarith
  have hapc : A.IsApart (U.moved one_ne_zero c) := fun i j s t e =>
    hfar (U.curve j t) 1 zero_le_one le_rfl (hcirc j t).le i s e
  -- room round the way out
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y : E, ‖y‖ ≤ δ → ∀ k t,
      A.curve k t ≠ x • c + y := by
    have hdis : Disjoint ((fun x : ℝ => x • c) '' Icc 0 1) A.toLink.image :=
      Set.disjoint_left.2 fun p ⟨x, hx', hx⟩ hp => by
        obtain ⟨k, t, ht⟩ := mem_iUnion.1 hp
        exact hseg x hx' k t (ht.trans hx.symm)
    obtain ⟨δ, hδ, hth⟩ := hdis.exists_thickenings
      (isCompact_Icc.image (continuous_id.smul continuous_const))
      A.toLink.isCompact_image.isClosed
    refine ⟨δ / 2, half_pos hδ, fun x hx y hy k t he => ?_⟩
    refine Set.disjoint_left.1 hth (mem_thickening_iff.2 ⟨x • c, mem_image_of_mem _ hx, ?_⟩)
      (self_subset_thickening hδ _ (mem_iUnion.2 ⟨k, t, he⟩))
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith
  set a₀ := min δ (1 / 2) with ha₀
  have ha₀0 : 0 < a₀ := lt_min hδ (by norm_num)
  set σ := Real.smoothTransition
  have hσ : ∀ u, 0 ≤ σ u ∧ σ u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let shr : ℝ → ℝ := fun u => 1 + σ u * (a₀ - 1)
  have hshr : ∀ u, 0 < shr u ∧ shr u ≤ 1 := fun u => by
    have := hσ u
    constructor <;> simp only [shr] <;> nlinarith [min_le_right δ (1 / 2 : ℝ)]
  have hshrS : ContDiff ℝ ∞ shr :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  -- it shrinks
  have ap₁ : ∀ u, A.IsApart (U.moved (hshr u).1.ne' (0 : E)) := fun u i j s t e => by
    have h2 := hout i s
    have h3 : ‖(U.moved (hshr u).1.ne' (0 : E)).curve j t‖ = shr u := by
      show ‖(0 : E) + shr u • U.curve j t‖ = _
      erw [zero_add, norm_smul, hcirc, mul_one, Real.norm_eq_abs, abs_of_pos (hshr u).1]
    rw [e, h3] at h2
    linarith [(hshr u).2]
  -- it moves out
  have ap₂ : ∀ u, A.IsApart (U.moved ha₀0.ne' (σ u • c)) := fun u i j s t e => by
    refine hδd (σ u) ⟨(hσ u).1, (hσ u).2⟩ (a₀ • U.curve j t) ?_ i s e
    show ‖a₀ • U.curve j t‖ ≤ δ
    erw [norm_smul, hcirc, mul_one, Real.norm_eq_abs, abs_of_pos ha₀0]
    exact min_le_left _ _
  -- it expands
  have ap₃ : ∀ u, A.IsApart (U.moved (hshr (1 - u)).1.ne' c) := fun u i j s t e =>
    hfar (U.curve j t) (shr (1 - u)) (hshr _).1.le (hshr _).2 (hcirc j t).le i s e
  have s₁ := join_moved_isIsotopic (fun u => (hshr u).1.ne') hshrS contDiff_const ap₁
  have s₂ := join_moved_isIsotopic (c := fun u => σ u • c) (fun _ => ha₀0.ne') contDiff_const
    (Real.smoothTransition.contDiff.smul contDiff_const) ap₂
  have s₃ := join_moved_isIsotopic (fun u => (hshr (1 - u)).1.ne')
    (hshrS.comp (contDiff_const.sub contDiff_id)) contDiff_const ap₃
  rw [join_congr_right (moved_congr _ one_ne_zero (by simp [shr, hσ0]) rfl) (ap₁ 0)
      (by rw [moved_one_zero]; exact hap),
    join_congr_right (moved_one_zero U) _ hap] at s₁
  rw [join_congr_right (moved_congr _ (hshr 1).1.ne' (by simp [shr, hσ1]) (by simp [hσ0]))
      (ap₂ 0) (ap₁ 1)] at s₂
  rw [join_congr_right (moved_congr _ ha₀0.ne' (by simp [shr, hσ1]) (by simp [hσ1]))
      (ap₃ 0) (ap₂ 1),
    join_congr_right (moved_congr _ one_ne_zero (by simp [shr, hσ0]) rfl) (ap₃ 1) hapc] at s₃
  exact ⟨hapc, (s₁.trans s₂).trans s₃⟩

/-- A blow-up is drawn by the split union of any diagram of the link and a curl. -/
theorem IsUnitCircleAdded.exists_split_of_representsFramed {A B : SpatialFramedLink}
    (h : A.IsUnitCircleAdded B) {D : LinkDiagram} (hDA : D.RepresentsFramed A) :
    ∃ (C : LinkDiagram) (B' : SpatialFramedLink),
      (C = LinkDiagram.curl ∨ C = LinkDiagram.curl.mirror) ∧ B.IsIsotopicUnoriented B' ∧
      (D.disjointUnion C).RepresentsFramed B' := by
  obtain ⟨U, hap, hUL, hn, hout, hB⟩ := h.exists_join
  obtain ⟨C, hC, hCU⟩ : ∃ C : LinkDiagram, (C = LinkDiagram.curl ∨ C = LinkDiagram.curl.mirror) ∧
      C.RepresentsFramed U := by
    rcases hn with hn | hn
    · exact ⟨_, .inl rfl, representsFramed_circle hUL rfl (fun i j => by
        rw [hn, framingNumber_plusUnknot]) KnotExample.curl_representsFramed_plusUnknot⟩
    · exact ⟨_, .inr rfl, representsFramed_circle hUL rfl (fun i j => by
        rw [hn, framingNumber_twistedUnknot]) KnotExample.curlMirror_representsFramed_twistedUnknot⟩
  refine ⟨C, A.join U hap, hC, hB, ?_⟩
  obtain ⟨L, hD, hA⟩ := hDA
  obtain ⟨L', hC', hU⟩ := hCU
  obtain ⟨R₁, hA1, hL1, hjA⟩ := hA.symm.exists_join
  obtain ⟨R₂, hU2, hL2, hjU⟩ := hU.symm.exists_join
  obtain ⟨v, hv, hray⟩ := exists_line_avoiding hout
    (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))
    (⟨EuclideanSpace.single 0 1, by simp⟩ :
      {v : E | (0 : ℝ) < EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) v}.Nonempty)
  change 0 < v 0 at hv
  have hcirc : ∀ i t, ‖U.curve i t‖ = 1 := fun i t => by
    suffices key : ∀ M : Link, M = Link.unlink 1 → ∀ j s, ‖M.curve j s‖ = 1 from key _ hUL i t
    rintro M rfl j s
    rw [curve_unlink_one, HopfPair.horizontalCircle, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [sq_abs]
  set S := max R₁ 0 + max R₂ 0 + 1 with hS
  have hSR : R₁ + R₂ < S ∧ R₁ + 1 ≤ S ∧ R₂ < S ∧ R₁ < S := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hS] <;>
      linarith [le_max_left R₁ 0, le_max_right R₁ 0, le_max_left R₂ 0, le_max_right R₂ 0]
  set T := (S + 1) / v 0 with hT
  set c := T • v with hc
  have hc0 : c 0 = S + 1 := by simp [hc, hT, div_mul_cancel₀ _ hv.ne']
  -- far from the link
  have hfar : R₁ + 1 < ‖c‖ := by
    have h1 : ‖c‖ ≥ S + 1 := hc0 ▸ (le_abs_self _).trans (by
      simpa using PiLp.norm_apply_le (p := 2) c 0)
    linarith [hSR.2.1]
  obtain ⟨_, chain⟩ := join_isIsotopic_join_moved hap hcirc hout
    (fun x _ k t => by rw [hc, smul_smul]; exact hray _ k t) hA1 hfar
  -- the rest of the link moves
  set F := L.blackboard hD.1.immersed
  set G := L'.blackboard hC'.1.immersed
  set Uc := U.moved one_ne_zero c
  have hUc : ∀ j t, R₁ < ‖Uc.curve j t - 0‖ := fun j t => by
    have h3 := norm_sub_le_norm_add c (U.curve j t)
    have h4 := hcirc j t
    simp only [Uc, moved, one_smul, sub_zero]
    linarith
  have q₁ : (A.moved one_ne_zero (0 : E)).IsApart Uc := fun i j s t e =>
    absurd (hA1 i s) (not_le.2 (by
      have := hUc j t
      rw [← e] at this
      simpa [moved] using this))
  have q₂ : (F.moved one_ne_zero (0 : E)).IsApart Uc := fun i j s t e =>
    absurd (hL1 i s) (not_le.2 (by
      have := hUc j t
      rw [← e] at this
      simpa [moved] using this))
  have m₁ := hjA 0 Uc hUc q₁ q₂
  rw [join_congr_left (moved_one_zero A) q₁ (moved_one_zero A ▸ q₁),
    join_congr_left (moved_one_zero F) q₂ (moved_one_zero F ▸ q₂)] at m₁
  -- the circle becomes a curl
  have hLc : ∀ i s, R₂ < ‖F.curve i s - c‖ := fun i s => by
    have h1 : |(F.curve i s - c) 0| ≤ ‖F.curve i s - c‖ := by
      simpa using PiLp.norm_apply_le (p := 2) (F.curve i s - c) 0
    have h2 : |F.curve i s 0| ≤ R₁ := le_trans (by
      simpa using PiLp.norm_apply_le (p := 2) (F.curve i s) 0) (hL1 i s)
    have h3 : (F.curve i s - c) 0 = F.curve i s 0 - (S + 1) := by simp [hc0]
    linarith [neg_abs_le ((F.curve i s - c) 0), le_abs_self (F.curve i s 0), hSR.1]
  have q₃ : Uc.IsApart F := fun i j s t e => absurd (hU2 i s) (not_le.2 (by
    have := hLc j t
    rw [← e] at this
    simpa [Uc, moved] using this))
  have q₄ : (G.moved one_ne_zero c).IsApart F := fun i j s t e => absurd (hL2 i s) (not_le.2 (by
    have := hLc j t
    rw [← e] at this
    simpa [moved] using this))
  have m₂ := hjU c F hLc q₃ q₄
  have hsep : ∀ i j s t, L.curve i s 0 ≠ c 0 + L'.curve j t 0 := fun i j s t e => by
    have h1 : |L.curve i s 0| ≤ R₁ := le_trans (b := ‖L.curve i s‖) (by
      simpa using PiLp.norm_apply_le (p := 2) (L.curve i s) 0) (hL1 i s)
    have h2 : |L'.curve j t 0| ≤ R₂ := le_trans (b := ‖L'.curve j t‖) (by
      simpa using PiLp.norm_apply_le (p := 2) (L'.curve j t) 0) (hL2 j t)
    rw [e, hc0] at h1
    linarith [abs_le.1 h1, abs_le.1 h2, hSR.1]
  refine (representsFramed_disjointUnion c hD hC' q₄.symm hsep).of_isIsotopic ?_
  exact ((((chain.trans m₁).trans (join_isIsotopic_comm _)).trans m₂).trans
    (join_isIsotopic_comm _)).symm

/-- A blow-up is drawn by the split union of a diagram of the link and a curl. -/
theorem IsUnitCircleAdded.exists_split {A B : SpatialFramedLink} (h : A.IsUnitCircleAdded B) :
    ∃ (D C : LinkDiagram) (B' : SpatialFramedLink), D.RepresentsFramed A ∧
      (C = LinkDiagram.curl ∨ C = LinkDiagram.curl.mirror) ∧ B.IsIsotopicUnoriented B' ∧
      (D.disjointUnion C).RepresentsFramed B' := by
  obtain ⟨D, hD⟩ := A.exists_representsFramed
  obtain ⟨C, B', hC, hB, hU⟩ := h.exists_split_of_representsFramed hD
  exact ⟨D, C, B', hD, hC, hB, hU⟩

end SpatialFramedLink

end Canon

end
