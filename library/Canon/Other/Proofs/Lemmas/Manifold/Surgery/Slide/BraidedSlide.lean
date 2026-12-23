import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Word
import Canon.Other.Proofs.Lemmas.Braid.Closure.DeleteLetterLabels
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveSegment
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage
import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.SmoothingWrithe
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BraidedCable
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.BraidedCorners
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteTransfer

/-!
# A slide on a closed braid

A link drawn by a closed word, the component slid over framed by the blackboard, and slid at the
crossing of one of the letters is drawn, up to the directions of its components, by the block
cable of the word with one letter of the grid of that crossing deleted, two strands in the blocks
of the component slid over, and one framing turn more on the slid component. The other framings
differ from those of the blackboard as before the slide.

When the slide keeps components and directions, the components of the cable correspond to those
before the slide, the second strand in the blocks of the component slid over belonging to the slid
one, and the letter deleted is the first of its grid.

## Main results

* `Canon.SpatialFramedLink.CrossingSite.eventually_exists_componentEquiv_blockCable`,
  `Canon.SpatialFramedLink.CrossingSite.exists_componentEquiv_blockCable_of_isOrientedSlideAt`,
  `Canon.SpatialFramedLink.CrossingSite.exists_word_of_isOrientedSlideAt`: keeping components and
  directions.
* `Canon.SpatialFramedLink.CrossingSite.exists_componentEquiv_blockCable_of_isSlideAt`: for a
  given word, with any framings on the other components.
* `Canon.SpatialFramedLink.CrossingSite.exists_word_of_isSlideAt`: for a braided link.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon

open BraidGroup BraidWord CableFormula LinkDiagram

namespace SpatialFramedLink

/-- A parallel copy of a component can be added to the link. -/
lemma IsParallelWidth.isExtraCurve {L : SpatialFramedLink} {j : Fin L.numComponents} {ε : ℝ}
    (h : L.IsParallelWidth j ε) : L.toLink.IsExtraCurve (L.pushOff j ε) := by
  obtain ⟨hε, hind, hinj, hne⟩ := h
  have hεI : ε ∈ Icc 0 ε := right_mem_Icc.2 hε.le
  refine ⟨(L.smooth j).add ((L.isFraming j).smooth.const_smul ε), L.periodic_pushOff j ε,
    fun t h0 => (hind ε hεI t).ne_zero 0 (by simpa using h0),
    fun s t e => (hinj ε hεI ε hεI s t e).2, fun k s t e => ?_⟩
  rcases eq_or_ne k j with rfl | hk
  · exact hε.ne' (hinj ε hεI 0 (left_mem_Icc.2 hε.le) s t (e.trans (by simp [pushOff]))).1
  · exact hne k hk ε hεI s t e

/-- An isotopy onto a link is followed by one from it with no component reversed. -/
private lemma isIsotopicVia_of_reverseComponents_false {F B B' C : SpatialFramedLink}
    {σ : Fin F.numComponents ≃ Fin B.numComponents}
    {e : Fin F.numComponents ≃ Fin B'.numComponents}
    {χ : Fin F.numComponents ≃ Fin C.numComponents} {rv : Fin B'.numComponents → Bool}
    (h : B.IsIsotopicVia B' (σ.symm.trans e))
    (h' : (B'.reverseComponents rv).IsIsotopicVia C (e.symm.trans χ)) (hrv : rv = fun _ => false) :
    B.IsIsotopicVia C (σ.symm.trans χ) := by
  subst hrv
  have key : ∀ (X : SpatialFramedLink) (_ : B'.reverseComponents (fun _ => false) = X)
      (τ : Fin B.numComponents ≃ Fin X.numComponents), B.IsIsotopicVia X τ →
        ∃ τ' : Fin B.numComponents ≃ Fin (B'.reverseComponents fun _ => false).numComponents,
          (∀ k, (τ' k : ℕ) = τ k) ∧ B.IsIsotopicVia (B'.reverseComponents fun _ => false) τ' := by
    rintro _ rfl τ hτ
    exact ⟨τ, fun k => rfl, hτ⟩
  obtain ⟨τ', hτ, hBr⟩ := key B' B'.reverseComponents_false _ h
  obtain rfl : τ' = σ.symm.trans e := Equiv.ext fun k => Fin.ext (hτ k)
  rw [show σ.symm.trans χ = (σ.symm.trans e).trans (e.symm.trans χ) from
    Equiv.ext fun k => congrArg χ (e.symm_apply_apply _).symm]
  exact hBr.trans h'

/-- A link with framings homotopic to the blackboard fields is isotopic to its blackboard link. -/
lemma isIsotopicVia_blackboard {F : SpatialFramedLink} (hg : F.toLink.IsGeneric)
    (hbb : ∀ k, AreFramingsHomotopic (F.curve k) (F.framing k) (blackboardField (F.curve k))) :
    (F.toLink.blackboard hg.immersed).IsIsotopicVia F (Equiv.refl _) :=
  ⟨.refl, fun _ => .id, fun k t => rfl, fun k => by
    show AreFramingsHomotopic (F.curve k) _ (F.framing k)
    simpa [Link.blackboard, AmbientIsotopy.refl, CircleReparam.id] using (hbb k).symm⟩

/-- Outside the square of a crossing the link with corners there runs the same way as the link
itself. -/
private lemma exists_deriv_of_notMem_square {S L' : Link} {P : Bool → Fin S.numComponents × ℝ}
    (K : Link.CornerData S P)
    (himg : L'.image = ⋃ β, K.pieceCurve β '' Ico 0 (Link.pieceLength β))
    (hgerm : ∀ β, ∀ a ∈ Ico 0 (Link.pieceLength β), ∃ (l : Fin L'.numComponents) (o μ : ℝ), 0 < μ ∧
      ∀ᶠ x in 𝓝 a, L'.curve l (o + μ * x) = K.pieceCurve β x)
    (hsq : K.IsSquareReplacement L' K.corner) {k : Fin S.numComponents} {t : ℝ}
    (hout : S.shadow k t ∉ K.square) :
    ∃ (l : Fin L'.numComponents) (s c : ℝ), 0 < c ∧ L'.curve l s = S.curve k t ∧
      deriv (L'.curve l) s = c • deriv (S.curve k) t := by
  have hmem : S.curve k t ∈ L'.image := by
    have := (hsq.mem_iff (S.curve k t)).2 (.inl ⟨⟨k, t, rfl⟩, hout⟩)
    simpa [Link.image] using this
  rw [himg] at hmem
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hmem
  obtain ⟨a, ha, e⟩ := hβ
  have hmid : K.IsMiddle β a := by
    by_contra hmid
    obtain ⟨b, x, hx, hev, -⟩ := K.exists_corner ha hmid
    refine hout ⟨K.coord b x, K.coord_mem hx, ?_⟩
    rw [← K.corner_shadow b x]
    have h0 := hev.self_of_nhds
    simp only [add_zero] at h0
    simp [Link.shadow, ← e, h0]
  obtain ⟨k', o', hpp⟩ : ∃ k' o', ∀ y, Link.piecePoint β y = (k', o' + y) := by
    rcases β with q | b
    · exact ⟨q.1, 0, fun y => by simp [Link.piecePoint]⟩
    · exact ⟨_, _, fun y => rfl⟩
  obtain ⟨l, o, μ, hμ, hl⟩ := hgerm β a ha
  have hev : (fun x => L'.curve l (o + μ * x)) =ᶠ[𝓝 a] fun x => S.curve k' (o' + x) := by
    filter_upwards [hl, K.eventuallyEq_of_isMiddle hmid] with x h1 h2
    rw [h1, h2, hpp]
  obtain ⟨hk, m, hm⟩ := S.eq_imp k' k (o' + a) t
    (hev.self_of_nhds.symm.trans (hl.self_of_nhds.trans e))
  subst hk
  refine ⟨l, o + μ * a, μ⁻¹, inv_pos.2 hμ, hl.self_of_nhds.trans e, ?_⟩
  have h1 : HasDerivAt (fun x => L'.curve l (o + μ * x)) (μ • deriv (L'.curve l) (o + μ * a))
      a := by
    have := ((L'.smooth l).differentiable (by simp) (o + μ * a)).hasDerivAt.scomp a
      (((hasDerivAt_id a).const_mul μ).const_add o)
    simpa [Function.comp_def] using this
  have hd := hev.deriv_eq
  rw [h1.deriv, deriv_comp_const_add] at hd
  have hper : deriv (S.curve k') t = deriv (S.curve k') (o' + a) := by
    rw [hm, ← deriv_comp_add_const (S.curve k') (m : ℝ) (o' + a)]
    exact congrArg (fun f => deriv f (o' + a))
      (funext fun u => by simpa using ((S.periodic k').int_mul m) u)
  rw [hper, ← hd, inv_smul_smul₀ hμ.ne']

namespace CrossingSite

variable {F : SpatialFramedLink} {i j : Fin F.numComponents} {p : ℝ × ℝ} {r : ℝ}

/-- A drawing has a crossing at a site, the upper branch above. -/
lemma exists_crossing (hs : F.CrossingSite i j p r) {D : LinkDiagram} (W : D.Drawing F.toLink) :
    ∃ c, SameParam (W.strand (c, true)) (i, hs.upper) := by
  obtain ⟨hu, -⟩ := hs.upper_eq 0 (by simpa using hs.pos.le)
  obtain ⟨hl, -⟩ := hs.lower_eq 0 (by simpa using hs.pos.le)
  rw [add_zero] at hu hl
  set a : Fin F.numComponents × ℝ := (i, hs.upper)
  set b : Fin F.numComponents × ℝ := (j, hs.lower)
  have hmeet : F.toLink.shadow a.1 a.2 = F.toLink.shadow b.1 b.2 := by
    simp [Link.shadow, a, b, hu, hl]
  have hab : ¬ SameParam b a := fun e => hs.ne e.1.symm
  obtain ⟨⟨c, u⟩, hy⟩ : ∃ y, W.strand y = (a.1, Int.fract a.2) := (W.mem_range _).2
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, F.toLink.isDoublePoint_of_eq (q := b)
      (hmeet.symm.trans (F.toLink.shadow_eq_of_sameParam (F.toLink.sameParam_fract' a)))
      fun e => hab (SameParam.trans e (F.toLink.sameParam_fract' a))⟩
  have hya : SameParam (W.strand (c, u)) a := by rw [hy]; exact F.toLink.sameParam_fract' a
  refine ⟨c, ?_⟩
  cases u
  · exfalso
    rcases W.generic.sameParam_or (p := b) (q := W.strand (c, true)) (r := a)
      (hmeet.symm.trans ((F.toLink.shadow_eq_of_sameParam hya).trans (W.meets c).symm))
      hmeet.symm with e | e | e
    · have := W.higher c
      erw [F.toLink.curve_eq_of_sameParam e, ← F.toLink.curve_eq_of_sameParam hya] at this
      simp [a, b, hu, hl] at this
      linarith
    · exact hab e
    · have := W.injective (F.toLink.eq_of_sameParam_of_mem ((W.mem_range _).1 ⟨_, rfl⟩).1
        ((W.mem_range _).1 ⟨_, rfl⟩).1 (e.trans hya.symm))
      simp at this
  · exact hya

variable {n : ℕ} {w : BraidWord n} {f : Fin n → Fin F.numComponents} {B : SpatialFramedLink}

/-- A link carried onto a link got from `F` and a copy by joining the copy to `i` has the
components of `F`, those of the copy and of `i` going to one. -/
private lemma exists_componentMap {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : F.toLink.IsExtraCurve γ) {B' : SpatialFramedLink} {L' : Link}
    {e : Fin F.numComponents ≃ Fin B'.numComponents} {θ : AmbientIsotopy}
    (himg : θ.toFun 1 '' B'.toLink.image = L'.image)
    (hsame : ∀ m, m ≠ i → B'.curve (e m) = F.curve m)
    (hfix : ∀ m, m ≠ i → ∀ t, θ.toFun 1 (F.curve m t) = F.curve m t) :
    ∃ (E : Fin B'.numComponents ≃ Fin L'.numComponents)
      (χ : Fin (F.toLink.snoc h).numComponents → Fin L'.numComponents),
      χ i.castSucc = χ (Fin.last _) ∧
      (∀ k l, χ k = χ l →
        k = l ∨ k = i.castSucc ∧ l = Fin.last _ ∨ k = Fin.last _ ∧ l = i.castSucc) ∧
      (∀ k t l t', (F.toLink.snoc h).curve k t = L'.curve l t' → l = χ k) ∧
      (∀ m, χ m.castSucc = E (e m)) ∧
      ∀ k, ∃ (rv : Bool) (g : CircleReparam),
        ∀ t, θ.toFun 1 (B'.curve k (if rv then -t else t)) = L'.curve (E k) (g.toFun t) := by
  let Bm := B'.toLink.move θ
  have hBm : Bm.image = L'.image := by
    rw [← himg]
    simp only [Link.image, image_iUnion, ← range_comp]
    rfl
  choose σ hσ using Link.exists_range_subset_of_image_subset hBm.subset
  choose σ' hσ' using Link.exists_range_subset_of_image_subset hBm.superset
  have hσσ' : ∀ m, σ' (σ m) = m := fun m => by
    obtain ⟨t, ht⟩ := hσ' (σ m) (hσ m ⟨0, rfl⟩)
    exact (Bm.eq_imp _ _ _ _ ht).1
  have hσ'σ : ∀ l, σ (σ' l) = l := fun l => by
    obtain ⟨t, ht⟩ := hσ (σ' l) (hσ' l ⟨0, rfl⟩)
    exact (L'.eq_imp _ _ _ _ ht).1
  let q : Fin (F.numComponents + 1) → Fin F.numComponents := Fin.snoc (α := fun _ => _) id i
  have hqc : ∀ k, q k.castSucc = k := fun k => Fin.snoc_castSucc (α := fun _ => _) i id k
  have hql : q (Fin.last _) = i := Fin.snoc_last (α := fun _ => _) i id
  have hmove : ∀ m, m ≠ i → ∀ t, Bm.curve (e m) t = F.curve m t := fun m hm t => by
    show θ.toFun 1 (B'.curve (e m) t) = _
    rw [hsame m hm, hfix m hm t]
  refine ⟨⟨σ, σ', hσσ', hσ'σ⟩, fun k => σ (e (q k)), ?_, fun k l hkl => ?_, fun k t l t' ht => ?_,
    fun m => ?_, fun k => ?_⟩
  · simp only [hqc, hql]
  · have hq : q k = q l := e.injective ((hσσ' _).symm.trans ((congrArg σ' hkl).trans (hσσ' _)))
    cases k using Fin.lastCases <;> cases l using Fin.lastCases <;> simp only [hqc, hql] at hq
    exacts [.inl rfl, .inr (.inr ⟨rfl, congrArg _ hq.symm⟩), .inr (.inl ⟨congrArg _ hq, rfl⟩),
      .inl (congrArg _ hq)]
  · obtain ⟨m, hm⟩ := e.surjective (σ' l)
    obtain ⟨u, hu⟩ := hσ' l ⟨t', rfl⟩
    rw [← hm, ← ht] at hu
    suffices q k = m by simp only [this, hm, hσ'σ]
    rcases eq_or_ne m i with rfl | hmi
    · cases k using Fin.lastCases with
      | last => exact hql
      | cast k =>
        rw [hqc]
        by_contra hne
        refine hne (e.injective (Bm.eq_imp _ _ t u ?_).1)
        rw [hu, hmove k hne]
        simp [Link.snoc]
    · rw [hmove m hmi] at hu
      have hkm : m.castSucc = k := ((F.toLink.snoc h).eq_imp _ _ u t (by
        rw [← hu]; simp [Link.snoc])).1
      rw [← hkm, hqc]
  · simp only [hqc]
    rfl
  · exact exists_circleReparam (Bm.smooth k) (L'.smooth _) (Bm.periodic k) (L'.periodic _)
      (Bm.deriv_ne_zero k) (L'.deriv_ne_zero _) (fun s t e => (Bm.eq_imp k k s t e).2)
      (fun s t e => (L'.eq_imp _ _ s t e).2) (hσ k)

/-- Blackboard framing numbers of the link smoothed where `i` crosses the copy of `j`, one turn
more on the joined component. -/
private lemma framingNumber_smoothed (hij : i ≠ j) {ε : ℝ} (hpar : F.IsParallelWidth j ε)
    (h : F.toLink.IsExtraCurve (F.pushOff j ε)) (hgen : (F.toLink.snoc h).IsGeneric)
    {D : LinkDiagram} {P : Fin D.numCrossings × Bool → Fin (F.toLink.snoc h).numComponents × ℝ}
    (hP : D.IsVisitList (F.toLink.snoc h) P) {c : Fin D.numCrossings} {L' : Link}
    (hg' : L'.IsGeneric) {M : Fin D.numCrossings × Bool → Fin L'.numComponents × ℝ}
    (hM : (D.smooth c).IsVisitList L' (M ∘ Prod.map (D.unskip c) id))
    {χ : Fin (F.toLink.snoc h).numComponents → Fin L'.numComponents}
    (hχ : ∀ x : Fin D.numCrossings × Bool, x.1 ≠ c → (M x).1 = χ (P x).1)
    (hfib : ∀ k l, χ k = χ l →
      k = l ∨ k = i.castSucc ∧ l = Fin.last _ ∨ k = Fin.last _ ∧ l = i.castSucc)
    (hjoin : χ i.castSucc = χ (Fin.last _)) (ha : (P (c, false)).1 = i.castSucc)
    (hb : (P (c, true)).1 = Fin.last _) (hpos : D.isPositive c = true) {hg : F.toLink.IsGeneric}
    (hfr : ∀ k, ((F.toLink.snoc h).blackboard hgen.immersed).framingNumber k =
      (F.toLink.blackboard hg.immersed).framingNumber
        (Fin.snoc (α := fun _ => Fin F.numComponents) id j k))
    (hFj : F.framingNumber j = (F.toLink.blackboard hg.immersed).framingNumber j)
    (m : Fin F.numComponents) :
    (L'.blackboard hg'.immersed).framingNumber (χ m.castSucc) + (if m = i then 1 else 0) +
        (F.framingNumber m - (F.toLink.blackboard hg.immersed).framingNumber m) =
      if m = i then F.linkingMatrix i i + F.linkingMatrix j j + 2 * F.linkingMatrix i j
      else F.framingNumber m := by
  have hcast : ∀ k : Fin F.numComponents,
      ((F.toLink.snoc h).blackboard hgen.immersed).framingNumber k.castSucc =
        (F.toLink.blackboard hg.immersed).framingNumber k :=
    fun k => by
      exact (hfr _).trans
        (congrArg _ (Fin.snoc_castSucc (α := fun _ => Fin F.numComponents) j id k))
  rcases eq_or_ne m i with rfl | hmi
  · have hlast : ((F.toLink.snoc h).blackboard hgen.immersed).framingNumber (Fin.last _) =
        F.framingNumber j := by
      rw [hFj]
      exact (hfr _).trans (congrArg _ (Fin.snoc_last (α := fun _ => Fin F.numComponents) j id))
    have hlk : ((F.toLink.snoc h).blackboard hgen.immersed).linkingMatrix m.castSucc (Fin.last _) =
        F.toLink.linkingNumber hij := by
      refine (dif_neg (Fin.castSucc_lt_last m).ne).trans ?_
      rw [← hpar.linkingNumber_pushOff hij ⟨(F.smooth m).of_le (by simp),
        h.smooth.of_le (by simp), F.periodic m, h.periodic,
        fun s t e => h.ne_curve m t s e.symm⟩]
      simp [Link.linkingNumber, linkingNumber, Link.blackboard, Link.snoc]
    have h1 := hP.framingNumber_blackboard_smooth hgen hg' hM hχ hfib hjoin ha hb
      (Fin.castSucc_lt_last m).ne
    rw [hcast m, hlast, hlk, show D.sign c = 1 by simp [LinkDiagram.sign, hpos]] at h1
    rw [if_pos rfl, if_pos rfl, h1]
    simp only [linkingMatrix, dif_pos, dif_neg hij]
    ring
  · have h1 := hP.framingNumber_blackboard_smooth_of_ne hgen hg' hM hχ hfib ha
      (k := m.castSucc) (fun e' => hmi (Fin.castSucc_injective _ e')) (Fin.castSucc_lt_last m).ne
    rw [if_neg hmi, if_neg hmi, add_zero, h1, hcast m]
    ring

/-- The case where the component slid over carries the blackboard field itself. -/
private theorem eventually_exists_blockCable_of_framing_eq (hs : F.CrossingSite i j p r)
    (hj : F.framing j = blackboardField (F.curve j))
    (W : w.closureDiagram.Drawing F.toLink) (hf : w.LabelsPositions F.toLink W.strand f)
    {c₀ : Fin w.length} (hc : SameParam (W.strand (c₀, true)) (i, hs.upper)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ (B' : SpatialFramedLink)
      (e : Fin F.numComponents ≃ Fin B'.numComponents),
      F.IsBandedAlong B' e i j ε (BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ) →
    ∃ (C : SpatialFramedLink) (c : Fin (w.blockCable fun q => if f q = j then 2 else 1).length)
      (g : Fin (∑ q, if f q = j then 2 else 1) → Fin C.numComponents)
      (φ : Fin C.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hφ : ∀ k, IsFraming (C.curve k) (φ k)) (χ : Fin F.numComponents ≃ Fin C.numComponents)
      (rv : Fin B'.numComponents → Bool),
      (c : ℕ) = (blockLetters (w.take c₀) fun q => if f q = j then 2 else 1).length ∧
      IsLabelledClosure (ofWord ((w.blockCable fun q => if f q = j then 2 else 1).eraseIdx c :
        BraidWord (∑ q, if f q = j then 2 else 1))) C g ∧
      (∀ P, f (finSigmaFinEquiv.symm P).1 ≠ j → g P = χ (f (finSigmaFinEquiv.symm P).1)) ∧
      (∀ P, f (finSigmaFinEquiv.symm P).1 = j →
        g P = χ (if ((finSigmaFinEquiv.symm P).2 : ℕ) = 1 then i else j)) ∧
      (∀ m, (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ m) =
          C.framingNumber (χ m) + (if m = i then 1 else 0) + (F.framingNumber m -
            (F.toLink.blackboard W.generic.immersed).framingNumber m) ∧
        (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ m) = F.framingNumber m +
          if m = i then F.framingNumber j + 2 * F.linkingMatrix i j else 0) ∧
      (B'.reverseComponents rv).IsIsotopicVia ⟨C.toLink, φ, hφ⟩ (e.symm.trans χ) ∧
      (KeepsFraming (BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ '' bandCube)
          (F.curve i) (deriv (F.curve i)) (B'.curve (e i)) (deriv (B'.curve (e i))) →
        ∀ k, rv k = false) := by
  classical
  set s : Fin n → ℕ := fun q => if f q = j then 2 else 1 with hsdef
  -- offsets and bands small enough for the cable, the corners and the framing numbers
  filter_upwards [hs.eventually_exists_cableCrossing W hf hj hc, hs.eventually_linkingMatrix_self,
    eventually_mem_set.2 (Ioo_mem_nhdsGT hs.pos)] with ε hcab hlkε ⟨hε0, hεr⟩
  by_cases h : F.toLink.IsExtraCurve (F.pushOff j ε)
  swap
  · exact Eventually.of_forall fun κ B' e hband => absurd hband.2.1.isExtraCurve h
  obtain ⟨hgen, hfr, strand, g, c, hproj, hlab, hgcast, hgcopy, hc1, hpos, hup, hlow⟩ := hcab h
  let S := F.toLink.snoc h
  let D := (w.blockCable s).closureDiagram
  let P : Fin D.numCrossings × Bool → Fin S.numComponents × ℝ :=
    fun x => strand (x.1, xor x.2 (D.isPositive x.1))
  have hP : D.IsVisitList S P := isVisitList_of_followsOrder hgen hproj.followsOrder hproj.1
    hproj.2.1 hproj.2.2.2.2 hproj.2.2.1
  have hPc : ∀ b, P (c, b) = strand (c, !b) := fun b => by
    show strand (c, xor b (D.isPositive c)) = _
    rw [show D.isPositive c = true from hpos, Bool.xor_true]
  filter_upwards [hs.eventually_exists_bandCorners hε0 hεr h hgen (P := fun b => P (c, b))
    (by rw [hPc]; exact hup) (by rw [hPc]; exact hlow), hlkε,
    eventually_mem_set.2 (Ioo_mem_nhdsGT (show 0 < (r - ε) / 6 by linarith))]
    with κ ⟨K, hK⟩ hlk hκ B' e hband
  obtain ⟨L', hproj', hsq, hpieces, hgerm, -, M, hM, hMc⟩ := exists_smooth_of_visits hgen hP c K
  obtain ⟨θ, himg, hfix⟩ := hK L' hsq B' e hband
  replace hlk := hlk B' e hband
  have hg' : L'.IsGeneric := hproj'.1
  obtain ⟨-, -, -, -, -, hsame, -⟩ := id hband
  obtain ⟨E, χ, hjoin, hfib, hmem, hEχ, hrep⟩ :=
    exists_componentMap h himg (fun m hm => (hsame m hm).1) fun m hm t => (hfix m t (.inl hm)).1
  have hχ : ∀ x : Fin D.numCrossings × Bool, x.1 ≠ c → (M x).1 = χ (P x).1 := fun x hx =>
    hmem _ _ _ _ (hMc x hx).symm
  have hne : (strand (c, false)).1 ≠ (strand (c, true)).1 := by
    rw [hlow.1, hup.1]
    exact (Fin.castSucc_lt_last i).ne'
  -- the word without the letter
  obtain ⟨ι, hι, hget, hrange⟩ := exists_eraseIdx_embedding (w.blockCable s) c
  let w' : BraidWord (∑ q, s q) := (w.blockCable s).eraseIdx c
  have hN := isVisitList_deleteLetter hι hget hrange hpos
    (fun _ hx => exists_touches_of_component_ne hproj hne hx) hM
  have hlab' : w'.LabelsPositions L'
      (fun x => (M ∘ Prod.map ι id) (x.1, xor x.2 (w'.closureDiagram.isPositive x.1))) (χ ∘ g) := by
    refine LabelsPositions.deleteLetter hproj hι hget hrange hlab (fun d b => ?_) hne ?_ ?_
    · have hd : D.isPositive (ι d) = w'.closureDiagram.isPositive d :=
        congrArg Prod.snd (hget d)
      simp only [comp_apply, Prod.map, id]
      rw [hχ _ ((hrange _).1 ⟨d, rfl⟩)]
      simp only [P, hd, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [hlow.1, hup.1, hjoin]
    · rw [hlow.1, hup.1]
      intro k l hkl
      have := hfib k l hkl
      tauto
  -- the framing numbers
  set C := L'.blackboard hg'.immersed with hCdef
  let χ₀ : Fin F.numComponents ≃ Fin L'.numComponents := e.trans E
  have hχ₀ : ∀ m, χ₀ m = χ m.castSucc := fun m => (hEχ m).symm
  let d : Fin F.numComponents → ℤ := fun m =>
    F.framingNumber m - (F.toLink.blackboard W.generic.immersed).framingNumber m
  obtain ⟨φ, hφ, hn⟩ := exists_framingNumber_eq_apply L' fun k =>
    C.framingNumber k + (if χ₀.symm k = i then 1 else 0) + d (χ₀.symm k)
  have hFj : F.framingNumber j = (F.toLink.blackboard W.generic.immersed).framingNumber j := by
    refine congrArg round (congrArg (limUnder _) (funext fun a => congrArg
      (gaussLinkingIntegral (F.curve j)) (funext fun t => ?_)))
    show F.curve j t + a • F.framing j t = F.curve j t + a • blackboardField (F.curve j) t
    rw [hj]
  have ha : (P (c, false)).1 = i.castSucc := by rw [hPc]; exact hup.1
  have hb : (P (c, true)).1 = Fin.last _ := by rw [hPc]; exact hlow.1
  have hframe : ∀ m, C.framingNumber (χ m.castSucc) + (if m = i then 1 else 0) + d m =
      B'.framingNumber (e m) := by
    intro m
    refine (framingNumber_smoothed (hg := W.generic) hs.ne hband.2.1 h hgen hP hg' hM hχ hfib hjoin
      ha hb hpos hfr hFj m).trans ?_
    split_ifs with hmi
    · rw [hmi, ← hlk]
      simp [linkingMatrix]
    · have h2 := linkingMatrix_eq_of_curves (L := F) (L' := B') (i := m) (k := m)
        (i' := e m) (k' := e m) ⟨fun _ => rfl, fun _ => rfl⟩ (hsame m hmi).1 (hsame m hmi).1
        (hsame m hmi).2
      simpa [linkingMatrix] using h2.symm
  -- the isotopy
  choose rv hv hrep using hrep
  have hvia : (B'.reverseComponents rv).IsIsotopicVia ⟨L', φ, hφ⟩ E := by
    refine isIsotopicVia_of_framingNumber_eq (F := B'.reverseComponents rv)
      (G := ⟨L', φ, hφ⟩) E θ hv (fun k t => ?_) fun k => ?_
    · refine Eq.trans ?_ (hrep k t)
      show θ.toFun 1 (if rv k then B'.curve k (-t) else B'.curve k t) = _
      cases rv k <;> rfl
    · obtain ⟨m, rfl⟩ := e.surjective k
      have e₁ : χ₀.symm (E (e m)) = m := χ₀.symm_apply_apply m
      rw [hn, framingNumber_reverseComponents, ← hframe m, hEχ m]
      exact congrArg
        (fun x => C.framingNumber (E (e m)) + (if x = i then (1 : ℤ) else 0) + d x) e₁
  refine ⟨C, c, χ ∘ g, φ, hφ, χ₀, rv, hc1, ⟨w', rfl, L', hg', _, Equiv.refl _, hN.isProjectionVia,
    hlab', isIsotopicVia_refl _⟩, fun Q hQ => ?_, fun Q hQ => ?_, fun m => ?_, ?_, fun hdir k => ?_⟩
  · exact (congrArg χ (hgcast Q hQ)).trans (hχ₀ _).symm
  · refine (congrArg χ (hgcopy Q hQ)).trans ?_
    by_cases hQ1 : ((finSigmaFinEquiv.symm Q).2 : ℕ) = 1
    · rw [if_pos hQ1, if_pos hQ1]
      exact hjoin.symm.trans (hχ₀ i).symm
    · rw [if_neg hQ1, if_neg hQ1]
      exact (hχ₀ j).symm
  · have hval := (hn (χ₀ m)).trans (congrArg
      (fun x => C.framingNumber (χ₀ m) + (if x = i then (1 : ℤ) else 0) + d x)
      (χ₀.symm_apply_apply m))
    refine ⟨hval, hval.trans ?_⟩
    rw [hχ₀, hframe]
    split_ifs with hmi
    · rw [hmi]
      simpa [linkingMatrix, add_assoc] using hlk
    · rw [add_zero]
      have h2 := linkingMatrix_eq_of_curves (L := F) (L' := B') (i := m) (k := m)
        (i' := e m) (k' := e m) ⟨fun _ => rfl, fun _ => rfl⟩ (hsame m hmi).1 (hsame m hmi).1
        (hsame m hmi).2
      simpa [linkingMatrix] using h2
  · have hE : e.symm.trans χ₀ = E := Equiv.ext fun k => congrArg E (e.apply_symm_apply k)
    exact hE.symm ▸ hvia
  · -- the banded link runs as the smoothed one at a point away from the band
    obtain ⟨m, rfl⟩ := e.surjective k
    obtain ⟨tB, t, q, hq, hfixt, hout, hBt, hBd⟩ : ∃ (tB t q : ℝ), 0 < q ∧
        (∀ᶠ u in 𝓝 t, θ.toFun 1 (F.curve m u) = F.curve m u) ∧
        F.toLink.shadow m t ∉ K.square ∧ B'.curve (e m) tB = F.curve m t ∧
        deriv (B'.curve (e m)) tB = q • deriv (F.curve m) t := by
      rcases eq_or_ne m i with rfl | hm
      · have hnorm : ‖F.toLink.shadow m (hs.upper + r) - p‖ = r := by
          simp [Link.shadow, (hs.upper_eq r (abs_of_pos hs.pos).le).1, Prod.norm_def,
            abs_of_pos hs.pos]
        have hgt : (ε + r) / 2 < ‖F.toLink.shadow m (hs.upper + r) - p‖ := by linarith
        obtain ⟨-, -, -, -, -, -, -, -, -, -, hout, -⟩ := id hband
        have hx : F.curve m (hs.upper + r) ∉
            BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ '' bandCube := fun ⟨x, hx, ex⟩ => by
          obtain ⟨h1, -⟩ := BandAxes.crossingBand_near (p.1 - ε, p.2 - ε) hκ.1.le hx
          rw [ex] at h1
          have h3 := norm_sub_le_norm_sub_add_norm_sub
            (F.toLink.shadow m (hs.upper + r)) (p.1 - ε, p.2 - ε) p
          have h4 : ‖((p.1 - ε, p.2 - ε) : ℝ × ℝ) - p‖ = ε := by
            simp [Prod.norm_def, abs_of_pos hε0]
          change ‖F.toLink.shadow m (hs.upper + r) - _‖ ≤ _ at h1
          linarith [hκ.2]
        obtain ⟨tB, htB⟩ := (hout.ge ⟨.inl ⟨_, rfl⟩, hx⟩).1
        obtain ⟨q, hq, hd⟩ := hdir tB (hs.upper + r) (htB.symm ▸ hx) htB
        refine ⟨tB, _, q, hq, ?_, (hfix m _ (.inr hgt.le)).2, htB, hd⟩
        filter_upwards [(((F.toLink.contDiff_shadow m).continuous.sub continuous_const).norm
          ).continuousAt.eventually (lt_mem_nhds hgt)] with u hu
        exact (hfix m u (.inr hu.le)).1
      · exact ⟨0, 0, 1, one_pos, .of_forall fun u => (hfix m u (.inl hm)).1,
          (hfix m 0 (.inl hm)).2, by rw [(hsame m hm).1], by rw [(hsame m hm).1, one_smul]⟩
    have hcur : S.curve m.castSucc = F.curve m := by simp [S, Link.snoc]
    obtain ⟨l, u, a, ha', hlu, hld⟩ := exists_deriv_of_notMem_square K hpieces hgerm hsq
      (k := m.castSucc) (t := t) (by
        rw [show S.shadow m.castSucc t = F.toLink.shadow m t from
          congrArg (fun γ : ℝ → EuclideanSpace ℝ (Fin 3) => ((γ t 0, γ t 1) : ℝ × ℝ)) hcur]
        exact hout)
    rw [hcur] at hlu hld
    have hγt : θ.toFun 1 (B'.curve (e m) tB) = F.curve m t := by
      rw [hBt, hfixt.self_of_nhds]
    obtain rfl : l = E (e m) := by
      refine (L'.eq_imp l (E (e m)) u ((hv (e m)).toFun (if rv (e m) then -tB else tB)) ?_).1
      rw [hlu, ← hrep, ← hγt]
      cases rv (e m) <;> simp
    obtain ⟨a', -, hneg, hd⟩ := exists_deriv_eq_smul_of_reparam
      (γ := fun x => θ.toFun 1 (B'.curve (e m) x)) (γ' := L'.curve (E (e m)))
      ((L'.smooth _).differentiable (by simp)) (L'.periodic _)
      (fun x y h' => (L'.eq_imp _ _ x y h').2) (hrep (e m)) (hγt.trans hlu.symm)
    have hθ : Differentiable ℝ (θ.toFun 1) := (θ.smooth_at 1).differentiable (by simp)
    have hchain : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (x : ℝ), DifferentiableAt ℝ γ x →
        deriv (fun y => θ.toFun 1 (γ y)) x = fderiv ℝ (θ.toFun 1) (γ x) (deriv γ x) :=
      fun γ x hγ => ((hθ _).hasFDerivAt.comp_hasDerivAt x hγ.hasDerivAt).deriv
    have hγd : deriv (fun x => θ.toFun 1 (B'.curve (e m) x)) tB = q • deriv (F.curve m) t := by
      rw [hchain _ _ ((B'.smooth _).differentiable (by simp) tB), hBd, map_smul, hBt,
        ← hchain _ _ ((F.smooth m).differentiable (by simp) t)]
      exact congrArg (q • ·) (EventuallyEq.deriv_eq hfixt)
    rw [hld, hγd, smul_smul] at hd
    have haq : a = a' * q := smul_left_injective ℝ (F.deriv_ne_zero m t) hd
    cases hr : rv (e m)
    · rfl
    · exact absurd (hneg.2 hr) (not_lt.2 (by nlinarith))

/-- For small offsets and bands, a link drawn by a closed word, the component slid over framed by
the blackboard, and banded at the crossing of a letter is drawn by the block cable without the
first letter of the grid of that crossing, after reversing some components, none if the banded
component runs as before outside the band. The components correspond, the second strands over the
component slid over joining the slid one, which gets one framing turn more; the framing numbers
differ from those of the blackboard as before, so they change by the slide formula for linking
matrices. -/
theorem eventually_exists_componentEquiv_blockCable (hs : F.CrossingSite i j p r)
    (hbb : AreFramingsHomotopic (F.curve j) (F.framing j) (blackboardField (F.curve j)))
    (W : w.closureDiagram.Drawing F.toLink) (hf : w.LabelsPositions F.toLink W.strand f)
    {c₀ : Fin w.length} (hc : SameParam (W.strand (c₀, true)) (i, hs.upper)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ (B' : SpatialFramedLink)
      (e : Fin F.numComponents ≃ Fin B'.numComponents),
      F.IsBandedAlong B' e i j ε (BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ) →
    ∃ (C : SpatialFramedLink) (c : Fin (w.blockCable fun q => if f q = j then 2 else 1).length)
      (g : Fin (∑ q, if f q = j then 2 else 1) → Fin C.numComponents)
      (φ : Fin C.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hφ : ∀ k, IsFraming (C.curve k) (φ k)) (χ : Fin F.numComponents ≃ Fin C.numComponents)
      (rv : Fin B'.numComponents → Bool),
      (c : ℕ) = (blockLetters (w.take c₀) fun q => if f q = j then 2 else 1).length ∧
      IsLabelledClosure (ofWord ((w.blockCable fun q => if f q = j then 2 else 1).eraseIdx c :
        BraidWord (∑ q, if f q = j then 2 else 1))) C g ∧
      (∀ P, f (finSigmaFinEquiv.symm P).1 ≠ j → g P = χ (f (finSigmaFinEquiv.symm P).1)) ∧
      (∀ P, f (finSigmaFinEquiv.symm P).1 = j →
        g P = χ (if ((finSigmaFinEquiv.symm P).2 : ℕ) = 1 then i else j)) ∧
      (∀ m, (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ m) =
          C.framingNumber (χ m) + (if m = i then 1 else 0) + (F.framingNumber m -
            (F.toLink.blackboard W.generic.immersed).framingNumber m) ∧
        (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ m) = F.framingNumber m +
          if m = i then F.framingNumber j + 2 * F.linkingMatrix i j else 0) ∧
      (B'.reverseComponents rv).IsIsotopicVia ⟨C.toLink, φ, hφ⟩ (e.symm.trans χ) ∧
      (KeepsFraming (BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ '' bandCube)
          (F.curve i) (deriv (F.curve i)) (B'.curve (e i)) (deriv (B'.curve (e i))) →
        ∀ k, rv k = false) := by
  classical
  set F' : SpatialFramedLink := ⟨F.toLink,
    fun k => if k = j then blackboardField (F.curve k) else F.framing k, fun k => by
      by_cases hk : k = j
      · rw [if_pos hk]; exact (F.toLink.blackboard W.generic.immersed).isFraming k
      · rw [if_neg hk]; exact F.isFraming k⟩ with hF'
  have hhalf : ∀ {x : ℝ}, |x| ≤ r / 2 → |x| ≤ r := fun hx => hx.trans (by linarith [hs.pos])
  let hs' : F'.CrossingSite i j p (r / 2) :=
    { upper := hs.upper
      lower := hs.lower
      ne := hs.ne
      pos := half_pos hs.pos
      upper_eq := fun x hx => ⟨(hs.upper_eq x (hhalf hx)).1, by
        show (if i = j then _ else _ : ℝ → _) _ = _
        rw [if_neg hs.ne]
        exact (hs.upper_eq x (hhalf hx)).2⟩
      lower_eq := fun x hx => ⟨(hs.lower_eq x (hhalf hx)).1, by
        show (if j = j then _ else _ : ℝ → _) _ = _
        have hd := hs.hasDerivAt_pushOff_lower 0 (s := x) (by linarith [hs.pos])
        rw [show F.pushOff j 0 = F.curve j from funext fun t => by simp [pushOff]] at hd
        rw [if_pos rfl, blackboardField, hd.deriv]
        ext m
        fin_cases m <;> simp⟩
      clear := fun k t h1 h2 => by
        obtain ⟨x, hx, m, hm⟩ := hs.clear k t (le_trans h1 (by linarith [hs.pos])) h2
        refine ⟨x, ?_, m, hm⟩
        change ‖F.toLink.shadow k t - p‖ ≤ r / 2 at h1
        rcases hm with ⟨hk, ht⟩ | ⟨hk, ht⟩ <;> rw [hk, ht] at h1
        · rw [Link.shadow_add_int] at h1
          simpa [Link.shadow, hF', (hs.upper_eq x hx).1, Prod.norm_def] using h1
        · rw [Link.shadow_add_int] at h1
          simpa [Link.shadow, hF', (hs.lower_eq x hx).1, Prod.norm_def] using h1 }
  have hmove : F.IsSiteMove F' (Equiv.refl _) p p := by
    refine ⟨.refl, r, hs.pos, fun k t => rfl, fun k => ?_, fun x _ _ => ?_⟩
    · show AreFramingsHomotopic (F.curve k) _ (if k = j then _ else _)
      simp only [AmbientIsotopy.refl, fderiv_fun_id, ContinuousLinearMap.id_apply]
      split_ifs with hk
      · rw [hk]; exact hbb
      · exact (F.isFraming k).homotopic_refl
    · show x = _
      ext m
      fin_cases m <;> simp
  have hnum : ∀ k, F'.framingNumber k = F.framingNumber k := fun k => by
    obtain ⟨ψ, -, -, hψ, hψ', -⟩ := id hmove
    exact framingNumber_eq_of_isotopy (F := F) (G := F') (Equiv.refl _) ψ (fun _ => .id)
      hψ hψ' k
  filter_upwards [hmove.eventually_exists_follow hs hs',
    eventually_exists_blockCable_of_framing_eq (F := F') hs' (if_pos rfl) W hf hc] with ε hfol hε
  filter_upwards [hfol, hε] with κ hfol hκ B' e hband
  obtain ⟨B'', e'', hband', hiso, hdir⟩ := hfol B' e hband
  obtain ⟨C, c, g, φ, hφ, χ, rv, hc1, hC, hχ, hχj, hn, hvia, hrv⟩ := hκ B'' e'' hband'
  refine ⟨C, c, g, φ, hφ, χ, rv ∘ e.symm.trans ((Equiv.refl _).trans e''), hc1, hC, hχ, hχj,
    fun m => ⟨?_, ?_⟩, ?_, fun hd k => hrv (hdir hd) _⟩
  · rw [(hn m).1, hnum]
  · rw [(hn m).2, hnum, hnum, show F'.linkingMatrix i j = F.linkingMatrix i j from by
      simp only [linkingMatrix, dif_neg hs.ne, F']]
  · rw [show e.symm.trans χ = (e.symm.trans ((Equiv.refl _).trans e'')).trans (e''.symm.trans χ)
      from Equiv.ext fun k => congrArg χ (e''.symm_apply_apply _).symm]
    exact (hiso.reverseComponents rv).trans hvia

/-- A link drawn by a closed word, the component slid over framed by the blackboard, with a slide
at the crossing of a letter that keeps components and directions: the block cable without one
letter of the grid of that crossing draws the slide with its directions. -/
theorem exists_componentEquiv_blockCable_of_isOrientedSlideAt (hs : F.CrossingSite i j p r)
    (hbb : AreFramingsHomotopic (F.curve j) (F.framing j) (blackboardField (F.curve j)))
    (W : w.closureDiagram.Drawing F.toLink) (hf : w.LabelsPositions F.toLink W.strand f)
    {c₀ : Fin w.length} (hc : SameParam (W.strand (c₀, true)) (i, hs.upper))
    {τ : Fin F.numComponents ≃ Fin B.numComponents} (hB : F.IsOrientedSlideAt i j p B τ) :
    ∃ (C : SpatialFramedLink) (c : Fin (w.blockCable fun q => if f q = j then 2 else 1).length)
      (g : Fin (∑ q, if f q = j then 2 else 1) → Fin C.numComponents)
      (φ : Fin C.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hφ : ∀ k, IsFraming (C.curve k) (φ k)),
      (blockLetters (w.take c₀) fun q => if f q = j then 2 else 1).length ≤ c ∧
      (c : ℕ) < (blockLetters (w.take c₀) fun q => if f q = j then 2 else 1).length + 2 ∧
      IsLabelledClosure (ofWord ((w.blockCable fun q => if f q = j then 2 else 1).eraseIdx c :
        BraidWord (∑ q, if f q = j then 2 else 1))) C g ∧
      ∃ χ : Fin F.numComponents ≃ Fin C.numComponents,
        (∀ P, f (finSigmaFinEquiv.symm P).1 ≠ j → g P = χ (f (finSigmaFinEquiv.symm P).1)) ∧
        (∀ P, f (finSigmaFinEquiv.symm P).1 = j → g P = χ i ∨ g P = χ j) ∧
        (∀ m, (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ m) =
            C.framingNumber (χ m) + (if m = i then 1 else 0) + (F.framingNumber m -
              (F.toLink.blackboard W.generic.immersed).framingNumber m) ∧
          (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ m) = F.framingNumber m +
            if m = i then F.framingNumber j + 2 * F.linkingMatrix i j else 0) ∧
        (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).IsIsotopicVia B (χ.symm.trans τ) := by
  obtain ⟨ε, hε, hBε⟩ :=
    ((hs.eventually_exists_componentEquiv_blockCable hbb W hf hc).and hB).exists
  obtain ⟨κ, hκ, B', e, hband, hdir, hBB'⟩ := (hε.and hBε).exists
  obtain ⟨C, c, g, φ, hφ, χ, rv, hc1, hC, hχ, hχj, hn, hvia, hrv⟩ := hκ B' e hband
  refine ⟨C, c, g, φ, hφ, hc1.ge, by omega, hC, χ, hχ, fun P hP => ?_, hn, ?_⟩
  · rw [hχj P hP]
    rcases em (((finSigmaFinEquiv.symm P).2 : ℕ) = 1) with h1 | h1
    exacts [.inl (congrArg χ (if_pos h1)), .inr (congrArg χ (if_neg h1))]
  · have h := (isIsotopicVia_of_reverseComponents_false hBB' hvia (funext (hrv hdir))).symm
    rwa [show (τ.symm.trans χ).symm = χ.symm.trans τ from Equiv.ext fun k => rfl] at h

/-- A link drawn by a closed word, the component slid over framed by the blackboard, slid at the
crossing of a letter is drawn by the block cable without one letter of the grid of that crossing.
The components correspond, the copy joining the slid one, which gets one framing turn more; the
framing numbers differ from those of the blackboard as before, so they change by the slide formula
for linking matrices. -/
theorem exists_componentEquiv_blockCable_of_isSlideAt (hs : F.CrossingSite i j p r)
    (hbb : AreFramingsHomotopic (F.curve j) (F.framing j) (blackboardField (F.curve j)))
    (W : w.closureDiagram.Drawing F.toLink) (hf : w.LabelsPositions F.toLink W.strand f)
    {c₀ : Fin w.length} (hc : SameParam (W.strand (c₀, true)) (i, hs.upper))
    (hB : F.IsSlideAt i j p B) :
    ∃ (C : SpatialFramedLink) (c : Fin (w.blockCable fun q => if f q = j then 2 else 1).length)
      (g : Fin (∑ q, if f q = j then 2 else 1) → Fin C.numComponents)
      (φ : Fin C.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hφ : ∀ k, IsFraming (C.curve k) (φ k)),
      (blockLetters (w.take c₀) fun q => if f q = j then 2 else 1).length ≤ c ∧
      (c : ℕ) < (blockLetters (w.take c₀) fun q => if f q = j then 2 else 1).length + 2 ∧
      IsLabelledClosure (ofWord ((w.blockCable fun q => if f q = j then 2 else 1).eraseIdx c :
        BraidWord (∑ q, if f q = j then 2 else 1))) C g ∧
      (∃ χ : Fin F.numComponents ≃ Fin C.numComponents,
        (∀ P, f (finSigmaFinEquiv.symm P).1 ≠ j → g P = χ (f (finSigmaFinEquiv.symm P).1)) ∧
        (∀ P, f (finSigmaFinEquiv.symm P).1 = j → g P = χ i ∨ g P = χ j) ∧
        ∀ m, (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ m) =
            C.framingNumber (χ m) + (if m = i then 1 else 0) + (F.framingNumber m -
              (F.toLink.blackboard W.generic.immersed).framingNumber m) ∧
          (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ m) = F.framingNumber m +
            if m = i then F.framingNumber j + 2 * F.linkingMatrix i j else 0) ∧
      (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).IsIsotopicUnoriented B := by
  obtain ⟨ε, hε, hBε⟩ :=
    ((hs.eventually_exists_componentEquiv_blockCable hbb W hf hc).and hB).exists
  obtain ⟨κ, hκ, B', e, hBB', hband⟩ := (hε.and hBε).exists
  obtain ⟨C, c, g, φ, hφ, χ, rv, hc1, hC, hχ, hχj, hn, hvia, -⟩ := hκ B' e hband
  refine ⟨C, c, g, φ, hφ, hc1.ge, by omega, hC, ⟨χ, hχ, fun P hP => ?_, hn⟩,
    (hBB'.trans ((B'.isIsotopicUnoriented_reverseComponents rv).trans
      (IsIsotopic.isIsotopicUnoriented ⟨_, hvia⟩))).symm⟩
  rw [hχj P hP]
  rcases em (((finSigmaFinEquiv.symm P).2 : ℕ) = 1) with h1 | h1
  exacts [.inl (congrArg χ (if_pos h1)), .inr (congrArg χ (if_neg h1))]

/-- A braided link with blackboard framings has a word with a positive letter at a site, and for
small offsets and bands a link banded at the site is drawn by the block cable without the first
letter of the grid of that letter, after reversing some components, none if the banded component
runs as before outside the band; the components correspond, the second strands over the component
slid over joining the slid one, which gets one framing turn more. -/
theorem exists_word_eventually_blockCable (hs : F.CrossingSite i j p r) (hb : F.toLink.IsBraided)
    (hg : F.toLink.IsGeneric)
    (hbb : ∀ k, AreFramingsHomotopic (F.curve k) (F.framing k) (blackboardField (F.curve k))) :
    ∃ (n : ℕ) (u v : BraidWord (n + 1)) (e : Fin (n + 1 - 1))
      (f : Fin (n + 1) → Fin F.numComponents) (s : Fin (n + 1) → ℕ) (N : ℕ),
      IsLabelledClosure (ofWord (u ++ (e, true) :: v : BraidWord (n + 1))) F f ∧
      f (toPerm (ofWord u) (left e)) = j ∧ f (toPerm (ofWord u) (right e)) = i ∧
      (∀ q, s q = if f q = j then 2 else 1) ∧ ∑ q, s q = N + 1 ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ (B' : SpatialFramedLink)
        (e' : Fin F.numComponents ≃ Fin B'.numComponents),
        F.IsBandedAlong B' e' i j ε (BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ) →
      ∃ (C : SpatialFramedLink) (g : Fin (N + 1) → Fin C.numComponents)
        (φ : Fin C.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
        (hφ : ∀ k, IsFraming (C.curve k) (φ k)) (χ : Fin F.numComponents ≃ Fin C.numComponents)
        (rv : Fin B'.numComponents → Bool),
        IsLabelledClosure (ofWord (toWord (N + 1) (blockLetters u s ++
          ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx 0 ++
            blockLetters v (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))) C g ∧
        (∀ (P : Fin (N + 1)) (q : Fin (n + 1)) (a : ℕ), a < s q →
          (P : ℕ) = blockStart s q + a → g P = χ (if f q = j ∧ a = 1 then i else f q)) ∧
        (∀ k, (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ k) =
          C.framingNumber (χ k) + if k = i then 1 else 0) ∧
        (B'.reverseComponents rv).IsIsotopicVia ⟨C.toLink, φ, hφ⟩ (e'.symm.trans χ) ∧
        (KeepsFraming (BandAxes.crossingBand (p.1 - ε, p.2 - ε) κ '' bandCube)
            (F.curve i) (deriv (F.curve i)) (B'.curve (e' i)) (deriv (B'.curve (e' i))) →
          ∀ k, rv k = false) := by
  obtain ⟨n, w, hw⟩ := hb.exists_closureDiagram_isProjectionOf hg
  obtain ⟨W⟩ := hw.nonempty_drawing
  obtain ⟨f, hf⟩ := exists_labelsPositions W.toVisits.isProjectionVia
  obtain ⟨c₀, hc⟩ : ∃ c₀ : Fin w.length, SameParam (W.strand (c₀, true)) (i, hs.upper) :=
    hs.exists_crossing W
  obtain ⟨-, hpos, hfi, hfj⟩ := hs.crossing_labels W hf hc
  obtain _ | n := n
  · exact (w.get c₀).1.elim0
  set u : BraidWord (n + 1) := w.take c₀ with hu
  set v : BraidWord (n + 1) := w.drop (c₀ + 1) with hv
  obtain ⟨e, he⟩ : ∃ e, w.get c₀ = (e, true) := ⟨_, Prod.ext rfl hpos⟩
  rw [he] at hfi hfj
  change f (toPerm (ofWord u) (right e)) = i at hfi
  change f (toPerm (ofWord u) (left e)) = j at hfj
  have hsplit : (u ++ (e, true) :: v : BraidWord (n + 1)) = w := by
    rw [hu, hv, ← he]
    simp [List.get_eq_getElem]
  set s : Fin (n + 1) → ℕ := fun q => if f q = j then 2 else 1 with hsdef
  have hspos : ∀ q, 1 ≤ s q := fun q => by simp only [s]; split <;> omega
  obtain ⟨N, hN⟩ : ∃ N, ∑ q, s q = N + 1 := Nat.exists_eq_succ_of_ne_zero <| by
    have := Finset.single_le_sum (f := s) (fun q _ => Nat.zero_le _) (Finset.mem_univ 0)
    have := hspos 0
    omega
  have hgrid : (blockGrid (s ∘ toPerm (ofWord u)) (e, true)).length = 2 := by
    simp [length_blockGrid, s, hfi, hfj, hs.ne]
  have hletters : (blockLetters w s).eraseIdx (blockLetters u s).length = blockLetters u s ++
      ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx 0 ++
        blockLetters v (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e))) := by
    conv_lhs => rw [← hsplit, blockLetters_append, blockLetters_cons]
    rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self,
      List.eraseIdx_append_of_lt_length (by omega)]
    rfl
  have hF : ∀ m, F.framingNumber m = (F.toLink.blackboard W.generic.immersed).framingNumber m :=
    fun m => by
      obtain ⟨ψ, h', H, K⟩ := isIsotopicVia_blackboard W.generic hbb
      exact framingNumber_eq_of_isotopy (F := F.toLink.blackboard W.generic.immersed) (G := F)
        (Equiv.refl _) ψ h' H K m
  refine ⟨n, u, v, e, f, s, N, ?_, hfj, hfi, fun _ => rfl, hN, ?_⟩
  · rw [hsplit]
    exact ⟨w, rfl, F.toLink, W.generic, W.strand, Equiv.refl _, W.toVisits.isProjectionVia,
      by simpa using hf, isIsotopicVia_blackboard W.generic hbb⟩
  filter_upwards [hs.eventually_exists_componentEquiv_blockCable (hbb j) W hf hc] with ε hε
  filter_upwards [hε] with κ hκ B' e' hband
  obtain ⟨C, c, g, φ, hφ, χ, rv, hc1, hC, hχ, hχj, hn, hvia, hrv⟩ := hκ B' e' hband
  change (c : ℕ) = (blockLetters u s).length at hc1
  replace hC : IsLabelledClosure (ofWord (toWord (∑ a, s a) (blockLetters u s ++
      ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx 0 ++
        blockLetters v (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))) C g := by
    rw [← hletters, ← hc1, toWord_eraseIdx fun _ => add_two_le_of_mem_blockLetters]
    exact hC
  have key : ∀ m, ∑ a, s a = m → ∃ g' : Fin m → Fin C.numComponents,
      IsLabelledClosure (ofWord (toWord m (blockLetters u s ++
        ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx 0 ++
          blockLetters v (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))) C g' ∧
      ∀ (P : Fin m) (q : Fin (n + 1)) (a : ℕ), a < s q → (P : ℕ) = blockStart s q + a →
        g' P = χ (if f q = j ∧ a = 1 then i else f q) := by
    rintro m rfl
    refine ⟨g, hC, fun P q a ha hP => ?_⟩
    have hQ := eq_blockStart_add s (finSigmaFinEquiv ⟨q, ⟨a, ha⟩⟩)
    rw [Equiv.symm_apply_apply] at hQ
    obtain rfl : P = finSigmaFinEquiv ⟨q, ⟨a, ha⟩⟩ := Fin.ext (hP.trans hQ.symm)
    by_cases hq : f q = j
    · refine (hχj _ (by rw [Equiv.symm_apply_apply]; exact hq)).trans (congrArg χ ?_)
      rw [Equiv.symm_apply_apply]
      simp [hq]
    · refine (hχ _ (by rw [Equiv.symm_apply_apply]; exact hq)).trans (congrArg χ ?_)
      rw [Equiv.symm_apply_apply, if_neg fun h' => hq h'.1]
  obtain ⟨g', hC', hlab⟩ := key (N + 1) hN
  refine ⟨C, g', φ, hφ, χ, rv, hC', hlab, fun k => ?_, hvia, hrv⟩
  rw [(hn k).1, ← hF, sub_self, add_zero]

/-- A braided link with blackboard framings has a word with a positive letter at a site, and a
slide at the site that keeps components and directions is drawn by the block cable without one
letter of the grid of that letter, the components corresponding, with one framing turn more on the
slid component. -/
theorem exists_word_of_isOrientedSlideAt (hs : F.CrossingSite i j p r) (hb : F.toLink.IsBraided)
    (hg : F.toLink.IsGeneric)
    (hbb : ∀ k, AreFramingsHomotopic (F.curve k) (F.framing k) (blackboardField (F.curve k)))
    {σ : Fin F.numComponents ≃ Fin B.numComponents} (hB : F.IsOrientedSlideAt i j p B σ) :
    ∃ (n : ℕ) (u v : BraidWord (n + 1)) (e : Fin (n + 1 - 1))
      (f : Fin (n + 1) → Fin F.numComponents) (s : Fin (n + 1) → ℕ) (N d : ℕ)
      (C : SpatialFramedLink) (g : Fin (N + 1) → Fin C.numComponents)
      (φ : Fin C.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hφ : ∀ k, IsFraming (C.curve k) (φ k))
      (χ : Fin F.numComponents ≃ Fin C.numComponents),
      B.IsIsotopicVia ⟨C.toLink, φ, hφ⟩ (σ.symm.trans χ) ∧
      IsLabelledClosure (ofWord (u ++ (e, true) :: v : BraidWord (n + 1))) F f ∧
      f (toPerm (ofWord u) (left e)) = j ∧ f (toPerm (ofWord u) (right e)) = i ∧
      (∀ q, s q = if f q = j then 2 else 1) ∧ ∑ q, s q = N + 1 ∧ (d = 0 ∨ d = 1) ∧
      IsLabelledClosure (ofWord (toWord (N + 1) (blockLetters u s ++
        ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
          blockLetters v (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))) C g ∧
      (∀ (P : Fin (N + 1)) (q : Fin (n + 1)) (a : ℕ), a < s q →
        (P : ℕ) = blockStart s q + a →
          g P = χ (if f q = j ∧ a + d = 1 then i else f q)) ∧
      ∀ k, (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ k) =
        C.framingNumber (χ k) + if k = i then 1 else 0 := by
  obtain ⟨n, u, v, e, f, s, N, hcl, hfj, hfi, hs', hN, hev⟩ :=
    hs.exists_word_eventually_blockCable hb hg hbb
  obtain ⟨ε, hε, hBε⟩ := (hev.and hB).exists
  obtain ⟨κ, hκ, B', e', hband, hdir, hBB'⟩ := (hε.and hBε).exists
  obtain ⟨C, g, φ, hφ, χ, rv, hC, hlab, hn, hvia, hrv⟩ := hκ B' e' hband
  exact ⟨n, u, v, e, f, s, N, 0, C, g, φ, hφ, χ,
    isIsotopicVia_of_reverseComponents_false hBB' hvia (funext (hrv hdir)), hcl, hfj, hfi, hs', hN,
    .inl rfl, hC, hlab, hn⟩

/-- A braided link with blackboard framings has a word with a positive letter at a site, and the
slide at the site is drawn, up to directions, by the block cable without one letter of the grid
of that letter, with one framing turn more on the slid component. -/
theorem exists_word_of_isSlideAt (hs : F.CrossingSite i j p r) (hb : F.toLink.IsBraided)
    (hg : F.toLink.IsGeneric)
    (hbb : ∀ k, AreFramingsHomotopic (F.curve k) (F.framing k) (blackboardField (F.curve k)))
    (hB : F.IsSlideAt i j p B) :
    ∃ (n : ℕ) (u v : BraidWord (n + 1)) (e : Fin (n + 1 - 1))
      (f : Fin (n + 1) → Fin F.numComponents) (s : Fin (n + 1) → ℕ) (N d : ℕ)
      (C : SpatialFramedLink) (g : Fin (N + 1) → Fin C.numComponents)
      (φ : Fin C.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hφ : ∀ k, IsFraming (C.curve k) (φ k)),
      IsLabelledClosure (ofWord (u ++ (e, true) :: v : BraidWord (n + 1))) F f ∧
      f (toPerm (ofWord u) (left e)) = j ∧ f (toPerm (ofWord u) (right e)) = i ∧
      (∀ q, s q = if f q = j then 2 else 1) ∧ ∑ q, s q = N + 1 ∧ (d = 0 ∨ d = 1) ∧
      IsLabelledClosure (ofWord (toWord (N + 1) (blockLetters u s ++
        ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
          blockLetters v (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))) C g ∧
      (∀ k, (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber k = C.framingNumber k +
        if g (Fin.ofNat (N + 1) (blockStart s (toPerm (ofWord u) (right e)))) = k then 1 else 0) ∧
      (⟨C.toLink, φ, hφ⟩ : SpatialFramedLink).IsIsotopicUnoriented B := by
  obtain ⟨n, u, v, e, f, s, N, hcl, hfj, hfi, hs', hN, hev⟩ :=
    hs.exists_word_eventually_blockCable hb hg hbb
  obtain ⟨ε, hε, hBε⟩ := (hev.and hB).exists
  obtain ⟨κ, hκ, B', e', hBB', hband⟩ := (hε.and hBε).exists
  obtain ⟨C, g, φ, hφ, χ, rv, hC, hlab, hn, hvia, -⟩ := hκ B' e' hband
  have hi : s (toPerm (ofWord u) (right e)) = 1 := by rw [hs', if_neg (hfi.symm ▸ hs.ne)]
  have hgi : g (Fin.ofNat (N + 1) (blockStart s (toPerm (ofWord u) (right e)))) = χ i := by
    have := add_le_sum s (toPerm (ofWord u) (right e))
    refine (hlab _ (toPerm (ofWord u) (right e)) 0 (by omega) ?_).trans (by simp [hfi])
    exact (Fin.val_ofNat ..).trans ((Nat.mod_eq_of_lt (by omega)).trans (Nat.add_zero _).symm)
  refine ⟨n, u, v, e, f, s, N, 0, C, g, φ, hφ, hcl, hfj, hfi, hs', hN, .inl rfl, hC, fun k => ?_,
    (hBB'.trans ((B'.isIsotopicUnoriented_reverseComponents rv).trans
      (IsIsotopic.isIsotopicUnoriented ⟨_, hvia⟩))).symm⟩
  obtain ⟨m, rfl⟩ := χ.surjective k
  rw [hn, hgi]
  simp [eq_comm]

end CrossingSite

end SpatialFramedLink

end Canon

end
