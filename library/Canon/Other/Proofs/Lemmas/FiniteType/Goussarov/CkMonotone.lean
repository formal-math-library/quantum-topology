import Canon.Other.Proofs.Lemmas.FiniteType.Proper.BraidMove
import Canon.Other.Proofs.Lemmas.FiniteType.Box.SubBox
import Canon.Other.Proofs.Lemmas.FiniteType.Tree.Word

/-!
# A move of higher degree is made of moves of lower degree

The braid of a grown tree is the commutator of that of the tree with a clasp. So two
replacements in smaller boxes, of the previous braid and of its inverse, and cancellations take
it to straight strands; the replacement of the inverse is undone by that of the braid. Turning
the box upside down takes a braid to its inverse and reverses the orientation of the ball, so
`C_k`-equivalence does not depend on the orientation.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function
open Real (smoothTransition)

namespace Canon.BraidWord

open Layer

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

namespace Layer

lemma widen_invWord {m' : ℕ} (hm : m' ≤ m) (v : BraidWord m') :
    widen hm (invWord v) = inv (widen hm v) := by
  rw [widen, widen, ← ofWord_invWord]
  simp [invWord, Function.comp_def]

lemma strands_replicate (k : ℕ) :
    Layer.strands (List.replicate k (none : Layer m)) = strand ([] : BraidWord m) := by
  funext p z
  simp [Layer.strands, Layer.graph, x_replicate, y_replicate, strand_nil]

/-- The inverse layers run through the strands backwards. -/
lemma coord_inv : ∀ (l : List (Layer m)) (p : Fin m) (u : ℝ),
    x (inv l) (bottom l p) u = x l p (l.length - u) ∧
      y (inv l) (bottom l p) u = y l p (l.length - u)
  | [], p, u => by simp [inv, bottom, x, y]
  | a :: w, p, u => by
    set q := a.perm p
    obtain ⟨hx, hy⟩ := coord_inv w q u
    have hb : bottom (inv w) (bottom w q) = q := by simp [bottom_inv]
    have hperm : (withCoeff a (-coeff a)).perm q = p := by
      rcases a with _ | ⟨i, c⟩ <;> simp [q, withCoeff, perm]
    have hpush : push (withCoeff a (-coeff a)) q = push a p := by
      rcases a with _ | ⟨i, c⟩
      · rfl
      have hne : BraidGroup.right i ≠ BraidGroup.left i := fun h => by
        simpa [BraidGroup.left, BraidGroup.right] using congrArg Fin.val h
      simp only [q, withCoeff, coeff, push, perm]
      by_cases h₁ : p = BraidGroup.left i
      · simp [h₁, hne]
      by_cases h₂ : p = BraidGroup.right i
      · simp [h₂, hne]
      simp [h₁, h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    have harg : ((a :: w).length : ℝ) - u - 1 = w.length - u := by simp; ring
    have hS : smoothTransition (((a :: w).length : ℝ) - u) =
        1 - smoothTransition (u - w.length) := by
      have hden := (smoothTransition.pos_denom (u - w.length)).ne'
      rw [show ((a :: w).length : ℝ) - u = 1 - (u - w.length) by simp; ring]
      simp only [smoothTransition, sub_sub_cancel, add_comm (expNegInvGlue (1 - (u - w.length)))]
      field_simp
      ring
    have hB : layerBump (((a :: w).length : ℝ) - u) = layerBump (u - w.length) := by
      rw [show ((a :: w).length : ℝ) - u = 1 - (u - w.length) by simp; ring, layerBump,
        layerBump, mul_comm]
      ring_nf
    have hbot : bottom (a :: w) p = bottom w q := rfl
    rw [inv_cons, hbot, x_append, y_append, hb, length_inv, hx, hy]
    constructor
    · simp only [x, hperm, harg, hS]
      ring
    · simp only [y, hpush, harg, hB]
      ring

end Layer

lemma toPerm_invWord {v : BraidWord m} (hv : BraidGroup.toPerm (BraidGroup.ofWord v) = 1) :
    BraidGroup.toPerm (BraidGroup.ofWord (invWord v)) = 1 := by
  have h := bottom_ofWord (invWord v)
  rw [ofWord_invWord, bottom_inv, bottom_ofWord, hv] at h
  simpa using h.symm

lemma invWord_ne_nil {v : BraidWord m} (h : v ≠ []) : invWord v ≠ [] := by simp [invWord, h]

/-- The inverse of a pure word is drawn by the strands upside down. -/
lemma strand_invWord {v : BraidWord m} (hv : BraidGroup.toPerm (BraidGroup.ofWord v) = 1)
    (p : Fin m) (z : ℝ) :
    strand (invWord v) p (1 - z) = coordMap id (fun z => 1 - z) (strand v p z) := by
  obtain ⟨hx, hy⟩ := coord_inv (Layer.ofWord v) p (v.length * z)
  rw [bottom_ofWord, hv, inv_one, Equiv.Perm.one_apply] at hx hy
  rw [← ofWord_invWord, x_ofWord, x_ofWord] at hx
  rw [← ofWord_invWord, y_ofWord, y_ofWord] at hy
  have hl : ((Layer.ofWord v).length : ℝ) - v.length * z = v.length * (1 - z) := by
    simp [Layer.ofWord]; ring
  rw [hl] at hx hy
  ext j
  fin_cases j <;> simp [coordMap, strand, hx, hy, show (invWord v).length = v.length by
    simp [invWord]]

/-- Upside down, a pure braid is its inverse. -/
lemma image_flip_geometricBraid {v : BraidWord m}
    (hv : BraidGroup.toPerm (BraidGroup.ofWord v) = 1) :
    coordMap id (fun z => 1 - z) '' geometricBraid v = geometricBraid (invWord v) := by
  have key := fun p z => strand_invWord hv p z
  ext y
  simp only [geometricBraid, image_iUnion, image_image, mem_iUnion, mem_image]
  constructor <;> rintro ⟨p, z, hz, rfl⟩ <;>
    refine ⟨p, 1 - z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, ?_⟩
  · exact key p z
  · rw [← key, sub_sub_cancel]

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}
  {o : ManifoldOrientation J M} {L L' : ProperLink J M c a}

lemma isIsotopic_of_type_eq (h : L.type = L'.type) : L.IsIsotopic L' :=
  (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- In a ball of the opposite orientation the braid is replaced by its inverse. -/
lemma replacesBraid_invWord_of_neg {v : BraidWord m}
    (hv : BraidGroup.toPerm (BraidGroup.ofWord v) = 1) (hr : L.ReplacesBraid (-o) v L') :
    L.ReplacesBraid o (invWord v) L' := by
  obtain ⟨e, hpos, hin, hin', hag⟩ := hr
  set τ := coordMap id fun z : ℝ => 1 - z
  have hsm : ContDiff ℝ ∞ τ := contDiff_coordMap contDiff_id (by fun_prop)
  have hττ : ∀ x, τ (τ x) = x := fun x => by
    ext j
    fin_cases j <;> simp [τ, coordMap]
  have hbox : τ '' box m = box m := by
    have hsub : τ '' box m ⊆ box m := by
      rintro _ ⟨x, ⟨h₀, h₁, h₂⟩, rfl⟩
      refine ⟨by simpa [τ, coordMap] using h₀, by simpa [τ, coordMap] using h₁, ?_⟩
      simp [τ, coordMap]
      exact ⟨h₂.2, h₂.1⟩
    exact hsub.antisymm fun x hx => ⟨τ x, hsub ⟨x, hx, rfl⟩, hττ x⟩
  have hgB : ∀ u : BraidWord m, BraidGroup.toPerm (BraidGroup.ofWord u) = 1 →
      τ '' geometricBraid (invWord u) = geometricBraid u := fun u hu => by
    rw [← image_flip_geometricBraid hu, image_image]
    exact (image_congr fun x _ => hττ x).trans (image_id' _)
  have hrev : IsOrientationPreserving (standardOrientation 3) (-standardOrientation 3) τ :=
    isOrientationPreserving_coordMap_neg contDiff_id (by fun_prop) fun x => by simp
  have heo : IsOrientationPreserving (-standardOrientation 3) o e := by
    rw [← isOrientationPreserving_neg_neg_iff, neg_neg]
    exact hpos.isOrientationPreserving
  have he' : Skein.IsPositiveEmbedding o (e ∘ τ) :=
    Skein.isPositiveEmbedding_of_isOrientationPreserving (hpos.2.1.comp hsm.contMDiff)
      (hpos.1.injective.comp (Involutive.injective hττ))
      (heo.comp hrev (hpos.2.1.mdifferentiable (by simp))
        (hsm.contMDiff.mdifferentiable (by simp)))
  refine ⟨e ∘ τ, he', ?_, ?_, ?_⟩
  · rw [image_comp, hbox, image_comp, hgB v hv]
    exact hin
  · rw [image_comp, hbox, image_comp, show geometricBraid ([] : BraidWord m) =
      geometricBraid (invWord ([] : BraidWord m)) from rfl, hgB [] (by simp [BraidGroup.ofWord])]
    exact hin'
  · rw [image_comp, hbox]
    exact hag

namespace SeesBraidIn

variable {e : V → M} {w : BraidWord m} (h : SeesBraidIn e w L)

include h

/-- Blank layers on top do not change the class. -/
lemma relinkClass_replicate_append {u : List (Layer m)} (hb : bottom u = 1) (hu : IsSigned u)
    (k : ℕ) : h.relinkClass (Layer.strands (List.replicate k none ++ u)) =
      h.relinkClass (Layer.strands u) := by
  set ℓ : ℝ := (u.length : ℝ) with hℓ
  set d : ℝ → ℝ := fun s => smoothTransition s * k with hd
  set P : ℝ → Fin m → ℝ → V := fun s => Layer.graph 1
    (fun p t => x u p ((ℓ + d s) * t - d s)) fun p t => y u p ((ℓ + d s) * t - d s) with hP
  have h0 : P 0 = Layer.strands u := by
    funext p z
    simp [hP, hd, Layer.strands, Layer.graph, hℓ]
  have h1 : P 1 = Layer.strands (List.replicate k none ++ u) := by
    funext p z
    simp [hP, hd, Layer.strands, Layer.graph, hℓ, x_append, y_append, x_replicate, y_replicate,
      bottom_replicate]
    constructor <;> ring_nf
  have hstraight : ∀ s p, ∀ t ∉ Ioo (0 : ℝ) 1,
      x u p ((ℓ + d s) * t - d s) = (p : ℝ) + 1 ∧ y u p ((ℓ + d s) * t - d s) = 0 := by
    intro s p t ht
    refine straight_of_bottom u hb p fun hmem => ht ?_
    have hd0 : 0 ≤ d s := mul_nonneg (smoothTransition.nonneg s) (Nat.cast_nonneg k)
    have hl0 : 0 ≤ ℓ := Nat.cast_nonneg _
    constructor <;> nlinarith [hmem.1, hmem.2]
  have hsm : ∀ p, ContDiff ℝ ∞ fun q : ℝ × ℝ => P q.1 p q.2 := fun p => by
    have harg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (ℓ + d q.1) * (1 * (1 - q.2)) - d q.1 := by
      have hds : ContDiff ℝ ∞ fun q : ℝ × ℝ => d q.1 :=
        (smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const
      fun_prop
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp [hP, Layer.graph]
    · simpa [Function.comp_def] using (contDiff_x u p).comp harg
    · simpa [Function.comp_def] using (contDiff_y u p).comp harg
    · exact contDiff_snd
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, IsStrands (P s) := fun s _ => by
    refine isStrands_graph zero_le_one (fun p => (contDiff_x u p).comp (by fun_prop))
      (fun p => (contDiff_y u p).comp (by fun_prop)) (hstraight s) (fun p t => ?_)
      fun p q t => injective_of_coeff_ne_zero u fun l hl e => by simpa [e] using hu l hl
    obtain ⟨hx, hy⟩ := bounds u (fun l hl => (hu l hl).le) p ((ℓ + d s) * t - d s)
    exact ⟨hx, hy.trans (by norm_num)⟩
  rw [← h0, ← h1]
  exact (h.relinkClass_family hsm hs fun s p z hz => graph_straight zero_le_one (hstraight s) p hz)
    |>.symm

/-- Layers and their inverse around blank layers cancel. -/
lemma relinkClass_nested {pre y post : List (Layer m)} (hpre : IsSigned pre) (hy : IsSigned y)
    (hpost : IsSigned post) (hb : bottom post * bottom pre = 1) (k : ℕ) :
    h.relinkClass (Layer.strands (pre ++ (y ++ List.replicate k none ++ inv y) ++ post)) =
      h.relinkClass (Layer.strands (pre ++ List.replicate (2 * y.length + k) none ++ post)) := by
  classical
  set f : List (Layer m) → (ProperLinkType J M c a →₀ ℤ) := fun u =>
    if bottom u = 1 then Finsupp.single (h.relinkClass (Layer.strands u)) 1 else 0 with hf
  have hc : CancelsInverses f := by
    intro pre post i c k hpre hpost hc1
    simp only [hf, bottom_append, bottom_cancelling, bottom_replicate, one_mul]
    split_ifs with hb
    · exact congrArg (fun x => Finsupp.single x 1)
        (apply_cancelling (h.relinkClass) (fun P h₁ h₂ h₃ => h.relinkClass_family h₁ h₂ h₃)
          hc1 hpre hpost hb)
    · rfl
  have key := altSum_nested hc hy hpre.isValid hpost.isValid k
  rw [altSum_of_isSigned f ((hpre.append ((hy.append (isSigned_replicate k)).append hy.inv)).append
      hpost),
    altSum_of_isSigned f ((hpre.append (isSigned_replicate _)).append hpost)] at key
  simp only [hf, bottom_append, bottom_replicate, bottom_inv, inv_mul_cancel, one_mul,
    hb, if_true] at key
  exact Finsupp.single_left_injective one_ne_zero key

end SeesBraidIn

/-- If replacing a braid is a `C_k`-equivalence, so is replacing its inverse. -/
theorem isCkEquivalent_of_replacesBraid_invWord {k : ℕ} {v : BraidWord m}
    (hv : BraidGroup.toPerm (BraidGroup.ofWord v) = 1) (hne : v ≠ [])
    (hR : ∀ g g' : ProperLink J M c a, g.ReplacesBraid o v g' → g.IsCkEquivalent o k g')
    (hr : L.ReplacesBraid o (invWord v) L') : L.IsCkEquivalent o k L' := by
  obtain ⟨e, hpos, hin, hin', hag⟩ := hr
  have h : SeesBraidIn e (invWord v) L :=
    ⟨hpos.1, hpos.2.1, hpos.bijective_mfderiv, toPerm_invWord hv, hin⟩
  set X := widen le_rfl v with hX
  have hXs : IsSigned X := isSigned_ofWord _
  have hXb : bottom X = 1 := bottom_widen le_rfl hv
  have hX'b : bottom (inv X) = 1 := by rw [bottom_inv, hXb, inv_one]
  have hXl : X.length = v.length := length_widen le_rfl v
  have hw : strand (invWord v) = Layer.strands (inv X) := by
    rw [← strand_eq_strands, ofWord_invWord, hX]
    simp [widen]
  have hN : bottom (List.replicate v.length none ++ inv X) = 1 := by
    simp [bottom_append, bottom_replicate, hX'b]
  have h₁ : IsStrands (Layer.strands ([] ++ X ++ inv X)) :=
    isStrands_strands _ (by simp [bottom_append, hXb, hX'b])
      (show IsSigned (X ++ inv X) from hXs.append hXs.inv)
  have h₀ : IsStrands (Layer.strands ([] ++ List.replicate v.length none ++ inv X)) :=
    isStrands_strands _ (by simpa using hN)
      (show IsSigned (List.replicate v.length none ++ inv X) from
        (isSigned_replicate _).append hXs.inv)
  have step : (h.relinkLink h₁).IsCkEquivalent o k (h.relinkLink h₀) :=
    hR _ _ (h.replacesBraid_block hpos le_rfl hv hne [] (inv X) h₁ h₀)
  have hwS : IsStrands (strand (invWord v)) := hw ▸ isStrands_strands _ hX'b hXs.inv
  have eL : h.relinkLink hwS = L := by
    obtain ⟨circle, arc, hL⟩ := L
    simp only [SeesBraidIn.relinkLink, SeesBraidIn.relink_self]
  have t₁ : L.type = (h.relinkLink h₀).type := by
    rw [← h.relinkClass_eq h₀, List.nil_append, h.relinkClass_replicate_append hX'b hXs.inv,
      ← hw, h.relinkClass_eq hwS, eL]
  have t₂ : (h.relinkLink h₁).type = L'.type := by
    have hn := h.relinkClass_nested (pre := []) (post := []) (fun l hl => by simp at hl) hXs
      (fun l hl => by simp at hl) (by simp [bottom]) 0
    simp only [List.replicate_zero, List.append_nil, List.nil_append] at hn
    rw [← h.relinkClass_eq h₁, List.nil_append, hn, strands_replicate,
      h.relinkClass_eq isStrands_nil]
    exact Quot.eqvGen_sound (.rel _ _ (h.isIsotopic_relinkLink_nil hin' hag isStrands_nil))
  exact .trans _ _ _ (.rel _ _ (Or.inr (isIsotopic_of_type_eq t₁)))
    (.trans _ _ _ (.symm _ _ step) (.rel _ _ (Or.inr (isIsotopic_of_type_eq t₂))))

lemma isCkEquivalent_of_replacesBraid {n : ℕ} {x : BraidWord (n + 2)} (hx : IsTreeWord n x)
    (hr : L.ReplacesBraid o x L') : L.IsCkEquivalent o (n + 1) L' :=
  .rel _ _ (Or.inl ⟨L, L', .refl _, .refl _, x, hx, Or.inl hr⟩)

/-- The braid of a tree of one degree more is replaced by moves of one degree less. -/
theorem isCkEquivalent_of_replacesBraid_succ {n : ℕ} {w : BraidWord (n + 3)}
    (hw : IsTreeWord (n + 1) w) (hr : L.ReplacesBraid o w L') : L.IsCkEquivalent o (n + 1) L' := by
  obtain ⟨e, hpos, hin, hin', hag⟩ := hr
  have h : SeesBraidIn e w L :=
    ⟨hpos.1, hpos.2.1, hpos.bijective_mfderiv, hw.isPure, hin⟩
  obtain ⟨x, hx, i, hlayers⟩ : ∃ x : BraidWord (n + 2), IsTreeWord n x ∧ ∃ i : Fin (n + 2),
      Layer.ofWord w = widen (by omega : n + 2 ≤ n + 3) x ++ widen le_rfl (lastClasp i) ++
        inv (widen (by omega : n + 2 ≤ n + 3) x) ++ inv (widen le_rfl (lastClasp i)) := by
    cases hw with
    | @grow _ x hx i =>
      exact ⟨x, hx, i, ((show ∀ v : BraidWord (n + 3), Layer.ofWord v = widen le_rfl v from
        fun v => by simp [widen]) _).trans (widen_grow (x := x) le_rfl i)⟩
  have hm : n + 2 ≤ n + 3 := by omega
  set X := widen hm x with hX
  set C : List (Layer (n + 3)) := widen le_rfl (lastClasp i) with hC
  set N : List (Layer (n + 3)) := List.replicate x.length none with hN
  have hXs : IsSigned X := isSigned_ofWord _
  have hCs : IsSigned C := isSigned_ofWord _
  have hNs : IsSigned N := isSigned_replicate _
  have hXb : bottom X = 1 := bottom_widen hm hx.isPure
  have hCb : bottom C = 1 := bottom_widen le_rfl (toPerm_lastClasp i)
  have hNb : bottom N = 1 := bottom_replicate _
  have hS : ∀ u : List (Layer (n + 3)), bottom u = 1 → IsSigned u → IsStrands (Layer.strands u) :=
    isStrands_strands
  have hW : strand w = Layer.strands (X ++ C ++ inv X ++ inv C) :=
    (strand_eq_strands w).symm.trans (congrArg Layer.strands hlayers)
  have s₁ : IsStrands (Layer.strands ([] ++ X ++ (C ++ inv X ++ inv C))) :=
    hS _ (by simp [bottom_append, hXb, hCb, bottom_inv])
      (show IsSigned (X ++ _) from hXs.append ((hCs.append hXs.inv).append hCs.inv))
  have s₂ : IsStrands (Layer.strands ([] ++ N ++ (C ++ inv X ++ inv C))) :=
    hS _ (by simp [bottom_append, hNb, hXb, hCb, bottom_inv])
      (show IsSigned (N ++ _) from hNs.append ((hCs.append hXs.inv).append hCs.inv))
  have e₁ : (h.relinkLink s₁).IsCkEquivalent o (n + 1) (h.relinkLink s₂) :=
    isCkEquivalent_of_replacesBraid hx
      (h.replacesBraid_block hpos hm hx.isPure hx.ne_nil [] (C ++ inv X ++ inv C) s₁ s₂)
  have hX' : widen hm (invWord x) = inv X := widen_invWord hm x
  have hl : (invWord x).length = x.length := by simp [invWord]
  have s₃ : IsStrands (Layer.strands ((N ++ C) ++ widen hm (invWord x) ++ inv C)) :=
    hS _ (by simp [hX', bottom_append, hNb, hXb, hCb, bottom_inv])
      (by rw [hX']; exact ((hNs.append hCs).append hXs.inv).append hCs.inv)
  have s₄ : IsStrands (Layer.strands ((N ++ C) ++
      List.replicate (invWord x).length none ++ inv C)) :=
    hS _ (by simp [bottom_append, hNb, hCb, bottom_inv]; exact bottom_replicate _)
      (((hNs.append hCs).append (isSigned_replicate _)).append hCs.inv)
  have e₂ : (h.relinkLink s₃).IsCkEquivalent o (n + 1) (h.relinkLink s₄) :=
    isCkEquivalent_of_replacesBraid_invWord hx.isPure hx.ne_nil
      (fun g g' => isCkEquivalent_of_replacesBraid hx)
      (h.replacesBraid_block hpos hm (toPerm_invWord hx.isPure)
        (invWord_ne_nil hx.ne_nil) (N ++ C) (inv C) s₃ s₄)
  have hwS : IsStrands (strand w) :=
    hW ▸ hS _ (by simp [bottom_append, hXb, hCb, bottom_inv])
      (((hXs.append hCs).append hXs.inv).append hCs.inv)
  have eL : h.relinkLink hwS = L := by
    obtain ⟨circle, arc, hL⟩ := L
    simp only [SeesBraidIn.relinkLink, SeesBraidIn.relink_self]
  have t₁ : L.type = (h.relinkLink s₁).type := by
    conv_lhs => rw [← eL]
    rw [← h.relinkClass_eq s₁, ← h.relinkClass_eq hwS, hW]
    simp
  have t₂ : (h.relinkLink s₂).type = (h.relinkLink s₃).type := by
    rw [← h.relinkClass_eq s₂, ← h.relinkClass_eq s₃, hX']
    simp
  have t₃ : (h.relinkLink s₄).type = L'.type := by
    have hn := h.relinkClass_nested (pre := N) (post := []) hNs hCs (fun l hl => by simp at hl)
      (by simp [bottom, hNb]) x.length
    rw [← h.relinkClass_eq s₄, hl]
    simp only [List.append_nil, List.append_assoc] at hn ⊢
    rw [hn, hN, List.replicate_append_replicate, strands_replicate]
    refine (h.relinkClass_eq isStrands_nil).trans ?_
    exact Quot.eqvGen_sound (.rel _ _ (h.isIsotopic_relinkLink_nil hin' hag isStrands_nil))
  exact .trans _ _ _ (.rel _ _ (Or.inr (isIsotopic_of_type_eq t₁))) (.trans _ _ _ e₁
    (.trans _ _ _ (.rel _ _ (Or.inr (isIsotopic_of_type_eq t₂))) (.trans _ _ _ e₂
      (.rel _ _ (Or.inr (isIsotopic_of_type_eq t₃))))))

/-- `C_{k+1}`-equivalent links are `C_k`-equivalent. -/
theorem isCkEquivalent_of_succ : ∀ {k : ℕ}, L.IsCkEquivalent o (k + 1) L' →
    L.IsCkEquivalent o k L'
  | 0, h => h
  | n + 1, h => by
    induction h with
    | rel L L' h =>
      rcases h with ⟨g, g', h₁, h₂, w, hw, h₃⟩ | h
      · refine .trans _ _ _ (.rel _ _ (Or.inr h₁)) (.trans _ _ _ ?_ (.rel _ _ (Or.inr h₂)))
        rcases h₃ with h₃ | h₃
        · exact isCkEquivalent_of_replacesBraid_succ hw h₃
        · exact .symm _ _ (isCkEquivalent_of_replacesBraid_succ hw h₃)
      · exact .rel _ _ (Or.inr h)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- `C_k`-equivalence does not depend on the orientation. -/
theorem isCkEquivalent_of_neg {k : ℕ} (h : L.IsCkEquivalent (-o) k L') :
    L.IsCkEquivalent o k L' := by
  induction h with
  | rel L L' h =>
    rcases h with ⟨g, g', h₁, h₂, w, hw, h₃⟩ | h
    · have key : ∀ g g' : ProperLink J M c a,
          g.ReplacesBraid (-o) w g' → g.IsCkEquivalent o k g' := fun g g' hr =>
        isCkEquivalent_of_replacesBraid_invWord hw.isPure hw.ne_nil
          (fun f f' hf => .rel _ _ (Or.inl ⟨f, f', .refl _, .refl _, w, hw, Or.inl hf⟩))
          (replacesBraid_invWord_of_neg hw.isPure hr)
      refine .trans _ _ _ (.rel _ _ (Or.inr h₁)) (.trans _ _ _ ?_ (.rel _ _ (Or.inr h₂)))
      rcases h₃ with h₃ | h₃
      · exact key _ _ h₃
      · exact .symm _ _ (key _ _ h₃)
    · exact .rel _ _ (Or.inr h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

end Canon.BraidWord
