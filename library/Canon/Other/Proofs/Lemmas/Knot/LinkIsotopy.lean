import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# Elementary properties of link isotopy

Isotopy respects reversal and mirror images, unoriented isotopy is an equivalence relation, and
an ambient isotopy preserves the number of components.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- The reparametrisation conjugated by the reversal of the line. -/
def CircleReparam.flip (h : CircleReparam) : CircleReparam where
  toFun t := -h.toFun (-t)
  smooth := (h.smooth.comp contDiff_neg).neg
  deriv_pos t := by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact h.deriv_pos _
  map_add_one t := by
    have := h.map_add_one (-t - 1)
    rw [show -t - 1 + 1 = -t by ring] at this
    rw [show -(t + 1) = -t - 1 by ring]
    linarith

/-- Translation of the parameter. -/
def CircleReparam.shift (a : ℝ) : CircleReparam where
  toFun t := t + a
  smooth := contDiff_id.add contDiff_const
  deriv_pos t := by simp
  map_add_one t := by ring

/-- The isotopy conjugated by the reflection in the horizontal plane. -/
def AmbientIsotopy.mirror (ψ : AmbientIsotopy) : AmbientIsotopy where
  toFun t x := Link.zReflection (ψ.toFun t (Link.zReflection x))
  invFun t x := Link.zReflection (ψ.invFun t (Link.zReflection x))
  smooth := by
    obtain ⟨f, hf⟩ := Link.zReflection_eq_linear
    rw [← hf]
    exact f.contDiff.comp (ψ.smooth.comp (contDiff_fst.prodMk (f.contDiff.comp contDiff_snd)))
  smooth_inv := by
    obtain ⟨f, hf⟩ := Link.zReflection_eq_linear
    rw [← hf]
    exact f.contDiff.comp
      (ψ.smooth_inv.comp (contDiff_fst.prodMk (f.contDiff.comp contDiff_snd)))
  left_inv t x := by simp [Link.zReflection_zReflection, ψ.left_inv]
  right_inv t x := by simp [Link.zReflection_zReflection, ψ.right_inv]
  map_zero x := by simp [Link.zReflection_zReflection, ψ.map_zero]

namespace Link

variable {L L' L'' : Link}

/-- Two links with the same curves are equal. -/
lemma mk_congr {n : ℕ} {c c' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : ∀ i t, c i t = c' i t)
    (p₁ p₂ p₃ p₄) (q₁ q₂ q₃ q₄) :
    (⟨n, c, p₁, p₂, p₃, p₄⟩ : Link) = ⟨n, c', q₁, q₂, q₃, q₄⟩ := by
  obtain rfl : c = c' := funext fun i => funext (h i)
  rfl

lemma IsIsotopic.numComponents_eq (h : L.IsIsotopic L') :
    L.numComponents = L'.numComponents := by
  obtain ⟨e, -⟩ := h
  simpa using Fintype.card_congr e

lemma IsIsotopic.reverseComponents_comp (h : L.IsIsotopic L') :
    ∃ e : Fin L.numComponents ≃ Fin L'.numComponents, ∀ s : Fin L'.numComponents → Bool,
      (L.reverseComponents (s ∘ e)).IsIsotopic (L'.reverseComponents s) := by
  obtain ⟨e, ψ, g, H⟩ := h
  refine ⟨e, fun s => ⟨e, ψ, fun (i : Fin L.numComponents) =>
    if s (e i) then (g i).flip else g i, ?_⟩⟩
  show ∀ (i : Fin L.numComponents) (t : ℝ),
    ψ.toFun 1 (if s (e i) then L.curve i (-t) else L.curve i t) =
      if s (e i) then L'.curve (e i) (-((if s (e i) then (g i).flip else g i).toFun t))
      else L'.curve (e i) ((if s (e i) then (g i).flip else g i).toFun t)
  intro i t
  cases s (e i) <;> simp [H, CircleReparam.flip]

lemma reverseComponents_reverseComponents (L : Link) (r s : Fin L.numComponents → Bool) :
    (L.reverseComponents r).reverseComponents s = L.reverseComponents fun i => r i ^^ s i := by
  obtain ⟨n, c, _, _, _, _⟩ := L
  apply mk_congr
  show ∀ (i : Fin n) (t : ℝ), (if s i then (if r i then c i (- -t) else c i (-t))
    else (if r i then c i (-t) else c i t)) = if (r i ^^ s i) then c i (-t) else c i t
  intro i t
  cases r i <;> cases s i <;> simp

lemma reverseComponents_false (L : Link) : L.reverseComponents (fun _ => false) = L := by
  obtain ⟨n, c, _, _, _, _⟩ := L
  exact mk_congr (fun _ _ => rfl) ..

lemma mirror_reverse (L : Link) : L.reverse.mirror = L.mirror.reverse := by
  obtain ⟨n, c, _, _, _, _⟩ := L
  exact mk_congr (fun _ _ => rfl) ..

lemma IsIsotopic.isIsotopicUnoriented (h : L.IsIsotopic L') : L.IsIsotopicUnoriented L' :=
  ⟨fun _ => false, by rwa [reverseComponents_false]⟩

lemma isIsotopicUnoriented_refl (L : Link) : L.IsIsotopicUnoriented L :=
  (isIsotopic_refl L).isIsotopicUnoriented

lemma isIsotopicUnoriented_reverse (L : Link) : L.IsIsotopicUnoriented L.reverse :=
  ⟨fun _ => true, isIsotopic_refl _⟩

lemma IsIsotopicUnoriented.symm (h : L.IsIsotopicUnoriented L') :
    L'.IsIsotopicUnoriented L := by
  obtain ⟨r, h⟩ := h
  obtain ⟨e, he⟩ := h.symm.reverseComponents_comp
  have := he r
  rw [reverseComponents_reverseComponents] at this
  simp only [Bool.xor_self] at this
  rw [reverseComponents_false] at this
  exact ⟨_, this⟩

lemma IsIsotopicUnoriented.trans (h : L.IsIsotopicUnoriented L')
    (h' : L'.IsIsotopicUnoriented L'') : L.IsIsotopicUnoriented L'' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := h'
  obtain ⟨e, he⟩ := hr.reverseComponents_comp
  have := (he s).trans hs
  have hc := reverseComponents_reverseComponents L r (s ∘ e)
  exact ⟨_, hc ▸ this⟩

lemma IsIsotopicUnoriented.numComponents_eq (h : L.IsIsotopicUnoriented L') :
    L.numComponents = L'.numComponents := h.choose_spec.numComponents_eq

lemma mirror_reverseComponents (L : Link) (r : Fin L.numComponents → Bool) :
    (L.reverseComponents r).mirror = L.mirror.reverseComponents r := by
  obtain ⟨n, c, _, _, _, _⟩ := L
  apply mk_congr
  show ∀ (i : Fin n) (t : ℝ), zReflection (if r i then c i (-t) else c i t) =
    if r i then zReflection (c i (-t)) else zReflection (c i t)
  intro i t
  exact apply_ite zReflection _ _ _

lemma IsIsotopicUnoriented.mirror (h : L.IsIsotopicUnoriented L') :
    L.mirror.IsIsotopicUnoriented L'.mirror := by
  obtain ⟨r, h⟩ := h
  exact ⟨r, mirror_reverseComponents L r ▸ h.mirror⟩

lemma IsUnknot.isKnot (h : L.IsUnknot) : L.IsKnot :=
  IsIsotopicUnoriented.numComponents_eq h

end Link

end Canon
