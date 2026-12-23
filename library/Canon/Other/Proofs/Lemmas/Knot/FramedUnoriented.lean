import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy

/-!
# Unoriented isotopy of framed links is an equivalence

Isotopy of framed links respects the reversal of components.
-/

noncomputable section

open scoped ContDiff

namespace Canon

namespace SpatialFramedLink

variable {F G K : SpatialFramedLink}

/-- Two framed links with the same curves and framings are equal. -/
lemma mk_congr {n : ℕ} {c c' w w' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ i t, c i t = c' i t) (hw : ∀ i t, w i t = w' i t)
    (p₁ p₂ p₃ p₄ p₅) (q₁ q₂ q₃ q₄ q₅) :
    (⟨⟨n, c, p₁, p₂, p₃, p₄⟩, w, p₅⟩ : SpatialFramedLink) = ⟨⟨n, c', q₁, q₂, q₃, q₄⟩, w', q₅⟩ := by
  obtain rfl : c = c' := funext fun i => funext (hc i)
  obtain rfl : w = w' := funext fun i => funext (hw i)
  rfl

lemma reverseComponents_reverseComponents (F : SpatialFramedLink)
    (r s : Fin F.numComponents → Bool) :
    (F.reverseComponents r).reverseComponents s = F.reverseComponents fun i => r i ^^ s i := by
  obtain ⟨⟨n, c, _, _, _, _⟩, w, _⟩ := F
  have key : ∀ (u : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin n) (t : ℝ),
      (if s i then (if r i then u i (- -t) else u i (-t))
        else (if r i then u i (-t) else u i t)) = if (r i ^^ s i) then u i (-t) else u i t := by
    intro u i t
    cases r i <;> cases s i <;> simp
  exact mk_congr (key c) (key w) ..

lemma reverseComponents_false (F : SpatialFramedLink) :
    F.reverseComponents (fun _ => false) = F := by
  obtain ⟨⟨n, c, _, _, _, _⟩, w, _⟩ := F
  exact mk_congr (fun _ _ => rfl) (fun _ _ => rfl) ..

/-- An isotopy of framed links stays one, with the same matching of the components, when
corresponding components are reversed. -/
lemma IsIsotopicVia.reverseComponents {e : Fin F.numComponents ≃ Fin G.numComponents}
    (hFG : F.IsIsotopicVia G e) (s : Fin G.numComponents → Bool) :
    (F.reverseComponents (s ∘ e)).IsIsotopicVia (G.reverseComponents s) e := by
  obtain ⟨ψ, g, H, K⟩ := hFG
  refine ⟨ψ, fun (i : Fin F.numComponents) => if s (e i) then (g i).flip else g i, ?_, ?_⟩
  · show ∀ (i : Fin F.numComponents) (t : ℝ),
      ψ.toFun 1 (if s (e i) then F.curve i (-t) else F.curve i t) =
        if s (e i) then G.curve (e i) (-((if s (e i) then (g i).flip else g i).toFun t))
        else G.curve (e i) ((if s (e i) then (g i).flip else g i).toFun t)
    intro i t
    cases s (e i) <;> simp [H, CircleReparam.flip]
  · show ∀ i : Fin F.numComponents, AreFramingsHomotopic
      (fun t => if s (e i) then G.curve (e i) (-((if s (e i) then (g i).flip else g i).toFun t))
        else G.curve (e i) ((if s (e i) then (g i).flip else g i).toFun t))
      (fun t => fderiv ℝ (ψ.toFun 1) (if s (e i) then F.curve i (-t) else F.curve i t)
        (if s (e i) then F.framing i (-t) else F.framing i t))
      (fun t => if s (e i) then G.framing (e i) (-((if s (e i) then (g i).flip else g i).toFun t))
        else G.framing (e i) ((if s (e i) then (g i).flip else g i).toFun t))
    intro i
    cases hs : s (e i) <;>
      simp only [Bool.false_eq_true, if_false, if_true, CircleReparam.flip, neg_neg]
    · exact K i
    · exact (K i).comp contDiff_neg (fun t => ⟨-1, by push_cast; ring⟩)
        ((G.smooth (e i)).comp (g i).smooth)

/-- An isotopy out of a framed link with some components reversed is undone by an isotopy out of
the target with the corresponding components reversed. -/
lemma IsIsotopicVia.symm_reverseComponents {r : Fin F.numComponents → Bool}
    {e : Fin F.numComponents ≃ Fin G.numComponents}
    (h : (F.reverseComponents r).IsIsotopicVia G e) :
    (G.reverseComponents (r ∘ e.symm)).IsIsotopicVia F e.symm := by
  obtain ⟨ψ, g, H, K⟩ := IsIsotopicVia.reverseComponents h.symm r
  have key : ∀ (u : Fin F.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)) j t,
      (if r j then (if r j then u j (- -t) else u j (-t))
        else (if r j then u j (-t) else u j t)) = u j t := fun u j t => by
    cases r j <;> simp
  refine ⟨ψ, g, fun k t => (H k t).trans (key _ _ _), fun k => ?_⟩
  exact cast (congrArg₂ (fun c w => AreFramingsHomotopic c _ w)
    (funext fun t => key F.curve _ _) (funext fun t => key F.framing _ _)) (K k)

/-- An isotopy of framed links stays one when corresponding components are reversed. -/
lemma IsIsotopic.reverseComponents_comp (hFG : F.IsIsotopic G) :
    ∃ e : Fin F.numComponents ≃ Fin G.numComponents, ∀ s : Fin G.numComponents → Bool,
      (F.reverseComponents (s ∘ e)).IsIsotopic (G.reverseComponents s) :=
  let ⟨e, he⟩ := hFG
  ⟨e, fun s => ⟨e, IsIsotopicVia.reverseComponents he s⟩⟩

lemma IsIsotopic.isIsotopicUnoriented (h : F.IsIsotopic G) : F.IsIsotopicUnoriented G :=
  ⟨fun _ => false, by rwa [reverseComponents_false]⟩

lemma isIsotopicUnoriented_reverseComponents (F : SpatialFramedLink)
    (r : Fin F.numComponents → Bool) : F.IsIsotopicUnoriented (F.reverseComponents r) :=
  ⟨r, isIsotopic_refl _⟩

lemma IsIsotopicUnoriented.symm (h : F.IsIsotopicUnoriented G) : G.IsIsotopicUnoriented F := by
  obtain ⟨r, h⟩ := h
  obtain ⟨e, he⟩ := h.symm.reverseComponents_comp
  have := he r
  rw [reverseComponents_reverseComponents] at this
  simp only [Bool.xor_self] at this
  rw [reverseComponents_false] at this
  exact ⟨_, this⟩

lemma IsIsotopicUnoriented.trans (h : F.IsIsotopicUnoriented G)
    (h' : G.IsIsotopicUnoriented K) : F.IsIsotopicUnoriented K := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := h'
  obtain ⟨e, he⟩ := hr.reverseComponents_comp
  have := (he s).trans hs
  have hc := reverseComponents_reverseComponents F r (s ∘ e)
  exact ⟨_, hc ▸ this⟩

end SpatialFramedLink

end Canon
