import Canon.Bridge.Proofs.Kirby.OrientedSlideConverse
import Canon.Lemmas.Links3.Proofs.WRT.HandleSlideColour

/-!
# Strong handle-slide colours of a simple Lie algebra

A strong handle-slide colour allows handle slides over a component that carries it also when the
other components carry other colours, of the root lattice.  The proofs slide framed links of space,
whose colours have complex coefficients; the official definition slides framed links of the sphere,
whose colours have coefficients in `ℂ[v, v⁻¹]`.

## Main results

* `Published3.Links.HandleSlideColour.isStrongHandleSlideColour_iff`: the two notions agree.
-/

noncomputable section

open scoped Manifold
open Metric QuantumGroup

namespace Published3.Links.HandleSlideColour

open ColouredValue
open Published3.WRT.Lie (IsColour IsColouredValue)

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The values at `ζ` of the coefficients of an official colour form a colour of the proofs. -/
theorem exists_eval_colour (ζ : ℂ) {Ω : (I → ℤ) → RatFunc ℂ} (h : IsColour C Ω) :
    ∃ Ω' : Canon.CartanDatum.Colour I ℂ,
      ∀ g, Ω' g = RatFunc.eval (RingHom.id ℂ) ζ (Ω fun i => (g i : ℤ)) :=
  ⟨Finsupp.ofSupportFinite (fun g => RatFunc.eval (RingHom.id ℂ) ζ (Ω fun i => (g i : ℤ)))
    ((h.1.preimage (Function.Injective.injOn fun _ _ h => funext fun i =>
      Int.ofNat_inj.1 (congrFun h i))).subset fun _ hg h0 =>
        hg ((congrArg (RatFunc.eval _ ζ) h0).trans (RatFunc.eval_zero _ _))), fun _ => rfl⟩

/-- **Slides over a component when the others carry root colours.**  Let the coefficients of the
colour `Ω'` be those of the official colour `Ω` at `ζ`.  Band slides of links of space over a
component coloured by `Ω'` keep the values, for all root colours of the other components, exactly
when handle slides of links of the sphere over a component coloured by `Ω` do. -/
theorem rootSlides_iff (hC : C.IsFiniteType) (hd : ∃ i, C.d i = 1) (ζ : ℂˣ)
    {Ω : (I → ℤ) → RatFunc ℂ} (hΩ : IsColour C Ω) {Ω' : Canon.CartanDatum.Colour I ℂ}
    (h : ∀ g, Ω' g = RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (Ω fun i => (g i : ℤ))) :
    (∀ (A B : Canon.SpatialFramedLink) (e : Fin A.numComponents ≃ Fin B.numComponents)
      (i j : Fin A.numComponents) (Γ : Fin A.numComponents → Canon.CartanDatum.Colour I ℂ)
      (x y : ℂ), A.IsOrientedBandSlide B e i j → Γ j = Ω' →
        (∀ k, k ≠ j → C.toOther.IsRootColour (Γ k)) →
          C.toOther.IsLinkColourValue ζ A Γ x → C.toOther.IsLinkColourValue ζ B (Γ ∘ e.symm) y →
            x = y) ↔
    ∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (e : Fin m ≃ Fin n) (i j : Fin m) (κ : Fin m → (I → ℤ) → RatFunc ℂ) (z z' : ℂ),
      Kirby.IsHandleSlideAt e i j L L' →
        Kirby.Codirected (L'.toLink.component (e i)) (L.toLink.component i) → κ j = Ω →
          (∀ a, a ≠ j → Function.support (κ a) ⊆ Set.range C.toWeight) →
            IsColouredValue C ζ L κ z → IsColouredValue C ζ L' (κ ∘ e.symm) z' → z = z' := by
  classical
  constructor
  · rintro H m n L L' f i j κ z z' hat hco rfl hroot hz hz'
    obtain ⟨δ, A, B, a, b, hδ, hA, hAf, hB, hBf, hAB⟩ := hat.exists_isOrientedBandSlide
    have hid : L.toLink.reorient (Function.update (fun _ => false) i δ) = L.toLink := by
      rw [hδ hco, Function.update_eq_self]
      exact Knot.Link.ext fun k t => rfl
    rw [hid] at hA
    choose Γ hΓ using fun c => exists_eval_colour (ζ : ℂ) (hz.2.1 c)
    have h1 := (isLinkColourValue_iff hC hd ζ a hz.2.1 (Γ := Γ ∘ a.symm)
      (fun c g => by simp [hΓ]) z).2 (HandleSlides.isColouredValue_of_isotopicB hA hAf hz)
    have h2 := (isLinkColourValue_iff hC hd ζ b hz'.2.1
      (Γ := (Γ ∘ a.symm) ∘ ((a.symm.trans f).trans b).symm)
      (fun c g => by simp [hΓ]) z').2 (HandleSlides.isColouredValue_of_isotopicB hB hBf hz')
    refine H A B _ (a i) (a j) _ _ _ hAB (Finsupp.ext fun g => by simp [hΓ, h])
      (fun c hc g hg => ?_) h1 h2
    refine (C.mem_range_rootHom_toOther_iff _).2 (hroot (a.symm c)
      (fun h0 => hc (a.symm_apply_eq.1 h0)) fun h0 => Finsupp.mem_support_iff.1 hg ?_)
    exact (hΓ _ g).trans ((congrArg (RatFunc.eval _ (ζ : ℂ)) h0).trans (RatFunc.eval_zero _ _))
  · intro H A B e i j Γ x y hs hj hroot hx hy
    obtain ⟨m, a, L, L', hat, hco, hA, hAf, hB, hBf⟩ := hs.exists_isHandleSlideAt
    let κ : Fin m → (I → ℤ) → RatFunc ℂ :=
      Function.update (fun b => officialColour (Γ (a b))) (a.symm j) Ω
    have hκ : ∀ b, IsColour C (κ b) := fun b => by
      rcases eq_or_ne b (a.symm j) with rfl | hb
      · simpa [κ] using hΩ
      · simpa [κ, hb] using isColour_officialColour _ C
    have hΓ : ∀ b g, Γ (a b) g = RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (κ b fun i => (g i : ℤ)) :=
      fun b g => by
        rcases eq_or_ne b (a.symm j) with rfl | hb
        · simp [κ, hj, h]
        · simp [κ, hb, eval_officialColour]
    refine H m m L L' (Equiv.refl _) (a.symm i) (a.symm j) κ x y hat hco (by simp [κ])
      (fun b hb μ hμ => ?_)
      (HandleSlides.isColouredValue_of_isotopicB hA hAf
        ((isLinkColourValue_iff hC hd ζ a hκ hΓ x).1 hx))
      (HandleSlides.isColouredValue_of_isotopicB hB hBf
        ((isLinkColourValue_iff hC hd ζ (a.trans e) hκ (fun b g => by simp [hΓ]) y).1 hy))
    have hb' : κ b = officialColour (Γ (a b)) := Function.update_of_ne hb _ _
    obtain ⟨g, hg, rfl⟩ := exists_of_officialColour_ne_zero _ (hb' ▸ hμ)
    exact (C.mem_range_rootHom_toOther_iff _).1
      (hroot (a b) (fun h0 => hb ((Equiv.eq_symm_apply a).2 h0)) g hg)

/-- **Strong handle-slide colours.**  A colour is a strong handle-slide colour at `ζ` exactly when
an official colour is one whose coefficients have its coefficients as their values at `ζ`. -/
theorem isStrongHandleSlideColour_iff (hC : C.IsSimple) {ζ : ℂˣ} {Ω : (I → ℤ) → RatFunc ℂ}
    (hΩ : IsColour C Ω) {Ω' : Canon.CartanDatum.Colour I ℂ}
    (h : ∀ g, Ω' g = RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (Ω fun i => (g i : ℤ))) :
    C.toOther.IsStrongHandleSlideColour ζ Ω' ↔ WRT.Lie.IsStrongHandleSlideColour C (ζ : ℂ) Ω :=
  and_congr (isHandleSlideColour_iff hC hΩ h) (rootSlides_iff hC.1 hC.2.2 ζ hΩ h)

end Published3.Links.HandleSlideColour
