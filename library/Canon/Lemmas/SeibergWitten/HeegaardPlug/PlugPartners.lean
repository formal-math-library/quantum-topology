/-
Two lines in a plug are partners.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeVariations
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangedCores
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangedLines

/-!
# Partners in a plug

All lines over an aligned field are explicit near the rays of the handles, and there they are the
same. So the fields of two lines can be exchanged in the handles.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.IsStill.hasLine`: a line at rest has no columns.
* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.hasPartner`: **two lines are partners**, if the
  second one is at rest.
-/

open FurtherProofs.MonopoleKnot SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.PlugLine

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  {f : ℂ → ℝ} {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : M) → TangentSpace (𝓡 3) y} {Λ : N.PlugLine s Z f he u}
  {Λ' : N.PlugLine s Z f he' u'} {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}

/-- The pairs of two lines agree where something is exchanged. -/
theorem AgreesWith.pair_eq_self (h : Λ.AgreesWith Λ' 1) (hB : s.right + s.room ≤ B) (ρ t : ℝ)
    (y : M) (hy : Real.cos (N.exchangeAngle s y) ≠ 0) :
    Λ'.start.A ρ t y = Λ.start.A ρ t y ∧ Λ'.start.φ ρ t y = Λ.start.φ ρ t y := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (N.tsupport_cos_exchangeAngle_subset s hB (subset_tsupport _ hy))
  have h1 := (N.core (s.right + s.room) j).map_target hj
  rw [N.source_core hB] at h1
  have h2 : N.handle j ((N.core (s.right + s.room) j).symm y) = y :=
    (N.core (s.right + s.room) j).right_inv hj
  have h3 := h.pair_eq (i := j) (j := j) (by simp) h1 (by rwa [h2]) ρ t
  rwa [h2] at h3

/-- A line at rest has no clocks and no further columns. -/
theorem IsStill.hasLine (h : Λ.IsStill) : Λ.curve.HasLine he u Z f (fun _ => Λ.weight) (m := 0)
    (n := 0) nofun (fun _ => nofun) Λ.start.A Λ.start.φ fun ρ _ => Λ.monopole (ρ ^ 2) 0 := by
  have key {l n : ℕ} {G : Fin l → ℝ → ℝ → M → SpinorPair} {W : ℝ → Fin n → ℝ → M → SpinorPair}
      (hl : l = 0) (hn : n = 0)
      (h : Λ.curve.HasLine he u Z f (fun _ => Λ.weight) G W Λ.start.A Λ.start.φ
        fun ρ => Λ.monopole (ρ ^ 2)) :
      Λ.curve.HasLine he u Z f (fun _ => Λ.weight) (m := 0) (n := 0) nofun (fun _ => nofun)
        Λ.start.A Λ.start.φ fun ρ => Λ.monopole (ρ ^ 2) := by
    subst hl hn
    rwa [Subsingleton.elim G nofun, show W = fun _ => nofun from
      funext fun ρ => Subsingleton.elim _ _] at h
  have h1 := key h.column_eq h.clock_eq Λ.hasLine
  rwa [show (fun ρ => Λ.monopole (ρ ^ 2)) = fun ρ _ => Λ.monopole (ρ ^ 2) 0 from
    funext₂ fun ρ t => h.monopole_eq (ρ ^ 2) t] at h1

/-- In the exchange of a line at rest there are no further columns. -/
theorem IsStill.isExchangeable (h : Λ.IsStill) {P : CurveCopy M g}
    (hP : P.IsExchangeable Z f Λ.column) : P.IsExchangeable (m := 0) Z f nofun := by
  have key {l : ℕ} {G : Fin l → ℝ → ℝ → M → SpinorPair} (hl : l = 0)
      (hP : P.IsExchangeable Z f G) : P.IsExchangeable (m := 0) Z f nofun := by
    subst hl
    rwa [Subsingleton.elim G nofun] at hP
  exact key h.column_eq hP

/-- **Two lines of a plug are partners**, if the second one is at rest. -/
theorem hasPartner (hN : N.IsExchangeScale s Z) (hH : H.core < B)
    (hs : s.handle.IsRaised H s.left s.right) (hA : Disjoint A (F.short.image F.short.radius))
    (hf : IsProfile (1 / 2) f) (h : Λ.AgreesWith Λ' 1) (hm : Λ.AgreesWith Λ' m) (hΛ' : Λ'.IsStill) :
    Λ.curve.HasPartner he u Λ.turn Z f (fun _ => Λ.weight) Λ.column Λ.start.A Λ.start.φ
      (Λ.partner Λ' m) where
  isExchangeable := isExchangeable hN hH (by simp) (h.pair_eq_self hN.right_add_le)
    fun _ hχ h0 _ => Λ.eventually_pathMean_le hN hA hs hf hχ h0
  isExchangeable' := hΛ'.isExchangeable <| isExchangeable hN hH (by simp)
    (fun ρ t y hy => (h.pair_eq_self hN.right_add_le ρ t y hy).imp Eq.symm Eq.symm)
    fun _ hχ h0 _ => Λ'.eventually_pathMean_le hN hA hs hf hχ h0
  areExchanged := areExchanged hN hm h
  isStatic := hΛ'.isStatic
  eq_empty := hΛ'.region_eq
  exists_hasLine := hΛ'.hasLine
  turn_eq t := congrArg N.exchangeUnit (hΛ'.field_eq t)
  form_eq := hΛ'.pair_eq

end SeibergWitten.HeegaardPlug.AlignedField.PlugLine
