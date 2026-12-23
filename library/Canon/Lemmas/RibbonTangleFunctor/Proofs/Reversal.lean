import Canon.Lemmas.RibbonTangleFunctor.ElementaryTangles
import Canon.Models.TangleStacking.AnnulusBoundary
import Canon.Models.TangleStacking.IsotopyRelation

/-!
# Reversed ribbon tangles

Reversing all ribbons of a tangle keeps isotopies, products and tensor products.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.reverse_isotopic_iff`: isotopies.
* `ComparisonTheorems.RibbonTangleFunctor.isStacking_reverse`,
  `ComparisonTheorems.RibbonTangleFunctor.isJuxtaposition_reverse`: products and tensor products.
-/

open Set Topology TangleStacking unitInterval RibbonTangle

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

universe w

variable {Lab : Type w}

/-! ### Isotopies -/

/-- A homeomorphism of the annulus that keeps the edge `s = 0` and winds once keeps the edge
`s = 1`. -/
theorem side_one_of_side_zero (ρ : Circle × I ≃ₜ Circle × I) (hside : ∀ z, (ρ (z, 0)).2 = 0)
    (Θ : C(ℝ × I, ℝ)) (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)))
    (h2 : ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi) (z : Circle) :
    (ρ (z, 1)).2 = 1 := by
  refine ((side_boundary_apply_iff ρ (z, 1)).2 (Or.inr rfl)).resolve_left fun h => ?_
  obtain ⟨θ, hθ⟩ := exists_side_preimage ρ hside Θ hΘ h2 (ρ (z, 1)).1
  have : (Circle.exp θ, (0 : I)) = (z, 1) := ρ.injective (hθ.trans (Prod.ext rfl h.symm))
  exact zero_ne_one (congrArg Prod.snd this)

/-- **Isotopic tangles stay isotopic if all their ribbons are reversed.** -/
theorem reverse_isotopic {K K' : RibbonTangle Lab} (h : K.Isotopic K') :
    (reverse K).Isotopic (reverse K') := by
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, hφ, hinv, h0, hfix, hl, hb, ha, hρ⟩ := h
  let τ : I × I ≃ₜ I × I := symmHomeomorph.prodCongr symmHomeomorph
  let κ : Circle × I ≃ₜ Circle × I := (Homeomorph.inv Circle).prodCongr symmHomeomorph
  have hτ (q : I × I) : τ (τ q) = q := Prod.ext (symm_symm _) (symm_symm _)
  have hκ (q : Circle × I) : κ (κ q) = q := Prod.ext (inv_inv _) (symm_symm _)
  refine ⟨congrArg (List.map reverseLetter) hs, congrArg (List.map reverseLetter) ht, φ, eb, ea,
    fun b => (τ.trans (ρb b)).trans τ, fun j => (κ.trans (ρa j)).trans κ, hφ, hinv, h0, hfix, hl,
    fun b p => (hb b (τ p)).trans (congrArg (fun q => K'.toFun (.inl (eb b, q))) (hτ _).symm),
    fun j p => (ha j (κ p)).trans (congrArg (fun q => K'.toFun (.inr (ea j, q))) (hκ _).symm),
    fun j => ?_⟩
  obtain ⟨hside, Θ, hΘ, h2⟩ := hρ j
  refine ⟨fun z => ?_, ⟨fun p => -Θ (-p.1, σ p.2), by fun_prop⟩, fun θ s => ?_, fun s => ?_⟩
  · change σ (ρa j (z⁻¹, σ 0)).2 = 0
    rw [symm_zero, side_one_of_side_zero _ hside Θ hΘ h2, symm_one]
  · change (ρa j ((Circle.exp θ)⁻¹, σ s)).1⁻¹ = _
    rw [← Circle.exp_neg, hΘ, ← Circle.exp_neg]
    rfl
  · have := lift_add_two_pi (ρa j) Θ hΘ h2 (-(2 * Real.pi)) (σ s)
    rw [neg_add_cancel] at this
    change -Θ (-(2 * Real.pi), σ s) = -Θ (-0, σ s) + 2 * Real.pi
    rw [neg_zero, this]
    ring

/-- Parameters reversed twice. -/
theorem reverseParameters_reverseParameters {m n : ℕ} (x : (Fin m × I × I) ⊕ (Fin n × Circle × I)) :
    reverseParameters m n (reverseParameters m n x) = x := by
  rcases x with ⟨b, t, s⟩ | ⟨j, z, s⟩
  · exact congrArg Sum.inl (Prod.ext rfl (Prod.ext (symm_symm t) (symm_symm s)))
  · exact congrArg Sum.inr (Prod.ext rfl (Prod.ext (inv_inv z) (symm_symm s)))

/-- Letters reversed twice. -/
theorem map_reverseLetter_map (l : List (Lab × Bool)) :
    (l.map reverseLetter).map reverseLetter = l := by
  simp [Function.comp_def, reverseLetter]

/-- A tangle whose ribbons are reversed twice. -/
theorem reverse_reverse_isotopic (K : RibbonTangle Lab) : (reverse (reverse K)).Isotopic K :=
  ⟨map_reverseLetter_map _, map_reverseLetter_map _, fun p => p.2, Equiv.refl _, Equiv.refl _,
    fun _ => Homeomorph.refl _, fun _ => Homeomorph.refl _, contDiff_snd,
    fun _ => ⟨id, contDiff_id, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, by rintro (b | j) <;> rfl,
    fun b p => congrArg K.toFun (reverseParameters_reverseParameters (.inl (b, p))),
    fun j p => congrArg K.toFun (reverseParameters_reverseParameters (.inr (j, p))),
    fun _ => ⟨fun _ => rfl, ContinuousMap.fst, fun _ _ => rfl, fun _ => (zero_add _).symm⟩⟩

/-- Two tangles are isotopic exactly when the reversed tangles are. -/
theorem reverse_isotopic_iff {K K' : RibbonTangle Lab} :
    (reverse K).Isotopic (reverse K') ↔ K.Isotopic K' :=
  ⟨fun h => isotopic_trans (isotopic_symm (reverse_reverse_isotopic K))
    (isotopic_trans (reverse_isotopic h) (reverse_reverse_isotopic K')), reverse_isotopic⟩

/-! ### Products -/

/-- A coloured path run backwards. -/
def reverseFlag (q : (I → ℝ × ℝ × ℝ) × Lab) : (I → ℝ × ℝ × ℝ) × Lab := (q.1 ∘ σ, q.2)

/-- A forward path run backwards in reversed parameters is a forward path. -/
theorem reverseParameters_comp_mem {m n : ℕ} {c : Fin m ⊕ Fin n}
    {γ : I → (Fin m × I × I) ⊕ (Fin n × Circle × I)} (h : γ ∈ forwardPaths c) :
    reverseParameters m n ∘ γ ∘ σ ∈ forwardPaths c := by
  have hσ : Antitone σ := fun u v h => symm_le_symm.2 h
  rcases c with b | j
  · obtain ⟨t, s, ht, hs, rfl⟩ := h
    exact ⟨⟨fun u => σ (t (σ u)), by fun_prop⟩, ⟨fun u => σ (s (σ u)), by fun_prop⟩,
      fun u v h => hσ (ht (hσ h)), fun u v h => hσ (hs (hσ h)), rfl⟩
  · obtain ⟨t, s, ht, hs, rfl⟩ := h
    refine ⟨⟨fun u => -(t (σ u)), by fun_prop⟩, ⟨fun u => σ (s (σ u)), by fun_prop⟩,
      fun u v h => neg_le_neg (ht (hσ h)), fun u v h => hσ (hs (hσ h)), funext fun u => ?_⟩
    exact congrArg (fun z => Sum.inr (j, z, σ (s (σ u)))) (Circle.exp_neg _).symm

/-- The coloured forward paths of a reversed tangle are those of the tangle, run backwards. -/
theorem flagsOf_reverse (K : RibbonTangle Lab) (c : Fin K.bands ⊕ Fin K.annuli) :
    (reverse K).flagsOf c = reverseFlag '' K.flagsOf c := by
  ext q
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨_, ⟨_, reverseParameters_comp_mem hγ, rfl⟩, Prod.ext (funext fun v => ?_) rfl⟩
    exact congrArg (fun v => K.toFun (reverseParameters _ _ (γ v))) (symm_symm v)
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨_, reverseParameters_comp_mem hγ, Prod.ext (funext fun v =>
      congrArg K.toFun (reverseParameters_reverseParameters _).symm) rfl⟩

/-- The coloured forward paths of all components of a reversed tangle. -/
theorem iUnion_flagsOf_reverse (K : RibbonTangle Lab) :
    ⋃ c, (reverse K).flagsOf c = reverseFlag '' ⋃ c, K.flagsOf c := by
  rw [image_iUnion]
  exact iUnion_congr (flagsOf_reverse K)

/-- A reversed tangle is assembled from the reversed paths. -/
theorem isAssembledFrom_reverse {K : RibbonTangle Lab} {F : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (h : K.IsAssembledFrom F) : (reverse K).IsAssembledFrom (reverseFlag '' F) := by
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨by rw [iUnion_flagsOf_reverse]; exact image_mono h₁, fun q hq => ?_⟩
  rw [iUnion_flagsOf_reverse] at hq
  obtain ⟨q, hq, rfl⟩ := hq
  obtain ⟨n, u, hu, h0, h1, h⟩ := h₂ q hq
  refine ⟨n, fun i => σ (u i.rev), fun i j hij => symm_le_symm.2 (hu (Fin.rev_le_rev.2 hij)),
    by simp [h1], by simp [h0], fun i => ⟨_, h i.rev, Prod.ext (funext fun v => ?_) rfl⟩⟩
  refine congrArg q.1 (Eq.trans ?_ (symm_projIcc _).symm)
  simp only [Fin.rev_castSucc, Fin.rev_succ, coe_symm_eq]
  ring_nf

/-- A reversed path moved by a map of space. -/
theorem image_flagMap_reverse (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : RibbonTangle Lab) :
    flagMap g '' ⋃ c, (reverse K).flagsOf c = reverseFlag '' (flagMap g '' ⋃ c, K.flagsOf c) := by
  rw [iUnion_flagsOf_reverse, image_image, image_image]
  rfl

/-- **The product of reversed tangles is the reversed product.** -/
theorem isStacking_reverse {K₁ K₂ K : RibbonTangle Lab} (h : IsStacking K₁ K₂ K) :
    IsStacking (reverse K₁) (reverse K₂) (reverse K) := by
  have := isAssembledFrom_reverse h
  rwa [image_union, ← image_flagMap_reverse, ← image_flagMap_reverse] at this

/-- **The tensor product of reversed tangles is the reversed tensor product.** -/
theorem isJuxtaposition_reverse {K₁ K₂ K : RibbonTangle Lab} (h : IsJuxtaposition K₁ K₂ K) :
    IsJuxtaposition (reverse K₁) (reverse K₂) (reverse K) := by
  obtain ⟨f₁, f₂, g, hf₁, hf₂, hd₁, hd₂, hg₁, hg₂, h⟩ := h
  refine ⟨f₁, f₂, g, hf₁, hf₂, hd₁, hd₂, fun x => hg₁ _, fun x => hg₂ _, ?_⟩
  have := isAssembledFrom_reverse h
  rwa [image_union, ← image_flagMap_reverse, ← image_flagMap_reverse] at this

/-- A strip of a crossing in reversed parameters is that of the opposite direction. -/
theorem stdCrossPoint_symm (ε : Bool) (i : Fin 2) (d : Bool) (p : I × I) :
    stdCrossPoint ε i d (σ p.1, σ p.2) = stdCrossPoint ε i (!d) p := by
  have h : stdCrossHeight d (σ p.1) = stdCrossHeight (!d) p.1 := by
    cases d <;> simp [stdCrossHeight]
  simp only [stdCrossPoint, h]
  cases d <;> simp <;> ring

/-- A reversed crossing is a crossing of the same sign. -/
theorem IsCrossing.reverse {K : RibbonTangle Lab} {ε : Bool} {x y : Lab × Bool}
    (h : IsCrossing K ε x y) : IsCrossing (reverse K) ε (reverseLetter x) (reverseLetter y) := by
  have e : (fun (i : Fin 2) (p : I × I) => stdCrossPoint ε i (![!x.2, !y.2] i) (p.1, p.2)) =
      fun i p => stdCrossPoint ε i (![x.2, y.2] i) (σ p.1, σ p.2) := by
    funext i p
    rw [stdCrossPoint_symm]
    fin_cases i <;> rfl
  have := IsDrawnBy.reverse h
  rw [← e] at this
  exact this

end ComparisonTheorems.RibbonTangleFunctor

end
