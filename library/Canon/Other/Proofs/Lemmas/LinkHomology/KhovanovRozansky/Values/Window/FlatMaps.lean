import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Window
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Induced
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatKinds
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.UniqueDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Renumbered
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Kinds

/-!
# The maps over the disc of two flat windows

During a part of the time of a flat window a map over the disc is pure, of the flat kind of the
side of the window and of degree `(1 - n) d`, where `d` is the change of the Euler characteristic
below. In a pair of windows the two numbers `d` fall short of these changes by one number common
to both. Such pairs compose, and over the whole time the two maps induce one class.

## Main definitions

* `DiscCut.IsFlatMap`, `LinkHomology.KhovanovRozansky.IsFlatPair`.

## Main results

* `DiscCut.IsFlatMap.comp`, `IsFlatPair.comp`, `IsFlatPair.upToFactor_eq`.
-/

noncomputable section

open Set

namespace Canon.LinkHomology.KhovanovRozansky

open LinkCobordism CategoryTheory MvPolynomial

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

namespace DiscCut

attribute [local instance] ModuleActions.linearOpposite

variable {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D D' D'' : LinkDiagram}
  {C : DiscCut A D} {C' : DiscCut A D'} {C'' : DiscCut A D''} {m : ℕ} {hm : 1 ≤ m}
  {side : Bool} {q q' : ℤ} {h : C.SharesPieces C'} {h' : C'.SharesPieces C''}
  {f : (replacement h).marking.Chain →ₗ[ℚ] (replacement h).marking'.Chain}
  {g : (replacement h').marking.Chain →ₗ[ℚ] (replacement h').marking'.Chain}

/-- A pure map over the disc of the flat kind on a side. -/
def IsFlatMap (hm : 1 ≤ m) (side : Bool) (q : ℤ) (h : C.SharesPieces C')
    (f : (replacement h).marking.Chain →ₗ[ℚ] (replacement h).marking'.Chain) : Prop :=
  ∃ hf : IsPureMap m q h f, TotalClasses.IsFlatClass hm side q ((innerTangle h).totalClass hf.1)

/-- The class inside of a composite of pure maps is the composite of the classes. -/
theorem totalClass_comp (hg : IsPureMap m q' h' g) (hf : IsPureMap m q h f) :
    (innerTangle (h.trans h')).totalClass (hg.comp hf).1 =
      (innerTangle h).totalClass hf.1 ≫ (innerTangle h').totalClass hg.1 := by
  refine Eq.trans ?_ (TotalClasses.ofMap_comp _ _).symm
  refine TotalClasses.ofMap_congr _ _ (LinearMap.ext fun w => ?_)
  obtain ⟨w', hw'⟩ := hf.2 w
  have e : (innerTangle h).component hf.1.1 0 w = w' := by
    rw [(innerTangle h).component_apply, hw', (innerTangle h).target.coefficient_zero_extend]
  show (innerTangle (h.trans h')).target.coefficient 0
      (g (f ((innerTangle h).source.extend w))) = _
  rw [hw', LinearMap.comp_apply, e]
  rfl

/-- A pure map of two degrees is zero. -/
theorem IsPureMap.eq_zero_of_ne (hf : IsPureMap m q h f) (hf' : IsPureMap m q' h f) (hne : q ≠ q') :
    f = 0 :=
  Classical.not_not.1 fun h => hne (hf.1.2.1.degree_eq hf'.1.2.1 h)

/-- Maps of the flat kind compose. -/
theorem IsFlatMap.comp (hg : IsFlatMap hm side q' h' g) (hf : IsFlatMap hm side q h f) :
    IsFlatMap hm side (q + q') (h.trans h') (g ∘ₗ f) :=
  let ⟨hf, tf⟩ := hf
  let ⟨hg, tg⟩ := hg
  ⟨hg.comp hf, (totalClass_comp hg hf).symm ▸ tf.comp tg⟩

/-- The identity is of the flat kind of either side. -/
theorem isFlatMap_id [IsEmpty (Fin C.disc.numCrossings)] (hone : numArcs C.disc.isInward = 1)
    (side : Bool) : IsFlatMap hm side 0 (.refl C) LinearMap.id := by
  refine ⟨isPureMap_id C m, inferInstance, inferInstance, hone, rfl,
    fun T₀ _ h₀ h₀' y => ⟨0, by cases side <;> simp, ?_⟩⟩
  have e : (innerTangle (.refl C)).totalClass (isPureMap_id C m).1 = 𝟙 _ := by
    refine (TotalClasses.ofMap_congr _ _ (LinearMap.ext fun w => ?_)).trans
      (TotalClasses.id_eq_ofMap _).symm
    exact (innerTangle (.refl C)).target.coefficient_zero_extend w
  rw [e]
  cases side <;> simp only [Bool.false_eq_true, if_true, if_false]
  · exact AbsorbingStage.raisesExponent_id (TotalClasses.counitStage h₀' hm)
  · exact AbsorbingStage.raisesExponent_id (TotalClasses.unitStage h₀)

end DiscCut

variable {L₀ L₁ : Link} {G G' : LinkCobordism L₀ L₁} {side side' : Bool} {r s t : ℝ} {m : ℕ}
  {hm : 1 ≤ m} {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0}
  {D D₀ D₁ D₁' D₂ D₂' : LinkDiagram} {C : DiscCut A D} {C₀ : DiscCut A D₀}
  {C₁ : DiscCut A D₁} {C₁' : DiscCut A D₁'}
  {C₂ : DiscCut A D₂} {C₂' : DiscCut A D₂'} {h : C.SharesPieces C₁} {h' : C₀.SharesPieces C₁'}
  {k₁ : C₁.SharesPieces C₂} {k₁' : C₁'.SharesPieces C₂'}
  {f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain}
  {f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain}
  {g : (DiscCut.replacement k₁).marking.Chain →ₗ[ℚ] (DiscCut.replacement k₁).marking'.Chain}
  {g' : (DiscCut.replacement k₁').marking.Chain →ₗ[ℚ] (DiscCut.replacement k₁').marking'.Chain}

/-- Maps of the flat kinds of two sides, of degrees `(1 - n) d` and `(1 - n) d'` where `d` and `d'`
fall short of the changes of the Euler characteristics below by the same number. -/
def IsFlatPair (G G' : LinkCobordism L₀ L₁) (hm : 1 ≤ m) (side side' : Bool) (s t : ℝ)
    (h : C.SharesPieces C₁) (h' : C₀.SharesPieces C₁')
    (f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain)
    (f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain) :
    Prop :=
  ∃ d d' k : ℤ, DiscCut.IsFlatMap hm side ((1 - m) * d) h f ∧
    DiscCut.IsFlatMap hm side' ((1 - m) * d') h' f' ∧
    (∀ χ, HasEulerChar (G.below s) χ → HasEulerChar (G.below t) (χ + (d + k))) ∧
    ∀ χ, HasEulerChar (G'.below s) χ → HasEulerChar (G'.below t) (χ + (d' + k))

/-- Such pairs go on through maps of the flat kinds that change the characteristics alike. -/
theorem IsFlatPair.comp (hf : IsFlatPair G G' hm side side' r s h h' f f')
    (hg : IsFlatPair G G' hm side side' s t k₁ k₁' g g') :
    IsFlatPair G G' hm side side' r t (h.trans k₁) (h'.trans k₁') (g ∘ₗ f) (g' ∘ₗ f') := by
  obtain ⟨d, d', k, hd, hd', hG, hG'⟩ := hf
  obtain ⟨e, e', l, he, he', hH, hH'⟩ := hg
  refine ⟨d + e, d' + e', k + l, ?_, ?_, fun χ hχ => ?_, fun χ hχ => ?_⟩
  · rw [mul_add]; exact he.comp hd
  · rw [mul_add]; exact he'.comp hd'
  · simpa [add_assoc, add_left_comm k] using hH _ (hG χ hχ)
  · simpa [add_assoc, add_left_comm k] using hH' _ (hG' χ hχ)

variable {H : LinkDiagram} {C₃ : DiscCut A H} {u : C.SharesPieces C₃} {a b : ℝ} {c : ℝ × ℝ}
  {F F' : (DiscCut.replacement u).marking.Chain →ₗ[ℚ] (DiscCut.replacement u).marking'.Chain}

/-- **A pair of flat windows has one class**: over the whole time, between bare arcs, two such
maps induce the same up to a factor. -/
theorem IsFlatPair.upToFactor_eq (hF : IsFlatPair G G' hm side side' a b u u F F')
    (hp : IsWindowPair G G' c r a b) {χ : ℤ} (hχ : HasEulerChar (G.below a) χ)
    (h0 : C.disc.numFreeCircles = 0) (h0' : C₃.disc.numFreeCircles = 0)
    {q q' : ℤ} {φ φ' : GradedMap m D H} (hq : DiscCut.IsPureMap m q u F)
    (hq' : DiscCut.IsPureMap m q' u F') (hφ : (DiscCut.replacement u).Induces m q F φ)
    (hφ' : (DiscCut.replacement u).Induces m q' F' φ') (hdeg : φ.degree = φ'.degree) :
    φ.upToFactor = φ'.upToFactor := by
  obtain ⟨d, d', k, hd, hd', hG, hG'⟩ := hF
  obtain rfl : d = d' := add_right_cancel (hp.eq_of_hasEulerChar_below hχ (hG χ hχ) hG')
  obtain rfl : q = q' := hφ.1.symm.trans (hdeg.trans hφ'.1)
  obtain ⟨hd, td⟩ := hd
  obtain ⟨hd', td'⟩ := hd'
  have hp' := add_sub_cancel (resolutionParity D) (resolutionParity H)
  by_cases hne : q = (1 - (m : ℤ)) * d
  · subst hne
    obtain ⟨s, hs, hnull⟩ := (DiscCut.innerTangle u).exists_smul_sub_of_isFlatClass hd.1 hd'.1
      hd.2 hd'.2 td td' h0 h0'
    exact hφ.upToFactor_eq hφ' hd.1 hd'.1 hp' hs hnull
  · obtain rfl := hq.eq_zero_of_ne hd hne
    obtain rfl := hq'.eq_zero_of_ne hd' hne
    rw [hφ.eq hφ' hq.1 hp']

end Canon.LinkHomology.KhovanovRozansky

end
