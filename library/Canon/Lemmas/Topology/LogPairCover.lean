import Canon.Lemmas.Topology.ContinuousLog
import Canon.Lemmas.Topology.PuncturedPlaneLoop
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Covering.Quotient

/-!
# Coverings by pairs of logarithms

Two functions without zeros on a space `C` pull back the covering `exp × exp` to a covering of
`C`, whose points are the points of `C` with a logarithm of each function; the group `ℤ × ℤ`
translates the logarithms.  A self-map of `C` that fixes a point lifts to this covering,
compatibly with the translations, when both functions are homotopic through functions without
zeros to their composites with the map; the lift that fixes one point above the fixed point is
unique when `C` is path connected, and a homotopy of maps that fix the point lifts to a homotopy.
-/


namespace Complex

variable {C : Type*} [TopologicalSpace C] (u v : C(C, {z : ℂ // z ≠ 0}))

/-- The points `c` of `C` together with a logarithm of `u c` and one of `v c`, as a subspace of
`C × ℂ × ℂ`. -/
def LogPairCover : Type _ :=
  {x : C × ℂ × ℂ // exp x.2.1 = u x.1 ∧ exp x.2.2 = v x.1}

noncomputable instance LogPairCover.instTopologicalSpace : TopologicalSpace (LogPairCover u v) :=
  instTopologicalSpaceSubtype

namespace LogPairCover

/-- The projection that forgets the two logarithms. -/
def proj (x : LogPairCover u v) : C :=
  x.1.1

/-- The projection is continuous. -/
theorem continuous_proj : Continuous (proj u v) :=
  continuous_fst.comp continuous_subtype_val

/-- The translation of the two logarithms by `2 π i a` and `2 π i b`. -/
noncomputable def translate (g : ℤ × ℤ) (x : LogPairCover u v) : LogPairCover u v :=
  ⟨(x.1.1, x.1.2.1 + (g.1 : ℂ) * (2 * Real.pi * I), x.1.2.2 + (g.2 : ℂ) * (2 * Real.pi * I)),
    by rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]; exact x.2.1,
    by rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]; exact x.2.2⟩

/-- The translations are continuous. -/
theorem continuous_translate (g : ℤ × ℤ) : Continuous (translate u v g) := by
  unfold translate
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun x : LogPairCover u v => x.1 := continuous_subtype_val
  fun_prop

/-- Translating by a sum is translating twice. -/
theorem translate_add (g g' : ℤ × ℤ) (x : LogPairCover u v) :
    translate u v (g + g') x = translate u v g (translate u v g' x) := by
  apply Subtype.ext
  simp only [translate, Prod.fst_add, Prod.snd_add]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> push_cast <;> ring

/-- Translating by zero moves no point. -/
theorem translate_zero (x : LogPairCover u v) : translate u v 0 x = x := by
  apply Subtype.ext
  simp [translate]

/-- The translations of the logarithms as an action of `ℤ × ℤ`, written multiplicatively, by
homeomorphisms over `C`. -/
noncomputable def deck : Multiplicative (ℤ × ℤ) →* (LogPairCover u v ≃ₜ LogPairCover u v) where
  toFun g :=
    { toFun := translate u v (Multiplicative.toAdd g)
      invFun := translate u v (-(Multiplicative.toAdd g))
      left_inv := fun x => by rw [← translate_add, neg_add_cancel, translate_zero]
      right_inv := fun x => by rw [← translate_add, add_neg_cancel, translate_zero]
      continuous_toFun := continuous_translate u v _
      continuous_invFun := continuous_translate u v _ }
  map_one' := by
    ext x
    exact translate_zero u v x
  map_mul' g g' := by
    ext x
    exact translate_add u v _ _ x

/-- The point above `c` with the principal values of the two logarithms. -/
noncomputable def point (c : C) : LogPairCover u v :=
  ⟨(c, log (u c), log (v c)), exp_log (u c).2, exp_log (v c).2⟩

/-- A translation preserves the fibres of the projection. -/
theorem proj_deck (g : Multiplicative (ℤ × ℤ)) (x : LogPairCover u v) :
    proj u v (deck u v g x) = proj u v x :=
  rfl

/-- Two points above the same point of `C` differ by a translation. -/
theorem exists_deck_eq (x y : LogPairCover u v) (h : proj u v x = proj u v y) :
    ∃ g, deck u v g x = y := by
  have hc : x.1.1 = y.1.1 := h
  obtain ⟨a, ha⟩ := exp_eq_exp_iff_exists_int.1
    (show exp y.1.2.1 = exp x.1.2.1 by rw [x.2.1, y.2.1, hc])
  obtain ⟨b, hb⟩ := exp_eq_exp_iff_exists_int.1
    (show exp y.1.2.2 = exp x.1.2.2 by rw [x.2.2, y.2.2, hc])
  exact ⟨Multiplicative.ofAdd (a, b), Subtype.ext (Prod.ext hc (Prod.ext ha.symm hb.symm))⟩

/-- A translation with a fixed point is trivial. -/
theorem eq_one_of_deck_eq {g : Multiplicative (ℤ × ℤ)} {x : LogPairCover u v}
    (h : deck u v g x = x) : g = 1 := by
  have h1 : x.1.2.1 + ((Multiplicative.toAdd g).1 : ℂ) * (2 * Real.pi * I) = x.1.2.1 :=
    congrArg (fun y : LogPairCover u v => y.1.2.1) h
  have h2 : x.1.2.2 + ((Multiplicative.toAdd g).2 : ℂ) * (2 * Real.pi * I) = x.1.2.2 :=
    congrArg (fun y : LogPairCover u v => y.1.2.2) h
  simp only [add_eq_left, mul_eq_zero, Int.cast_eq_zero, OfNat.ofNat_ne_zero, ofReal_eq_zero,
    Real.pi_ne_zero, I_ne_zero, or_self, or_false] at h1 h2
  exact Multiplicative.toAdd.injective (Prod.ext h1 h2)

/-- A path of `C` lifts from any point above its origin. -/
theorem exists_path_lift (γ : C(unitInterval, C)) (x : LogPairCover u v) (hx : proj u v x = γ 0) :
    ∃ Γ : C(unitInterval, LogPairCover u v), Γ 0 = x ∧ ∀ s, proj u v (Γ s) = γ s := by
  have hx' : x.1.1 = γ 0 := hx
  obtain ⟨U, hU, hUexp, hU0⟩ := exists_continuous_log_path
    (g := fun s => (u (γ s) : ℂ)) (by fun_prop) (fun s => (u (γ s)).2) (u := x.1.2.1)
    (by rw [x.2.1, hx'])
  obtain ⟨V, hV, hVexp, hV0⟩ := exists_continuous_log_path
    (g := fun s => (v (γ s) : ℂ)) (by fun_prop) (fun s => (v (γ s)).2) (u := x.1.2.2)
    (by rw [x.2.2, hx'])
  refine ⟨⟨fun s => ⟨(γ s, U s, V s), hUexp s, hVexp s⟩, ?_⟩, ?_, fun s => rfl⟩
  · exact Continuous.subtype_mk (γ.continuous.prodMk (hU.prodMk hV)) _
  · exact Subtype.ext (Prod.ext hx'.symm (Prod.ext hU0 hV0))

/-- A continuous function with values in `2 π i ℤ` that is invariant under the translations is
constant when `C` is path connected. -/
theorem eq_of_deck_invariant [PathConnectedSpace C] {g : LogPairCover u v → ℂ}
    (hg : Continuous g) (hint : ∀ x, ∃ n : ℤ, g x = n * (2 * Real.pi * I))
    (hdeck : ∀ a x, g (deck u v a x) = g x) (x y : LogPairCover u v) : g x = g y := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined (proj u v x) (proj u v y)
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift u v γ x γ.source.symm
  obtain ⟨a, ha⟩ := exists_deck_eq u v (Γ 1) y (by rw [hΓ]; exact γ.target)
  have h := eq_of_continuous_of_forall_exists_int_mul (hg.comp Γ.continuous)
    (fun t => hint (Γ t)) 0 1
  simp only [Function.comp_apply] at h
  rw [← hΓ0, h, ← hdeck a, ha]

/-- Two continuous maps over the same map of `C` that commute with the translations and agree at
one point are equal, when `C` is path connected. -/
theorem eq_of_proj_eq [PathConnectedSpace C] {F F' : LogPairCover u v → LogPairCover u v}
    (hF : Continuous F) (hF' : Continuous F') (hproj : ∀ x, proj u v (F x) = proj u v (F' x))
    (hdeck : ∀ a x, F (deck u v a x) = deck u v a (F x))
    (hdeck' : ∀ a x, F' (deck u v a x) = deck u v a (F' x))
    {x₀ : LogPairCover u v} (hx₀ : F x₀ = F' x₀) : F = F' := by
  have h1 : Continuous fun x : LogPairCover u v => x.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have h2 : Continuous fun x : LogPairCover u v => x.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have hc : ∀ x, (F x).1.1 = (F' x).1.1 := hproj
  funext x
  refine Subtype.ext (Prod.ext (hc x) (Prod.ext ?_ ?_))
  · have h := eq_of_deck_invariant u v (g := fun x => (F x).1.2.1 - (F' x).1.2.1)
      ((h1.comp hF).sub (h1.comp hF'))
      (fun x => by
        obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
          (show exp (F x).1.2.1 = exp (F' x).1.2.1 by rw [(F x).2.1, (F' x).2.1, hc x])
        exact ⟨n, by rw [hn]; ring⟩)
      (fun a x => by
        show (F (deck u v a x)).1.2.1 - (F' (deck u v a x)).1.2.1 = _
        rw [hdeck, hdeck']
        show ((F x).1.2.1 + _) - ((F' x).1.2.1 + _) = _
        ring) x x₀
    simp only [hx₀, sub_self] at h
    exact sub_eq_zero.1 h
  · have h := eq_of_deck_invariant u v (g := fun x => (F x).1.2.2 - (F' x).1.2.2)
      ((h2.comp hF).sub (h2.comp hF'))
      (fun x => by
        obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
          (show exp (F x).1.2.2 = exp (F' x).1.2.2 by rw [(F x).2.2, (F' x).2.2, hc x])
        exact ⟨n, by rw [hn]; ring⟩)
      (fun a x => by
        show (F (deck u v a x)).1.2.2 - (F' (deck u v a x)).1.2.2 = _
        rw [hdeck, hdeck']
        show ((F x).1.2.2 + _) - ((F' x).1.2.2 + _) = _
        ring) x x₀
    simp only [hx₀, sub_self] at h
    exact sub_eq_zero.1 h

/-- A continuous family of functions without zeros that starts at the composite of `w` with the
projection has a continuous family of logarithms that starts at a given logarithm `l`, and a
translation shifts the family by what it shifts `l`. -/
theorem exists_logs_shift {G : unitInterval × C → ℂ} (hG : Continuous G) (hG0 : ∀ q, G q ≠ 0)
    {l : LogPairCover u v → ℂ} (hl : Continuous l)
    (hl0 : ∀ x, exp (l x) = G (0, proj u v x)) {shift : ℤ × ℤ → ℤ}
    (hshift : ∀ a x, l (deck u v a x) =
      l x + (shift (Multiplicative.toAdd a) : ℂ) * (2 * Real.pi * I)) :
    ∃ U : unitInterval × LogPairCover u v → ℂ, Continuous U ∧
      (∀ q, exp (U q) = G (q.1, proj u v q.2)) ∧ (∀ x, U (0, x) = l x) ∧
      ∀ s a x, U (s, deck u v a x) =
        U (s, x) + (shift (Multiplicative.toAdd a) : ℂ) * (2 * Real.pi * I) := by
  obtain ⟨U, hU, hUexp, hU0⟩ := exists_continuous_log_homotopy
    (G := fun q : unitInterval × LogPairCover u v => G (q.1, proj u v q.2))
    (hG.comp (continuous_fst.prodMk ((continuous_proj u v).comp continuous_snd)))
    (fun q => hG0 _) hl hl0
  refine ⟨U, hU, hUexp, hU0, fun s a x => ?_⟩
  have hg : Continuous fun r : unitInterval => U (r, deck u v a x) - U (r, x) :=
    (hU.comp (continuous_id.prodMk continuous_const)).sub
      (hU.comp (continuous_id.prodMk continuous_const))
  have hint : ∀ r : unitInterval, ∃ n : ℤ, U (r, deck u v a x) - U (r, x) = n * (2 * Real.pi * I) := by
    intro r
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
      (show exp (U (r, deck u v a x)) = exp (U (r, x)) by rw [hUexp, hUexp]; rfl)
    exact ⟨n, by rw [hn]; ring⟩
  have h := eq_of_continuous_of_forall_exists_int_mul hg hint s 0
  simp only [hU0, hshift] at h
  linear_combination h

/-- **Existence of lifts.**  A self-map `f` of `C` that fixes `c₀` lifts to a continuous self-map
that commutes with the translations and fixes `point c₀`, when `u` and `v` are joined to `u ∘ f`
and `v ∘ f` by families `G` and `H` of functions without zeros. -/
theorem exists_lift (f : C(C, C)) {c₀ : C} (hf : f c₀ = c₀) {G H : unitInterval × C → ℂ}
    (hG : Continuous G) (hG0 : ∀ q, G q ≠ 0) (hGs : ∀ c, G (0, c) = u c)
    (hGe : ∀ c, G (1, c) = u (f c))
    (hH : Continuous H) (hH0 : ∀ q, H q ≠ 0) (hHs : ∀ c, H (0, c) = v c)
    (hHe : ∀ c, H (1, c) = v (f c)) :
    ∃ F : LogPairCover u v → LogPairCover u v, Continuous F ∧
      (∀ x, proj u v (F x) = f (proj u v x)) ∧
      (∀ a x, F (deck u v a x) = deck u v a (F x)) ∧ F (point u v c₀) = point u v c₀ := by
  obtain ⟨U, hU, hUexp, -, hUdeck⟩ := exists_logs_shift u v hG hG0
    (l := fun x => x.1.2.1) (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    (fun x => x.2.1.trans (hGs _).symm) (shift := Prod.fst) (fun a x => rfl)
  obtain ⟨V, hV, hVexp, -, hVdeck⟩ := exists_logs_shift u v hH hH0
    (l := fun x => x.1.2.2) (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    (fun x => x.2.2.trans (hHs _).symm) (shift := Prod.snd) (fun a x => rfl)
  have hka : exp (U (1, point u v c₀) - log (u c₀ : ℂ)) = 1 := by
    rw [exp_sub, hUexp, exp_log (u c₀).2]
    show G (1, c₀) / (u c₀ : ℂ) = 1
    rw [hGe, hf, div_self (u c₀).2]
  have hkb : exp (V (1, point u v c₀) - log (v c₀ : ℂ)) = 1 := by
    rw [exp_sub, hVexp, exp_log (v c₀).2]
    show H (1, c₀) / (v c₀ : ℂ) = 1
    rw [hHe, hf, div_self (v c₀).2]
  refine ⟨fun x => ⟨(f (proj u v x), U (1, x) - (U (1, point u v c₀) - log (u c₀ : ℂ)),
      V (1, x) - (V (1, point u v c₀) - log (v c₀ : ℂ))), ?_, ?_⟩, ?_, fun x => rfl, ?_, ?_⟩
  · show exp (U (1, x) - (U (1, point u v c₀) - log (u c₀ : ℂ))) = _
    rw [exp_sub, hka, div_one, hUexp]
    exact hGe _
  · show exp (V (1, x) - (V (1, point u v c₀) - log (v c₀ : ℂ))) = _
    rw [exp_sub, hkb, div_one, hVexp]
    exact hHe _
  · refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun x : LogPairCover u v => ((1 : unitInterval), x) :=
      continuous_const.prodMk continuous_id
    exact (f.continuous.comp (continuous_proj u v)).prodMk
      (((hU.comp hc).sub continuous_const).prodMk ((hV.comp hc).sub continuous_const))
  · intro a x
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
    · show U (1, deck u v a x) - (U (1, point u v c₀) - log (u c₀ : ℂ)) =
        U (1, x) - (U (1, point u v c₀) - log (u c₀ : ℂ)) +
          ((Multiplicative.toAdd a).1 : ℂ) * (2 * Real.pi * Complex.I)
      rw [hUdeck]
      ring
    · show V (1, deck u v a x) - (V (1, point u v c₀) - log (v c₀ : ℂ)) =
        V (1, x) - (V (1, point u v c₀) - log (v c₀ : ℂ)) +
          ((Multiplicative.toAdd a).2 : ℂ) * (2 * Real.pi * Complex.I)
      rw [hVdeck]
      ring
  · refine Subtype.ext (Prod.ext hf (Prod.ext ?_ ?_))
    · show U (1, point u v c₀) - (U (1, point u v c₀) - log (u c₀ : ℂ)) = log (u c₀ : ℂ)
      ring
    · show V (1, point u v c₀) - (V (1, point u v c₀) - log (v c₀ : ℂ)) = log (v c₀ : ℂ)
      ring

/-- **Homotopies lift.**  A homotopy from the identity of `C` through maps that fix `c₀` lifts to
a homotopy from the identity of the covering to a map that commutes with the translations and
fixes `point c₀`. -/
theorem exists_homotopy_lift (K : C(unitInterval × C, C)) (hK0 : ∀ c, K (0, c) = c) {c₀ : C}
    (hK : ∀ s, K (s, c₀) = c₀) :
    ∃ Φ : C(unitInterval × LogPairCover u v, LogPairCover u v), (∀ x, Φ (0, x) = x) ∧
      (∀ x, proj u v (Φ (1, x)) = K (1, proj u v x)) ∧
      (∀ a x, Φ (1, deck u v a x) = deck u v a (Φ (1, x))) ∧
      Φ (1, point u v c₀) = point u v c₀ := by
  obtain ⟨U, hU, hUexp, hU0, hUdeck⟩ := exists_logs_shift u v
    (G := fun q => (u (K q) : ℂ)) (by fun_prop) (fun q => (u (K q)).2)
    (l := fun x => x.1.2.1) (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    (fun x => by rw [x.2.1, hK0]; rfl) (shift := Prod.fst) (fun a x => rfl)
  obtain ⟨V, hV, hVexp, hV0, hVdeck⟩ := exists_logs_shift u v
    (G := fun q => (v (K q) : ℂ)) (by fun_prop) (fun q => (v (K q)).2)
    (l := fun x => x.1.2.2) (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    (fun x => by rw [x.2.2, hK0]; rfl) (shift := Prod.snd) (fun a x => rfl)
  have hconst : ∀ (W : unitInterval × LogPairCover u v → ℂ) (w : C(C, {z : ℂ // z ≠ 0})), Continuous W →
      (∀ q, exp (W q) = w (K (q.1, proj u v q.2))) →
      W (1, point u v c₀) = W (0, point u v c₀) := by
    intro W w hW hWexp
    have hg : Continuous fun r : unitInterval => W (r, point u v c₀) - W (0, point u v c₀) :=
      (hW.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    have hp : proj u v (point u v c₀) = c₀ := rfl
    have hint : ∀ r : unitInterval, ∃ n : ℤ, W (r, point u v c₀) - W (0, point u v c₀) =
        n * (2 * Real.pi * Complex.I) := by
      intro r
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
        (show exp (W (r, point u v c₀)) = exp (W (0, point u v c₀)) by
          rw [hWexp, hWexp, hp, hK, hK])
      exact ⟨n, by rw [hn]; ring⟩
    have h := eq_of_continuous_of_forall_exists_int_mul hg hint 1 0
    simp only [sub_self] at h
    exact sub_eq_zero.1 h
  refine ⟨⟨fun q => ⟨(K (q.1, proj u v q.2), U q, V q), hUexp q, hVexp q⟩, ?_⟩, ?_,
    fun x => rfl, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    exact (K.continuous.comp (continuous_fst.prodMk
      ((continuous_proj u v).comp continuous_snd))).prodMk (hU.prodMk hV)
  · exact fun x => Subtype.ext (Prod.ext (hK0 _) (Prod.ext (hU0 x) (hV0 x)))
  · exact fun a x => Subtype.ext (Prod.ext rfl (Prod.ext (hUdeck 1 a x) (hVdeck 1 a x)))
  · exact Subtype.ext (Prod.ext (hK 1) (Prod.ext
      ((hconst U u hU hUexp).trans (hU0 _)) ((hconst V v hV hVexp).trans (hV0 _))))

end LogPairCover

end Complex
