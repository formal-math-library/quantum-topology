import Canon.Other.Proofs.Lemmas.Knot.Framing.Reparam
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove

/-!
# Band slides under changes of parameter

New parameters and framings stretched by positive constants carry a band slide to a band slide
along the same chart, with the width divided by the stretch of the component slid over.

## Main results

* `Canon.SpatialFramedLink.IsBandedAlong.reparameterised`
* `Canon.SpatialFramedLink.IsBandedAlong.of_reparameterised`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.SpatialFramedLink

variable {L L' : SpatialFramedLink} {e : Fin L.numComponents ≃ Fin L'.numComponents}
  {i j : Fin L.numComponents} {ε : ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The stretched pushes are the pushes at the stretched widths, read in the new parameter. -/
lemma pushOff_reparameterised (g : Fin L.numComponents → CircleReparam)
    (c : Fin L.numComponents → ℝ) (hc : ∀ k, 0 < c k) (k : Fin L.numComponents) (s : ℝ) :
    (L.reparameterised g c hc).pushOff k s = fun t => L.pushOff k (s * c k) ((g k).toFun t) :=
  funext fun t => by
    show L.curve k _ + s • c k • L.framing k _ = _
    rw [smul_smul]
    rfl

/-- New parameters and stretched framings keep a band slide. -/
theorem IsBandedAlong.reparameterised (h : L.IsBandedAlong L' e i j ε φ)
    (g : Fin L.numComponents → CircleReparam) (c : Fin L.numComponents → ℝ) (hc : ∀ k, 0 < c k) :
    (L.reparameterised g c hc).IsBandedAlong
      (L'.reparameterised (fun k => g (e.symm k)) (fun k => c (e.symm k)) fun _ => hc _)
      e i j (ε / c j) φ := by
  obtain ⟨hij, ⟨hε, hind, hinj, hne⟩, hs, hi, hd, hsame, havoid, h1, h2, hann, hout, hins, v1, v2,
    v, k1, k2⟩ := h
  have hmem : ∀ {s : ℝ}, s ∈ Icc 0 (ε / c j) → s * c j ∈ Icc 0 ε := fun hs =>
    ⟨mul_nonneg hs.1 (hc j).le, (le_div_iff₀ (hc j)).1 hs.2⟩
  have hε' : ε / c j * c j = ε := div_mul_cancel₀ _ (hc j).ne'
  have hrange : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)} (h : CircleReparam),
      range (fun t => f (h.toFun t)) = range f := fun {f} h => h.surjective.range_comp f
  have hcopy : (L.reparameterised g c hc).pushOff j (ε / c j) =
      fun t => L.pushOff j ε ((g j).toFun t) := by rw [pushOff_reparameterised, hε']
  have hslid : ∀ t, (L'.reparameterised (fun k => g (e.symm k)) (fun k => c (e.symm k))
      fun _ => hc _).curve (e i) t = L'.curve (e i) ((g i).toFun t) ∧
      (L'.reparameterised (fun k => g (e.symm k)) (fun k => c (e.symm k))
        fun _ => hc _).framing (e i) t = c i • L'.framing (e i) ((g i).toFun t) := fun t => by
    simp [SpatialFramedLink.reparameterised]
  have hvert : ∀ {γ w γ' w' : ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ → ℝ} {a : ℝ}, 0 < a →
      IsVerticalInCube φ γ w → (∀ t, γ' t = γ (f t) ∧ w' t = a • w (f t)) →
      IsVerticalInCube φ γ' w' := by
    intro γ w γ' w' f a ha hv he t q hq e
    obtain ⟨b, hb, hw⟩ := hv (f t) q hq (e.trans (he t).1)
    exact ⟨a * b, mul_pos ha hb, by rw [(he t).2, hw, smul_smul]⟩
  have hkeep : ∀ {γ w γ₀ w₀ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : CircleReparam) {a : ℝ}, 0 < a →
      KeepsFraming (φ '' bandCube) γ₀ w₀ (L'.curve (e i)) (L'.framing (e i)) →
      (∀ t, γ t = γ₀ (h.toFun t) ∧ w t = a • w₀ (h.toFun t)) →
      KeepsFraming (φ '' bandCube) γ w
        ((L'.reparameterised (fun k => g (e.symm k)) (fun k => c (e.symm k))
          fun _ => hc _).curve (e i))
        ((L'.reparameterised (fun k => g (e.symm k)) (fun k => c (e.symm k))
          fun _ => hc _).framing (e i)) := by
    intro γ w γ₀ w₀ h a ha hk he t s ht hts
    rw [(hslid t).1] at ht hts
    obtain ⟨b, hb, hw⟩ := hk _ (h.toFun s) ht (hts.trans (he s).1)
    refine ⟨c i * b / a, div_pos (mul_pos (hc i) hb) ha, ?_⟩
    rw [(hslid t).2, hw, (he s).2, smul_smul, smul_smul, div_mul_cancel₀ _ ha.ne']
  have hrs : range ((L'.reparameterised (fun k => g (e.symm k)) (fun k => c (e.symm k))
      fun _ => hc _).curve (e i)) = range (L'.curve (e i)) :=
    (congrArg range (funext fun t => (hslid t).1)).trans (hrange (g i))
  refine ⟨hij, ⟨div_pos hε (hc j), fun s hs' t => ?_, fun s hs' r hr t u e' => ?_,
    fun k hk s hs' t u => ?_⟩, hs, hi, hd, fun k hk => ?_, fun k hk => ?_, ?_, ?_,
    fun s hs' t q hq hq2 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hp : ContDiff ℝ ∞ (L.pushOff j (s * c j)) :=
      (L.smooth j).add ((L.isFraming j).smooth.const_smul (s * c j))
    have hd' : deriv ((L.reparameterised g c hc).pushOff j s) t =
        deriv (g j).toFun t • deriv (L.pushOff j (s * c j)) ((g j).toFun t) := by
      rw [pushOff_reparameterised]
      exact ((hp.differentiable (by simp) _).hasDerivAt.scomp t
        ((g j).differentiable t).hasDerivAt).deriv
    refine LinearIndependent.pair_iff.2 fun a b h0 => ?_
    rw [hd', show (L.reparameterised g c hc).framing j t = c j • L.framing j
      ((g j).toFun t) from rfl,
      smul_smul, smul_smul] at h0
    obtain ⟨e₁, e₂⟩ := LinearIndependent.pair_iff.1 (hind _ (hmem hs') _) _ _ h0
    exact ⟨(mul_eq_zero.1 e₁).resolve_right ((g j).deriv_pos t).ne',
      (mul_eq_zero.1 e₂).resolve_right (hc j).ne'⟩
  · simp only [pushOff_reparameterised] at e'
    obtain ⟨hsr, m, hm⟩ := hinj _ (hmem hs') _ (hmem hr) _ _ e'
    refine ⟨mul_right_cancel₀ (hc j).ne' hsr, m, (g j).strictMono.injective ?_⟩
    rw [hm, (g j).map_add_int]
  · simp only [pushOff_reparameterised]
    exact hne k hk _ (hmem hs') _ _
  · obtain ⟨a, b⟩ := hsame k hk
    refine ⟨funext fun t => ?_, funext fun t => ?_⟩
    · show L'.curve (e k) ((g (e.symm (e k))).toFun t) = L.curve k ((g k).toFun t)
      rw [e.symm_apply_apply k, a]
    · show c (e.symm (e k)) • L'.framing (e k) ((g (e.symm (e k))).toFun t) =
        c k • L.framing k ((g k).toFun t)
      rw [e.symm_apply_apply k, b]
  · exact (hrange (g k)).symm ▸ havoid k hk
  · exact (hrange (g i)).symm ▸ h1
  · rw [hcopy, hrange (g j)]
    exact h2
  · rw [pushOff_reparameterised]
    exact hann _ ⟨mul_nonneg hs'.1 (hc j).le, (lt_div_iff₀ (hc j)).1 hs'.2⟩ _ q hq hq2
  · exact (congrArg (· \ φ '' bandCube) hrs).trans (hout.trans (congrArg (· \ φ '' bandCube)
      (congrArg₂ (· ∪ ·) (hrange (g i)).symm
        ((congrArg range hcopy).trans (hrange (g j))).symm)))
  · exact (congrArg (fun X => φ ⁻¹' X ∩ bandCube) hrs).trans_subset hins
  · exact hvert (hc i) v1 fun t => ⟨rfl, rfl⟩
  · exact hvert (hc j) v2 fun t => ⟨congrFun hcopy t, rfl⟩
  · exact hvert (hc i) v fun t => hslid t
  · exact hkeep (g i) (hc i) k1 fun t => ⟨rfl, rfl⟩
  · exact hkeep (g j) (hc j) k2 fun t => ⟨congrFun hcopy t, rfl⟩

/-- Undoing a change of parameters and stretches gives back the link. -/
lemma reparameterised_symm (L : SpatialFramedLink) (g : Fin L.numComponents → CircleReparam)
    (c : Fin L.numComponents → ℝ) (hc : ∀ k, 0 < c k) :
    (L.reparameterised g c hc).reparameterised (fun k => (g k).symm) (fun k => (c k)⁻¹)
      (fun k => inv_pos.2 (hc k)) = L := by
  obtain ⟨⟨n, γ, _, _, _, _⟩, w, _⟩ := L
  refine mk_congr (fun k t => ?_) (fun k t => ?_) ..
  · show γ k ((g k).toFun ((g k).toOrderIso.symm t)) = γ k t
    rw [CircleReparam.toFun_symm]
  · show (c k)⁻¹ • c k • w k ((g k).toFun ((g k).toOrderIso.symm t)) = w k t
    rw [CircleReparam.toFun_symm, inv_smul_smul₀ (hc k).ne']

/-- A band slide of a link with new parameters and stretched framings gives one of the link, with
the same components, and with the slid component running the same way if it does so. -/
theorem IsBandedAlong.of_reparameterised {g : Fin L.numComponents → CircleReparam}
    {c : Fin L.numComponents → ℝ} {hc : ∀ k, 0 < c k}
    (h : (L.reparameterised g c hc).IsBandedAlong L' e i j ε φ) :
    ∃ (M : SpatialFramedLink) (f : Fin L.numComponents ≃ Fin M.numComponents),
      L'.IsIsotopicVia M (e.symm.trans f) ∧ L.IsBandedAlong M f i j (ε * c j) φ ∧
      (KeepsFraming (φ '' bandCube) ((L.reparameterised g c hc).curve i)
          (deriv ((L.reparameterised g c hc).curve i)) (L'.curve (e i)) (deriv (L'.curve (e i))) →
        KeepsFraming (φ '' bandCube) (L.curve i) (deriv (L.curve i))
          (M.curve (f i)) (deriv (M.curve (f i)))) := by
  have key := h.reparameterised (fun k => (g k).symm) (fun k => (c k)⁻¹) fun k => inv_pos.2 (hc k)
  have transfer : ∀ (A : SpatialFramedLink) (heq : A = L) (M : SpatialFramedLink)
      (f : Fin A.numComponents ≃ Fin M.numComponents) (i' j' : Fin A.numComponents) (ε' : ℝ),
      (i' : ℕ) = i → (j' : ℕ) = j → A.IsBandedAlong M f i' j' ε' φ →
        ∃ f' : Fin L.numComponents ≃ Fin M.numComponents, L.IsBandedAlong M f' i j ε' φ ∧
          ∀ (k : Fin A.numComponents) (k' : Fin L.numComponents), (k : ℕ) = k' → f k = f' k' := by
    rintro A rfl M f i' j' ε' hi hj hb
    obtain rfl := Fin.ext hi
    obtain rfl := Fin.ext hj
    exact ⟨f, hb, fun k k' hk => congrArg f (Fin.ext hk)⟩
  obtain ⟨f, hf, hfe⟩ := transfer _ (reparameterised_symm L g c hc) _ _ _ _ _ rfl rfl key
  have hfk : ∀ k, f k = e k := fun k => (hfe k k rfl).symm
  refine ⟨_, f, ?_, by rwa [div_inv_eq_mul] at hf, fun hdir t s ht hts => ?_⟩
  · rw [show e.symm.trans f = Equiv.refl _ from Equiv.ext fun k =>
      (hfk _).trans (e.apply_symm_apply k)]
    exact L'.isIsotopicVia_reparameterised _ _ _
  set u := (g i).symm with hu
  have hM : (L'.reparameterised (fun k => (g (e.symm k)).symm) (fun k => (c (e.symm k))⁻¹)
      fun k => inv_pos.2 (hc _)).curve (f i) = fun x => L'.curve (e i) (u.toFun x) := by
    rw [hfk]
    show (fun x => L'.curve (e i) ((g (e.symm (e i))).symm.toFun x)) = _
    rw [e.symm_apply_apply i]
  have hgu : (g i).toFun (u.toFun s) = s := CircleReparam.toFun_symm _ _
  erw [hM] at ht hts ⊢
  have hts' : L'.curve (e i) (u.toFun t) = (L.reparameterised g c hc).curve i (u.toFun s) :=
    hts.trans (congrArg (L.curve i) hgu.symm)
  obtain ⟨b, hb, hd⟩ := hdir _ _ ht hts'
  have hdg : deriv ((L.reparameterised g c hc).curve i) (u.toFun s) =
      deriv (g i).toFun (u.toFun s) • deriv (L.curve i) s := by
    conv_rhs => arg 2; rw [← hgu]
    exact (((L.smooth i).differentiable (by simp) _).hasDerivAt.scomp _
      ((g i).differentiable _).hasDerivAt).deriv
  refine ⟨deriv u.toFun t * (b * deriv (g i).toFun (u.toFun s)),
    mul_pos (u.deriv_pos t) (mul_pos hb ((g i).deriv_pos _)), ?_⟩
  rw [mul_smul, mul_smul, ← hdg, ← hd]
  exact (((L'.smooth (e i)).differentiable (by simp) _).hasDerivAt.scomp t
    (u.differentiable t).hasDerivAt).deriv

end Canon.SpatialFramedLink

end
