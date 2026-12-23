/-
Loops round an axis that keep two sets of strands apart are products.
-/
import Canon.Lemmas.Braid.ConfLoop.Jump
import Canon.Lemmas.SkeinStructure.TorusLoops.Braids
import Canon.Lemmas.Homfly.FramedSkein.AnnulusCommute

/-!
# Separated loops round an axis

If at every angle one invariant set of points of a loop is farther from the axis than the others,
its toroidal closed braid is the product of those of the two sets, the farther one on top.

## Main definitions

* `SkeinStructure.TorusLoops.loopValue`: the value of a loop in the skein of the thickened torus.

## Main results

* `SkeinStructure.TorusLoops.loopValue_eq_mul`: separated loops are products.
* `SkeinStructure.TorusLoops.closure_eq_loopValue`: a loop that reads a word has its value.
-/

noncomputable section

namespace SkeinStructure.TorusLoops

open Set Braid Braid.ClosedBraid Skein
open Homfly.LoopBands (angle)
open scoped Manifold ContDiff

variable {n m m' : ℕ} {o : Fin n} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
  {o₁ : Fin m} {π₁ : Equiv.Perm (Fin m)} {ι : Fin m → Fin n}

/-- An invariant set of points of a loop forms a loop. -/
theorem isConfLoop_comp (h : IsConfLoop π r z) (hι : Function.Injective ι)
    (hπ : ∀ a, π (ι a) = ι (π₁ a)) :
    IsConfLoop π₁ (fun a => r (ι a)) (fun a => z (ι a)) where
  contDiff_r a := h.contDiff_r _
  contDiff_z a := h.contDiff_z _
  pos a θ := h.pos _ θ
  inj θ a b hr hz := hι (h.inj θ _ _ hr hz)
  shift_r a θ := by rw [h.shift_r, hπ]
  shift_z a θ := by rw [h.shift_z, hπ]

/-- The axis of an invariant set that contains the axis is fixed. -/
theorem apply_axis_comp (h0 : π o = o) (hι : Function.Injective ι)
    (hπ : ∀ a, π (ι a) = ι (π₁ a)) (ho : ι o₁ = o) : π₁ o₁ = o₁ :=
  hι (by rw [← hπ, ho, h0])

/-- A point of an invariant set is seen as before. -/
theorem rel_comp (ho : ι o₁ = o) (a : Fin m) (θ : ℝ) :
    rel o₁ (fun b => r (ι b)) (fun b => z (ι b)) a θ = rel o r z (ι a) θ := by
  simp [rel, ho]

/-- A good width of a loop is good for an invariant set of its points. -/
theorem isTorusWidth_comp {ε : ℝ} (hε : IsTorusWidth o r z ε) (hι : Function.Injective ι)
    (ho : ι o₁ = o) : IsTorusWidth o₁ (fun b => r (ι b)) (fun b => z (ι b)) ε :=
  ⟨hε.1, hε.2.1, fun θ a b x ha hb hx he => hι (hε.2.2 θ _ _ x
    (fun h => ha (hι (h.trans ho.symm))) (fun h => hb (hι (h.trans ho.symm))) hx
    (by rwa [rel_comp ho, rel_comp ho] at he))⟩

/-- A point of an invariant set keeps its period. -/
theorem period_comp (hι : Function.Injective ι) (hπ : ∀ a, π (ι a) = ι (π₁ a)) (a : Fin m) :
    Function.minimalPeriod π₁ a = Function.minimalPeriod π (ι a) :=
  Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => by
    have h : Function.Semiconj ι π₁ π := fun b => (hπ b).symm
    show (⇑π₁)^[k] a = a ↔ (⇑π)^[k] (ι a) = ι a
    rw [← (h.iterate_right k).eq, hι.eq_iff]

/-- A point of an invariant set has the same band. -/
theorem band_comp (hι : Function.Injective ι) (hπ : ∀ a, π (ι a) = ι (π₁ a)) (ho : ι o₁ = o)
    (ε : ℝ) (a : Fin m) :
    band o₁ π₁ (fun b => r (ι b)) (fun b => z (ι b)) ε a = band o π r z ε (ι a) := by
  funext p
  simp [band, angle, period_comp hι hπ, rel_comp ho]

/-- Being in one cycle does not change for the points of an invariant set. -/
theorem sameCycle_comp (hπ : ∀ a, π (ι a) = ι (π₁ a)) {a : Fin m}
    {k : Fin n} : π.SameCycle (ι a) k ↔ ∃ b, ι b = k ∧ π₁.SameCycle a b := by
  have hpow : ∀ (q : ℕ) (a : Fin m), (π ^ q) (ι a) = ι ((π₁ ^ q) a) := fun q a => by
    induction q with
    | zero => rfl
    | succ q ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih, hπ, Equiv.Perm.mul_apply]
  constructor
  · intro hs
    obtain ⟨q, -, rfl⟩ := hs.exists_pow_eq'
    exact ⟨(π₁ ^ q) a, (hpow q a).symm, (q : ℤ), zpow_natCast π₁ q ▸ rfl⟩
  · rintro ⟨b, rfl, hs⟩
    obtain ⟨q, -, rfl⟩ := hs.exists_pow_eq'
    exact ⟨(q : ℤ), by rw [zpow_natCast]; exact hpow q a⟩

variable {R : Type*} [CommRing R] (c z₀ δ : R)

/-- The value of a loop in the skein of the thickened torus. -/
def loopValue (h : IsConfLoop π r z) (h0 : π o = o) :
    Homfly.FramedSkeinAlgebra Surface.torusOrientation c z₀ δ :=
  Submodule.Quotient.mk (Finsupp.single (torusClass h h0) 1)

/-- The bands of a good width through base slots give the value of a loop. -/
theorem loopValue_eq_mk (h : IsConfLoop π r z) (h0 : π o = o) {ε : ℝ}
    (hε : IsTorusWidth o r z ε) {k : ℕ} {f : Fin k → Fin n} (hf : IsAxisBase o π f) :
    loopValue c z₀ δ h h0 =
      Homfly.FramedSkein.mk _ c z₀ δ _ (isBandFamily h h0 hε hf) := by
  rw [loopValue, ← mk_eq_torusClass h h0 hε, mk_band_base h h0 hε (isAxisBase_axisCycleMin h0) hf]
  rfl

/-- **Separated loops.**  If the points of a loop other than the axis fall into two invariant
sets, those of the first being farther from the axis at every angle, its value is the product of
the values of the two sets. -/
theorem loopValue_eq_mul {π₂ : Equiv.Perm (Fin m')} {o₂ : Fin m'} {κ : Fin m' → Fin n}
    (h : IsConfLoop π r z) (h0 : π o = o) (hι : Function.Injective ι)
    (hπ₁ : ∀ a, π (ι a) = ι (π₁ a)) (ho₁ : ι o₁ = o) (hκ : Function.Injective κ)
    (hπ₂ : ∀ a, π (κ a) = κ (π₂ a)) (ho₂ : κ o₂ = o)
    (hcover : ∀ k, k ∈ range ι ∨ k ∈ range κ)
    (hsep : ∀ θ a b, a ≠ o₁ → b ≠ o₂ → ‖rel o r z (κ b) θ‖ < ‖rel o r z (ι a) θ‖) :
    loopValue c z₀ δ h h0 =
      loopValue c z₀ δ (isConfLoop_comp h hι hπ₁) (apply_axis_comp h0 hι hπ₁ ho₁) *
        loopValue c z₀ δ (isConfLoop_comp h hκ hπ₂) (apply_axis_comp h0 hκ hπ₂ ho₂) := by
  have h₁ := isConfLoop_comp h hι hπ₁
  have h₂ := isConfLoop_comp h hκ hπ₂
  have h10 := apply_axis_comp h0 hι hπ₁ ho₁
  have h20 := apply_axis_comp h0 hκ hπ₂ ho₂
  obtain ⟨ε, hε⟩ := exists_torusWidth h h0
  set f₁ := axisCycleMin o₁ π₁
  set f₂ := axisCycleMin o₂ π₂
  have hf₁ := isAxisBase_axisCycleMin (o := o₁) h10
  have hf₂ := isAxisBase_axisCycleMin (o := o₂) h20
  have hne : ∀ a b, a ≠ o₁ → b ≠ o₂ → ι a ≠ κ b := fun a b ha hb he =>
    (hsep 0 a b ha hb).ne (by rw [he])
  have hf : IsAxisBase o π (Fin.append (fun a => ι (f₁ a)) fun b => κ (f₂ b)) := by
    refine ⟨fun d => ?_, fun k hk => ?_⟩
    · induction d using Fin.addCases with
      | left d => simpa [← ho₁, hι.eq_iff] using hf₁.1 d
      | right d => simpa [← ho₂, hκ.eq_iff] using hf₂.1 d
    · rcases hcover k with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have ha : a ≠ o₁ := fun he => hk (by rw [he, ho₁])
        obtain ⟨d, hd, hu⟩ := hf₁.2 a ha
        refine ⟨Fin.castAdd _ d, ?_, fun e he => ?_⟩
        · simp only [Fin.append_left]
          exact (sameCycle_comp hπ₁).2 ⟨a, rfl, hd⟩
        · induction e using Fin.addCases with
          | left e =>
            simp only [Fin.append_left] at he
            obtain ⟨b, hb, hs⟩ := (sameCycle_comp hπ₁).1 he
            rw [hu e (hι hb ▸ hs)]
          | right e =>
            simp only [Fin.append_right] at he
            obtain ⟨b, hb, hs⟩ := (sameCycle_comp hπ₂).1 he
            refine (hne a b ha (fun hb' => hk ?_) hb.symm).elim
            rw [← hb, hb', ho₂]
      · have hb : b ≠ o₂ := fun he => hk (by rw [he, ho₂])
        obtain ⟨d, hd, hu⟩ := hf₂.2 b hb
        refine ⟨Fin.natAdd _ d, ?_, fun e he => ?_⟩
        · simp only [Fin.append_right]
          exact (sameCycle_comp hπ₂).2 ⟨b, rfl, hd⟩
        · induction e using Fin.addCases with
          | left e =>
            simp only [Fin.append_left] at he
            obtain ⟨a, ha, hs⟩ := (sameCycle_comp hπ₁).1 he
            refine (hne a b (fun ha' => hk ?_) hb ha).elim
            rw [← ha, ha', ho₁]
          | right e =>
            simp only [Fin.append_right] at he
            obtain ⟨a, ha, hs⟩ := (sameCycle_comp hπ₂).1 he
            rw [hu e (hκ ha ▸ hs)]
  have hb₁ := isBandFamily h₁ h10 (isTorusWidth_comp hε hι ho₁) hf₁
  have hb₂ := isBandFamily h₂ h20 (isTorusWidth_comp hε hκ ho₂) hf₂
  -- at one angle the farther point is higher
  have hlog : ∀ i j (p q : ℝ × ℝ),
      (band o₁ π₁ (fun b => r (ι b)) (fun b => z (ι b)) ε (f₁ i) p).1 =
        (band o₂ π₂ (fun b => r (κ b)) (fun b => z (κ b)) ε (f₂ j) q).1 →
      (band o₂ π₂ (fun b => r (κ b)) (fun b => z (κ b)) ε (f₂ j) q).2 <
        (band o₁ π₁ (fun b => r (ι b)) (fun b => z (ι b)) ε (f₁ i) p).2 := fun i j p q he => by
    obtain ⟨e, he⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd he)
    have ha : (π₁ ^ e) (f₁ i) ≠ o₁ := fun h' => hf₁.1 i ((π₁ ^ e).injective
      (h'.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h10 e).symm))
    simp only [band]
    rw [he, rel_add_turns h₁ h10, rel_comp ho₁, rel_comp ho₂]
    refine Real.log_lt_log (norm_pos_iff.2 (rel_ne_zero h (fun h' => ?_) _))
      (hsep _ _ _ ha (hf₂.1 j))
    exact hf₂.1 j (hκ (h'.trans ho₂.symm))
  have hfam : ∀ u, IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (Fin.append
        (fun i p => ((band o₁ π₁ (fun b => r (ι b)) (fun b => z (ι b)) ε (f₁ i) p).1,
          Height.unitUp u (band o₁ π₁ (fun b => r (ι b)) (fun b => z (ι b)) ε (f₁ i) p).2))
        fun j p => ((band o₂ π₂ (fun b => r (κ b)) (fun b => z (κ b)) ε (f₂ j) p).1,
          Height.unitDown u (band o₂ π₂ (fun b => r (κ b)) (fun b => z (κ b)) ε (f₂ j) p).2)) := by
    intro u
    refine (hb₁.prodMap_id (Height.contDiff_mix_apply Height.contDiff_up contDiff_id u)
      (Height.deriv_unitUp_pos u)).append (hb₂.prodMap_id
      (Height.contDiff_mix_apply Height.contDiff_down contDiff_id u)
      (Height.deriv_unitDown_pos u)) (Set.disjoint_left.2 ?_)
    rintro x ⟨i, s, t, -, rfl⟩ ⟨j, s', t', -, he⟩
    have hlt := hlog i j (s, t) (s', t') (congrArg Prod.fst he).symm
    have hw := Height.mix_weights_pos
      (sub_pos.2 ((Height.down_neg (band o₂ π₂ (fun b => r (κ b)) (fun b => z (κ b)) ε (f₂ j)
        (s', t')).2).trans (Height.up_pos (band o₁ π₁ (fun b => r (ι b)) (fun b => z (ι b)) ε
        (f₁ i) (s, t)).2))) (sub_pos.2 hlt) u
    refine (ne_of_lt ?_) (congrArg Prod.snd he)
    simp only [Height.unitDown, Height.mix, id_eq, f₁, f₂] at hw ⊢
    linarith
  rw [loopValue_eq_mk c z₀ δ h h0 hε hf,
    loopValue_eq_mk c z₀ δ h₁ h10 (isTorusWidth_comp hε hι ho₁) hf₁,
    loopValue_eq_mk c z₀ δ h₂ h20 (isTorusWidth_comp hε hκ ho₂) hf₂]
  refine Eq.trans ?_ (Homfly.FramedSkeinAlgebra.mul_mk _ c z₀ δ _ hb₁ _ hb₂).symm
  refine Homfly.FramedSkein.mk_congr _ c z₀ δ (Quotient.sound (Relation.EqvGen.symm _ _
    (Relation.EqvGen.rel _ _ ⟨fun u => Fin.append _ _, Equiv.refl _, fun _ => 1,
      contMDiff_append_family
        (G := fun u i p => ((band o₁ π₁ (fun b => r (ι b)) (fun b => z (ι b)) ε (f₁ i) p).1,
          Height.unitUp u (band o₁ π₁ (fun b => r (ι b)) (fun b => z (ι b)) ε (f₁ i) p).2))
        (G' := fun u j p => ((band o₂ π₂ (fun b => r (κ b)) (fun b => z (κ b)) ε (f₂ j) p).1,
          Height.unitDown u (band o₂ π₂ (fun b => r (κ b)) (fun b => z (κ b)) ε (f₂ j) p).2))
        (fun i => Height.contMDiff_family_vector Height.contDiff_unitUp
          (Skein.contMDiff_const_family (hb₁.1 i)))
        (fun j => Height.contMDiff_family_vector Height.contDiff_unitDown
          (Skein.contMDiff_const_family (hb₂.1 j))),
      fun u _ => hfam u, fun _ => abs_one, ?_, fun i s t => ?_⟩)))
  · funext i p
    induction i using Fin.addCases <;> simp [Height.unitUp_zero, Height.unitDown_zero, f₁, f₂]
  · induction i using Fin.addCases <;>
      simp [Height.unitUp_one, Height.unitDown_one, band_comp hι hπ₁ ho₁, band_comp hκ hπ₂ ho₂,
        f₁, f₂]

/-- **Reading.**  A loop homotopic to one that reads a word has the value of the toroidal closure
of the word, the axis being the slot in which it starts. -/
theorem closure_eq_loopValue {r' z' : Fin n → ℝ → ℝ} (h : IsConfLoop π r z) (h0 : π o = o)
    (hh : ConfHomotopic π r z r' z') {w : List (Fin (n - 1) × Bool)} {e : Fin n ≃ Fin n}
    (hread : ReadsOn r' z' w e 0 (2 * Real.pi)) :
    closure c z₀ δ (e o) (BraidGroup.mk n (FreeGroup.mk w)) = loopValue c z₀ δ h h0 := by
  have hp : (e.symm.trans π).trans e = strandPerm w := ReadsOn.trans_trans_eq_strandPerm hh hread
  have hw : strandPerm w (e o) = e o := by simp [← hp, h0]
  have hc₁ := hh.isConfLoop_right.relabel e
  rw [hp] at hc₁
  have hread₁ := hread.relabel e
  rw [Equiv.symm_trans_self] at hread₁
  obtain ⟨Φ, hΦ, hΦs, hhom⟩ :=
    ReadsOn.confHomotopic hc₁ (isConfLoop_strandPos w) hread₁ (readsOn_strandPos w)
  have hhom' := hhom.trans (ConfHomotopic.comp_reparam (isConfLoop_strandPos w) hΦ hΦs).symm
  rw [closure, braidClass_mk, wordAxisClass, dif_pos hw,
    ← torusClass_eq_of_confHomotopic hhom' hc₁ (isConfLoop_strandPos w) hw,
    torusClass_relabel hh.isConfLoop_right h0 e hc₁ hw,
    ← torusClass_eq_of_confHomotopic hh h hh.isConfLoop_right h0]
  rfl

end SkeinStructure.TorusLoops
