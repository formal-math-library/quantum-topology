import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.Fold
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.OpenBraid

/-!
# Removable braids in a closed braid

A value of braids with labelled components that the labelled Markov moves and the boxes of the
Brunnian braid keep is kept by every braid that such boxes remove from downward lines: on the
traced braid of the line these boxes are conjugates of that braid multiplied on. So it is kept by
the deep commutators of pure braids.

## Main results

* `Canon.TracedBraid.apply_inclusion_mul_of_mem_removableBraids`
* `Canon.TracedBraid.apply_mul_of_mem_lowerCentralSeries`
-/

noncomputable section

namespace Canon.TracedBraid

open BraidGroup SlicedTangle

variable {m n N p : ℕ} {κ X : Type*} {F : Labelled κ → X}

/-- Every consistent labelling of `x`, if it has `p` tops, has one of `y` with the same labels at
these and the same value. -/
private def Carries (F : Labelled κ → X) (p : ℕ) (x y : Σ N, BraidGroup N) : Prop :=
  ∀ f : ℕ → κ, p ≤ x.1 → IsConsistent 0 (x, f) →
    p ≤ y.1 ∧ ∃ g, IsConsistent 0 (y, g) ∧ (∀ q < p, f q = g q) ∧ F (x, f) = F (y, g)

private theorem Carries.refl (x : Σ N, BraidGroup N) : Carries F p x x :=
  fun f hp hf => ⟨hp, f, hf, fun _ _ => rfl, rfl⟩

private theorem Carries.trans {x y z : Σ N, BraidGroup N} (h : Carries F p x y)
    (h' : Carries F p y z) : Carries F p x z := fun f hp hf => by
  obtain ⟨hp', g, hg, e, he⟩ := h f hp hf
  obtain ⟨hp'', k, hk, e', he'⟩ := h' g hp' hg
  exact ⟨hp'', k, hk, fun q hq => (e q hq).trans (e' q hq), he.trans he'⟩

private theorem carries_of_equiv
    (hF : ∀ x y, LabelEquiv 0 x y → IsConsistent 0 x → F x = F y) {x y : Σ N, BraidGroup N}
    (h : Equiv p x y) : Carries F p x y := by
  intro f hp hf
  obtain ⟨g, hg⟩ := Equiv.exists_labelEquiv h (f := f) fun q _ hq => hf q (Nat.zero_le q) hq
  have h₀ := hg.mono (Nat.zero_le p)
  exact ⟨h.le_iff.1 hp, g, h₀.isConsistent_iff.1 hf, fun q hq => (hg.sameEnds hp q hq).1,
    hF _ _ h₀ hf⟩

private theorem carries_of_box
    (hB : ∀ {N : ℕ} (h : n + 2 ≤ N) (c β : BraidGroup N) (f : ℕ → κ),
      IsConsistent 0 ((⟨N, β⟩ : Σ k, BraidGroup k), f) →
        F (⟨N, c * inclusion h (ofWord (BraidWord.brunnianWord n)) * c⁻¹ * β⟩, f) =
          F (⟨N, β⟩, f))
    (h : n + 2 ≤ N) (c β : BraidGroup N) :
    Carries F p ⟨N, c * inclusion h (ofWord (BraidWord.brunnianWord n)) * c⁻¹ * β⟩ ⟨N, β⟩ ∧
      Carries F p ⟨N, β⟩ ⟨N, c * inclusion h (ofWord (BraidWord.brunnianWord n)) * c⁻¹ * β⟩ := by
  have e : ∀ f : ℕ → κ, IsConsistent 0 ((⟨N, c * inclusion h (ofWord (BraidWord.brunnianWord n)) *
      c⁻¹ * β⟩ : Σ k, BraidGroup k), f) ↔ IsConsistent 0 ((⟨N, β⟩ : Σ k, BraidGroup k), f) :=
    fun f => by
    have hs : strandPerm N (c * inclusion h (ofWord (BraidWord.brunnianWord n)) * c⁻¹) = 1 := by
      have hb : strandPerm (n + 2) (ofWord (BraidWord.brunnianWord n)) = 1 := by
        rw [strandPerm, MonoidHom.comp_apply, BraidWord.toPerm_brunnianWord, map_one]
      rw [map_mul, map_mul, strandPerm_inclusion, hb, mul_one, ← map_mul, mul_inv_cancel,
        map_one]
    simp only [IsConsistent, map_mul _ (_ * c⁻¹) β, hs, one_mul]
  exact ⟨fun f hp hf => ⟨hp, f, (e f).1 hf, fun _ _ => rfl, hB h c β f ((e f).1 hf)⟩,
    fun f hp hf => ⟨hp, f, (e f).2 hf, fun _ _ => rfl, (hB h c β f hf).symm⟩⟩

/-- A value of labelled closed braids that the labelled Markov moves and conjugates of the
Brunnian braid keep is kept by a braid removable from downward lines. -/
theorem apply_inclusion_mul_of_mem_removableBraids
    (hF : ∀ x y, LabelEquiv 0 x y → IsConsistent 0 x → F x = F y)
    (hB : ∀ {N : ℕ} (h : n + 2 ≤ N) (c β : BraidGroup N) (f : ℕ → κ),
      IsConsistent 0 ((⟨N, β⟩ : Σ k, BraidGroup k), f) →
        F (⟨N, c * inclusion h (ofWord (BraidWord.brunnianWord n)) * c⁻¹ * β⟩, f) =
          F (⟨N, β⟩, f))
    {z : BraidGroup m} (hz : z ∈ removableBraids n {((), false)} m) (h : m ≤ N) (W : BraidGroup N)
    {f : ℕ → κ} (hf : IsConsistent 0 ((⟨N, W⟩ : Σ k, BraidGroup k), f)) :
    F (⟨N, inclusion h z * W⟩, f) = F (⟨N, W⟩, f) := by
  obtain ⟨u, rfl⟩ := ofWord_surjective z
  set down : TangleEnd Unit := ((), false)
  set R := List.replicate (N - m) down ++ List.replicate N (((), true) : TangleEnd Unit) with hR
  set S := List.replicate m down ++ R with hS
  have e : BoxEquivalent n {down} {a | a.1 ∈ Set.univ} S S
      ((braidSlices (List.replicate m down) u).map (Slice.whisker · [] R)) [] :=
    ((hz.2 _ u (by simp) (fun a ha => by simp [List.eq_of_mem_replicate ha]) rfl).whisker
      [] R).mono fun _ _ => Set.mem_univ _
  have hd : (downLabels S).length = N := by simp [hS, hR, downLabels, down]; omega
  have hu : (upLabels S).length = N := by simp [hS, hR, upLabels, down]
  have hx : Fits (downLabels S) (upLabels S) ((⟨N, W⟩ : Σ k, BraidGroup k), fun _ => ()) :=
    ⟨hd.le, List.ext_getElem (by simp) fun _ _ _ => rfl,
      List.ext_getElem (by simp [hd, hu]) fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hev := congrArg Prod.fst (evalLabelled_braidSlices_down (s := List.replicate m down)
    List.length_replicate (fun a ha => by simp [List.eq_of_mem_replicate ha, down]) [] R u
    (show (downLabels ([] : List (TangleEnd Unit))).length + m ≤ N by simpa) W fun _ => ())
  suffices key : ∀ x y : Labelled Unit,
      Relation.EqvGen (fun x y => LabelEquiv N x y ∨ BoxStep n Set.univ x y) x y →
      Carries F N x.1 y.1 ∧ Carries F N y.1 x.1 by
    have chain := eqvGen_of_boxEquivalent (fun a ha => by simp [Set.mem_singleton_iff.1 ha, down])
      e hx
    rw [hd] at chain
    have k := (key _ _ chain).2 f le_rfl hf
    rw [hev, show shift _ _ (ofWord u) = inclusion h (ofWord u) from DFunLike.congr_fun
      (BraidGroup.hom_ext fun i => by simp) _] at k
    obtain ⟨-, g, hg, heq, hval⟩ := k
    exact (hF _ _ (.mk_congr rfl fun q hq => (heq q hq).symm) hg).symm.trans hval.symm
  intro x y e
  induction e with
  | refl x => exact ⟨.refl _, .refl _⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩
  | rel x y hxy =>
    rcases hxy with hxy | ⟨M, hM, c, β, _, -, rfl, rfl⟩
    · exact ⟨carries_of_equiv hF hxy.equiv, carries_of_equiv hF hxy.equiv.symm⟩
    · exact carries_of_box hB hM c β

/-- A value of labelled closed braids that the labelled Markov moves and conjugates of the
Brunnian braid of degree `n` keep is kept by pure braids of depth `n`. -/
theorem apply_mul_of_mem_lowerCentralSeries
    (hF : ∀ x y, LabelEquiv 0 x y → IsConsistent 0 x → F x = F y)
    (hB : ∀ {N : ℕ} (h : n + 2 ≤ N) (c β : BraidGroup N) (f : ℕ → κ),
      IsConsistent 0 ((⟨N, β⟩ : Σ k, BraidGroup k), f) →
        F (⟨N, c * inclusion h (ofWord (BraidWord.brunnianWord n)) * c⁻¹ * β⟩, f) =
          F (⟨N, β⟩, f))
    (W : BraidGroup N) {x : BraidGroup N} (hx : x ∈ (pureBraidGroup N).lowerCentralSeries n)
    {f : ℕ → κ} (hf : IsConsistent 0 ((⟨N, W⟩ : Σ k, BraidGroup k), f)) :
    F (⟨N, x * W⟩, f) = F (⟨N, W⟩, f) := by
  rw [← Subgroup.top_subtype_lowerCentralSeries] at hx
  obtain ⟨g, hg, rfl⟩ := hx
  have hz := BraidGroup.mem_of_mem_lowerCentralSeries
    (isFoldClosed_removableBraids n ({((), false)} : Set (TangleEnd Unit)))
    (fun _ h _ hx => inclusion_treeWord_mem_removableBraids h hx) hg
  simpa [inclusion_le_refl] using
    apply_inclusion_mul_of_mem_removableBraids hF hB hz le_rfl W hf

end Canon.TracedBraid
