import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.KnotNormalForm
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.Tripling

/-!
# Pure braid boxes in knot words as short-circuit closures

A connected closed word with a box, an arbitrary pure braid inserted at one of its lines, is the
short-circuit closure of a pure braid that depends on the one in the box by a homomorphism and a
fixed pure braid.

## Main results

* `Canon.SlicedTangle.exists_shortCircuit_family`
-/

namespace Canon.SlicedTangle

open BraidGroup (ofWord pureBraidGroup shift shift_mem_pureBraidGroup)
open CodeValue (Word)

variable {N : ℕ} {s : List (TangleEnd Unit)} {X Y : Word}

/-- A pure braid box at any line of a closed word moves under maxima over pairs. -/
theorem exists_box_under_caps (hs : s.length = N) (hX : IsPath [] X s) (hY : IsPath s Y []) :
    ∃ (es : List (TangleEnd Unit)) (X' : Word)
      (ψ : BraidGroup N →* BraidGroup (2 * es.length)),
      IsPath [] X' (pairEnds es) ∧ (∀ z ∈ pureBraidGroup N, ψ z ∈ pureBraidGroup _) ∧
      (∃ (a : BraidGroup (2 * es.length)) (d : ℕ) (h : d + N ≤ 2 * es.length),
        ∀ z, ψ z = a * shift d h z * a⁻¹) ∧
        ∀ (c : BraidWord N) (c' : BraidWord (2 * es.length)), ofWord c ∈ pureBraidGroup N →
          ofWord c' = ψ (ofWord c) → PlainIsotopic [] [] (X ++ (braidSlices s c ++ Y))
            (X' ++ (braidSlices (pairEnds es) c' ++ pairCaps es)) := by
  obtain ⟨ds, es, g, hg, iY⟩ := hasPlatForm_of_isPath hY
  simp only [List.nil_append, map_whisker_nil] at hg iY
  have hlen : (pairEnds ds).length + N = 2 * es.length := by
    obtain ⟨m, u, hm, he, -⟩ := hg
    have := congrArg List.length he
    simp at this ⊢
    omega
  obtain ⟨u, hu, iu⟩ := hg.exists_word (n := 2 * es.length) (by simpa [hs] using hlen)
  have pU : IsPath s ((pairCups ds).map (Slice.whisker · [] s)) (pairEnds ds ++ s) := by
    simpa using (isPath_pairCups ds).whisker [] s
  refine ⟨es, X ++ ((pairCups ds).map (Slice.whisker · [] s) ++ g),
    (MulAut.conj (ofWord u)).toMonoidHom.comp (shift _ hlen.le), hX.append (pU.append hg.isPath),
    fun z hz => ?_, ⟨_, _, hlen.le, fun z => rfl⟩, fun c c' hc hc' => ?_⟩
  · exact (MonoidHom.normal_ker _).conj_mem _ (shift_mem_pureBraidGroup _ hz) (ofWord u)
  have pc : IsPath s (braidSlices (Coupon := NoCoupon Unit) s c) s :=
    (isPath_braidSlices (Coupon := NoCoupon Unit) s c).trans_eq (braidEnds_of_pure hs hc)
  have es₀ : braidSlices (Coupon := NoCoupon Unit) (pairEnds ds ++ (s ++ []))
      (shiftWord (pairEnds ds).length hlen.le c) =
      (braidSlices s c).map (Slice.whisker · (pairEnds ds) []) :=
    braidSlices_shiftWord hs hlen.le c
  rw [List.append_nil] at es₀
  have ecs : braidEnds (pairEnds ds ++ s) (shiftWord (pairEnds ds).length hlen.le c) =
      pairEnds ds ++ s := braidEnds_of_pure (by simpa [hs] using hlen) (by
    rw [ofWord_shiftWord]; exact shift_mem_pureBraidGroup _ hc)
  have ew : ofWord (u ++ shiftWord (pairEnds ds).length hlen.le c) = ofWord (c' ++ u) := by
    rw [BraidGroup.ofWord_append, BraidGroup.ofWord_append, hc', ofWord_shiftWord]
    simp [MulAut.conj_apply, mul_assoc]
  have swap := (wordIsotopic_braidSlices (Coupon := NoCoupon Unit) (s := pairEnds ds ++ s)
    (by simpa [hs] using hlen) ew).plain
  rw [braidEnds_append, ecs, hu, braidSlices_append, braidSlices_append, ecs, hu, es₀] at swap
  -- the box passes the minima, then the braiding
  have cm := (wordIsotopic_comm (isPath_pairCups ds) pc []).plain
  simp only [List.nil_append, List.append_nil, map_whisker_nil] at cm
  have pE := isPath_pairCaps es
  have pc' : IsPath (pairEnds es) (braidSlices (Coupon := NoCoupon Unit) (pairEnds es) c')
      (pairEnds es) :=
    (isPath_braidSlices (Coupon := NoCoupon Unit) _ c').trans_eq
      (braidEnds_of_pure (length_pairEnds es) (hc' ▸
        (MonoidHom.normal_ker _).conj_mem _ (shift_mem_pureBraidGroup _ hc) (ofWord u)))
  have pcw : IsPath (pairEnds ds ++ s)
      ((braidSlices (Coupon := NoCoupon Unit) s c).map (Slice.whisker · (pairEnds ds) []))
      (pairEnds ds ++ s) := by
    simpa using pc.whisker (pairEnds ds) []
  have h₁ := (PlainIsotopic.refl hX).append ((PlainIsotopic.refl pc).append iY)
  have h₂ := (PlainIsotopic.refl hX).append
    (cm.append ((PlainIsotopic.refl hg.isPath).append (.refl pE)))
  have h₂' := (PlainIsotopic.refl hX).append (cm.symm.append
    ((PlainIsotopic.refl hg.isPath).append (.refl pE)))
  have h₃ := (PlainIsotopic.refl (hX.append pU)).append
    ((((PlainIsotopic.refl pcw).append iu.symm).trans (swap.trans
      (iu.append (.refl pc')))).append (.refl pE))
  simp only [List.append_assoc] at h₁ h₂ h₂' h₃ ⊢
  exact h₁.trans (h₂'.trans h₃)

/-- **A box of pure braids in a knot word.** -/
theorem exists_shortCircuit_family (hs : s.length = N) (hX : IsPath [] X s)
    (hY : IsPath s Y []) (hc : ColourConnected (X ++ Y)) (hne : X ++ Y ≠ []) :
    ∃ (k : ℕ) (φ : BraidGroup N →* BraidGroup (2 * k + 1)) (y : BraidGroup (2 * k + 1)),
      y ∈ pureBraidGroup _ ∧ (∀ z ∈ pureBraidGroup N, φ z ∈ pureBraidGroup _) ∧
      (∃ (a : BraidGroup (2 * k + 1)) (d : ℕ) (h : d + N ≤ 2 * k + 1),
        ∀ z, φ z = a * shift d h z * a⁻¹) ∧
        ∀ (c : BraidWord N) (u : BraidWord (2 * k + 1)), ofWord c ∈ pureBraidGroup N →
          ofWord u = φ (ofWord c) * y →
          PlainIsotopic [] [] (X ++ (braidSlices s c ++ Y)) (closeLong (shortCircuitWord u)) := by
  obtain ⟨es, X', ψ, hX', hψ, ⟨a, d, hd, eψ⟩, iψ⟩ := exists_box_under_caps hs hX hY
  have i₀ : PlainIsotopic [] [] (X ++ Y) (X' ++ pairCaps es) :=
    iψ [] [] (one_mem _) (by simp)
  obtain ⟨k, hk, p, q, hbox⟩ := exists_boxShape hX' fun e =>
    not_plainIsotopic_nil hc hne (i₀.trans e)
  obtain ⟨hx, ix⟩ := hbox [] (one_mem _)
  change braidEnds _ (q ++ p) = _ at hx
  obtain ⟨T, B, hT, hB, hy⟩ :=
    exists_pure_of_colourConnected (hc.of_plainIsotopic (i₀.trans ix)) hx
  refine ⟨k, ((MulAut.conj (ofWord (T ++ q))).toMonoidHom.comp (shift 1 hk)).comp ψ,
    ofWord (T ++ ((q ++ p) ++ B)), hy,
    fun z hz => (MonoidHom.normal_ker _).conj_mem _ (shift_mem_pureBraidGroup _ (hψ z hz))
      (ofWord (T ++ q)), ⟨ofWord (T ++ q) * shift 1 hk a, 1 + d, by omega, fun z => ?_⟩,
    fun c u hcp hu => ?_⟩
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, eψ, map_mul,
      map_inv]
    rw [show shift 1 hk (shift d hd z) = shift (1 + d) (by omega) z from DFunLike.congr_fun
      (BraidGroup.hom_ext (φ := (shift 1 hk).comp (shift d hd)) fun i => by
        simp [Nat.add_assoc]) z]
    group
  obtain ⟨c', hc'⟩ := BraidGroup.ofWord_surjective (ψ (ofWord c))
  obtain ⟨hxc, ic⟩ := hbox c' (hc' ▸ hψ _ hcp)
  have e : ofWord (T ++ ((q ++ (shiftWord 1 hk c' ++ p)) ++ B)) = ofWord u := by
    simp only [hu, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hc']
    repeat rw [BraidGroup.ofWord_append]
    rw [ofWord_shiftWord]
    group
  refine (iψ c c' hcp hc').trans (ic.trans ((plainIsotopic_closeLong_free hxc hT hB).trans
    (plainIsotopic_closeLong (plainIsotopic_shortCircuitWord_congr ?_ e))))
  rw [e, hu]
  exact mul_mem ((MonoidHom.normal_ker _).conj_mem _ (shift_mem_pureBraidGroup _ (hψ _ hcp))
    (ofWord (T ++ q))) hy

end Canon.SlicedTangle
