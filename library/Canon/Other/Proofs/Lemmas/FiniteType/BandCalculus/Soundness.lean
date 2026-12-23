import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.Congruence
import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.CycleBraid
import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.BrunnianMove
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Negligible
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.BoxFamily
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.ClosureReplacement
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.GammaEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.NEquivalenceGamma

/-!
# Removable braids and the moves `Mₙ` of knots

Removing a box of the braid of the move `Mₙ` from a word of a knot is a move `Mₙ`: the box becomes
a conjugate of that braid in a short-circuit closure, and conjugates of it are negligible. So the
moves `Mₙ` generate `n`-equivalence as soon as the deep commutators of pure braids are removable.

## Main results

* `Canon.BraidWord.toPerm_brunnianWord`
* `Canon.SlicedTangle.exists_hasWord_eqvGen_brunnianMove`
* `Canon.isNEquivalent_iff_eqvGen_brunnianMove_of_removable`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

namespace BraidGroup

/-- Straight strands added before a braid give a conjugate of straight strands added after it. -/
theorem exists_shift_eq_conj {m : ℕ} : ∀ {d N : ℕ} (h : d + m ≤ N), ∃ c : BraidGroup N,
    ∀ x : BraidGroup m, shift d h x = c * inclusion (by omega) x * c⁻¹
  | 0, N, h => ⟨1, fun x => by simp [shift_zero]⟩
  | d + 1, N, h => by
    obtain ⟨c, hc⟩ := exists_shift_eq_conj (d := d) (N := N) (m := m) (by omega)
    refine ⟨(cycleBraid N)⁻¹ * c, fun x => ?_⟩
    rw [← inv_mul_cancel_left (cycleBraid N) (shift (d + 1) h x), ← shift_mul_cycleBraid h x, hc]
    group

end BraidGroup

namespace BraidWord

open Layer in
/-- The braid of `Bₙ` is pure. -/
theorem toPerm_brunnianWord (n : ℕ) :
    BraidGroup.toPerm (BraidGroup.ofWord (brunnianWord n)) = 1 := by
  have h := bottom_ofWord (brunnianWord n)
  rw [show Layer.ofWord (brunnianWord n) = widen le_rfl (brunnianWord n) by simp [widen],
    bottom_widen_brunnianWord, eq_comm, inv_eq_one] at h
  exact h

end BraidWord

namespace SlicedTangle

open BraidGroup (ofWord toPerm pureBraidGroup)
open CodeValue (Word)

variable {n : ℕ} {D E : Set (TangleEnd Unit)}

/-- The moves `Mₙ` on links in space with one component. -/
private def spaceMove (n : ℕ) (g g' : ProperLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 0) : Prop :=
  BrunnianMove n (ProperLinkType.knotType g.type) (ProperLinkType.knotType g'.type)

private theorem eqvGen_of_isMoveEquivalent
    {L L' : ProperLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 0}
    (h : L.IsMoveEquivalent (spaceMove n) L') :
    Relation.EqvGen (BrunnianMove n) (ProperLinkType.knotType L.type)
      (ProperLinkType.knotType L'.type) := by
  induction h with
  | rel g g' h =>
    rcases h with h | h
    · exact .rel _ _ h
    · rw [show g.type = g'.type from Quot.sound h]
      exact .refl _
  | refl g => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Every conjugate of the braid of `Mₙ` with straight strands added on the left and on the right is
negligible for the moves `Mₙ`. -/
private theorem mem_negligibleSubgroup_conj_shift {N d : ℕ} (h : d + (n + 2) ≤ N)
    (a : BraidGroup N) :
    a * BraidGroup.shift d h (ofWord (BraidWord.brunnianWord n)) * a⁻¹ ∈
      BraidWord.negligibleSubgroup (standardOrientation 3) (spaceMove n) N := by
  obtain ⟨c, hc⟩ := BraidGroup.exists_shift_eq_conj h
  have hm := BraidWord.isNegligible_inclusion (o := standardOrientation 3) (G := spaceMove n)
    (show n + 2 ≤ N by omega) (BraidWord.toPerm_brunnianWord n)
    fun g g' hr => .rel _ _ (.inl hr.replacement)
  rw [hc, show ∀ b, a * (c * b * c⁻¹) * a⁻¹ = a * c * b * (a * c)⁻¹ from fun b => by group]
  exact (BraidWord.negligibleSubgroup_normal _ _ N).conj_mem _ hm _

/-- A box of the braid of `Mₙ` in a word of a knot may be put in or left out by a move `Mₙ`. -/
private theorem eqvGen_brunnianMove_of_box {s : List (TangleEnd Unit)} {N d : ℕ}
    (hd : d + (n + 2) ≤ N) (hs : s.length = N) {X Y : Word} (hX : IsPath [] X s)
    (hY : IsPath s Y []) {K K' : Knot}
    (hK : K.HasWord (X ++ (braidSlices s (shiftWord d hd (BraidWord.brunnianWord n)) ++ Y)))
    (hK' : K'.HasWord (X ++ Y)) : Relation.EqvGen (BrunnianMove n) K.type K'.type := by
  set B := BraidWord.brunnianWord n
  have hc := hK'.colourConnected
  obtain ⟨k, φ, y, hy, hφp, ⟨a, e, he, hφ⟩, iso⟩ :=
    exists_shortCircuit_family hs hX hY hc hK'.ne_nil
  have hB : ofWord B ∈ pureBraidGroup (n + 2) :=
    MonoidHom.mem_ker.2 (BraidWord.toPerm_brunnianWord n)
  have hcp : ofWord (shiftWord d hd B) ∈ pureBraidGroup N := by
    rw [ofWord_shiftWord]
    exact BraidGroup.shift_mem_pureBraidGroup _ hB
  have hz : φ (ofWord (shiftWord d hd B)) ∈
      BraidWord.negligibleSubgroup (standardOrientation 3) (spaceMove n) (2 * k + 1) := by
    rw [ofWord_shiftWord, hφ, show BraidGroup.shift e he (BraidGroup.shift d hd (ofWord B)) =
        BraidGroup.shift (e + d) (by omega) (ofWord B) from DFunLike.congr_fun
      (BraidGroup.hom_ext (φ := (BraidGroup.shift e he).comp (BraidGroup.shift d hd)) fun i => by
        simp [Nat.add_assoc]) _]
    exact mem_negligibleSubgroup_conj_shift _ a
  -- some letter is there, as a box has two strands
  let i₀ : Fin (2 * k + 1 - 1) := ⟨0, by omega⟩
  obtain ⟨u, hune, hu⟩ :=
    GammaEquiv.exists_ne_nil_ofWord_eq (φ (ofWord (shiftWord d hd B))) i₀
  obtain ⟨v, hvne, hv⟩ := GammaEquiv.exists_ne_nil_ofWord_eq y i₀
  have hup : toPerm (ofWord u) = 1 := hu ▸ MonoidHom.mem_ker.1 (hφp _ hcp)
  have hvp : toPerm (ofWord v) = 1 := hv ▸ MonoidHom.mem_ker.1 hy
  obtain ⟨L, L', huv, hL, hL', hr⟩ := BraidWord.Snake.exists_replacesBraid hup hvp hune
  have hKw : K.HasWord (closeLong (shortCircuitWord (u ++ v : BraidWord (2 * k + 1)))) :=
    hK.congr (iso _ _ hcp (by rw [BraidGroup.ofWord_append, hu, hv]))
  have hKw' : K'.HasWord (closeLong (shortCircuitWord v)) :=
    hK'.congr (iso [] v (one_mem _) (by rw [BraidGroup.ofWord_nil, map_one, one_mul, hv]))
  have key := eqvGen_of_isMoveEquivalent (hz.2 u hu L L' hr)
  rwa [hL, hL', ← BraidWord.Snake.type_eq_of_isKnotShortCircuitClosure (by simp [hune]) huv
      ((BraidGroup.isKnotShortCircuitClosure_iff (MonoidHom.mem_ker.2 huv)).2 ⟨_, rfl, hKw⟩),
    ← BraidWord.Snake.type_eq_of_isKnotShortCircuitClosure hvne hvp
      ((BraidGroup.isKnotShortCircuitClosure_iff (MonoidHom.mem_ker.2 hvp)).2 ⟨_, rfl, hKw'⟩)]
    at key

/-- A word with a box of the braid of `Mₙ`, and the word without it: a knot with one of them gives
a knot with the other, joined to it by moves `Mₙ`. -/
private theorem exists_hasWord_of_box {s : List (TangleEnd Unit)} {N d : ℕ}
    (hd : d + (n + 2) ≤ N) (hs : s.length = N) {X Y : Word} (hX : IsPath [] X s)
    (hY : IsPath s Y []) :
    (∀ K : Knot,
        K.HasWord (X ++ (braidSlices s (shiftWord d hd (BraidWord.brunnianWord n)) ++ Y)) →
      ∃ K' : Knot, K'.HasWord (X ++ Y) ∧ Relation.EqvGen (BrunnianMove n) K.type K'.type) ∧
    ∀ K : Knot, K.HasWord (X ++ Y) → ∃ K' : Knot,
      K'.HasWord (X ++ (braidSlices s (shiftWord d hd (BraidWord.brunnianWord n)) ++ Y)) ∧
        Relation.EqvGen (BrunnianMove n) K.type K'.type := by
  set c := shiftWord d hd (BraidWord.brunnianWord n)
  have hcp : ofWord c ∈ pureBraidGroup N := by
    simp only [c, ofWord_shiftWord]
    exact BraidGroup.shift_mem_pureBraidGroup _
      (MonoidHom.mem_ker.2 (BraidWord.toPerm_brunnianWord n))
  obtain ⟨es, X', ψ, hX', hψ, -, iso⟩ := exists_box_under_caps hs hX hY
  obtain ⟨c', hc'⟩ := BraidGroup.ofWord_surjective (ψ (ofWord c))
  have hg : GammaChange 1 (X ++ Y) (X ++ (braidSlices s c ++ Y)) :=
    ⟨es, X', c', hX',
      Subgroup.mem_map.2 ⟨⟨ψ (ofWord c), hψ _ hcp⟩, by simp, hc'.symm⟩,
      iso [] [] (one_mem _) (by simp), iso c c' hcp hc'⟩
  have mk : ∀ {v v' : Word} {K : Knot}, GammaChange 1 v v' → K.HasWord v →
      ∃ K' : Knot, K'.HasWord v' := fun h hK => by
    obtain ⟨k, w, w', -, hw', -, -, i⟩ := gammaChange_normalForm h hK
    obtain ⟨K', hK'⟩ := BraidGroup.exists_knot_shortCircuit hw'
    exact ⟨K', hK'.congr i.symm⟩
  refine ⟨fun K hK => ?_, fun K hK => ?_⟩
  · obtain ⟨K', hK'⟩ := mk hg.symm hK
    exact ⟨K', hK', eqvGen_brunnianMove_of_box hd hs hX hY hK hK'⟩
  · obtain ⟨K', hK'⟩ := mk hg hK
    exact ⟨K', hK', .symm _ _ (eqvGen_brunnianMove_of_box hd hs hX hY hK' hK)⟩

/-- Words joined by plain moves and boxes of the braid of `Mₙ` belong to knots joined by moves
`Mₙ`. -/
theorem exists_hasWord_eqvGen_brunnianMove {K : Knot} {v v' : Word} (hv : K.HasWord v)
    (h : BoxEquivalent n D E [] [] v v') :
    ∃ K' : Knot, K'.HasWord v' ∧ Relation.EqvGen (BrunnianMove n) K.type K'.type := by
  obtain ⟨p, p', e⟩ := h
  suffices key : ∀ {x y : SlicedTangle Unit (NoCoupon Unit) [] []},
      LocallyEquivalent (BoxMove n D E) x y →
        (∀ K : Knot, K.HasWord x.slices → ∃ K' : Knot, K'.HasWord y.slices ∧
          Relation.EqvGen (BrunnianMove n) K.type K'.type) ∧
        ∀ K : Knot, K.HasWord y.slices → ∃ K' : Knot, K'.HasWord x.slices ∧
          Relation.EqvGen (BrunnianMove n) K.type K'.type from (key e).1 K hv
  intro x y hxy
  induction hxy with
  | refl _ => exact ⟨fun K hK => ⟨K, hK, .refl _⟩, fun K hK => ⟨K, hK, .refl _⟩⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' =>
    refine ⟨fun K hK => ?_, fun K hK => ?_⟩
    · obtain ⟨K₁, h₁, e₁⟩ := ih.1 K hK
      obtain ⟨K₂, h₂, e₂⟩ := ih'.1 K₁ h₁
      exact ⟨K₂, h₂, .trans _ _ _ e₁ e₂⟩
    · obtain ⟨K₁, h₁, e₁⟩ := ih'.2 K hK
      obtain ⟨K₂, h₂, e₂⟩ := ih.2 K₁ h₁
      exact ⟨K₂, h₂, .trans _ _ _ e₁ e₂⟩
  | rel x y h =>
    obtain ⟨b, a, w, w', l, r, hm | ⟨s, hs, -, -, rfl, rfl⟩, hx, hy⟩ := h
    · have i : PlainIsotopic [] [] x.slices y.slices :=
        ⟨x.isPath, y.isPath, .rel _ _ ⟨b, a, w, w', l, r, hm, hx, hy⟩⟩
      exact ⟨fun K hK => ⟨K, hK.congr i, .refl _⟩, fun K hK => ⟨K, hK.congr i.symm, .refl _⟩⟩
    rw [List.map_nil, List.nil_append] at hy
    rcases eq_or_ne (braidSlices (Coupon := NoCoupon Unit) s (BraidWord.brunnianWord n)) [] with
      e | e
    · rw [e, List.map_nil, List.nil_append, ← hy] at hx
      exact ⟨fun K hK => ⟨K, hx ▸ hK, .refl _⟩, fun K hK => ⟨K, hx ▸ hK, .refl _⟩⟩
    obtain ⟨t, hb, hrest⟩ := isPath_append_iff.1 (hx ▸ x.isPath)
    obtain ⟨t', hbox, ha⟩ := isPath_append_iff.1 hrest
    have pB : IsPath s (braidSlices (Coupon := NoCoupon Unit) s (BraidWord.brunnianWord n)) s :=
      (isPath_braidSlices s _).trans_eq
        (braidEnds_of_pure hs (MonoidHom.mem_ker.2 (BraidWord.toPerm_brunnianWord n)))
    obtain ⟨z, zs, ez⟩ := List.exists_cons_of_ne_nil e
    have pw := pB.whisker l r
    obtain rfl : l ++ (s ++ r) = t := by
      rw [ez] at hbox pw
      exact pw.1.symm.trans hbox.1
    obtain rfl := pw.tgt_unique hbox
    have hd : l.length + (n + 2) ≤ (l ++ (s ++ r)).length := by simp [hs]
    rw [← braidSlices_shiftWord hs hd] at hx
    rw [hx, hy]
    exact exists_hasWord_of_box hd rfl hb ha

end SlicedTangle

/-- The moves `Mₙ` generate `n`-equivalence of knots once the deep commutators of pure braids are
removable. -/
theorem isNEquivalent_iff_eqvGen_brunnianMove_of_removable {n : ℕ}
    (hrem : ∀ (m : ℕ) (g : BraidGroup.pureBraidGroup m),
      g ∈ (⊤ : Subgroup (BraidGroup.pureBraidGroup m)).lowerCentralSeries n →
        (g : BraidGroup m) ∈ SlicedTangle.removableBraids n (Set.univ : Set (TangleEnd Unit)) m)
    (K K' : Knot) :
    IsNEquivalent n K K' ↔ Relation.EqvGen (BrunnianMove n) K.type K'.type := by
  refine ⟨fun h => ?_, isNEquivalent_of_eqvGen_brunnianMove⟩
  obtain ⟨v, v', hv, hv', as, X, w, hX, hw, i, i'⟩ :=
    GammaEquiv.iff_gammaChange.1 (GammaEquiv.of_isNEquivalent h)
  rw [BraidGroup.pureGamma, Subgroup.mem_map] at hw
  obtain ⟨g, hg, hgw⟩ := hw
  have box := ((hrem _ g hg).2 _ w (SlicedTangle.length_pairEnds as)
    (fun _ _ => trivial) hgw.symm).symm.append
    (.refl (SlicedTangle.isPath_pairCaps as))
  rw [List.nil_append] at box
  obtain ⟨L, hL, e⟩ := SlicedTangle.exists_hasWord_eqvGen_brunnianMove (hv.congr i)
    (box.appendLeft hX)
  rwa [Knot.type_eq_iff.2 (hv'.congr i' |>.isIsotopic hL
    ((hv'.congr i').plainIsotopic (hv'.congr i') K'.1.isIsotopic_refl))]

end Canon
