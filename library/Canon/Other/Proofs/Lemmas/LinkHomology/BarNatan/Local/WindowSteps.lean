import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.ApartMotion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Window
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.HeldValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Lawful
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SimpleColumns

/-!
# Values in a window, stretch by stretch

The values of two surfaces with a common window are shared outside its disc at the first time.
They stay shared over each stretch, as soon as they do so over one column of the disc and over one
simple elementary column apart from it. So they are equal at the last time where the relation
between the maps over the disc fixes these up to a renumbering, homotopy and sign.

## Main results

* `LinkCobordism.IsWindow.exists_isRimList`;
* `LinkCobordism.IsWindowPair.eq_of_forall_stretch`.
-/

noncomputable section

open Set Filter

namespace Canon.LinkCobordism

open CategoryTheory BarNatan

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b t : ℝ}

/-- A slice of a window meets the rim in numbered ends. -/
theorem IsWindow.exists_isRimList (h : T.IsWindow c r a b) (ht : t ∈ Icc a b) {L : Link}
    (hL : T.IsSliceAt t L) : ∃ (n : ℕ) (e : Fin n → PictureEnd), L.IsRimList c r e := by
  have hmem : ∀ i s, ((L.curve i s, t) : SpaceTime) ∈ T.carrier := fun i s =>
    hL.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)
  refine Link.exists_isRimList h.radius_pos (fun i s hs h0 => ?_) fun i j s u hs hsu =>
    congrArg Prod.fst (h.rim_injective _ (hmem i s) _ (hmem j u) ht hs rfl hsu)
  obtain ⟨w, -, hw⟩ := hL.2 i s
  have hd := ((L.smooth i).differentiable (by simp) s).hasDerivAt
  have hds : deriv (L.shadow i) s = (deriv (L.curve i) s 0, deriv (L.curve i) s 1) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s hd)).deriv
  rw [Link.radialSpeed, hds] at h0
  exact L.deriv_ne_zero i s (congrArg Prod.fst
    (h.rim_transverse _ (hmem i s) ht hs ((deriv (L.curve i) s, 0) : SpaceTime)
      (mem_tangentSpan_of_isPositiveFrame T hw).2 rfl h0))

variable {U V : DrawnDiagram} {L₀' L₁' : Link} {G G' : LinkCobordism L₀ L₁}

/-- **Two values in a window are equal** when their being shared outside the disc goes on over
stretches and the relation at the last time fixes the map over the disc. -/
theorem IsWindowPair.eq_of_forall_stretch (hp : IsWindowPair G G' c r a b) (hG : G.IsFine)
    (hG' : G'.IsFine) (hE : G.HasSmallValues) (hL : G.ColumnsAbsorb) (hE' : G'.HasSmallValues)
    (hL' : G'.ColumnsAbsorb) (hU : G.IsSliceAt a U.link) (hU' : G'.IsSliceAt a U.link)
    (hV : G.IsSliceAt b V.link) (hV' : G'.IsSliceAt b V.link) {n : ℕ} {e : Fin n → PictureEnd}
    (F : U.link.HoleFilling (.disc c r) e)
    (R : ℝ → (Fin n → PictureEnd) →
      ∀ (T T' : VirtualTangleDiagram n) (hT : T.IsPlanar) (hT' : T'.IsPlanar),
      (F.code.bracket ℤ F.isPlanar ⟶ T.bracket ℤ hT) →
        (F.code.bracket ℤ F.isPlanar ⟶ T'.bracket ℤ hT') → Prop)
    (hstart : R a e _ _ F.isPlanar F.isPlanar (𝟙 _) (𝟙 _))
    (hinner : ∀ s t, a ≤ s → t ≤ b → G.IsColumn c r s t → G'.IsColumn c r s t →
      ∀ {X X' Y Y' : DrawnDiagram}, G.IsSliceAt s X.link → G'.IsSliceAt s X'.link →
      ∀ {ψ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ}
          {ψ' : X'.undottedBracket ℤ ⟶ Y'.undottedBracket ℤ},
        G.HasValue s X t Y ψ → G'.HasValue s X' t Y' ψ' →
          ∀ {φ : U.undottedBracket ℤ ⟶ X.undottedBracket ℤ}
              {φ' : U.undottedBracket ℤ ⟶ X'.undottedBracket ℤ},
            (∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ R s φ φ') →
            ∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ R t (φ ≫ ψ) (φ' ≫ ψ'))
    (houter : ∀ s t x r' d, a ≤ s → t ≤ b → Disjoint (roundDisc x r') (roundDisc c r) →
      G.IsElementaryColumn x r' s t d → G'.IsElementaryColumn x r' s t d →
      G.IsSimpleColumn x r' s t → G'.IsSimpleColumn x r' s t →
      (∀ τ ∈ Icc s t, G.IsGenericOver τ (roundDisc c r) ∧ G'.IsGenericOver τ (roundDisc c r)) →
      ∀ {X X' : DrawnDiagram}, G.IsSliceAt s X.link → G'.IsSliceAt s X'.link →
        ∀ {φ : U.undottedBracket ℤ ⟶ X.undottedBracket ℤ}
            {φ' : U.undottedBracket ℤ ⟶ X'.undottedBracket ℤ},
          (∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ R s φ φ') →
          ∃ (Y Y' : DrawnDiagram) (ψ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ)
              (ψ' : X'.undottedBracket ℤ ⟶ Y'.undottedBracket ℤ),
            G.HasValue s X t Y ψ ∧ G'.HasValue s X' t Y' ψ' ∧
            ∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ R t (φ ≫ ψ) (φ' ≫ ψ'))
    (hend : ∀ {e' : Fin n → PictureEnd} (T T' : V.link.HoleFilling (.disc c r) e') (u u' σ : _),
      VirtualTangleDiagram.IsRenumberingMap σ → R b e' T.code T'.code T.isPlanar T'.isPlanar u u' →
        Nonempty (Homotopy (u ≫ σ) u') ∨ Nonempty (Homotopy (u ≫ σ) (-u')))
    {φ φ' : U.undottedBracket ℤ ⟶ V.undottedBracket ℤ} (hφ : G.HasValue a U b V φ)
    (hφ' : G'.HasValue a U b V φ') : φ = φ' := by
  obtain ⟨hw, hw'⟩ := hp.isWindow
  have hI : Icc a b ⊆ Icc 0 1 := hw.subset
  have hdisc : ∀ᶠ ρ in atTop, (∀ p ∈ G.carrier, shadowPoint p ∈ openRoundDisc (0, 0) ρ) ∧
      (∀ p ∈ G'.carrier, shadowPoint p ∈ openRoundDisc (0, 0) ρ) ∧
      roundDisc c r ⊆ openRoundDisc (0, 0) ρ :=
    ((eventually_forall_mem_openRoundDisc G c r).and
      (eventually_forall_mem_openRoundDisc G' c r)).mono fun _ h => ⟨h.1.1, h.2.1, h.1.2⟩
  have hshadow : ∀ {ρ : ℝ} {H : LinkCobordism L₀ L₁} {τ : ℝ} {L : Link},
      (∀ p ∈ H.carrier, shadowPoint p ∈ openRoundDisc (0, 0) ρ) → H.IsSliceAt τ L →
      ∀ i u, L.shadow i u ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ := fun {_ _ τ L} h hs i u =>
    h (L.curve i u, τ) (hs.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩))
  obtain ⟨s, t, ⟨hs₁, hs₁'⟩, ⟨ht₁, ht₁'⟩, hstretches⟩ := hp.exists_stretches
  -- stretches so small that their columns are simple
  obtain ⟨δ₁, hδ₁, hsimple⟩ := hG.exists_small_simple
  obtain ⟨δ₂, hδ₂, hsimple'⟩ := hG'.exists_small_simple
  have hchain := hstretches (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  -- the values are shared at the first time
  have hbase : ∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ R a (𝟙 (U.undottedBracket ℤ))
      (𝟙 (U.undottedBracket ℤ)) := by
    filter_upwards [hdisc, eventually_gt_atTop 0] with ρ hρ hρ0
    obtain ⟨P, hP, rfl, hplace⟩ := OuterPicture.exists_fits (hU.isGeneric hp.generic_start.1)
      (hshadow hρ.1 hU) hρ0 hw.radius_pos hρ.2.2 F.isTangleIn.1.isRimList
    obtain ⟨S, rfl⟩ := OuterPicture.exists_section hP (hshadow hρ.1 hU) F
    exact ⟨P, S, S, hplace, OuterPicture.isSharedAlong_id S hstart⟩
  -- the statement that goes along the stretches
  let Shared : ℝ → Prop := fun τ => a ≤ τ ∧ τ ≤ b ∧ ∃ (X X' : DrawnDiagram)
    (φ : U.undottedBracket ℤ ⟶ X.undottedBracket ℤ)
        (φ' : U.undottedBracket ℤ ⟶ X'.undottedBracket ℤ),
    G.HasValue a U τ X φ ∧ G'.HasValue a U τ X' φ' ∧
      ∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ R τ φ φ'
  have hcolumn : ∀ {s t}, Shared s → G.IsColumn c r s t → G'.IsColumn c r s t → t ≤ b →
      ∀ {Y Y' : DrawnDiagram}, G.IsSliceAt t Y.link → G'.IsSliceAt t Y'.link →
        ∃ (φ : U.undottedBracket ℤ ⟶ Y.undottedBracket ℤ)
            (φ' : U.undottedBracket ℤ ⟶ Y'.undottedBracket ℤ),
          G.HasValue a U t Y φ ∧ G'.HasValue a U t Y' φ' ∧
            ∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ R t φ φ' :=
    fun {s t} ⟨has, _, X, X', φ, φ', hv, hv', hsh⟩ hc hc' htb {Y Y'} hY hY' => by
      obtain ⟨ψ, hψ⟩ := hE 1 0 one_pos s t X Y hc.lt.le (fun _ => hc.subset) hv.isSliceAt_right hY
      obtain ⟨ψ', hψ'⟩ :=
        hE' 1 0 one_pos s t X' Y' hc'.lt.le (fun _ => hc'.subset) hv'.isSliceAt_right hY'
      have hψ₁ : G.HasValue s X t Y ψ := hψ.mono fun _ _ _ _ _ => trivial
      have hψ₁' : G'.HasValue s X' t Y' ψ' := hψ'.mono fun _ _ _ _ _ => trivial
      exact ⟨φ ≫ ψ, φ' ≫ ψ', hv.trans hψ₁, hv'.trans hψ₁', hinner s t has htb hc hc'
        hv.isSliceAt_right hv'.isSliceAt_right hψ₁ hψ₁' hsh⟩
  have hcolumn_shared : ∀ {u v}, Shared u → G.IsColumn c r u v → G'.IsColumn c r u v → v ≤ b →
      Shared v := fun {u v} h hc hc' hvb => by
    have hav : a ≤ v := h.1.trans hc.lt.le
    obtain ⟨Y, hY⟩ := exists_drawnDiagram (T := G) (hI ⟨hav, hvb⟩) hc.generic_end
    obtain ⟨Y', hY'⟩ := exists_drawnDiagram (T := G') (hI ⟨hav, hvb⟩) hc'.generic_end
    obtain ⟨φ, φ', hφ, hφ', hnext⟩ := hcolumn h hc hc' hvb hY hY'
    exact ⟨hav, hvb, Y, Y', φ, φ', hφ, hφ', hnext⟩
  have hmid : Shared t := by
    have hst : s ≤ t := by
      suffices ∀ τ, Relation.ReflTransGen
          (fun u v => s ≤ u ∧ u < v ∧ v ≤ t ∧ IsWindowStretch (min δ₁ δ₂) G G' c r u v) s τ →
            s ≤ τ from
        this t hchain
      intro τ hτ
      induction hτ with
      | refl => exact le_rfl
      | tail _ h ih => exact ih.trans h.2.1.le
    have htb : t ≤ b := ht₁.lt.le
    have has : Shared s :=
      hcolumn_shared ⟨le_rfl, hw.lt.le, U, U, 𝟙 _, 𝟙 _, .refl hU, .refl hU', hbase⟩ hs₁ hs₁'
        (hst.trans htb)
    suffices ∀ τ, Relation.ReflTransGen
        (fun u v => s ≤ u ∧ u < v ∧ v ≤ t ∧ IsWindowStretch (min δ₁ δ₂) G G' c r u v) s τ →
          Shared τ from
      this t hchain
    intro τ hτ
    induction hτ with
    | refl => exact has
    | @tail u v _ huv ih =>
      obtain ⟨-, hlt, hvt, hkind⟩ := huv
      rcases hkind with ⟨hc, hc'⟩ | ⟨x, r', d, hdisj, hc, hc', ⟨hsmall, hsmall'⟩, hgen⟩
      · exact hcolumn_shared ih hc hc' (hvt.trans htb)
      · obtain ⟨hau, -, X, X', φ, φ', hv, hv', hsh⟩ := ih
        obtain ⟨Y, Y', ψ, ψ', hψ, hψ', hnext⟩ := houter u v x r' d hau (hvt.trans htb) hdisj hc
          hc' (hsimple (hsmall.mono (min_le_left _ _) le_rfl))
          (hsimple' (hsmall'.mono (min_le_right _ _) le_rfl)) hgen hv.isSliceAt_right
          hv'.isSliceAt_right hsh
        exact ⟨hau.trans hlt.le, hvt.trans htb, Y, Y', _, _, hv.trans hψ, hv'.trans hψ', hnext⟩
  -- the last column ends at the common drawing
  obtain ⟨χ, χ', hχ, hχ', hnext⟩ := hcolumn hmid ht₁ ht₁' le_rfl hV hV'
  obtain ⟨ρ, P, S, S', hplace, hshared⟩ := hnext.exists
  rw [hφ.unique isLawful_formalKhTheory hE hL hχ,
    hφ'.unique isLawful_formalKhTheory hE' hL' hχ']
  exact hshared.eq hplace (hend S.filling S'.filling)

end Canon.LinkCobordism

end
