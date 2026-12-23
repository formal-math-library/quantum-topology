import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Window

/-!
# Values in a window, carried over its stretches

Two surfaces with a common window have their values from the first time on in a given relation
there. If the relation goes on over columns of the disc and over small elementary columns apart
from it,
it holds between the values up to the last time, so these are equal where it forces that.

## Main results

* `LinkCobordism.ColumnTheory.eq_of_stretches`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnTheory

open CategoryTheory

variable {C : Type*} [Category C] {Θ : ColumnTheory C} {L₀ L₁ : Link}
  {G G' : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {U V : DrawnDiagram}

/-- **Two values in a window are equal** when a relation between values of the two surfaces from
the first time holds there, goes on over the stretches and at the last time forces equality. -/
theorem eq_of_stretches (hΘ : Θ.IsLawful) (hp : IsWindowPair G G' c r a b)
    (hE : Θ.HasSmallValues G) (hL : Θ.ColumnsAbsorb G) (hE' : Θ.HasSmallValues G')
    (hL' : Θ.ColumnsAbsorb G') (hU : G.IsSliceAt a U.link) (hU' : G'.IsSliceAt a U.link)
    (hV : G.IsSliceAt b V.link) (hV' : G'.IsSliceAt b V.link)
    (Shared : ℝ → ∀ X X' : DrawnDiagram, (Θ.obj U ⟶ Θ.obj X) → (Θ.obj U ⟶ Θ.obj X') → Prop)
    (hstart : Shared a U U (𝟙 _) (𝟙 _))
    (hinner : ∀ s t, a ≤ s → t ≤ b → G.IsColumn c r s t → G'.IsColumn c r s t →
      ∀ {X X' Y Y' : DrawnDiagram}, G.IsSliceAt s X.link → G'.IsSliceAt s X'.link →
      ∀ {ψ : Θ.obj X ⟶ Θ.obj Y} {ψ' : Θ.obj X' ⟶ Θ.obj Y'},
        Θ.HasValue G s X t Y ψ → Θ.HasValue G' s X' t Y' ψ' →
          ∀ {φ : Θ.obj U ⟶ Θ.obj X} {φ' : Θ.obj U ⟶ Θ.obj X'}, Shared s X X' φ φ' →
            Shared t Y Y' (φ ≫ ψ) (φ' ≫ ψ'))
    {δ : ℝ} (hδ : 0 < δ)
    (houter : ∀ s t x r' d, a ≤ s → t ≤ b → Disjoint (roundDisc x r') (roundDisc c r) →
      G.IsElementaryColumn x r' s t d → G'.IsElementaryColumn x r' s t d →
      G.IsSmallColumn δ 0 x r' s t → G'.IsSmallColumn δ 0 x r' s t →
      (∀ τ ∈ Icc s t, G.IsGenericOver τ (roundDisc c r) ∧ G'.IsGenericOver τ (roundDisc c r)) →
      ∀ {X X' : DrawnDiagram}, G.IsSliceAt s X.link → G'.IsSliceAt s X'.link →
        ∀ {φ : Θ.obj U ⟶ Θ.obj X} {φ' : Θ.obj U ⟶ Θ.obj X'}, Shared s X X' φ φ' →
          ∃ (Y Y' : DrawnDiagram) (ψ : Θ.obj X ⟶ Θ.obj Y) (ψ' : Θ.obj X' ⟶ Θ.obj Y'),
            Θ.HasValue G s X t Y ψ ∧ Θ.HasValue G' s X' t Y' ψ' ∧
              Shared t Y Y' (φ ≫ ψ) (φ' ≫ ψ'))
    (hend : ∀ {φ φ' : Θ.obj U ⟶ Θ.obj V}, Shared b V V φ φ' → φ = φ')
    {φ φ' : Θ.obj U ⟶ Θ.obj V} (hφ : Θ.HasValue G a U b V φ)
    (hφ' : Θ.HasValue G' a U b V φ') : φ = φ' := by
  obtain ⟨hw, -⟩ := hp.isWindow
  have hI : Icc a b ⊆ Icc 0 1 := hw.subset
  obtain ⟨s, t, ⟨hs₁, hs₁'⟩, ⟨ht₁, ht₁'⟩, hstretches⟩ := hp.exists_stretches
  have hchain := hstretches δ hδ
  let Reached : ℝ → Prop := fun τ => a ≤ τ ∧ τ ≤ b ∧ ∃ (X X' : DrawnDiagram)
    (φ : Θ.obj U ⟶ Θ.obj X) (φ' : Θ.obj U ⟶ Θ.obj X'),
    Θ.HasValue G a U τ X φ ∧ Θ.HasValue G' a U τ X' φ' ∧ Shared τ X X' φ φ'
  have hcolumn : ∀ {s t}, Reached s → G.IsColumn c r s t → G'.IsColumn c r s t → t ≤ b →
      ∀ {Y Y' : DrawnDiagram}, G.IsSliceAt t Y.link → G'.IsSliceAt t Y'.link →
        ∃ (φ : Θ.obj U ⟶ Θ.obj Y) (φ' : Θ.obj U ⟶ Θ.obj Y'),
          Θ.HasValue G a U t Y φ ∧ Θ.HasValue G' a U t Y' φ' ∧ Shared t Y Y' φ φ' :=
    fun {s t} ⟨has, _, X, X', φ, φ', hv, hv', hsh⟩ hc hc' htb {Y Y'} hY hY' => by
      obtain ⟨ψ, hψ⟩ := hE 1 0 one_pos s t X Y hc.lt.le (fun _ => hc.subset) hv.isSliceAt_right hY
      obtain ⟨ψ', hψ'⟩ :=
        hE' 1 0 one_pos s t X' Y' hc'.lt.le (fun _ => hc'.subset) hv'.isSliceAt_right hY'
      have hψ₁ : Θ.HasValue G s X t Y ψ := hψ.mono fun _ _ _ _ _ => trivial
      have hψ₁' : Θ.HasValue G' s X' t Y' ψ' := hψ'.mono fun _ _ _ _ _ => trivial
      exact ⟨φ ≫ ψ, φ' ≫ ψ', hv.trans hψ₁, hv'.trans hψ₁', hinner s t has htb hc hc'
        hv.isSliceAt_right hv'.isSliceAt_right hψ₁ hψ₁' hsh⟩
  have hcolumn' : ∀ {u v}, Reached u → G.IsColumn c r u v → G'.IsColumn c r u v → v ≤ b →
      Reached v := fun {u v} h hc hc' hvb => by
    have hav : a ≤ v := h.1.trans hc.lt.le
    obtain ⟨Y, hY⟩ := exists_drawnDiagram (T := G) (hI ⟨hav, hvb⟩) hc.generic_end
    obtain ⟨Y', hY'⟩ := exists_drawnDiagram (T := G') (hI ⟨hav, hvb⟩) hc'.generic_end
    obtain ⟨φ, φ', hφ, hφ', hnext⟩ := hcolumn h hc hc' hvb hY hY'
    exact ⟨hav, hvb, Y, Y', φ, φ', hφ, hφ', hnext⟩
  have hmid : Reached t := by
    have hmono : ∀ τ, Relation.ReflTransGen
        (fun u v => s ≤ u ∧ u < v ∧ v ≤ t ∧ IsWindowStretch δ G G' c r u v) s τ → s ≤ τ := by
      intro τ hτ
      induction hτ with
      | refl => exact le_rfl
      | tail _ h ih => exact ih.trans h.2.1.le
    have htb : t ≤ b := ht₁.lt.le
    have has : Reached s :=
      hcolumn' ⟨le_rfl, hw.lt.le, U, U, 𝟙 _, 𝟙 _, .refl hU, .refl hU', hstart⟩ hs₁ hs₁'
        ((hmono t hchain).trans htb)
    suffices ∀ τ, Relation.ReflTransGen
        (fun u v => s ≤ u ∧ u < v ∧ v ≤ t ∧ IsWindowStretch δ G G' c r u v) s τ → Reached τ from
      this t hchain
    intro τ hτ
    induction hτ with
    | refl => exact has
    | @tail u v _ huv ih =>
      obtain ⟨-, hlt, hvt, hkind⟩ := huv
      rcases hkind with ⟨hc, hc'⟩ | ⟨x, r', d, hdisj, hc, hc', ⟨hsmall, hsmall'⟩, hgen⟩
      · exact hcolumn' ih hc hc' (hvt.trans htb)
      · obtain ⟨hau, -, X, X', φ, φ', hv, hv', hsh⟩ := ih
        obtain ⟨Y, Y', ψ, ψ', hψ, hψ', hnext⟩ := houter u v x r' d hau (hvt.trans htb) hdisj hc
          hc' hsmall hsmall' hgen hv.isSliceAt_right hv'.isSliceAt_right hsh
        exact ⟨hau.trans hlt.le, hvt.trans htb, Y, Y', _, _, hv.trans hψ, hv'.trans hψ', hnext⟩
  obtain ⟨χ, χ', hχ, hχ', hnext⟩ := hcolumn hmid ht₁ ht₁' le_rfl hV hV'
  rw [hφ.unique hΘ hE hL hχ, hφ'.unique hΘ hE' hL' hχ']
  exact hend hnext

end Canon.LinkCobordism.ColumnTheory

end
