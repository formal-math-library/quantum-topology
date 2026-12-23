import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.ApartMotion
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.HeldValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PairStretch

/-!
# Shared values go over columns of the disc

Values shared outside a disc stay shared over the time of a column of the disc for two surfaces
that agree outside it: the common outer picture is carried, and maps over the disc compose.

## Main results

* `LinkCobordism.AgreeOff.eventually_isSharedValue`.
-/

noncomputable section

open Set Filter

namespace Canon.LinkCobordism

open CategoryTheory BarNatan

variable {L₀ L₁ K₀ K₁ : Link} {G : LinkCobordism L₀ L₁} {G' : LinkCobordism K₀ K₁}
  {c : ℝ × ℝ} {r s t : ℝ} {n : ℕ} {W : VirtualTangleDiagram n} {hW : W.IsPlanar}
  {A : KobUpToSign ℤ} {X X' Y Y' : DrawnDiagram}

/-- **Shared values stay shared over a column of the disc.** Two surfaces agree outside it, their
values over the time of the column are maps of all pairs of cuts given by maps over the disc with
properties `Q` and `Q'`, and these take the relation `R` at the first time to that at the last
time, the numbering of the rim following the surface. -/
theorem AgreeOff.eventually_isSharedValue (hag : AgreeOff G G' c r (Icc s t))
    (hcol : G.IsColumn c r s t) (hcol' : G'.IsColumn c r s t)
    (hX : G.IsSliceAt s X.link) (hY : G.IsSliceAt t Y.link)
    (hX' : G'.IsSliceAt s X'.link) (hY' : G'.IsSliceAt t Y'.link)
    {R : ℝ → (Fin n → PictureEnd) →
      ∀ (U U' : VirtualTangleDiagram n) (hU : U.IsPlanar) (hU' : U'.IsPlanar),
      (W.bracket ℤ hW ⟶ U.bracket ℤ hU) → (W.bracket ℤ hW ⟶ U'.bracket ℤ hU') → Prop}
    (Q Q' : ∀ {m : ℕ} {U V : VirtualTangleDiagram m} {hU : U.IsPlanar} {hV : V.IsPlanar},
      (U.bracket ℤ hU ⟶ V.bracket ℤ hV) → Prop)
    (hR : ∀ {e e' : Fin n → PictureEnd} {U U' V V' : VirtualTangleDiagram n} {hU : U.IsPlanar}
      {hU' : U'.IsPlanar} {hV : V.IsPlanar} {hV' : V'.IsPlanar},
      G.IsRimMotion c r s t e e' → ∀ (u : W.bracket ℤ hW ⟶ U.bracket ℤ hU)
      (u' : W.bracket ℤ hW ⟶ U'.bracket ℤ hU') (f : U.bracket ℤ hU ⟶ V.bracket ℤ hV)
      (f' : U'.bracket ℤ hU' ⟶ V'.bracket ℤ hV'),
        R s e U U' hU hU' u u' → Q f → Q' f' → R t e' V V' hV hV' (u ≫ f) (u' ≫ f'))
    {ψ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ}
    {ψ' : X'.undottedBracket ℤ ⟶ Y'.undottedBracket ℤ}
    (hψ : ∀ K : G.ColumnCut c r s t X.drawing Y.drawing,
      ∃ f : K.discBracket ⟶ K.discBracket', Q f ∧ ψ = K.map f)
    (hψ' : ∀ K : G'.ColumnCut c r s t X'.drawing Y'.drawing,
      ∃ f : K.discBracket ⟶ K.discBracket', Q' f ∧ ψ' = K.map f)
    {φ : A ⟶ X.undottedBracket ℤ} {φ' : A ⟶ X'.undottedBracket ℤ}
    (h : ∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ R s φ φ') :
    ∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ R t (φ ≫ ψ) (φ' ≫ ψ') := by
  filter_upwards [h, eventually_forall_mem_openRoundDisc G c r,
    eventually_forall_mem_openRoundDisc G' c r] with ρ ⟨P, S, S', hcr, hsh⟩ hρ hρ'
  obtain ⟨P₂, hcr₂, hfit, hfit', hrim, hall⟩ :=
    S.exists_carried_pair S' hcr hag hcol hcol' hX hY hX' hY'
    (fun p hp _ => hρ.1 p hp) (fun p hp _ => hρ'.1 p hp) Q Q' hψ hψ'
  have hrad : ∀ c' r', PictureHole.disc c r = .disc c' r' → 0 < r' := fun _ _ he => by
    simp only [PictureHole.disc.injEq] at he
    exact he.2 ▸ hcol.radius_pos
  obtain ⟨F⟩ := Link.HoleFilling.nonempty (hY.isGeneric hcol.generic_end) hrad hfit.isRimList
  obtain ⟨F'⟩ := Link.HoleFilling.nonempty (hY'.isGeneric hcol'.generic_end) hrad hfit'.isRimList
  obtain ⟨S₂, -⟩ := OuterPicture.exists_section hfit
    (fun i u => hρ.1 (Y.link.curve i u, t) (hY.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩))) F
  obtain ⟨S₂', -⟩ := OuterPicture.exists_section hfit'
    (fun i u => hρ'.1 (Y'.link.curve i u, t) (hY'.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩))) F'
  obtain ⟨θ, u, u', hu, rfl, rfl⟩ := hsh
  obtain ⟨f, f', hf, hf', hμ⟩ := hall S₂ S₂'
  obtain ⟨μ, hμ₁, hμ₂⟩ := hμ hW
  exact ⟨P₂, S₂, S₂', hcr₂, θ ≫ μ, u ≫ f, u' ≫ f', hR hrim u u' f f' hu hf hf',
    by rw [Category.assoc, hμ₁, ← Category.assoc], by rw [Category.assoc, hμ₂, ← Category.assoc]⟩

end Canon.LinkCobordism

end
