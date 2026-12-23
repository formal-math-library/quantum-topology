import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerShared
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.HeldValue

/-!
# Normalised values shared outside a disc

Normalised values of two surfaces are shared outside a disc when they are held along two sections
of one outer picture through one map into one diagram, with one weight, the maps over the disc in
a given relation. This holds of the identity, goes on over columns on the disc and, at a common
drawing where the relation fixes the maps over the disc, gives equal values.

## Main definitions

* `LinkCobordism.IsHeldShared`.

## Main results

* `LinkCobordism.exists_isHeldValue_id`, `LinkCobordism.IsHeldShared.eq`;
* `LinkCobordism.AgreeOff.eventually_isHeldShared`.
-/

noncomputable section

open Set Filter

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram

attribute [local instance] Mat_.linear

variable {κ : ∀ X : DrawnDiagram, PointColouring X.diagram}
  {B : ∀ X : DrawnDiagram, (ofLinkDiagram X.diagram).Layer 0}

/-- Held values along two sections of one outer picture with crossings for holes, through one map
and one weight, the maps over the disc in the relation `R`. -/
def IsHeldShared (hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X)) (side side' : Bool)
    (c : ℝ × ℝ) (r ρ : ℝ) {n : ℕ} {W : VirtualTangleDiagram n} {hW : W.IsPlanar}
    (R : ℝ → (Fin n → PictureEnd) →
      ∀ (A A' : VirtualTangleDiagram n) (hA : A.IsPlanar) (hA' : A'.IsPlanar),
        (W.bracket ℤ hW ⟶ A.bracket ℤ hA) → (W.bracket ℤ hW ⟶ A'.bracket ℤ hA') → Prop)
    (τ : ℝ) {U X X' : DrawnDiagram}
    (ψ : (normalisedTheory (colouringCycles hκ)).obj U ⟶
      (normalisedTheory (colouringCycles hκ)).obj X)
    (ψ' : (normalisedTheory (colouringCycles hκ)).obj U ⟶
      (normalisedTheory (colouringCycles hκ)).obj X') : Prop :=
  ∃ (P : OuterPicture n) (S : P.Section c r ρ X) (S' : P.Section c r ρ X') (D : LinkDiagram)
    (hD : (ofLinkDiagram D).IsPlanar) (cD : Cut P.code (P.pieces W) (ofLinkDiagram D))
    (θ : (normalisedTheory (colouringCycles hκ)).obj U ⟶ gaussianBracket (ofLinkDiagram D) hD)
    (w : CanonicalWeight D)
    (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar)
    (u' : W.bracket ℤ hW ⟶ S'.filling.code.bracket ℤ S'.filling.isPlanar),
      (∀ i, ∃ Q, P.place i = .crossing Q) ∧ (∀ o, W.isInward o = !(P.rim o).2) ∧
      R τ P.rim _ _ S.filling.isPlanar S'.filling.isPlanar u u' ∧
      IsHeldValue hκ side S cD hD θ w u ψ ∧ IsHeldValue hκ side' S' cD hD θ w u' ψ'

variable {hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X)} {side side' : Bool} {c : ℝ × ℝ}
  {r ρ : ℝ}

/-- The identity of a drawn diagram is held along a section with its own code in the disc. -/
theorem exists_isHeldValue_id {n : ℕ} {P : OuterPicture n} {X : DrawnDiagram}
    (S : P.Section c r ρ X) : ∃ (cD : Cut P.code (P.pieces S.filling.code)
        (ofLinkDiagram X.diagram))
      (w : CanonicalWeight X.diagram), ∀ side,
        IsHeldValue hκ side S cD X.drawing.isPlanar_ofLinkDiagram (𝟙 _) w
          (hW := S.filling.isPlanar) (𝟙 _) (𝟙 _) := by
  have key : ∀ (T : ∀ i, VirtualTangleDiagram (Fin.cons (α := fun _ => ℕ) n P.size i))
      (hT : ∀ i, (T i).IsPlanar), T = S.tangle →
      ∀ e : ∀ i, (T i).bracket ℤ (hT i) ⟶ (S.tangle i).bracket ℤ (S.isPlanar_tangle i),
        (∀ i, HEq (e i) (𝟙 ((S.tangle i).bracket ℤ (S.isPlanar_tangle i)))) →
        ∃ cD : Cut P.code T (ofLinkDiagram X.diagram),
          cD.map S.cut.cut X.drawing.isPlanar_ofLinkDiagram X.drawing.isPlanar_ofLinkDiagram e =
            𝟙 _ := by
    rintro _ hT rfl e he
    exact ⟨S.cut.cut, (congrArg _ (funext fun i => eq_of_heq (he i))).trans (S.cut.cut.map_id _)⟩
  obtain ⟨cD, hid⟩ := key _ (P.isPlanar_pieces S.filling.isPlanar)
    (funext (Fin.cases rfl fun _ => rfl)) (S.entries S.filling.isPlanar (𝟙 _))
    (Fin.cases (heq_of_eq (S.entries_zero _ _)) fun i => heq_of_eq (S.entries_succ _ _ i))
  change S.heldMap cD X.drawing.isPlanar_ofLinkDiagram (𝟙 _) = _ at hid
  refine ⟨cD, pointWeight (B X) (κ X), fun side => ⟨fun C z hz => ?_, ?_,
    fun _ C l hl hw => ?_, ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ := eq_of_pointWeight_ne_zero hz
    refine S.agreesOutside_of_heldMap_ne_zero cD (hW := S.filling.isPlanar)
      X.drawing.isPlanar_ofLinkDiagram (u := 𝟙 _)
      (hκ X).toIsColoured (hκ X).toIsColoured ?_
    rw [hid, ← (hκ X).colourPairing_eq (hκ X), colourPairing_id]
    exact one_ne_zero
  · rw [hid, weightedValue_pointWeight (hκ X), ← (hκ X).colourPairing_eq (hκ X), colourPairing_id]
    exact one_ne_zero
  · rw [hid, weightedValue_pointWeight (hκ X)] at hw
    by_contra hne
    exact hw (colourEntry_id_eq_zero (hκ X).toIsColoured hl.toIsColoured (Ne.symm hne))
  · have hcl : gaussianClass (𝟙 (drawnBracket X)) =
        𝟙 ((normalisedTheory (colouringCycles hκ)).obj X) := by
      rw [gaussianClass, changeRingHom_id]
      exact (HomotopyCategory.quotient _ _).map_id _
    rw [hid, weightedValue_pointWeight (hκ X), ← (hκ X).colourPairing_eq (hκ X), colourPairing_id,
      Ring.inverse_one, one_smul]
    exact ((Category.id_comp _).trans hcl).symm

variable {n : ℕ} {W : VirtualTangleDiagram n} {hW : W.IsPlanar}
  {R : ℝ → (Fin n → PictureEnd) →
    ∀ (A A' : VirtualTangleDiagram n) (hA : A.IsPlanar) (hA' : A'.IsPlanar),
      (W.bracket ℤ hW ⟶ A.bracket ℤ hA) → (W.bracket ℤ hW ⟶ A'.bracket ℤ hA') → Prop}
  {τ : ℝ}

/-- **At one drawing shared values are equal**, where the relation fixes the maps over the disc up
to a renumbering, homotopy and sign. -/
theorem IsHeldShared.eq {U X : DrawnDiagram}
    {ψ ψ' : (normalisedTheory (colouringCycles hκ)).obj U ⟶
      (normalisedTheory (colouringCycles hκ)).obj X}
    (h : IsHeldShared hκ side side' c r ρ R τ ψ ψ')
    (hfix : ∀ {e : Fin n → PictureEnd} (T T' : X.link.HoleFilling (.disc c r) e)
      (u : W.bracket ℤ hW ⟶ T.code.bracket ℤ T.isPlanar)
      (u' : W.bracket ℤ hW ⟶ T'.code.bracket ℤ T'.isPlanar) (σ),
      VirtualTangleDiagram.IsRenumberingMap σ → R τ e _ _ T.isPlanar T'.isPlanar u u' →
        Nonempty (Homotopy (u ≫ σ) u') ∨ Nonempty (Homotopy (u ≫ σ) (-u'))) :
    ψ = ψ' := by
  obtain ⟨P, S, S', D, hD, cD, θ, w, u, u', hcr, -, hu, hv, hv'⟩ := h
  obtain ⟨σ, hσ, hheld⟩ := S.exists_held_renumbering (hW := hW) S' hcr
  have hh := homotopic_of_toKobUpToSign_map_eq
    ((S.toKobUpToSign_map_heldMap cD hD u).trans <|
      (congrArg (_ ≫ ·) ((hheld u).trans (S'.held_congr
        (hfix S.filling S'.filling u u' σ hσ hu)))).trans
      (S'.toKobUpToSign_map_heldMap cD hD u').symm)
  rw [hv.eq, hv'.eq, ← Linear.comp_smul, ← Linear.comp_smul,
    (inverse_smul_gaussianClass_congr (hκ X) hh).1]

variable {L₀ L₁ K₀ K₁ : Link} {G : LinkCobordism L₀ L₁} {G' : LinkCobordism K₀ K₁} {s t : ℝ}
  {U X X' Y Y' : DrawnDiagram}

/-- **Shared values stay shared over a column on the disc** of two surfaces that agree outside it,
where the values over its time force the colourings on the side of all columns and come from maps
over the disc with properties that take the relation from the first time to the last. -/
theorem AgreeOff.eventually_isHeldShared (hag : AgreeOff G G' c r (Icc s t))
    (hcol : G.IsColumn c r s t) (hcol' : G'.IsColumn c r s t)
    (hX : G.IsSliceAt s X.link) (hY : G.IsSliceAt t Y.link)
    (hX' : G'.IsSliceAt s X'.link) (hY' : G'.IsSliceAt t Y'.link)
    (Q Q' : ∀ {m : ℕ} {A A' : VirtualTangleDiagram m} {hA : A.IsPlanar} {hA' : A'.IsPlanar},
      (A.bracket ℤ hA ⟶ A'.bracket ℤ hA') → Prop)
    (hR : ∀ {e e' : Fin n → PictureEnd} {A A' A₂ A₂' : VirtualTangleDiagram n} {hA : A.IsPlanar}
      {hA' : A'.IsPlanar} {hA₂ : A₂.IsPlanar} {hA₂' : A₂'.IsPlanar},
      G.IsRimMotion c r s t e e' → ∀ (u : W.bracket ℤ hW ⟶ A.bracket ℤ hA)
      (u' : W.bracket ℤ hW ⟶ A'.bracket ℤ hA') (g : A.bracket ℤ hA ⟶ A₂.bracket ℤ hA₂)
      (g' : A'.bracket ℤ hA' ⟶ A₂'.bracket ℤ hA₂'),
        R s e A A' hA hA' u u' → Q g → Q' g' → R t e' A₂ A₂' hA₂ hA₂' (u ≫ g) (u' ≫ g'))
    {f : drawnBracket X ⟶ drawnBracket Y} {f' : drawnBracket X' ⟶ drawnBracket Y'}
    (hf : ∀ K : G.ColumnCut c r s t X.drawing Y.drawing,
      ∃ g : K.discBracket ⟶ K.discBracket', Q g ∧ (toKobUpToSign ℤ).map f = K.map g)
    (hf' : ∀ K : G'.ColumnCut c r s t X'.drawing Y'.drawing,
      ∃ g : K.discBracket ⟶ K.discBracket', Q' g ∧ (toKobUpToSign ℤ).map f' = K.map g)
    (hforced : (side = true → IsSourceForced (κ X) (κ Y) f) ∧
      (side = false → IsTargetForced (κ X) (κ Y) f) ∧
      colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) f ≠ 0)
    (hforced' : (side' = true → IsSourceForced (κ X') (κ Y') f') ∧
      (side' = false → IsTargetForced (κ X') (κ Y') f') ∧
      colourPairing (colouringCycles hκ X') (colouringCycles hκ Y') f' ≠ 0)
    {ψ : (normalisedTheory (colouringCycles hκ)).obj U ⟶
      (normalisedTheory (colouringCycles hκ)).obj X}
    {ψ' : (normalisedTheory (colouringCycles hκ)).obj U ⟶
      (normalisedTheory (colouringCycles hκ)).obj X'}
    (h : ∀ᶠ ρ in atTop, IsHeldShared hκ side side' c r ρ R s ψ ψ') :
    ∀ᶠ ρ in atTop, IsHeldShared hκ side side' c r ρ R t
      (ψ ≫ normalised (colouringCycles hκ X) (colouringCycles hκ Y) f)
      (ψ' ≫ normalised (colouringCycles hκ X') (colouringCycles hκ Y') f') := by
  filter_upwards [h, eventually_forall_mem_openRoundDisc G c r,
    eventually_forall_mem_openRoundDisc G' c r]
    with ρ ⟨P, S, S', D, hD, cD, θ, w, u, u', hcr, hflag, hu, hv, hv'⟩ hρ hρ'
  obtain ⟨M, hfit, hfit', hrim, hall⟩ :=
    S.exists_moved_pair S' hcr hag hcol hcol' hX hY hX' hY'
      (fun p hp _ => hρ.1 p hp) (fun p hp _ => hρ'.1 p hp) Q Q' hf hf'
  have hrad : ∀ c' r', PictureHole.disc c r = .disc c' r' → 0 < r' := fun _ _ he =>
    (PictureHole.disc.inj he).2 ▸ hcol.radius_pos
  obtain ⟨F⟩ := Link.HoleFilling.nonempty (hY.isGeneric hcol.generic_end) hrad hfit.isRimList
  obtain ⟨F'⟩ := Link.HoleFilling.nonempty (hY'.isGeneric hcol'.generic_end) hrad hfit'.isRimList
  obtain ⟨S₂, -⟩ := OuterPicture.exists_section hfit
    (fun i z => hρ.1 (Y.link.curve i z, t) (hY.1.symm.subset (mem_iUnion.2 ⟨i, z, rfl⟩))) F
  obtain ⟨S₂', -⟩ := OuterPicture.exists_section hfit'
    (fun i z => hρ'.1 (Y'.link.curve i z, t) (hY'.1.symm.subset (mem_iUnion.2 ⟨i, z, rfl⟩))) F'
  obtain ⟨g, g', hg, hg', hmap⟩ := hall S₂ S₂'
  refine ⟨P.moved M.planeMap M.spaceMap, S₂, S₂', D, hD, cD, θ, w, u ≫ g, u' ≫ g', fun i => ?_,
    fun o => (hflag o).trans (congrArg Bool.not (hrim o).1), hR hrim u u' g g' hu hg hg',
    hv.comp S₂ ?_ hforced.1 hforced.2.1 hforced.2.2,
    hv'.comp S₂' ?_ hforced'.1 hforced'.2.1 hforced'.2.2⟩
  · obtain ⟨Q, hQ⟩ := hcr i
    exact ⟨M.planeMap Q, by simp [hQ, PictureHole.map]⟩
  · exact homotopic_of_toKobUpToSign_map_eq <| ((toKobUpToSign ℤ).map_comp _ _).trans <|
      ((congrArg (· ≫ _) (S.toKobUpToSign_map_heldMap cD hD u)).trans
        (Category.assoc _ _ _)).trans <| (congrArg (_ ≫ ·) ((hmap hW).1 u)).trans
        (S₂.toKobUpToSign_map_heldMap cD hD (u ≫ g)).symm
  · exact homotopic_of_toKobUpToSign_map_eq <| ((toKobUpToSign ℤ).map_comp _ _).trans <|
      ((congrArg (· ≫ _) (S'.toKobUpToSign_map_heldMap cD hD u')).trans
        (Category.assoc _ _ _)).trans <| (congrArg (_ ≫ ·) ((hmap hW).2 u')).trans
        (S₂'.toKobUpToSign_map_heldMap cD hD (u' ≫ g')).symm

end Canon.LinkCobordism

end
