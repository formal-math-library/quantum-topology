import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.ApartEngine
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.ApartPictures
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.CarriedKinds
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatValue
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.SmallGenerators
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Steps

/-!
# Held pairs go on over columns apart

The disc of a small elementary column apart from that of a pair of windows becomes a hole of a
common outer picture, where both surfaces have one map up to a factor. So held maps are followed
by one map of the common diagram and by maps carried over the disc, which are held again.

## Main results

* `LinkCobordism.IsFine.goesApart`, `LinkCobordism.IsFine.flatGoesApart`.
-/

noncomputable section

open Set Filter

namespace Canon

open CategoryTheory LinkHomology.KhovanovRozansky

/-- A piece equal to a planar one is planar. -/
private lemma isPlanar_of_sigma_eq {b m : ℕ} {T : VirtualTangleDiagram b}
    {T₀ : VirtualTangleDiagram m} (h : (⟨b, T⟩ : Σ b, VirtualTangleDiagram b) = ⟨m, T₀⟩)
    (hT : T₀.IsPlanar) : T.IsPlanar := by
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 h
  exact (eq_of_heq e).symm ▸ hT

namespace LinkCobordism

variable {L₀ L₁ : Link} {G G' : LinkCobordism L₀ L₁} {n : ℕ}

/-- Small enough columns apart from a pair of windows have values of the two surfaces that keep
held every relation of planar pieces that carried maps keep. -/
private theorem exists_apart_values (hn : 0 < n) (hG : G.IsFine) (hG' : G'.IsFine) :
    ∃ δ > 0, ∀ (c : ℝ × ℝ) (r a b : ℝ), IsWindowPair G G' c r a b → ∀ s t x r' k,
      a ≤ s → t ≤ b → Disjoint (roundDisc x r') (roundDisc c r) →
      G.IsElementaryColumn x r' s t k → G'.IsElementaryColumn x r' s t k →
      G.IsSmallColumn δ 0 x r' s t → G'.IsSmallColumn δ 0 x r' s t →
      ∀ {U X X' : DrawnDiagram}, G.IsSliceAt s X.link → G'.IsSliceAt s X'.link →
        ∃ (Y Y' : DrawnDiagram) (ψ : (ColumnRule.theory (columnRule n)).obj X ⟶
            (ColumnRule.theory (columnRule n)).obj Y)
          (ψ' : (ColumnRule.theory (columnRule n)).obj X' ⟶
            (ColumnRule.theory (columnRule n)).obj Y'),
          (ColumnRule.theory (columnRule n)).HasValue G s X t Y ψ ∧
          (ColumnRule.theory (columnRule n)).HasValue G' s X' t Y' ψ' ∧
          ∀ {m : ℕ} (R : ℝ → (Fin m → PictureEnd) → ∀ {N : ℕ} {k : Fin (1 + N) → ℕ}
            {A : ArcCode k 0} {D D' D'' : LinkDiagram} {C : DiscCut A D} {C' : DiscCut A D'}
            {C'' : DiscCut A D''} (h : C.SharesPieces C') (h' : C.SharesPieces C''),
            ((DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain) →
            ((DiscCut.replacement h').marking.Chain →ₗ[ℚ]
              (DiscCut.replacement h').marking'.Chain) → Prop),
            (∀ {eτ : Fin m → PictureEnd} {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0}
              {D D' D'' : LinkDiagram} {C : DiscCut A D} {C₁ : DiscCut A D'} {C₂ : DiscCut A D''}
              {h : C.SharesPieces C₁} {h' : C.SharesPieces C₂}
              {f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ]
                (DiscCut.replacement h).marking'.Chain}
              {f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ]
                (DiscCut.replacement h').marking'.Chain},
              R s eτ h h' f f' → C.disc.IsPlanar) →
            (∀ {eτ eτ' : Fin m → PictureEnd} {N N' : ℕ} {k : Fin (1 + N) → ℕ}
              {k' : Fin (1 + N') → ℕ} {A : ArcCode k 0} {A' : ArcCode k' 0}
              {D D' D'' E E' E'' : LinkDiagram} {C : DiscCut A D} {C₁ : DiscCut A D'}
              {C₂ : DiscCut A D''} {B : DiscCut A' E} {B₁ : DiscCut A' E'} {B₂ : DiscCut A' E''}
              {h : C.SharesPieces C₁} {h' : C.SharesPieces C₂} {hB : B.SharesPieces B₁}
              {hB' : B.SharesPieces B₂}
              {f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ]
                (DiscCut.replacement h).marking'.Chain}
              {f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ]
                (DiscCut.replacement h').marking'.Chain}
              {g : (DiscCut.replacement hB).marking.Chain →ₗ[ℚ]
                (DiscCut.replacement hB).marking'.Chain}
              {g' : (DiscCut.replacement hB').marking.Chain →ₗ[ℚ]
                (DiscCut.replacement hB').marking'.Chain} {q q' : ℤ},
              R s eτ h h' f f' → DiscCut.IsPureMap n q h f → DiscCut.IsPureMap n q' h' f' →
              DiscCut.CarriesMap n h f hB g → DiscCut.CarriesMap n h' f' hB' g' →
              G'.IsRimMotion c r s t eτ eτ' → R t eτ' hB hB' g g') →
            ∀ {φ : (ColumnRule.theory (columnRule n)).obj U ⟶
                (ColumnRule.theory (columnRule n)).obj X}
              {φ' : (ColumnRule.theory (columnRule n)).obj U ⟶
                (ColumnRule.theory (columnRule n)).obj X'},
              (∀ᶠ ρ in atTop, IsHeldValue m n c r ρ R s φ φ') →
                ∀ᶠ ρ in atTop, IsHeldValue m n c r ρ R t (φ ≫ ψ) (φ' ≫ ψ') := by
  obtain ⟨δ₁, hδ₁, hgen₁⟩ := hG.exists_small_generators hn
  obtain ⟨δ₂, hδ₂, hgen₂⟩ := hG'.exists_small_generators hn
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun c r a b hp s t x r' k has htb hdisj hc hc' hs hs'
    {U X X'} hX hX' => ?_⟩
  obtain ⟨hw, hw'⟩ := hp.isWindow
  have hcol := hc.toIsColumn
  have hcol' := hc'.toIsColumn
  have hst := hcol.lt.le
  have hag := hp.agreeOff (Icc s t)
  obtain ⟨Y, hY⟩ :=
    exists_drawnDiagram (T := G) (hcol.subset (right_mem_Icc.2 hst)) hcol.generic_end
  obtain ⟨Y', hY'⟩ :=
    exists_drawnDiagram (T := G') (hcol'.subset (right_mem_Icc.2 hst)) hcol'.generic_end
  obtain ⟨K⟩ := hcol.exists_columnCut hX hY X.drawing Y.drawing
  have hlist : X.link.IsRimList x r' (K.hole K.discHole) := by
    have := K.isPiece.isHoleList K.discHole
    rwa [K.region_hole_disc] at this
  obtain ⟨K', -, hm, he⟩ := hcol'.exists_columnCut_of_rim hX' hY' X'.drawing Y'.drawing 0
    ((hag.agreesOn hX hX' (left_mem_Icc.2 hst)).isRimList hlist
      fun P hP hin => disjoint_left.1 hdisj hP.1 (le_of_lt (α := ℝ) hin))
  have hgK := hgen₁ (IsSmallColumn.mono (min_le_left _ _) le_rfl hs) hc hX hY K
  have hgK' := hgen₂ (IsSmallColumn.mono (min_le_right _ _) le_rfl hs') hc' hX' hY' K'
  obtain ⟨χ, hχ⟩ := K.exists_columnRule hG hc hX hY hgK
  obtain ⟨χ', hχ'⟩ := K'.exists_columnRule hG' hc' hX' hY' hgK'
  refine ⟨Y, Y', χ.upToFactor, χ'.upToFactor,
    by simpa using (ColumnTheory.HasValueWithin.refl (Θ := ColumnRule.theory (columnRule n))
      (P := fun _ _ _ _ => True) hX).step hc trivial hY K ⟨χ, hχ, rfl⟩,
    by simpa using (ColumnTheory.HasValueWithin.refl (Θ := ColumnRule.theory (columnRule n))
      (P := fun _ _ _ _ => True) hX').step hc' trivial hY' K' ⟨χ', hχ', rfl⟩,
    fun {m} R hplanar hcarry {φ φ'} hheld => ?_⟩
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  filter_upwards [eventually_forall_mem_openRoundDisc G x r',
    eventually_forall_mem_openRoundDisc G' x r',
    hw.eventually_exists_motion_keeping hcol has htb hdisj,
    hw'.eventually_exists_motion_keeping hcol' has htb hdisj, hheld]
    with ρ hρ hρ' ⟨M, hk⟩ ⟨M', hk'⟩
      ⟨P, hcr, l, S, S', H, C, h, h', θ, q, q', f, f', η, η', hR, hf, hf', hη, hη', hφ, hφ'⟩
  obtain ⟨A⟩ := S.nonempty_apartPictures S' hcr hw.radius_pos hag hdisj hcol hcol' hX hY hX' hY'
    hρ.1 hρ'.1 hρ.2 M hk M' hk' (fun p hp hpt => hw.rim_transverse p hp (hsub hpt))
    (fun p hp hpt => hw'.rim_transverse p hp (hsub hpt)) K K' hm he
    (K.resolutionParity_sub_of_isElementaryColumn hG hc hX hY)
    (K'.resolutionParity_sub_of_isElementaryColumn hG' hc' hX' hY') hχ hχ'
  obtain ⟨o, hgH, hpar, g, hg, hg0, -, hgi⟩ := A.inducedAt
  obtain ⟨o', -, -, g', hg', hg0', -, hgi'⟩ := A.inducedAt'
  obtain ⟨H₂, B, hB, hB', ω, u, u', η₂, η₂', hu, hu', hup, hup', hui, hui', e, e'⟩ :=
    OuterPicture.exists_carried_pair_apart A.isRegrouped A.isRegrouped' A.lastIsRegrouped
      A.lastIsRegrouped' A.isDirected A.lastIsDirected o o' hgH hpar hg hg0 hgi hg' hg0' hgi'
      (hplanar hR) hf hf' hη hη'
  refine ⟨A.fine, A.fine_crossing, A.fineListing, A.fineLast, A.fineLast', H₂, B, hB, hB',
    GradedMap.comp θ ω, q, q', u, u', η₂, η₂', hcarry hR hf hf' hu hu' A.isRimMotion', hup, hup',
    hui, hui', ?_, ?_⟩
  · simp only [hφ, GradedMap.upToFactor_comp, Category.assoc] at e ⊢
    rw [e]
  · simp only [hφ', GradedMap.upToFactor_comp, Category.assoc] at e' ⊢
    rw [e']

/-- **Held pairs of kind maps go on over columns apart.** -/
theorem IsFine.goesApart (hn : 0 < n) (hG : G.IsFine) (hG' : G'.IsFine) : GoesApart n G G' := by
  obtain ⟨δ, hδ, happly⟩ := exists_apart_values hn hG hG'
  intro c r a b hp d d' _ _ _ _ m e T₀ hT₀
  refine ⟨δ, hδ, fun s t x r' k has htb hdisj hc hc' hs hs' hgen {U X X'} hX hX' {φ φ'}
    hheld => ?_⟩
  obtain ⟨Y, Y', ψ, ψ', hψ, hψ', hnext⟩ :=
    happly c r a b hp s t x r' k has htb hdisj hc hc' hs hs' (U := U) hX hX'
  exact ⟨Y, Y', ψ, ψ', hψ, hψ', hnext (IsKindHeld G G' n d d' c r a e T₀)
    (fun hR => isPlanar_of_sigma_eq hR.2.2.1 hT₀)
    (fun hR hf hf' hu hu' hrim => hR.carried hf hf' hu hu' has hG hG' hc hc' hgen hrim) hheld⟩

/-- **Held pairs of the flat kinds go on over columns apart.** -/
theorem IsFine.flatGoesApart (hn : 1 ≤ n) (hG : G.IsFine) (hG' : G'.IsFine) :
    FlatGoesApart hn G G' := by
  obtain ⟨δ, hδ, happly⟩ := exists_apart_values hn hG hG'
  intro c r a b hp _ _ side side' _ _ m T₀ hT₀
  refine ⟨δ, hδ, fun s t x r' k has htb hdisj hc hc' hs hs' _ {U X X'} hX hX' {φ φ'}
    hheld => ?_⟩
  obtain ⟨Y, Y', ψ, ψ', hψ, hψ', hnext⟩ :=
    happly c r a b hp s t x r' k has htb hdisj hc hc' hs hs' (U := U) hX hX'
  exact ⟨Y, Y', ψ, ψ', hψ, hψ', hnext (IsFlatHeld G G' hn side side' a T₀)
    (fun hR => isPlanar_of_sigma_eq hR.2 hT₀)
    (fun hR _ _ hu hu' _ => hR.carried hu hu' hG hG' hc hc') hheld⟩

end LinkCobordism

end Canon

end
