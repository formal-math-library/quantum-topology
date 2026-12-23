import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RimMotion
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CarriedPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Held

/-!
# Held values go over columns of the disc

Values held outside a disc stay held over the time of a column of the disc for two surfaces that
agree outside it: the outer picture is carried along, the diagram that holds stays, and the pure
maps over the disc compose.

## Main results

* `LinkCobordism.AgreeOff.isHeldValue_comp`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory LinkHomology.KhovanovRozansky

variable {L₀ L₁ K₀ K₁ : Link} {G : LinkCobordism L₀ L₁} {G' : LinkCobordism K₀ K₁}
  {c : ℝ × ℝ} {r s t ρ : ℝ} {n m : ℕ} {U X X' Y Y' : DrawnDiagram}

/-- Listings of equal pictures with the same arc diagram are the same. -/
private theorem heq_listing {n : ℕ} {P₁ P₂ : OuterPicture n} (e : P₁ = P₂)
    {A₁ : ArcCode (fun i => Fin.cons (α := fun _ => ℕ) n P₁.size (P₁.discFirst i)) 0}
    {A₂ : ArcCode (fun i => Fin.cons (α := fun _ => ℕ) n P₂.size (P₂.discFirst i)) 0}
    (hA : HEq A₁ A₂) {h₁ : ArcCode.Reindexing P₁.discFirst A₁ P₁.code}
    {h₂ : ArcCode.Reindexing P₂.discFirst A₂ P₂.code} (hh : HEq h₁ h₂) :
    HEq (OuterPicture.Listing.mk A₁ h₁) (OuterPicture.Listing.mk A₂ h₂) := by
  subst e hA hh
  exact HEq.rfl

/-- A section of a picture is one of every equal picture, with the same cut diagram. -/
private theorem exists_section_of_eq {n : ℕ} {P₁ P₂ : OuterPicture n} (e : P₁ = P₂)
    {l₁ : P₁.Listing} {l₂ : P₂.Listing} (hl : HEq l₁ l₂) {c : ℝ × ℝ} {r ρ : ℝ} {W : DrawnDiagram}
    (S : P₂.ListedSection l₂ c r ρ W) :
    ∃ S₁ : P₁.ListedSection l₁ c r ρ W, HEq S₁.discCut S.discCut := by
  subst e hl
  exact ⟨S, HEq.rfl⟩

/-- **Held values stay held over a column of the disc.** Two surfaces agree outside it, their
values over the time of the column are induced, for every pair of cuts with as many ends over
the disc, by pure maps with
properties `Q` and `Q'`, and composing with these takes the relation `R` at the first time to that
at the last time, the numbering of the rim following the surface. -/
theorem AgreeOff.isHeldValue_comp (hag : AgreeOff G G' c r (Icc s t))
    (hcol : G.IsColumn c r s t) (hcol' : G'.IsColumn c r s t)
    (hX : G.IsSliceAt s X.link) (hY : G.IsSliceAt t Y.link)
    (hX' : G'.IsSliceAt s X'.link) (hY' : G'.IsSliceAt t Y'.link)
    (hbig : ∀ p ∈ G.carrier, p.2 ∈ Icc s t → shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (hbig' : ∀ p ∈ G'.carrier, p.2 ∈ Icc s t → shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    {R : ℝ → (Fin n → PictureEnd) → ∀ {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0}
      {D D' D'' : LinkDiagram} {C : DiscCut A D} {C' : DiscCut A D'} {C'' : DiscCut A D''}
      (h : C.SharesPieces C') (h' : C.SharesPieces C''),
      ((DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain) →
      ((DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain) →
        Prop}
    (Q Q' : ∀ {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D D' : LinkDiagram}
      {C : DiscCut A D} {C' : DiscCut A D'} (h : C.SharesPieces C'),
      ((DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain) → Prop)
    (hR : ∀ {e e' : Fin n → PictureEnd} {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0}
      {D D₁ D₁' D₂ D₂' : LinkDiagram} {C : DiscCut A D} {C₁ : DiscCut A D₁} {C₁' : DiscCut A D₁'}
      {C₂ : DiscCut A D₂} {C₂' : DiscCut A D₂'} (h : C.SharesPieces C₁)
      (h' : C.SharesPieces C₁') (k₁ : C₁.SharesPieces C₂) (k₁' : C₁'.SharesPieces C₂')
      {f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain}
      {f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain}
      {g : (DiscCut.replacement k₁).marking.Chain →ₗ[ℚ] (DiscCut.replacement k₁).marking'.Chain}
      {g' : (DiscCut.replacement k₁').marking.Chain →ₗ[ℚ]
        (DiscCut.replacement k₁').marking'.Chain},
      G.IsRimMotion c r s t e e' → R s e h h' f f' → Q k₁ g → Q' k₁' g' →
        R t e' (h.trans k₁) (h'.trans k₁') (g ∘ₗ f) (g' ∘ₗ f'))
    {ψ : UpToFactor.of m X.diagram ⟶ UpToFactor.of m Y.diagram}
    {ψ' : UpToFactor.of m X'.diagram ⟶ UpToFactor.of m Y'.diagram}
    (hψ : ∀ K : G.ColumnCut c r s t X.drawing Y.drawing,
      K.numEnds (Fin.castAdd K.numOutside 0) = n → ∃ q g χ, Q K.sharesPieces_discCut g ∧
      DiscCut.IsPureMap m q K.sharesPieces_discCut g ∧
      (DiscCut.replacement K.sharesPieces_discCut).Induces m q g χ ∧ ψ = χ.upToFactor)
    (hψ' : ∀ K : G'.ColumnCut c r s t X'.drawing Y'.drawing,
      K.numEnds (Fin.castAdd K.numOutside 0) = n → ∃ q g χ,
      Q' K.sharesPieces_discCut g ∧ DiscCut.IsPureMap m q K.sharesPieces_discCut g ∧
      (DiscCut.replacement K.sharesPieces_discCut).Induces m q g χ ∧ ψ' = χ.upToFactor)
    {φ : UpToFactor.of m U.diagram ⟶ UpToFactor.of m X.diagram}
    {φ' : UpToFactor.of m U.diagram ⟶ UpToFactor.of m X'.diagram}
    (h : IsHeldValue n m c r ρ R s φ φ') : IsHeldValue n m c r ρ R t (φ ≫ ψ) (φ' ≫ ψ') := by
  obtain ⟨P, hcr, l, S, S', H, C, h, h', θ, q, q', f, f', χ, χ', hRf, hf, hf', hχ, hχ', rfl, rfl⟩ :=
    h
  obtain ⟨M, hfit⟩ := S.fits.exists_moved hcr hcol hX hY hbig
  obtain ⟨M', hfit'⟩ := S'.fits.exists_moved hcr hcol' hX' hY' hbig'
  have he := S.fits.moved_eq_of_agreeOff hcr hag hcol.lt.le hX hX' X.drawing M M'
  have hrim := M.isRimMotion_of_keeps hX hcol.lt.le
    (fun u y => ⟨M.mem_openRoundDisc_iff u y, M.mem_roundDisc_iff u y⟩)
    S.fits.isRimList S.fits.isRimList.notMem_openRoundDisc
  have hcr₂ : ∀ i, ∃ Q, (P.moved M.planeMap M.spaceMap).place i = .crossing Q := fun i => by
    obtain ⟨Q, hQ⟩ := hcr i
    exact ⟨M.planeMap Q, by simp [hQ, PictureHole.map]⟩
  have hfill : ∀ {W : DrawnDiagram}, W.link.IsGeneric → ∀ {P' : OuterPicture n},
      P'.Fits W.link c r ρ → Nonempty (W.link.HoleFilling (.disc c r) P'.rim) :=
    fun hW P' hP' => Link.HoleFilling.nonempty hW
      (fun _ _ he => (PictureHole.disc.inj he).2 ▸ hcol.radius_pos) hP'.isRimList
  obtain ⟨F⟩ := hfill (hY.isGeneric hcol.generic_end) hfit
  obtain ⟨F'⟩ := hfill (hY'.isGeneric hcol'.generic_end) hfit'
  have hdisc : ∀ {G₀ : Set SpaceTime}, (∀ p ∈ G₀, p.2 ∈ Icc s t →
      shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ) → ∀ (W : Link),
      (∀ i u, ((W.curve i u, t) : SpaceTime) ∈ G₀) →
      ∀ i u, W.shadow i u ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ :=
    fun hG W hW i u => hG _ (hW i u) ⟨hcol.lt.le, le_rfl⟩
  obtain ⟨S₂, -⟩ := OuterPicture.exists_listedSection (l.moved M.planeMap M.spaceMap) hfit
    (hdisc hbig Y.link fun i u => hY.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩)) F
  obtain ⟨S₂', -⟩ := OuterPicture.exists_listedSection (l.moved M'.planeMap M'.spaceMap) hfit'
    (hdisc hbig' Y'.link fun i u => hY'.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩)) F'
  obtain ⟨q₁, g, χ₁, hQ, hg, hind, rfl⟩ := hψ (S.columnCut hcr M S₂) rfl
  -- the carried picture of the second surface is that of the first
  suffices key : ∀ (φ₁ : ℝ × ℝ → ℝ × ℝ)
      (ψ₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (_ : P.moved φ₁ ψ₁ =
        P.moved M'.planeMap M'.spaceMap),
      ∃ (S₃ : (P.moved φ₁ ψ₁).ListedSection (l.moved φ₁ ψ₁) c r ρ Y')
          (k₁' : S'.discCut.SharesPieces S₃.discCut)
        (q₁' : ℤ) (g' : (DiscCut.replacement k₁').marking.Chain →ₗ[ℚ]
          (DiscCut.replacement k₁').marking'.Chain) (χ₁' : GradedMap m X'.diagram Y'.diagram),
        Q' k₁' g' ∧ DiscCut.IsPureMap m q₁' k₁' g' ∧
          (DiscCut.replacement k₁').Induces m q₁' g' χ₁' ∧ ψ' = χ₁'.upToFactor by
    obtain ⟨S₃, k₁', q₁', g', χ₁', hQ', hg', hind', rfl⟩ := key M.planeMap M.spaceMap he.symm
    have k₁ := (S.columnCut hcr M S₂).sharesPieces_discCut
    refine ⟨_, hcr₂, l.moved M.planeMap M.spaceMap, S₂, S₃, H, C, h.trans k₁, h'.trans k₁', θ,
      q + q₁, q' + q₁', g ∘ₗ f, g' ∘ₗ f', GradedMap.comp χ χ₁, GradedMap.comp χ' χ₁',
      hR h h' k₁ k₁' hrim hRf hQ hQ', hg.comp hf, hg'.comp hf', hg.induces_comp hf hχ hind,
      hg'.induces_comp hf' hχ' hind', ?_, ?_⟩
    · rw [← GradedMap.upToFactor_comp, GradedMap.comp_assoc]
    · rw [← GradedMap.upToFactor_comp, GradedMap.comp_assoc]
  intro φ₁ ψ₁ he₁
  obtain ⟨S₃, hS₃⟩ := exists_section_of_eq he₁ (l₁ := l.moved φ₁ ψ₁)
    (heq_listing he₁ HEq.rfl HEq.rfl) S₂'
  obtain ⟨q₁', g', χ₁', hQ', hg', hind', rfl⟩ := hψ' (S'.columnCut hcr M' S₂') rfl
  have hcut : S₃.discCut = S₂'.discCut := eq_of_heq hS₃
  suffices ∀ (C₃ : DiscCut l.code Y'.diagram), C₃ = S₂'.discCut →
      ∃ (k₁' : S'.discCut.SharesPieces C₃) (q : ℤ) (g : (DiscCut.replacement
          k₁').marking.Chain →ₗ[ℚ]
          (DiscCut.replacement k₁').marking'.Chain) (χ : GradedMap m X'.diagram Y'.diagram),
        Q' k₁' g ∧ DiscCut.IsPureMap m q k₁' g ∧
          (DiscCut.replacement k₁').Induces m q g χ ∧ χ₁'.upToFactor = χ.upToFactor from
    ⟨S₃, this _ hcut⟩
  rintro C₃ rfl
  exact ⟨(S'.columnCut hcr M' S₂').sharesPieces_discCut, q₁', g', χ₁', hQ', hg', hind', rfl⟩

end Canon.LinkCobordism

end
