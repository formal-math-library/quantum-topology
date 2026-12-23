/-
Functors on framed tangles that do not see curls depend on the underlying tangle only.
-/
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.Lemmas.Tangle.FramedXShear
import Canon.Lemmas.Tangle.ProductFreeIsotopy
import Canon.Lemmas.Tangle.Ribbon.FTFunctor

/-!
# Functors that do not see curls

Let `F` be a functor on the category of framed tangles that sends every curl of one strand
between vertical strands to an identity.  Then the value of `F` on the class of a framed tangle
depends only on the underlying tangle, up to isotopy with free ends.

The diagram of the tangle is read as a word of crossings, cups and caps, and a framing of the
tangle is read by marks on the diagram, which are blocks of curls inserted into that word.

## Main results

* `MixedLemmas.exists_freeEndIsotopic_of_toTangleB`: an isotopy with free ends of the underlying
  tangle carries a framing along.
* `MixedLemmas.IsCurlBlind`: the functors that do not see curls.
* `MixedLemmas.IsCurlBlind.map_eq`: they depend only on the underlying tangle.
-/

open Set CategoryTheory MonoidalCategory Autonomous.WordCat TangleB

universe v u

namespace MixedLemmas

variable {a c : ℕ}

/-- An isotopy with free ends of the underlying tangle of a framed tangle carries the framing
along, if both tangles are vertical near their end points. -/
theorem exists_freeEndIsotopic_of_toTangleB {T : FramedTangleB a c} {S : TangleB a c}
    (h : T.toTangleB.FreeEndIsotopic S) (hv : T.toTangleB.HasVerticalEnds)
    (hv' : S.HasVerticalEnds) :
    ∃ S' : FramedTangleB a c, S'.toTangleB = S ∧ T.FreeEndIsotopic S' := by
  -- the box of `T` is rescaled to the box of `S`
  have hf : IsIncrDiffeo fun x : ℝ => S.width / T.width * x :=
    FramedTangleB.isIncrDiffeo_const_mul (div_pos S.width_pos T.width_pos)
  have hg : IsIncrDiffeo fun x : ℝ => S.height / T.height * x :=
    FramedTangleB.isIncrDiffeo_const_mul (div_pos S.height_pos T.height_pos)
  let R := T.rescale _ _ hf hg (mul_zero _) (mul_zero _)
  have hTR : T.FreeEndIsotopic R :=
    (T.isRescaling_rescale hf hg (mul_zero _) (mul_zero _)).isotopic.freeEndIsotopic
  have hRv : R.toTangleB.HasVerticalEnds := hv.rescale hf hg (mul_zero _) (mul_zero _)
  have hw : R.width = S.width := div_mul_cancel₀ _ T.width_pos.ne'
  have hh : R.height = S.height := div_mul_cancel₀ _ T.height_pos.ne'
  obtain ⟨χ, hχ, hlo, hhi, hfix⟩ :=
    (hTR.toTangleB.symm.trans h).exists_xShear_fixedEndIsotopic hw hh
  have hpos : 0 < R.height / 3 := div_pos R.height_pos three_pos
  obtain ⟨S', hS', hiso, -⟩ := FramedTangleB.exists_fixedEndIsotopic_of_toTangle
    (T := R.xShear χ hχ) hfix
    (hRv.xShear hχ hpos hlo fun x z hz => hhi x z (by linarith)) hv'
  exact ⟨S', hS', (hTR.trans (R.freeEndIsotopic_xShear hχ)).trans hiso.isotopic.freeEndIsotopic⟩

variable {C : Type u} [Category.{v} C]

/-- The functor `F` on framed tangles does not see curls: it sends any number of curls on one
strand, between vertical strands on both sides, to an identity. -/
def IsCurlBlind (F : FT ⥤ C) : Prop :=
  ∀ (n : ℤ) (s : Bool) (L R : List Bool),
    (FT.classFunctor ⋙ F).map (RibbonCat.ofWord _ (isPath_twistSlabs n s L R)) = 𝟙 _

namespace IsCurlBlind

variable {F : FT ⥤ C} (hF : IsCurlBlind F)

include hF in
/-- The value of a functor that does not see curls on the word of a diagram does not depend on
the marks on the diagram. -/
theorem exists_isMorseWord {T : TangleB a c} (M : List (Mark a c)) (hM : M.Nodup)
    (hd : ∀ m ∈ M, m.param ∈ familyDomain (a := a) (c := c) m.comp)
    {W : List (Slab RibbonCat.sig)} (h : T.IsWordIn 0 T.width 0 T.height M W) :
    ∃ (W₀ : List (Slab RibbonCat.sig)) (h₀ : T.IsMorseWord W₀),
      (FT.classFunctor ⋙ F).map (RibbonCat.ofWord W h.isPath_botWord_topWord) =
        (FT.classFunctor ⋙ F).map (RibbonCat.ofWord W₀ h₀.isPath_botWord_topWord) := by
  induction M generalizing W with
  | nil => exact ⟨W, h, rfl⟩
  | cons m M ih =>
    rw [List.nodup_cons] at hM
    obtain ⟨w₁, w₂, ws, rfl, h₁, h₂, hm, hb, -⟩ := h.exists_of_cons hM.1
      (Mark.height_mem_Icc (hd m List.mem_cons_self))
    have h' := h₁.append hb.1.le hb.2.le h₂
    obtain ⟨W₀, h₀, e⟩ := ih hM.2 (fun m' hm' => hd m' (List.mem_cons_of_mem _ hm')) h'
    refine ⟨W₀, h₀, Eq.trans ?_ e⟩
    obtain ⟨-, -, -, -, -, -, -, L, R, -, -, rfl⟩ := hm
    obtain ⟨X, p₁, p⟩ := isPath_append_iff.1 h.isPath_botWord_topWord
    obtain ⟨Y, p₂, p₃⟩ := isPath_append_iff.1 p
    obtain ⟨rfl, hX⟩ := RibbonCat.isPath_twistSlabs_iff.1 p₂
    have e₂ : (FT.classFunctor ⋙ F).map (RibbonCat.ofWord _ p₂) = 𝟙 _ := by
      by_cases hn : m.mult = 0
      · refine Eq.trans (congrArg (FT.classFunctor ⋙ F).map ?_)
          ((FT.classFunctor ⋙ F).map_id (RibbonCat.ofList X))
        exact RibbonCat.ofWord_congr (W' := []) (by rw [hn, RibbonCat.twistSlabs_zero]) p₂ rfl
      · obtain rfl := hX hn
        exact hF _ _ _ _
    have e₁ : RibbonCat.ofWord _ h.isPath_botWord_topWord =
        RibbonCat.ofWord w₁ p₁ ≫ RibbonCat.ofWord _ p₂ ≫ RibbonCat.ofWord w₂ p₃ := rfl
    have e₃ : RibbonCat.ofWord _ h'.isPath_botWord_topWord =
        RibbonCat.ofWord w₁ p₁ ≫ RibbonCat.ofWord w₂ p₃ := rfl
    rw [e₁, e₃, Functor.map_comp, Functor.map_comp, Functor.map_comp, e₂, Category.id_comp]

include hF in
/-- The value of a functor that does not see curls on the class of a framed tangle is its value on
the word of the diagram. -/
theorem map_eq_map_ofWord {v w : List Bool} {f : FramedHom v w} {T : FramedTangleB a c}
    (hf : f.IsClassOf T) (hv : T.toTangleB.HasVerticalEnds) {W : List (Slab RibbonCat.sig)}
    (hW : T.toTangleB.IsMorseWord W) (hp : IsPath v W w) :
    F.map (X := FT.of v) (Y := FT.of w) f =
      (FT.classFunctor ⋙ F).map (RibbonCat.ofWord (v := v) (w := w) W hp) := by
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hf
  choose kf hkf using T.exists_int_framingNumber
  choose ks hks using T.exists_int_selfLinking
  choose kb hkb using exists_int_boardNumber T.toTangleB
  obtain ⟨M, W', hnd, hdom, hsum, hW'⟩ :=
    hW.exists_marks (Sum.elim (fun i => kf i - kb (Sum.inl i)) fun j => ks j - kb (Sum.inr j))
  have hcl := (FramedHom.stacking.isClassOf_wordClass hv hnd hdom hW'
    (fun i => by rw [hsum, hkf, hkb]; simp) (fun j => by rw [hsum, hks, hkb]; simp)
    hW'.isPath_botWord_topWord).eq (FramedHom.isClassOf_mk T ⟨rfl, rfl⟩)
  obtain ⟨W₀, h₀, e⟩ := hF.exists_isMorseWord M hnd hdom hW'
  obtain rfl : W₀ = W := h₀.unique hW
  rw [← e, ← hcl, ← FramedHom.stacking.real_ofWord]
  rfl

include hF in
/-- **A functor that does not see curls depends on the underlying tangle only.**  Two classes of
framed tangles whose underlying tangles are isotopic with free ends have the same value. -/
theorem map_eq {v w : List Bool} {f g : FT.of v ⟶ FT.of w} {T T' : FramedTangleB a c}
    (hf : FT.IsMember f T) (hg : FT.IsMember g T')
    (h : T.toTangleB.FreeEndIsotopic T'.toTangleB) : F.map f = F.map g := by
  obtain ⟨R, hTR, hv, -, W, hW⟩ := T.exists_freeEndIsotopic_isMorseWord
  obtain ⟨R', hTR', hv', -⟩ := T'.exists_freeEndIsotopic_isMorseWord
  obtain ⟨Q, hQ, hRQ⟩ := exists_freeEndIsotopic_of_toTangleB
    (hTR'.toTangleB.symm.trans (h.symm.trans hTR.toTangleB)) hv' hv
  have hR : FT.IsMember f R := FramedHom.IsClassOf.of_freeEndIsotopic hf hTR
  have hp : IsPath v W w := by
    have h := hW.isPath_botWord_topWord
    rwa [show R.botWord = v from hR.1.1, show R.topWord = w from hR.1.2] at h
  exact (hF.map_eq_map_ofWord hR hv hW hp).trans (hF.map_eq_map_ofWord
    (FramedHom.IsClassOf.of_freeEndIsotopic hg (hTR'.trans hRQ)) (hQ ▸ hv) (hQ ▸ hW) hp).symm

end IsCurlBlind

end MixedLemmas
