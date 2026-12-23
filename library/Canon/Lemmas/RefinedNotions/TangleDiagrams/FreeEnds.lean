/-
Isotopic tangles without framings have words that differ by relations of framed tangles and curls.
-/
import Canon.Lemmas.Tangle.FramedEndSets
import Canon.Lemmas.Tangle.Ribbon.WordTops

/-!
# Words of isotopic tangles

A tangle in general position with respect to the height reads as a word of crossings, cups and caps.
Two tangles without framings that are isotopic with free ends have words `W` and `W'` with a word
`W''` between them: `W` and `W''` give the same morphism of the ribbon category, so they differ by
moves of framed tangles, and `W'` is `W''` without some of its curls.

An isotopy with free ends between tangles with the same end points may be chosen to fix these
points.

## Main definitions

* `RefinedNotions.TangleDiagrams.RemovesCurls`: one word is another without some curls.

## Main results

* `RefinedNotions.TangleDiagrams.removesCurls_of_isWordIn`: a word read with marks, and the word
  without them.
* `RefinedNotions.TangleDiagrams.exists_removesCurls`: the words of isotopic tangles.
* `RefinedNotions.TangleDiagrams.fixedEndIsotopic_of_endPoints_eq`: free ends and fixed ends.
-/

open Set CategoryTheory Autonomous.WordCat TangleB

namespace RefinedNotions.TangleDiagrams

variable {a c : ℕ}

/-- The word `W'` is the word `W` without some of its curls: one after the other, several curls of
one strand that follow each other are taken away. -/
def RemovesCurls : List (Slab RibbonCat.sig) → List (Slab RibbonCat.sig) → Prop :=
  Relation.ReflTransGen fun W W' => ∃ (B C : List (Slab RibbonCat.sig)) (n : ℤ) (s : Bool)
    (L R : List Bool), W = B ++ (twistSlabs n s L R ++ C) ∧ W' = B ++ C

/-- A word that is read from a tangle with marks is the word without marks, up to the curls of the
marks. -/
theorem removesCurls_of_isWordIn {T : TangleB a c} {M : List (Mark a c)}
    {W W' : List (Slab RibbonCat.sig)} (hM : M.Nodup)
    (hd : ∀ m ∈ M, m.param ∈ familyDomain (a := a) (c := c) m.comp)
    (h : T.IsWordIn 0 T.width 0 T.height M W) (h' : T.IsMorseWord W') : RemovesCurls W W' := by
  induction M generalizing W with
  | nil => exact (h.unique h') ▸ .refl
  | cons m M ih =>
    rw [List.nodup_cons] at hM
    obtain ⟨W₁, W₂, ws, rfl, h₁, h₂, hm, hb, -⟩ :=
      h.exists_of_cons hM.1 (Mark.height_mem_Icc (hd m List.mem_cons_self))
    obtain ⟨-, -, -, -, -, -, -, L, R, -, -, rfl⟩ := hm
    exact .head ⟨W₁, W₂, _, _, L, R, rfl, rfl⟩
      (ih hM.2 (fun m' hm' => hd m' (List.mem_cons_of_mem _ hm')) (h₁.append hb.1.le hb.2.le h₂))

/-- **Words of isotopic tangles.** Two tangles, vertical near their end points, that are isotopic
with free ends: the word of the first gives the same morphism of the ribbon category as a word that
is the word of the second up to curls. -/
theorem exists_removesCurls {T T' : TangleB a c} (hiso : T.FreeEndIsotopic T')
    (hv : T.HasVerticalEnds) (hv' : T'.HasVerticalEnds) {W W' : List (Slab RibbonCat.sig)}
    (hW : T.IsMorseWord W) (hW' : T'.IsMorseWord W') :
    ∃ (W'' : List (Slab RibbonCat.sig)) (hp : IsPath T.botWord W T.topWord)
      (hp'' : IsPath T.botWord W'' T.topWord),
      RibbonCat.ofWord W hp = RibbonCat.ofWord W'' hp'' ∧ RemovesCurls W'' W' := by
  -- the box of `T` is rescaled to the box of `T'`
  have hf := FramedTangleB.isIncrDiffeo_const_mul (div_pos T'.width_pos T.width_pos)
  have hg := FramedTangleB.isIncrDiffeo_const_mul (div_pos T'.height_pos T.height_pos)
  have hf0 : (fun x : ℝ => T'.width / T.width * x) 0 = 0 := mul_zero _
  have hg0 : (fun x : ℝ => T'.height / T.height * x) 0 = 0 := mul_zero _
  have hw₂ : (T.rescale _ _ hf hg hf0 hg0).width = T'.width :=
    div_mul_cancel₀ _ T.width_pos.ne'
  have hh₂ : (T.rescale _ _ hf hg hf0 hg0).height = T'.height :=
    div_mul_cancel₀ _ T.height_pos.ne'
  have hv₂ : (T.rescale _ _ hf hg hf0 hg0).HasVerticalEnds := hv.rescale hf hg hf0 hg0
  have hW₂ : (T.rescale _ _ hf hg hf0 hg0).IsMorseWord W := hW.rescale hf hg hf0 hg0
  have hres : T.FreeEndIsotopic (T.rescale _ _ hf hg hf0 hg0) :=
    (IsRescaling.isotopic ⟨_, _, isRescalingVia_rescale T hf hg hf0 hg0⟩).freeEndIsotopic
  -- a horizontal shear stops the end points
  obtain ⟨χ, hχ, hlo, hhi, F, hF, hE, h0, h1⟩ :=
    (hres.symm.trans hiso).exists_xShear_fixedEndIsotopic hw₂ hh₂
  have hp₂ : 0 < (T.rescale _ _ hf hg hf0 hg0).height :=
    (T.rescale _ _ hf hg hf0 hg0).height_pos
  have hv₃ := hv₂.xShear hχ (δ := (T.rescale _ _ hf hg hf0 hg0).height / 3) (by linarith) hlo
    (fun x z hz => hhi x z (by linarith))
  -- the two ends of the family with fixed end points
  have hv0 : (F 0).HasVerticalEnds := h0.hasVerticalEnds hv₃
  have hv1 : (F 1).HasVerticalEnds := h1.symm.hasVerticalEnds hv'
  have hW0 : (F 0).IsMorseWord W :=
    (hW₂.xShear hχ).of_orientedCarrier_eq h0.width_eq h0.height_eq h0.orientedCarrier_eq.symm
  have hW1 : (F 1).IsMorseWord W' :=
    hW'.of_orientedCarrier_eq h1.width_eq.symm h1.height_eq.symm h1.orientedCarrier_eq
  -- collars, then general position with respect to the height
  obtain ⟨G₁, hG₁, hG₁E, hG₁0, hG₁1, η, ζ, hcol⟩ := exists_isCollared_family hF hE hv0 hv1
  have e0 : G₁ 0 = F 0 := hG₁0 0 le_rfl
  have e1 : G₁ 1 = F 1 := hG₁1 1 le_rfl
  obtain ⟨G, hG, hGE, hG0, hG1, ⟨η', ζ', hcol'⟩, hm0, hm1, hgen⟩ :=
    exists_morse_generic_family hG₁ hG₁E hcol (fun u hu => (hG₁0 u hu).trans e0.symm)
      (fun u hu => (hG₁1 u hu).trans e1.symm)
      (IsMorseWord.isMorseAt (w := W) (by rw [e0]; exact hW0))
      (IsMorseWord.isMorseAt (w := W') (by rw [e1]; exact hW1))
  have hWG0 : (G 0).IsMorseWord W := by rw [hG0, e0]; exact hW0
  have hWG1 : (G 1).IsMorseWord W' := by rw [hG1, e1]; exact hW1
  have hends := fun u => HasFixedEnds.botWord_topWord_eq hG hGE u
  have hfree : T.FreeEndIsotopic (F 0) :=
    (hres.trans (freeEndIsotopic_xShear _ hχ)).trans h0.fixedEndIsotopic.isotopic.freeEndIsotopic
  have hbot : (G 0).botWord = T.botWord := by rw [hG0, e0]; exact hfree.botWord_eq.symm
  have htop : (G 0).topWord = T.topWord := by rw [hG0, e0]; exact hfree.topWord_eq.symm
  -- the classes of the members of the family with the blackboard numbers of the first
  choose K hK using fun κ => exists_int_boardNumber (G 0) κ
  have hp : IsPath (G 0).botWord W (G 0).topWord := hWG0.isPath
  have key : {X : RibbonCat.ofList (G 0).botWord ⟶ RibbonCat.ofList (G 0).topWord |
      HasClass (G 0) (fun κ => (K κ : ℝ)) X} = {X | HasClass (G 1) (fun κ => (K κ : ℝ)) X} := by
    refine eq_of_forall_isMorseAt_eq (J := fun u => {X | HasClass (G u) (fun κ => (K κ : ℝ)) X})
      hG hgen hm0 hm1 fun e he => ?_
    obtain ⟨ε, hε, hloc⟩ :=
      exists_hasClass_of_hasGenericHeights hG hGE hcol' (hgen e he).1 (hgen e he).2 K
    refine ⟨ε, hε, fun u v _ _ hmu hmv hu hv => ?_⟩
    obtain ⟨X, hXu, hXv⟩ := hloc u v hu hv hmu hmv
    ext Y
    exact ⟨fun hY => (HasClass.unique (hends u).1 (hends u).2 hY hXu) ▸ hXv,
      fun hY => (HasClass.unique (hends v).1 (hends v).2 hY hXv) ▸ hXu⟩
  have h0 : RibbonCat.ofWord W hp ∈ {X | HasClass (G 0) (fun κ => (K κ : ℝ)) X} :=
    ⟨[], W, hp, List.nodup_nil, fun m hm => absurd hm List.not_mem_nil, hWG0,
      fun κ => by simp [markSum, hK κ], rfl⟩
  rw [key] at h0
  obtain ⟨M, W'', hp'', hnd, hdom, hW'', -, he⟩ := h0
  have := removesCurls_of_isWordIn hnd hdom hW'' hWG1
  generalize (G 0).botWord = v at *
  generalize (G 0).topWord = w at *
  subst hbot htop
  exact ⟨W'', hp, hp'', he, this⟩

/-- **With the same end points, isotopy with free ends is isotopy with fixed ends**, for tangles in
boxes of the same size. -/
theorem fixedEndIsotopic_of_endPoints_eq {T T' : TangleB a c} (h : T.FreeEndIsotopic T')
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (he : range T.endPoint = range T'.endPoint) : T.FixedEndIsotopic T' := by
  obtain ⟨χ, hχ, -, -, hfix⟩ := h.exists_xShear_fixedEndIsotopic hw hh
  obtain ⟨σ, hσ⟩ := hfix.exists_perm_endPoint
  -- the shear permutes the end points on each line and so fixes them
  have hid (e : Fin a × Bool) :
      χ ((T.endPoint e).1, (T.endPoint e).2.2) = (T.endPoint e).1 := by
    refine FramedTangleB.apply_eq_self_of_strictMono_of_mapsTo
      (f := fun x => χ (x, (T.endPoint e).2.2)) (hχ.isIncrDiffeo _).strictMono
      (((Finset.univ.image T.endPoint).filter fun p => p.2.2 = (T.endPoint e).2.2).image
        fun p => p.1) (fun x hx => ?_) _ ?_
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨p, ⟨⟨e', rfl⟩, hz⟩, rfl⟩ := hx
      obtain ⟨e'', he''⟩ : xShearMap χ (T.endPoint e') ∈ range T.endPoint :=
        he ▸ ⟨(σ e'.1, e'.2), hσ e'⟩
      refine ⟨_, ⟨⟨e'', rfl⟩, he'' ▸ hz⟩, ?_⟩
      rw [he'', ← hz]
      rfl
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, ⟨⟨e, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨F, hF, h0, h1, harc⟩ := T.exists_isSmoothFamily_xShear hχ
  have hend (s : ℝ) (i : Fin a) (b : Bool) :
      (F s).arc i (if b then 1 else 0) = T.endPoint (i, b) := by
    have h2 : χ ((T.arc i (if b then 1 else 0)).1, (T.arc i (if b then 1 else 0)).2.2) =
        (T.arc i (if b then 1 else 0)).1 := hid (i, b)
    rw [harc, h2, sub_self, mul_zero, add_zero]
    rfl
  exact FixedEndIsotopic.trans ⟨F, hF, HasFixedEnds.of_forall
    (fun s i => (hend s i false).trans (hend 0 i false).symm)
    (fun s i => (hend s i true).trans (hend 0 i true).symm), h0, h1⟩ hfix

end RefinedNotions.TangleDiagrams
