import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CommonFrontier
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CurveWord
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Meaning
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.MiddleSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.TurnOver

/-!
# Two presentations of one side have Kirby equivalent layered links

The collars of two presentations of one side differ by a diffeomorphism `f` of the surfaces. It
carries the systems of the first to systems of the handlebodies of the second. A word at the upper
end corrects it to one which keeps both systems, so carries the layered link by an isotopy; the
word is removed at the upper end, and what is left is the class of the vertex of the lower system.

## Main definitions

* `CutVertex.IsNeutralChain`: joined by neutral steps.

## Main results

* `LayeredSetting.exists_upperWord`: the correcting word;
* `LayeredSetting.isKirbyEquivalent_of_presents`: the comparison, from the pieces it uses.
-/

noncomputable section

open Set Function Relation
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {F' : Type} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  {F'' : Type} [TopologicalSpace F''] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'']
  {n : ℕ}

namespace CutVertex

/-- Two systems are joined by neutral steps. -/
abbrev IsNeutralChain (x y : CutVertex n F) : Prop := ReflTransGen IsNeutralStep x y

namespace IsNeutralChain

variable {x y : CutVertex n F}

/-- An isotopy step is a chain. -/
theorem of_isotopyStep (h : x.IsIsotopyStep y) : x.IsNeutralChain y := .single (.inl h)

/-- Systems with the same curves are joined. -/
theorem of_range_eq (h : ∀ i, (x.curve i).range = (y.curve i).range) : x.IsNeutralChain y :=
  .of_isotopyStep (.of_range_eq (Equiv.refl _) h)

/-- Chains may be reversed. -/
protected theorem symm (h : x.IsNeutralChain y) : y.IsNeutralChain x :=
  Relation.ReflTransGen.mono (fun _ _ => IsNeutralStep.symm) _ _ h.swap

/-- Diffeomorphisms carry chains to chains. -/
protected theorem map (h : x.IsNeutralChain y) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') :
    (x.map φ).IsNeutralChain (y.map φ) :=
  h.lift (·.map φ) fun _ _ e => e.map φ

end IsNeutralChain

/-- The image of an image is the image under the composite. -/
theorem isNeutralChain_map_map (x : CutVertex n F) {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F'}
    {ψ : F' ≃ₘ⟮𝓡 2, 𝓡 2⟯ F''} {χ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F''} (h : ∀ p, ψ (φ p) = χ p) :
    ((x.map φ).map ψ).IsNeutralChain (x.map χ) :=
  .of_range_eq fun i => by
    simp only [range_map_curve, image_image]
    exact image_congr fun p _ => h p

/-- The image under a map fixing every point is the system. -/
theorem isNeutralChain_map_id (x : CutVertex n F) {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (h : ∀ p, φ p = p) :
    (x.map φ).IsNeutralChain x :=
  .of_range_eq fun i => by rw [range_map_curve, image_congr fun p _ => h p, image_id']

end CutVertex

/-- A diffeomorphism carries curves crossing once to curves crossing once, whatever their
parametrisation. -/
theorem SimpleClosedCurve.MeetsOnce.of_image [IsManifold (𝓡 2) ∞ F'] [T2Space F']
    {γ δ : SimpleClosedCurve (𝓡 2) F} (h : γ.MeetsOnce δ) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F')
    {γ' δ' : SimpleClosedCurve (𝓡 2) F'} (hγ : γ'.range = φ '' γ.range)
    (hδ : δ'.range = φ '' δ.range) : γ'.MeetsOnce δ' := by
  rw [← range_mapDiffeomorph] at hγ hδ
  refine ⟨(h.1.mapDiffeomorph φ).of_range_eq hγ hδ, ?_⟩
  rw [hγ, hδ, range_mapDiffeomorph, range_mapDiffeomorph, ← image_inter (f := ⇑φ) φ.injective]
  exact (ncard_image_of_injective _ φ.injective).trans h.2

namespace LayeredSetting

variable {g : ℕ}

/-- The image of a good word under an orientation-preserving diffeomorphism is good. -/
theorem IsGoodWord.map {s s' : LayeredSetting g} {w : List (SignedBand s.surface.carrier)}
    (h : s.IsGoodWord w) {φ : s.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ s'.surface.carrier}
    (hφ : IsOrientationPreserving s.surface.orientation s'.surface.orientation φ) :
    s'.IsGoodWord (w.map fun b => b.map φ) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  refine ⟨(h a ha).1.map hφ, ?_⟩
  rw [a.range_core_map, ← image_compl_eq (f := ⇑φ) φ.bijective]
  exact (h a ha).2.image φ φ.contMDiff.continuous.continuousOn

/-- A good word turned over is good for the turned setting. -/
theorem IsGoodWord.turnOver {s : LayeredSetting g} {w : List (SignedBand s.surface.carrier)}
    (h : s.IsGoodWord w) : s.turnOver.IsGoodWord (TwistWord.turnOver w) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact ⟨(h a (List.mem_reverse.1 ha)).1.flip,
    by rw [SignedBand.range_core_flip]; exact (h a (List.mem_reverse.1 ha)).2⟩

/-- Good words may be put in a row. -/
theorem IsGoodWord.append {s : LayeredSetting g} {v w : List (SignedBand s.surface.carrier)}
    (hv : s.IsGoodWord v) (hw : s.IsGoodWord w) : s.IsGoodWord (v ++ w) :=
  fun b hb => (List.mem_append.1 hb).elim (hv b) (hw b)

/-- A system dual to one of the handlebody of the upper system is reached from the lower system by
a good word which keeps that handlebody. -/
theorem exists_upperWord (s : LayeredSetting g)
    (dual : ∀ x : CutVertex g s.surface.carrier, (∀ i, (x.curve i).MeetsOnce (s.high.curve i)) →
      (∀ i j, i ≠ j → Disjoint (x.curve i).range (s.high.curve j).range) →
      ∃ u : List (SignedBand s.surface.carrier), s.IsGoodWord u ∧
        (s.low.map (TwistWord.toDiffeomorph u)).IsNeutralChain x ∧
        (s.high.map (TwistWord.toDiffeomorph u)).IsNeutralChain s.high)
    {x y : CutVertex g s.surface.carrier} (hy : y.IsNeutralChain s.high)
    (hm : ∀ i, (x.curve i).MeetsOnce (y.curve i))
    (hd : ∀ i j, i ≠ j → Disjoint (x.curve i).range (y.curve j).range) :
    ∃ z : List (SignedBand s.surface.carrier), s.IsGoodWord z ∧
      (s.low.map (TwistWord.toDiffeomorph z)).IsNeutralChain x ∧
      (s.high.map (TwistWord.toDiffeomorph z)).IsNeutralChain s.high := by
  have := s.connectedSpace
  obtain ⟨v, h, hv, hh, hvy⟩ :=
    exists_word_image_eq s.surface.orientation s.high.isCutSystem y.isCutSystem
  obtain ⟨k, hk⟩ := hh.isIsotopicToIdIn_univ.exists_diffeomorph
  subst hk
  set V := TwistWord.toDiffeomorph v
  set φ := V.trans k
  have hφy : ∀ i, φ '' (s.high.curve i).range = (y.curve i).range := fun i => by
    rw [← hvy i, image_image]
    rfl
  have hback : ∀ i, (s.high.curve i).range = φ.symm '' (y.curve i).range := fun i => by
    rw [← hφy i, image_image]
    simp only [Diffeomorph.symm_apply_apply, image_id']
  obtain ⟨u, hu, hul, huh⟩ := dual (x.map φ.symm)
    (fun i => (hm i).of_image φ.symm (x.range_map_curve _ i) (hback i))
    (fun i j hij => by
      rw [CutVertex.range_map_curve, hback j]
      exact disjoint_image_of_injective φ.symm.injective (hd i j hij))
  refine ⟨u ++ v, IsGoodWord.append hu hv, ?_, ?_⟩
  · refine (CutVertex.isNeutralChain_map_map s.low
      (fun p => (TwistWord.toDiffeomorph_append u v p).symm)).symm.trans
      ((CutVertex.IsNeutralChain.map hul V).trans
        (CutVertex.IsNeutralChain.of_isotopyStep ⟨k, Equiv.refl _, hh, fun i => ?_⟩))
    simp only [CutVertex.range_map_curve, image_image, Equiv.refl_apply]
    exact (image_congr fun p _ => φ.apply_symm_apply p).trans (image_id' _)
  · refine (CutVertex.isNeutralChain_map_map s.high
      (fun p => (TwistWord.toDiffeomorph_append u v p).symm)).symm.trans
      ((CutVertex.IsNeutralChain.map huh V).trans
        (.trans (CutVertex.IsNeutralChain.of_isotopyStep ⟨k, Equiv.refl _, hh, fun i => ?_⟩) hy))
    rw [CutVertex.range_map_curve, Equiv.refl_apply, hvy]

/-- Two presentations of one node have Kirby equivalent layered links, given: systems bounding
discs in one side of a middle surface are joined by neutral steps; dual systems of one upper
system differ by words keeping the upper handlebody; words with one vertex have one class at the
lower end; and a diffeomorphism keeping both handlebodies carries layered links to equivalent
ones. -/
theorem isKirbyEquivalent_of_presents
    (sameSide : ∀ (g : ℕ) (M : ClosedOrientedManifold 3) (N : SplittingNode M)
      (x y : CutVertex g N.middle.surface.carrier), N.genus = g →
      (BoundDisjointDiscsIn N.middle.lowSide
          (fun i => (fun p => N.middle.collar (p, 0)) '' (x.curve i).range) →
        BoundDisjointDiscsIn N.middle.lowSide
          (fun i => (fun p => N.middle.collar (p, 0)) '' (y.curve i).range) →
        x.IsNeutralChain y) ∧
      (BoundDisjointDiscsIn (closure N.middle.lowSide)ᶜ
          (fun i => (fun p => N.middle.collar (p, 0)) '' (x.curve i).range) →
        BoundDisjointDiscsIn (closure N.middle.lowSide)ᶜ
          (fun i => (fun p => N.middle.collar (p, 0)) '' (y.curve i).range) →
        x.IsNeutralChain y))
    (dual : ∀ (g : ℕ) (s : LayeredSetting g) (x : CutVertex g s.surface.carrier),
      (∀ i, (x.curve i).MeetsOnce (s.high.curve i)) →
      (∀ i j, i ≠ j → Disjoint (x.curve i).range (s.high.curve j).range) →
      ∃ u : List (SignedBand s.surface.carrier), s.IsGoodWord u ∧
        (s.low.map (TwistWord.toDiffeomorph u)).IsNeutralChain x ∧
        (s.high.map (TwistWord.toDiffeomorph u)).IsNeutralChain s.high)
    (lowerClass : ∀ (g : ℕ) (s : LayeredSetting g) (l l' v : List (SignedBand s.surface.carrier)),
      s.IsGoodWord l → s.IsGoodWord l' → s.IsGoodWord v →
      (s.low.map (TwistWord.toDiffeomorph l)).IsNeutralChain
        (s.low.map (TwistWord.toDiffeomorph l')) →
      s.collar.Equivalent (l ++ v) (l' ++ v))
    (extend : ∀ (g : ℕ) (s s' : LayeredSetting g)
      (φ : s.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ s'.surface.carrier),
      IsOrientationPreserving s.surface.orientation s'.surface.orientation φ →
      (s.low.map φ).IsNeutralChain s'.low → (s.high.map φ).IsNeutralChain s'.high →
      ∀ w : List (SignedBand s.surface.carrier), s.IsGoodWord w →
        (s.collar.layeredLink w).IsKirbyEquivalent
          (s'.collar.layeredLink (w.map fun b => b.map φ)))
    {M : ClosedOrientedManifold 3} {g : ℕ} {s s' : LayeredSetting g}
    {w : List (SignedBand s.surface.carrier)} {w' : List (SignedBand s'.surface.carrier)}
    {N : SplittingNode M} (hN : N.IsPresentedBy s w) (hN' : N.IsPresentedBy s' w') :
    (s.collar.layeredLink w).IsKirbyEquivalent (s'.collar.layeredLink w') := by
  have := s.connectedSpace
  have := s'.connectedSpace
  obtain ⟨hg, hw, C, hC, hCo, hClow, hChigh⟩ := hN
  obtain ⟨-, hw', C', hC', hC'o, hC'low, hC'high⟩ := hN'
  have := N.middle.connectedSpace
  obtain ⟨f, hf, hfC⟩ := hC.exists_levelDiffeomorph hC' hCo hC'o
  have hrim : ∀ S : Set s.surface.carrier,
      (fun p => C' (p, 0)) '' (f '' S) = (fun p => C (p, 0)) '' S := fun S => by
    rw [image_image]
    exact image_congr fun p _ => hfC p
  set W := TwistWord.toDiffeomorph w
  set W' := TwistWord.toDiffeomorph w'
  -- the systems of the first setting bound in the two sides of the middle surface
  obtain ⟨h, -, hhC⟩ := hC'.exists_levelDiffeomorph N.middle.isSideCollar hC'o
    N.middle.preservesOrientation
  have hmid : ∀ S : Set s'.surface.carrier,
      (fun p => N.middle.collar (p, 0)) '' (h '' S) = (fun p => C' (p, 0)) '' S := fun S => by
    rw [image_image]
    exact image_congr fun p _ => hhC p
  have hback : ∀ x y : CutVertex g s'.surface.carrier, (x.map h).IsNeutralChain (y.map h) →
      x.IsNeutralChain y := fun x y hxy => by
    have hid : ∀ z : CutVertex g s'.surface.carrier, ((z.map h).map h.symm).IsNeutralChain z :=
      fun z => .of_range_eq fun i => by
        simp only [CutVertex.range_map_curve, image_image, Diffeomorph.symm_apply_apply, image_id']
    exact ((hid x).symm.trans (hxy.map h.symm)).trans (hid y)
  have hlow : ((s.low.map W).map f).IsNeutralChain (s'.low.map W') :=
    hback _ _ ((sameSide g M N _ _ hg).1
      (by simpa only [CutVertex.range_map_curve, hmid, hrim] using hClow)
      (by simpa only [CutVertex.range_map_curve, hmid] using hC'low))
  have hhigh : (s.high.map f).IsNeutralChain s'.high :=
    hback _ _ ((sameSide g M N _ _ hg).2
      (by simpa only [CutVertex.range_map_curve, hmid, hrim] using hChigh)
      (by simpa only [CutVertex.range_map_curve, hmid] using hC'high))
  -- the correcting word
  obtain ⟨z, hz, hzl, hzh⟩ := s'.exists_upperWord (dual g s') hhigh
    (x := s.low.map f)
    (fun i => (s.meetsOnce i).of_image f (s.low.range_map_curve f i) (s.high.range_map_curve f i))
    (fun i j hij => by
      simp only [CutVertex.range_map_curve]
      exact disjoint_image_of_injective f.injective (s.disjoint i j hij))
  set Z := TwistWord.toDiffeomorph z
  set φ := f.trans Z.symm
  have hφZ : ∀ p, Z (φ p) = f p := fun p => Z.apply_symm_apply _
  have hφo : IsOrientationPreserving s.surface.orientation s'.surface.orientation φ :=
    IsOrientationPreserving.comp (g := Z.symm) (f := f)
      (TwistWord.isOrientationPreserving_toDiffeomorph _ z).symm_diffeomorph hf
      (Z.symm.mdifferentiable (by simp)) (f.mdifferentiable (by simp))
  have hφl : (s.low.map φ).IsNeutralChain s'.low :=
    ((CutVertex.isNeutralChain_map_map s.low (φ := f) (ψ := Z.symm) (χ := φ) 
      fun p => rfl).symm.trans
      (hzl.symm.map Z.symm)).trans
      ((CutVertex.isNeutralChain_map_map s'.low (χ := Diffeomorph.refl (𝓡 2) s'.surface.carrier ∞)
        fun p => Z.symm_apply_apply p).trans (CutVertex.isNeutralChain_map_id _ fun _ => rfl))
  have hφh : (s.high.map φ).IsNeutralChain s'.high :=
    ((CutVertex.isNeutralChain_map_map s.high (φ := f) (ψ := Z.symm) (χ := φ)
      fun p => rfl).symm.trans
      (CutVertex.IsNeutralChain.map (hhigh.trans hzh.symm) Z.symm)).trans
      ((CutVertex.isNeutralChain_map_map s'.high (χ := Diffeomorph.refl (𝓡 2) s'.surface.carrier ∞)
        fun p => Z.symm_apply_apply p).trans (CutVertex.isNeutralChain_map_id _ fun _ => rfl))
  set w₂ := w.map fun b => b.map φ
  have hw₂ : s'.IsGoodWord w₂ := hw.map hφo
  set W₂ := TwistWord.toDiffeomorph w₂
  -- the corrected word followed by the correcting one has the vertex of the second presentation
  have hvertex : (s'.low.map (TwistWord.toDiffeomorph (w₂ ++ z))).IsNeutralChain (s'.low.map W') :=
    (CutVertex.isNeutralChain_map_map s'.low (φ := W₂) (ψ := Z)
      fun p => (TwistWord.toDiffeomorph_append w₂ z p).symm).symm.trans
      ((((hφl.symm.map W₂).map Z).trans (CutVertex.IsNeutralChain.of_range_eq fun i => by
        simp only [CutVertex.range_map_curve, image_image]
        exact image_congr fun p _ => by rw [TwistWord.toDiffeomorph_map, hφZ])).trans hlow)
  have h₁ : s'.collar.Equivalent (w₂ ++ z) w' := by
    simpa using lowerClass g s' (w₂ ++ z) w' [] (hw₂.append hz) hw' (by simp [IsGoodWord]) hvertex
  -- the correcting word is removed at the upper end
  have h₂ : s'.collar.Equivalent (w₂ ++ z) w₂ := by
    rw [← s'.collar.equivalent_turnOver_iff, TwistWord.turnOver_append]
    refine lowerClass g s'.turnOver _ [] _ hz.turnOver (by simp [IsGoodWord]) hw₂.turnOver ?_
    refine .trans ?_ (CutVertex.isNeutralChain_map_id s'.high
      (φ := TwistWord.toDiffeomorph []) fun _ => rfl).symm
    refine .trans (CutVertex.IsNeutralChain.of_range_eq
      (y := s'.high.map Z.symm) fun i => ?_) ((hzh.symm.map Z.symm).trans ?_)
    · exact (CutVertex.range_map_curve _ _ i).trans
        ((image_congr fun p _ => TwistWord.toDiffeomorph_turnOver z p).trans
          (CutVertex.range_map_curve _ _ i).symm)
    · exact (CutVertex.isNeutralChain_map_map s'.high
        (χ := Diffeomorph.refl (𝓡 2) s'.surface.carrier ∞) fun p => Z.symm_apply_apply p).trans
        (CutVertex.isNeutralChain_map_id _ fun _ => rfl)
  exact .trans _ _ _ (extend g s s' φ hφo hφl hφh w hw) (.trans _ _ _ (.symm _ _ h₂) h₁)

end LayeredSetting

end Canon
