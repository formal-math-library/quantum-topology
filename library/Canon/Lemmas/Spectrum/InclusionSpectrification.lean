/-
The spectrification of an inclusion prespectrum as a colimit.
-/
import Canon.Lemmas.Spectrum.InclusionPrespectrum
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The spectrification of an inclusion prespectrum

On a universe, the spectrification of a prespectrum `D` whose spaces are `T₁` and whose adjoint
structure maps are closed embeddings has the unions of the loop spaces `Ω^{W − V} (D W)` as
underlying sets.  Compact subsets lie in one of these.

## Main results

* `CoordinateFree.Prespectrum.IsInclusion.isClosedEmbedding_toSpectrification`: the unit is a
  closed embedding at every level.
* `CoordinateFree.Prespectrum.IsInclusion.exists_loop_of_compactSpace`: a map from a compact space
  is given by a family of loops on a space of `D`.
-/

universe u

open CategoryTheory OnePoint Topology Set

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- An indexing set in a universe has a cofinal sequence. -/
theorem IndexingSet.exists_cofinal [IsUniverse U] (A : IndexingSet U) :
    ∃ S : ℕ → A, (∀ ⦃m n⦄, m ≤ n → (S m).1 ≤ (S n).1) ∧ ∀ W : A, ∃ n, W.1 ≤ (S n).1 := by
  let b := Module.Free.chooseBasis ℝ U
  obtain ⟨e⟩ : Nonempty (ℕ ≃ Module.Free.ChooseBasisIndex ℝ U) := by
    refine Cardinal.lift_mk_eq'.1 ?_
    rw [← Module.Free.rank_eq_card_chooseBasisIndex, IsUniverse.rank_eq_aleph0]
    simp
  let F (n : ℕ) : Submodule ℝ U := Submodule.span ℝ ((fun i => b (e i)) '' Iio n)
  have hF (n : ℕ) : FiniteDimensional ℝ (F n) :=
    FiniteDimensional.span_of_finite ℝ ((finite_Iio n).image _)
  have hmono : Monotone F := fun m n h => Submodule.span_mono (image_mono (Iio_subset_Iio h))
  have htop : ⨆ n, F n = ⊤ := by
    refine top_le_iff.1 (b.span_eq.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_iSup_of_mem (e.symm i + 1) (Submodule.subset_span ⟨e.symm i, ?_, ?_⟩)
    · exact Nat.lt_succ_self _
    · simp
  choose T hT hle using fun (W : A) (n : ℕ) => A.exists_le (W.1 ⊔ F n) inferInstance
  let S (n : ℕ) : A := n.rec (Classical.choice ⟨_, (A.exists_le ⊥ inferInstance).choose_spec.1⟩)
    fun n W => ⟨T W n, hT W n⟩
  have hS : ∀ n, (S n).1 ≤ (S (n + 1)).1 := fun n => le_sup_left.trans (hle (S n) n)
  refine ⟨S, fun m n h => monotone_nat_of_le_succ (f := fun n => (S n).1) hS h, fun W => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le _ _).1
    ((Submodule.fg_iff_compact W.1).1 (Module.Finite.iff_fg.1 inferInstance)) (range F)
    (range_nonempty F) (directedOn_range.2 hmono.directed_le)
    (by rw [sSup_range, htop]; exact le_top)
  exact ⟨n + 1, hn.trans (le_sup_right.trans (hle (S n) n))⟩

namespace Prespectrum

variable {A : IndexingSet U}

section Desc

variable {D : Prespectrum.{u, u} A} {Z : Spectrum.{u, u} A} (g : D ⟶ Z.obj)

/-- The image of a loop under a map of prespectra. -/
def mapLoop (V : Submodule ℝ U) (W : A) : C(D.Loop V W, Z.obj.Loop V W) :=
  ContinuousMap.BasedMap.postcomp (g.map W) (g.map_base W)

theorem mapLoop_push {V : Submodule ℝ U} (W W' : Above A V) (h : W ≤ W') (φ : D.Loop V W.1) :
    mapLoop g V W'.1 (D.push W W' h φ) = Z.obj.push W W' h (mapLoop g V W.1 φ) :=
  Z.obj.loop_ext h fun a b => (congrArg (g.map W'.1) (D.push_join W W' h φ a b)).trans <|
    (g.map_structureMap W.1 W'.1 h _).trans
      (Z.obj.push_join W W' h (mapLoop g V W.1 φ) a b).symm

/-- The point of `Z` at the level `V` given by a loop on a space of `D`. -/
def descLoop {V : A} (X : Above A V.1) : C(D.Loop V.1 X.1, Z.obj.space V) :=
  ⟨fun φ => (Z.property V X.1 X.2).homeomorph.symm (mapLoop g V.1 X.1 φ),
    (Homeomorph.continuous _).comp (mapLoop g V.1 X.1).continuous⟩

theorem adjoint_descLoop {V : A} (X : Above A V.1) (φ : D.Loop V.1 X.1) :
    Z.obj.adjoint V X.1 X.2 (descLoop g X φ) = mapLoop g V.1 X.1 φ :=
  (Z.property V X.1 X.2).homeomorph.apply_symm_apply _

theorem descLoop_eq_iff {V : A} (X : Above A V.1) {φ : D.Loop V.1 X.1} {z : Z.obj.space V} :
    descLoop g X φ = z ↔ mapLoop g V.1 X.1 φ = Z.obj.adjoint V X.1 X.2 z := by
  rw [← adjoint_descLoop]
  exact (Z.property V X.1 X.2).injective.eq_iff.symm

theorem descLoop_push {V : A} (X X' : Above A V.1) (h : X ≤ X') (φ : D.Loop V.1 X.1) :
    descLoop g X φ = descLoop g X' (D.push X X' h φ) := by
  refine ((descLoop_eq_iff g X').2 ?_).symm
  rw [mapLoop_push, ← adjoint_descLoop, push_adjoint]

/-- The map from the colimit of the loop spaces to a spectrum. -/
def loopColimitDesc : D.loopColimit ⟶ Z.obj where
  map V := ⟨DirectLimit.lift (F := fun W : Above A V.1 => D.Loop V.1 W.1) (D.push · · ·)
      (fun X φ => descLoop g X φ) (descLoop_push g),
    D.continuous_of_ofLoop fun X => (descLoop g X).continuous⟩
  map_base V := by
    refine (descLoop_eq_iff g ⟨V, le_rfl⟩).2 ((Subtype.ext (ContinuousMap.ext fun _ =>
      g.map_base V)).trans (Z.obj.adjoint_base V V le_rfl).symm)
  map_structureMap V W h p := by
    obtain ⟨x, a⟩ := p
    obtain ⟨Y, φ, rfl⟩ := D.exists_ofLoop h x
    have e := D.slideMap_ofLoop h Y φ a
    refine (congrArg (DirectLimit.lift (F := fun W' : Above A W.1 => D.Loop W.1 W'.1) (D.push · · ·)
      (fun X φ => descLoop g X φ) (descLoop_push g)) e).trans ?_
    refine (descLoop_eq_iff g Y).2 (Subtype.ext (ContinuousMap.ext fun b => ?_))
    refine (congrArg (fun ψ : Z.obj.Loop V.1 Y.1 => ψ.1 (join (complementAdd h Y.2) (a, b)))
      (adjoint_descLoop g (Y.restrict h) φ)).symm.trans ?_
    exact (Z.obj.structureMap_join V W Y.1 h Y.2 _ a b).symm

theorem toLoopColimit_desc : D.toLoopColimit ≫ loopColimitDesc g = g :=
  Hom.ext <| funext fun V => ContinuousMap.ext fun x => (descLoop_eq_iff g ⟨V, le_rfl⟩).2 <|
    Subtype.ext <| ContinuousMap.ext fun a => g.map_structureMap V V le_rfl (x, a)

/-- Maps from the colimit of the loop spaces to a spectrum are equal when they agree on `D`. -/
theorem saturation_hom_ext {f f' : D.loopColimit.saturation ⟶ Z.obj}
    (h : D.toLoopColimit ≫ D.loopColimit.toSaturation ≫ f =
      D.toLoopColimit ≫ D.loopColimit.toSaturation ≫ f') : f = f' := by
  refine Hom.ext <| funext fun V => ContinuousMap.ext fun x => ?_
  obtain ⟨X, φ, rfl⟩ := D.exists_ofLoop (V := V.1) (W := V) le_rfl x
  refine (Z.property V X.1 X.2).injective (Subtype.ext (ContinuousMap.ext fun a => ?_))
  have e (k : D.loopColimit.saturation ⟶ Z.obj) :
      Z.obj.structureMap V X.1 X.2 (k.map V (D.ofLoop X φ), a) = k.map X.1 (D.point X.1 (φ.1 a)) :=
    (k.map_structureMap V X.1 X.2 (D.ofLoop X φ, a)).symm.trans
      (congrArg (k.map X.1) (D.slideMap_ofLoop_self X φ a))
  exact (e f).trans ((congrArg (fun k : D ⟶ Z.obj => k.map X.1 (φ.1 a)) h).trans (e f').symm)

end Desc

namespace IsInclusion

variable {D : Prespectrum.{u, u} A} (hD : D.IsInclusion)
  {S : ℕ → A} (hS : ∀ ⦃m n⦄, m ≤ n → (S m).1 ≤ (S n).1) (hS' : ∀ W : A, ∃ n, W.1 ≤ (S n).1)

/-- The colimit of the loop spaces, as a spectrum. -/
def colimitSpectrum : Spectrum.{u, u} A := ⟨_, hD.isSpectrum_saturation hS hS'⟩

/-- The map from a prespectrum to the colimit of the loop spaces. -/
def toColimitSpectrum : D ⟶ (hD.colimitSpectrum hS hS').obj :=
  D.toLoopColimit ≫ D.loopColimit.toSaturation

/-- The map from the colimit of the loop spaces to the spectrification. -/
def colimitSpectrumDesc : hD.colimitSpectrum hS hS' ⟶ spectrification D :=
  ObjectProperty.homMk <| saturationDesc
    (fun V W h => ((spectrification D).property V W h).isInducing)
    (loopColimitDesc (toSpectrification D))

theorem toColimitSpectrum_desc :
    hD.toColimitSpectrum hS hS' ≫ (hD.colimitSpectrumDesc hS hS').hom = toSpectrification D :=
  toLoopColimit_desc (toSpectrification D)

/-- The spectrification of an inclusion prespectrum is the colimit of the loop spaces. -/
def spectrificationIso : spectrification D ≅ hD.colimitSpectrum hS hS' where
  hom := descend (hD.toColimitSpectrum hS hS')
  inv := hD.colimitSpectrumDesc hS hS'
  hom_inv_id := spectrification_hom_ext <|
    (congrArg (· ≫ (hD.colimitSpectrumDesc hS hS').hom)
      (toSpectrification_descend (hD.toColimitSpectrum hS hS'))).trans
      (hD.toColimitSpectrum_desc hS hS')
  inv_hom_id := ObjectProperty.hom_ext _ <| saturation_hom_ext (Z := hD.colimitSpectrum hS hS') <|
    (congrArg (· ≫ (descend (hD.toColimitSpectrum hS hS')).hom)
      (hD.toColimitSpectrum_desc hS hS')).trans
      (toSpectrification_descend (hD.toColimitSpectrum hS hS'))

/-- The levels of the spectrification are those of the colimit. -/
def levelHomeomorph (V : A) :
    (hD.colimitSpectrum hS hS').obj.space V ≃ₜ (spectrification D).obj.space V where
  toFun := (hD.spectrificationIso hS hS').inv.hom.map V
  invFun := (hD.spectrificationIso hS hS').hom.hom.map V
  left_inv x := congrArg (fun f : hD.colimitSpectrum hS hS' ⟶ _ => f.hom.map V x)
    (hD.spectrificationIso hS hS').inv_hom_id
  right_inv x := congrArg (fun f : spectrification D ⟶ _ => f.hom.map V x)
    (hD.spectrificationIso hS hS').hom_inv_id
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

/-- The point of the spectrification given by a loop. -/
theorem adjoint_levelHomeomorph {V : A} (X : Above A V.1) (φ : D.Loop V.1 X.1) :
    (spectrification D).obj.adjoint V X.1 X.2 (hD.levelHomeomorph hS hS' V
      (D.loopColimit.toSaturation.map V (D.ofLoop X φ))) =
        mapLoop (toSpectrification D) V.1 X.1 φ :=
  adjoint_descLoop (toSpectrification D) X φ

include hD

/-- On a universe, the unit from an inclusion prespectrum to its spectrification is a closed
embedding at every level. -/
theorem isClosedEmbedding_toSpectrification [IsUniverse U] (V : A) :
    IsClosedEmbedding ((toSpectrification D).map V) := by
  obtain ⟨S, hS, hS'⟩ := A.exists_cofinal
  have e : (toSpectrification D).map V = hD.levelHomeomorph hS hS' V ∘
      ((D.loopColimit.toSaturation.map V).comp (D.ofLoop ⟨V, le_rfl⟩) ∘ D.adjoint V V le_rfl) :=
    congrArg (fun f : D ⟶ (spectrification D).obj => ⇑(f.map V))
      (hD.toColimitSpectrum_desc hS hS').symm
  rw [e]
  exact (Homeomorph.isClosedEmbedding _).comp
    ((hD.isClosedEmbedding_ofLoop hS hS' _).comp (hD.isClosedEmbedding V V le_rfl))

/-- On a universe, a map from a compact space to the spectrification of an inclusion prespectrum is
given by a continuous family of loops on one of the spaces of the prespectrum, above any given
one. -/
theorem exists_loop_of_compactSpace [IsUniverse U] {V : A} {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (f : C(K, (spectrification D).obj.space V)) {W : A} (h : V.1 ≤ W.1) :
    ∃ (X : Above A W.1) (g : C(K, D.Loop V.1 X.1)), ∀ k,
      (spectrification D).obj.adjoint V X.1 (h.trans X.2) (f k) =
        mapLoop (toSpectrification D) V.1 X.1 (g k) := by
  obtain ⟨S, hS, hS'⟩ := A.exists_cofinal
  let f' : C(K, D.loopColimit.saturation.space V) :=
    ⟨fun k => (hD.levelHomeomorph hS hS' V).symm (f k),
      (Homeomorph.continuous _).comp f.continuous⟩
  obtain ⟨Y, hY⟩ := hD.exists_range_subset hS hS' f'
  obtain ⟨X, hX⟩ := exists_above Y.1 W
  let j := (D.loopColimit.toSaturation.map V).comp (D.ofLoop (X.restrict h))
  have hj : IsClosedEmbedding j := hD.isClosedEmbedding_ofLoop hS hS' (X.restrict h)
  have hr (k : K) : ∃ φ, j φ = f' k := by
    obtain ⟨φ, hφ⟩ := hY ⟨k, rfl⟩
    exact ⟨D.push Y (X.restrict h) hX φ, (congrArg (D.loopColimit.toSaturation.map V)
      (D.ofLoop_push Y (X.restrict h) hX φ)).trans hφ⟩
  choose g hg using hr
  have hgc : Continuous g := hj.isEmbedding.continuous_iff.2 <| by
    rw [show j ∘ g = f' from funext hg]
    exact f'.continuous
  refine ⟨X, ⟨g, hgc⟩, fun k => ?_⟩
  refine Eq.trans (congrArg _ ?_) (hD.adjoint_levelHomeomorph hS hS' (X.restrict h) (g k))
  exact ((hD.levelHomeomorph hS hS' V).apply_symm_apply (f k)).symm.trans
    (congrArg (hD.levelHomeomorph hS hS' V) (hg k).symm)

end IsInclusion

end Prespectrum

end CoordinateFree
