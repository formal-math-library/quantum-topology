import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.LanglandsSpectral.LS.GroupResidueDuality
import Canon.Lemmas.MainEquivalence.OpenCell.ReductionDegrees
import Canon.Lemmas.MainEquivalence.OpenCell.RootWeights
import Canon.Lemmas.MainEquivalence.Parabolic.Groups
import Canon.Lemmas.MainEquivalence.Reducible.ScalarRepresentations
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.Lemmas.StatementNotions.InducedBundle.AssociatedBundle

/-!
# Degrees of a Borel and a Levi reduction of one bundle

Let a bundle for a reductive group on a curve have a reduction to a Borel subgroup and one to a Levi
subgroup.  The determinant of the lowest part of a representation is a line on the second
reduction.  Its degree is at most that of the line of a sum of weights on the first, and this sum
differs from the sum of the lowest weights by roots of the parabolic subgroup.

## Main results

* `SatakeTheory.MainEquivalence.exists_columnMinor_degree_le`: the degrees on one fibre.
* `SatakeTheory.MainEquivalence.exists_finset_degree_le`: the degrees.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus SatakeTheory.Parabolic
  PositiveGradedBialgebra LanglandsSpectral LanglandsTheory.BunPicard
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver isMonHom_algHomEquivSpec

/-- The degree of the line of a representation on the inverse image of a torsor. -/
theorem hasLineDegree_pullback {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L]
    {Y Y' : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor ((Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of k))) Y}
    {u : Y' ⟶ Y} {W W' : FDComod.{u, u} k L} (e : W ≅ W') {K : Type u} [Field K]
    {q : Y'.left ⟶ Spec (CommRingCat.of K)} {c : ℤ}
    (h : Scheme.Modules.HasLineDegree q ((Scheme.Modules.pullback u.left).obj
      (Q.associatedBundle W)) c) :
    Scheme.Modules.HasLineDegree q ((Q.pullback u).associatedBundle W') c := by
  have := isIso_pullbackComparison (SchemeTorsor.MapOver.ofPullback Q u) W
  exact (h.of_iso (asIso (pullbackComparison (SchemeTorsor.MapOver.ofPullback Q u) W))).of_iso
    ((associatedBundleFunctor Y'.hom (Q.pullback u).proj.left (Q.pullback u).schemeAct
      (Q.pullback u).schemeAct_proj).mapIso e)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **Degrees on one fibre**: a minor of the position of a Levi reduction with respect to a Borel
reduction bounds the degree of a line. -/
theorem exists_columnMinor_degree_le (hH : IsReductive k H) (P : BorelTorus k H Λ) {l : Λ →+ ℤ}
    {r : ℕ} (V : WeightRep P.torus r) (e : ℤ)
    {W : FDComod k (H ⧸ fixedIdeal (innerAction P.torus) l)} (hW₁ : Module.finrank k W = 1)
    (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] Ideal.Quotient.mk _ (V.lowFunction l e))
    {S : Over (Spec (CommRingCat.of k))}
    {E : SchemeTorsor P.ambientGroup (X ⊗ S)} {B : SchemeTorsor P.borelGroup (X ⊗ S)}
    {F : SchemeTorsor P.torusGroup (X ⊗ S)}
    {Q : SchemeTorsor (_root_.MainEquivalence.leviGroup (innerAction P.torus) l) (X ⊗ S)}
    {j : B.tot ⟶ E.tot} (hj : InducesGroupTorsor (𝟙 _) B E j)
    {t : B.tot ⟶ F.tot} (ht : InducesTorusTorsor (𝟙 _) B F t)
    {i : Q.tot ⟶ E.tot} (hi : i ≫ E.proj = Q.proj)
    (hi' : Q.act ≫ i = lift (fst _ _ ≫ i) (snd _ _ ≫
      _root_.MainEquivalence.leviToParabolic (innerAction P.torus) l ≫
        _root_.MainEquivalence.parabolicInclusion (innerAction P.torus) l) ≫ E.act)
    {K : Type u} [Field K] (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    (s : Over.mk b ⟶ S) {δ : Λ → ℤ}
    (hδ : ∀ χ, Scheme.Modules.HasLineDegree (snd X (Over.mk b)).left
      ((Scheme.Modules.pullback (X ◁ s).left).obj
        (F.associatedBundle (FDComod.character k χ))) (δ χ)) {q : ℤ}
    (hq : Scheme.Modules.HasLineDegree (snd X (Over.mk b)).left
      ((Scheme.Modules.pullback (X ◁ s).left).obj (Q.associatedBundle W)) q) :
    ∃ f : V.LowIndex l e → Fin r, (∃ (O : Type u) (_ : CommRing O) (_ : Algebra k O)
      (g : Points k H O), V.columnMinor f g ≠ 0) ∧ q ≤ δ (∑ i, V.χ (f i)) := by
  classical
  obtain ⟨π', hπ', ⟨e'⟩⟩ := W.exists_iso_restrict_character hW₁ hW
  let π := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) l)
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  have ht' := (inducesTorusTorsor_iff hinj hρ).1 ht
  have hπ : _root_.MainEquivalence.leviToParabolic (innerAction P.torus) l ≫
      _root_.MainEquivalence.parabolicInclusion (innerAction P.torus) l =
        algHomEquivSpec (π : H →ₐ[k] H ⧸ fixedIdeal (innerAction P.torus) l) := by
    rw [_root_.MainEquivalence.leviToParabolic, _root_.MainEquivalence.parabolicInclusion,
      ← algHomEquivSpec_comp]
    rfl
  -- the inverse images on the fibre
  let wB : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) B E :=
    ⟨j, hj.comp_proj.trans (Category.comp_id _), hj.equivariant⟩
  let wF : TorsorMapAlong ρ B F := ⟨t, ht'.1.trans (Category.comp_id _), ht'.2⟩
  let wQ : TorsorMapAlong π Q E := ⟨i, hi, by rw [hi', hπ]⟩
  let u := X ◁ s
  let Q' := Q.pullback u
  let F' := inducedAlong (algHomEquivSpec (π' : AddMonoidAlgebra k (ULift.{u} ℤ) →ₐ[k] _)) Q'
  let v : (X ⊗ Over.mk b).left ⟶ Spec (CommRingCat.of K) := (snd X (Over.mk b)).left
  have hv : IsProper v := inferInstanceAs (IsProper (Limits.pullback.snd X.hom b))
  have : (X ⊗ Over.mk b).left.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from v]; infer_instance⟩
  have : CompactSpace (X ⊗ Over.mk b).left := QuasiCompact.compactSpace_of_compactSpace v
  obtain ⟨e''⟩ := StatementNotions.nonempty_associatedBundle_inducedAlong π' Q'
    (FDComod.character k (⟨1⟩ : ULift.{u} ℤ))
  have hc := (hasLineDegree_pullback e'.symm hq).of_iso e''.symm
  obtain ⟨_, _, -, -⟩ := hq
  obtain ⟨f, hf, hle, -⟩ := V.exists_minor_degree_le hH (Y := X ⊗ Over.mk b) (l := l) (e := e)
    (B := B.pullback u) (E := E.pullback u) (F := F.pullback u) (Q := Q') (F' := F')
    (j := (wB.pullback u).hom) (t := (wF.pullback u).hom) (r := (wQ.pullback u).hom)
    (d := toInducedAlong _ Q') (π := π) (π' := π') (ν := ⟨1⟩)
    ⟨(wB.pullback u).hom_proj.trans (Category.comp_id _).symm, (wB.pullback u).act_hom⟩
    ((inducesTorusTorsor_iff hinj hρ).2
      ⟨(wF.pullback u).hom_proj.trans (Category.comp_id _).symm, (wF.pullback u).act_hom⟩)
    (wQ.pullback u).hom_proj (toInducedAlong_proj _ _) (wQ.pullback u).act_hom
    (act_toInducedAlong _ _) (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2
      (attractorIdeal_neg_le_fixedIdeal _ _ ha)) hπ' v hc
    fun χ => hasLineDegree_pullback (Iso.refl _) (hδ χ)
  exact ⟨f, hf, hle⟩

/-- **Degrees of a Borel and a Levi reduction** of one bundle: the determinant of the lowest part of
a representation has on the Levi reduction at most the degree that some weight in its cone has on
the Borel reduction. -/
theorem exists_finset_degree_le (hH : IsReductive k H) (P : BorelTorus k H Λ) {l : Λ →+ ℤ}
    (hl : P.IsDominant l) {r : ℕ} (V : WeightRep P.torus r) (e : ℤ)
    {W : FDComod k (H ⧸ fixedIdeal (innerAction P.torus) l)} (hW₁ : Module.finrank k W = 1)
    (hW : ∀ w : W, W.coact w = w ⊗ₜ[k] Ideal.Quotient.mk _
      ((Matrix.of V.c).toSquareBlockProp fun i => l (V.χ i) < e).det)
    {A : CommAlgCat.{u} k} [Nontrivial A]
    {E : SchemeTorsor P.ambientGroup (X ⊗ (algSpec (CommRingCat.of k)).obj (op A))}
    {B : SchemeTorsor P.borelGroup (X ⊗ (algSpec (CommRingCat.of k)).obj (op A))}
    {F : SchemeTorsor P.torusGroup (X ⊗ (algSpec (CommRingCat.of k)).obj (op A))}
    {Q : SchemeTorsor (_root_.MainEquivalence.leviGroup (innerAction P.torus) l)
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op A))}
    {j : B.tot ⟶ E.tot} (hj : InducesGroupTorsor (𝟙 _) B E j)
    {t : B.tot ⟶ F.tot} (ht : InducesTorusTorsor (𝟙 _) B F t)
    {i : Q.tot ⟶ E.tot} (hi : i ≫ E.proj = Q.proj)
    (hi' : Q.act ≫ i = lift (fst _ _ ≫ i) (snd _ _ ≫
      _root_.MainEquivalence.leviToParabolic (innerAction P.torus) l ≫
        _root_.MainEquivalence.parabolicInclusion (innerAction P.torus) l) ≫ E.act)
    {d : Λ →+ ℤ} (hd : ∀ χ, HasFibreDegree (F.associatedBundle (FDComod.character k χ)) (d χ))
    {q : ℤ} (hq : HasFibreDegree (Q.associatedBundle W) q) :
    ∃ I : Finset (Fin r), I.card = (Finset.univ.filter fun i => l (V.χ i) < e).card ∧
      ∑ i ∈ I, V.χ i - ∑ i with l (V.χ i) < e, V.χ i ∈
        AddSubmonoid.closure {α ∈ P.positiveRoots | 0 < l α} ∧ q ≤ ∑ i ∈ I, d (V.χ i) := by
  classical
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field m
  let s := (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)).op
  obtain ⟨f, ⟨O, _, _, g, hg⟩, hf⟩ := exists_columnMinor_degree_le hH P V e hW₁ hW hj ht hi hi'
    (K := A ⧸ m) _ s (δ := d) (fun χ => hd χ _ _ s) (hq _ _ s)
  have hinj := V.injective_of_columnMinor_ne_zero hg
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_subtype]
  · rw [Finset.sum_image hinj.injOn, Finset.sum_subtype (p := fun i => l (V.χ i) < e) _ (by simp)]
    exact V.sum_sub_mem_closure_of_columnMinor_ne_zero hH hl hg
  · rw [Finset.sum_image hinj.injOn, ← map_sum]
    exact hf

end SatakeTheory.MainEquivalence

end
