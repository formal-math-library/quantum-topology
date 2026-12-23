/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsTheory.LoopPosition.Iwasawa
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.GraphsLift
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.CoverReduction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DualNumbers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.OpenParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointCover

/-!
# Generic sections reduce bundles to parabolic subgroups

Let a bundle on a curve over an algebraically closed field have a section off finitely many points.
The section gives a reduction to every subgroup off these points.  If the subgroup is parabolic,
every loop of the group is a product of an arc and a loop of the subgroup, so the reduction extends
over the points, one after the other.

## Main results

* `SatakeTheory.CoarseFunctor.exists_reduction_of_loops`: for subgroups with this property.
* `SatakeTheory.CoarseFunctor.exists_reduction_of_section`: for subgroups of triangular matrices.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsSpectral (TorsorMapAlong)
open ClassicalLanglands.CurveBridge
open scoped LaurentSeries MonObj PowerSeries TensorProduct

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A map with values in an open factors through it. -/
theorem exists_lift_open {T W Y : Over (Spec (CommRingCat.of k))} (j : W ⟶ Y)
    [IsOpenImmersion j.left] (t : T ⟶ Y) (h : ∀ p, t.left p ∈ Set.range j.left) :
    ∃ l : T ⟶ W, l ≫ j = t := by
  have e := IsOpenImmersion.lift_fac j.left t.left (Set.range_subset_iff.2 h)
  exact ⟨Over.homMk (IsOpenImmersion.lift j.left t.left (Set.range_subset_iff.2 h))
    (by rw [← Over.w j, reassoc_of% e, Over.w]), Over.OverMorphism.ext e⟩

section Cover

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} (hV : IsAffineOpen V)
  {s : Γ(X.left, V)} (hs : IsCoordinate X.hom s)

section Algebra

variable {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

/-- The centre of the disc around a point. -/
theorem constant_pointCover_discι :
    testHom (R := .of k (R : Type u)⟦X⟧) (R' := R) (CommAlgCat.ofHom (constantAlgHom k R)) ≫
      (pointCover hx hV hs).discι = lift x (𝟙 _) := by
  obtain ⟨d, hd, h₁, h₂⟩ : ∃ d : testScheme (.of k (R : Type u)⟦X⟧) ⟶ X ⊗ testScheme R,
      d = (pointCover hx hV hs).discι ∧ d ≫ fst _ _ = discPoint hx hV hs ∧
        d ≫ snd _ _ = algHomEquivSpec (IsScalarTower.toAlgHom k R (R : Type u)⟦X⟧) :=
    ⟨_, rfl, pointCover_discι_fst hx hV hs, pointCover_discι_snd hx hV hs⟩
  let c : CommAlgCat.of k (R : Type u)⟦X⟧ ⟶ R := CommAlgCat.ofHom (constantAlgHom k R)
  refine Eq.trans (congrArg (testHom c ≫ ·) hd.symm) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, h₁, lift_fst]
    have hq : ⊤ ≤ (testHom c ≫ discPoint hx hV hs).left ⁻¹ᵁ V := fun p _ ↦
      le_preimage_discPoint hx hV hs
        (trivial : (testHom c).left p ∈ (⊤ : (testScheme _).left.Opens))
    refine eq_of_curveValue hV hq hx fun a ↦ ?_
    rw [← map_curveValue rfl (le_preimage_discPoint hx hV hs) hq a]
    exact constantCoeff_curveValue_discPoint hx hV hs a
  · rw [Category.assoc, h₂, lift_snd]
    refine (algHomEquivSpec_comp _ _).symm.trans (Eq.trans (congrArg algHomEquivSpec ?_)
      (algHomEquivSpec_id (k := k) (A := R)))
    exact AlgHom.ext fun a ↦ PowerSeries.constantCoeff_C a

/-- The open of the cover is the complement of the graph. -/
theorem mem_range_pointCover_offι (p : ↑(X ⊗ testScheme R).left) :
    p ∈ Set.range (pointCover hx hV hs).offι.left ↔
      p ∉ Set.range (lift x (𝟙 (testScheme R))).left := by
  refine (Set.ext_iff.1 (Scheme.Opens.range_ι (graphsComplementOpens _)) p).trans
    ((mem_graphsComplementOpens (PointFibre.pointTuple (onePoint x)) p).trans
      ⟨fun h ↦ h ⟨x, Finset.mem_singleton_self x⟩, fun h ⟨y, hy⟩ ↦ ?_⟩)
  have key : ∀ y, y = x → p ∉ Set.range (lift y (𝟙 (testScheme R))).left := fun _ e ↦ e ▸ h
  exact key y (Finset.mem_singleton.1 hy)

end Algebra

variable {F : Type u} [Field F] [Algebra k F] {x : testScheme (CommAlgCat.of k F) ⟶ X}
  (hx : ⊤ ≤ x.left ⁻¹ᵁ V)

/-- The disc around a point lies in every open that contains the point. -/
theorem left_pointCover_discι_mem {W : (X ⊗ testScheme (CommAlgCat.of k F)).left.Opens}
    (hW : ∀ t, (lift x (𝟙 (testScheme (CommAlgCat.of k F)))).left t ∈ W) (q : (discOver k F).left) :
    (pointCover hx hV hs).discι.left q ∈ W :=
  left_disc_mem (pointCover hx hV hs).discι (fun t ↦ (congrArg (fun f ↦ f.left t ∈ W)
    (constant_pointCover_discι hV hs hx)).mpr (hW t)) q

/-- The punctured disc around a point lies in the complement of finitely many points. -/
theorem exists_punctured_lift {J : Type u} [Fintype J]
    (z : J → (testScheme (CommAlgCat.of k F) ⟶ X)) :
    ∃ ε : puncturedDiscOver k F ⟶ graphsComplement z,
      ε ≫ graphsComplementι z = (pointCover hx hV hs).toOff ≫ (pointCover hx hV hs).offι := by
  refine exists_lift_graphsComplement _ fun p ↦ (mem_graphsComplementOpens z _).2 ?_
  let P := ((pointCover hx hV hs).toOff ≫ (pointCover hx hV hs).offι).left p
  have h₁ := (mem_range_pointCover_offι hV hs hx P).1 ⟨(pointCover hx hV hs).toOff.left p, rfl⟩
  have h₂ : P = (pointCover hx hV hs).discι.left ((pointCover hx hV hs).toDisc.left p) :=
    congrArg (fun f ↦ f.left p) (pointCover hx hV hs).isPullback.w
  rintro i ⟨a, ha⟩
  have h₃ : ∀ t, (lift x (𝟙 (testScheme (CommAlgCat.of k F)))).left t ∈
      graphsComplementOpens fun _ : PUnit.{u + 1} ↦ z i := by
    refine fun t ↦ (mem_graphsComplementOpens _ _).2 ?_
    rintro - ⟨b, hb⟩
    rw [Subsingleton.elim (α := Spec (.of F)) b a] at hb
    exact h₁ ⟨t, hb.symm.trans ha⟩
  have h₄ := left_pointCover_discι_mem hV hs hx h₃ ((pointCover hx hV hs).toDisc.left p)
  rw [← h₂, mem_graphsComplementOpens] at h₄
  exact h₄ ⟨⟩ ⟨a, ha⟩

end Cover

variable {F : Type u} [Field F] [Algebra k F] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}

section Sections

variable {Y : Over (Spec (CommRingCat.of k))}
  (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y)

/-- Torsors have frames on discs over algebraically closed fields. -/
theorem exists_disc_frame [CharZero k] [IsAlgClosed F] [Algebra.FiniteType k H]
    (d : (Spec (.of F⟦X⟧)).asOver (Spec (.of k)) ⟶ Y) :
    ∃ σ : (Spec (.of F⟦X⟧)).asOver (Spec (.of k)) ⟶ E.tot, σ ≫ E.proj = d := by
  obtain ⟨A, _, _, _, _, ρ, hρ, i, hi⟩ := (E.pullback d).exists_isModel
  have : Algebra.Smooth k H := smooth_of_finiteType_of_charZero k H
  have := hi.isTorsor.smooth
  have := hi.isTorsor.faithfullyFlat
  let _ : Algebra F⟦X⟧ F := PowerSeries.constantCoeff.toAlgebra
  have : Nontrivial (F ⊗[F⟦X⟧] A) := Module.FaithfullyFlat.rTensor_nontrivial F⟦X⟧ A F
  obtain ⟨z⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := F) (B := F ⊗[F⟦X⟧] A)
  obtain ⟨q, hq⟩ := PowerSeries.exists_map_comp (R := F) (R' := F) (z.toRingHom.comp
    (Algebra.TensorProduct.includeRight : A →ₐ[F⟦X⟧] F ⊗[F⟦X⟧] A).toRingHom) fun f ↦
      (congrArg z ((AlgHom.commutes (Algebra.TensorProduct.includeRight : A →ₐ[F⟦X⟧] _) f).trans
        (Algebra.TensorProduct.algebraMap_apply f))).trans (z.commutes (algebraMap F⟦X⟧ F f))
  have hq' (f : F⟦X⟧) : q (algebraMap F⟦X⟧ A f) = f := (hq f).trans (by simp)
  let σ : A →ₐ[k] F⟦X⟧ := { q with
    commutes' := fun c ↦ by
      rw [IsScalarTower.algebraMap_apply k F⟦X⟧ A]
      exact hq' _ }
  refine ⟨algHomEquivSpec σ ≫ i.inv ≫ E.pullbackFst d, ?_⟩
  rw [Category.assoc, Category.assoc, (E.isPullback_pullbackFst d).w, reassoc_of% hi.inv_proj,
    ← algHomEquivSpec_comp_assoc, show σ.comp (IsScalarTower.toAlgHom k F⟦X⟧ A) = AlgHom.id k F⟦X⟧
      from AlgHom.ext hq', algHomEquivSpec_id, Category.id_comp]

variable {E}

/-- A torsor with a section has a reduction with a section to every subgroup. -/
theorem exists_reduction_of_global_section [Algebra.FinitePresentation k H'] {s : Y ⟶ E.tot}
    (hs : s ≫ E.proj = 𝟙 Y) :
    ∃ (Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y) (w : TorsorMapAlong π Z E)
      (t : Y ⟶ Z.tot), t ≫ w.hom = s := by
  have := DiscCover.flat_hopfGroup (k := k) (H := H')
  have := DiscCover.locallyOfFinitePresentation_hopfGroup (k := k) (H := H')
  have := BorelTorus.isMonHom_algHomEquivSpec π
  let G := (Spec (.of H')).asOver (Spec (.of k))
  let q := algHomEquivSpec (π : H →ₐ[k] H')
  let m : Y ⊗ G ⟶ E.tot := lift (fst Y G ≫ s) (snd Y G ≫ q) ≫ E.act
  have h₁ : m ≫ E.proj = fst Y G := by
    rw [act_lift_proj, Category.assoc, hs, Category.comp_id]
  have h₂ : lift (fst (Y ⊗ G) G ≫ fst Y G) ((fst (Y ⊗ G) G ≫ snd Y G) * snd (Y ⊗ G) G) ≫ m =
      lift (fst (Y ⊗ G) G ≫ m) (snd (Y ⊗ G) G ≫ q) ≫ E.act := by
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, MonObj.mul_comp, E.action.act_mul,
      comp_lift_assoc, Category.assoc, Category.assoc]
  have h₃ : lift (𝟙 Y) 1 ≫ m = s := by
    rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, MonObj.one_comp, Category.id_comp,
      E.action.act_one_point]
  exact ⟨trivial G Y, ⟨m, h₁, h₂⟩, lift (𝟙 Y) 1, h₃⟩

end Sections

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] [IsAlgClosed F]

section Loops

variable [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k H']
  (hπ : ∀ g : puncturedDiscOver k F ⟶ (Spec (.of H)).asOver (Spec (.of k)),
    ∃ (b : puncturedDiscOver k F ⟶ (Spec (.of H')).asOver (Spec (.of k)))
      (a : discOver k F ⟶ (Spec (.of H)).asOver (Spec (.of k))),
      g * (b ≫ algHomEquivSpec (π : H →ₐ[k] H')) = puncturedDiscInclusion k F ≫ a)
  {J : Type u} [Fintype J] {z : J → (testScheme (CommAlgCat.of k F) ⟶ X)}
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (CommAlgCat.of k F))}
  {t : graphsComplement z ⟶ E.tot} (ht : t ≫ E.proj = graphsComplementι z)

include hπ ht

/-- A section off finitely many points gives a reduction on every open that contains their
complement. -/
theorem exists_reduction_on_open (D : Finset ↑(X ⊗ testScheme (CommAlgCat.of k F)).left) :
    (∀ p ∈ D, p ∉ graphsComplementOpens z) → ∀ {W : Over (Spec (CommRingCat.of k))}
      (j : W ⟶ X ⊗ testScheme (CommAlgCat.of k F)) [IsOpenImmersion j.left]
      (_ : ∀ p, p ∈ Set.range j.left ↔ p ∈ graphsComplementOpens z ∨ p ∈ D),
      ∃ (Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) W)
        (M : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) W) (e : MapOver j M E)
        (w : TorsorMapAlong π Z M) (τ : graphsComplement z ⟶ Z.tot), τ ≫ w.hom ≫ e.hom = t := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    intro _ W j _ hj
    obtain ⟨l, hl⟩ := exists_lift_open j (graphsComplementι z) fun p ↦ (hj _).2 (.inl p.2)
    obtain ⟨l', hl'⟩ := exists_lift_graphsComplement (x := z) j fun p ↦
      ((hj _).1 ⟨p, rfl⟩).resolve_right (Finset.notMem_empty _)
    obtain ⟨s, hs, hs'⟩ : ∃ s : W ⟶ (E.pullback j).tot, s ≫ E.pullbackFst j = l' ≫ t ∧
        s ≫ (E.pullback j).proj = 𝟙 W :=
      ⟨(E.isPullback_pullbackFst j).lift (l' ≫ t) (𝟙 W)
        (by rw [Category.assoc, ht, hl', Category.id_comp]), IsPullback.lift_fst _ _ _ _,
        IsPullback.lift_snd _ _ _ _⟩
    obtain ⟨Z, w, u, hu⟩ := exists_reduction_of_global_section (π := π) hs'
    have hll : l ≫ l' = 𝟙 _ :=
      graphsComplement.hom_ext (by rw [Category.assoc, hl', hl, Category.id_comp])
    refine ⟨Z, E.pullback j, .ofPullback E j, w, l ≫ u, ?_⟩
    rw [Category.assoc, reassoc_of% hu]
    exact (congrArg (l ≫ ·) hs).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ t) hll).trans (Category.id_comp _)))
  | insert x D hx ih =>
    intro hD W j _ hj
    have hx' := hD x (Finset.mem_insert_self _ _)
    obtain ⟨i, a, ha⟩ : ∃ i a, (lift (z i) (𝟙 (testScheme (CommAlgCat.of k F)))).left a = x := by
      rw [mem_graphsComplementOpens] at hx'
      push Not at hx'
      exact hx'
    have ha' (b) : (lift (z i) (𝟙 (testScheme (CommAlgCat.of k F)))).left b = x := by
      rw [Subsingleton.elim (α := Spec (.of F)) b a, ha]
    -- the disc around the point
    obtain ⟨V, hxV, hV, s, hs⟩ := exists_isCoordinate X.hom ((z i).left a)
    have hi : ⊤ ≤ (z i).left ⁻¹ᵁ V := fun b _ ↦ by
      rw [Subsingleton.elim (α := Spec (.of F)) b a]
      exact hxV
    obtain ⟨δ, hδ⟩ := exists_lift_open j (pointCover hi hV hs).discι
      (left_pointCover_discι_mem hV hs hi (W := j.left.opensRange) fun b ↦
        (hj _).2 (.inr (ha' b ▸ Finset.mem_insert_self _ _)))
    let C := (pointCover hi hV hs).restrict j hδ
    have : IsOpenImmersion C.offι.left := C.hasGlueCharts.1
    have : IsOpenImmersion (C.offι ≫ j).left := by
      rw [Over.comp_left]
      infer_instance
    have hr (p) : p ∈ Set.range (C.offι ≫ j).left ↔ p ∈ graphsComplementOpens z ∨ p ∈ D := by
      have h₁ : p ∈ Set.range (pointCover hi hV hs).offι.left ↔ p ≠ x :=
        (mem_range_pointCover_offι hV hs hi p).trans
          ⟨fun h h' ↦ h ⟨a, ha.trans h'.symm⟩, fun h ⟨b, hb⟩ ↦ h (hb.symm.trans (ha' b))⟩
      rw [DiscCover.mem_range_restrict_offι, h₁, hj, Finset.mem_insert]
      refine ⟨fun h ↦ h.2.imp_right fun h' ↦ h'.resolve_left h.1, fun h ↦ ⟨?_, h.imp_right .inr⟩⟩
      rintro rfl
      exact h.elim hx' hx
    -- the reduction off the point
    obtain ⟨Z₀, M₀, e₀, w₀, τ₀, hτ₀⟩ := ih (fun p hp ↦ hD p (Finset.mem_insert_of_mem hp))
      (C.offι ≫ j) hr
    obtain ⟨ε, hε⟩ := exists_punctured_lift hV hs hi z
    obtain ⟨σ, hσ⟩ := exists_disc_frame (E.pullback j) δ
    have : IsLocallyNoetherian (testScheme (CommAlgCat.of k F)).left :=
      inferInstanceAs (IsLocallyNoetherian (Spec (.of F)))
    have : IsLocallyNoetherian (X ⊗ testScheme (CommAlgCat.of k F)).left :=
      LocallyOfFiniteType.isLocallyNoetherian
        (Limits.pullback.snd X.hom (testScheme (CommAlgCat.of k F)).hom)
    have : CompactSpace W.left := QuasiCompact.compactSpace_of_compactSpace j.left
    have : Mono (C.offι ≫ j) := Over.mono_of_mono_left _
    obtain ⟨Z, m, w, hw⟩ := C.exists_reduction w₀ ((MapOver.ofPullback E j).lift e₀ C.offι rfl)
      (τ := ε ≫ τ₀) (by
        have h₁ : C.toOff ≫ C.offι ≫ j = ε ≫ graphsComplementι z := by
          rw [reassoc_of% C.isPullback.w]
          exact (congrArg ((pointCover hi hV hs).toDisc ≫ ·) hδ).trans
            ((pointCover hi hV hs).isPullback.w.symm.trans hε.symm)
        rw [← cancel_mono (C.offι ≫ j), h₁, ← ht, ← hτ₀, ← w₀.hom_proj]
        simp only [Category.assoc, e₀.isPullback.w]
        exact Category.assoc _ _ _) hσ hπ
    refine ⟨Z, E.pullback j, .ofPullback E j, w, τ₀ ≫ m.hom, ?_⟩
    rw [Category.assoc, reassoc_of% hw, MapOver.lift_hom_fst, hτ₀]

/-- **A section off finitely many points reduces a bundle to a subgroup** if every loop of the group
is a product of an arc and a loop of the subgroup. -/
theorem exists_reduction_of_loops :
    ∃ (Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
        (X ⊗ testScheme (CommAlgCat.of k F))) (w : TorsorMapAlong π Z E)
      (τ : graphsComplement z ⟶ Z.tot), τ ≫ w.hom = t := by
  let Y := X ⊗ testScheme (CommAlgCat.of k F)
  have : IsOpenImmersion (𝟙 Y : Y ⟶ Y).left := by
    rw [Over.id_left]
    infer_instance
  obtain ⟨Z, M, e, w, τ, hτ⟩ := exists_reduction_on_open hπ ht
    (finite_setOf_notMem_graphsComplementOpens z).toFinset
    (fun p hp ↦ (Set.Finite.mem_toFinset _).1 hp) (𝟙 _) fun p ↦
      iff_of_true ⟨p, rfl⟩ ((em _).imp_right (Set.Finite.mem_toFinset _).2)
  refine ⟨Z, ⟨w.hom ≫ e.hom, ?_, ?_⟩, τ, hτ⟩
  · rw [Category.assoc, e.isPullback.w, Category.comp_id, w.hom_proj]
  · rw [reassoc_of% w.act_hom, e.act_hom, comp_lift_assoc]
    simp

end Loops

variable {I Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] {D : CellDatum k H I Λ Λ'} {n : ℕ}
  (V : WeightRep D.torus n) {b : D.P.Base} [Finite I] [D.P.IsReduced] [Module.Finite ℤ Λ] {r : Λ'}
  (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r)
  (hπ : ∀ g : H →ₐ[k] F⸨X⸩, (∀ i j, V.exps r i < V.exps r j → g (V.c i j) = 0) →
    ∃ p : H' →ₐ[k] F⸨X⸩, p.comp (π : H →ₐ[k] H') = g)

include V hr hπ

omit [IsAlgClosed k] [IsAlgClosed F] in
/-- Every loop is a product of an arc and a loop of a subgroup that contains the triangular
loops. -/
theorem exists_loop_mul_eq (g : puncturedDiscOver k F ⟶ (Spec (.of H)).asOver (Spec (.of k))) :
    ∃ (b : puncturedDiscOver k F ⟶ (Spec (.of H')).asOver (Spec (.of k)))
      (a : discOver k F ⟶ (Spec (.of H)).asOver (Spec (.of k))),
      g * (b ≫ algHomEquivSpec (π : H →ₐ[k] H')) = puncturedDiscInclusion k F ≫ a := by
  obtain ⟨g, rfl⟩ := (groupPoint_bijective (H := H) (CommAlgCat.of k F⸨X⸩)).2 g
  obtain ⟨p, a, h, hp⟩ := V.exists_mul_eq_toLoopGroup b hr g
  obtain ⟨p', hp'⟩ := hπ p.toAlgHom hp
  refine ⟨algHomEquivSpec p', groupPoint (A := CommAlgCat.of k F⟦X⟧) a, ?_⟩
  have h₁ : algHomEquivSpec p' ≫ algHomEquivSpec (π : H →ₐ[k] H') =
      groupPoint (A := CommAlgCat.of k F⸨X⸩) p :=
    (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec hp')
  exact (congrArg (groupPoint g * ·) h₁).trans ((groupPoint_mul _ _).symm.trans
    ((congrArg groupPoint h).trans (testHom_groupPoint (CommAlgCat.ofHom
      (LaurentSeries.ofPowerSeriesAlgHom k F)) a).symm))

/-- **A section off finitely many points reduces a bundle to a parabolic subgroup**, given by
triangular matrices. -/
theorem exists_reduction_of_section [Algebra.FiniteType k H] [Algebra.FiniteType k H'] {J : Type u}
    [Fintype J] {z : J → (testScheme (CommAlgCat.of k F) ⟶ X)}
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (CommAlgCat.of k F))}
    {t : graphsComplement z ⟶ E.tot} (ht : t ≫ E.proj = graphsComplementι z) :
    ∃ (Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
        (X ⊗ testScheme (CommAlgCat.of k F))) (w : TorsorMapAlong π Z E)
      (τ : graphsComplement z ⟶ Z.tot), τ ≫ w.hom = t :=
  have : Algebra.FinitePresentation k H := .of_finiteType.1 ‹_›
  have : Algebra.FinitePresentation k H' := .of_finiteType.1 ‹_›
  exists_reduction_of_loops (exists_loop_mul_eq V hr hπ) ht

end SatakeTheory.CoarseFunctor

end
