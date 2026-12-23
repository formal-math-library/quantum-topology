/-
The components of two surfaces glued to a third one agree in either order.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairAssociativity
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereHom

/-!
# Components of three surfaces in a star

Two surfaces `C` and `A` are glued to two points of a third surface `B`.  In a functor whose
exchange of two summands exchanges the factors the iterated components of the two orders agree
after the exchange of the first two factors.

## Main results

* `FarTopology.ConformalBlocks.leftComm_unionIso`: the exchange of the first two of three
  summands exchanges the factors.
* `FarTopology.ConformalBlocks.pairComponent_leftComm_of_doubleCut`: the two iterated components.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface AlgebraicTopology Set
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

/-- The exchange of the first two of three marked surfaces. -/
theorem exists_markedDiffeo_leftExchange (A C B : MarkedSurface) :
    ∃ τ : Morphism.MarkedDiffeo (A.union (C.union B)) (C.union (A.union B)),
      (∀ x, τ.1 (Sum.inl x) = Sum.inr (Sum.inl x)) ∧
        (∀ y, τ.1 (Sum.inr (Sum.inl y)) = Sum.inl y) ∧
          ∀ z, τ.1 (Sum.inr (Sum.inr z)) = Sum.inr (Sum.inr z) := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := Comparison.exists_markedDiffeo_exchange A C
  refine ⟨Morphism.MarkedDiffeo.trans (Morphism.MarkedDiffeo.trans
      (⟨(ClosedOrientedManifold.sumAssoc _ _ _).symm, (isMarkedDiffeo_sumAssoc A C B).symm⟩ :
        Morphism.MarkedDiffeo (A.union (C.union B)) ((A.union C).union B))
      (φ.sum ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl B⟩))
    (⟨ClosedOrientedManifold.sumAssoc _ _ _, isMarkedDiffeo_sumAssoc C A B⟩ :
      Morphism.MarkedDiffeo ((C.union A).union B) (C.union (A.union B))),
    fun x => ?_, fun y => ?_, fun z => rfl⟩
  · exact congrArg (fun w => Equiv.sumAssoc _ _ _ (Sum.inl w)) (hφ₁ x)
  · exact congrArg (fun w => Equiv.sumAssoc _ _ _ (Sum.inl w)) (hφ₂ y)

variable {Λ : Type} [LabelSet Λ] [Finite Λ]

/-- **The exchange of the first two of three summands exchanges the factors.** -/
theorem leftComm_unionIso {U : BordismB.ModularFunctor Λ} (hU : HasSymmetricUnion U)
    (A C B : Labeled Λ)
    [Subsingleton (singularCohomologyB ℤ A.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ C.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ B.toMarkedSurface.surface.carrier ℤ 1)]
    (τ : Morphism.MarkedDiffeo (A.sum (C.sum B)).toMarkedSurface
      (C.sum (A.sum B)).toMarkedSurface)
    (h₁ : ∀ x, τ.1 (Sum.inl x) = Sum.inr (Sum.inl x))
    (h₂ : ∀ y, τ.1 (Sum.inr (Sum.inl y)) = Sum.inl y)
    (h₃ : ∀ z, τ.1 (Sum.inr (Sum.inr z)) = Sum.inr (Sum.inr z))
    (T : A.sum (C.sum B) ⟶ C.sum (A.sum B)) (hT : T.toMorphism = ⟨Quot.mk _ τ, 0⟩)
    (x : U.obj (A.sum (C.sum B))) :
    TensorProduct.leftComm ℂ _ _ _ (TensorProduct.map LinearMap.id (U.unionIso C B).toLinearMap
        (U.unionIso A (C.sum B) x)) =
      TensorProduct.map LinearMap.id (U.unionIso A B).toLinearMap
        (U.unionIso C (A.sum B) (U.map T x)) := by
  obtain ⟨φ, hφ₁, hφ₂⟩ :=
    Comparison.exists_markedDiffeo_exchange A.toMarkedSurface C.toMarkedSurface
  let sw : A.sum C ⟶ C.sum A := ⟨⟨Quot.mk _ φ, 0⟩, Morphism.preservesLabels_of_mk φ rfl (by
    rintro ⟨(u | u), hu⟩
    · exact congrArg (C.sum A).label (Subtype.ext (hφ₁ u) : _ =
        sumInr C.toMarkedSurface A.toMarkedSurface ⟨u, Finset.inl_mem_disjSum.1 hu⟩)
    · exact congrArg (C.sum A).label (Subtype.ext (hφ₂ u) : _ =
        sumInl C.toMarkedSurface A.toMarkedSurface ⟨u, Finset.inr_mem_disjSum.1 hu⟩))⟩
  let g : (A.sum C).sum B ⟶ (C.sum A).sum B := ⟨_, preservesLabels_sum sw (𝟙 B)⟩
  obtain ⟨y, rfl⟩ := (bijective_map U (Labeled.sumAssoc A C B)).surjective x
  have e : U.map T (U.map (Labeled.sumAssoc A C B) y) =
      U.map (Labeled.sumAssoc C A B) (U.map g y) := by
    refine (map_comp_apply U _ _ _).symm.trans ((map_congr_toMorphism ?_ _).trans
      (map_comp_apply U _ _ _))
    have := subsingleton_cohomology_union A.toMarkedSurface B.toMarkedSurface
    have : Subsingleton
        (singularCohomologyB ℤ (C.sum (A.sum B)).toMarkedSurface.surface.carrier ℤ 1) :=
      subsingleton_cohomology_union C.toMarkedSurface
        (A.toMarkedSurface.union B.toMarkedSurface)
    show T.toMorphism.comp (Labeled.sumAssoc A C B).toMorphism =
      (Labeled.sumAssoc C A B).toMorphism.comp g.toMorphism
    rw [hT]
    refine Morphism.ext (congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext ?_)))
      ((Morphism.comp_weight_of_subsingleton _ _).trans (Eq.trans (by rfl)
        (Morphism.comp_weight_of_subsingleton (Labeled.sumAssoc C A B).toMorphism
          g.toMorphism).symm))
    rintro ((u | u) | u)
    · exact (h₁ u).trans (congrArg (fun w => Equiv.sumAssoc _ _ _ (Sum.inl w)) (hφ₁ u)).symm
    · exact (h₂ u).trans (congrArg (fun w => Equiv.sumAssoc _ _ _ (Sum.inl w)) (hφ₂ u)).symm
    · exact h₃ u
  have key : ∀ w : (U.obj A ⊗[ℂ] U.obj C) ⊗[ℂ] U.obj B,
      TensorProduct.leftComm ℂ _ _ _ (TensorProduct.assoc ℂ _ _ _ w) =
        TensorProduct.assoc ℂ _ _ _ (TensorProduct.map
          (TensorProduct.comm ℂ (U.obj A) (U.obj C)).toLinearMap LinearMap.id w) := fun w => by
    induction w with
    | zero => simp
    | tmul u v =>
      induction u with
      | zero => simp
      | tmul u₁ u₂ => simp
      | add u₁ u₂ h h' => simp only [TensorProduct.add_tmul, map_add, h, h']
    | add u v h h' => simp only [map_add, h, h']
  have hsw : (U.unionIso C A).toLinearMap ∘ₗ (U.map sw).hom.hom =
      (TensorProduct.comm ℂ (U.obj A) (U.obj C)).toLinearMap ∘ₗ (U.unionIso A C).toLinearMap :=
    LinearMap.ext fun v => hU A C sw φ rfl hφ₁ hφ₂ v
  rw [e, ← U.unionIso_assoc, ← U.unionIso_assoc, key, U.unionIso_map sw (𝟙 B) g rfl, U.map_id]
  refine congrArg (TensorProduct.assoc ℂ _ _ _) ((TensorProduct.map_map _ _ _ _ _).trans
    (Eq.trans ?_ (TensorProduct.map_map _ _ _ _ _).symm))
  exact LinearMap.congr_fun (congrArg (fun m => TensorProduct.map m _) hsw).symm _

section Star

variable {C A B CB AB Z : Labeled Λ} {p : C.toMarkedSurface.points}
  {a : A.toMarkedSurface.points} {i b : B.toMarkedSurface.points}
  {b' : CB.toMarkedSurface.points} {i' : AB.toMarkedSurface.points}
  {c₁ : _} {G : (C.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ p) (sumInr _ _ i) c₁ CB.toMarkedSurface}
  {d : _} {H : (A.toMarkedSurface.union B.toMarkedSurface).Glueing
    (sumInl _ _ a) (sumInr _ _ b) d AB.toMarkedSurface}
  {c₂ : _} {G' : (C.toMarkedSurface.union AB.toMarkedSurface).Glueing
    (sumInl _ _ p) (sumInr _ _ i') c₂ Z.toMarkedSurface}
  {d₁ : _} {H' : (A.toMarkedSurface.union CB.toMarkedSurface).Glueing
    (sumInl _ _ a) (sumInr _ _ b') d₁ Z.toMarkedSurface}

/-- **The iterated components of a star agree**, for glueings whose collapses agree wherever the
first order of collapsing is defined. -/
theorem pairComponent_leftComm_of_doubleCut
    [Subsingleton (singularCohomologyB ℤ C.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ A.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ B.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ AB.toMarkedSurface.surface.carrier ℤ 1)]
    [Subsingleton (singularCohomologyB ℤ CB.toMarkedSurface.surface.carrier ℤ 1)]
    (h : IsPairLabelling G) (k : IsPairLabelling H) (h' : IsPairLabelling G')
    (k' : IsPairLabelling H') (hb' : G.collapse b' = Sum.inr b.1)
    (hi' : H.collapse i' = Sum.inr i.1)
    (hcomm : ∀ y ∉ range H'.seam, H'.collapse y ∉ Sum.inr '' range G.seam →
      Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
          (Sum.map id G.collapse (H'.collapse y)) =
        Sum.map id H.collapse (G'.collapse y))
    (U : BordismB.ModularFunctor Λ) (hU : HasSymmetricUnion U) (z : U.obj Z) :
    TensorProduct.leftComm ℂ _ _ _ (TensorProduct.map LinearMap.id (pairComponent U h)
        (pairComponent U k' z)) =
      TensorProduct.map LinearMap.id (pairComponent U k) (pairComponent U h' z) := by
  have := subsingleton_cohomology_union A.toMarkedSurface CB.toMarkedSurface
  have := subsingleton_cohomology_union A.toMarkedSurface B.toMarkedSurface
  have := subsingleton_cohomology_union C.toMarkedSurface
    (A.toMarkedSurface.union B.toMarkedSurface)
  obtain ⟨_, G₁', hG₁'⟩ := exists_glueing_union_right (T := A.toMarkedSurface) G
  obtain ⟨_, G₂, hG₂⟩ := exists_glueing_union_right (T := C.toMarkedSurface) H
  obtain ⟨τ, hτ₁, hτ₂, hτ₃⟩ :=
    exists_markedDiffeo_leftExchange A.toMarkedSurface C.toMarkedSurface B.toMarkedSurface
  obtain ⟨p₀, q₀, _, G₁, hp₀, hq₀, hG₁⟩ := exists_glueing_of_source_markedDiffeo G₁' τ
  obtain rfl : p₀ = sumInl _ _ p := Subtype.ext (hp₀.symm.trans (hτ₂ _))
  obtain rfl : q₀ = sumInr _ _ (sumInr _ _ i) := Subtype.ext (hq₀.symm.trans (hτ₃ _))
  have hτ : ∀ w, τ.1 w = Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) w :=
    fun w => by rcases w with u | u | u; exacts [hτ₁ u, hτ₂ u, hτ₃ u]
  set μ := C.label p
  set ν := A.label a
  set l := Z.label
  let j₁ : Labeled.mk _ (H'.label l ν) ⟶ A.sum CB := idHom (funext k')
  let j₂ : Labeled.mk _ (G'.label l μ) ⟶ C.sum AB := idHom (funext h')
  rw [pairComponent_eq_of_eq k' rfl j₁ rfl, pairComponent_eq_of_eq h' rfl j₂ rfl]
  set t₁ := U.glueIso H' l z ν
  set t₂ := U.glueIso G' l z μ
  obtain ⟨E₁, hE₁, e₁⟩ := map_pairComponent_unionIso_right h G₁' hG₁' (U.map j₁ t₁)
  obtain ⟨E₂, hE₂, e₂⟩ := map_pairComponent_unionIso_right k G₂ hG₂ (U.map j₂ t₂)
  obtain ⟨j₂', hj₂', e₂'⟩ := glueIso_map_idHom (V := U) G₂ j₂ rfl ν t₂
  -- the first two surfaces exchanged
  have hglued : G₁.IsGluedMorphism G₁' ⟨Quot.mk _ ⟨τ.1.symm, τ.2.symm⟩, 0⟩ j₁.toMorphism :=
    ⟨rfl, ⟨τ.1.symm, τ.2.symm⟩, ⟨_, Morphism.isMarkedDiffeo_refl _⟩, rfl, rfl,
      τ.1.injective ((τ.1.apply_symm_apply _).trans (hτ₂ _).symm),
      τ.1.injective ((τ.1.apply_symm_apply _).trans (hτ₃ _).symm), fun w _ => ((congrArg τ.1.symm
        (hG₁ w)).trans (τ.1.symm_apply_apply _)).symm⟩
  let F : ∀ μ, Labeled.mk _ (G₁.label (H'.label l ν) μ) ⟶
      Labeled.mk _ (G₁'.label (A.sum CB).label μ) := fun μ =>
    ⟨⟨Quot.mk _ ⟨τ.1.symm, τ.2.symm⟩, 0⟩,
      preservesLabels_of_isGluedMorphism hglued j₁.preservesLabels μ⟩
  have e₁' : U.glueIso G₁' (A.sum CB).label (U.map j₁ t₁) μ =
      U.map (F μ) (U.glueIso G₁ (H'.label l ν) t₁ μ) :=
    U.glueIso_map G₁ G₁' _ _ j₁ F (fun _ => hglued) t₁ μ
  let T : A.sum (C.sum B) ⟶ C.sum (A.sum B) := ⟨⟨Quot.mk _ τ, 0⟩,
    Morphism.preservesLabels_of_mk τ rfl (by
      rintro ⟨(u | u | u), hu⟩
      · exact congrArg (C.sum (A.sum B)).label (Subtype.ext (hτ₁ u) : _ =
          sumInr _ _ (sumInl _ _ ⟨u, Finset.inl_mem_disjSum.1 hu⟩))
      · exact congrArg (C.sum (A.sum B)).label (Subtype.ext (hτ₂ u) : _ =
          sumInl _ _ ⟨u, Finset.inl_mem_disjSum.1 (Finset.inr_mem_disjSum.1 hu)⟩)
      · exact congrArg (C.sum (A.sum B)).label (Subtype.ext (hτ₃ u) : _ = sumInr _ _
          (sumInr _ _ ⟨u, Finset.inr_mem_disjSum.1 (Finset.inr_mem_disjSum.1 hu)⟩)))⟩
  -- the two orders of glueing
  have ha : G₁.collapse (sumInl _ _ a).1 = (sumInr _ _ (sumInl _ _ a)).1 :=
    (hG₁ _).trans ((congrArg τ.1 (hG₁' _)).trans (hτ₁ _))
  have hb : G₁.collapse (sumInr _ _ b').1 = (sumInr _ _ (sumInr _ _ b)).1 :=
    (hG₁ _).trans ((congrArg τ.1 ((hG₁' (Sum.inr b'.1)).trans (congrArg Sum.inr hb'))).trans
      (hτ₃ _))
  have hp : G₂.collapse (sumInl _ _ p).1 = (sumInl _ _ p).1 := hG₂ _
  have hq : G₂.collapse (sumInr _ _ i').1 = (sumInr _ _ (sumInr _ _ i)).1 :=
    (hG₂ _).trans (congrArg Sum.inr hi')
  have hG : ∀ y ∉ range H'.seam, H'.collapse y ∉ range G₁.seam →
      G₁.collapse (H'.collapse y) = G₂.collapse (G'.collapse y) := fun y hy hy' => by
    refine ((hG₁ _).trans ((congrArg τ.1 (hG₁' _)).trans ((hτ _).trans ?_))).trans (hG₂ _).symm
    refine hcomm y hy fun ⟨u, hu, e⟩ => hy' ?_
    refine (G₁.mem_range_seam_iff _).2 ((hG₁ _).trans ((congrArg τ.1 (hG₁' _)).trans ?_))
    rw [← e]
    exact (congrArg (fun v => τ.1 (Sum.inr v)) ((G.mem_range_seam_iff u).1 hu)).trans (hτ₂ _)
  have hlab := label_label_eq_of_doubleCut G₁ H' G₂ G' ha hb hp hq hG l
  let ι : ∀ μ ν, Labeled.mk _ (G₁.label (H'.label l ν) μ) ⟶
      Labeled.mk _ (G₂.label (G'.label l μ) ν) := fun μ ν => idHom (funext (hlab μ ν))
  have hc : U.map (ι μ ν) (U.glueIso G₁ (H'.label l ν) t₁ μ) =
      U.glueIso G₂ (G'.label l μ) t₂ ν :=
    U.glueIso_comm G₁ H' G₂ G' l ι (fun _ _ => rfl) ha hb hp hq hG z μ ν
  rw [e₁, e₂, leftComm_unionIso hU A C B τ hτ₁ hτ₂ hτ₃ T rfl]
  refine congrArg (fun w => TensorProduct.map LinearMap.id (U.unionIso A B).toLinearMap
    (U.unionIso C (A.sum B) w)) ?_
  refine (congrArg (fun w => U.map T (U.map E₁ w)) e₁').trans ?_
  refine Eq.trans ?_ (congrArg (fun w => U.map E₂ w)
    (e₂'.trans (congrArg (fun w => U.map j₂' w) hc.symm))).symm
  refine (congrArg (fun w => U.map T w) (map_comp_apply U _ _ _).symm).trans
    ((map_comp_apply U _ _ _).symm.trans ?_)
  refine Eq.trans ?_ ((congrArg (fun w => U.map E₂ w) (map_comp_apply U _ _ _)).symm.trans
    (map_comp_apply U _ _ _).symm).symm
  refine map_congr_toMorphism ?_ _
  show Morphism.comp ⟨Quot.mk _ τ, 0⟩
      (E₁.toMorphism.comp ⟨Quot.mk _ ⟨τ.1.symm, τ.2.symm⟩, 0⟩) =
    E₂.toMorphism.comp (j₂'.toMorphism.comp (Morphism.id _))
  rw [hE₁, hE₂, hj₂']
  refine Eq.trans ?_ ((congrArg _ (Morphism.comp_id _)).trans (Morphism.comp_id _)).symm
  refine (congrArg _ (Morphism.id_comp _)).trans ?_
  exact Morphism.ext (congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun w =>
    τ.1.apply_symm_apply w))) (Morphism.comp_weight_of_subsingleton _ _)

end Star

end FarTopology.ConformalBlocks
