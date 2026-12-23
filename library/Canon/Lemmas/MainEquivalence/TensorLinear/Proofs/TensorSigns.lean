import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CompactSmooth
import Canon.Lemmas.DerivedGeometry.NegatedSheaves.LoopAction
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemePerfect
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.PartLoops
import Canon.Lemmas.MainEquivalence.Isogeny.EdgeValues
import Canon.Lemmas.MainEquivalence.TensorLinear.KernelTensor
import Canon.Lemmas.SatakeTheory.Existence.SectionTensor
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.TensorColimits

/-!
# Tensor products and negation

A tensor product of modules over a dg algebra is additive in each factor: the negation of one factor
is the negation of the product.  So tensoring a family on correspondences with a section keeps the
sections that are negated at given loops, if the section is constant along these loops.

## Main results

* `SatakeTheory.MainEquivalence.exists_isPointwiseTensorOf_member`: tensor products in a family are
  those of its members.
* `SatakeTheory.MainEquivalence.isNegationEdge_tensor`: negation on one factor.
* `SatakeTheory.MainEquivalence.hasEdgeValues_tensorSection`: families on correspondences.
-/

universe u w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.PointwiseTensor LanglandsSpectral LanglandsTheory
  LanglandsTheory.FamilyTransform MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

section Fibre

variable {B E L : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {v : B _⦋0⦌} {z : L ⟶ Limits.pullback p p}
  (hz : z ≫ pairsProj p = SSet.const (v, NFin.pt.{w} 1))

/-- The underlying objects of the member of a family at a vertex. -/
abbrev memberInclusion (p : E ⟶ B ⊗ NFin.{w}) (v : B _⦋0⦌) :
    (underlying (familyFibreProj p v) : SSet.{w}) ⟶ E :=
  (underlying (familyFibreProj p v)).ι ≫ (fibre (p ≫ fst B NFin.{w}) v).ι

/-- They lie over the vertex. -/
theorem memberInclusion_comp (p : E ⟶ B ⊗ NFin.{w}) (v : B _⦋0⦌) :
    memberInclusion p v ≫ p = SSet.const (v, NFin.pt.{w} 1) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (fibre_ι_comp (p ≫ fst B NFin.{w}) v)).trans
      ((SSet.comp_const _ _).trans rfl)
  · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (fibre_ι_comp (familyFibreProj p v) (NFin.pt 1)).trans rfl

/-- A map over the vertex is one to the underlying objects of the member there. -/
theorem exists_comp_memberInclusion {f : L ⟶ E} (hf : f ≫ p = SSet.const (v, NFin.pt.{w} 1)) :
    ∃ g : L ⟶ (underlying (familyFibreProj p v) : SSet.{w}), g ≫ memberInclusion p v = f := by
  have h₀ : f ≫ p ≫ fst B NFin.{w} = SSet.const v :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans (SSet.const_comp _ _))
  have h₁ : Subcomplex.lift f (range_le_fibre _ _ _ h₀) ≫ familyFibreProj p v =
      SSet.const (NFin.pt.{w} 1) := (Subcomplex.lift_ι_assoc _ _ _).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans (SSet.const_comp _ _)))
  exact ⟨Subcomplex.lift _ (range_le_fibre _ _ _ h₁),
    (Subcomplex.lift_ι_assoc _ _ _).trans (Subcomplex.lift_ι _ _)⟩

include hz in
/-- An operation on the values of pairs at one vertex. -/
theorem exists_transformation_member {α : double.{w} ⟶ 𝟭 FinPtd.{w}}
    {d₀ d₁ : Limits.pullback p p ⟶ E} {d : Limits.pullback p p ⊗ Δ[1] ⟶ E}
    (hd : IsOperation p (pairsProj p) α d₀ d₁ d)
    {x : L ⟶ (fibre (p ≫ fst B NFin.{w}) v : SSet.{w})} (hx : x ≫ (fibre _ _).ι = z ≫ d₀)
    {y : L ⟶ (underlying (familyFibreProj p v) : SSet.{w})}
    (hy : y ≫ memberInclusion p v = z ≫ d₁) :
    ∃ H : L ⊗ Δ[1] ⟶ (fibre (p ≫ fst B NFin.{w}) v : SSet.{w}), ι₀ ≫ H = x ∧
      ι₁ ≫ H = y ≫ (underlying (familyFibreProj p v)).ι ∧
      IsCoCartesianTransformation (familyFibreProj p v)
        (ComposableArrows.mk₁ (α.app (FinPtd.of.{w} 1))) H := by
  have h := hd.precomp z
  have h₁ : (z ▷ Δ[1] ≫ d) ≫ p ≫ fst B NFin.{w} = SSet.const v := by
    rw [← Category.assoc, h.comp_family, operationMap, lift_fst, hz]
    exact (congrArg (fst L Δ[1] ≫ ·) (SSet.const_comp _ _)).trans (SSet.comp_const _ _)
  have h₂ : (z ▷ Δ[1] ≫ d) ≫ p ≫ snd B NFin.{w} =
      snd L Δ[1] ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (α.app (FinPtd.of.{w} 1))) := by
    rw [← Category.assoc, h.comp_family, operationMap, lift_snd, hz]
    exact (congrArg (· ▷ Δ[1] ≫ nerveHomotopy α) (SSet.const_comp _ _)).trans
      (const_whiskerRight_nerveHomotopy α (FinPtd.of.{w} 1) L)
  refine ⟨Subcomplex.lift (z ▷ Δ[1] ≫ d) (range_le_fibre _ _ _ h₁), ?_, ?_, ?_, fun l => ?_⟩
  · rw [← cancel_mono (fibre (p ≫ fst B NFin.{w}) v).ι, Category.assoc, Subcomplex.lift_ι, h.start,
      hx]
  · rw [← cancel_mono (fibre (p ≫ fst B NFin.{w}) v).ι, Category.assoc, Subcomplex.lift_ι, h.finish,
      Category.assoc, hy]
  · exact (Subcomplex.lift_ι_assoc _ _ _).trans h₂
  · refine IsCoCartesianEdge.of_isPullback (isPullback_familyFibre p v) ?_
    refine (congrArg (IsCoCartesianEdge p) ?_).mp (h.component l)
    rw [← SSet.yonedaEquiv_comp]
    exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _))).symm

include hz in
/-- **The pointwise tensor product at a vertex** is that of the member there. -/
theorem exists_isPointwiseTensorOf_member (τ : PointwiseTensor p)
    {s t u : L ⟶ (underlying (familyFibreProj p v) : SSet.{w})}
    (hs : s ≫ memberInclusion p v = z ≫ pullback.fst p p)
    (ht : t ≫ memberInclusion p v = z ≫ pullback.snd p p)
    (hu : u ≫ memberInclusion p v = z ≫ τ.map) :
    ∃ x r b, IsPointwiseTensorOf (familyFibreProj p v) ![s, t] x r u b := by
  have h₀ : (z ≫ τ.pair) ≫ p ≫ fst B NFin.{w} = SSet.const v := by
    rw [← Category.assoc, Category.assoc z, τ.isOperation_first.start_comp, ← Category.assoc z, hz,
      Category.assoc]
    exact (congrArg (_ ≫ ·) (whiskerLeft_fst _ _)).trans (SSet.const_comp _ _)
  obtain ⟨x, hx⟩ : ∃ x : L ⟶ (fibre (p ≫ fst B NFin.{w}) v : SSet.{w}),
      x ≫ (fibre _ _).ι = z ≫ τ.pair :=
    ⟨Subcomplex.lift _ (range_le_fibre _ _ _ h₀), Subcomplex.lift_ι _ _⟩
  obtain ⟨r₀, h₀₀, h₀₁, h₀c⟩ := exists_transformation_member hz τ.isOperation_first hx hs
  obtain ⟨r₁, h₁₀, h₁₁, h₁c⟩ := exists_transformation_member hz τ.isOperation_second hx ht
  obtain ⟨b, hb₀, hb₁, hbc⟩ := exists_transformation_member hz τ.isOperation_product hx hu
  have hf : (fold.{w}.app (FinPtd.of 1) : double.obj (FinPtd.of.{w} 1) ⟶ _) = FinPtd.fold.{w} 2 :=
    funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  have key : ∀ {α : double.{w} ⟶ 𝟭 FinPtd.{w}} {f : FinPtd.of.{w} 2 ⟶ FinPtd.of.{w} 1}
      {H : L ⊗ Δ[1] ⟶ (fibre (p ≫ fst B NFin.{w}) v : SSet.{w})}, α.app (FinPtd.of.{w} 1) = f →
      IsCoCartesianTransformation (familyFibreProj p v)
          (ComposableArrows.mk₁ (α.app (FinPtd.of.{w} 1))) H →
        IsCoCartesianTransformation (familyFibreProj p v) (nerve.edgeMk f).edge H := by
    rintro α f H rfl h
    exact h
  have hb := key hf hbc
  refine ⟨x, ![r₀, r₁], b, ⟨?_, Fin.forall_fin_two.2 ⟨h₀₀, h₁₀⟩, Fin.forall_fin_two.2 ⟨h₀₁, h₁₁⟩,
    Fin.forall_fin_two.2 ⟨key (copy_app_one 0) h₀c, key (copy_app_one 1) h₁c⟩⟩,
      ⟨hb₀, hb₁, hb.1⟩, hb⟩
  rw [← h₀₀, Category.assoc, h₀c.1, ι₀_snd_assoc, SSet.const_comp]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

end Fibre

section Signs

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] (τ : PointwiseTensor (moduleFamilyProj k))

/-- **The tensor product with one module** at a vertex preserves small colimits. -/
theorem exists_tensorWith {v : (DGAlgebra k) _⦋0⦌} {b : (moduleFamily k) _⦋0⦌}
    (hb : (moduleFamilyProj k).app _ b = (v, NFin.pt.{u + 1} 1)) :
    ∃ (z : (underlying (modProj v) : SSet.{u + 1}) ⟶
        Limits.pullback (moduleFamilyProj k) (moduleFamilyProj k))
      (N : (underlying (modProj v) : SSet.{u + 1}) ⟶ underlying (modProj v)),
      z ≫ pullback.fst _ _ = memberInclusion (moduleFamilyProj k) v ∧
      z ≫ pullback.snd _ _ = SSet.const b ∧
      N ≫ memberInclusion (moduleFamilyProj k) v = z ≫ τ.map ∧
      SSet.PreservesSmallColimits.{u} N := by
  have hι := memberInclusion_comp (moduleFamilyProj k) v
  have hb' : ∀ L : SSet.{u + 1}, (SSet.const b : L ⟶ _) ≫ moduleFamilyProj k =
      SSet.const (v, NFin.pt.{u + 1} 1) := fun L =>
    (SSet.const_comp _ _).trans (congrArg SSet.const hb)
  let z := pullback.lift (memberInclusion (moduleFamilyProj k) v) (SSet.const b)
    (hι.trans (hb' _).symm)
  have hz₀ : z ≫ pullback.fst _ _ = _ := pullback.lift_fst _ _ _
  have hz₁ : z ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  have hz : z ≫ pairsProj (moduleFamilyProj k) = SSet.const (v, NFin.pt.{u + 1} 1) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ moduleFamilyProj k) hz₀).trans hι)
  obtain ⟨c, hc⟩ := exists_comp_memberInclusion (hb' Δ[0])
  let y := c.app _ (stdSimplex.obj₀Equiv.symm 0)
  have hy : (SSet.const y : (underlying (modProj v) : SSet.{u + 1}) ⟶ underlying (modProj v)) ≫
      memberInclusion (moduleFamilyProj k) v = SSet.const b := by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌)) _).trans
      (SSet.const_app_vertex _ _)
  obtain ⟨N, hN⟩ := exists_comp_memberInclusion (p := moduleFamilyProj k) (v := v) (f := z ≫ τ.map)
    (by rw [Category.assoc, τ.map_comp]; exact hz)
  obtain ⟨_, _, _, h⟩ := exists_isPointwiseTensorOf_member hz τ (s := 𝟙 _) (t := SSet.const y)
    (u := N) ((Category.id_comp _).trans hz₀.symm) (hy.trans hz₁.symm) hN
  refine ⟨z, N, hz₀, hz₁, hN, ?_⟩
  have : IsSymmetricMonoidal (familyFibreProj (moduleFamilyProj k) v) :=
    PerfectStacks.isSymmetricMonoidal_modProj_vertex v
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  refine preservesSmallColimits_of_isPointwiseTensorOf
    (isCompatibleWithColimitsOfShape_modProj R) h 0 ?_ fun j hj => ?_
  · change SSet.PreservesSmallColimits.{u} (𝟙 (underlying (modProj _) : SSet.{u + 1}))
    exact fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc
  · obtain rfl := Fin.eq_one_of_ne_zero j hj
    exact ⟨y, areNaturallyEquivalent_refl _⟩

omit [CharZero k] in
/-- The ends of an edge homotopic to negation. -/
theorem δ_zero_of_isNegationEdge {R : (DGAlgebra k) _⦋0⦌} {a : (moduleFamily k) _⦋0⦌}
    {m : (moduleFamily k) _⦋1⦌} (h : Prestack.IsNegationEdge R a m) :
    (moduleFamily k).δ 0 m = a := by
  obtain ⟨σ, -, rfl, -, h₀⟩ := h
  exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le 1) σ).trans
    ((congrArg ((moduleFamily k).δ 1) h₀).trans (SSet.δ_comp_σ_succ_apply 0 a))

/-- **Negation on a tensor product** comes from negation on one factor. -/
theorem isNegationEdge_tensor {K : SSet.{u + 1}}
    {f : K ⟶ Limits.pullback (moduleFamilyProj k) (moduleFamilyProj k)} {F G : K ⟶ moduleFamily k}
    (hF : f ≫ pullback.fst _ _ = F) (hG : f ≫ pullback.snd _ _ = G) {v : (DGAlgebra k) _⦋0⦌}
    {e : K _⦋1⦌} (hv : (moduleFamilyProj k).app _ (G.app _ (K.δ 1 e)) = (v, NFin.pt.{u + 1} 1))
    (hb : G.app _ e = (moduleFamily k).σ 0 (G.app _ (K.δ 1 e)))
    (hn : Prestack.IsNegationEdge v (F.app _ (K.δ 1 e)) (F.app _ e)) :
    Prestack.IsNegationEdge v ((f ≫ τ.map).app _ (K.δ 1 e)) ((f ≫ τ.map).app _ e) := by
  obtain ⟨z, N, hz₀, hz₁, hN, hNc⟩ := exists_tensorWith τ hv
  have hM := isStableCategory_underlying_modProj (v := v)
  have := hM.quasicategory
  let _ := hoPreadditive hM
  have hFG : F ≫ moduleFamilyProj k = G ≫ moduleFamilyProj k := by
    rw [← hF, ← hG, Category.assoc, pullback.condition, Category.assoc]
  have hp : SSet.yonedaEquiv.symm (F.app _ e) ≫ moduleFamilyProj k =
      SSet.const (v, NFin.pt.{u + 1} 1) := by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    rw [Equiv.apply_symm_apply]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hFG (op ⦋1⦌)) e).trans ?_
    refine (congrArg ((moduleFamilyProj k).app _) hb).trans ?_
    refine (SSet.σ_naturality_apply (moduleFamilyProj k) 0 _).trans ?_
    exact (congrArg ((DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}).σ 0) hv).trans
      (const_app_one_eq_σ _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))).symm
  obtain ⟨ε, hε⟩ : ∃ ε : (underlying (modProj v) : SSet.{u + 1}) _⦋1⦌, ε.1.1 = F.app _ e := by
    obtain ⟨g, hg⟩ := exists_comp_memberInclusion hp
    refine ⟨SSet.yonedaEquiv g,
      (SSet.yonedaEquiv_comp g (memberInclusion (moduleFamilyProj k) v)).symm.trans ?_⟩
    rw [hg, Equiv.apply_symm_apply]
  have hx : ((underlying (modProj v) : SSet.{u + 1}).δ 1 ε).1.1 = F.app _ (K.δ 1 e) :=
    (congrArg ((moduleFamily k).δ 1) hε).trans (SSet.δ_naturality_apply F 1 e).symm
  have ht : (underlying (modProj v) : SSet.{u + 1}).δ 0 ε =
      (underlying (modProj v) : SSet.{u + 1}).δ 1 ε := Subtype.ext (Subtype.ext
    ((congrArg ((moduleFamily k).δ 0) hε).trans ((δ_zero_of_isNegationEdge hn).trans hx.symm)))
  let E := Edge.mk ε rfl ht
  have h₁ : edgeHoClass E = -𝟙 _ := (isNegationEdge_iff_eq_neg_id E).1 (by
    change Prestack.IsNegationEdge v ((underlying (modProj v) : SSet.{u + 1}).δ 1 ε).1.1 ε.1.1
    rw [hx, hε]
    exact hn)
  have hadd := additive_hoFunctor_map.{u} hM hM (Prestack.isCocomplete_underlying_modProj v) hNc
  have h₂ : edgeHoClass (E.map N) = -𝟙 _ := by
    refine Eq.trans (b := (hoFunctor.map N).toFunctor.map (edgeHoClass E)) rfl ?_
    rw [h₁, Functor.map_neg, CategoryTheory.Functor.map_id]
    rfl
  have h₃ := (isNegationEdge_iff_eq_neg_id (E.map N)).2 h₂
  have key : ∀ {n : ℕ} (y : (underlying (modProj v) : SSet.{u + 1}) _⦋n⦌)
      (x : K _⦋n⦌), y.1.1 = F.app _ x → (SSet.const (G.app _ (K.δ 1 e)) :
        (underlying (modProj v) : SSet.{u + 1}) ⟶ moduleFamily k).app _ y = G.app _ x →
      (N.app _ y).1.1 = (f ≫ τ.map).app _ x := fun {n} y x h h' => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hN (op ⦋n⦌)) y).trans
      (congrArg (τ.map.app (op ⦋n⦌)) (pullback_simplex_ext ?_ ?_))
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hz₀ (op ⦋n⦌)) y).trans ?_
      exact h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋n⦌)) x).symm
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hz₁ (op ⦋n⦌)) y).trans ?_
      exact h'.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋n⦌)) x).symm
  rw [← key _ (K.δ 1 e) hx (SSet.const_app_vertex _ _),
    ← key _ e hε ((const_app_one_eq_σ _ _).trans hb.symm)]
  exact h₃

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k} [Quasicategory (DGAlgebra k)]
  (hp : IsCoCartesianFibration (moduleFamilyProj k))
  {K : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
  (hK : K ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _) {N : Set (W _⦋1⦌)}
  {x : (correspondenceFamily ω β (moduleFamilyProj k)) _⦋0⦌}

/-- **Tensoring with a section keeps negation** at the loops where the section is constant. -/
theorem hasEdgeValues_tensorSection
    (h : HasEdgeValues (fun _ a m => m = (moduleFamily k).σ 0 a) N (K.app _ x.1))
    (hx : HasEdgeValues Prestack.IsNegationEdge N x) :
    HasEdgeValues Prestack.IsNegationEdge N ((tensorSection ω β τ hp K hK).app _ x) := by
  obtain ⟨m, hm, hmx⟩ : ∃ m hm, K.app _ x.1 = ⟨x.1, m, hm⟩ := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hK (op ⦋0⦌))
      (x.1 : (nerve O : SSet.{u + 1}) _⦋0⦌)
    change (K.app _ x.1).1 = x.1 at e
    generalize K.app _ x.1 = y at e ⊢
    obtain ⟨σ, m, hm⟩ := y
    obtain rfl : σ = x.1 := e
    exact ⟨m, hm, rfl⟩
  rw [hmx] at h
  let f := pullback.lift x.2.1 m (x.2.2.1.trans hm.1.symm)
  have hf₀ : f ≫ pullback.fst _ _ = x.2.1 := pullback.lift_fst _ _ _
  have hf₁ : f ≫ pullback.snd _ _ = m := pullback.lift_snd _ _ _
  obtain ⟨_, ht⟩ := exists_tensorSection_app_eq τ hp hK x hmx hf₀ hf₁
  refine (congrArg (HasEdgeValues Prestack.IsNegationEdge N) ht).mpr fun e he hl =>
    isNegationEdge_tensor τ hf₀ hf₁ ?_ (h e he hl) (hx e he hl)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hm.1 (op ⦋0⦌)) _).trans
    (Prod.ext rfl ?_)
  refine ComposableArrows.ext₀ (congrArg FinPtd.of (Hecke.card_leaves_eq_one _ ?_))
  exact Subsingleton.elim (α := Fin 1) _ _

end Signs

end SatakeTheory.MainEquivalence
