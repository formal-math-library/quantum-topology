import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PullbackBase
import Canon.Lemmas.RefinedNotions.FamilyRestriction.Adjunction
import Canon.Lemmas.RefinedNotions.ModuleComparison.ProjectionPairs

/-!
# The projection formula of a family from that of its base changes

Let `X` be a family of symmetric monoidal infinity-categories over `S` and `f : s ⟶ t` an edge along
which single objects have restrictions.  If the adjunctions between the members satisfy the
projection formula, the family does so along `f`.

## Main results

* `RefinedNotions.exists_underlying_adjunction`: base change of single objects has a right adjoint,
  with Cartesian edges to the identity.
* `RefinedNotions.hasProjectionFormula_of_adjunction`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.SymmetricMonoidalInfinityCategory
open SSet.Truncated (HomotopyCategory)

namespace RefinedNotions

variable {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}} (hp : IsCoCartesianFamily p)
  {s t : S _⦋0⦌} (f : Edge s t)
  (h : ∀ x : X _⦋0⦌, p.app _ x = (t, NFin.pt 1) → ∃ e : X _⦋1⦌, X.δ 0 e = x ∧
    p.app _ e = (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) ∧ SSet.IsCartesianEdge p e)
include h

/-- **Base change and restriction of single objects**: a symmetric monoidal functor `F` with
coCartesian edges `a` from the identity, a right adjoint `G` of `F` on single objects, and Cartesian
edges from `G` to the identity, which are `a` followed by the counit. -/
theorem exists_underlying_adjunction :
    ∃ (F : (fibre (p ≫ fst S NFin.{u}) s : SSet.{u}) ⟶ fibre (p ≫ fst S NFin.{u}) t)
      (hF : IsSymmetricMonoidalFunctor ⟨_, familyFibreProj p s, hp.2 s⟩
        ⟨_, familyFibreProj p t, hp.2 t⟩ F) (G : _ ⟶ _) (adj : Adjunction (underlyingFunctor hF) G)
      (a : ∀ x, Edge (X := X) x.1 (F.app _ x).1),
      (∀ x, p.app _ (a x).edge = (f.edge, NFin.{u}.σ 0 ((familyFibreProj p s).app _ x)) ∧
        IsCoCartesianEdge p (a x).edge) ∧
      (∀ {x y} (e : Edge x y), HomotopyCategory.homMk (a x).toTruncated ≫
          HomotopyCategory.homMk ((e.map F).map (fibre (p ≫ fst S NFin.{u}) t).ι).toTruncated =
        HomotopyCategory.homMk (e.map (fibre (p ≫ fst S NFin.{u}) s).ι).toTruncated ≫
          HomotopyCategory.homMk (a y).toTruncated) ∧
      ∀ y, ∃ k : Edge (X := X) (G.hom.app _ y).1.1 y.1.1,
        p.app _ k.edge = (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) ∧ SSet.IsCartesianEdge p k.edge ∧
        Nonempty (Edge.CompStruct (a (G.hom.app _ y).1) (((TwoCells.componentEdge
          (f := G ≫ underlyingFunctor hF) (g := 𝟙 _) adj.counit adj.ι₀_counit adj.ι₁_counit y).map
            (underlying (familyFibreProj p t)).ι).map (fibre (p ≫ fst S NFin.{u}) t).ι) k) := by
  have := quasicategory_tensor_NFin S
  have := hp.1.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have hlift : lift (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u}) = p := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  obtain ⟨hs, ht, Γ, F, G, adj, hΓ₁, hΓ₂, hΓ₀, hF, hΓ, hadj, hG⟩ :=
    exists_transport_adjunction hp f h
  choose σ hσ₂ hσ₀ hσf hσn hσ using exists_isCartesianEdge_counit (hlift.symm ▸ hp.1)
    hΓ₁ hΓ₂ hΓ₀ hF (hlift.symm ▸ hΓ) hadj
  let C : SymmetricMonoidalInfinityCategory.{u} := ⟨_, familyFibreProj p s, hp.2 s⟩
  let D : SymmetricMonoidalInfinityCategory.{u} := ⟨_, familyFibreProj p t, hp.2 t⟩
  have hFm : IsSymmetricMonoidalFunctor C D F.hom :=
    (IsCoCartesianFibration.isAssociatedFunctor_isSymMonFunctor_of_transport
      (hlift.symm ▸ hp.1) hΓ₁ hΓ₂ hΓ₀ hF (hlift.symm ▸ hΓ)).2
  obtain ⟨F', G', adj', -, hF', hG', hadj'⟩ := hadj.exists_of_isPullback
    (C' := underlyingQCat C) (D' := underlyingQCat D) (isPullback_fibre_point C.proj (NFin.pt 1))
    (isPullback_fibre_point D.proj (NFin.pt 1))
  obtain rfl : F' = underlyingFunctor hFm := by
    ext : 1
    exact (cancel_mono (underlying D.proj).ι).1 (hF'.trans (underlyingMap_ι F.hom hFm.1).symm)
  let a := fun x => MapEdge.component Γ hΓ₀ hF x
  refine ⟨F.hom, hFm, G', adj', a, fun x => ⟨Prod.ext ?_ ?_, hΓ x⟩,
    fun e => homMk_component_square Γ hΓ₀ hF e, fun y => ?_⟩
  · refine (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ Γ)
      (p ≫ fst S NFin.{u})).symm.trans ?_
    rw [Category.assoc, hΓ₁, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · refine (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ Γ)
      (p ≫ snd S NFin.{u})).symm.trans ?_
    rw [Category.assoc, hΓ₂, lift_fst_assoc, const_comp]
    exact yonedaEquiv_const_one _
  · have hGy : (G'.hom.app _ y).1 = G.hom.app _ y.1 := congrArg (fun φ => φ.app _ y) hG'
    let ε := ((TwoCells.componentEdge (f := G' ≫ underlyingFunctor hFm) (g := 𝟙 _) adj'.counit
      adj'.ι₀_counit adj'.ι₁_counit y).map (underlying D.proj).ι).map
        (fibre (p ≫ fst S NFin.{u}) t).ι
    have h₂ : X.δ 2 (σ y.1) = (a (G'.hom.app _ y).1).edge := by
      rw [hσ₂, hGy]
      rfl
    have h₀ : X.δ 0 (σ y.1) = ε.edge := by
      have e := congrArg (fun φ => SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ φ)) hadj'
      rw [lift_whiskerRight_assoc, const_comp, ← Category.assoc, SSet.yonedaEquiv_comp] at e
      exact (hσ₀ y.1).trans (congrArg Subtype.val e.symm)
    refine ⟨Edge.mk (X.δ 1 (σ y.1)) ?_ ?_, Prod.ext (hσf y.1) ?_,
      (congrArg (SSet.IsCartesianEdge · (X.δ 1 (σ y.1))) hlift).mp (hσ y.1),
      ⟨Edge.CompStruct.mk _ h₂ h₀ rfl⟩⟩
    · exact (δ_comp_δ_self_apply (i := (1 : Fin 2)) (σ y.1)).trans
        ((congrArg (X.δ 1) h₂).trans (a (G'.hom.app _ y).1).src_eq)
    · exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) (σ y.1)).symm.trans
        ((congrArg (X.δ 0) h₀).trans ε.tgt_eq)
    · exact (hσn y.1).trans (congrArg (NFin.{u}.σ 0) ((vertex_mem_fibre_iff _ _ _).1 y.2))

/-- **The projection formula of a family** holds along `f` if it holds for the adjunctions between
the two members. -/
theorem hasProjectionFormula_of_adjunction
    (hf : ∀ (F : (fibre (p ≫ fst S NFin.{u}) s : SSet.{u}) ⟶ fibre (p ≫ fst S NFin.{u}) t)
      (hF : IsSymmetricMonoidalFunctor ⟨_, familyFibreProj p s, hp.2 s⟩
        ⟨_, familyFibreProj p t, hp.2 t⟩ F) (G) (adj : Adjunction (underlyingFunctor hF) G),
      SatisfiesProjectionFormula hF adj) :
    HasProjectionFormula p f.edge := by
  have := quasicategory_tensor_NFin S
  have hp₁ : InnerFibration p := hp.1.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨F, hF, G, adj, a, ha, hsq, hk⟩ := exists_underlying_adjunction hp f h
  let C : SymmetricMonoidalInfinityCategory.{u} := ⟨_, familyFibreProj p s, hp.2 s⟩
  let D : SymmetricMonoidalInfinityCategory.{u} := ⟨_, familyFibreProj p t, hp.2 t⟩
  let i := (fibre (p ≫ fst S NFin.{u}) s).ι
  let j := (fibre (p ≫ fst S NFin.{u}) t).ι
  have hpe (r : S _⦋0⦌) (e : (fibre (p ≫ fst S NFin.{u}) r : SSet.{u}) _⦋1⦌) :
      p.app _ e.1 = (S.σ 0 r, (familyFibreProj p r).app _ e) := Prod.ext
    ((congrArg (fun φ => φ.app _ e) (fibre_ι_comp (p ≫ fst S NFin.{u}) r)).trans
      (const_app_one r e)) rfl
  have hpc (r : S _⦋0⦌) {e : (fibre (p ≫ fst S NFin.{u}) r : SSet.{u}) _⦋1⦌}
      (he : IsCoCartesianEdge (familyFibreProj p r) e) : IsCoCartesianEdge p e.1 :=
    hp.1.isCoCartesianEdge_app_of_isPullback (isPullback_familyFibre p r) he
  have hD {y₀ y₁ y₂ : D.total _⦋0⦌} {e₀ : Edge y₀ y₁} {e₁ : Edge y₁ y₂} {l : Edge y₀ y₂} :
      Nonempty (Edge.CompStruct e₀ e₁ l) → HomotopyCategory.homMk (e₀.map j).toTruncated ≫
        HomotopyCategory.homMk (e₁.map j).toTruncated =
          HomotopyCategory.homMk (l.map j).toTruncated :=
    fun ⟨w⟩ => (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨w.map j⟩
  refine hasProjectionFormula_of_exists hp fun N M hN hM => ?_
  obtain ⟨⟨P, Q, δ, hδ⟩, hinv⟩ := hf F hF G adj
    ⟨⟨N, (vertex_mem_fibre_iff _ _ _).2 (congrArg Prod.fst hN)⟩,
      (vertex_mem_fibre_iff _ _ _).2 (congrArg Prod.snd hN)⟩
    ⟨⟨M, (vertex_mem_fibre_iff _ _ _).2 (congrArg Prod.fst hM)⟩,
      (vertex_mem_fibre_iff _ _ _).2 (congrArg Prod.snd hM)⟩
  have hδi := hinv P Q δ hδ
  obtain ⟨x, r₀, r₁, t₀, y, s₀, s₁, t', v, c, e, m, ⟨⟨hpr₀, hr₀⟩, ⟨hpr₁, hr₁⟩, hpt₀, ht₀⟩,
    ⟨⟨hps₀, hs₀⟩, ⟨hps₁, hs₁⟩, hpt', ht'⟩, hv, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hδ
  obtain ⟨k₀, hpk₀, hk₀, ⟨j₀⟩⟩ := hk _
  obtain ⟨k₁, hpk₁, hk₁, ⟨j₁⟩⟩ := hk Q
  have ek₀ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨j₀⟩
  have ek₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨j₁⟩
  have hx : C.proj.app _ x = NFin.pt 2 := by
    rw [← r₀.src_eq, δ_naturality_apply, hpr₀]
    exact (NFin.rho 2 0).src_eq
  have hFx : p.app _ (F.app _ x).1 = (t, NFin.pt 2) :=
    Prod.ext ((vertex_mem_fibre_iff _ _ _).1 (F.app _ x).2)
      ((congrArg (fun φ => φ.app _ x) hF.1).trans hx)
  have hP : p.app _ P.1.1 = (s, NFin.pt 1) := Prod.ext ((vertex_mem_fibre_iff _ _ _).1 P.1.2)
    ((vertex_mem_fibre_iff _ _ _).1 P.2)
  -- the edge of pairs and the tensor product over `s`
  obtain ⟨z, hpz, hz⟩ := exists_comp_fibre hp₁ (a x) (v.map j)
    ((hpe t v.edge).trans ((congrArg (Prod.mk _) hv).trans
      (congrArg ((S ⊗ NFin.{u}).σ 0) hFx.symm :)))
  replace hz := (TwoCells.nonempty_compStruct_iff _ _ _).1 hz
  have hδp : C.proj.app _ δ.edge.1 = NFin.{u}.σ 0 (NFin.pt 1) :=
    (congrArg (fun φ => φ.app _ δ.edge) (fibre_ι_comp C.proj (NFin.pt 1))).trans
      (const_app_one (NFin.pt 1) δ.edge)
  obtain ⟨l, hpl, hl, hcl, -⟩ := exists_comp_vertical hp₁ (t₀.map i)
    ((δ.map (underlying C.proj).ι).map i) ((hpe s δ.edge.1).trans
      ((congrArg (Prod.mk _) hδp).trans (congrArg ((S ⊗ NFin.{u}).σ 0) hP.symm :)))
    ((isInvertibleEdge_iff_edge _).1 ((hδi.map _).map _))
  refine ⟨x.1, y.1, _, _, _, Q.1.1, z, s₀.map j, s₁.map j, t'.map j, r₀.map i, r₁.map i, l, k₀,
    a ⟨M, _⟩, k₁, ⟨hpz.trans ((ha x).1.trans (congrArg (fun n => (f.edge, NFin.{u}.σ 0 n)) hx)),
      ⟨(hpe t s₀.edge).trans (congrArg (Prod.mk _) hps₀), hpc t hs₀⟩,
      ⟨(hpe t s₁.edge).trans (congrArg (Prod.mk _) hps₁), hpc t hs₁⟩,
      ⟨(hpe t t'.edge).trans (congrArg (Prod.mk _) hpt'), hpc t ht'⟩,
      ⟨(hpe s r₀.edge).trans (congrArg (Prod.mk _) hpr₀), hpc s hr₀⟩,
      ⟨(hpe s r₁.edge).trans (congrArg (Prod.mk _) hpr₁), hpc s hr₁⟩,
      hpl.trans ((hpe s t₀.edge).trans (congrArg (Prod.mk _) hpt₀)), hcl (hpc s ht₀)⟩,
    ⟨hpk₀, hk₀⟩, ⟨(ha _).1.trans (congrArg (fun n => (f.edge, NFin.{u}.σ 0 n)) ?_), (ha _).2⟩,
    ⟨hpk₁, hk₁⟩, ?_, ?_, ?_⟩
  · exact congrArg Prod.snd hM
  · exact (congrArg (· ≫ _) hz.symm).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) ((hD h₂).trans (hD h₁).symm)).trans <| (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (hsq r₀)).trans <| (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ek₀)
  · exact (congrArg (· ≫ _) hz.symm).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (hD h₃)).trans (hsq r₁)
  · have e₂ : HomotopyCategory.homMk (a P.1).toTruncated ≫
          HomotopyCategory.homMk (e.map j).toTruncated =
        HomotopyCategory.homMk ((δ.map (underlying C.proj).ι).map i).toTruncated ≫
          HomotopyCategory.homMk k₁.toTruncated :=
      (congrArg (_ ≫ ·) (hD h₄).symm).trans <| (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (hsq (δ.map (underlying C.proj).ι))).trans <|
          (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ek₁)
    exact (congrArg (· ≫ _) hz.symm).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) ((hD h₆).trans (hD h₅).symm)).trans <| (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (hsq t₀)).trans <| (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) e₂).trans <| (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hl)

end RefinedNotions
