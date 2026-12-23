import Canon.InfinityCat.ModuleForget
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestrictColimits
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionCartesian
import Canon.Lemmas.InfinityCat.FamilyFibreOne
import Canon.Lemmas.RefinedNotions.ModuleComparison.CartesianCriterion
import Canon.Lemmas.RefinedNotions.ModuleComparison.Restriction
import Canon.Lemmas.RefinedNotions.ModuleComparison.Underlying

/-!
# Single objects of a family as modules

Let the objects of a family be turned into modules in one of its members by restriction.  The
underlying object of a module is then a restriction, so it inverts Cartesian edges, and the modules
of single objects form Cartesian edges where the objects do.  If every module comes from an object,
coCartesian edges are kept as well.

## Main results

* `RefinedNotions.isEquivalence_fibreMap_of_modules`
* `RefinedNotions.IsModuleComparison.isInvertibleEdge_forget_app`
* `RefinedNotions.IsModuleComparison.isCoCartesianEdge_app_single`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace RefinedNotions

section

variable {X Y S S' T : SSet.{u}}

/-- The part at `v` of a base change in the first factor is a base change. -/
theorem isPullback_familyAt_map {a : X ⟶ S'} {b : X ⟶ T} {t : Y ⟶ X} {r : Y ⟶ S ⊗ T} {g : S ⟶ S'}
    (sq : IsPullback t r (lift a b) (g ▷ T)) (v : T _⦋0⦌) :
    ∃ j : (fibre (r ≫ snd S T) v : SSet.{u}) ⟶ fibre b v,
      j ≫ (fibre b v).ι = (fibre (r ≫ snd S T) v).ι ≫ t ∧
        IsPullback j (familyAt r v) ((fibre b v).ι ≫ a) g := by
  have hb : t ≫ b = r ≫ snd S T := by
    have := sq.w =≫ snd S' T
    rwa [Category.assoc, lift_snd, Category.assoc, whiskerRight_snd] at this
  have ha : t ≫ a = r ≫ fst S T ≫ g := by
    have := sq.w =≫ fst S' T
    rwa [Category.assoc, lift_fst, Category.assoc, whiskerRight_fst] at this
  have hj : ((fibre (r ≫ snd S T) v).ι ≫ t) ≫ b = SSet.const v := by
    rw [Category.assoc, hb, fibre_ι_comp]
  refine ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hj), Subcomplex.lift_ι _ _,
    IsPullback.of_right (h₁₂ := (fibre b v).ι) (v₁₃ := lift a b)
      (h₂₂ := lift (𝟙 S') (SSet.const v)) ?_ ?_ (isPullback_fibre_snd a b v)⟩
  · have := (isPullback_familyAt r v).paste_horiz sq
    rwa [← Subcomplex.lift_ι ((fibre (r ≫ snd S T) v).ι ≫ t) (range_le_fibre _ _ _ hj),
      show lift (𝟙 S) (SSet.const v) ≫ g ▷ T = g ≫ lift (𝟙 S') (SSet.const v) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)] at this
  · rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, ha, familyAt, Category.assoc,
      Category.assoc]

end

variable {X Y S : SSet.{u}} {p : X ⟶ S ⊗ NFin.{u}} {r : Y ⟶ S ⊗ NFin.{u}} {F : X ⟶ Y}
  (hF : F ≫ r = p)

/-- A map to a family of modules is an equivalence on a fibre if it is one to the modules over the
algebra at its place. -/
theorem isEquivalence_fibreMap_of_modules {C : SSet.{u}} {q : C ⟶ NFin.{u}}
    {Φ : S ⟶ (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})} {Ψ : X ⟶ commutativeModules q}
    {t : Y ⟶ commutativeModules q} (sq : IsPullback t r (commutativeModules.proj q) (Φ ▷ NFin.{u}))
    (hFt : F ≫ t = Ψ) {v : (S ⊗ NFin.{u} : SSet.{u}) _⦋0⦌}
    {K : (fibre p v : SSet.{u}) ⟶ fibre (commutativeModulesOver.proj q (Φ.app _ v.1)) v.2}
    (hK : K ≫ (fibre _ v.2).ι ≫ (commutativeModulesOver q _).ι = (fibre p v).ι ≫ Ψ)
    (hKe : IsEquivalence K) : IsEquivalence (fibreMap F hF v) := by
  let i := fibreIsoOfIsPullback sq v
  have hi := fibreIsoOfIsPullback_hom_ι sq v
  obtain ⟨j, hj⟩ := exists_fibre_iso_of_isPullback
    (commutativeModulesOver.isPullback_proj q (Φ.app _ v.1)) (s := v.2)
    (v := (Φ ▷ NFin.{u}).app _ v)
    (Prod.ext (InfinityCat.const_app_vertex (X := NFin.{u}) (Φ.app _ v.1) v.2) rfl)
  have h : fibreMap F hF v = K ≫ (j ≪≫ i.symm).hom := by
    rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.eq_comp_inv]
    refine (cancel_mono (fibre (commutativeModules.proj q) _).ι).1 ?_
    rw [Category.assoc, hi, Category.assoc, hj, hK, ← Category.assoc, Straightening.fibreMap_ι,
      Category.assoc, hFt]
  rw [h]
  simpa using hKe.iso_comp_iso (Iso.refl _) (j ≪≫ i.symm)

namespace IsModuleComparison

variable [Quasicategory S] {s₀ : S _⦋0⦌} {R : X ⟶ (fibre (p ≫ fst S NFin.{u}) s₀ : SSet.{u})}
  {ρ : X ⊗ Δ[1] ⟶ X} {U : S ⊗ NFin.{u} ⟶ X}
  {Φ : S ⟶ (InfinityCat.operadAlgebras (𝟙 NFin.{u}) (familyFibreProj p s₀) : SSet.{u})}
  {Ψ : X ⟶ commutativeModules (familyFibreProj p s₀)}
  {Γ : (matchedPairs (p ≫ snd _ _) semiInertArrows.source : SSet.{u}) ⊗ Δ[1] ⟶ X}
  (h : IsModuleComparison p U (familyFibreProj p s₀) R Φ Ψ Γ) (hp : IsCoCartesianFamily p)
  (hρ : IsFibreRestriction p s₀ R ρ)
  (hRi : ∀ (e : X _⦋1⦌) (s : S _⦋0⦌), (p.app _ e).1 = S.σ 0 s → NFin.IsInertEdge (p.app _ e).2 →
    IsCoCartesianEdge p e → IsCoCartesianEdge (familyFibreProj p s₀) (R.app _ e))
include h hp hρ hRi

/-- The underlying objects of the modules invert Cartesian edges. -/
theorem isInvertibleEdge_forget_app {e : X _⦋1⦌} (he : SSet.IsCartesianEdge p e) {n : NFin.{u} _⦋0⦌}
    (hn : (p.app _ e).2 = NFin.{u}.σ 0 n) : IsInvertibleEdge
      (Edge.mk' ((commutativeModules.forget (familyFibreProj p s₀)).app _ (Ψ.app _ e))) := by
  have hq := (hp.2 s₀).isCoCartesianFibration
  have := hq.1
  have := quasicategory_of_innerFibration (familyFibreProj p s₀)
  have hc : IsCoCartesianEdge (familyFibreProj p s₀) ((ι₁ ≫ atIdentity Γ ≫ R).app _ e) := by
    refine isCoCartesianEdge_app_end hq.1 (atIdentity Γ ≫ R) e ?_
      (h.isCoCartesianEdge_atIdentity_comp hRi)
    rw [reassoc_of% h.ι₀_atIdentity]
    exact isCoCartesianEdge_of_isInvertibleEdge hq.1 ((Edge.mk' e).map R)
      ((isInvertibleEdge_iff_edge _).1 (hρ.isInvertibleEdge_app hp.1.1 _ he hn))
  rw [h.ι₁_atIdentity_comp] at hc
  obtain ⟨I⟩ := hc.invStruct_of_degenerate (s := n) (by
    have := (congrArg (Ψ ≫ ·) (forget_comp_proj (familyFibreProj p s₀))).trans h.comp_toFinPointed
    exact (congrArg (fun φ : X ⟶ NFin.{u} => φ.app _ e) this).trans hn)
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

variable {t : Y ⟶ commutativeModules (familyFibreProj p s₀)}
  (sq : IsPullback t r (commutativeModules.proj (familyFibreProj p s₀)) (Φ ▷ NFin.{u}))
  (hr : IsCoCartesianFibration r) (hFt : F ≫ t = Ψ)
include sq hr hFt

/-- **The modules of single objects keep coCartesian edges**, if single objects have Cartesian edges
and their modules are all modules. -/
theorem isCoCartesianEdge_app_single
    (hc : ∀ (x : X _⦋0⦌) (f : S _⦋1⦌), p.app _ x = (S.δ 0 f, NFin.pt 1) → ∃ e : X _⦋1⦌,
      X.δ 0 e = x ∧ p.app _ e = (f, NFin.{u}.σ 0 (NFin.pt 1)) ∧ SSet.IsCartesianEdge p e)
    (hE : ∀ s, IsEquivalence (fibreMap F hF (s, NFin.pt 1))) {e : X _⦋1⦌}
    (hpe : (p.app _ e).2 = NFin.{u}.σ 0 (NFin.pt 1)) (he : IsCoCartesianEdge p e) :
    IsCoCartesianEdge r (F.app _ e) := by
  let v := NFin.pt.{u} 1
  have sp := isPullback_familyAt p v
  have sr := isPullback_familyAt r v
  have hF' : F ≫ r ≫ snd S NFin.{u} = p ≫ snd S NFin.{u} := by rw [← Category.assoc, hF]
  have hFι := Straightening.fibreMap_ι F hF' v
  have hF₁ : fibreMap F hF' v ≫ familyAt r v = familyAt p v := by
    rw [familyAt, reassoc_of% hFι, reassoc_of% hF]
  have hv (s : S _⦋0⦌) : (lift (𝟙 S) (SSet.const v)).app _ s = (s, v) :=
    Prod.ext rfl (InfinityCat.const_app_vertex (X := S) v s)
  refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hr sr
    ((fibreMap F hF' v).app _ ⟨e, mem_fibre_of_app_eq (SimplexCategory.σ 0) hpe⟩)).2
    (isCoCartesianEdge_app_of_cartesian (hp.1.of_isPullback sp) (hr.of_isPullback sr) hF₁
      (fun s => ?_) (fun y f hy => ?_) (IsCoCartesianEdge.of_isPullback sp he))
  · rw [fibreMap_eq_of_isPullback sp sr hF hF₁ hFι s]
    refine IsEquivalence.iso_comp_iso ?_ _ (fibreIsoOfIsPullback sr s).symm
    rw [hv]
    exact hE s
  · obtain ⟨e, he₀, hep, hec⟩ := hc y.1 f (Prod.ext hy.symm ((vertex_mem_fibre_iff _ _ _).1 y.2))
    obtain ⟨j, hj, sj⟩ := isPullback_familyAt_map sq v
    let e' : (fibre (p ≫ snd S NFin.{u}) v : SSet.{u}) _⦋1⦌ :=
      ⟨e, mem_fibre_of_app_eq (SimplexCategory.σ 0) (congrArg Prod.snd hep)⟩
    have := hp.2 s₀
    refine ⟨e', Subtype.ext he₀, congrArg Prod.fst hep, IsCartesianEdge.of_isPullback sp hec,
      IsCartesianEdge.of_isPullback sj
        (commutativeModules.isCartesianEdge_of_isInvertibleEdge_forget (familyFibreProj p s₀) _ ?_)⟩
    have hje : (j.app _ ((fibreMap F hF' v).app _ e')).1 = Ψ.app _ e := by
      rw [← hFt]
      exact congrArg (fun φ => φ.app _ ((fibreMap F hF' v).app _ e')) hj
    rw [hje]
    exact h.isInvertibleEdge_forget_app hp hρ hRi hec (congrArg Prod.snd hep)

end IsModuleComparison

end RefinedNotions
