import Canon.Lemmas.InfinityCat.AlgebraConservative
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.RefinedNotions.ModuleComparison.ColimitClosure
import Canon.Lemmas.RefinedNotions.ModuleComparison.OnePosition
import Canon.Lemmas.RefinedNotions.ModuleComparison.Squares

/-!
# Maps of families are seen on free objects

## Main results

* `RefinedNotions.isCoCartesianEdge_app_of_free`: let the objects over `s` be generated under
  geometric realisations by the targets of coCartesian edges over `f : s₀ ⟶ s`.  Then a map of
  families that is an equivalence over `s` at one position keeps the coCartesian edges over `s`
  as soon as it keeps those over `s₀` and over `f`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace RefinedNotions

variable {X Y S : SSet.{u}} [Quasicategory S]

/-- **Free objects are enough.** -/
theorem isCoCartesianEdge_app_of_free {p : X ⟶ S ⊗ NFin.{u}} {r : Y ⟶ S ⊗ NFin.{u}}
    (hp : IsCoCartesianFamily p) (hr : IsCoCartesianFamily r) {F : X ⟶ Y} (hF : F ≫ r = p)
    (hi : ∀ (t : S _⦋0⦌) (n : ℕ) (i : Fin n) (e : X _⦋1⦌),
      p.app _ e = (S.σ 0 t, (NFin.rho n i).edge) → IsCoCartesianEdge p e →
        IsCoCartesianEdge r (F.app _ e))
    {s₀ s : S _⦋0⦌} (f : Edge s₀ s)
    (h₀ : ∀ (α : NFin.{u} _⦋1⦌) (e : X _⦋1⦌), p.app _ e = (S.σ 0 s₀, α) →
      IsCoCartesianEdge p e → IsCoCartesianEdge r (F.app _ e))
    (h₁ : ∀ e : X _⦋1⦌, p.app _ e = (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) →
      IsCoCartesianEdge p e → IsCoCartesianEdge r (F.app _ e))
    (hE : IsEquivalence (fibreMap F hF (s, NFin.pt 1)))
    (hpT : ∀ {m n : NFin.{u} _⦋0⦌} (α : Edge m n)
      {T : (fibre (familyFibreProj p s) m : SSet.{u}) ⟶ fibre (familyFibreProj p s) n},
      IsAssociatedFunctor (familyFibreProj p s) α T → PreservesColimitsOfShape (NDelta.{u} 1) T)
    (hrT : ∀ {m n : NFin.{u} _⦋0⦌} (α : Edge m n)
      {T : (fibre (familyFibreProj r s) m : SSet.{u}) ⟶ fibre (familyFibreProj r s) n},
      IsAssociatedFunctor (familyFibreProj r s) α T → PreservesColimitsOfShape (NDelta.{u} 1) T)
    (hG : ∀ (n : ℕ) (y : (fibre p (s, NFin.pt n) : SSet.{u}) _⦋0⦌) (P : Set (X _⦋0⦌)),
      (∀ e : X _⦋1⦌, p.app _ e = (f.edge, NFin.{u}.σ 0 (NFin.pt n)) → IsCoCartesianEdge p e →
        X.δ 0 e ∈ P) →
      (∀ (c : NDelta.{u} 1 ⊗ Δ[1] ⟶ (fibre p (s, NFin.pt n) : SSet.{u})) z,
        IsColimitCocone c z → (∀ k, ((ι₀ ≫ c).app _ k).1 ∈ P) → z.1 ∈ P) → y.1 ∈ P)
    {α : NFin.{u} _⦋1⦌} {e : X _⦋1⦌} (hpe : p.app _ e = (S.σ 0 s, α))
    (he : IsCoCartesianEdge p e) : IsCoCartesianEdge r (F.app _ e) := by
  have := quasicategory_tensor_NFin S
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have sp := isPullback_familyFibre p s
  have sr := isPullback_familyFibre r s
  have hF' : F ≫ r ≫ fst S NFin.{u} = p ≫ fst S NFin.{u} := by rw [← Category.assoc, hF]
  have hFι : fibreMap F hF' s ≫ (fibre (r ≫ fst S NFin.{u}) s).ι =
      (fibre (p ≫ fst S NFin.{u}) s).ι ≫ F := Subcomplex.lift_ι _ _
  have hq : fibreMap F hF' s ≫ familyFibreProj r s = familyFibreProj p s := by
    rw [familyFibreProj, reassoc_of% hFι, reassoc_of% hF]
  have hpa (a : (fibre (p ≫ fst S NFin.{u}) s : SSet.{u}) _⦋1⦌) :
      p.app _ a.1 = (S.σ 0 s, (familyFibreProj p s).app _ a) :=
    Prod.ext (eq_σ_of_mem_fibre a.2) rfl
  have hFc (a : (fibre (p ≫ fst S NFin.{u}) s : SSet.{u}) _⦋1⦌)
      (ha : IsCoCartesianEdge r (F.app _ a.1)) :
      IsCoCartesianEdge (familyFibreProj r s) ((fibreMap F hF' s).app _ a) :=
    .of_isPullback sr ha
  have hE' : ∀ n, IsEquivalence (fibreMap (fibreMap F hF' s) hq (NFin.pt n)) := by
    refine isEquivalence_fibreMap_of_rho (hp.2 s) (hr.2 s) hq (fun n i a ha hac => hFc a ?_) ?_
    · exact hi s n i a.1 (ha ▸ hpa a)
        ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hp.1 sp a).2 hac)
    · have h : fibreMap (fibreMap F hF' s) hq (NFin.pt 1) =
          (fibreIsoOfIsPullback sp (NFin.pt 1)).hom ≫ fibreMap F hF _ ≫
            (fibreIsoOfIsPullback sr (NFin.pt 1)).symm.hom := by
        rw [← Category.assoc, Iso.symm_hom, Iso.eq_comp_inv, ← cancel_mono (fibre r _).ι]
        rfl
      rw [h]
      refine IsEquivalence.iso_comp_iso ?_ _ _
      have hv : (lift (SSet.const s) (𝟙 NFin.{u})).app _ (NFin.pt 1) = (s, NFin.pt 1) :=
        Prod.ext (InfinityCat.const_app_vertex (X := NFin.{u}) s (NFin.pt 1)) rfl
      rw [hv]
      exact hE
  -- the coCartesian edges over `f`
  have hf (n : ℕ) (a : X _⦋1⦌) (hpa : p.app _ a = (f.edge, NFin.{u}.σ 0 (NFin.pt n)))
      (ha : IsCoCartesianEdge p a) : IsCoCartesianEdge r (F.app _ a) :=
    isCoCartesianEdge_app_of_one (φ := 𝟙 S) hp.1 hr
      (by rw [hF, id_whiskerRight, Category.comp_id]) hi h₁ hpa ha
  obtain ⟨m, hm⟩ : ∃ m, NFin.{u}.δ 1 α = NFin.pt m := ⟨_, (nerveEquiv.symm_apply_apply _).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, NFin.{u}.δ 0 α = NFin.pt n := ⟨_, (nerveEquiv.symm_apply_apply _).symm⟩
  refine hG m ⟨X.δ 1 e, (vertex_mem_fibre_iff p _ _).2 ?_⟩ {x | ∀ b : X _⦋1⦌, X.δ 1 b = x →
    p.app _ b = (S.σ 0 s, α) → IsCoCartesianEdge p b → IsCoCartesianEdge r (F.app _ b)}
    (fun a hpa ha b hb hpb hbc => ?_) (fun c z hc hP b hb hpb hbc => ?_) e rfl hpe he
  · rw [δ_naturality_apply, hpe]
    exact congrArg₂ Prod.mk (δ_comp_σ_succ_apply 0 s) hm
  · refine isCoCartesianEdge_app_of_source (f := f.edge) hp.1 hr.1 hf (α := α) ?_ ha hbc hb.symm
      (hm ▸ hpa) ?_
    · rw [f.src_eq]
      exact h₀ α
    · rw [f.tgt_eq]
      exact hpb
  · obtain ⟨b, rfl, hbα⟩ := exists_app_of_isPullback sp b α
      (hpb.trans (Prod.ext (InfinityCat.const_app_one s α).symm rfl))
    obtain ⟨i, hi⟩ : ∃ i : (fibre p (s, NFin.pt m) : SSet.{u}) ≅
        fibre (familyFibreProj p s) (NFin.pt m), i.hom ≫ (fibre (familyFibreProj p s) _).ι ≫
          (fibre (p ≫ fst S NFin.{u}) s).ι = (fibre p (s, NFin.pt m)).ι := by
      have hv : (lift (SSet.const s) (𝟙 NFin.{u})).app _ (NFin.pt m) = (s, NFin.pt m) :=
        Prod.ext (InfinityCat.const_app_vertex (X := NFin.{u}) s (NFin.pt m)) rfl
      exact hv ▸ ⟨(fibreIsoOfIsPullback sp _).symm, fibreIsoOfIsPullback_inv_ι sp _⟩
    have hiv (x : (fibre p (s, NFin.pt m) : SSet.{u}) _⦋0⦌) : (i.hom.app _ x).1.1 = x.1 :=
      congrArg (fun φ => φ.app _ x) hi
    obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration
      (hp.2 s).isCoCartesianFibration (Edge.mk α hm hn)
    have hL {A B : SSet.{u}} {G : A ⟶ B} (h : IsEquivalence G) :
        PreservesColimitsOfShape (NDelta.{u} 1) G :=
      have := h.1
      have := h.2.1
      preservesColimitsOfShape_of_isEquivalence h _
    have := (hE' m).1
    have : Quasicategory (fibre p (s, NFin.pt m) : SSet.{u}) := quasicategory_of_iso i.symm
    refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hr.1 sr
      ((fibreMap F hF' s).app _ b)).2 (isCoCartesianEdge_app_of_isColimitCocone
        (hp.2 s).isCoCartesianFibration.1 (hr.2 s).isCoCartesianFibration hq (fun f => ?_) hT
        (hpT _ hT) (hL (hE' m)) (hL (hE' n)) (hL (isEquivalence_of_isIso i.hom) c z hc)
        (fun l a ha₁ haα hac => hFc a (hP l a.1 ?_ ((hpa a).trans (congrArg (Prod.mk _) haα))
          ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hp.1 sp a).2 hac))) ?_ hbα
        (.of_isPullback sp hbc))
    · obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration
        (hr.2 s).isCoCartesianFibration f
      exact ⟨T, hT, hrT f hT⟩
    · exact (congrArg Subtype.val ha₁).trans (hiv _)
    · exact Subtype.ext (hb.trans (hiv z).symm)

end RefinedNotions
