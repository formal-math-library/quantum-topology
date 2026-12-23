import Canon.Lemmas.StableMappingClass.RationalLoop.FreeChains
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.ChainClass
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains

/-!
# Integral and rational chains, and chains of a colimit

The singular chains of a space lie in the free simplicial rational vector space of its singular
set, and have a positive multiple of every element. A chain of a stage of a sequence of simplicial
sets that bounds in the colimit bounds at a later stage.

## Main definitions

* `StableMappingClass.rationalChain`: the rational chain of an integral one.

## Main results

* `StableMappingClass.exists_boundary_eq_nsmul`: from rational to integral boundaries.
* `StableMappingClass.exists_stage_boundary`: boundaries in a colimit appear at a stage.
-/

open CategoryTheory Limits Opposite Simplicial Canon StableMappingClass.RationalLoop

noncomputable section

namespace StableMappingClass

section Space

variable {Y Z : TopCat.{0}} {n : ℕ}

/-- The rational chain of an integral singular chain. -/
def rationalChain (Y : TopCat.{0}) (n : ℕ) :
    singularChains Y n →+ (freeS.obj (TopCat.toSSet.obj Y)).obj (op ⦋n⦌) :=
  evalChain fun σ => simplexElt ((Y.toSSetObjEquiv (op ⦋n⦌)).symm σ)

/-- The rational chain of a simplex. -/
@[simp]
theorem rationalChain_toChain (σ : SingularSimplex Y n) :
    rationalChain Y n σ.toChain = simplexElt ((Y.toSSetObjEquiv (op ⦋n⦌)).symm σ) :=
  evalChain_toChain _ σ

/-- The rational chain of a boundary is the boundary. -/
theorem rationalChain_singularBoundary (c : singularChains Y (n + 1)) :
    rationalChain Y n (singularBoundary Y n c) =
      boundaryMap (freeS.obj (TopCat.toSSet.obj Y)) n (rationalChain Y (n + 1) c) := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (rationalChain Y n).comp (singularBoundary Y n))
    (g := (boundaryMap (freeS.obj (TopCat.toSSet.obj Y)) n).toAddMonoidHom.comp
      (rationalChain Y (n + 1))) fun σ => ?_) c
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, rationalChain_toChain,
    singularBoundary_toChain, map_sum, map_zsmul, boundaryMap_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·) ?_
  refine Eq.trans ?_ (map_simplexElt_face _ (SimplexCategory.δ i).op
    ((Y.toSSetObjEquiv (op ⦋n + 1⦌)).symm σ)).symm
  exact congrArg simplexElt ((Y.toSSetObjEquiv (op ⦋n⦌)).symm_apply_eq.2 rfl)

/-- The rational chain of a pushed chain is the image. -/
theorem rationalChain_pushChain (f : Y ⟶ Z) (c : singularChains Y n) :
    ((freeS.map (TopCat.toSSet.map f)).app (op ⦋n⦌)).hom (rationalChain Y n c) =
      rationalChain Z n (pushChain f.hom n c) := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := ((freeS.map (TopCat.toSSet.map f)).app (op ⦋n⦌)).hom.toAddMonoidHom.comp
      (rationalChain Y n))
    (g := (rationalChain Z n).comp (pushChain f.hom n)) fun σ => ?_) c
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, rationalChain_toChain,
    pushChain_toChain]
  exact (map_simplexElt _ _ _).trans (congrArg simplexElt
    ((Z.toSSetObjEquiv (op ⦋n⦌)).eq_symm_apply.2 rfl))

/-- The rational chain determines the chain. -/
theorem rationalChain_injective : Function.Injective (rationalChain Y n) := by
  classical
  let coeff : singularChains Y n →+ (SingularSimplex Y n →₀ ℤ) :=
    evalChain fun σ => Finsupp.single σ 1
  have hleft : ∀ c, (Finsupp.liftAddHom fun σ : SingularSimplex Y n =>
      zmultiplesHom (singularChains Y n) σ.toChain) (coeff c) = c := fun c =>
    DFunLike.congr_fun (singularChains_addHom_ext
      (f := (Finsupp.liftAddHom fun σ : SingularSimplex Y n =>
        zmultiplesHom (singularChains Y n) σ.toChain).comp coeff)
      (g := AddMonoidHom.id _) fun σ => by simp [coeff]) c
  let cast' : (SingularSimplex Y n →₀ ℤ) →+ ((TopCat.toSSet.obj Y) _⦋n⦌ →₀ ℚ) :=
    (Finsupp.mapDomain.addMonoidHom (Y.toSSetObjEquiv (op ⦋n⦌)).symm).comp
      (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ))
  have hcast : Function.Injective cast' :=
    (Finsupp.mapDomain_injective (Equiv.injective _)).comp
      (Finsupp.mapRange_injective _ Int.cast_zero Int.cast_injective)
  have hfac : ∀ c, (rationalChain Y n c : (TopCat.toSSet.obj Y) _⦋n⦌ →₀ ℚ) = cast' (coeff c) :=
    fun c => DFunLike.congr_fun (singularChains_addHom_ext (f := rationalChain Y n)
      (g := cast'.comp coeff) fun σ => by
        refine (rationalChain_toChain σ).trans (Eq.symm ?_)
        show cast' (evalChain (fun τ => Finsupp.single τ (1 : ℤ)) σ.toChain) = _
        rw [evalChain_toChain]
        show Finsupp.mapDomain _ (Finsupp.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero
          (Finsupp.single σ (1 : ℤ))) = _
        rw [Finsupp.mapRange_single, Int.cast_one]
        exact Finsupp.mapDomain_single) c
  intro a b h
  rw [← hleft a, ← hleft b, hcast ((hfac a).symm.trans (h.trans (hfac b)))]

/-- Every rational chain has a positive multiple which is integral. -/
theorem exists_rationalChain_eq_nsmul (w : (freeS.obj (TopCat.toSSet.obj Y)).obj (op ⦋n⦌)) :
    ∃ e : ℕ, 0 < e ∧ ∃ c, rationalChain Y n c = e • w := by
  have H : ∀ v : (TopCat.toSSet.obj Y) _⦋n⦌ →₀ ℚ, ∃ e : ℕ, 0 < e ∧ ∃ c, rationalChain Y n c =
      e • (show (freeS.obj (TopCat.toSSet.obj Y)).obj (op ⦋n⦌) from v) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨1, one_pos, 0, (map_zero _).trans (nsmul_zero _).symm⟩
    | add a b ha hb =>
      obtain ⟨e, he, c, hc⟩ := ha
      obtain ⟨e', he', c', hc'⟩ := hb
      refine ⟨e * e', Nat.mul_pos he he', e' • c + e • c', ?_⟩
      rw [map_add, map_nsmul, map_nsmul, hc, hc', smul_smul, smul_smul, mul_comm e' e]
      exact (nsmul_add _ _ _).symm
    | single x q =>
      refine ⟨q.den, q.den_pos, q.num • SingularSimplex.toChain (Y.toSSetObjEquiv (op ⦋n⦌) x), ?_⟩
      rw [map_zsmul, rationalChain_toChain, Equiv.symm_apply_apply]
      show (q.num • Finsupp.single x (1 : ℚ)) = q.den • Finsupp.single x q
      rw [Finsupp.smul_single, Finsupp.smul_single, zsmul_one, nsmul_eq_mul, Rat.den_mul_eq_num]
  exact H w

/-- A chain that bounds rationally has a positive multiple that bounds. -/
theorem exists_boundary_eq_nsmul {c : singularChains Y n}
    (h : ∃ w, boundaryMap (freeS.obj (TopCat.toSSet.obj Y)) n w = rationalChain Y n c) :
    ∃ e : ℕ, 0 < e ∧ ∃ u, singularBoundary Y n u = e • c := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨e, he, u, hu⟩ := exists_rationalChain_eq_nsmul w
  refine ⟨e, he, u, rationalChain_injective ?_⟩
  rw [rationalChain_singularBoundary, hu, map_nsmul, map_nsmul, hw]

end Space

section Colimit

variable {A : ℕ ⥤ SSet.{0}} {k : Cocone A} (hk : IsColimit k) {n : ℕ}

include hk

/-- An element of a stage that vanishes in the colimit vanishes at a later stage. -/
theorem exists_stage_eq_zero {r : ℕ} (v : (freeS.obj (A.obj r)).obj (op ⦋n⦌))
    (hv : ((freeS.map (k.ι.app r)).app (op ⦋n⦌)).hom v = 0) :
    ∃ (s : ℕ) (h : r ≤ s), ((freeS.map (A.map (homOfLE h))).app (op ⦋n⦌)).hom v = 0 := by
  classical
  let ι : (A.obj r) _⦋n⦌ → k.pt _⦋n⦌ := (k.ι.app r).app (op ⦋n⦌)
  have hp : ∀ p : (A.obj r) _⦋n⦌ × (A.obj r) _⦋n⦌, ∃ s, ∀ t (ht : r ≤ t), s ≤ t → ι p.1 = ι p.2 →
      (A.map (homOfLE ht)).app (op ⦋n⦌) p.1 = (A.map (homOfLE ht)).app (op ⦋n⦌) p.2 := fun p => by
    by_cases h : ι p.1 = ι p.2
    · obtain ⟨s, a, b, e⟩ := (Types.FilteredColimit.isColimit_eq_iff _
        (isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) hk)).1 h
      refine ⟨s, fun t ht hst _ => ?_⟩
      have e' := congrArg ((A.map (homOfLE hst)).app (op ⦋n⦌)) e
      simp only [Functor.comp_map, evaluation_obj_map] at e'
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← A.map_comp, ← A.map_comp] at e'
      rwa [Subsingleton.elim (homOfLE ht) (a ≫ homOfLE hst),
        show a = b from Subsingleton.elim a b] at *
    · exact ⟨0, fun t ht _ e => absurd e h⟩
  choose s hs using hp
  let S := (show (A.obj r) _⦋n⦌ →₀ ℚ from v).support
  let t := max r ((S ×ˢ S).sup s)
  have ht : r ≤ t := le_max_left _ _
  refine ⟨t, ht, ?_⟩
  let τ : (A.obj r) _⦋n⦌ → (A.obj t) _⦋n⦌ := (A.map (homOfLE ht)).app (op ⦋n⦌)
  rcases isEmpty_or_nonempty ((A.obj t) _⦋n⦌) with he | hne
  · exact Finsupp.ext fun z => he.elim z
  · let g : k.pt _⦋n⦌ → (A.obj t) _⦋n⦌ := fun z =>
      if h : ∃ x ∈ S, ι x = z then τ h.choose else Classical.arbitrary _
    show Finsupp.mapDomain τ (show (A.obj r) _⦋n⦌ →₀ ℚ from v) = 0
    rw [Finsupp.mapDomain_congr (g := g ∘ ι) fun x hx => ?_, Finsupp.mapDomain_comp,
      show Finsupp.mapDomain ι (show (A.obj r) _⦋n⦌ →₀ ℚ from v) = 0 from hv,
      Finsupp.mapDomain_zero]
    have hx' : ∃ y ∈ S, ι y = ι x := ⟨x, hx, rfl⟩
    show τ x = g (ι x)
    simp only [g, dif_pos hx']
    exact hs (x, hx'.choose) t ht ((Finset.le_sup (f := s)
      (Finset.mem_product.2 ⟨hx, hx'.choose_spec.1⟩)).trans (le_max_right _ _))
        hx'.choose_spec.2.symm

/-- Every element of the colimit comes from all late stages. -/
theorem exists_stage_lift (w : (freeS.obj k.pt).obj (op ⦋n⦌)) :
    ∃ r, ∀ s, r ≤ s → ∃ v, ((freeS.map (k.ι.app s)).app (op ⦋n⦌)).hom v = w := by
  have H : ∀ u : k.pt _⦋n⦌ →₀ ℚ, ∃ r, ∀ s, r ≤ s → ∃ v,
      ((freeS.map (k.ι.app s)).app (op ⦋n⦌)).hom v =
        (show (freeS.obj k.pt).obj (op ⦋n⦌) from u) := by
    intro u
    induction u using Finsupp.induction_linear with
    | zero => exact ⟨0, fun s _ => ⟨0, map_zero _⟩⟩
    | add a b ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨r', hr'⟩ := hb
      refine ⟨max r r', fun s hs => ?_⟩
      obtain ⟨v, hv⟩ := hr s ((le_max_left _ _).trans hs)
      obtain ⟨v', hv'⟩ := hr' s ((le_max_right _ _).trans hs)
      exact ⟨v + v', (map_add _ v v').trans (congrArg₂ (· + ·) hv hv')⟩
    | single z q =>
      obtain ⟨r, x, hx⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) hk) z
      refine ⟨r, fun s hs => ⟨Finsupp.single ((A.map (homOfLE hs)).app (op ⦋n⦌) x) q, ?_⟩⟩
      refine Finsupp.mapDomain_single.trans (congrArg (Finsupp.single · q) (Eq.trans ?_ hx))
      exact ConcreteCategory.congr_hom (congrArg (fun φ : A.obj r ⟶ k.pt => φ.app (op ⦋n⦌))
        (k.w (homOfLE hs))) x
  exact H w

/-- An element of a stage that bounds in the colimit bounds at a later stage. -/
theorem exists_stage_boundary {r : ℕ} (v : (freeS.obj (A.obj r)).obj (op ⦋n⦌))
    (hv : ∃ w, boundaryMap (freeS.obj k.pt) n w =
      ((freeS.map (k.ι.app r)).app (op ⦋n⦌)).hom v) :
    ∃ (s : ℕ) (h : r ≤ s) (w : (freeS.obj (A.obj s)).obj (op ⦋n + 1⦌)),
      boundaryMap (freeS.obj (A.obj s)) n w =
        ((freeS.map (A.map (homOfLE h))).app (op ⦋n⦌)).hom v := by
  obtain ⟨w, hw⟩ := hv
  obtain ⟨r', hr'⟩ := exists_stage_lift hk w
  obtain ⟨w', hw'⟩ := hr' (max r r') (le_max_right _ _)
  let j := homOfLE (le_max_left r r')
  obtain ⟨s, hs, h0⟩ := exists_stage_eq_zero hk (boundaryMap (freeS.obj (A.obj (max r r'))) n w' -
      ((freeS.map (A.map j)).app (op ⦋n⦌)).hom v) (by
    rw [map_sub, map_boundaryMap, hw', sub_eq_zero]
    refine hw.trans ?_
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← NatTrans.comp_app, ← Functor.map_comp,
      k.w j])
  refine ⟨s, (le_max_left r r').trans hs,
    ((freeS.map (A.map (homOfLE hs))).app (op ⦋n + 1⦌)).hom w', ?_⟩
  rw [map_sub, map_boundaryMap, sub_eq_zero] at h0
  rw [h0, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← NatTrans.comp_app, ← Functor.map_comp,
    ← A.map_comp]
  rfl

end Colimit

end StableMappingClass
