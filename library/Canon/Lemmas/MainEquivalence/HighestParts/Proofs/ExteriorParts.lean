import Canon.Lemmas.MainEquivalence.HighestParts.Exactness
import Canon.Lemmas.MainEquivalence.HighestParts.Existence
import Canon.Lemmas.MainEquivalence.HighestParts.IrreducibleParts
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.ExteriorSums
import Canon.Lemmas.MainEquivalence.HighestParts.RestrictedParts
import Canon.Lemmas.MainEquivalence.Parabolic.LeviInclusions
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellMatrix
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Weights
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Highest parts of exterior products

Let `M` be a Levi subgroup of a connected reductive group `G`. The highest part of an exterior
product of representations of `G` is the exterior product of the highest parts.

## Main results

* `MainEquivalence.HighestPart.exists_exteriorProduct_iso`
* `MainEquivalence.HighestPart.exists_exteriorProduct_simple`: the highest parts of the irreducible
  representations of a power of `G`.
-/

universe u

open CategoryTheory MonoidalCategory Limits HopfAlgebra FDComod LanglandsStatement LanglandsTheory
  SatakeTheory DerivedGeometry
open SatakeTheory.Parabolic (fixedIdeal innerAction)
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

section Restrict

variable {k H K L₀ L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K] [CommRing L₀] [HopfAlgebra k L₀] [CommRing L] [HopfAlgebra k L]
  {ψ₀ : H →ₐc[k] AddMonoidAlgebra k ℤ} {ψ : K →ₐc[k] AddMonoidAlgebra k ℤ} {j₀ : H →ₐc[k] L₀}
  {j : K →ₐc[k] L}

/-- The tensor product of representations in one degree. -/
def ofDegreeμIso (V W : FDComod.{u, u} k H) (v w : ℤ) :
    corestrictObj (ofDegree k H v) V ⊗ corestrictObj (ofDegree k H w) W ≅
      corestrictObj (ofDegree k H (v + w)) (V ⊗ W) :=
  isoOfLinearEquiv (M := corestrictObj (ofDegree k H v) V ⊗ corestrictObj (ofDegree k H w) W)
    (N := corestrictObj (ofDegree k H (v + w)) (V ⊗ W)) (LinearEquiv.refl k (V ⊗[k] W))
      (LinearMap.ext fun x => (LinearMap.congr_fun (tensorCoact_ofDegree V W v w) x).symm.trans
        (LinearMap.congr_fun (LinearMap.rTensor_id (R := k) (M := _) (N := V ⊗[k] W)) _).symm)

/-- **The highest part of an exterior product** is the exterior product of the highest parts. -/
theorem HighestPart.exists_exteriorProduct_iso {n : ℕ} {p : Fin n → (H →ₐc[k] K)}
    {p' : Fin n → (L₀ →ₐc[k] L)} (D : HighestPart ψ j) (D₀ : HighestPart ψ₀ j₀)
    (hψ : ∀ a, ψ.comp (p a) = ψ₀) (hj : ∀ a, j.comp (p a) = (p' a).comp j₀)
    {U : Fin n → FDComod.{u, u} k H} {w : Fin n → ℤ}
    (hU : ∀ a, levelRepresentations ψ₀ (corestrictObj (ofDegree k H (w a)) (U a))) :
    ∃ hV : levelRepresentations ψ (corestrictObj (ofDegree k K (∑ a, w a)) (exteriorProduct p U)),
      Nonempty (D.functor.obj ⟨_, hV⟩ ≅ exteriorProduct p' fun a => D₀.functor.obj ⟨_, hU a⟩) := by
  have key : ∃ V : (levelRepresentations ψ).FullSubcategory, Nonempty (V.obj ≅
      corestrictObj (ofDegree k K (∑ a, w a)) (exteriorProduct p U)) ∧
        Nonempty (D.functor.obj V ≅ exteriorProduct p' fun a => D₀.functor.obj ⟨_, hU a⟩) := by
    induction n with
    | zero =>
      refine ⟨𝟙_ _, ⟨?_⟩, ⟨(Functor.Monoidal.εIso D.functor).symm⟩⟩
      rw [Fin.sum_univ_zero]
      exact ofDegreesεIso k K
    | succ n ih =>
      obtain ⟨V, ⟨i⟩, ⟨e⟩⟩ := ih (fun a => hψ a.succ) (fun a => hj a.succ) fun a => hU a.succ
      obtain ⟨r⟩ := D.exists_restrict_iso D₀ (hψ 0) (hj 0)
      let V₀ : (levelRepresentations ψ₀).FullSubcategory := ⟨_, hU 0⟩
      refine ⟨(restrictLevels (hψ 0)).obj V₀ ⊗ V, ⟨?_⟩, ⟨?_⟩⟩
      · rw [Fin.sum_univ_succ, exteriorProduct, List.ofFn_succ]
        let c : H →ₗc[k] K ⊗[k] AddMonoidAlgebra k ℤ := (ofDegree k K (w 0)).comp (p 0).toCoalgHom
        let t : corestrictObj (gradedMap (p 0)).toCoalgHom (corestrictObj (ofDegree k H (w 0))
            (U 0)) ≅ corestrictObj (ofDegree k K (w 0)) (corestrictObj (p 0).toCoalgHom (U 0)) :=
          corestrictObjComp (h := c) (fun _ => rfl) _ ≪≫
            (corestrictObjComp (h := c) (fun _ => rfl) _).symm
        exact (t ⊗ᵢ i) ≪≫ ofDegreeμIso _ _ _ _
      · rw [exteriorProduct, List.ofFn_succ]
        exact (Functor.Monoidal.μIso D.functor _ _).symm ≪≫ ((r.app V₀).symm ⊗ᵢ e)
  obtain ⟨V, ⟨i⟩, ⟨e⟩⟩ := key
  exact ⟨(levelRepresentations ψ).prop_of_mono i.inv V.property, ⟨(D.functor.mapIso
    ((levelRepresentations ψ).isoMk i.symm)) ≪≫ e⟩⟩

/-- The highest part of a representation in degree `w` is zero if and only if `w` is not a
weight. -/
theorem HighestPart.subsingleton_functor_obj_iff (D : HighestPart ψ j) {V : FDComod.{u, u} k K}
    {w : ℤ} (hV : levelRepresentations ψ (corestrictObj (ofDegree k K w) V)) :
    Subsingleton (D.functor.obj ⟨_, hV⟩) ↔ weightSpace ψ V w = ⊥ := by
  let i : D.functor.obj ⟨_, hV⟩ →ₗ[k] V := Hom.toLinearMap (D.incl.app ⟨_, hV⟩)
  have hi : Function.Injective i := D.injective _
  have hr : LinearMap.range i = weightSpace ψ V w := Submodule.ext fun v => by
    have h := mem_weightSpace_levelCocharacter (ψ := ψ) (V := V) (w := w) (n := 0) (v := v)
    rw [zero_add] at h
    exact (SetLike.ext_iff.1 (D.range_eq ⟨_, hV⟩) v).trans h
  rw [← hr, LinearMap.range_eq_bot]
  exact ⟨fun _ => LinearMap.ext fun v => (congrArg i (Subsingleton.elim v 0)).trans (map_zero i),
    fun h => ⟨fun x y => hi (by rw [h]; rfl)⟩⟩

/-- Exterior products of representations that are not zero are not zero. -/
theorem nontrivial_exteriorProduct {n : ℕ} (p : Fin n → (H →ₐc[k] K))
    {U : Fin n → FDComod.{u, u} k H} (hU : ∀ a, Nontrivial (U a)) :
    Nontrivial (exteriorProduct p U) := by
  induction n with
  | zero => exact inferInstanceAs (Nontrivial k)
  | succ n ih =>
    rw [exteriorProduct, List.ofFn_succ]
    have := hU 0
    have := ih (fun a => p a.succ) fun a => hU a.succ
    exact Module.FaithfullyFlat.lTensor_nontrivial k (U 0)
      (exteriorProduct (fun a => p a.succ) fun a => U a.succ)

end Restrict

section Simple

variable {k A A' K K' Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A]
  [HopfAlgebra k A] [Algebra.FiniteType k A] [ConnectedSpace (PrimeSpectrum A)] [CommRing A']
  [HopfAlgebra k A'] [CommRing K] [HopfAlgebra k K] [CommRing K'] [HopfAlgebra k K']
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hA : IsReductive k A)
  {T : BorelTorus k A Λ} {l : Λ →+ ℤ} (hl : T.IsDominant l) {j : A →ₐc[k] A'}
  (hj : Function.Surjective j) (hker : RingHom.ker j = fixedIdeal (innerAction T.torus) l)
  {T' : BorelTorus k A' Λ} (hT : T'.torus.comp j = T.torus)
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0})

include hA hl in
/-- The weights of an irreducible representation are bounded by its highest weight. -/
theorem levelRepresentations_of_isHighestWeight {V : FDComod.{u, u} k A} [Simple V] {μ : Λ}
    (hμ : T.IsHighestWeight V μ) :
    levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)
      (corestrictObj (ofDegree k A (l μ)) V) := by
  have h : HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (l μ) V.toComod :=
    hasWeightsLE_comp_iff.2 fun χ hχ => by
      by_contra h
      exact hχ.not_ge (apply_le_of_isHighestWeight hA T hl hμ h)
  exact fun n hn => (Submodule.eq_bot_iff _).2 fun v hv =>
    ((act_weightFunctional_eq _ V (mem_weightSpace_levelCocharacter.1 hv) _).trans
      (if_pos rfl)).symm.trans ((congrArg (TensorProduct.rid k V)
        (h _ (lt_add_of_pos_left _ hn) v)).trans (map_zero _))

include hA hl hj hker hT hpos

/-- **The highest parts of the irreducible representations of a power** of a connected reductive
group. -/
theorem HighestPart.exists_exteriorProduct_simple {n : ℕ}
    (e : affineGroupFunctor k K ≅ powerGroup k A (n + 1)) {p : Fin (n + 1) → (A →ₐc[k] K)}
    (hp : ∀ (R : CommAlgCat.{u} k) (g : Points k K R) i,
      (e.hom.app R).hom g i = pointsPrecomp (p i) R g) {p' : Fin (n + 1) → (A' →ₐc[k] K')}
    {jn : K →ₐc[k] K'} (hjn : ∀ a, jn.comp (p a) = (p' a).comp j)
    {ψ : K →ₐc[k] AddMonoidAlgebra k ℤ}
    (hψ : ∀ a, ψ.comp (p a) = (AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)
    (D : HighestPart ψ jn) (U : FDComod.{u, u} k K) [Simple U] {w : ℤ}
    (hU : levelRepresentations ψ (corestrictObj (ofDegree k K w) U)) :
    ∃ (V : Fin (n + 1) → FDComod.{u, u} k A) (V' : Fin (n + 1) → FDComod.{u, u} k A')
      (μ : Fin (n + 1) → Λ), (∀ a, Simple (V a) ∧ T.IsHighestWeight (V a) (μ a)) ∧
        (∀ a, Simple (V' a) ∧ T'.IsHighestWeight (V' a) (μ a)) ∧
        Nonempty (U ≅ exteriorProduct p V) ∧
        (∑ a, l (μ a) = w ∧ Nonempty (D.functor.obj ⟨_, hU⟩ ≅ exteriorProduct p' V') ∨
          ∑ a, l (μ a) < w ∧ IsZero (D.functor.obj ⟨_, hU⟩)) := by
  obtain ⟨-, h⟩ := exists_sum_exterior hA e hp
  obtain ⟨m, S, b, V, ⟨hb⟩, ⟨i⟩, hV, hS⟩ := h U
  obtain ⟨a, ⟨u⟩⟩ : ∃ a, Nonempty (U ≅ exteriorProduct p (V a)) := by
    obtain ⟨a, ha⟩ : ∃ a, b.ι a ≠ 0 := by
      by_contra! h
      refine id_nonzero U (i.inv_hom_id.symm.trans ?_)
      rw [← Category.id_comp i.hom, ← IsBilimit.total hb, Finset.sum_eq_zero fun a _ => by
        rw [h, comp_zero], zero_comp, comp_zero]
    have : Mono (b.ι a ≫ i.hom) := inferInstance
    have : IsIso (b.ι a ≫ i.hom) := isIso_of_mono_of_nonzero fun h => ha
      ((cancel_mono i.hom).1 (h.trans zero_comp.symm))
    exact ⟨a, ⟨(asIso (b.ι a ≫ i.hom)).symm ≪≫ (hS a).some⟩⟩
  have : Algebra.Smooth k A := hA.1
  obtain ⟨κ, _, R, -, _, ⟨G⟩⟩ := hA.exists_rootDecomposition T.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus
      hA hξ
  obtain ⟨b, F, -, -, hF⟩ := G.exists_triangularFrame_borelLie
  have := hV a
  choose μ hμ _ using fun c => BorelTorus.existsUnique_isHighestWeight hF (V a c)
  obtain ⟨π, ι, ρ, ζ, hD, rfl⟩ := exists_isLeviDatum hj hker
  obtain ⟨D₀⟩ := hD.nonempty_highestPart
  have hb (c) := levelRepresentations_of_isHighestWeight hA hl (hμ c)
  have h₀ (c) := (D₀.isHighestWeight_functor_obj hA hl hD hT hpos (hμ c) (hb c)).2.1 rfl
  obtain ⟨hW, ⟨t⟩⟩ := D.exists_exteriorProduct_iso D₀ hψ hjn hb
  refine ⟨V a, _, μ, fun c => ⟨hV a c, hμ c⟩, h₀, ⟨u⟩, ?_⟩
  have hU' {w : ℤ} : levelRepresentations ψ (corestrictObj (ofDegree k K w) U) ↔
      levelRepresentations ψ (corestrictObj (ofDegree k K w) (exteriorProduct p (V a))) :=
    (levelRepresentations ψ).prop_iff_of_iso ((corestrict (ofDegree k K w)).mapIso u)
  have hn {W : FDComod.{u, u} k K} {w n : ℤ} (h : levelRepresentations ψ
      (corestrictObj (ofDegree k K w) W)) (hn : w < n) : weightSpace ψ W n = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun v hv => (Submodule.eq_bot_iff _).1 (h (n - w) (by omega)) v
      (mem_weightSpace_levelCocharacter.2 (by rwa [sub_add_cancel]))
  rcases lt_trichotomy (∑ c, l (μ c)) w with h | h | h
  · have := (D.subsingleton_functor_obj_iff hU).2 (hn (hU'.2 hW) h)
    exact .inr ⟨h, (IsZero.iff_id_eq_zero _).2 (hom_ext (LinearMap.ext fun v =>
      Subsingleton.elim (α := D.functor.obj ⟨_, hU⟩) _ _))⟩
  · subst h
    exact .inl ⟨rfl, ⟨D.functor.mapIso ((levelRepresentations ψ).isoMk (X := ⟨_, hU⟩) (Y := ⟨_, hW⟩)
      ((corestrict (ofDegree k K _)).mapIso u)) ≪≫ t⟩⟩
  · have h₁ := (D.subsingleton_functor_obj_iff hW).2 (hn (hU'.1 hU) h)
    have h₂ := nontrivial_exteriorProduct p' fun c => not_subsingleton_iff_nontrivial.1 fun h =>
      have := (h₀ c).1
      id_nonzero (D₀.functor.obj ⟨_, hb c⟩) (hom_ext (LinearMap.ext fun v => h.elim _ _))
    exact (not_subsingleton _ (linearEquivOfIso t).symm.injective.subsingleton).elim

end Simple

end MainEquivalence

end
