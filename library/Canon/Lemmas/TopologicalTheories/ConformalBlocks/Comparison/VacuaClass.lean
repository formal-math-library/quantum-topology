/-
The class of the vacua modular functors and their characteristic values.
-/
import Canon.Bordism.ModularFunctor.Isomorphism
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Unique
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.VacuaWeight
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.EmptySurface
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Rank
import Canon.Lemmas.RootSystem.TypeALevelWeights
import Mathlib.Data.Finsupp.Multiset

/-!
# The vacua modular functors form one class

A modular functor isomorphic to a vacua modular functor is one, so by uniqueness they are the
functors isomorphic to one of them rescaled label by label.  Their spaces have the dimension of
the vacua of any curve, the labels are as many as the Young diagrams with fewer than `N` rows
and at most `K` columns, and the integer `n` acts on an empty surface by `exp (-π i c n / 4)`,
where `c = K (N² - 1) / (K + N)`.

## Main results

* `FarTopology.ConformalBlocks.VacuaClass.of_isomorphism`, `iff_exists_isomorphism_rescale`.
* `FarTopology.ConformalBlocks.VacuaClass.finrank_obj_eq_vacua`.
* `FarTopology.ConformalBlocks.VacuaClass.natCard_levelLabel`, `natCard_levelLabel_eq_admissible`.
* `FarTopology.ConformalBlocks.VacuaClass.map_eq_smul_of_empty`.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open _root_.ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks.VacuaClass

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {V W : BordismB.ModularFunctor (LevelLabel hN K)}

/-- **An isomorphic copy of a vacua modular functor is one.** -/
theorem of_isomorphism (hV : IsVacuaModularFunctor V)
    (I : BordismB.ModularFunctor.Isomorphism V W) : IsVacuaModularFunctor W := by
  obtain ⟨e, he₁, he₂, γ, hγ, hsew⟩ := hV
  let J : ∀ X, V.obj X ≃ₗ[ℂ] W.obj X := fun X =>
    FGModuleCat.isoToLinearEquiv (I.natIso.app X)
  let e' : SectionIdentification W := fun X => (J X).symm.trans (e X)
  have hJ : ∀ X (y : V.obj X), e' X (J X y) = e X y := fun X y => by simp [e']
  refine ⟨e', fun X Y f x => ?_, fun X Y x y => ?_, γ, hγ, fun S S' p q g G m c hc => ?_⟩
  · obtain ⟨y, rfl⟩ := (J X).surjective x
    have h : W.map f (J X y) = J Y (V.map f y) :=
      (ConcreteCategory.congr_hom (I.natIso.hom.naturality f) y).symm
    rw [h, hJ, hJ]
    exact he₁ X Y f y
  · obtain ⟨a, rfl⟩ := (J X).surjective x
    obtain ⟨b, rfl⟩ := (J Y).surjective y
    have h : W.unionIso X Y (J (X.sum Y) ((V.unionIso X Y).symm (a ⊗ₜ b))) = J X a ⊗ₜ J Y b :=
      (I.unionIso_app X Y _).trans
        (congrArg (TensorProduct.map (J X).toLinearMap (J Y).toLinearMap)
          ((V.unionIso X Y).apply_symm_apply _))
    rw [← h, LinearEquiv.symm_apply_apply, hJ, hJ, hJ]
    exact he₂ X Y a b
  · obtain ⟨h, hh, hev⟩ := hsew S S' p q g G m c hc
    refine ⟨h, hh, hev.mono fun t ht ⟨l, x⟩ => ?_⟩
    obtain ⟨y, rfl⟩ := (J (Labeled.mk S' l)).surjective x
    show IsSewnAt G γ h t l c (e' _ (J _ y)).1 fun μ => (e' _ (W.glueIso G l (J _ y) μ)).1
    have hg : (fun μ => (e' _ (W.glueIso G l (J _ y) μ)).1) =
        fun μ => (e _ (V.glueIso G l y μ)).1 :=
      funext fun μ => congrArg Subtype.val
        ((congrArg (e' _) (I.glueIso_app G l y μ)).trans (hJ _ _))
    rw [hJ, hg]
    exact ht ⟨l, y⟩

/-- **The class of a vacua modular functor**: the functors isomorphic to it after a rescaling of
its glueing, label by label. -/
theorem iff_exists_isomorphism_rescale (hV : IsVacuaModularFunctor V) :
    IsVacuaModularFunctor W ↔ ∃ a : LevelLabel hN K → ℂˣ,
      Nonempty (BordismB.ModularFunctor.Isomorphism (ConformalBlocks.rescale a V) W) :=
  ⟨hV.exists_isomorphism_rescale, fun ⟨a, ⟨I⟩⟩ => of_isomorphism (hV.rescale a) I⟩

/-- **The spaces have the dimension of the vacua** of any pointed curve on the surface, whatever
the number of its further points, which carry the trivial label. -/
theorem finrank_obj_eq_vacua (hV : IsVacuaModularFunctor V)
    (X : Labeled (LevelLabel hN K)) {m : ℕ} (c : PointedCurve X.toMarkedSurface m) :
    Module.finrank ℂ (V.obj X) = Module.finrank ℂ (vacua hN c (labelWeight X)) := by
  obtain ⟨e, -⟩ := hV
  rw [(e X).finrank_eq]
  exact finrank_flatSections hN _ c

/-- **The labels are `(N - 1 + K).choose K`**: the dominant weights with `(θ, λ) ≤ K` are the
ways to write `K` as an ordered sum of `N` natural numbers. -/
theorem natCard_levelLabel : Nat.card (LevelLabel hN K) = (N - 1 + K).choose K := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  have hcard : Nat.card {P : Fin (r + 1) → ℕ // ∑ i, P i = K} = (r + K).choose K := by
    rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin (r + 1)) K), Nat.card_eq_fintype_card,
      Sym.card_sym_eq_choose]
    simp [Nat.add_right_comm]
  rw [Nat.add_sub_cancel, ← hcard]
  have hs : ∀ a : LevelLabel hN K, (∑ i, (a.weight.1 i).toNat) ≤ K := fun a => by
    have h : (↑(∑ i, (a.weight.1 i).toNat) : ℤ) ≤ K := by
      rw [Nat.cast_sum]
      rw [Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (a.nonneg_and_sum_le.1 i)]
      exact a.nonneg_and_sum_le.2
    exact_mod_cast h
  refine Nat.card_eq_of_bijective (fun a => ⟨Fin.snoc (fun i : Fin r => (a.weight.1 i).toNat)
    (K - ∑ i : Fin r, (a.weight.1 i).toNat), ?_⟩) ⟨fun a b h => ?_, fun P => ?_⟩
  · rw [Fin.sum_snoc]
    exact Nat.add_sub_cancel' (hs a)
  · refine Subtype.ext (funext fun i : Fin r => ?_)
    have h' := congrFun (congrArg Subtype.val h) i.castSucc
    simp only [Fin.snoc_castSucc] at h'
    have := a.nonneg_and_sum_le.1 i
    have := b.nonneg_and_sum_le.1 i
    show a.weight.1 i = b.weight.1 i
    omega
  · have hP := P.2
    rw [Fin.sum_univ_castSucc] at hP
    refine ⟨⟨fun i : Fin r => ((P.1 i.castSucc : ℕ) : ℤ),
      (QuantumGroup.CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
        ⟨fun i => Nat.cast_nonneg _, ?_⟩⟩, Subtype.ext ?_⟩
    · show ∑ i : Fin r, ((P.1 i.castSucc : ℕ) : ℤ) ≤ K
      rw [← Nat.cast_sum]
      exact_mod_cast (Nat.le_add_right _ _).trans_eq hP
    · show Fin.snoc (fun i : Fin r => (((P.1 i.castSucc : ℕ) : ℤ)).toNat)
        (K - ∑ i : Fin r, (((P.1 i.castSucc : ℕ) : ℤ)).toNat) = P.1
      simp only [Int.toNat_natCast]
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        omega
      · rw [Fin.snoc_castSucc]

/-- **As many labels as Young diagrams** with fewer than `N` rows and at most `K` columns, which
is the number of independent vectors on the torus of a modular functor on these labels. -/
theorem natCard_levelLabel_eq_admissible :
    Nat.card (LevelLabel hN K) = Nat.card (YoungDiagram.admissible N K) :=
  (YoungDiagram.natCard_admissible hN).symm

/-- **On an empty surface every morphism with integer `n` acts by `exp (-π i c n / 4)`**, with
`c = K (N² - 1) / (K + N)`, at every `N` and `K`. -/
theorem map_eq_smul_of_empty (hV : IsVacuaModularFunctor V) (X : Labeled (LevelLabel hN K))
    [IsEmpty X.toMarkedSurface.surface.carrier] (f : X ⟶ X) (x : V.obj X) :
    V.map f x = Complex.exp (-((Real.pi : ℂ) * Complex.I *
      ((K : ℂ) * ((N : ℂ) ^ 2 - 1) / ((K : ℂ) + N)) * f.toMorphism.weight) / 4) • x := by
  obtain ⟨e, he, -, -⟩ := hV
  have := EmptySurface.isEmpty_pointIndex X.toMarkedSurface
  set z : ℂ := frameFactor (centralCharge N K) 0 f.toMorphism.weight with hz
  have hz' : z = Complex.exp (-((Real.pi : ℂ) * Complex.I *
      ((K : ℂ) * ((N : ℂ) ^ 2 - 1) / ((K : ℂ) + N)) * f.toMorphism.weight) / 4) := by
    rw [hz, frameFactor, centralCharge]
    congr 1
    ring
  rw [← hz']
  refine (e X).injective ?_
  rw [map_smul, EmptySurface.eq_constantSection _ _ (e X (V.map f x)) isEmptyElim,
    EmptySurface.eq_constantSection _ _ (z • e X x) isEmptyElim]
  refine congrArg (EmptySurface.constantSection _ _) ?_
  exact VacuaWeight.value_of_isSectionImage_empty (he X X f x) isEmptyElim

end FarTopology.ConformalBlocks.VacuaClass

end
