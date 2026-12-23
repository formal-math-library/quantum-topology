import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.Comodule.Tannaka.CorestrictionEquivalence
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.PowerStack
import Canon.Lemmas.SatakeTheory.Existence.Representations.PowerProjections
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Representations of a power as retracts of exterior products

Let `G` be a connected reductive group over an algebraically closed field of characteristic zero.
The representations of `Gⁿ⁺¹` are semisimple and the simple ones are exterior products of
representations of `G`, one for each factor.  A sum of exterior products `Aⱼ ⊠ Bⱼ` is a retract of
`(⨁ A) ⊠ (⨁ B)`, so every representation of `Gⁿ⁺¹` is a retract of an exterior product.

## Main results

* `SatakeTheory.exists_retract_exterior`
-/

universe u v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory Limits DerivedGeometry LanglandsStatement LanglandsTheory
  HopfAlgebra
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

section General

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
  [Category.{v₃} E] [MonoidalCategory E]

/-- A monoidal functor takes a product of objects to the product of the values. -/
theorem nonempty_foldr_ofFn_iso [MonoidalCategory C] (F : C ⥤ E) [F.Monoidal] {n : ℕ}
    {X : Fin n → C} {Y : Fin n → E} (h : ∀ i, Nonempty (F.obj (X i) ≅ Y i)) :
    Nonempty (F.obj ((List.ofFn X).foldr (· ⊗ ·) (𝟙_ C)) ≅
      (List.ofFn Y).foldr (· ⊗ ·) (𝟙_ E)) := by
  induction n with
  | zero => exact ⟨(Functor.Monoidal.εIso F).symm⟩
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact ⟨(Functor.Monoidal.μIso F _ _).symm ≪≫
      ((h 0).some ⊗ᵢ (ih fun i => h i.succ).some)⟩

/-- A sum of products `F Uᵢ ⊗ G Vᵢ` is a retract of the product `F (⨁ U) ⊗ G (⨁ V)`. -/
theorem nonempty_retract_tensor_biproduct [Preadditive C] [HasFiniteBiproducts C] [Preadditive D]
    [HasFiniteBiproducts D] [Preadditive E] [MonoidalPreadditive E] (F : C ⥤ E)
    [F.PreservesZeroMorphisms] (G : D ⥤ E) [G.PreservesZeroMorphisms] {n : ℕ} {S : Fin n → E}
    {b : Bicone S} (hb : b.IsBilimit) {U : Fin n → C} {V : Fin n → D}
    (h : ∀ i, Nonempty (S i ≅ F.obj (U i) ⊗ G.obj (V i))) :
    Nonempty (Retract b.pt (F.obj (⨁ U) ⊗ G.obj (⨁ V))) := by
  let e : ∀ i, S i ≅ F.obj (U i) ⊗ G.obj (V i) := fun i => (h i).some
  have h0 : ∀ i j, (F.map (biproduct.ι U i) ⊗ₘ G.map (biproduct.ι V i)) ≫
      (F.map (biproduct.π U j) ⊗ₘ G.map (biproduct.π V j)) ≫ (e j).inv ≫ b.ι j =
        if i = j then (e i).inv ≫ b.ι i else 0 := by
    intro i j
    rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, ← F.map_comp, ← G.map_comp]
    split_ifs with hij
    · subst hij
      simp
    · simp [biproduct.ι_π_ne _ hij]
  refine ⟨{ i := ∑ i, b.π i ≫ (e i).hom ≫ (F.map (biproduct.ι U i) ⊗ₘ G.map (biproduct.ι V i))
            r := ∑ i, (F.map (biproduct.π U i) ⊗ₘ G.map (biproduct.π V i)) ≫ (e i).inv ≫ b.ι i
            retract := ?_ }⟩
  rw [← IsBilimit.total hb, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum]
  simp [h0, comp_ite]

end General

variable {k : Type u} [Field k]

/-- Corestriction along a second map takes an exterior product to that along the composites. -/
theorem nonempty_corestrict_foldr_iso {A B C : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
    [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] (g : B →ₐc[k] C) {n : ℕ}
    {f : Fin n → (A →ₐc[k] B)} {h : Fin n → (A →ₐc[k] C)} (hh : ∀ i, g.comp (f i) = h i)
    (U : Fin n → FDComod.{u, u} k A) :
    Nonempty ((FDComod.corestrict g.toCoalgHom).obj ((List.ofFn fun i =>
        FDComod.corestrictObj (f i).toCoalgHom (U i)).foldr (· ⊗ ·) (𝟙_ _)) ≅
      (List.ofFn fun i => FDComod.corestrictObj (h i).toCoalgHom (U i)).foldr (· ⊗ ·) (𝟙_ _)) := by
  refine nonempty_foldr_ofFn_iso _ fun i => ?_
  rw [← hh i]
  refine ⟨FDComod.isoOfLinearEquiv (LinearEquiv.refl k (U i)) (LinearMap.ext fun v => ?_)⟩
  exact (LinearMap.congr_fun (LinearMap.lTensor_comp (U i).carrier (g : B →ₗ[k] C)
    (f i : A →ₗ[k] B)) ((U i).coact v)).trans
      (LinearMap.congr_fun (LinearMap.rTensor_id C (U i).carrier) _).symm

variable {H K : Type u} [CommRing H] [HopfAlgebra k H] [CommRing K] [HopfAlgebra k K]

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- If the representations of `G` are semisimple, some group with the points of `Gⁿ⁺¹` has
semisimple representations, which are retracts of exterior products. -/
theorem exists_power_retract [IsAlgClosed k]
    (hH : ∀ M : FDComod.{u, u} k H, FDComod.IsActSemisimple M) (n : ℕ) :
    ∃ (K : Type u) (_ : CommRing K) (_ : HopfAlgebra k K) (q : Fin (n + 1) → (H →ₐc[k] K)),
      (∀ R : CommAlgCat.{u} k,
        Function.Bijective fun (g : Points k K R) i => pointsPrecomp (q i) R g) ∧
      (∀ M : FDComod.{u, u} k K, FDComod.IsActSemisimple M) ∧
      ∀ M : FDComod.{u, u} k K, ∃ U : Fin (n + 1) → FDComod.{u, u} k H, Nonempty (Retract M
        ((List.ofFn fun i => FDComod.corestrictObj (q i).toCoalgHom (U i)).foldr (· ⊗ ·)
          (𝟙_ _))) := by
  induction n with
  | zero =>
    refine ⟨H, inferInstance, inferInstance, fun _ => BialgHom.id k H, fun R =>
      (Equiv.funUnique (Fin 1) (Points k H R)).symm.bijective, hH,
        fun M => ⟨fun _ => M, ⟨.ofIso (?_ ≪≫ (ρ_ _).symm)⟩⟩⟩
    exact FDComod.isoOfLinearEquiv (LinearEquiv.refl k M) <| LinearMap.ext fun v =>
      (LinearMap.congr_fun (LinearMap.lTensor_id M.carrier H) (M.coact v)).trans
        (LinearMap.congr_fun (LinearMap.rTensor_id H M.carrier) _).symm
  | succ n ih =>
    obtain ⟨K, _, _, q, hq, hK, hU⟩ := ih
    let π₁ := FDComod.includeLeftBialgHom k H K
    let π₂ := FDComod.includeRightBialgHom k H K
    refine ⟨H ⊗[k] K, inferInstance, inferInstance, Fin.cons π₁ fun i => π₂.comp (q i),
      fun R => ?_, FDComod.isActSemisimple_externalTensor hH hK, fun M => ?_⟩
    · convert ((Fin.consEquiv fun _ => Points k H R).bijective.comp
        (Function.bijective_id.prodMap (hq R))).comp (bijective_pointsPair_tensor K R) using 1
      funext p i
      exact Fin.cases rfl (fun _ => rfl) i
    · obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ :=
        (FDComod.isActSemisimple_externalTensor hH hK M).isSemisimpleObject
      have : (FDComod.corestrict π₁.toCoalgHom).PreservesZeroMorphisms :=
        ⟨fun _ _ => FDComod.hom_ext rfl⟩
      have : (FDComod.corestrict π₂.toCoalgHom).PreservesZeroMorphisms :=
        ⟨fun _ _ => FDComod.hom_ext rfl⟩
      choose A B _ _ hAB using fun i => have := hS i; FDComod.exists_iso_externalTensor hH hK (S i)
      obtain ⟨r⟩ := nonempty_retract_tensor_biproduct (FDComod.corestrict π₁.toCoalgHom)
        (FDComod.corestrict π₂.toCoalgHom) hb hAB
      obtain ⟨U, ⟨s⟩⟩ := hU (⨁ B)
      obtain ⟨t⟩ := nonempty_corestrict_foldr_iso π₂ (fun i => rfl) U (f := q)
      refine ⟨Fin.cons (⨁ A) U, ⟨(Retract.ofIso e).trans (r.trans ?_)⟩⟩
      rw [List.ofFn_succ]
      exact ((s.map (FDComod.corestrict π₂.toCoalgHom)).trans (.ofIso t)).map (tensorLeft _)

/-- **Every representation of a power of a connected reductive group is a retract of an exterior
product** of representations of the group. -/
theorem exists_retract_exterior [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {n : ℕ} (e : affineGroupFunctor k K ≅ powerGroup k H (n + 1))
    {p : Fin (n + 1) → (H →ₐc[k] K)} (hp : ∀ (R : CommAlgCat.{u} k) (g : Points k K R) i,
      (e.hom.app R).hom g i = pointsPrecomp (p i) R g) (M : FDComod.{u, u} k K) :
    ∃ U : Fin (n + 1) → FDComod.{u, u} k H, Nonempty (Retract M ((List.ofFn fun i =>
      FDComod.corestrictObj (p i).toCoalgHom (U i)).foldr (· ⊗ ·) (𝟙_ _))) := by
  have := hH.1
  obtain ⟨K', _, _, q, hq, -, hU⟩ := exists_power_retract (fun M => hH.isActSemisimple M) n
  obtain ⟨e', he'⟩ := exists_powerIso hq
  obtain ⟨β, hb, hβ⟩ := exists_bijective_pointsPrecomp_eq (e ≪≫ e'.symm)
  have hpq : ∀ i, β.comp (q i) = p i := fun i => bialgHom_ext_points fun R g =>
    (congrArg (pointsPrecomp (q i) R) (hβ R g).symm).trans ((he' R _ i).symm.trans
      ((congrFun (ConcreteCategory.congr_hom (e'.inv_hom_id_app R) ((e.hom.app R).hom g)) i).trans
        (hp R g i)))
  have := FDComod.isEquivalence_corestrict β.toCoalgHom hb
  obtain ⟨U, ⟨r⟩⟩ := hU ((FDComod.corestrict β.toCoalgHom).objPreimage M)
  obtain ⟨t⟩ := nonempty_corestrict_foldr_iso β hpq U
  exact ⟨U, ⟨(Retract.ofIso ((FDComod.corestrict β.toCoalgHom).objObjPreimageIso M).symm).trans
    ((r.map _).trans (.ofIso t))⟩⟩

end SatakeTheory

end
