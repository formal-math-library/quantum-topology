import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Constant
import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedTrivial
import Canon.Lemmas.Comodule.TrivialInvariant
import Canon.Lemmas.MainEquivalence.Isogeny.AdjointSections

/-!
# Adjoint sections along a map of groups with a retraction of the differential

Let the Lie algebra of the second group be the sum of that of the first and of vectors fixed by the
first.  Then an adjoint section of a torsor of the second group is, on a torsor of the first that
maps to it, the sum of an adjoint section and of a combination of constant ones.

## Main definitions

* `MainEquivalence.LieRetraction`: an equivariant retraction of the differential with fixed kernel.
* `MainEquivalence.retractSections`: the retraction of adjoint sections on a punctured disc.

## Main results

* `MainEquivalence.pullback_retractSections`: it commutes with restriction.
* `MainEquivalence.exists_pullback_eq`: a section that agrees with a retraction lifts to one that
  agrees with the retracted section.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsStatement LanglandsSpectral
open scoped TensorProduct

namespace MainEquivalence

/-- The image of an element of a free module is the combination of those of the basis by its
coordinates. -/
theorem sum_coord_tmul {k A K V : Type u} [Field k] [CommRing A] [Algebra k A] [AddCommGroup K]
    [Module k K] [AddCommGroup V] [Module k V] {n : ℕ} (b : Module.Basis (Fin n) k K)
    (g : K →ₗ[k] V) (x : A ⊗[k] K) :
    ∑ i, ((Algebra.linearMap k A).comp (b.coord i)).liftBaseChange A x ⊗ₜ[k] g (b i) =
      g.lTensor A x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
  | tmul a v =>
    conv_rhs => rw [LinearMap.lTensor_tmul, ← b.sum_repr v, map_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : ((Algebra.linearMap k A).comp (b.coord i)).liftBaseChange A (a ⊗ₜ v) =
        b.repr v i • a := by
      simp [Algebra.smul_def, mul_comm]
    rw [hc, TensorProduct.smul_tmul, map_smul]

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]

/-- An equivariant retraction of the differential with kernel fixed by the first group. -/
structure LieRetraction (φ : H₂ →ₐc[k] H₁) where
  /-- The map to the Lie algebra of the first group. -/
  map : adjointComodule k H₂ →ₗ[k] adjointComodule k H₁
  map_lieMap : ∀ ξ, map (lieMap φ ξ) = ξ
  coact_ker : ∀ v, map v = 0 → (φ : H₂ →ₐ[k] H₁).toLinearMap.lTensor _
    ((adjointComodule k H₂).coact v) = v ⊗ₜ[k] 1

namespace LieRetraction

variable {φ : H₂ →ₐc[k] H₁} (p : LieRetraction φ)

/-- The difference from the retraction is fixed. -/
theorem map_sub_lieMap (v : adjointComodule k H₂) : p.map (v - lieMap φ (p.map v)) = 0 := by
  rw [map_sub, p.map_lieMap, sub_self]

/-- The coaction of the first group on the Lie algebra of the second. -/
theorem coact_eq (v : adjointComodule k H₂) : (φ : H₂ →ₐ[k] H₁).toLinearMap.lTensor _
      ((adjointComodule k H₂).coact v) =
    (lieMap φ).rTensor H₁ ((adjointComodule k H₁).coact (p.map v)) +
      (v - lieMap φ (p.map v)) ⊗ₜ[k] 1 := by
  have h : (lieMap φ).rTensor H₁ ((adjointComodule k H₁).coact (p.map v)) =
      (φ : H₂ →ₐ[k] H₁).toLinearMap.lTensor (adjointComodule k H₂)
        ((adjointComodule k H₂).coact (lieMap φ (p.map v))) := rTensor_map_adjointCoact φ _
  rw [h, ← p.coact_ker _ (p.map_sub_lieMap v), ← map_add, ← map_add]
  congr 2
  abel

/-- The retraction is equivariant. -/
theorem coact_map (v : adjointComodule k H₂) : (adjointComodule k H₁).coact (p.map v) =
    p.map.rTensor H₁ ((φ : H₂ →ₐ[k] H₁).toLinearMap.lTensor _
      ((adjointComodule k H₂).coact v)) := by
  have e : p.map ∘ₗ lieMap φ = LinearMap.id := LinearMap.ext p.map_lieMap
  rw [p.coact_eq, map_add, ← LinearMap.rTensor_comp_apply, e, LinearMap.rTensor_id,
    LinearMap.rTensor_tmul, p.map_sub_lieMap, TensorProduct.zero_tmul, add_zero,
    LinearMap.id_apply]

variable (φ) in
/-- The differential, as a map of representations of the first group. -/
def lieIncl : adjointComodule k H₁ ⟶ restrictRep φ (adjointComodule k H₂) :=
  FDComod.ofHom (N := restrictRep φ (adjointComodule k H₂)) (lieMap φ) <|
    LinearMap.ext fun ξ => (rTensor_map_adjointCoact φ ξ).symm

/-- The projection to the fixed complement. -/
def fixedMap : adjointComodule k H₂ →ₗ[k] LinearMap.ker p.map :=
  (LinearMap.id - lieMap φ ∘ₗ p.map).codRestrict _ p.map_sub_lieMap

/-- The projection subtracts the retraction. -/
theorem coe_fixedMap (v : adjointComodule k H₂) :
    (p.fixedMap v : adjointComodule k H₂) = v - lieMap φ (p.map v) :=
  rfl

/-- The projection vanishes on the Lie algebra of the first group. -/
theorem fixedMap_comp_lieMap : p.fixedMap ∘ₗ lieMap φ = 0 :=
  LinearMap.ext fun ξ => Subtype.ext (by
    rw [LinearMap.comp_apply, coe_fixedMap, p.map_lieMap, sub_self]
    rfl)

/-- The projection is equivariant. -/
theorem rTensor_fixedMap (v : adjointComodule k H₂) :
    p.fixedMap.rTensor H₁ ((φ : H₂ →ₐ[k] H₁).toLinearMap.lTensor _
      ((adjointComodule k H₂).coact v)) = p.fixedMap v ⊗ₜ[k] 1 := by
  have h : p.fixedMap (v - lieMap φ (p.map v)) = p.fixedMap v := by
    rw [map_sub, ← LinearMap.comp_apply, fixedMap_comp_lieMap, LinearMap.zero_apply, sub_zero]
  rw [p.coact_eq, map_add, ← LinearMap.rTensor_comp_apply, fixedMap_comp_lieMap,
    LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add, LinearMap.rTensor_tmul, h]

/-- The fixed part, as a map of representations of the first group. -/
def fixedPart : restrictRep φ (adjointComodule k H₂) ⟶
    FDComod.trivialRep H₁ (LinearMap.ker p.map) :=
  FDComod.ofHom (M := restrictRep φ (adjointComodule k H₂))
    (N := FDComod.trivialRep H₁ (LinearMap.ker p.map)) p.fixedMap <|
      LinearMap.ext fun v => (p.rTensor_fixedMap v).symm

/-- The retraction, as a map of representations of the first group. -/
def hom : restrictRep φ (adjointComodule k H₂) ⟶ adjointComodule k H₁ :=
  FDComod.ofHom (M := restrictRep φ (adjointComodule k H₂)) p.map <|
    LinearMap.ext fun v => p.coact_map v

end LieRetraction

section Discs

variable {φ : H₂ →ₐc[k] H₁} (p : LieRetraction φ) {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {D D' : PuncturedDiscData X}
  {P' : SchemeTorsor (hopfGroup k H₁) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P : SchemeTorsor (hopfGroup k H₂) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  (w : TorsorMapAlong φ P' P)

/-- The values of an adjoint section on a torsor that maps to the given one. -/
def valAlong : DiscSections D P →+
    totalSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P'.proj.left ⊤ ⊗[k]
      adjointComodule k H₂ where
  toFun s := (totalAlong w).toLinearMap.rTensor _ s.val
  map_zero' := map_zero _
  map_add' s t := map_add _ s.val t.val

omit [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] in
/-- The restriction of the sections of an associated bundle is bijective. -/
theorem bijective_bundleRestrict_top (V : FDComod.{u, u} k H₂) :
    Function.Bijective ((w.bundleRestrict V).app ⊤) := by
  have : IsIso (w.bundleRestrict V) := isIso_inducedHom (V := V) (V' := restrictRep φ V)
    (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P.proj.left P'.proj.left P.schemeAct
    P.schemeAct_proj P'.schemeAct P'.schemeAct_proj w.hom.left w.left_proj (AlgHom.id k H₁)
    (φ : H₂ →ₐ[k] H₁) w.changeFactor_comp (LinearEquiv.refl k V) _ Function.injective_id
    P.isTorsorAction P'.isTorsorAction
  exact ConcreteCategory.bijective_of_isIso ((w.bundleRestrict V).app ⊤)

omit [Algebra.FiniteType k H₁] in
/-- The values on the first torsor determine an adjoint section. -/
theorem injective_valAlong : Function.Injective (valAlong w) := fun _ _ h =>
  (bijective_bundleRestrict_top w (adjointComodule k H₂)).1 (Subtype.ext h)

omit [Algebra.FiniteType k H₁] in
/-- Equivariant functions on the first torsor come from adjoint sections of the second. -/
theorem exists_valAlong_eq {z : totalSections
      (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P'.proj.left ⊤ ⊗[k]
        adjointComodule k H₂}
    (hz : z ∈ equivariantSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
      P'.proj.left P'.schemeAct P'.schemeAct_proj (restrictRep φ (adjointComodule k H₂)) ⊤) :
    ∃ s : DiscSections D P, valAlong w s = z :=
  have ⟨s, hs⟩ := (bijective_bundleRestrict_top w (adjointComodule k H₂)).2 ⟨z, hz⟩
  ⟨s, congrArg Subtype.val hs⟩

/-- The map of adjoint bundles. -/
def retractHom : P.associatedBundle (adjointComodule k H₂) ⟶
    P'.associatedBundle (adjointComodule k H₁) :=
  w.bundleRestrict _ ≫ associatedBundleMap
    (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P'.proj.left P'.schemeAct
      P'.schemeAct_proj p.hom

/-- **The retraction of adjoint sections.** -/
def retractSections : DiscSections D P →ₗ[PuncturedDiscData.functionsFunctor.obj D]
    DiscSections D P' where
  toFun := (retractHom p w).app ⊤
  map_add' := map_add ((retractHom p w).app ⊤).hom
  map_smul' _ s := Scheme.Modules.Hom.app_smul (retractHom p w) _ s

/-- The values of the retraction are the retractions of the values. -/
theorem val_retractSections (s : DiscSections D P) :
    (retractSections p w s).val = p.map.lTensor _ (valAlong w s) :=
  rfl

/-- The fixed part of an adjoint section, as a section of a trivial bundle. -/
def fixedSection (s : DiscSections D P) :
    equivariantSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
      P'.proj.left P'.schemeAct P'.schemeAct_proj (FDComod.trivialRep H₁ (LinearMap.ker p.map)) ⊤ :=
  equivariantMap (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
    P'.proj.left P'.schemeAct P'.schemeAct_proj p.fixedPart ⊤
      ((w.bundleRestrict (adjointComodule k H₂)).app ⊤ s)

/-- Its values are the fixed parts of the values. -/
theorem val_fixedSection (s : DiscSections D P) :
    (fixedSection p w s).1 = p.fixedMap.lTensor _ (valAlong w s) :=
  rfl

/-- A coordinate of the fixed part of an adjoint section is a function on the disc. -/
theorem exists_toTotal_eq (ε : LinearMap.ker p.map →ₗ[k] k) (s : DiscSections D P) :
    ∃ c : Γ((testScheme (PuncturedDiscData.functionsFunctor.obj D)).left, ⊤),
      SquareRoot.toTotal (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
          P'.proj.left ⊤ c = ((Algebra.linearMap k _).comp ε).liftBaseChange _
            (p.fixedMap.lTensor _ (valAlong w s)) :=
  SquareRoot.exists_coord (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P'.proj.left
    P'.schemeAct P'.schemeAct_proj (V := FDComod.trivialRep H₁ (LinearMap.ker p.map)) (fun _ => rfl)
    ε P'.isTorsorAction.existsUnique_toTotal ⊤ (fixedSection p w s)

/-- **An adjoint section is the sum of one of the first torsor and of a fixed part.** -/
theorem exists_valAlong_eq_add {n : ℕ} (b : Module.Basis (Fin n) k (LinearMap.ker p.map))
    (s : DiscSections D P) :
    ∃ c : Fin n → Γ((testScheme (PuncturedDiscData.functionsFunctor.obj D)).left, ⊤),
      valAlong w s = (lieMap φ).lTensor _ (retractSections p w s).val +
        ∑ i, SquareRoot.toTotal (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
          P'.proj.left ⊤ (c i) ⊗ₜ (b i : adjointComodule k H₂) := by
  choose c hc using fun i => exists_toTotal_eq p w (b.coord i) s
  refine ⟨c, ?_⟩
  have e : (LinearMap.ker p.map).subtype ∘ₗ p.fixedMap = LinearMap.id - lieMap φ ∘ₗ p.map := rfl
  have h := sum_coord_tmul b (LinearMap.ker p.map).subtype (p.fixedMap.lTensor _ (valAlong w s))
  rw [← LinearMap.lTensor_comp_apply, e, LinearMap.lTensor_sub, LinearMap.lTensor_comp,
    LinearMap.lTensor_id] at h
  simp only [hc]
  exact sub_eq_iff_eq_add'.1 h.symm

/-- **Sections of the first torsor and fixed parts give sections of the second.** -/
theorem exists_valAlong_eq_of_fixed {n : ℕ} (b : Fin n → LinearMap.ker p.map)
    (t : DiscSections D P')
    (c : Fin n → Γ((testScheme (PuncturedDiscData.functionsFunctor.obj D)).left, ⊤)) :
    ∃ s : DiscSections D P, valAlong w s = (lieMap φ).lTensor _ t.val +
        ∑ i, SquareRoot.toTotal (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
          P'.proj.left ⊤ (c i) ⊗ₜ (b i : adjointComodule k H₂) := by
  refine exists_valAlong_eq w (add_mem (equivariantMap
    (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P'.proj.left P'.schemeAct
    P'.schemeAct_proj (LieRetraction.lieIncl φ) ⊤ t).2 (sum_mem fun i _ => ?_))
  have h := (equivariantSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
    P'.proj.left P'.schemeAct P'.schemeAct_proj (restrictRep φ (adjointComodule k H₂)) ⊤).smul_mem
    (c i) (one_tmul_mem_equivariantSections (testScheme
      (PuncturedDiscData.functionsFunctor.obj D)).hom P'.proj.left P'.schemeAct P'.schemeAct_proj
      (restrictRep φ (adjointComodule k H₂)) (p.coact_ker _ (b i).2) ⊤)
  have e (a : totalSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
      P'.proj.left ⊤) : a • ((1 : totalSections (testScheme
        (PuncturedDiscData.functionsFunctor.obj D)).hom P'.proj.left ⊤) ⊗ₜ[k]
          (b i : adjointComodule k H₂)) = a ⊗ₜ (b i : adjointComodule k H₂) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← e]
  exact h

/-- The retraction of a section with a given part of the first torsor. -/
theorem retractSections_of_valAlong {n : ℕ} {b : Fin n → LinearMap.ker p.map}
    {t : DiscSections D P'}
    {a : Fin n → totalSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
      P'.proj.left ⊤} {s : DiscSections D P}
    (h : valAlong w s = (lieMap φ).lTensor _ t.val + ∑ i, a i ⊗ₜ (b i : adjointComodule k H₂)) :
    retractSections p w s = t := by
  refine DiscSections.ext ?_
  have e : p.map ∘ₗ lieMap φ = LinearMap.id := LinearMap.ext p.map_lieMap
  rw [val_retractSections, h, map_add, ← LinearMap.lTensor_comp_apply, e, LinearMap.lTensor_id,
    LinearMap.id_apply, map_sum, Finset.sum_eq_zero, add_zero]
  exact fun i _ => by rw [LinearMap.lTensor_tmul, (b i).2, TensorProduct.tmul_zero]

/-- **The retraction of adjoint sections is surjective.** -/
theorem surjective_retractSections : Function.Surjective (retractSections p w) := fun t =>
  have ⟨s, hs⟩ := exists_valAlong_eq_of_fixed p w Fin.elim0 t Fin.elim0
  ⟨s, retractSections_of_valAlong p w hs⟩

section Restriction

variable {f : D ⟶ D'}
  {Q' : SchemeTorsor (hopfGroup k H₁) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  {Q : SchemeTorsor (hopfGroup k H₂) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  (v : TorsorMapAlong φ Q' Q)
  (m' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q' P')
  (m : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q P)
  (h : m'.hom ≫ w.hom = v.hom ≫ m.hom)

omit [Algebra.FiniteType k H₁] in
include h in
/-- The values of a restricted section are the restricted values. -/
theorem valAlong_pullback (s : DiscSections D P) : valAlong v (DiscSections.pullback f m s) =
    (DiscSections.totalMap m').toLinearMap.rTensor _ (valAlong w s) := by
  change (totalAlong v).toLinearMap.rTensor _
      ((DiscSections.totalMap m).toLinearMap.rTensor _ s.val) =
    (DiscSections.totalMap m').toLinearMap.rTensor _ ((totalAlong w).toLinearMap.rTensor _ s.val)
  rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap,
    ← AlgHom.comp_toLinearMap, totalMap_comp_totalAlong w v m' m h]

include h in
/-- **The retraction commutes with restriction.** -/
theorem pullback_retractSections (s : DiscSections D P) :
    DiscSections.pullback f m' (retractSections p w s) =
      retractSections p v (DiscSections.pullback f m s) := by
  refine DiscSections.ext ?_
  rw [DiscSections.val_pullback, val_retractSections, val_retractSections,
    valAlong_pullback w v m' m h, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

omit [Algebra.FiniteType k H₁] in
/-- Functions on the disc restrict on the torsors as on the discs. -/
theorem totalMap_toTotal
    (c : Γ((testScheme (PuncturedDiscData.functionsFunctor.obj D)).left, ⊤)) :
    DiscSections.totalMap m' (SquareRoot.toTotal (testScheme
        (PuncturedDiscData.functionsFunctor.obj D)).hom P'.proj.left ⊤ c) =
      SquareRoot.toTotal (testScheme (PuncturedDiscData.functionsFunctor.obj D')).hom Q'.proj.left ⊤
        ((testHom (PuncturedDiscData.functionsFunctor.map f)).left.appTop c) :=
  totalPullback_app (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom _ P'.proj.left
    Q'.proj.left _ (Over.w _) m'.hom.left (congrArg CommaMorphism.left m'.isPullback.w) ⊤ c

variable
  {P₁' : SchemeTorsor (hopfGroup k H₁) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P₁ : SchemeTorsor (hopfGroup k H₂) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  (w₁ : TorsorMapAlong φ P₁' P₁)
  (m₁' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q' P₁')
  (m₁ : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) Q P₁)
  (h₁ : m₁'.hom ≫ w₁.hom = v.hom ≫ m₁.hom)

include h h₁ in
/-- **A section that agrees with the retraction of another one lifts** to one that agrees with
it: the fixed part is kept. -/
theorem exists_pullback_eq (s : DiscSections D P) (t : DiscSections D P₁')
    (e : DiscSections.pullback f m' (retractSections p w s) = DiscSections.pullback f m₁' t) :
    ∃ s₁ : DiscSections D P₁, retractSections p w₁ s₁ = t ∧
      DiscSections.pullback f m s = DiscSections.pullback f m₁ s₁ := by
  obtain ⟨c, hc⟩ := exists_valAlong_eq_add p w (Module.finBasis k (LinearMap.ker p.map)) s
  obtain ⟨s₁, hs₁⟩ :=
    exists_valAlong_eq_of_fixed p w₁ (Module.finBasis k (LinearMap.ker p.map)) t c
  refine ⟨s₁, retractSections_of_valAlong p w₁ hs₁, injective_valAlong v ?_⟩
  have key (u : DiscSections D P') (u₁ : DiscSections D P₁')
      (e : DiscSections.pullback f m' u = DiscSections.pullback f m₁' u₁) :
      (DiscSections.totalMap m').toLinearMap.rTensor _ ((lieMap φ).lTensor _ u.val) =
        (DiscSections.totalMap m₁').toLinearMap.rTensor _ ((lieMap φ).lTensor _ u₁.val) := by
    have e' := congrArg ((lieMap φ).lTensor _) (congrArg DiscSections.val e)
    rw [DiscSections.val_pullback, DiscSections.val_pullback] at e'
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
      ← LinearMap.lTensor_comp_rTensor]
    exact e'
  rw [valAlong_pullback w v m' m h, valAlong_pullback w₁ v m₁' m₁ h₁, hc, hs₁, map_add, map_add,
    key _ _ e, map_sum, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
  exact congrArg (· ⊗ₜ[k] _) ((totalMap_toTotal m' (c i)).trans (totalMap_toTotal m₁' (c i)).symm)

end Restriction

end Discs

end MainEquivalence

end
