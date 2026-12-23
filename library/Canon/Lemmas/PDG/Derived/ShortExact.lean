import Canon.Lemmas.PDG.Derived.ConeHomotopy
import Canon.Lemmas.PDG.Derived.Kernel
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Short exact sequences of p-DG modules

For a short exact sequence that splits over the ground ring, degree by degree, the cone of the
injection maps to the third module by a quasi-isomorphism
(`PDG.Mod.exists_isQuasiIso_of_split`), so the sequence gives an exact triangle of the derived
category (`PDG.exists_isExactTriple_of_split`).  Over a field every short exact sequence of p-DG
modules splits so (`PDG.Mod.exists_graded_splitting`) and gives one
(`PDG.exists_isExactTriple_of_shortExact`).
-/

noncomputable section

open CategoryTheory Finset DirectSum

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

namespace Mod

variable {X Y W : Mod A}

/-- For a short exact sequence split over the ground ring the cone of the injection maps to the
third module by a quasi-isomorphism. -/
theorem exists_isQuasiIso_of_split [Fact p.Prime] [CharP k p] {ι : X ⟶ Y} {v : Y ⟶ W}
    {r : Y.carrier →ₗ[k] X.carrier} {σ : W.carrier →ₗ[k] Y.carrier}
    (hr : ∀ i, ∀ y ∈ Y.grading i, r y ∈ X.grading i)
    (hσ : ∀ i, ∀ w ∈ W.grading i, σ w ∈ Y.grading i) (hrι : ∀ x, r (ι.toLinearMap x) = x)
    (hvσ : ∀ w, v.toLinearMap (σ w) = w)
    (hsum : ∀ y, ι.toLinearMap (r y) + σ (v.toLinearMap y) = y) :
    ∃ φ : cone ι ⟶ W, coneIncl ι ≫ φ = v ∧ IsQuasiIso φ := by
  have hvι : ∀ x, v.toLinearMap (ι.toLinearMap x) = 0 := fun x => by
    have h := hsum (ι.toLinearMap x)
    rw [hrι, add_eq_left] at h
    rw [← hvσ (v.toLinearMap (ι.toLinearMap x)), h, map_zero]
  let φ : cone ι ⟶ W := coneDesc ι v 0 (fun _ _ _ => zero_mem _)
    (fun x => by simp [hvι, homotopySum])
  refine ⟨φ, coneIncl_coneDesc .., ?_⟩
  have hφ : ∀ z : (cone ι).carrier, φ.toLinearMap z = v.toLinearMap z.1 := fun z => by
    change v.toLinearMap z.1 + coneSum 0 z.2 = _
    have h0 : ∀ j : ℕ, commA^[j] (0 : X.carrier →ₗ[A.carrier] W.carrier) = 0 := fun j => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        exact LinearMap.ext fun x => by simp [commA]
    simp [coneSum, h0]
  let J : cone (𝟙 X) ⟶ cone ι :=
    { toLinearMap := LinearMap.prodMap ι.toLinearMap LinearMap.id
      map_mem := fun e z hz => Submodule.mem_prod.2
        ⟨ι.map_mem e _ (Submodule.mem_prod.1 hz).1, (Submodule.mem_prod.1 hz).2⟩
      map_d := fun z => by
        refine Prod.ext ?_ (funext fun i => ?_)
        · change ι.toLinearMap ((cone (𝟙 X)).d z).1 = Y.d (ι.toLinearMap z.1) + _
          simp only [cone_d_fst, map_add, map_sum, apply_ite ι.toLinearMap, map_zero, ι.map_d]
          rfl
        · rfl }
  let J' : (cone ι).carrier →ₗ[k] (cone (𝟙 X)).carrier :=
    LinearMap.prodMap r (LinearMap.id (M := Fin (p - 1) → X.carrier))
  obtain ⟨a, ha, ha'⟩ := (isNullHomotopic_cone_id X).base
  let σ' : W.carrier →ₗ[k] (cone ι).carrier :=
    (LinearMap.inl k Y.carrier (Fin (p - 1) → X.carrier)).comp σ
  obtain ⟨j, hj, hjd, hjφ, hj'⟩ := exists_homotopyInv_of_section (Hom.base φ) φ.map_mem φ.map_d σ'
    (fun i w hw => Submodule.mem_prod.2 ⟨hσ i w hw, zero_mem _⟩)
    (fun w => (hφ _).trans (hvσ w)) ((Hom.base J).comp (a.comp J'))
    (fun e z hz => J.map_mem _ _ (ha e _ (Submodule.mem_prod.2
      ⟨hr e _ (Submodule.mem_prod.1 hz).1, (Submodule.mem_prod.1 hz).2⟩)))
    (fun z => (hφ _).trans (hvι _))
    (fun z hz => by
      have hz' : J.toLinearMap (J' z) = z := by
        refine Prod.ext ?_ rfl
        have h := hsum z.1
        rw [← hφ, show φ.toLinearMap z = 0 from hz, map_zero, add_zero] at h
        exact h
      rw [← hz', homotopySum_comp_right J.map_d]
      refine Eq.trans (sum_congr rfl fun i _ => ?_)
        ((homotopySum_comp_left J.toLinearMap J.map_d a (J' z)).symm.trans
          (congrArg J.toLinearMap (ha' (J' z)).symm))
      exact congrArg (fun y => ((cone ι).d ^ i) (J.toLinearMap (a y)))
        (Prod.ext (hrι _) rfl))
    homotopySum_smul_base
  exact ⟨j, hj, hjd, hj', IsNullHomotopic.zero.congr fun w => (sub_eq_zero.2 (hjφ w)).symm⟩

/-- An element sent by an injective morphism into a piece lies in that piece. -/
theorem mem_grading_of_map_mem {ι : X ⟶ Y} (hι : Function.Injective ι.toLinearMap) {i : ℤ}
    {x : X.carrier} (hx : ι.toLinearMap x ∈ Y.grading i) : x ∈ X.grading i := by
  classical
  have hX := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 X.isInternal
  have hY := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 Y.isInternal
  obtain ⟨c, hc, hcx⟩ := (Submodule.mem_iSup_iff_exists_finsupp X.grading x).1
    (hX.2 ▸ Submodule.mem_top)
  have hsplit : c i + ∑ j ∈ c.support.erase i, c j = x := by
    rw [← hcx, Finsupp.sum]
    by_cases hi : i ∈ c.support
    · rw [add_sum_erase _ _ hi]
    · rw [erase_eq_of_notMem hi, Finsupp.notMem_support_iff.1 hi, zero_add]
  have hrest : ι.toLinearMap (∑ j ∈ c.support.erase i, c j) = 0 := by
    refine Submodule.disjoint_def.1 (hY.1 i) _ ?_ ?_
    · rw [eq_sub_of_add_eq' hsplit, map_sub]
      exact sub_mem hx (ι.map_mem i _ (hc i))
    · rw [map_sum]
      exact sum_mem fun j hj => Submodule.mem_iSup_of_mem j
        (Submodule.mem_iSup_of_mem (ne_of_mem_erase hj) (ι.map_mem j _ (hc j)))
  have h0 : ∑ j ∈ c.support.erase i, c j = 0 := hι (hrest.trans (map_zero _).symm)
  rw [← hsplit, h0, add_zero]
  exact hc i

/-- A surjective morphism is surjective in each degree. -/
theorem exists_mem_grading_of_surjective {v : Y ⟶ W} (hv : Function.Surjective v.toLinearMap)
    {i : ℤ} {w : W.carrier} (hw : w ∈ W.grading i) :
    ∃ y ∈ Y.grading i, v.toLinearMap y = w := by
  classical
  have hY := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 Y.isInternal
  have hW := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 W.isInternal
  obtain ⟨y, rfl⟩ := hv w
  obtain ⟨c, hc, hcy⟩ := (Submodule.mem_iSup_iff_exists_finsupp Y.grading y).1
    (hY.2 ▸ Submodule.mem_top)
  refine ⟨c i, hc i, ?_⟩
  have hsplit : c i + ∑ j ∈ c.support.erase i, c j = y := by
    rw [← hcy, Finsupp.sum]
    by_cases hi : i ∈ c.support
    · rw [add_sum_erase _ _ hi]
    · rw [erase_eq_of_notMem hi, Finsupp.notMem_support_iff.1 hi, zero_add]
  have hrest : v.toLinearMap (∑ j ∈ c.support.erase i, c j) = 0 := by
    refine Submodule.disjoint_def.1 (hW.1 i) _ ?_ ?_
    · rw [eq_sub_of_add_eq' hsplit, map_sub]
      exact sub_mem hw (v.map_mem i _ (hc i))
    · rw [map_sum]
      exact sum_mem fun j hj => Submodule.mem_iSup_of_mem j
        (Submodule.mem_iSup_of_mem (ne_of_mem_erase hj) (v.map_mem j _ (hc j)))
  rw [← hsplit, map_add, hrest, add_zero]

end Mod

section Field

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} {X Y W : Mod A}

open scoped Classical in
/-- Over a field a short exact sequence of p-DG modules splits degree by degree. -/
theorem Mod.exists_graded_splitting {ι : X ⟶ Y} {v : Y ⟶ W}
    (hι : Function.Injective ι.toLinearMap) (hv : Function.Surjective v.toLinearMap)
    (hex : ∀ y, v.toLinearMap y = 0 ↔ ∃ x, ι.toLinearMap x = y) :
    ∃ (r : Y.carrier →ₗ[k] X.carrier) (σ : W.carrier →ₗ[k] Y.carrier),
      (∀ i, ∀ y ∈ Y.grading i, r y ∈ X.grading i) ∧
      (∀ i, ∀ w ∈ W.grading i, σ w ∈ Y.grading i) ∧ (∀ x, r (ι.toLinearMap x) = x) ∧
      (∀ w, v.toLinearMap (σ w) = w) ∧
      ∀ y, ι.toLinearMap (r y) + σ (v.toLinearMap y) = y := by
  have hpiece : ∀ i, ∃ s : W.grading i →ₗ[k] Y.grading i,
      ∀ w, v.toLinearMap (s w : Y.carrier) = (w : W.carrier) := by
    intro i
    let f : Y.grading i →ₗ[k] W.grading i :=
      ((Hom.base v).comp (Y.grading i).subtype).codRestrict _ fun y => v.map_mem i _ y.2
    obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 fun w => by
        obtain ⟨y, hy, hyw⟩ := exists_mem_grading_of_surjective hv w.2
        exact ⟨⟨y, hy⟩, Subtype.ext hyw⟩)
    exact ⟨s, fun w => congrArg Subtype.val (LinearMap.congr_fun hs w)⟩
  choose s hs using hpiece
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W.grading) W.isInternal
  let σ : W.carrier →ₗ[k] Y.carrier :=
    (DirectSum.toModule k ℤ Y.carrier fun i => (Y.grading i).subtype.comp (s i)).comp
      e.symm.toLinearMap
  have hσi : ∀ (i : ℤ) (w : W.grading i), σ w = (s i w : Y.carrier) := by
    intro i w
    have : e.symm (w : W.carrier) = DirectSum.lof k ℤ (fun i => W.grading i) i w := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_of W.grading i w).symm
    simp [σ, this]
  have hvσ : ∀ w, v.toLinearMap (σ w) = w := by
    intro w
    have : (Hom.base v).comp σ = LinearMap.id := by
      have hW := W.isInternal.submodule_iSup_eq_top
      refine LinearMap.ext fun w => ?_
      induction hW.symm ▸ Submodule.mem_top (x := w) using Submodule.iSup_induction' with
      | mem i x hx => exact (congrArg v.toLinearMap (hσi i ⟨x, hx⟩)).trans (hs i ⟨x, hx⟩)
      | zero => simp
      | add x y _ _ hx hy => simp only [map_add, hx, hy]
    exact LinearMap.congr_fun this w
  have hker : ∀ y, y - σ (v.toLinearMap y) ∈ LinearMap.range (Hom.base ι) := fun y => by
    obtain ⟨x, hx⟩ := (hex _).1 (show v.toLinearMap (y - σ (v.toLinearMap y)) = 0 by
      rw [map_sub, hvσ, sub_self])
    exact ⟨x, hx⟩
  let r : Y.carrier →ₗ[k] X.carrier :=
    (LinearEquiv.ofInjective (Hom.base ι) hι).symm.toLinearMap.comp
      ((LinearMap.id - σ.comp (Hom.base v)).codRestrict _ hker)
  have hιr : ∀ y, ι.toLinearMap (r y) = y - σ (v.toLinearMap y) := fun y =>
    congrArg Subtype.val ((LinearEquiv.ofInjective (Hom.base ι) hι).apply_symm_apply _)
  have hσ : ∀ i, ∀ w ∈ W.grading i, σ w ∈ Y.grading i := fun i w hw => by
    rw [hσi i ⟨w, hw⟩]
    exact (s i _).2
  refine ⟨r, σ, fun i y hy => mem_grading_of_map_mem hι ?_, hσ,
    fun x => hι ?_, hvσ, fun y => by rw [hιr, sub_add_cancel]⟩
  · rw [hιr]
    exact sub_mem hy (hσ i _ (v.map_mem i y hy))
  · rw [hιr, (hex _).2 ⟨x, rfl⟩, map_zero, sub_zero]

end Field

section Triangle

variable [Fact p.Prime] [CharP k p] {X Y W : Mod A}

/-- A short exact sequence that splits over the ground ring gives an exact triangle of the derived
category. -/
theorem exists_isExactTriple_of_split {ι : X ⟶ Y} {v : Y ⟶ W}
    {r : Y.carrier →ₗ[k] X.carrier} {σ : W.carrier →ₗ[k] Y.carrier}
    (hr : ∀ i, ∀ y ∈ Y.grading i, r y ∈ X.grading i)
    (hσ : ∀ i, ∀ w ∈ W.grading i, σ w ∈ Y.grading i) (hrι : ∀ x, r (ι.toLinearMap x) = x)
    (hvσ : ∀ w, v.toLinearMap (σ w) = w)
    (hsum : ∀ y, ι.toLinearMap (r y) + σ (v.toLinearMap y) = y) :
    ∃ w, IsExactTriple (toDerivedMap ι) (toDerivedMap v) w := by
  obtain ⟨φ, hv, hφ⟩ := Mod.exists_isQuasiIso_of_split hr hσ hrι hvσ hsum
  have : IsIso (toDerivedMap φ) :=
    Localization.inverts (derivedQ A) (quasiIso A) _ ⟨φ, hφ, rfl⟩
  let c : toDerived W ≅ toDerived (Mod.cone ι) := (asIso (toDerivedMap φ)).symm
  refine ⟨c.hom ≫ toDerivedMap (Mod.coneProj ι) ≫ (DerivedCategory.suspensionIso X).inv, X, Y, ι,
    Iso.refl _, Iso.refl _, c, by simp, ?_, by simp⟩
  rw [Iso.refl_hom, Category.id_comp, ← hv]
  refine (Iso.comp_inv_eq (asIso (toDerivedMap φ))).2 ?_
  exact ((congrArg (derivedQ A).map ((toHomotopy A).map_comp _ _)).trans
    ((derivedQ A).map_comp _ _))

end Triangle

/-- Over a field every short exact sequence of p-DG modules gives an exact triangle of the derived
category. -/
theorem exists_isExactTriple_of_shortExact {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]
    [CharP k p] {δ : ℤ} {A : Alg k p δ} {X Y W : Mod A} {ι : X ⟶ Y} {v : Y ⟶ W}
    (hι : Function.Injective ι.toLinearMap) (hv : Function.Surjective v.toLinearMap)
    (hex : ∀ y, v.toLinearMap y = 0 ↔ ∃ x, ι.toLinearMap x = y) :
    ∃ w, IsExactTriple (toDerivedMap ι) (toDerivedMap v) w := by
  obtain ⟨r, σ, hr, hσ, hrι, hvσ, hsum⟩ := Mod.exists_graded_splitting hι hv hex
  exact exists_isExactTriple_of_split hr hσ hrι hvσ hsum

end PDG
