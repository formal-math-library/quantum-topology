import Canon.Lemmas.WebsterWilliamson.GaloisDescent.Models
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Sections over the extension of scalars of a model

Let `M` be a model of a chart `P` over a field with `q ^ n` elements. The extension of scalars of
`M`, as a scheme over `k`, is the disjoint union of the `n` conjugates of `P`.

## Main result

* `WebsterWilliamson.QuotientStack.Chart.Model.existsUnique_section`: a section over the extension
  of scalars of `M` is a family of sections over the conjugates of `P`.
-/

open CategoryTheory Opposite TensorProduct

noncomputable section

section

/-- Two maps from a finite extension of a finite field to a field differ by a power of the Frobenius
automorphism. -/
theorem FiniteField.exists_frobenius_pow {k K L : Type*} [Field k] [Fintype k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [FiniteDimensional k K] (a b : K →ₐ[k] L) :
    ∃ i : ℕ, ∀ c, b c = a ((frobeniusAlgEquivOfAlgebraic k K ^ i) c) := by
  have : Finite K := Module.finite_of_finite k
  let : Algebra K L := a.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun c ↦ (a.commutes c).symm
  obtain ⟨i, hi⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow k K).2 (b.restrictNormal' K)
  refine ⟨i, fun c ↦ ?_⟩
  have h := b.restrictNormal_commutes K c
  exact h.symm.trans (congrArg a congr($hi c).symm)

/-- The base change of a formally étale algebra is formally étale. -/
theorem RingHom.FormallyEtale.includeRight {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FormallyEtale R A] :
    (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom.FormallyEtale := by
  let e := (Algebra.TensorProduct.comm R B A).toRingEquiv
  have h : (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B).toRingHom =
      e.toRingHom.comp (algebraMap B (B ⊗[R] A)) := RingHom.ext fun b ↦ by simp [e]
  rw [h]
  exact .comp (RingHom.formallyEtale_algebraMap.2 inferInstance)
    (RingHom.Etale.of_bijective (f := e.toRingHom) e.bijective).formallyEtale

end

namespace WebsterWilliamson.QuotientStack.Chart.Model

open LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {P Q : Chart S F} (M : P.Model)

theorem extendHom_tmul (i : ℤ) (c : F) (b : M.ring) :
    (extendHom M.hom i (le_refl P.level)).algHom (c ⊗ₜ[k] b) =
      algebraMap F P.ring ((frobenius k F ^ i).symm c) * M.functions b :=
  rfl

omit [Fintype k] [Algebra.IsAlgebraic k F] in
theorem equiv_tmul (c : F) (b : M.ring) :
    M.equiv (c ⊗ₜ b) = algebraMap F P.ring c * M.functions b := by
  have e : (c ⊗ₜ b : F ⊗[M.field] M.ring) = c • 1 ⊗ₜ b := by rw [smul_tmul', smul_eq_mul, mul_one]
  rw [e, map_smul, Algebra.smul_def]
  rfl

variable {M} in
/-- A map to a chart is determined by its power and the map to a model. -/
theorem hom_ext_of_power {f g : Q ⟶ P} (h : f.power = g.power)
    (h' : (toAffine S F).map f ≫ M.hom = (toAffine S F).map g ≫ M.hom) : f = g := by
  have h₁ (b : M.ring) : f.algHom (M.functions b) = g.algHom (M.functions b) :=
    congr(($h').algHom b)
  have h₂ (c : F) : f.algHom (algebraMap F P.ring c) = g.algHom (algebraMap F P.ring c) := by
    have e₁ := f.algHom_frobenius ((frobenius k F ^ f.power).symm c)
    have e₂ := g.algHom_frobenius ((frobenius k F ^ g.power).symm c)
    rw [AlgEquiv.apply_symm_apply] at e₁ e₂
    exact e₁.trans (h ▸ e₂.symm)
  refine Hom.ext (AlgHom.ext fun x ↦ ?_) h ?_
  · obtain ⟨x, rfl⟩ := M.equiv.surjective x
    induction x with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul c b =>
      rw [equiv_tmul, map_mul, map_mul, h₁, h₂]
  · have h₃ : mapGroup f.algHom 1 * f.translation = mapGroup g.algHom 1 * g.translation :=
      congr(($h').translation)
    rwa [map_one, map_one, one_mul, one_mul] at h₃

/-- Every point of the extension of scalars of a model comes from a conjugate of the chart. -/
theorem exists_comap_extendHom (x : PrimeSpectrum (F ⊗[k] M.ring)) :
    ∃ i : ℤ, x ∈ Set.range
      (PrimeSpectrum.comap (extendHom M.hom i (le_refl P.level)).algHom.toRingHom) := by
  let L := x.asIdeal.ResidueField
  let π : F ⊗[k] M.ring →ₐ[k] L := IsScalarTower.toAlgHom k _ _
  let a : F →ₐ[k] L := π.comp Algebra.TensorProduct.includeLeft
  let b : M.ring →ₐ[k] L := π.comp Algebra.TensorProduct.includeRight
  obtain ⟨i, hi⟩ := FiniteField.exists_frobenius_pow (a.comp (IsScalarTower.toAlgHom k M.field F))
    (b.comp (IsScalarTower.toAlgHom k M.field M.ring))
  have hi' (c : M.field) : a ((frobenius k F ^ i) (algebraMap M.field F c)) =
      b (algebraMap M.field M.ring c) := by
    refine Eq.trans (congrArg a ?_) (hi c).symm
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
    refine Eq.trans (map_pow (algebraMap M.field F) c _).symm (congrArg (algebraMap M.field F) ?_)
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  let : Algebra M.field L := (b.toRingHom.comp (algebraMap M.field M.ring)).toAlgebra
  let a' : F →ₐ[M.field] L := ⟨(a.comp (frobenius k F ^ i).toAlgHom).toRingHom, hi'⟩
  let b' : M.ring →ₐ[M.field] L := ⟨b.toRingHom, fun _ ↦ rfl⟩
  let g : P.ring →+* L := ((Algebra.TensorProduct.productMap a' b').toRingHom).comp
    M.equiv.symm.toRingEquiv.toRingHom
  let f : F ⊗[k] M.ring →+* P.ring := (extendHom M.hom i (le_refl P.level)).algHom.toRingHom
  have hf (c : F) (b : M.ring) : f (c ⊗ₜ b) = M.equiv ((frobenius k F ^ i).symm c ⊗ₜ b) :=
    (M.equiv_tmul _ _).symm
  have hg : g.comp f = π.toRingHom := RingHom.ext fun (z : F ⊗[k] M.ring) ↦ by
    induction z with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul c r =>
      rw [RingHom.comp_apply, hf]
      have e : π (c ⊗ₜ r) = a c * b r := by
        rw [← mul_one c, ← one_mul r, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, mul_one,
          one_mul]
        rfl
      refine Eq.trans ?_ e.symm
      refine (congrArg (Algebra.TensorProduct.productMap a' b')
        (M.equiv.symm_apply_apply _)).trans ?_
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      exact congrArg (a · * b r) ((frobenius k F ^ i).apply_symm_apply c)
  refine ⟨i, (⊥ : PrimeSpectrum L).comap g, ?_⟩
  refine (PrimeSpectrum.comap_comp_apply f g _).symm.trans ?_
  rw [hg]
  exact PrimeSpectrum.ext (Ideal.ext fun z ↦ Ideal.algebraMap_residueField_eq_zero)

theorem etale_extendHom (i : ℤ) :
    (extendHom M.hom i (le_refl P.level)).algHom.toRingHom.Etale := by
  let f : F ⊗[k] M.ring →+* P.ring := (extendHom M.hom i (le_refl P.level)).algHom.toRingHom
  have hf (c : F) (b : M.ring) : f (c ⊗ₜ b) = M.equiv ((frobenius k F ^ i).symm c ⊗ₜ b) :=
    (M.equiv_tmul _ _).symm
  have hf' : Function.Surjective f := fun y ↦ by
    obtain ⟨y, rfl⟩ := M.equiv.surjective y
    induction y with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [map_add, map_add, hx, hy]⟩
    | tmul c b => exact ⟨(frobenius k F ^ i) c ⊗ₜ b, by rw [hf, AlgEquiv.symm_apply_apply]⟩
  have : Finite M.field := Module.finite_of_finite k
  have : Algebra.IsAlgebraic M.field F := .tower_top (K := k) M.field
  have : Algebra.FormallyEtale M.field F := .of_isSeparable M.field F
  have : Algebra.FormallyEtale k F := .of_isSeparable k F
  have h₁ : (Algebra.TensorProduct.includeRight :
      M.ring →ₐ[k] F ⊗[k] M.ring).toRingHom.FormallyUnramified := by
    let : Algebra M.ring (F ⊗[k] M.ring) :=
      (Algebra.TensorProduct.includeRight : M.ring →ₐ[k] F ⊗[k] M.ring).toRingHom.toAlgebra
    have : Algebra.FormallyEtale M.ring (F ⊗[k] M.ring) :=
      RingHom.FormallyEtale.includeRight (R := k) (A := F) (B := M.ring)
    exact RingHom.formallyUnramified_algebraMap.2 inferInstance
  have h₂ : (f.comp (Algebra.TensorProduct.includeRight :
      M.ring →ₐ[k] F ⊗[k] M.ring).toRingHom).FormallyEtale := by
    have e : f.comp (Algebra.TensorProduct.includeRight : M.ring →ₐ[k] F ⊗[k] M.ring).toRingHom =
        M.equiv.toRingEquiv.toRingHom.comp
          (Algebra.TensorProduct.includeRight : M.ring →ₐ[M.field] F ⊗[M.field] M.ring).toRingHom :=
      RingHom.ext fun b ↦ (hf 1 b).trans (by rw [map_one]; rfl)
    rw [e]
    exact .comp .includeRight (RingHom.Etale.of_bijective (f := M.equiv.toRingEquiv.toRingHom)
      M.equiv.bijective).formallyEtale
  have : Algebra.FiniteType k M.ring := .trans (S := M.field) inferInstance inferInstance
  have : IsNoetherianRing (F ⊗[k] M.ring) := Algebra.FiniteType.isNoetherianRing F _
  let : Algebra (F ⊗[k] M.ring) P.ring := f.toAlgebra
  have h₃ : Algebra.FormallyEtale (F ⊗[k] M.ring) P.ring :=
    RingHom.formallyEtale_algebraMap.1 (.of_comp h₁ h₂)
  have h₄ : f.Etale := RingHom.etale_algebraMap.2 ⟨h₃, Algebra.FinitePresentation.of_finiteType.1
    (.of_surjective (Algebra.ofId (F ⊗[k] M.ring) P.ring) hf')⟩
  exact h₄

/-- The powers of maps to a chart which agree as maps to a model differ by a multiple of the degree
of the field of the model. -/
theorem finrank_dvd [Nontrivial Q.ring] {f g : Q ⟶ P}
    (h : (toAffine S F).map f ≫ M.hom = (toAffine S F).map g ≫ M.hom) :
    (Module.finrank k M.field : ℤ) ∣ f.power - g.power := by
  have h₁ (f : Q ⟶ P) (c : M.field) : f.algHom (M.functions (algebraMap M.field M.ring c)) =
      algebraMap F Q.ring ((frobenius k F ^ f.power).symm (algebraMap M.field F c)) := by
    have e₁ : M.functions (algebraMap M.field M.ring c) =
        algebraMap F P.ring (algebraMap M.field F c) :=
      (congrArg M.equiv (Algebra.TensorProduct.tmul_one_eq_one_tmul c).symm).trans
        (M.equiv.commutes (algebraMap M.field F c))
    have e₂ := f.algHom_frobenius ((frobenius k F ^ f.power).symm (algebraMap M.field F c))
    rw [AlgEquiv.apply_symm_apply] at e₂
    rw [e₁, e₂]
  have : Finite M.field := Module.finite_of_finite k
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k M.field, orderOf_dvd_iff_zpow_eq_one]
  refine AlgEquiv.ext fun c ↦ (algebraMap M.field F).injective ?_
  have h₂ := (algebraMap F Q.ring).injective ((h₁ f c).symm.trans
    ((congr(($h).algHom (algebraMap M.field M.ring c))).trans (h₁ g c)))
  rw [← frobenius_zpow_algebraMap, sub_eq_add_neg, zpow_add, AlgEquiv.mul_apply, zpow_neg]
  refine (congrArg (frobenius k F ^ f.power) h₂.symm).trans ?_
  exact AlgEquiv.apply_symm_apply _ _

/-- Maps to conjugates of a chart which agree as maps to the model give the same sections. -/
theorem map_eq_map_of_comp_eq {V : (Chart S F)ᵒᵖ ⥤ Type*}
    (hV : Presieve.IsSheaf (etaleTopology S F) V) {ψ : P ⟶ P}
    (h : ψ.power = Module.finrank k M.field) (h' : (toAffine S F).map ψ ≫ M.hom = M.hom)
    {x : ℤ → V.obj (op P)} (hx : ∀ i, V.map ψ.op (x i) = x (i + Module.finrank k M.field))
    {f g : Q ⟶ P} {i j : ℤ} (hfg : f ≫ extendHom M.hom i (le_refl P.level) =
      g ≫ extendHom M.hom j (le_refl P.level)) : V.map f.op (x i) = V.map g.op (x j) := by
  have h₁ : f.power + i = g.power + j := congr(($hfg).power)
  have h₂ (f : Q ⟶ P) (i : ℤ) : (toAffine S F).map (f ≫ extendHom M.hom i (le_refl P.level)) ≫
      extendProj P.level M.scheme = (toAffine S F).map f ≫ M.hom := by
    rw [Functor.map_comp, Category.assoc, extendHom_comp_proj]
  have h₃ : (toAffine S F).map f ≫ M.hom = (toAffine S F).map g ≫ M.hom := by
    rw [← h₂ f i, ← h₂ g j, hfg]
  obtain hQ | hQ := subsingleton_or_nontrivial Q.ring
  · refine (hV ⊥ fun z ↦ ?_).isSeparatedFor.ext fun _ _ h ↦ h.elim
    exact (not_nonempty_iff.2 (PrimeSpectrum.isEmpty_iff_subsingleton.2 hQ) ⟨z⟩).elim
  have key (d : ℕ) (f g : Q ⟶ P) (i : ℤ)
      (h₃ : (toAffine S F).map f ≫ M.hom = (toAffine S F).map g ≫ M.hom)
      (h₄ : f.power = g.power + d * Module.finrank k M.field) :
      V.map f.op (x i) = V.map g.op (x (i + d * Module.finrank k M.field)) := by
    induction d generalizing g with
    | zero => rw [hom_ext_of_power (by simpa using h₄) h₃, Nat.cast_zero, zero_mul, add_zero]
    | succ d ih =>
      rw [ih (g ≫ ψ) (by rw [Functor.map_comp, Category.assoc, h', h₃]) (by
        rw [h₄, power_comp, h]
        push_cast
        ring), op_comp, V.map_comp]
      refine (congrArg (V.map g.op) (hx _)).trans ?_
      congr 2
      push_cast
      ring
  obtain ⟨z, hz⟩ := M.finrank_dvd h₃
  obtain ⟨d, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [key d f g i h₃ (by linarith)]
    congr 2
    linarith
  · rw [key d g f j h₃.symm (by linarith)]
    congr 2
    linarith

/-- A section over the extension of scalars of a model is a family of sections over the conjugates
of the chart. -/
theorem existsUnique_section {V : (Chart S F)ᵒᵖ ⥤ Type*}
    (hV : Presieve.IsSheaf (etaleTopology S F) V) {ψ : P ⟶ P}
    (h : ψ.power = Module.finrank k M.field) (h' : (toAffine S F).map ψ ≫ M.hom = M.hom)
    (x : ℤ → V.obj (op P))
    (hx : ∀ i, V.map ψ.op (x i) = x (i + Module.finrank k M.field)) :
    ∃! y : V.obj (op (M.scheme.extend F P.level)),
      ∀ i, V.map (extendHom M.hom i le_rfl).op y = x i := by
  let f (i : ℤ) : P ⟶ M.scheme.extend F P.level := extendHom M.hom i le_rfl
  let T : Sieve (M.scheme.extend F P.level) :=
    { arrows Q g := ∃ (i : ℤ) (u : Q ⟶ P), u ≫ f i = g
      downward_closed := by
        rintro Q Q' _ ⟨i, u, rfl⟩ v
        exact ⟨i, v ≫ u, Category.assoc ..⟩ }
  have hT : T ∈ etaleTopology S F (M.scheme.extend F P.level) := fun z ↦ by
    obtain ⟨i, t, rfl⟩ := M.exists_comap_extendHom z
    let : Algebra (M.scheme.extend F P.level).ring P.ring := (f i).algHom.toRingHom.toAlgebra
    have : Algebra.Etale (M.scheme.extend F P.level).ring P.ring := M.etale_extendHom i
    let Q := (M.scheme.extend F P.level).ofEtale P.ring
    let v : Q ⟶ M.scheme.extend F P.level := ofEtaleMap _ P.ring
    let a : P.ring →ₐ[k] Q.ring := ⟨RingHom.id P.ring, fun c ↦ ((f i).algHom.commutes c).symm⟩
    have e : a.comp (f i).algHom = v.algHom := AlgHom.ext fun _ ↦ rfl
    have hp : (1 : S.Group P.ring) • P.point = mapPoint (f i).algHom
      (M.scheme.extend F P.level).point := (f i).translation_smul
    rw [one_smul] at hp
    have ha : (1 : S.Group Q.ring) • Q.point = mapPoint a P.point :=
      v.translation_smul.trans (by rw [hp, ← mapPoint_comp, e])
    let w : Q ⟶ P := .mk a (-i) (fun c ↦ by
      rw [zpow_neg]
      exact (extendAlgHom_tmul_one M.hom i c).symm) 1 ha le_rfl
    refine ⟨Q, v, ⟨i, w, Hom.ext (AlgHom.ext fun _ ↦ rfl) (neg_add_cancel i) ?_⟩,
      isEtale_ofEtaleMap _ _, t, rfl⟩
    exact (mul_one _).trans (map_one (mapGroup a))
  choose i u hu using fun (Q : Chart S F) (g : Q ⟶ M.scheme.extend F P.level) (hg : T g) ↦ hg
  let y {Q : Chart S F} (g : Q ⟶ M.scheme.extend F P.level) (hg : T g) : V.obj (op Q) :=
    V.map (u Q g hg).op (x (i Q g hg))
  have hy {Q : Chart S F} {g : Q ⟶ M.scheme.extend F P.level} (hg : T g) {v : Q ⟶ P} {j : ℤ}
      (h₁ : v ≫ f j = g) : y g hg = V.map v.op (x j) :=
    M.map_eq_map_of_comp_eq hV h h' hx ((hu Q g hg).trans h₁.symm)
  have hf (j : ℤ) : T (f j) := ⟨j, 𝟙 P, Category.id_comp _⟩
  obtain ⟨s, hs, hs'⟩ := hV T hT (fun Q g hg ↦ y g hg) fun Q₁ Q₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ e ↦ by
    refine (congrArg (V.map g₁.op) (hy hf₁ (hu _ _ hf₁))).trans
      (Eq.trans ?_ (congrArg (V.map g₂.op) (hy hf₂ (hu _ _ hf₂))).symm)
    refine (congr($(V.map_comp (u _ _ hf₁).op g₁.op) _)).symm.trans
      (Eq.trans ?_ congr($(V.map_comp (u _ _ hf₂).op g₂.op) _))
    refine M.map_eq_map_of_comp_eq hV h h' hx ?_
    rw [Category.assoc, Category.assoc]
    exact (congrArg (g₁ ≫ ·) (hu _ _ hf₁)).trans (e.trans (congrArg (g₂ ≫ ·) (hu _ _ hf₂)).symm)
  refine ⟨s, fun j ↦ (hs (f j) (hf j)).trans ((hy (hf j) (Category.id_comp _)).trans ?_),
    fun t ht ↦ hs' t fun Q g hg ↦ ?_⟩
  · exact congr($(V.map_id (op P)) (x j))
  · obtain ⟨j, v, rfl⟩ := id hg
    exact (congr($(V.map_comp (f j).op v.op) t)).trans
      ((congrArg (V.map v.op) (ht j)).trans (hy hg rfl).symm)

end WebsterWilliamson.QuotientStack.Chart.Model
