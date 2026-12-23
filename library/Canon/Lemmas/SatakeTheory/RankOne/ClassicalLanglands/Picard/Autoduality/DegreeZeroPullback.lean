import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Square
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.DegreeZeroPoint

/-!
# Additive classes pull back to degree zero

Let `f : X ⟶ J` be a curve in a commutative group variety over an algebraically closed field such
that every point of `J` is a sum of values of `f`. If a class on `J`, after an extension of the
field, is additive and its inverse image along `f` is `n` times the class of a point, then
`n = 0`: the point `-f y` is a sum `f y₁ + ⋯` along an integral scheme `Z` proper over `k`
surjecting onto the curve, where additivity trivialises a power of the section with zeros at the
point, which is absurd.

## Main results

* `AlgebraicGeometry.Autoduality.eq_zero_of_along_eq_pow`.
* `AlgebraicGeometry.Autoduality.eq_zero_of_along_eq_zpow_pointClass`.
-/

universe u

open CategoryTheory Limits TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Autoduality

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Autoduality
open _root_.AlgebraicGeometry.Scheme Scheme.LineClass _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

/-- Inverse image of a power of a class. -/
theorem along_pow {S P : Over (Spec (CommRingCat.of k))} (a : S ⟶ P) (c : P.left.LineClass)
    (n : ℕ) : along a (c ^ n) = along a c ^ n :=
  map_pow _ c n

/-- Inverse image of a product of classes. -/
theorem along_prod {S P : Over (Spec (CommRingCat.of k))} {κ : Type*} (a : S ⟶ P)
    (s : Finset κ) (c : κ → P.left.LineClass) :
    along a (∏ j ∈ s, c j) = ∏ j ∈ s, along a (c j) :=
  map_prod (LineClass.pullback a.left) c s

/-- Inverse image of the inverse of a class. -/
theorem along_inv {S P : Over (Spec (CommRingCat.of k))} (a : S ⟶ P) (c : P.left.LineClass) :
    along a c⁻¹ = (along a c)⁻¹ :=
  map_inv _ c

/-- The powers of a module give the powers of its class. -/
theorem exists_mk_tensorPower {Y : Scheme.{u}} {M : Y.Modules} (hM : M.IsInvertible) :
    ∀ n, ∃ h : (tensorPower M n).IsInvertible, LineClass.mk (tensorPower M n) h =
      LineClass.mk M hM ^ n
  | 0 => ⟨isInvertible_unit Y, (pow_zero _).symm⟩
  | n + 1 => by
    obtain ⟨h, e⟩ := exists_mk_tensorPower hM n
    exact ⟨h.tensorObj hM, (mk_mul_mk h hM).symm.trans (by rw [e, pow_succ])⟩

variable {X J P : Over (Spec (CommRingCat.of k))}

/-- Given a proper surjection `π : P ⟶ J` and a morphism `a : X ⟶ J` from an irreducible scheme,
an integral proper scheme surjects onto `X` with a compatible map to `P`. -/
theorem exists_integral_lift [IsSeparated J.hom] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left]
    [IsProper P.hom] (a : X ⟶ J) (π : P ⟶ J) [Surjective π.left] :
    ∃ (Z : Over (Spec (CommRingCat.of k))) (y₀ : Z ⟶ X) (p₀ : Z ⟶ P),
      AlgebraicGeometry.IsIntegral Z.left ∧ IsProper Z.hom ∧ y₀ ≫ a = p₀ ≫ π ∧
        Function.Surjective y₀.left ∧
        ∃ z₁ : Z.left, y₀.left z₁ = genericPoint X.left ∧ ∀ z, z ∈ closure {z₁} := by
  have : IsProper (π.left ≫ J.hom) := by rw [Over.w]; infer_instance
  have : IsProper π.left := .of_comp _ J.hom
  obtain ⟨p, hp⟩ := π.left.surjective (a.left (genericPoint X.left))
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := a.left) (g := π.left)
    (genericPoint X.left) p hp.symm
  obtain ⟨Z₀, i, _, _, hi⟩ := Scheme.exists_isClosedImmersion_range_eq_closure w
  have : IsProper (Limits.pullback.fst a.left π.left) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback a.left π.left).flip inferInstance
  have hy : IsProper (i ≫ Limits.pullback.fst a.left π.left) := inferInstance
  obtain ⟨z₁, hz₁⟩ : w ∈ Set.range i := hi.ge (subset_closure rfl)
  have hgen : (i ≫ Limits.pullback.fst a.left π.left) z₁ = genericPoint X.left := by
    change Limits.pullback.fst a.left π.left (i z₁) = _
    rw [hz₁, hw]
  refine ⟨Over.mk (i ≫ Limits.pullback.fst a.left π.left ≫ X.hom),
    Over.homMk (i ≫ Limits.pullback.fst a.left π.left) (Category.assoc _ _ _),
    Over.homMk (i ≫ Limits.pullback.snd a.left π.left) ?_,
      inferInstanceAs (AlgebraicGeometry.IsIntegral Z₀),
    inferInstanceAs (IsProper (i ≫ Limits.pullback.fst a.left π.left ≫ X.hom)), ?_, ?_,
    z₁, hgen, fun z ↦ ?_⟩
  · change (i ≫ Limits.pullback.snd a.left π.left) ≫ P.hom = i ≫ _ ≫ X.hom
    rw [Category.assoc, ← Over.w π, ← pullback.condition_assoc, Over.w a]
  · refine Over.OverMorphism.ext ?_
    change (i ≫ Limits.pullback.fst a.left π.left) ≫ a.left =
      (i ≫ Limits.pullback.snd a.left π.left) ≫ π.left
    rw [Category.assoc, Category.assoc, pullback.condition]
  · have hd : Dense (Set.range (i ≫ Limits.pullback.fst a.left π.left)) :=
      Dense.mono (Set.singleton_subset_iff.2 ⟨z₁, hgen⟩)
        (dense_iff_closure_eq.2 (genericPoint_spec X.left))
    have hcl := (i ≫ Limits.pullback.fst a.left π.left).isClosedMap.isClosed_range
    exact Set.range_eq_univ.1 (hcl.closure_eq.symm.trans hd.closure_eq)
  · have hz : i z ∈ closure {i z₁} := hz₁ ▸ hi.le ⟨z, rfl⟩
    rw [i.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
    exact hz

/-- A map from an integral proper scheme sending a dense point to a rational point is constant. -/
theorem along_eq_one_of_mem_range [IsAlgClosed k] [IsProper X.hom]
    {Z : Over (Spec (CommRingCat.of k))} [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
    (x : 𝟙_ _ ⟶ X) (y : Z ⟶ X) {z₁ : Z.left} (hdense : ∀ z, z ∈ closure {z₁})
    (hy : y.left z₁ ∈ Set.range x.left) (c : X.left.LineClass) : along y c = 1 := by
  suffices h : y = toUnit Z ≫ x by rw [h, along_toUnit_comp]
  have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : IsClosedImmersion x.left := isClosedImmersion_of_comp_eq_id _ _ (Over.w x)
  have : LocallyOfFiniteType (y.left ≫ X.hom) := by
    rw [Over.w]
    infer_instance
  refine Over.OverMorphism.ext (ext_of_apply_eq X.hom Set.univ isClosed_univ.isLocallyClosed
    dense_univ (fun z _ _ ↦ ?_) ((Over.w y).trans (Over.w (toUnit Z ≫ x)).symm))
  have hmem : y.left z ∈ Set.range x.left :=
    closure_minimal (t := y.left ⁻¹' Set.range x.left) (Set.singleton_subset_iff.2 hy)
      (x.left.isClosedEmbedding.isClosed_range.preimage y.left.continuous) (hdense z)
  obtain ⟨t, ht⟩ := hmem
  rw [← ht]
  exact congrArg x.left (Subsingleton.elim _ _)

/-- A product of inverse images of a class with a section has a section generating where all the
factors do. -/
theorem exists_section_prod {κ : Type*} {Z : Over (Spec (CommRingCat.of k))} (y₀ : Z ⟶ X)
    (y : κ → (Z ⟶ X)) {L : X.left.Modules} (hL : L.IsInvertible) {σ : Γ(L, ⊤)} {D : Set X.left}
    (hσ : ∀ z : X.left, (∃ W : X.left.Opens, z ∈ W ∧ IsGenerator L (L.res (le_top : W ≤ ⊤) σ)) ↔
      z ∉ D) (s : Finset κ) :
    ∃ (M : Z.left.Modules) (hM : M.IsInvertible) (τ : Γ(M, ⊤)),
      LineClass.mk M hM = along y₀ (LineClass.mk L hL) * ∏ j ∈ s, along (y j) (LineClass.mk L hL) ∧
      ∀ z, (∃ W : Z.left.Opens, z ∈ W ∧ IsGenerator M (M.res (le_top : W ≤ ⊤) τ)) ↔
        y₀.left z ∉ D ∧ ∀ j ∈ s, (y j).left z ∉ D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨_, hL.pullback y₀.left, _, ?_, fun z ↦
      (exists_isGenerator_res_pullbackSection_iff hL y₀.left σ z).trans ((hσ _).trans ?_)⟩
    · rw [Finset.prod_empty, _root_.mul_one]
      rfl
    · simp
  | insert j s hj ih =>
    obtain ⟨M, hM, τ, hMc, hτ⟩ := ih
    refine ⟨_, hM.tensorObj (hL.pullback (y j).left),
      tmul τ (pullbackSectionHom (y j).left L
        (show (⊤ : Z.left.Opens) ≤ (y j).left ⁻¹ᵁ ⊤ from le_rfl) σ), ?_, fun z ↦ ?_⟩
    · rw [← mk_mul_mk hM, hMc, Finset.prod_insert hj, _root_.mul_comm (along (y j) _),
        ← _root_.mul_assoc]
      rfl
    · rw [exists_isGenerator_res_tmul_iff hM (hL.pullback _) τ _ z, hτ,
        exists_isGenerator_res_pullbackSection_iff hL (y j).left σ z, hσ,
        Finset.forall_mem_insert]
      tauto

variable [GrpObj J] [IsCommMonObj J]

/-- An additive class takes a sum of values of `f` equal to the origin to a trivial product. -/
theorem along_prod_eq_one {T Z : Over (Spec (CommRingCat.of k))} {f : X ⟶ J}
    {N : (J ⊗ T).left.LineClass}
    (hN : ∀ {S : Over (Spec (CommRingCat.of k))} (a b : S ⟶ J) (t : S ⟶ T),
      along (lift (a * b) t) N = along (lift a t) N * along (lift b t) N)
    {c : X.left.LineClass} (hn : along (f ▷ T) N = along (fst X T) c)
    {κ : Type*} (s : Finset κ) (y₀ : Z ⟶ X) (y : κ → (Z ⟶ X))
    (hsum : (y₀ ≫ f) * ∏ j ∈ s, y j ≫ f = 1) :
    along (fst Z T) (along y₀ c * ∏ j ∈ s, along (y j) c) = 1 := by
  let φ : (Z ⊗ T ⟶ J) →* (Z ⊗ T).left.LineClass :=
    MonoidHom.mk' (fun e ↦ along (lift e (snd Z T)) N) fun e d ↦ hN e d _
  let ψ : (Z ⟶ J) →* (Z ⊗ T ⟶ J) :=
    { toFun := fun g ↦ fst Z T ≫ g
      map_one' := comp_one _
      map_mul' := comp_mul _ }
  have hφ : ∀ y : Z ⟶ X, φ (ψ (y ≫ f)) = along (fst Z T) (along y c) := fun y ↦ by
    change along (lift (fst Z T ≫ y ≫ f) (snd Z T)) N = _
    rw [show lift (fst Z T ≫ y ≫ f) (snd Z T) = (y ▷ T) ≫ (f ▷ T) by
      apply CartesianMonoidalCategory.hom_ext <;> simp, ← along_along, hn, along_along,
      whiskerRight_fst, ← along_along]
  have h := congrArg (fun e ↦ φ (ψ e)) hsum
  simp only [map_mul, map_prod, map_one, hφ] at h
  rwa [along_mul, along_prod]

variable [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsSeparated J.hom]
  {f : X ⟶ J} [IsProper P.hom] {κ : Type*} [Fintype κ]
  (q : κ → (P ⟶ X)) (hq : Surjective (∏ j, q j ≫ f).left)
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} {L : X.left.Modules} (hL : L.IsInvertible)
  {σ : Γ(L, ⊤)}
  (hσ : ∀ y : X.left, (∃ W : X.left.Opens, y ∈ W ∧ IsGenerator L (L.res (le_top : W ≤ ⊤) σ)) ↔
    y ∉ Set.range x.left)
  (hη : genericPoint X.left ∉ Set.range x.left)
  {T : Over (Spec (CommRingCat.of k))} {K : Type u} [Field K] [Algebra k K]
  (θ : T.left ≅ Spec (.of K))
  (hθ : θ.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) = T.hom)
  {N : (J ⊗ T).left.LineClass}
  (hN : ∀ {S : Over (Spec (CommRingCat.of k))} (a b : S ⟶ J) (t : S ⟶ T),
    along (lift (a * b) t) N = along (lift a t) N * along (lift b t) N)

include hq hσ hη hθ hN in
/-- An additive class whose inverse image along `f` is a power of the class of a section with
zeros only at a point is the zeroth power. -/
theorem eq_zero_of_along_eq_pow (n : ℕ) (hn : along (f ▷ T) N =
    along (fst X T) (LineClass.mk L hL) ^ n) :
    n = 0 := by
  classical
  by_contra hn0
  have : Surjective (∏ j, q j ≫ f).left := hq
  obtain ⟨Z, y₀, p₀, _, _, hcomm, hy₀, z₁, hz₁, hdense⟩ :=
    exists_integral_lift f⁻¹ (∏ j, q j ≫ f)
  have hsum : (y₀ ≫ f) * ∏ j, (p₀ ≫ q j) ≫ f = 1 := by
    let ψ : (P ⟶ J) →* (Z ⟶ J) :=
      { toFun := fun g ↦ p₀ ≫ g
        map_one' := comp_one _
        map_mul' := comp_mul _ }
    have h₂ : p₀ ≫ (∏ j, q j ≫ f) = ∏ j, (p₀ ≫ q j) ≫ f :=
      (map_prod ψ _ _).trans (Finset.prod_congr rfl fun j _ ↦ (Category.assoc p₀ (q j) f).symm)
    rw [← h₂, ← hcomm, ← comp_mul, mul_inv_cancel, comp_one]
  have hone : along (fst Z T)
      ((along y₀ (LineClass.mk L hL) * ∏ j, along (p₀ ≫ q j) (LineClass.mk L hL)) ^ n) = 1 := by
    have h := along_prod_eq_one hN (c := LineClass.mk L hL ^ n) (by rw [hn, along_pow]) Finset.univ
      y₀
      (fun j ↦ p₀ ≫ q j) hsum
    simpa only [along_pow, mul_pow, ← Finset.prod_pow] using h
  let s := Finset.univ.filter fun j ↦ (p₀ ≫ q j).left z₁ ∉ Set.range x.left
  obtain ⟨M, hM, τ, hMc, hτ⟩ := exists_section_prod y₀ (fun j ↦ p₀ ≫ q j) hL hσ s
  have hprod : ∏ j ∈ s, along (p₀ ≫ q j) (LineClass.mk L hL) = ∏ j,
    along (p₀ ≫ q j) (LineClass.mk L hL) :=
    Finset.prod_filter_of_ne fun j _ hj hmem ↦
      hj (along_eq_one_of_mem_range x _ hdense hmem _)
  rw [hprod] at hMc
  obtain ⟨hpow, τn, hτn⟩ := exists_section_tensorPower hM τ n
  obtain ⟨h, hMn⟩ := exists_mk_tensorPower hM n
  rw [← hMc, ← hMn] at hone
  obtain ⟨e⟩ := mk_eq_one_iff.1 ((pullback_mk _ h).symm.trans hone)
  have H : IsPullback (fst Z T).left ((snd Z T).left ≫ θ.hom) Z.hom
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    (IsPullback.of_hasPullback Z.hom T.hom).of_iso (Iso.refl _) (Iso.refl _) θ (Iso.refl _)
      (by simp) (by simp) (by simp) (by simpa using hθ.symm)
  obtain ⟨z₀, hz₀⟩ := hy₀ (x.left (IsLocalRing.closedPoint k))
  refine not_isGenerator_pullback_of_exists_zero H hpow (z₁ := z₁) (z₀ := z₀)
    ((hτn z₁).2 (.inr ((hτ z₁).2 ⟨hz₁ ▸ hη, fun j hj ↦ (Finset.mem_filter.1 hj).2⟩)))
    (fun h ↦ ?_) _ (isGenerator_of_iso_unit e)
  exact ((hτ z₀).1 (((hτn z₀).1 h).resolve_left hn0)).1 ⟨IsLocalRing.closedPoint k, hz₀.symm⟩

omit [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
include hq hθ hN in
/-- An additive class on `J`, after an extension of the field, whose inverse image along the
curve is a multiple of the class of a point pulls back to degree zero. -/
theorem eq_zero_of_along_eq_zpow_pointClass [IsSmoothProjectiveCurve X.hom]
    (hI : (idealModule x.left).IsInvertible) (n : ℤ)
    (hn : along (f ▷ T) N = along (fst X T) (LineClass.mk (idealModule x.left) hI) ^ n) : n = 0 :=
    by
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  let x' : Spec (CommRingCat.of k) ⟶ X.left := x.left
  have hx : x' ≫ X.hom = 𝟙 _ := Over.w x
  obtain ⟨hL, σ, hσ, -⟩ := ClassicalLanglands.Picard.exists_pointSection hx
  have hrange : Set.range x.left = {x' default} := Set.range_unique (f := x')
  have hσ' : ∀ y : X.left, (∃ W : X.left.Opens, y ∈ W ∧ IsGenerator _
      ((Scheme.Modules.dual (idealModule x.left)).res (le_top : W ≤ ⊤) σ)) ↔
        y ∉ Set.range x.left := fun y ↦ by
    rw [hrange, Set.mem_singleton_iff]
    exact hσ y
  have hη : genericPoint X.left ∉ Set.range x.left := by
    rw [hrange]
    intro h
    have := DetCohomology.isClosedImmersion_point hx
    have hcl : IsClosed ({x' default} : Set X.left) := by
      rw [← Set.range_unique (f := x')]
      exact x'.isClosedEmbedding.isClosed_range
    obtain ⟨C, hC, -⟩ :=
      ClassicalLanglands.Picard.exists_twoChartCover_notMem X.hom ⟨x' default, hcl⟩
    obtain ⟨⟨y, hy⟩⟩ := C.nonempty_inf
    have hmem := ((genericPoint_spec X.left).mem_open_set_iff C.U₀.2).2 ⟨y, trivial, hy.1⟩
    rw [Set.mem_singleton_iff.1 h] at hmem
    exact hC hmem
  have hc : LineClass.mk _ hL = (LineClass.mk (idealModule x.left) hI)⁻¹ := (inv_mk hI).symm
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · have h := eq_zero_of_along_eq_pow q hq hL hσ' hη θ hθ (N := N⁻¹)
      (fun a b t ↦ by simp only [along_inv, hN, mul_inv]) m (by
        rw [along_inv, hn, hc, along_inv, inv_pow, zpow_natCast])
    rw [h, Nat.cast_zero]
  · have h := eq_zero_of_along_eq_pow q hq hL hσ' hη θ hθ hN m (by
        rw [hn, hc, along_inv, inv_pow, zpow_neg, zpow_natCast])
    rw [h, Nat.cast_zero, neg_zero]

end SatakeTheory.RankOne.AlgebraicGeometry.Autoduality

end
