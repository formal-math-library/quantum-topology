/-
A marking of a splitting of genus one from coordinates on the torus.
-/
import Canon.Lemmas.Casson.CliffordSplitting
import Canon.Lemmas.Knot.TorusKnotGroupModel

/-!
# A marking from coordinates on the torus

Let two pieces `H₁`, `H₂` of an oriented 3-manifold meet in a torus, parametrised by two circles so
that an adapted chart reads the tangents of the half angles.  Let the winding number of a map to the
circle be an isomorphism from the fundamental group of each piece to the integers, where on the
torus the two maps are `(u, v) ↦ u ^ k₁ * v ^ l₁` and `(u, v) ↦ u ^ k₂ * v ^ l₂`.  Then the two
coordinate circles give a marking, and the exponents are its words.

## Main results

* `ComparisonTheorems.Walker.exists_isMarking_of_torus`
* `ComparisonTheorems.Walker.isStandardGenerators_of_torus`: in the group of the torus the bases of all
  markings are standard generators.
-/

noncomputable section

open Set Topology Function
open Casson.IsCassonOrientation
open Casson.CliffordSplitting (torusBase)
open FundamentalGroup (windingHom)
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

/-- Winding numbers and maps of spaces. -/
theorem windingHom_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (r : C(Y, Circle))
    (f : C(X, Y)) (x : X) (α : FundamentalGroup X x) :
    windingHom r (f x) (FundamentalGroup.map f x α) = windingHom (r.comp f) x α :=
  Casson.CliffordSplitting.winding_map r f x α

/-- A free basis with one element from a bijective winding number. -/
theorem exists_basis_of_bijective {G : Type*} [Group G] (W : G →* Multiplicative ℤ)
    (hW : Bijective W) :
    ∃ x : FreeGroupBasis (Fin 1) G, (∀ γ, exponentSum x γ 0 = (W γ).toAdd) ∧
      ∀ γ, γ = x 0 ^ (W γ).toAdd := by
  obtain ⟨x, hx⟩ := Casson.CliffordSplitting.exists_basis_of_bijective W hW
  refine ⟨x, hx, fun γ => hW.1 ?_⟩
  have h0 : (W (x 0)).toAdd = 1 := by
    rw [← hx]
    simp [exponentSum]
  apply Multiplicative.toAdd.injective
  rw [map_zpow, toAdd_zpow, h0, smul_eq_mul, mul_one]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {Θ : C(Circle × Circle, M)}

omit [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] in
/-- The punctured surface is the image of the punctured torus. -/
theorem mem_puncturedSurface_iff_of_torus (hΘ : Injective Θ) (hr : range Θ = H₁ ∩ H₂)
    (hψ : ∀ v, v 2 = 0 → ψ v = Θ (Circle.ofTan (v 0), Circle.ofTan (v 1))) (p : Circle × Circle) :
    Θ p ∈ puncturedSurface H₁ H₂ ψ ↔ p ∈ FundamentalGroup.puncturedTorus := by
  refine ⟨fun h => ?_, fun h => ⟨hr ▸ mem_range_self p, ?_⟩⟩
  · by_contra hp
    have hre : -1 < (p.1 : ℂ).re ∧ -1 < (p.2 : ℂ).re := by
      have hp' : ¬ (1 + 3 * (p.1 : ℂ).re) * (1 + 3 * (p.2 : ℂ).re) ≤ 4 := hp
      have a1 := Circle.re_mem_Icc p.1
      have a2 := Circle.re_mem_Icc p.2
      constructor <;> by_contra hcon <;>
        nlinarith [a1.1, a1.2, a2.1, a2.2]
    have hx := Circle.ofTan_tanHalf hre.1
    have hy := Circle.ofTan_tanHalf hre.2
    refine h.2 ⟨!₂[Circle.tanHalf p.1, Circle.tanHalf p.2, 0], ⟨by simp, ?_⟩, ?_⟩
    · have h1 : ¬ 1 ≤ Circle.tanHalf p.1 ^ 2 + Circle.tanHalf p.2 ^ 2 := by
        rw [← FundamentalGroup.ofTan_mem_puncturedTorus_iff, hx, hy]
        exact hp
      rw [← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simpa using not_le.1 h1
    · rw [hψ _ (by simp)]
      simp [hx, hy]
  · rintro ⟨v, ⟨hv2, hv⟩, hvp⟩
    rw [hψ v hv2] at hvp
    obtain rfl := hΘ hvp
    rw [FundamentalGroup.ofTan_mem_puncturedTorus_iff] at h
    rw [← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      hv2] at hv
    linarith

/-- **A marking from coordinates on the torus.**  The two coordinate circles are free generators of
the group of the punctured torus, and the winding numbers are their words in the two pieces. -/
theorem exists_isMarking_of_torus (hd : IsDiscChart o H₁ H₂ ψ) (hΘ : Injective Θ)
    (hr : range Θ = H₁ ∩ H₂)
    (hψ : ∀ v, v 2 = 0 → ψ v = Θ (Circle.ofTan (v 0), Circle.ofTan (v 1)))
    (r₁ : C(H₁, Circle)) (r₂ : C(H₂, Circle)) (k₁ l₁ k₂ l₂ : ℤ)
    (hr₁ : ∀ x, Bijective (windingHom r₁ x)) (hr₂ : ∀ x, Bijective (windingHom r₂ x))
    (h₁ : ∀ (p) (hp : Θ p ∈ H₁), r₁ ⟨Θ p, hp⟩ = p.1 ^ k₁ * p.2 ^ l₁)
    (h₂ : ∀ (p) (hp : Θ p ∈ H₂), r₂ ⟨Θ p, hp⟩ = p.1 ^ k₂ * p.2 ^ l₂)
    (hpos : 0 < k₂ * l₁ - k₁ * l₂) :
    ∃ (hx₀ : Θ torusBase ∈ H₁ ∩ H₂) (hP : Θ torusBase ∈ puncturedSurface H₁ H₂ ψ)
      (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
      (c : FreeGroupBasis (Fin (2 * 1))
        (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨Θ torusBase, hP⟩))
      (x₁ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥H₁ ⟨Θ torusBase, hx₀.1⟩))
      (x₂ : FreeGroupBasis (Fin 1) (FundamentalGroup ↥H₂ ⟨Θ torusBase, hx₀.2⟩)),
      IsMarking o H₁ H₂ (Θ torusBase) hx₀ ψ hP ℓ c x₁ x₂ ∧
      (FundamentalGroup.map
        (⟨inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥H₁)) ⟨_, hP⟩ (c 0) = x₁ 0 ^ l₁ ∧
        FundamentalGroup.map
        (⟨inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥H₁)) ⟨_, hP⟩ (c 1) = x₁ 0 ^ (-k₁)) ∧
      FundamentalGroup.map
        (⟨inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥H₂)) ⟨_, hP⟩ (c 0) = x₂ 0 ^ (-l₂) ∧
        FundamentalGroup.map
        (⟨inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥H₂)) ⟨_, hP⟩ (c 1) = x₂ 0 ^ k₂ := by
  have hx₀ : Θ torusBase ∈ H₁ ∩ H₂ := hr ▸ mem_range_self _
  have hP : Θ torusBase ∈ puncturedSurface H₁ H₂ ψ :=
    (mem_puncturedSurface_iff_of_torus hΘ hr hψ torusBase).2
      (FundamentalGroup.mem_puncturedTorus_left _)
  obtain ⟨c, hc0, hc1, hcom⟩ := FundamentalGroup.exists_freeGroupBasis_puncturedTorus
  let y : FundamentalGroup.puncturedTorus :=
    FundamentalGroup.holedTorusLoopFst FundamentalGroup.mem_puncturedTorus_left 1
  -- the punctured torus is the punctured surface
  have hΘe : IsEmbedding Θ := (Θ.continuous.isClosedEmbedding hΘ).isEmbedding
  let e : FundamentalGroup.puncturedTorus ≃ₜ ↥(puncturedSurface H₁ H₂ ψ) :=
    (hΘe.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr (by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact (mem_puncturedSurface_iff_of_torus hΘ hr hψ _).2 p.2
      · intro hx
        obtain ⟨p, rfl⟩ := hr.symm ▸ hx.1
        exact ⟨⟨p, (mem_puncturedSurface_iff_of_torus hΘ hr hψ p).1 hx⟩, rfl⟩))
  let eP : C(FundamentalGroup.puncturedTorus, ↥(puncturedSurface H₁ H₂ ψ)) := (e : C(_, _))
  have heP : ∀ p, (eP p : M) = Θ p := fun p => rfl
  let c' : FreeGroupBasis (Fin 2)
      (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨Θ torusBase, hP⟩) :=
    c.map (show _ ≃* FundamentalGroup _ (eP y) from MulEquiv.ofBijective (FundamentalGroup.map eP y)
      (FundamentalGroup.map_homeomorph_bijective e y))
  have hc' : ∀ i, c' i = FundamentalGroup.map eP y (c i) := fun i => rfl
  let ℓ := eP.comp FundamentalGroup.puncturedTorusBoundary
  -- the winding numbers of the basis
  let val : C(FundamentalGroup.puncturedTorus, Circle × Circle) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let i₁ : C(↥(puncturedSurface H₁ H₂ ψ), ↥H₁) :=
    ⟨inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩
  let i₂ : C(↥(puncturedSurface H₁ H₂ ψ), ↥H₂) :=
    ⟨inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩
  have hw : ∀ {H : Set M} (r : C(H, Circle)) (i : C(↥(puncturedSurface H₁ H₂ ψ), ↥H)) (k l : ℤ)
      (_ : ∀ x, (i x : M) = x) (_ : ∀ (p) (hp : Θ p ∈ H), r ⟨Θ p, hp⟩ = p.1 ^ k * p.2 ^ l) (α),
      windingHom r _ (FundamentalGroup.map i ⟨Θ torusBase, hP⟩ (FundamentalGroup.map eP y α)) =
        (FundamentalGroup.torusEquiv _ _ (FundamentalGroup.map val y α)).1 ^ k *
          (FundamentalGroup.torusEquiv _ _ (FundamentalGroup.map val y α)).2 ^ l := by
    intro H r i k l hi hk α
    refine (windingHom_map r i ⟨Θ torusBase, hP⟩ _).trans ?_
    refine (windingHom_map (r.comp i) eP y α).trans ?_
    refine (FundamentalGroup.windingHom_zpow_mul_zpow (ContinuousMap.fst.comp val)
      (ContinuousMap.snd.comp val) _ k l (fun p => ?_) y α).trans ?_
    · have h : i (eP p) = ⟨Θ p, by rw [← heP, ← hi]; exact (i (eP p)).2⟩ :=
        Subtype.ext ((hi _).trans (heP p))
      show r (i (eP p)) = _
      rw [h, hk]
      rfl
    · exact congrArg₂ (· * ·)
        (congrArg (· ^ k) ((windingHom_map ContinuousMap.fst val y α).symm.trans
          (FundamentalGroup.torusEquiv_fst _ _ _).symm))
        (congrArg (· ^ l) ((windingHom_map ContinuousMap.snd val y α).symm.trans
          (FundamentalGroup.torusEquiv_snd _ _ _).symm))
  have hT0 : FundamentalGroup.torusEquiv _ _ (FundamentalGroup.map val y (c 0)) =
      ((Multiplicative.ofAdd (0 : ℤ))⁻¹, (Multiplicative.ofAdd (1 : ℤ))⁻¹) := by
    rw [hc0]
    refine (map_inv ((FundamentalGroup.torusEquiv _ _).toMonoidHom.comp
      (FundamentalGroup.map val y)) _).trans ?_
    exact congrArg Inv.inv (FundamentalGroup.holedTorus_torusEquiv_snd _ _)
  have hT1 : FundamentalGroup.torusEquiv _ _ (FundamentalGroup.map val y (c 1)) =
      (Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (0 : ℤ)) := by
    rw [hc1]
    exact FundamentalGroup.holedTorus_torusEquiv_fst _
  -- the bases of the solid tori, the first one reversed
  obtain ⟨x₁, hx₁, hx₁'⟩ := exists_basis_of_bijective
    ((MulEquiv.inv (Multiplicative ℤ)).toMonoidHom.comp (windingHom r₁ ⟨Θ torusBase, hx₀.1⟩))
    ((MulEquiv.inv (Multiplicative ℤ)).bijective.comp (hr₁ _))
  obtain ⟨x₂, hx₂, hx₂'⟩ := exists_basis_of_bijective (windingHom r₂ ⟨Θ torusBase, hx₀.2⟩) (hr₂ _)
  have e10 : (((MulEquiv.inv (Multiplicative ℤ)).toMonoidHom.comp
      (windingHom r₁ ⟨Θ torusBase, hx₀.1⟩))
        (FundamentalGroup.map i₁ ⟨Θ torusBase, hP⟩ (c' 0))).toAdd = l₁ := by
    rw [hc']
    refine (congrArg (fun t => Multiplicative.toAdd t⁻¹)
      (hw r₁ i₁ k₁ l₁ (fun _ => rfl) h₁ (c 0))).trans ?_
    rw [hT0]
    simp
  have e11 : (((MulEquiv.inv (Multiplicative ℤ)).toMonoidHom.comp
      (windingHom r₁ ⟨Θ torusBase, hx₀.1⟩))
        (FundamentalGroup.map i₁ ⟨Θ torusBase, hP⟩ (c' 1))).toAdd = -k₁ := by
    rw [hc']
    refine (congrArg (fun t => Multiplicative.toAdd t⁻¹)
      (hw r₁ i₁ k₁ l₁ (fun _ => rfl) h₁ (c 1))).trans ?_
    rw [hT1]
    simp
  have e20 : (windingHom r₂ ⟨Θ torusBase, hx₀.2⟩
      (FundamentalGroup.map i₂ ⟨Θ torusBase, hP⟩ (c' 0))).toAdd = -l₂ := by
    rw [hc']
    refine (congrArg Multiplicative.toAdd (hw r₂ i₂ k₂ l₂ (fun _ => rfl) h₂ (c 0))).trans ?_
    rw [hT0]
    simp
  have e21 : (windingHom r₂ ⟨Θ torusBase, hx₀.2⟩
      (FundamentalGroup.map i₂ ⟨Θ torusBase, hP⟩ (c' 1))).toAdd = k₂ := by
    rw [hc']
    refine (congrArg Multiplicative.toAdd (hw r₂ i₂ k₂ l₂ (fun _ => rfl) h₂ (c 1))).trans ?_
    rw [hT1]
    simp
  refine ⟨hx₀, hP, ℓ, c', x₁, x₂, ⟨hd, fun z => ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · show Θ _ = ψ _
    refine Eq.trans ?_ (hψ !₂[(z : ℂ).re, -(z : ℂ).im, 0] (by simp)).symm
    simp [FundamentalGroup.puncturedTorusBoundary]
  · have h : commutatorWord (g := 1) c' =
        FundamentalGroup.map eP y (c 0 * c 1 * (c 0)⁻¹ * (c 1)⁻¹) := by
      simp only [commutatorWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, map_mul, map_inv, ← hc']
      rfl
    rw [fromPath_symm_polygonLoop, h]
    exact hcom.map eP
  · show 0 < Matrix.det _
    rw [Matrix.det_fin_two]
    simp only [homologyMatrix, Matrix.of_apply, show ((0 : Fin (2 * 1)) : ℕ) < 1 from zero_lt_one,
      show ¬ ((1 : Fin (2 * 1)) : ℕ) < 1 from lt_irrefl 1, dif_pos, dif_neg, not_false_iff]
    show 0 < exponentSum x₁ _ 0 * exponentSum x₂ _ 0 - exponentSum x₁ _ 0 * exponentSum x₂ _ 0
    rw [hx₁, hx₁, hx₂, hx₂]
    refine lt_of_lt_of_eq hpos ?_
    refine Eq.symm ((congrArg₂ (· - ·) (congrArg₂ (· * ·) e10 e21)
      (congrArg₂ (· * ·) e11 e20)).trans ?_)
    ring
  · exact (hx₁' _).trans (congrArg (x₁ 0 ^ ·) e10)
  · exact (hx₁' _).trans (congrArg (x₁ 0 ^ ·) e11)
  · exact (hx₂' _).trans (congrArg (x₂ 0 ^ ·) e20)
  · exact (hx₂' _).trans (congrArg (x₂ 0 ^ ·) e21)

omit [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The parametrisation of the torus, as a homeomorphism. -/
theorem exists_homeomorph_of_torus (hΘ : Injective Θ) (hr : range Θ = H₁ ∩ H₂) :
    ∃ e : Circle × Circle ≃ₜ ↥(H₁ ∩ H₂), ∀ p, (e p : M) = Θ p :=
  ⟨(Θ.continuous.isClosedEmbedding hΘ).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr),
    fun _ => rfl⟩

/-- If the two pieces meet in a torus, a basis of the group of the punctured torus gives standard
generators of the group of the torus. -/
theorem isStandardGenerators_of_torus (hd : IsDiscChart o H₁ H₂ ψ) (hΘ : Injective Θ)
    (hr : range Θ = H₁ ∩ H₂) {x₀ : M} (hx₀ : x₀ ∈ H₁ ∩ H₂) (hP : x₀ ∈ puncturedSurface H₁ H₂ ψ)
    (c : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hP⟩)) :
    SU2Rep.IsStandardGenerators
      (fun i => FundamentalGroup.map
        (⟨inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hP⟩ (evenTerms c i))
      (fun i => FundamentalGroup.map
        (⟨inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hP⟩ (oddTerms c i)) := by
  obtain ⟨e, he⟩ := exists_homeomorph_of_torus hΘ hr
  obtain ⟨⟨a, b⟩, hab⟩ := e.surjective ⟨x₀, hx₀⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨t, rfl⟩ := Circle.exp_surjective b
  obtain ⟨z, hz⟩ := e.surjective ⟨ψ 0, (hd.2.1 0).2 (by simp), (hd.2.2.1 0).2 (by simp)⟩
  have hne : z ≠ (Circle.exp s, Circle.exp t) := fun h => hP.2 ⟨0, by simp, by
    have h1 : (⟨ψ 0, _⟩ : ↥(H₁ ∩ H₂)) = ⟨x₀, hx₀⟩ := hz.symm.trans ((congrArg e h).trans hab)
    exact congrArg Subtype.val h1⟩
  have hgroup : ∀ x : ↥(H₁ ∩ H₂), e (Circle.exp s, Circle.exp t) = x →
      (∀ α : FundamentalGroup ↥(H₁ ∩ H₂) x, ∃ q : Path x x, (∀ t, (q t : M) ≠ ψ 0) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = α) ∧
      Nonempty (FundamentalGroup ↥(H₁ ∩ H₂) x ≃* Multiplicative ℤ × Multiplicative ℤ) := by
    rintro _ rfl
    constructor
    · intro α
      obtain ⟨β, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective e _).2 α
      obtain ⟨q, hq, rfl⟩ := Casson.CliffordSplitting.exists_loop_avoiding s t hne β
      refine ⟨q.map e.continuous, fun u h => hq u (e.injective ?_), rfl⟩
      rw [hz]
      exact Subtype.ext h
    · exact ⟨(MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e _)).symm.trans
        (FundamentalGroup.torusEquiv _ _)⟩
  obtain ⟨hloop, ⟨E⟩⟩ := hgroup _ hab
  have hJ := Casson.surjective_map_puncturedSurface hd hx₀ hP hloop
  set J := FundamentalGroup.map
    (⟨inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ :
      C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂))) ⟨x₀, hP⟩
  let s : Fin 1 ⊕ Fin 1 → Fin (2 * 1) := Sum.elim (fun _ => 0) fun _ => 1
  have hL : FreeGroup.lift (Sum.elim (fun i => J (evenTerms c i)) fun i => J (oddTerms c i)) =
      J.comp (c.repr.symm.toMonoidHom.comp (FreeGroup.map s)) := by
    ext (i | i) <;> fin_cases i <;>
      simp [s, evenTerms, oddTerms] <;> rfl
  have hs : Surjective (FreeGroup.map s) :=
    FreeGroup.map_surjective fun k => by
      fin_cases k
      · exact ⟨Sum.inl 0, rfl⟩
      · exact ⟨Sum.inr 0, rfl⟩
  have hsurj : Surjective
      (FreeGroup.lift (Sum.elim (fun i => J (evenTerms c i)) fun i => J (oddTerms c i))) := by
    rw [hL]
    exact hJ.comp (c.repr.symm.surjective.comp hs)
  refine ⟨hsurj, (Casson.CliffordSplitting.ker_eq_normalClosure_commutator E (Sum.inl 0)
    (Sum.inr 0) (fun k => ?_) _ hsurj).trans ?_⟩
  · rcases k with k | k <;> fin_cases k <;> simp
  · simp [SU2Rep.commutatorProd, List.ofFn_succ]

end ComparisonTheorems.Walker
