/-
The group of a surface of type `(k, 2, 0)` with its two boundary circles.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Surface.ClosedTypes.Split
import Canon.Lemmas.Surface.FiniteOrderSimple.BoundaryFree
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.PuncturedBasis.Basic
import Canon.Lemmas.Surface.TorusType

/-!
# The piece between a separating curve and the boundary

The group of a space of type `(k, 2, 0)` is free on the `2 k` handle generators and one further
generator `p`; at a point of one boundary circle this circle is `p`, and the other circle is
conjugate to the surface relator times `p`, both up to inversion.

## Main results

* `StableMappingClass.exists_mulEquiv_circles`: the boundary circles in a free basis.
* `StableMappingClass.exists_mulEquiv_one_circle`: one circle, any genus.
* `StableMappingClass.exists_mulEquiv_two_circles`: this basis.
-/

open Set Function Metric Topology

noncomputable section

namespace StableMappingClass

open Surface FundamentalGroup

/-- A map which is the forward map of a homotopy equivalence gives a bijection of fundamental
groups. -/
private theorem bijective_mapOfEq_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (he : ContinuousMap.HomotopyEquiv X Y) (f : C(X, Y)) (hf : he.toFun = f)
    {x : X} {y : Y} (h : f x = y) : Bijective (mapOfEq f h) := by
  subst hf
  subst h
  rw [show (⇑(mapOfEq he.toFun rfl) : FundamentalGroup X x → _) = FundamentalGroup.map he.toFun x
    from funext (mapOfEq_rfl_apply _)]
  exact (FundamentalGroup.mulEquivOfHomotopyEquiv he x).bijective

/-- **The boundary circles in a free basis.**  In a space of type `(k, m + 1, 0)` with disjoint
circles of boundary points the group at any point is free so that the circles are represented by
the peripheral words, up to inversion. -/
theorem exists_mulEquiv_circles {B : Type*} [TopologicalSpace B] {k m : ℕ}
    (hB : IsOfType B k (m + 1) 0) (γ : Fin (m + 1) → C(Circle, B)) (hγi : ∀ j, Injective (γ j))
    (hγb : ∀ j z, ¬ IsPlanarAt (γ j z))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) (x₀ : B) :
    ∃ Φ : FundamentalGroup B x₀ ≃* FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin m),
      ∀ j, ∃ (δ : ℤˣ) (y : FundamentalGroup B x₀), RepresentsLoop y (γ j) ∧
        Φ y = peripheralWord k m j ^ (δ : ℤ) := by
  classical
  have : PathConnectedSpace B := hB.pathConnectedSpace
  obtain ⟨E, hE, hEd, -, -⟩ := exists_isOfType k (m + 1)
  obtain ⟨H, ε, hH⟩ := (show IsOfType B k (m + 1 + 0) 0 from hB)
    |>.exists_homeomorph_compl_discs_of_circles (k := m + 1) (m := 0) (γ := fun i => γ i)
      (fun i => (γ i).continuous) hγi hγb hγd (M := standard k) ⟨Homeomorph.refl _⟩ (E := E) hE hEd
  -- the punctured model
  let S' : Set (standard k) := (range fun j => E j 0)ᶜ
  have hO : (⋃ j, E j '' ball 0 1)ᶜ ⊆ S' := compl_subset_compl.2 (by
    rintro _ ⟨j, rfl⟩
    exact mem_iUnion.2 ⟨j, 0, mem_ball_self one_pos, rfl⟩)
  let κ : C(↥(⋃ j, E j '' ball 0 1)ᶜ, ↥S') := ContinuousMap.inclusion hO
  obtain ⟨he, hhe⟩ := exists_homotopyEquiv_compl_balls (Sbar := standard k) (S := ↥S') hE hEd
    (ι := Subtype.val) IsEmbedding.subtypeVal Subtype.range_coe κ IsEmbedding.subtypeVal
    Subtype.range_coe
  let f : C(B, ↥S') := κ.comp (H : C(B, ↥(⋃ j, E j '' ball 0 1)ᶜ))
  let x' : ↥S' := f x₀
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_freeGroup_punctured (Sbar := standard k) (m := m)
    (isOfType_of_homeomorph_standard (Homeomorph.refl _)) (ι := Subtype.val)
    IsEmbedding.subtypeVal hE hEd Subtype.range_coe x'
  have hfbij : Bijective (mapOfEq f (rfl : f x₀ = x')) :=
    bijective_mapOfEq_of_homotopyEquiv (H.toHomotopyEquiv.trans he) f (by
      show he.toFun.comp _ = _
      rw [hhe]
      rfl) rfl
  let Φ := (MulEquiv.ofBijective _ hfbij).trans ψ
  refine ⟨Φ, fun j => ?_⟩
  obtain ⟨y, hy⟩ := exists_representsLoop x₀ (γ j)
  obtain ⟨η, hη⟩ := hψ j
  have hval : ∀ z, ((f (γ j z) : ↥S') : standard k) =
      E j (circlePlane (z ^ ((ε j : ℤˣ) : ℤ))) := fun z => hH j z
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤˣ,
      RepresentsLoop (ψ.symm (peripheralWord k m j ^ (δ : ℤ))) (f.comp (γ j)) := by
    rcases Int.units_eq_one_or (ε j) with h | h
    · exact ⟨η, hη _ fun z => by
        show ((f (γ j z) : ↥S') : standard k) = _
        rw [hval, h, Units.val_one, zpow_one]⟩
    · refine ⟨-η, ?_⟩
      have h' := hη ⟨fun z => f (γ j z⁻¹), by fun_prop⟩ fun z => by
        show ((f (γ j z⁻¹) : ↥S') : standard k) = _
        rw [hval, h]
        simp
      have := h'.inv (γ' := f.comp (γ j)) fun z => by simp
      rwa [← map_inv, ← zpow_neg, ← Units.val_neg] at this
  obtain ⟨c, hc⟩ := isConj_iff.1 (hδ.isConj (hy.map_of_eq f (rfl : f x₀ = x')))
  refine ⟨δ, Φ.symm (ψ c)⁻¹ * y * (Φ.symm (ψ c)⁻¹)⁻¹, hy.conj _, ?_⟩
  have hy' : Φ y = ψ c * peripheralWord k m j ^ (δ : ℤ) * (ψ c)⁻¹ := by
    show ψ (mapOfEq f rfl y) = _
    rw [← hc, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, hy']
  group

/-- The piece with one circle: at a point of the circle it is the surface relator, up to
inversion, also for genus `0`. -/
theorem exists_mulEquiv_one_circle {A : Type*} [TopologicalSpace A] {h : ℕ}
    (hA : IsOfType A h 1 0) (γ : C(Circle, A)) (hγi : Injective γ)
    (hγb : ∀ z, ¬ IsPlanarAt (γ z)) (ε : ℤˣ) :
    ∃ e : FundamentalGroup A (γ 1) ≃* FreeGroup (Fin h ⊕ Fin h),
      e (circleClass γ) = surfaceRelator h ^ (ε : ℤ) := by
  obtain ⟨Φ, hΦ⟩ := exists_mulEquiv_circles hA (fun _ => γ) (fun _ => hγi) (fun _ => hγb)
    (fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij) (γ 1)
  obtain ⟨δ, y, hy, hyw⟩ := hΦ (Fin.last 0)
  obtain ⟨c, hc⟩ := isConj_iff.1 ((representsLoop_circleClass γ).isConj hy)
  let e : FundamentalGroup A (γ 1) ≃* FreeGroup (Fin h ⊕ Fin h) :=
    ((MulAut.conj c).trans Φ).trans (FreeGroup.freeGroupCongr (Equiv.sumEmpty _ _))
  have he : e (circleClass γ) = surfaceRelator h ^ (-(δ : ℤ)) := by
    simp only [e, MulEquiv.trans_apply, MulAut.conj_apply, hc, hyw, map_zpow, peripheralWord_last,
      List.ofFn_zero, List.prod_nil, mul_one, FreeGroup.freeGroupCongr_apply, inv_zpow']
    rw [← MonoidHom.comp_apply, show (FreeGroup.map (Equiv.sumEmpty (Fin h ⊕ Fin h) (Fin 0))).comp
      (FreeGroup.map Sum.inl) = MonoidHom.id _ by ext x; simp]
    rfl
  obtain ⟨r, hr⟩ := Surface.FiniteOrderSimple.exists_mulEquiv_map_surfaceRelator_inv h
  rcases Int.units_eq_one_or δ with hd | hd <;> rcases Int.units_eq_one_or ε with hε | hε <;>
    rw [hd] at he <;> rw [hε]
  · exact ⟨e.trans r, by simp [he, hr]⟩
  · exact ⟨e, by simp [he]⟩
  · exact ⟨e, by simp [he]⟩
  · exact ⟨e.trans r, by simp [he, hr]⟩

/-- **The basis of a piece with two boundary circles.**  In a space of type `(k, 2, 0)` let `γ₀`
and `γ₁` be disjoint circles of boundary points.  The group at `γ₀ 1` is free on `2 k + 1`
generators, the last being `γ₀` up to inversion and the relator times the last being a
representative of `γ₁`. -/
theorem exists_mulEquiv_two_circles {B : Type*} [TopologicalSpace B] {k : ℕ}
    (hB : IsOfType B k 2 0) (γ₀ γ₁ : C(Circle, B)) (h₀ : Injective γ₀) (h₁ : Injective γ₁)
    (hb₀ : ∀ z, ¬ IsPlanarAt (γ₀ z)) (hb₁ : ∀ z, ¬ IsPlanarAt (γ₁ z))
    (hd : Disjoint (range γ₀) (range γ₁)) :
    ∃ (ψ : FundamentalGroup B (γ₀ 1) ≃* FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1)) (ε : ℤˣ)
      (y : FundamentalGroup B (γ₀ 1)),
      ψ (circleClass γ₀) = FreeGroup.of (Sum.inr 0) ^ (ε : ℤ) ∧ RepresentsLoop y γ₁ ∧
      ψ y = FreeGroup.map Sum.inl (surfaceRelator k) * FreeGroup.of (Sum.inr 0) := by
  obtain ⟨Φ, hΦ⟩ := exists_mulEquiv_circles hB ![γ₀, γ₁]
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | simpa [disjoint_comm] using hd) (γ₀ 1)
  obtain ⟨δ₀, y₀, hy₀, hΦ₀⟩ := hΦ 0
  obtain ⟨δ₁, y₁, hy₁, hΦ₁⟩ := hΦ 1
  obtain ⟨c, hc⟩ := isConj_iff.1
    ((representsLoop_circleClass γ₀).isConj (hy₀ : RepresentsLoop y₀ γ₀))
  set P : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1) := FreeGroup.of (Sum.inr 0) with hP
  set Q := FreeGroup.map (Sum.inl (β := Fin 1)) (surfaceRelator k) * P with hQ
  let ψ := (MulAut.conj c).trans Φ
  have hψ₀ : ψ (circleClass γ₀) = P ^ (δ₀ : ℤ) := by
    rw [MulEquiv.trans_apply, MulAut.conj_apply, hc, hΦ₀,
      show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, peripheralWord_castSucc]
  have hy₁' : RepresentsLoop (c⁻¹ * y₁ * c⁻¹⁻¹) γ₁ := (hy₁ : RepresentsLoop y₁ γ₁).conj c⁻¹
  have hψ₁ : ψ (c⁻¹ * y₁ * c⁻¹⁻¹) = Q ^ (-(δ₁ : ℤ)) := by
    have h : MulAut.conj c (c⁻¹ * y₁ * c⁻¹⁻¹) = y₁ := by
      rw [MulAut.conj_apply]
      group
    rw [MulEquiv.trans_apply, h, hΦ₁, show (1 : Fin 2) = Fin.last 1 from rfl, peripheralWord_last,
      zpow_neg, inv_zpow]
    simp [hQ, hP]
  rcases Int.units_eq_one_or δ₁ with hd₁ | hd₁ <;> rw [hd₁] at hψ₁
  · -- turn the handles and the last generator round
    obtain ⟨r, hr⟩ := Surface.FiniteOrderSimple.exists_mulEquiv_map_surfaceRelator_inv k
    let turn : (FreeGroup (Fin k ⊕ Fin k) ≃* FreeGroup (Fin k ⊕ Fin k)) →
        FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1) →* FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1) := fun r' =>
      FreeGroup.lift (Sum.elim (fun x => FreeGroup.map Sum.inl (r' (FreeGroup.of x)))
        fun _ => P⁻¹)
    have hl : ∀ r' u, turn r' (FreeGroup.map Sum.inl u) = FreeGroup.map Sum.inl (r' u) :=
      fun r' u => DFunLike.congr_fun (show (turn r').comp (FreeGroup.map Sum.inl) =
        (FreeGroup.map Sum.inl).comp r'.toMonoidHom by ext x; simp [turn]) u
    have hp : ∀ r', turn r' P = P⁻¹ := fun r' => by simp [turn, hP]
    have h1 : ∀ r' : FreeGroup (Fin k ⊕ Fin k) ≃* FreeGroup (Fin k ⊕ Fin k),
        (turn r'.symm).comp (turn r') = MonoidHom.id _ := fun r' => by
      refine FreeGroup.ext_hom _ _ fun x => ?_
      rcases x with x | x
      · rw [MonoidHom.comp_apply,
          show FreeGroup.of (Sum.inl x) = FreeGroup.map Sum.inl (FreeGroup.of x) by simp, hl, hl,
          MulEquiv.symm_apply_apply]
        simp
      · obtain rfl : x = 0 := Subsingleton.elim _ _
        rw [← hP, MonoidHom.comp_apply, hp, map_inv, hp, inv_inv]
        rfl
    let T : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1) ≃* FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1) :=
      MonoidHom.toMulEquiv (turn r) (turn r.symm) (h1 r) (by simpa using h1 r.symm)
    have hTP : T P = P⁻¹ := hp r
    have hTQ : T Q = (FreeGroup.map Sum.inl (surfaceRelator k))⁻¹ * P⁻¹ := by
      rw [hQ, map_mul, hTP, show T (FreeGroup.map Sum.inl (surfaceRelator k)) = _ from hl r _, hr,
        map_inv]
    refine ⟨ψ.trans T, -δ₀, (ψ.trans T).symm P⁻¹ * (c⁻¹ * y₁ * c⁻¹⁻¹) * ((ψ.trans T).symm P⁻¹)⁻¹,
      ?_, hy₁'.conj _, ?_⟩
    · rw [MulEquiv.trans_apply, hψ₀, map_zpow, hTP, inv_zpow, Units.val_neg, zpow_neg]
    · have hconj : ∀ (Ψ : FundamentalGroup B (γ₀ 1) ≃* FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 1)) z w,
          Ψ (Ψ.symm z * w * (Ψ.symm z)⁻¹) = z * Ψ w * z⁻¹ := fun Ψ z w => by
        rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
      rw [hconj, MulEquiv.trans_apply, hψ₁, map_zpow, hTQ, Units.val_one, hQ]
      group
  · exact ⟨ψ, δ₀, _, hψ₀, hy₁', by simpa [hQ] using hψ₁⟩

end StableMappingClass
