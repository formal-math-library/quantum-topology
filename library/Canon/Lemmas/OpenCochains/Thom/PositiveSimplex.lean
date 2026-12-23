/-
The value of the class of the origin on positive simplices.
-/
import Canon.Lemmas.OpenCochains.Thom.OriginClass
import Canon.Lemmas.OpenCochains.Thom.PositiveTriangle
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Orientation

/-!
# The class of the origin on positive simplices

The class of the origin of `ℂ^(m + 1)` has the value one on the positive simplices round the origin.

## Main results

* `OpenCochains.apply_eq_one_of_originClass`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set StableMappingClass.Moduli
open ModuliIntersectionData

noncomputable section

namespace OpenCochains

/-- The boundary of a positive simplex does not meet the origin. -/
theorem singularChainBoundary_single_mem_of_isPositiveSimplexAtZero {d : ℕ}
    {p : Fin (2 * d + 1) → (Fin d → ℂ)} (hp : IsPositiveSimplexAtZero p)
    {s : (TopCat.toSSet.obj (TopCat.of (Fin d → ℂ))) _⦋2 * d⦌}
    (hs : ∀ t, SingularSimplex.toMap s t = SingularSimplex.affine p t) :
    singularChainBoundary (Fin d → ℂ) (2 * d) (Finsupp.single s 1) ∈
      singularChainsIn (Fin d → ℂ) ({0}ᶜ : Set (Fin d → ℂ)) (2 * d - 1) := by
  obtain ⟨A, hA, hA1, hA0⟩ := hp.2.1
  rw [show s = affineSimplexOn (D := univ) continuousOn_id p fun _ => mem_univ _ from
    SingularSimplex.ext_toMap fun t => by
      rw [hs, affineSimplexOn, SingularSimplex.toMap_ofMap]
      rfl]
  refine singularChainBoundary_single_affineSimplexOn_mem _ p _ 1 fun t ⟨k, hk⟩ h0 => ?_
  have ht : t = ⟨A, fun i => (hA i).le, hA1⟩ := eq_of_affine_eq hp
    ((show SingularSimplex.affine p t = 0 from h0).trans
      ((affine_eq_sum_complex p _).trans hA0).symm)
  rw [ht] at hk
  exact (hA k).ne' hk

/-- Relative cocycles of one class have one value on a positive simplex. -/
theorem apply_eq_of_mk_eq {d : ℕ} {p : Fin (2 * d + 1) → (Fin d → ℂ)}
    (hp : IsPositiveSimplexAtZero p) {s : (TopCat.toSSet.obj (TopCat.of (Fin d → ℂ))) _⦋2 * d⦌}
    (hs : ∀ t, SingularSimplex.toMap s t = SingularSimplex.affine p t)
    {η η' : relativeCocycles ℂ (Fin d → ℂ) ℂ ({0}ᶜ : Set (Fin d → ℂ)) (2 * d)}
    (h : (Submodule.Quotient.mk η :
      relativeCohomology ℂ (Fin d → ℂ) ℂ ({0}ᶜ : Set (Fin d → ℂ)) (2 * d)) =
        Submodule.Quotient.mk η') : η.1 s = η'.1 s := by
  have hb := singularChainBoundary_single_mem_of_isPositiveSimplexAtZero hp hs
  have e := congrArg (relativeCohomology.evalChain ℂ ℂ _ hb) h
  rw [relativeCohomology.evalChain_mk, relativeCohomology.evalChain_mk,
    Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at e
  exact e

/-- The inclusion of the unit ball. -/
def ballInclusion (d : ℕ) : C(Metric.ball (0 : Fin d → ℂ) 1, Fin d → ℂ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A relative cocycle restricts to a cocycle of the ball supported at the centre. -/
theorem isRelCocycleOn_ballInclusion {d n : ℕ}
    (η : relativeCocycles ℂ (Fin d → ℂ) ℂ ({0}ᶜ : Set (Fin d → ℂ)) n) :
    IsRelCocycleOn {ballZero d} univ (singularCochainMap ℂ ℂ n (ballInclusion d) η.1) := by
  refine ⟨(IsVanishingOn.singularCochainMap ℂ (ballInclusion d)
    (mem_relativeCochains_iff_isVanishingOn.1 η.2.1)).mono fun x hx h => hx.2 (Subtype.ext h), ?_⟩
  rw [← singularCochainMap_singularCoboundary,
    show singularCoboundary ℂ (Fin d → ℂ) ℂ n η.1 = 0 from η.2.2, map_zero]
  exact isVanishingOn_zero _ _

/-- A positive simplex comes from the ball. -/
theorem exists_toMap_ballInclusion {d : ℕ} {p : Fin (2 * d + 1) → (Fin d → ℂ)}
    (hp : IsPositiveSimplexAtZero p) :
    ∃ s : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin d → ℂ) 1))) _⦋2 * d⦌,
      IsAffineSimplex id p s ∧ ∀ t, SingularSimplex.toMap
        (singularSimplexMap (2 * d) (ballInclusion d) s) t = SingularSimplex.affine p t := by
  obtain ⟨s, hs⟩ := exists_isAffineSimplex (continuous_id (X := Metric.ball (0 : Fin d → ℂ) 1)) hp
  exact ⟨s, hs, fun t => congrArg Subtype.val (toMap_eq_of_isAffineSimplex hs
    (fun t => ⟨_, affine_mem_ball hp.1 id t⟩) (fun _ => rfl) t)⟩

/-- A positive simplex of `ℂ^1` is a positive triangle. -/
theorem isPositiveTriangle_of_isPositiveSimplexAtZero {p : Fin 3 → (Fin 1 → ℂ)}
    (hp : IsPositiveSimplexAtZero (d := 1) p) : IsPositiveTriangle fun i => p i 0 := by
  obtain ⟨-, ⟨w, hw, hw1, hw0⟩, hdet⟩ := hp
  refine ⟨⟨w, hw, hw1, by simpa using congrFun hw0 0⟩, ?_⟩
  rw [Matrix.det_fin_two] at hdet
  simpa using hdet

/-- The class of the origin of `ℂ^1` has the value one on positive simplices. -/
theorem apply_eq_one_of_originClass_zero
    (η : relativeCocycles ℂ (Fin 1 → ℂ) ℂ ({0}ᶜ : Set (Fin 1 → ℂ)) 2)
    (hη : (Submodule.Quotient.mk η : relativeCohomology ℂ (Fin 1 → ℂ) ℂ
      ({0}ᶜ : Set (Fin 1 → ℂ)) 2) = originClass ℂ 0)
    {p : Fin 3 → (Fin 1 → ℂ)} (hp : IsPositiveSimplexAtZero (d := 1) p)
    {s : (TopCat.toSSet.obj (TopCat.of (Fin 1 → ℂ))) _⦋2⦌}
    (hs : ∀ t, SingularSimplex.toMap s t = SingularSimplex.affine p t) : η.1 s = 1 := by
  obtain ⟨ε, hε⟩ := Submodule.Quotient.mk_surjective _ (complexClass ℂ)
  have h := apply_eq_of_mk_eq (d := 1) hp hs (η := η)
    (η' := relativeCocycleMap ℂ ℂ 2 oneCoord mapsTo_oneCoord ε) (hη.trans (by
      change relativeCohomology.map ℂ ℂ 2 oneCoord mapsTo_oneCoord (complexClass ℂ) = _
      rw [← hε]
      rfl))
  rw [h, ← linearCombination_triangleChain_eq_one hε
    (isPositiveTriangle_of_isPositiveSimplexAtZero hp), triangleChain,
    Finsupp.linearCombination_single, one_smul]
  refine congrArg ε.1 (SingularSimplex.ext_toMap fun t => ?_)
  rw [SingularSimplex.toMap_ofMap]
  change SingularSimplex.toMap s t 0 = _
  rw [hs]
  simp [SingularSimplex.affine_apply]

/-- The class of the origin of `ℂ^(m + 2)` has a representative which is on the ball the product of
representatives for the factors, up to the coboundary of a cochain vanishing off both axes. -/
theorem exists_eq_cup_ball {m : ℕ}
    (φ : relativeCocycles ℂ (Fin (m + 1) → ℂ) ℂ ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * (m + 1)))
    (hφ : (Submodule.Quotient.mk φ : relativeCohomology ℂ (Fin (m + 1) → ℂ) ℂ
      ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * (m + 1))) = originClass ℂ m)
    (ψ : relativeCocycles ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2)
    (hψ : (Submodule.Quotient.mk ψ : relativeCohomology ℂ ℂ ℂ ({0}ᶜ : Set ℂ) 2) = complexClass ℂ) :
    ∃ (η : relativeCocycles ℂ (Fin (m + 1 + 1) → ℂ) ℂ ({0}ᶜ : Set (Fin (m + 1 + 1) → ℂ))
        (2 * (m + 1 + 1)))
      (ζ : singularCochain (Metric.ball (0 : Fin (m + 1 + 1) → ℂ) 1) ℂ (2 * (m + 1) + 1)),
      Submodule.Quotient.mk η = originClass ℂ (m + 1) ∧
        IsVanishingOn ζ (ballFst (m + 1) 1 ⁻¹' {ballZero (m + 1)})ᶜ ∧
        IsVanishingOn ζ (ballSnd (m + 1) 1 ⁻¹' {ballZero 1})ᶜ ∧
        singularCochainMap ℂ ℂ (2 * (m + 1 + 1)) (ballInclusion (m + 1 + 1)) η.1 =
          cochainCupAux (LinearMap.mul ℂ ℂ) (2 * (m + 1)) (2 * 1) (2 * (m + 1) + 1 + 1)
            (singularCochainMap ℂ ℂ (2 * (m + 1)) (ballFst (m + 1) 1)
              (singularCochainMap ℂ ℂ (2 * (m + 1)) (ballInclusion (m + 1)) φ.1))
            (singularCochainMap ℂ ℂ (2 * 1) (ballSnd (m + 1) 1)
              (singularCochainMap ℂ ℂ (2 * 1) (ballInclusion 1)
                (relativeCocycleMap ℂ ℂ 2 oneCoord mapsTo_oneCoord ψ).1)) -
            singularCoboundary ℂ _ ℂ (2 * (m + 1) + 1) ζ := by
  let φ₁ := relativeCocycleMap ℂ ℂ (2 * (m + 1))
    (⟨Prod.fst, continuous_fst⟩ : C((Fin (m + 1) → ℂ) × ℂ, Fin (m + 1) → ℂ))
    (mapsTo_preimage Prod.fst ({0}ᶜ : Set (Fin (m + 1) → ℂ))) φ
  let ψ₁ := relativeCocycleMap ℂ ℂ 2 (⟨Prod.snd, continuous_snd⟩ : C((Fin (m + 1) → ℂ) × ℂ, ℂ))
    (mapsTo_preimage Prod.snd ({0}ᶜ : Set ℂ)) ψ
  have hS := isOpen_preimage_over (Y := Fin (m + 1) → ℂ) (isOpen_compl_singleton (x := 0))
  have hT := isOpen_preimage_off ({0}ᶜ : Set (Fin (m + 1) → ℂ))
  obtain ⟨χ, hχ, θ, hθ, hd⟩ := exists_relativeCocycles_union_sub_eq_coboundaryTo hS hT
    (cochainCup_mem_relativeCochains_inf (LinearMap.mul ℂ ℂ) φ₁.2.1 ψ₁.2.1)
    (cochainCup_mem_singularCocycles_of_mem_relativeCocycles (LinearMap.mul ℂ ℂ) φ₁.2 ψ₁.2)
  have hcls : relativeCohomology.crossProduct ℂ hS hT (originClass ℂ m) (complexClass ℂ) =
      Submodule.Quotient.mk ⟨χ, hχ⟩ := by
    rw [← hφ, ← hψ]
    exact triadCupProduct_mk (LinearMap.mul ℂ ℂ) hS hT φ₁ ψ₁ hχ hθ hd
  let g := (complexSplitLast (m + 1)).comp (ballInclusion (m + 1 + 1))
  have hθ' : ∀ {S : Set ((Fin (m + 1) → ℂ) × ℂ)}, θ ∈ relativeCochains ℂ _ ℂ S _ →
      IsVanishingOn (-singularCochainMap ℂ ℂ (2 * (m + 1) + 1) g θ) (g ⁻¹' S) := fun h =>
    mem_relativeCochains_iff_isVanishingOn.1 (neg_mem
      ((mem_relativeCochains_iff_isVanishingOn (R := ℂ)).2
        (IsVanishingOn.singularCochainMap ℂ g (mem_relativeCochains_iff_isVanishingOn.1 h))))
  refine ⟨relativeCocycleMap ℂ ℂ (2 * (m + 1 + 1)) (complexSplitLast (m + 1))
      (mapsTo_complexSplitLast (m + 1)) ⟨χ, hχ⟩, -singularCochainMap ℂ ℂ (2 * (m + 1) + 1) g θ,
    (congrArg (relativeCohomology.map ℂ ℂ (2 * (m + 1 + 1)) (complexSplitLast (m + 1))
      (mapsTo_complexSplitLast (m + 1))) hcls).symm,
    (hθ' hθ.1).mono fun x hx h => hx (Subtype.ext h),
    (hθ' hθ.2).mono fun x hx h => hx (Subtype.ext (funext fun i => by
      rw [Subsingleton.elim i 0]
      exact h)), ?_⟩
  have hd' : χ = cochainCupAux (LinearMap.mul ℂ ℂ) (2 * (m + 1)) 2 (2 * (m + 1) + 2) φ₁.1 ψ₁.1 +
      singularCoboundary ℂ _ ℂ (2 * (m + 1) + 1) θ := sub_eq_iff_eq_add'.1 hd.symm
  change singularCochainMap ℂ ℂ (2 * (m + 1) + 2) g χ = _
  rw [hd', map_add, map_neg, sub_neg_eq_add, singularCochainMap_singularCoboundary]
  exact congrArg (· + _)
    (singularCochainMap_cochainCupAux (LinearMap.mul ℂ ℂ) _ _ _ g φ₁.1 ψ₁.1)

/-- **The class of the origin has the value one on positive simplices.** -/
theorem apply_eq_one_of_originClass {m : ℕ}
    (η : relativeCocycles ℂ (Fin (m + 1) → ℂ) ℂ ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * (m + 1)))
    (hη : (Submodule.Quotient.mk η : relativeCohomology ℂ (Fin (m + 1) → ℂ) ℂ
      ({0}ᶜ : Set (Fin (m + 1) → ℂ)) (2 * (m + 1))) = originClass ℂ m)
    {p : Fin (2 * (m + 1) + 1) → (Fin (m + 1) → ℂ)} (hp : IsPositiveSimplexAtZero p)
    {s : (TopCat.toSSet.obj (TopCat.of (Fin (m + 1) → ℂ))) _⦋2 * (m + 1)⦌}
    (hs : ∀ t, SingularSimplex.toMap s t = SingularSimplex.affine p t) : η.1 s = 1 := by
  induction m with
  | zero => exact apply_eq_one_of_originClass_zero η hη hp hs
  | succ m ih =>
    obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (originClass ℂ m)
    obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _ (complexClass ℂ)
    obtain ⟨η', ζ, hη', hζ₁, hζ₂, he⟩ := exists_eq_cup_ball φ hφ ψ hψ
    obtain ⟨s', -, hs'⟩ := exists_toMap_ballInclusion hp
    obtain rfl : singularSimplexMap (2 * (m + 1 + 1)) (ballInclusion (m + 1 + 1)) s' = s :=
      SingularSimplex.ext_toMap fun t => (hs' t).trans (hs t).symm
    rw [apply_eq_of_mk_eq hp hs (hη.trans hη'.symm)]
    obtain ⟨pa, hpa⟩ := exists_isPositiveSimplexAtZero (m + 1)
    obtain ⟨pb, hpb⟩ := exists_isPositiveSimplexAtZero 1
    obtain ⟨sa, hsa, hsa'⟩ := exists_toMap_ballInclusion hpa
    obtain ⟨sb, hsb, hsb'⟩ := exists_toMap_ballInclusion hpb
    have h := isRelCocycleOn_ballInclusion φ
    have hT : IsRelCocycleOn (ballFst (m + 1) 1 ⁻¹' {ballZero (m + 1)}) univ
        (singularCochainMap ℂ ℂ (2 * (m + 1)) (ballFst (m + 1) 1)
          (singularCochainMap ℂ ℂ (2 * (m + 1)) (ballInclusion (m + 1)) φ.1)) := by
      refine ⟨(IsVanishingOn.singularCochainMap ℂ (ballFst (m + 1) 1) h.1).mono fun x hx =>
        ⟨mem_univ _, hx.2⟩, ?_⟩
      rw [← singularCochainMap_singularCoboundary]
      exact (IsVanishingOn.singularCochainMap ℂ (ballFst (m + 1) 1) h.2).mono fun _ _ => mem_univ _
    have h₁ : singularCochainMap ℂ ℂ (2 * (m + 1)) (ballSlice (m + 1) 1)
        (singularCochainMap ℂ ℂ (2 * (m + 1)) (ballFst (m + 1) 1)
          (singularCochainMap ℂ ℂ (2 * (m + 1)) (ballInclusion (m + 1)) φ.1)) sa = 1 := by
      refine (congrArg (singularCochainMap ℂ ℂ (2 * (m + 1)) (ballInclusion (m + 1)) φ.1)
        (SingularSimplex.ext_toMap fun t => ?_)).trans (ih φ hφ hpa hsa')
      exact ballFst_ballPair (_, ballZero 1)
    have h₂ := apply_eq_one_of_originClass_zero
      (relativeCocycleMap ℂ ℂ 2 oneCoord mapsTo_oneCoord ψ) (by
        change relativeCohomology.map ℂ ℂ 2 oneCoord mapsTo_oneCoord (Submodule.Quotient.mk ψ) = _
        rw [hψ]
        rfl) hpb hsb'
    refine (congrFun he s').trans ((value_cup_eq_mul (a := m + 1) (b := 1) (k := 2 * (m + 1) + 1)
      rfl hT (isRelCocycleOn_ballInclusion _) hζ₁ hζ₂ ?_ hpa hsa hpb hsb hp hs').trans ?_)
    · rw [← he]
      exact (isRelCocycleOn_ballInclusion η').1.mono fun x hx => ⟨mem_univ _, hx⟩
    · rw [h₁, one_mul]
      exact h₂

end OpenCochains
