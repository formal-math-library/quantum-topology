/-
Products with the circle have simplicial volume zero.
-/
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.SingularHomology.SelfMapNorm
import Canon.Lemmas.TopManifold.InteriorDetection
import Canon.Lemmas.TopManifold.RelativeFundamentalClassSum
import Canon.TopManifold.SimplicialVolume
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Products with the circle have simplicial volume zero

Let `M = P × S¹` be a 3-manifold with boundary `A × S¹`, connected interior and a collar, given
as in `TopManifold.eq_zero_of_restriction_eq_zero`.  Squaring the circle coordinate multiplies
every class of `H₃(M, ∂M; R)` by `2`.  A continuous map does not increase the norm of a class,
so every real class has norm zero, and the simplicial volume of every space homeomorphic to `M`
vanishes.

* `Manifold3.CircleProduct.Collared`: the hypotheses.
* `Manifold3.CircleProduct.Collared.map_squaring`: squaring multiplies by `2`.
* `Manifold3.CircleProduct.Collared.simplicialVolume_eq_zero`: the volume vanishes.
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial Set Topology TopManifold

namespace Manifold3.CircleProduct

noncomputable section

variable {P : Type} [TopologicalSpace P]

/-- The map `(p, z) ↦ (p, z²)`. -/
def squaring : C(P × Circle, P × Circle) where
  toFun x := (x.1, x.2 * x.2)
  continuous_toFun := by fun_prop

/-- The deck transformation `(p, z) ↦ (p, -z)` of `squaring`. -/
def halfTurn : C(P × Circle, P × Circle) where
  toFun x := (x.1, Circle.exp Real.pi * x.2)
  continuous_toFun := by fun_prop

theorem exp_pi_mul_exp_pi : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
  rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]

theorem squaring_comp_halfTurn : squaring.comp halfTurn = (squaring : C(P × Circle, _)) := by
  ext1 x
  refine Prod.ext rfl ?_
  simp only [squaring, halfTurn, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [mul_mul_mul_comm, exp_pi_mul_exp_pi, one_mul]

theorem squaring_eq_iff (p : P) (x : P × Circle) :
    squaring x = (p, 1) ↔ x = (p, 1) ∨ x = (p, Circle.exp Real.pi) := by
  constructor
  · intro h
    simp only [squaring, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨hp, hz⟩ := h
    have hz' : (x.2 : ℂ) * x.2 = 1 := by rw [← Circle.coe_mul, hz, Circle.coe_one]
    rcases mul_self_eq_one_iff.1 hz' with h1 | h1
    · exact Or.inl (Prod.ext hp (Circle.ext (by simpa using h1)))
    · refine Or.inr (Prod.ext hp (Circle.ext ?_))
      simpa [Circle.coe_exp, Complex.exp_pi_mul_I] using h1
  · rintro (rfl | rfl)
    · exact Prod.ext rfl (mul_one _)
    · exact Prod.ext rfl exp_pi_mul_exp_pi

/-- The part of `P × S¹` where the circle coordinate has positive real part. -/
abbrev rightHalf : Set (P × Circle) := {x | 0 < (x.2 : ℂ).re}

omit [TopologicalSpace P] in
theorem notMem_rightHalf (p : P) : ((p, Circle.exp Real.pi) : P × Circle) ∉ rightHalf := by
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The product `P × S¹` is a 3-manifold with boundary `A × S¹`, connected interior and a collar:
`ρ` is homotopic to the identity through maps preserving the boundary and sends the complement
of the compact subset `K` of the interior into the boundary. -/
structure Collared (A : Set P) (p₀ : P) : Prop where
  manifold : IsTopologicalManifold 3 (P × Circle)
  isClosed : IsClosed A
  boundary_eq : boundary 3 (P × Circle) = Prod.fst ⁻¹' A
  notMem : p₀ ∉ A
  isPreconnected : IsPreconnected (Prod.fst ⁻¹' A : Set (P × Circle))ᶜ
  collar : ∃ (K : Set (P × Circle)) (H : C((P × Circle) × unitInterval, P × Circle)),
    IsCompact K ∧ Disjoint K (Prod.fst ⁻¹' A) ∧ (∀ x, H (x, 0) = x) ∧
      (∀ x ∈ Kᶜ, H (x, 1) ∈ (Prod.fst ⁻¹' A : Set (P × Circle))) ∧
      ∀ x : P × Circle, x.1 ∈ A → ∀ t, (H (x, t)).1 ∈ A

namespace Collared

variable {A : Set P} {p₀ : P} (h : Collared A p₀) (R : Type) [CommRing R]

include h

/-- The boundary. -/
theorem isClosed_boundary : IsClosed (boundary 3 (P × Circle)) := by
  rw [h.boundary_eq]
  exact h.isClosed.preimage continuous_fst

theorem mapsTo {f : C(P × Circle, P × Circle)} (hf : ∀ x, (f x).1 = x.1) :
    MapsTo f (boundary 3 (P × Circle)) (boundary 3 (P × Circle)) := fun x hx => by
  rw [h.boundary_eq] at hx ⊢
  change (f x).1 ∈ A
  rwa [hf]

theorem notMem_boundary (z : Circle) : (p₀, z) ∉ boundary 3 (P × Circle) := by
  rw [h.boundary_eq]
  exact h.notMem

theorem eq_zero_of_pairRestriction
    (δ : relativeHomology R (univ : Set (P × Circle)) (boundary 3 (P × Circle)) (subset_univ _) 3)
    (hδ : (pairRestriction R (boundary 3 (P × Circle)) (p₀, 1) (h.notMem_boundary 1)).hom δ = 0) :
    δ = 0 := by
  obtain ⟨K, H, hK, hKB, h0, h1, hH⟩ := h.collar
  refine eq_zero_of_restriction_eq_zero R h.manifold h.isClosed_boundary
    (by rw [h.boundary_eq]; exact h.isPreconnected)
    (ρ := ⟨fun x => H (x, 1), by fun_prop⟩) hK (by rw [h.boundary_eq]; exact hKB)
    (by rw [h.boundary_eq]; exact h1) H h0 (fun _ => rfl) (fun x hx t => ?_) _ δ hδ
  rw [h.boundary_eq] at hx ⊢
  exact hH x hx t

/-- The half turn is homotopic to the identity through maps preserving the boundary. -/
theorem map_halfTurn :
    relativeHomology.map R halfTurn (subset_univ (boundary 3 (P × Circle)))
      (subset_univ (boundary 3 (P × Circle))) (mapsTo_univ _ _)
      (h.mapsTo fun _ => rfl) 3 = 𝟙 _ := by
  let H : C((P × Circle) × unitInterval, P × Circle) :=
    ⟨fun q => (q.1.1, Circle.exp (q.2 * Real.pi) * q.1.2), by fun_prop⟩
  rw [← relativeHomology.map_eq_of_homotopy R (f := ContinuousMap.id (P × Circle)) (g := halfTurn)
    (mapsTo_id _) _ H (fun x => by simp [H]) (fun x => by simp [H, halfTurn])
    (fun x hx t => ?_) 3]
  · exact relativeHomology.map_id R _ _ _ 3
  · rw [h.boundary_eq] at hx ⊢
    exact hx

/-- Squaring doubles the restriction at the base point. -/
theorem pairRestriction_map_squaring
    (α : relativeHomology R (univ : Set (P × Circle)) (boundary 3 (P × Circle)) (subset_univ _) 3) :
    (pairRestriction R (boundary 3 (P × Circle)) (p₀, 1) (h.notMem_boundary 1)).hom
        ((relativeHomology.map R squaring (subset_univ _) (subset_univ _)
          (mapsTo_univ _ _) (h.mapsTo fun _ => rfl) 3).hom α) =
      (pairRestriction R (boundary 3 (P × Circle)) (p₀, 1) (h.notMem_boundary 1)).hom α +
        (pairRestriction R (boundary 3 (P × Circle)) (p₀, 1) (h.notMem_boundary 1)).hom α := by
  have := h.manifold.t2Space
  set c : P × Circle := (p₀, 1) with hc
  set a : P × Circle := (p₀, Circle.exp Real.pi) with ha
  let B : Set (P × Circle) := boundary 3 (P × Circle)
  have hcB : c ∉ B := h.notMem_boundary 1
  have haB : a ∉ B := h.notMem_boundary _
  let Q : Set (P × Circle) := {c, a}
  have hcR : c ∈ rightHalf := by simp [c]
  have haR : a ∉ rightHalf := notMem_rightHalf p₀
  have hBQ : MapsTo (ContinuousMap.id (P × Circle)) B Qᶜ := by
    rintro x hx (h1 | h1)
    · exact hcB (h1 ▸ hx)
    · exact haB ((mem_singleton_iff.1 h1) ▸ hx)
  have hcQ : ({c} : Set (P × Circle)) ⊆ Q := singleton_subset_iff.2 (mem_insert _ _)
  have haQ : ({a} : Set (P × Circle)) ⊆ Q := singleton_subset_iff.2 (Or.inr rfl)
  let αQ : homologyAlong R Q 3 := (relativeHomology.map R (ContinuousMap.id (P × Circle))
    (subset_univ B) (subset_univ Qᶜ) (mapsTo_univ _ _) hBQ 3).hom α
  -- the class at the base point comes from the right half
  have hopen : IsOpen (rightHalf : Set (P × Circle)) := isOpen_lt continuous_const (by fun_prop)
  let w₀ : ↥(rightHalf : Set (P × Circle)) := ⟨c, hcR⟩
  let ι : C(↥(rightHalf : Set (P × Circle)), P × Circle) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι₀ : MapsTo ι ({w₀}ᶜ : Set ↥(rightHalf : Set (P × Circle))) ({c}ᶜ : Set (P × Circle)) :=
      fun v hv h' =>
    hv (Subtype.ext h')
  have hιQ : MapsTo ι ({w₀}ᶜ : Set ↥(rightHalf : Set (P × Circle))) Qᶜ := by
    rintro v hv (h' | h')
    · exact hv (Subtype.ext h')
    · exact haR (mem_singleton_iff.1 h' ▸ v.2)
  obtain ⟨z, hz⟩ := (homologyAlong.bijective_map_singleton_of_isOpenEmbedding R ι
    hopen.isOpenEmbedding_subtypeVal w₀ isClosed_singleton hι₀ 3).2
    ((pairRestriction R B c hcB).hom α)
  let Z₁ : homologyAlong R Q 3 := (relativeHomology.map R ι (subset_univ ({w₀}ᶜ : Set ↥(rightHalf
      : Set (P × Circle))))
    (subset_univ Qᶜ) (mapsTo_univ _ _) hιQ 3).hom z
  have hsq : ∀ x : P × Circle, squaring (halfTurn x) = squaring x := fun x =>
    DFunLike.congr_fun squaring_comp_halfTurn x
  have hτQ : MapsTo halfTurn Qᶜ Qᶜ := by
    intro x hx hq
    exact hx ((squaring_eq_iff p₀ x).1 (hsq x ▸ (squaring_eq_iff p₀ _).2 hq))
  let Z₂ : homologyAlong R Q 3 := (relativeHomology.map R halfTurn (subset_univ Qᶜ)
    (subset_univ Qᶜ) (mapsTo_univ _ _) hτQ 3).hom Z₁
  have hτc : MapsTo halfTurn ({c}ᶜ : Set (P × Circle)) {a}ᶜ := by
    intro x hx h'
    simp only [mem_singleton_iff, halfTurn, ContinuousMap.coe_mk, a, Prod.mk.injEq,
      mul_eq_left] at h'
    exact hx (Prod.ext h'.1 h'.2)
  have hτa : MapsTo halfTurn ({a}ᶜ : Set (P × Circle)) {c}ᶜ := by
    intro x hx h'
    simp only [mem_singleton_iff, halfTurn, ContinuousMap.coe_mk, c, Prod.mk.injEq] at h'
    refine hx (Prod.ext h'.1 ?_)
    calc x.2 = Circle.exp Real.pi * (Circle.exp Real.pi * x.2) := by
          rw [← mul_assoc, exp_pi_mul_exp_pi, one_mul]
      _ = Circle.exp Real.pi := by rw [h'.2, mul_one]
  -- the restrictions of the two halves
  have h1c : (homologyAlong.restrict R hcQ 3).hom Z₁ = (pairRestriction R B c hcB).hom α := by
    rw [← hz]
    exact congrArg (fun φ => φ.hom z)
      (relativeHomology.map_comp R ι (ContinuousMap.id (P × Circle))
        (subset_univ ({w₀}ᶜ : Set ↥(rightHalf : Set (P × Circle)))) (subset_univ Qᶜ)
        (subset_univ ({c}ᶜ : Set (P × Circle))) (mapsTo_univ _ _) hιQ (mapsTo_univ _ _)
        (fun _ hx => compl_subset_compl.2 hcQ hx) 3).symm
  have h1a : (homologyAlong.restrict R haQ 3).hom Z₁ = 0 :=
    relativeHomology.map_id_map_eq_zero_of_notMem_range R ι hιQ
      (z := a) (fun ⟨v, hv⟩ => haR (hv ▸ v.2)) _ 3 z
  have hrestr : ∀ {x y : P × Circle} (hx : ({x} : Set (P × Circle)) ⊆ Q)
      (hy : ({y} : Set (P × Circle)) ⊆ Q) (hm : MapsTo halfTurn ({x}ᶜ : Set (P × Circle)) {y}ᶜ),
      (homologyAlong.restrict R hy 3).hom Z₂ =
        (relativeHomology.map R halfTurn (subset_univ ({x}ᶜ : Set (P × Circle)))
          (subset_univ ({y}ᶜ : Set (P × Circle))) (mapsTo_univ _ _) hm 3).hom
          ((homologyAlong.restrict R hx 3).hom Z₁) := fun {x y} hx hy hm =>
    relativeHomology.map_map_eq_map_map R halfTurn
      (ContinuousMap.id (P × Circle)) (ContinuousMap.id (P × Circle)) halfTurn rfl (subset_univ Qᶜ)
      (subset_univ Qᶜ) (subset_univ ({x}ᶜ : Set (P × Circle)))
      (subset_univ ({y}ᶜ : Set (P × Circle)))
      (mapsTo_univ _ _) hτQ (mapsTo_univ _ _) (fun _ h' => compl_subset_compl.2 hy h')
      (mapsTo_univ _ _) (fun _ h' => compl_subset_compl.2 hx h') (mapsTo_univ _ _) hm 3 Z₁
  have hcharts : ∀ y : P × Circle, ∃ (U : Set (P × Circle)) (φ : U → EuclideanHalfSpace 3),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ := fun y => by
    obtain ⟨Φ, hΦ⟩ := h.manifold.exists_halfSpace_chart y
    exact ⟨Φ.source, Φ.source.domRestrict Φ, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩
  have hsum : αQ = Z₁ + Z₂ := by
    rw [← sub_eq_zero]
    refine (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R hcharts
      ((finite_singleton a).insert c).isCompact).2 _ fun x hx => ?_
    have hQ : ∀ {y : P × Circle} (hy : ({y} : Set (P × Circle)) ⊆ Q) (hyB : y ∉ B),
        (homologyAlong.restrict R hy 3).hom αQ = (pairRestriction R B y hyB).hom α :=
      fun {y} hy hyB =>
      congrArg (fun φ => φ.hom α) (relativeHomology.map_id_comp_map_id R (subset_univ B)
        (subset_univ Qᶜ) (subset_univ ({y}ᶜ : Set (P × Circle))) (mapsTo_univ _ _) hBQ
        (mapsTo_univ _ _) (fun _ hw => compl_subset_compl.2 hy hw) (mapsTo_univ _ _)
        (mapsTo_id_compl_singleton_val ⟨y, hyB⟩) 3)
    rw [map_sub, map_add, sub_eq_zero]
    rcases hx with rfl | rfl
    · rw [hQ hcQ hcB, h1c, hrestr haQ hcQ hτa, h1a, map_zero, add_zero]
    · have e := relativeHomology.map_map_eq_map_map R halfTurn (ContinuousMap.id (P × Circle))
        (ContinuousMap.id (P × Circle)) halfTurn rfl (subset_univ B) (subset_univ B)
        (subset_univ ({c}ᶜ : Set (P × Circle))) (subset_univ ({a}ᶜ : Set (P × Circle)))
        (mapsTo_univ _ _) (h.mapsTo fun _ => rfl) (mapsTo_univ _ _)
        (mapsTo_id_compl_singleton_val ⟨a, haB⟩) (mapsTo_univ _ _)
        (mapsTo_id_compl_singleton_val ⟨c, hcB⟩) (mapsTo_univ _ _) hτc 3 α
      rw [h.map_halfTurn R] at e
      rw [hQ haQ haB, h1a, hrestr hcQ haQ hτc, h1c, zero_add]
      exact e
  -- both halves go to the class at the base point
  have hfQ : MapsTo squaring Qᶜ ({c}ᶜ : Set (P × Circle)) := fun x hx h' =>
    hx ((squaring_eq_iff p₀ x).1 h')
  let F := relativeHomology.map R squaring (subset_univ Qᶜ)
    (subset_univ ({c}ᶜ : Set (P × Circle))) (mapsTo_univ _ _) hfQ 3
  have hF : (pairRestriction R B c hcB).hom
      ((relativeHomology.map R squaring (subset_univ B) (subset_univ B)
        (mapsTo_univ _ _) (h.mapsTo fun _ => rfl) 3).hom α) = F.hom αQ :=
    relativeHomology.map_map_eq_map_map R squaring (ContinuousMap.id (P × Circle))
      (ContinuousMap.id (P × Circle)) squaring rfl (subset_univ B) (subset_univ B)
      (subset_univ Qᶜ) (subset_univ ({c}ᶜ : Set (P × Circle))) (mapsTo_univ _ _)
      (h.mapsTo fun _ => rfl) (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val ⟨c, hcB⟩)
      (mapsTo_univ _ _) hBQ (mapsTo_univ _ _) hfQ 3 α
  have hF₂ : F.hom Z₂ = F.hom Z₁ :=
    congrArg (fun φ => φ.hom Z₁) ((relativeHomology.map_comp R halfTurn squaring
      (subset_univ Qᶜ) (subset_univ Qᶜ) (subset_univ ({c}ᶜ : Set (P × Circle)))
      (mapsTo_univ _ _) hτQ (mapsTo_univ _ _) hfQ 3).symm.trans
      (relativeHomology.map_congr R squaring_comp_halfTurn _ _ _ _ (mapsTo_univ _ _) hfQ 3))
  have hF₁ : F.hom Z₁ = (pairRestriction R B c hcB).hom α := by
    rw [← hz]
    refine (congrArg (fun φ => φ.hom z) (relativeHomology.map_comp R ι squaring
      (subset_univ ({w₀}ᶜ : Set ↥(rightHalf : Set (P × Circle)))) (subset_univ Qᶜ)
      (subset_univ ({c}ᶜ : Set (P × Circle))) (mapsTo_univ _ _) hιQ (mapsTo_univ _ _) hfQ
      3).symm).trans ?_
    refine LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ?_) z
    let H : C(↥(rightHalf : Set (P × Circle)) × unitInterval, P × Circle) :=
      ⟨fun q => ((q.1 : P × Circle).1,
        Circle.exp ((1 + (q.2 : ℝ)) * Complex.arg ((q.1 : P × Circle).2 : ℂ))), by
        refine Continuous.prodMk (by fun_prop)
          (Circle.exp.continuous.comp (Continuous.mul (by fun_prop) ?_))
        exact continuous_iff_continuousAt.2 fun q =>
          ContinuousAt.comp (x := q)
            (f := fun v : ↥(rightHalf : Set (P × Circle)) × unitInterval =>
              ((v.1 : P × Circle).2 : ℂ))
            (Complex.continuousAt_arg (Or.inl q.1.2)) (Continuous.continuousAt (by fun_prop))⟩
    refine (relativeHomology.map_eq_of_homotopy R _ _ H ?_ ?_ ?_ 3).symm
    · intro v
      refine Prod.ext rfl ?_
      simp [H, ι, Circle.exp_arg]
    · intro v
      refine Prod.ext rfl ?_
      simp only [H, ι, squaring, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Icc.coe_one]
      rw [one_add_one_eq_two, two_mul, Circle.exp_add, Circle.exp_arg]
    · intro v hv u h'
      simp only [mem_singleton_iff, H, ContinuousMap.coe_mk, c, Prod.mk.injEq] at h'
      obtain ⟨h1, h2⟩ := h'
      have harg := abs_lt.1 ((Complex.abs_arg_lt_pi_div_two_iff).2 (Or.inl v.2))
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h2
      have hu := u.2
      have hpi := Real.pi_pos
      have hm0 : m = 0 := by
        have hlo : (-1 : ℝ) < m := by nlinarith [harg.1, harg.2, hu.1, hu.2]
        have hhi : (m : ℝ) < 1 := by nlinarith [harg.1, harg.2, hu.1, hu.2]
        have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
        have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
        omega
      rw [hm0, Int.cast_zero, zero_mul] at hm
      have harg0 : Complex.arg ((v : P × Circle).2 : ℂ) = 0 :=
        (mul_eq_zero.1 hm).resolve_left (by linarith [hu.1])
      refine hv (Subtype.ext (Prod.ext h1 ?_))
      rw [← Circle.exp_arg (v : P × Circle).2, harg0, Circle.exp_zero]
  rw [hF, hsum, map_add, hF₂, hF₁]

/-- Squaring multiplies every class of `H₃(M, ∂M; R)` by `2`. -/
theorem map_squaring
    (α : relativeHomology R (univ : Set (P × Circle)) (boundary 3 (P × Circle)) (subset_univ _) 3) :
    (relativeHomology.map R squaring (subset_univ (boundary 3 (P × Circle)))
      (subset_univ (boundary 3 (P × Circle))) (mapsTo_univ _ _) (h.mapsTo fun _ => rfl) 3).hom α =
      α + α := by
  rw [← sub_eq_zero]
  refine h.eq_zero_of_pairRestriction R _ ?_
  rw [map_sub, map_add, h.pairRestriction_map_squaring, sub_self]

/-- **A space homeomorphic to such a product has simplicial volume zero**, for every orientation
of its interior. -/
theorem simplicialVolume_eq_zero {S : Type} [TopologicalSpace S] (e : S ≃ₜ P × Circle)
    (μ : ROrientation ℤ 3 ↥(manifoldBoundary 3 S)ᶜ) : simplicialVolume μ = 0 := by
  let B : Set (P × Circle) := boundary 3 (P × Circle)
  have hBS : ∀ x, x ∈ boundary 3 S ↔ e x ∈ B := fun x =>
    (Set.ext_iff.1 (preimage_boundary e) x).symm
  let f : C(S, P × Circle) := e
  let g : C(P × Circle, S) := e.symm
  have hf : MapsTo f (boundary 3 S) B := fun x hx => (hBS x).1 hx
  have hg : MapsTo g B (boundary 3 S) := fun x hx => (hBS _).2 (by
    change e (e.symm x) ∈ B
    rwa [e.apply_symm_apply])
  have hs : MapsTo (squaring : C(P × Circle, P × Circle)) B B := h.mapsTo fun _ => rfl
  have key : ∀ γ : relativeHomology ℝ (univ : Set S) (boundary 3 S) (subset_univ _) 3,
      relativeHomology.gromovNorm univ (boundary 3 S) (subset_univ _) 3 γ = 0 := by
    intro γ
    refine relativeHomology.gromovNorm_eq_zero_of_map_eq_add_self (g.comp (squaring.comp f))
      ((hg.comp hs).comp hf) ?_
    rw [relativeHomology.map_comp ℝ (squaring.comp f) g (subset_univ _) (subset_univ B) _
      (mapsTo_univ _ _) (hs.comp hf) (mapsTo_univ _ _) hg 3,
      relativeHomology.map_comp ℝ f squaring (subset_univ _) (subset_univ B) _
      (mapsTo_univ _ _) hf (mapsTo_univ _ _) hs 3]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [h.map_squaring ℝ, map_add]
    have hid : relativeHomology.map ℝ f (subset_univ (boundary 3 S)) (subset_univ B)
          (mapsTo_univ _ _) hf 3 ≫
        relativeHomology.map ℝ g (subset_univ B) (subset_univ (boundary 3 S))
          (mapsTo_univ _ _) hg 3 = 𝟙 _ :=
      ((relativeHomology.map_comp ℝ f g _ (subset_univ B) _ _ hf _ hg 3).symm.trans
        (relativeHomology.map_congr ℝ (g := ContinuousMap.id S)
          (ContinuousMap.ext e.symm_apply_apply) _ _ _ _ (mapsTo_univ _ _) (mapsTo_id _) 3)).trans
        (relativeHomology.map_id ℝ _ _ _ 3)
    have e' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hid) γ
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] at e'
    rw [e']
  unfold simplicialVolume
  set T := {r | ∃ c₀, _}
  have h0 : ∀ r ∈ T, r = 0 := by
    rintro r ⟨c₀, -, -, rfl⟩
    exact key _
  rcases T.eq_empty_or_nonempty with hT | ⟨r, hr⟩
  · rw [hT, Real.sInf_empty]
  · have : T = {0} := Set.eq_singleton_iff_unique_mem.2 ⟨h0 r hr ▸ hr, h0⟩
    rw [this, csInf_singleton]

end Collared

end

end Manifold3.CircleProduct
