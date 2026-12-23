/-
Products of forms on the two factors of a product manifold.
-/
import Canon.Lemmas.Manifold.LocalCohomology.ClosedDuality
import Canon.Lemmas.Manifold.WedgeAlgebra.ProductIntegral

/-!
# External products

For forms `θ` on `X` and `φ` on `Y`, the form `pr₁*θ ∧ pr₂*φ` on `X × Y`: its derivative, where
it is closed, and the integral of the wedge product of two such forms, which is, up to a sign, the
product of the two pairings on the factors.

## Main results

* `Manifold.LocalCohomology.extDeriv_externalWedge`
* `Manifold.LocalCohomology.pairing_externalWedge`
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

section Degree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {p q r : ℕ}

/-- A form of degree `p` as one of degree `r = p`. -/
def castForm (h : p = r) (η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) :
    (x : M) → TangentSpace I x [⋀^Fin r]→L[ℝ] ℝ := h ▸ η

omit [IsManifold I ∞ M] in
/-- The values of a form with renamed degree. -/
theorem castForm_apply (h : p = r) (η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) (x : M)
    (v : Fin r → TangentSpace I x) : castForm h η x v = η x (v ∘ ⇑(finCongr h)) := by
  subst h
  rfl

omit [IsManifold I ∞ M] in
/-- Renaming the degree twice. -/
theorem castForm_castForm {s : ℕ} (h : p = q) (h' : q = s)
    (η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) :
    castForm h' (castForm h η) = castForm (h.trans h') η := by
  subst h h'
  rfl

omit [IsManifold I ∞ M] in
/-- Renaming the degree is homogeneous. -/
theorem castForm_smul (h : p = r) (t : ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) :
    castForm h (t • η) = t • castForm h η := by
  subst h
  rfl

variable {P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)}

/-- Renaming the degree keeps closed forms. -/
theorem castForm_mem_cocyclesOn (h : p = r) {U : Set M}
    {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hη : η ∈ cocyclesOn P U p) :
    castForm h η ∈ cocyclesOn P U r := by
  subst h
  exact hη

/-- Renaming the degree keeps exact forms. -/
theorem castForm_mem_coboundariesOn (h : p = r) {U : Set M}
    {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hη : η ∈ coboundariesOn P U p) :
    castForm h η ∈ coboundariesOn P U r := by
  subst h
  exact hη

/-- Renaming the degree keeps forms with compact support. -/
theorem castForm_mem_compactFormsIn (h : p = r) {U : Set M}
    {η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hη : η ∈ compactFormsIn P U p) :
    castForm h η ∈ compactFormsIn P U r := by
  subst h
  exact hη

omit [IsManifold I ∞ M] in
/-- A wedge product whose first factor has a renamed degree. -/
theorem wedgeForms_castForm_left (h : p = r)
    (η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms (castForm h η) θ = castForm (congrArg (· + q) h) (wedgeForms η θ) := by
  subst h
  rfl

omit [IsManifold I ∞ M] in
/-- A wedge product at a point only sees the values of the factors there. -/
theorem wedgeForms_apply_congr {α α' : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {β β' : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} {x : M} (hα : α x = α' x)
    (hβ : β x = β' x) : wedgeForms α β x = wedgeForms α' β' x := by
  show wedgeAt (E := E) (α x) (β x) = wedgeAt (E := E) (α' x) (β' x)
  rw [hα, hβ]

omit [IsManifold I ∞ M] in
/-- A wedge product is associative. -/
theorem wedgeForms_assoc (α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)
    (γ : (x : M) → TangentSpace I x [⋀^Fin r]→L[ℝ] ℝ) :
    wedgeForms (wedgeForms α β) γ =
      castForm (Nat.add_assoc p q r).symm (wedgeForms α (wedgeForms β γ)) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [castForm_apply]
  exact WedgeAlgebra.wedgeAt_assoc (E := E) (α x) (β x) (γ x) v

omit [IsManifold I ∞ M] in
/-- A wedge product is graded commutative. -/
theorem wedgeForms_comm (α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms α β = (-1 : ℝ) ^ (p * q) • castForm (Nat.add_comm q p) (wedgeForms β α) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  show _ = (-1 : ℝ) ^ (p * q) • castForm (Nat.add_comm q p) (wedgeForms β α) x v
  rw [castForm_apply]
  exact WedgeAlgebra.wedgeAt_comm (E := E) (α x) (β x) v

omit [IsManifold I ∞ M] in
/-- The wedge product is homogeneous in the first form. -/
theorem wedgeForms_smul_left (t : ℝ) (α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms (t • α) β = t • wedgeForms α β :=
  funext fun _ => WedgeAlgebra.wedgeAt_smul_left _ _ _

omit [IsManifold I ∞ M] in
/-- The wedge product is homogeneous in the second form. -/
theorem wedgeForms_smul_right (t : ℝ) (α : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms α (t • β) = t • wedgeForms α β :=
  funext fun _ => WedgeAlgebra.wedgeAt_smul_right _ _ _

omit [IsManifold I ∞ M] in
/-- A wedge product whose second factor has a renamed degree. -/
theorem wedgeForms_castForm_right (h : q = r)
    (η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    wedgeForms η (castForm h θ) = castForm (congrArg (p + ·) h) (wedgeForms η θ) := by
  subst h
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]
  (o : Orientation I M)

/-- The integral does not see a renamed degree. -/
theorem integral_castForm (h : p = r) (η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ) :
    integral I o (castForm h η) = integral I o η := by
  subst h
  rfl

/-- The integral is homogeneous. -/
theorem integral_smul_form (t : ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (hp : p = finrank ℝ E) : integral I o (t • η) = t * integral I o η := by
  rw [integral, integral, dif_pos hp, dif_pos hp, ← smul_eq_mul]
  exact chartSum_smul I o t η hp (finBasis ℝ E) (finBasis ℝ E).addHaar
    (fun c => ⇑((chartPartition I M).1 c)) id

end Degree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] {i j p q : ℕ}

/-- The form `pr₁*θ ∧ pr₂*φ` on a product. -/
def externalWedge (θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ)
    (φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ) :
    (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin (i + j)]→L[ℝ] ℝ :=
  wedgeForms (pullback (I.prod J) I Prod.fst θ) (pullback (I.prod J) J Prod.snd φ)

omit [IsManifold I ∞ X] [IsManifold J ∞ Y] in
/-- An external product only sees the values of the first factor at the first coordinate. -/
theorem externalWedge_congr {θ θ' : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ} {z : X × Y} (h : θ z.1 = θ' z.1) :
    externalWedge θ φ z = externalWedge θ' φ z := by
  show wedgeAt (E := E × F) (pullback (I.prod J) I Prod.fst θ z) _ =
    wedgeAt (E := E × F) (pullback (I.prod J) I Prod.fst θ' z) _
  simp only [pullback, h]

omit [IsManifold I ∞ X] [IsManifold J ∞ Y] in
/-- An external product only sees the values of the second factor at the second coordinate. -/
theorem externalWedge_congr_right {θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    {φ φ' : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ} {z : X × Y} (h : φ z.2 = φ' z.2) :
    externalWedge θ φ z = externalWedge θ φ' z :=
  wedgeForms_apply_congr rfl (by simp only [pullback, h])

omit [IsManifold I ∞ X] [IsManifold J ∞ Y] in
/-- An external product vanishes with its first factor. -/
theorem externalWedge_zero_left (φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ) :
    externalWedge (0 : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ) φ = 0 := by
  rw [externalWedge, pullback_zero]
  exact wedgeForms_zero_left _

omit [IsManifold I ∞ X] [IsManifold J ∞ Y] in
/-- An external product is additive in the second factor. -/
theorem externalWedge_add_right (θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ)
    (φ φ' : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ) :
    externalWedge θ (φ + φ') = externalWedge θ φ + externalWedge θ φ' := by
  rw [externalWedge, pullback_add]
  exact funext fun z => WedgeAlgebra.wedgeAt_add_right _ _ _

omit [IsManifold I ∞ X] [IsManifold J ∞ Y] in
/-- An external product is homogeneous in the second factor. -/
theorem externalWedge_smul_right (t : ℝ) (θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ)
    (φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ) :
    externalWedge θ (t • φ) = t • externalWedge θ φ := by
  rw [externalWedge, pullback_smul]
  exact funext fun z => WedgeAlgebra.wedgeAt_smul_right _ _ _

omit [IsManifold I ∞ X] [IsManifold J ∞ Y] in
/-- An external product is additive in the first factor. -/
theorem externalWedge_add_left (θ θ' : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ)
    (φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ) :
    externalWedge (θ + θ') φ = externalWedge θ φ + externalWedge θ' φ := by
  rw [externalWedge, pullback_add]
  exact funext fun z => WedgeAlgebra.wedgeAt_add_left _ _ _

omit [IsManifold I ∞ X] [IsManifold J ∞ Y] in
/-- An external product is homogeneous in the first factor. -/
theorem externalWedge_smul_left (t : ℝ) (θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ)
    (φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ) :
    externalWedge (t • θ) φ = t • externalWedge θ φ := by
  rw [externalWedge, pullback_smul]
  exact funext fun z => WedgeAlgebra.wedgeAt_smul_left _ _ _

omit [IsManifold I ∞ X] [IsManifold J ∞ Y] in
/-- The wedge product of two external products is, up to the sign of the exchange of the middle
factors, the external product of the wedge products. -/
theorem wedgeForms_externalWedge (α : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (ψ : (y : Y) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ)
    (θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ)
    (φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ) :
    wedgeForms (externalWedge α ψ) (externalWedge θ φ) = (-1 : ℝ) ^ (q * i) •
      castForm (Nat.add_add_add_comm p i q j)
        (externalWedge (wedgeForms α θ) (wedgeForms ψ φ)) := by
  set A := pullback (I.prod J) I (Prod.fst : X × Y → X) α
  set B := pullback (I.prod J) J (Prod.snd : X × Y → Y) ψ
  set C := pullback (I.prod J) I (Prod.fst : X × Y → X) θ
  set D := pullback (I.prod J) J (Prod.snd : X × Y → Y) φ
  have hrev : wedgeForms (wedgeForms A B) (wedgeForms C D) =
      castForm (by omega) (wedgeForms (wedgeForms (wedgeForms A B) C) D) := by
    rw [wedgeForms_assoc (wedgeForms A B) C D, castForm_castForm]
    funext z
    exact ContinuousAlternatingMap.ext fun v => by rw [castForm_apply]; rfl
  have hmid : wedgeForms (wedgeForms A B) C = (-1 : ℝ) ^ (q * i) •
      castForm (Nat.add_right_comm p i q) (wedgeForms (wedgeForms A C) B) := by
    rw [wedgeForms_assoc A B C, wedgeForms_comm B C, wedgeForms_smul_right,
      wedgeForms_castForm_right, castForm_smul, castForm_castForm, wedgeForms_assoc A C B,
      castForm_castForm]
  show wedgeForms (wedgeForms A B) (wedgeForms C D) = _
  rw [hrev, hmid, wedgeForms_smul_left, wedgeForms_castForm_left,
    wedgeForms_assoc (wedgeForms A C) B D, castForm_castForm, castForm_smul, castForm_castForm,
    externalWedge, WedgeAlgebra.pullback_wedgeForms, WedgeAlgebra.pullback_wedgeForms]

/-- An external product of smooth forms is smooth. -/
theorem isSmoothForm_externalWedge {θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ} (hθ : IsSmoothForm I θ)
    (hφ : IsSmoothForm J φ) : IsSmoothForm (I.prod J) (externalWedge θ φ) :=
  WedgeAlgebra.isSmoothForm_wedgeForms (hθ.pullback contMDiff_fst) (hφ.pullback contMDiff_snd)

/-- The derivative of an external product. -/
theorem extDeriv_externalWedge {θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ} (hθ : IsSmoothForm I θ)
    (hφ : IsSmoothForm J φ) :
    Manifold.extDeriv (I.prod J) (externalWedge θ φ) =
      castForm (Nat.add_right_comm i 1 j) (externalWedge (Manifold.extDeriv I θ) φ) +
        (-1 : ℝ) ^ i • externalWedge θ (Manifold.extDeriv J φ) := by
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (WedgeAlgebra.extDeriv_wedgeForms_apply (hθ.pullback contMDiff_fst)
    (hφ.pullback contMDiff_snd) z v).trans ?_
  rw [extDeriv_pullback hθ contMDiff_fst, extDeriv_pullback hφ contMDiff_snd]
  show _ = castForm _ _ z v + _
  rw [castForm_apply]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X] [CompactSpace X]

omit [FiniteDimensional ℝ F] in
/-- An external product of a form closed on an open set and a closed form is closed over the
set. -/
theorem externalWedge_mem_cocyclesOn {U : Set X} (hU : IsOpen U)
    {θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : θ ∈ cocyclesOn (unrestricted (I := I) (M := X)) U i)
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : φ ∈ cocyclesOn (unrestricted (I := J) (M := Y)) univ j) :
    externalWedge θ φ ∈ cocyclesOn (I := I.prod J) unrestricted (U ×ˢ univ) (i + j) := by
  have hφs : IsSmoothForm J φ :=
    isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1
  have hloc : ∀ z ∈ U ×ˢ (univ : Set Y), ∃ θ', IsSmoothForm I θ' ∧ ∃ W, IsOpen W ∧ z.1 ∈ W ∧
      W ⊆ U ∧ ∀ x ∈ W, θ' x = θ x := fun z hz => by
    obtain ⟨θ', hθ', W, hW, hzW, hWU, heq⟩ :=
      exists_global_eqOn hU isCompact_singleton (singleton_subset_iff.2 hz.1) hθ.1
    exact ⟨θ', isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ' x (mem_univ x)).1, W, hW,
      singleton_subset_iff.1 hzW, hWU, heq⟩
  refine ⟨mem_smoothFormsOn_of_eventuallyEq fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨θ', hθ', W, hW, hzW, -, heq⟩ := hloc z hz
    exact ⟨externalWedge θ' φ, (isSmoothForm_externalWedge hθ' hφs).contDiffWithinAt z, trivial,
      eventually_of_mem ((hW.prod isOpen_univ).mem_nhds ⟨hzW, trivial⟩)
        fun w hw => (externalWedge_congr (heq w.1 hw.1)).symm⟩
  · obtain ⟨θ', hθ', W, hW, hzW, hWU, heq⟩ := hloc z hz
    rw [extDeriv_congr_of_eqOn (hW.prod isOpen_univ)
      (η' := externalWedge θ' φ) (fun w hw => (externalWedge_congr (heq w.1 hw.1)).symm)
      ⟨hzW, trivial⟩, extDeriv_externalWedge hθ' hφs]
    have h1 : Manifold.extDeriv I θ' z.1 = 0 := by
      rw [extDeriv_congr_of_eqOn hW heq hzW]
      exact hθ.2 _ (hWU hzW)
    have h2 : Manifold.extDeriv J φ = 0 := funext fun y => hφ.2 y (mem_univ y)
    refine ContinuousAlternatingMap.ext fun v => ?_
    show castForm _ _ z v + (-1 : ℝ) ^ i • _ = 0
    rw [castForm_apply, externalWedge_congr
      (θ' := (0 : (x : X) → TangentSpace I x [⋀^Fin (i + 1)]→L[ℝ] ℝ)) h1,
      externalWedge_zero_left, h2,
      show externalWedge θ' (0 : (y : Y) → TangentSpace J y [⋀^Fin (j + 1)]→L[ℝ] ℝ) = 0 by
        rw [← zero_smul ℝ (0 : (y : Y) → TangentSpace J y [⋀^Fin (j + 1)]→L[ℝ] ℝ),
          externalWedge_smul_right, zero_smul]]
    simp

variable [T2Space Y] [CompactSpace Y]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space X] [CompactSpace X] [T2Space Y] in
/-- An external product of a form with compact support and a smooth form has compact support. -/
theorem externalWedge_mem_compactFormsIn {U : Set X}
    {θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : θ ∈ compactFormsIn (unrestricted (I := I) (M := X)) U i)
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ} (hφ : IsSmoothForm J φ) :
    externalWedge θ φ ∈ compactFormsIn (I := I.prod J) unrestricted (U ×ˢ univ) (i + j) := by
  obtain ⟨hθs, K, hK, hKU, h0⟩ := hθ
  refine ⟨IsSmoothForm.mem_smoothFormsOn_unrestricted (isSmoothForm_externalWedge
    (isSmoothForm_of_forall_contDiffWithinAt fun x => (hθs x (mem_univ x)).1) hφ) _,
    K ×ˢ univ, hK.prod isCompact_univ, prod_mono hKU subset_rfl, fun z hz => ?_⟩
  rw [externalWedge_congr (θ' := (0 : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ))
    (h0 z.1 fun h => hz ⟨h, trivial⟩), externalWedge_zero_left]
  rfl

omit [FiniteDimensional ℝ F] [T2Space Y] in
/-- An external product of closed forms, the first with compact support, is closed with compact
support. -/
theorem externalWedge_mem_compactCocyclesIn {U : Set X}
    {θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    (hθ : θ ∈ compactCocyclesIn (unrestricted (I := I) (M := X)) U i)
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ}
    (hφ : φ ∈ cocyclesOn (unrestricted (I := J) (M := Y)) univ j) :
    externalWedge θ φ ∈ compactCocyclesIn (I := I.prod J) unrestricted (U ×ˢ univ) (i + j) :=
  ⟨externalWedge_mem_compactFormsIn hθ.1
      (isSmoothForm_of_forall_contDiffWithinAt fun y => (hφ.1 y (mem_univ y)).1),
    by simpa using externalWedge_mem_cocyclesOn isOpen_univ hθ.2 hφ⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  (oX : Orientation I X) (oY : Orientation J Y)

/-- **The pairing of two external products** is the product of the pairings of the factors, up to
the sign of the exchange of the middle factors. -/
theorem pairing_externalWedge (hX : p + i = finrank ℝ E) (hY : q + j = finrank ℝ F)
    {α : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {ψ : (y : Y) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ}
    {θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ}
    (hα : ContinuousInCharts I (wedgeForms α θ)) (hψ : ContinuousInCharts J (wedgeForms ψ φ)) :
    pairing (oX.prod oY) (externalWedge α ψ) (externalWedge θ φ) =
      (-1 : ℝ) ^ (q * i) * (pairing oX α θ * pairing oY ψ φ) := by
  have hfr : finrank ℝ (E × F) = finrank ℝ E + finrank ℝ F := finrank_prod
  rw [pairing, wedgeForms_externalWedge, integral_smul_form _ _ _ (by omega), integral_castForm]
  congr 1
  exact WedgeAlgebra.integral_wedgeForms_fst_snd oX oY hX hY hα hψ

/-- External products whose degrees on a factor add up to more than its dimension pair to zero. -/
theorem pairing_externalWedge_eq_zero
    (hdim : p + q + (i + j) = finrank ℝ E + finrank ℝ F) (hne : p + i ≠ finrank ℝ E)
    {α : (x : X) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {ψ : (y : Y) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ}
    {θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ} :
    pairing (oX.prod oY) (externalWedge α ψ) (externalWedge θ φ) = 0 := by
  have hz : wedgeForms (externalWedge α ψ) (externalWedge θ φ) =
      (0 : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin (p + q + (i + j))]→L[ℝ] ℝ) := by
    have h0 : externalWedge (wedgeForms α θ) (wedgeForms ψ φ) = 0 := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [show wedgeForms ψ φ = (0 : ℝ) • wedgeForms ψ φ from funext fun y =>
          (eq_zero_of_finrank_lt (by omega) _).trans (eq_zero_of_finrank_lt (by omega) _).symm,
          externalWedge_smul_right, zero_smul]
      · rw [show wedgeForms α θ = (0 : ℝ) • wedgeForms α θ from funext fun x =>
          (eq_zero_of_finrank_lt (by omega) _).trans (eq_zero_of_finrank_lt (by omega) _).symm,
          externalWedge_smul_left, zero_smul]
    rw [wedgeForms_externalWedge, h0, ← castForm_smul, smul_zero]
    funext z
    exact ContinuousAlternatingMap.ext fun v => by rw [castForm_apply]; rfl
  have hfr : finrank ℝ (E × F) = finrank ℝ E + finrank ℝ F := finrank_prod
  rw [pairing, hz, ← zero_smul ℝ
    (0 : (z : X × Y) → TangentSpace (I.prod J) z [⋀^Fin (p + q + (i + j))]→L[ℝ] ℝ),
    integral_smul_form _ _ _ (by omega), zero_mul]

/-- The pairing of a form pulled back from the second factor with an external product whose first
factor has top degree. -/
theorem pairing_pullback_snd (hi : i = finrank ℝ E) (hY : q + j = finrank ℝ F)
    {ψ : (y : Y) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ}
    {θ : (x : X) → TangentSpace I x [⋀^Fin i]→L[ℝ] ℝ}
    {φ : (y : Y) → TangentSpace J y [⋀^Fin j]→L[ℝ] ℝ}
    (hθ : IsSmoothForm I θ) (hψ : ContinuousInCharts J (wedgeForms ψ φ)) :
    pairing (oX.prod oY) (pullback (I.prod J) J (Prod.snd : X × Y → Y) ψ) (externalWedge θ φ) =
      (-1 : ℝ) ^ (q * i) * (integral I oX θ * pairing oY ψ φ) := by
  set one : (x : X) → TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ := fun x =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) 1
  have hone : IsSmoothForm I one :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => by
      rw [show formInChartB I x one = fun _ =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 from
          funext fun z => ContinuousAlternatingMap.ext fun v => rfl]
      exact contDiffWithinAt_const
  have h1 : pullback (I.prod J) J (Prod.snd : X × Y → Y) ψ =
      castForm (Nat.zero_add q) (externalWedge one ψ) := by
    funext z
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [castForm_apply]
    refine Eq.trans ?_ (wedgeAt_degree_zero (E := E × F) _ _ _).symm
    show _ = (1 : ℝ) * pullback (I.prod J) J (Prod.snd : X × Y → Y) ψ z _
    rw [one_mul]
    rfl
  rw [h1, pairing, wedgeForms_castForm_left, integral_castForm]
  show pairing (oX.prod oY) (externalWedge one ψ) (externalWedge θ φ) = _
  rw [pairing_externalWedge oX oY ((Nat.zero_add i).trans hi) hY
    (WedgeAlgebra.isSmoothForm_wedgeForms hone hθ).continuousInCharts hψ,
    pairing_degree_zero (o := oX) ((Nat.zero_add i).trans hi) (t := 1) fun x => Or.inl rfl,
    one_mul]

end Manifold.LocalCohomology
