/-
The ring structure of Dolbeault cohomology.
-/
import Canon.Lemmas.Manifold.Dolbeault.Naturality

/-!
# The product on Dolbeault cohomology

* `Manifold.DolbeaultCohomology.exists_cup`: the wedge product is bilinear on classes.
* `Manifold.DolbeaultCohomology.IsWedgeProduct.symm`, `….assoc`: graded commutativity and
  associativity.
* `Manifold.DolbeaultCohomology.isWedgeProduct_one`: the class of `1` is the unit.
* `Manifold.DolbeaultCohomology.subsingleton_of_finrank_lt`: vanishing above the dimension.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] {p q r s t u : ℕ}

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- The value of a form with the degree written differently. -/
theorem castDegree_apply (h : q = r) (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ)
    (x : X) (v : Fin r → E) :
    castDegree h η x v = η x (v ∘ ⇑(finCongr h)) := by
  subst h
  rfl

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- Forms of one degree written in two ways are equal when their values are. -/
theorem castDegree_eq_iff (h : q = r) {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin r]→L[ℝ] ℂ} :
    castDegree h η = θ ↔ ∀ x (v : Fin r → E), η x (v ∘ ⇑(finCongr h)) = θ x v := by
  refine ⟨fun e x v => by rw [← e, castDegree_apply], fun e => ?_⟩
  funext x
  ext v
  exact (castDegree_apply h η x v).trans (e x v)

/-- The wedge product of forms of types `(0, p)` and `(0, q)` is one of type `(0, p + q)`. -/
theorem wedgeForms_mem_antilinearForms {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} (hη : η ∈ antilinearForms E X p)
    (hθ : θ ∈ antilinearForms E X q) : wedgeForms η θ ∈ antilinearForms E X (p + q) :=
  ⟨hη.1.wedgeForms hθ.1, fun x => (hη.2 x).wedgeAt (hθ.2 x)⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- The wedge product of forms is additive in the first factor. -/
theorem wedgeForms_add_left (η η' : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ)
    (θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    wedgeForms (η + η') θ = wedgeForms η θ + wedgeForms η' θ :=
  funext fun _ => wedgeAt_add_left (E := E) _ _ _

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- The wedge product of forms is additive in the second factor. -/
theorem wedgeForms_add_right (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ)
    (θ θ' : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    wedgeForms η (θ + θ') = wedgeForms η θ + wedgeForms η θ' :=
  funext fun _ => wedgeAt_add_right (E := E) _ _ _

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- The wedge product of forms commutes with multiples of the first factor. -/
theorem wedgeForms_smul_left (c : ℂ) (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ)
    (θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    wedgeForms (c • η) θ = c • wedgeForms η θ :=
  funext fun _ => wedgeAt_smul_left (E := E) _ _ _

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- The wedge product of forms commutes with multiples of the second factor. -/
theorem wedgeForms_smul_right (c : ℂ) (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ)
    (θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    wedgeForms η (c • θ) = c • wedgeForms η θ :=
  funext fun _ => wedgeAt_smul_right (E := E) _ _ _

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- The wedge product with the zero form on the left vanishes. -/
theorem wedgeForms_zero_left (θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    wedgeForms (0 : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ) θ = 0 := by
  simpa using wedgeForms_smul_left (0 : ℂ) (0 : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ) θ

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- The wedge product with the zero form on the right vanishes. -/
theorem wedgeForms_zero_right (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ) :
    wedgeForms η (0 : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) = 0 := by
  simpa using
    wedgeForms_smul_right (0 : ℂ) η (0 : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ)

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- The wedge product of forms is graded commutative. -/
theorem wedgeForms_comm (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ)
    (θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    castDegree (Nat.add_comm q p) (wedgeForms θ η) = (-1 : ℂ) ^ (p * q) • wedgeForms η θ := by
  rw [castDegree_eq_iff]
  intro x v
  change wedgeAt (E := E) (θ x) (η x) _ = (-1 : ℂ) ^ (p * q) • wedgeAt (E := E) (η x) (θ x) v
  rw [wedgeAt_comm (E := E) (η x) (θ x) v, smul_eq_mul, ← mul_assoc, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul]
  rfl

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- The wedge product of forms is associative. -/
theorem wedgeForms_assoc (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ)
    (θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ)
    (κ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin r]→L[ℝ] ℂ) :
    castDegree (Nat.add_assoc p q r).symm (wedgeForms η (wedgeForms θ κ)) =
      wedgeForms (wedgeForms η θ) κ := by
  rw [castDegree_eq_iff]
  intro x v
  exact (wedgeAt_assoc (E := E) (η x) (θ x) (κ x) v).symm

/-- A product of closed forms of types `(0, p)` and `(0, q)` is closed. -/
theorem dolbeault_wedgeForms_eq_zero {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} (hη : η ∈ antilinearForms E X p)
    (hθ : θ ∈ antilinearForms E X q) (dη : dolbeault η = 0) (dθ : dolbeault θ = 0) :
    dolbeault (wedgeForms η θ) = 0 := by
  funext x
  ext v
  refine (dolbeault_wedgeForms_apply hη.1 hθ.1 hη.2 hθ.2 x v).trans ?_
  rw [dη, dθ, wedgeForms_zero_left, wedgeForms_zero_right]
  exact (congrArg ((0 : ℂ) + ·) (mul_zero _)).trans (add_zero _)

/-- An exact form times a closed form is exact. -/
theorem castDegree_dolbeault_wedgeForms {ζ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} (hζ : ζ ∈ antilinearForms E X p)
    (hθ : θ ∈ antilinearForms E X q) (dθ : dolbeault θ = 0) :
    castDegree (Nat.add_right_comm p 1 q) (wedgeForms (dolbeault ζ) θ) =
      dolbeault (wedgeForms ζ θ) := by
  rw [castDegree_eq_iff]
  intro x v
  refine Eq.trans ?_ (dolbeault_wedgeForms_apply hζ.1 hθ.1 hζ.2 hθ.2 x v).symm
  rw [dθ, wedgeForms_zero_right]
  exact ((congrArg (_ + ·) (mul_zero _)).trans (add_zero _)).symm

open Equiv in
omit [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] in
/-- The constant `1` is a left unit for the wedge product. -/
theorem wedgeAt_one_left (b : E [⋀^Fin q]→L[ℝ] ℂ) (w : Fin q → E) :
    wedgeAt (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℂ)) b
      (w ∘ ⇑(finCongr (Nat.zero_add q))) = b w := by
  have hq : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.factorial_ne_zero
  rw [wedgeAt_apply, ← (finCongr (Nat.zero_add q)).permCongr.symm.sum_comp]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, ContinuousAlternatingMap.constOfIsEmpty_apply]
  refine (congrArg ((q.factorial : ℂ)⁻¹ * ·) ((Finset.sum_congr rfl fun π _ => ?_).trans
    (sum_sign_mul_map_comp b w))).trans (inv_mul_cancel_left₀ hq _)
  simp only [Equiv.permCongr_symm, Equiv.Perm.sign_permCongr]
  congr 2
  funext i
  simp

namespace DolbeaultCohomology

/-- Every class is the class of a form. -/
theorem exists_isClassOf (a : DolbeaultCohomology E X q) : ∃ η, IsClassOf η a := by
  obtain ⟨⟨⟨η, h⟩, h'⟩, rfl⟩ := Submodule.mkQ_surjective _ a
  exact ⟨η, h, LinearMap.mem_ker.1 h', rfl⟩

/-- A smooth closed form of type `(0, q)` has a class. -/
theorem exists_class {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : η ∈ antilinearForms E X q) (h' : dolbeault η = 0) :
    ∃ a : DolbeaultCohomology E X q, IsClassOf η a :=
  ⟨_, h, h', rfl⟩

/-- A form with a class is smooth of type `(0, q)`. -/
theorem IsClassOf.mem {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    {a : DolbeaultCohomology E X q} (h : IsClassOf η a) : η ∈ antilinearForms E X q :=
  h.choose

/-- A form with a class is closed. -/
theorem IsClassOf.closed {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    {a : DolbeaultCohomology E X q} (h : IsClassOf η a) : dolbeault η = 0 :=
  h.choose_spec.choose

/-- A form has at most one class. -/
theorem IsClassOf.unique {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    {a b : DolbeaultCohomology E X q} (h : IsClassOf η a) (h' : IsClassOf η b) : a = b := by
  obtain ⟨_, _, rfl⟩ := h
  obtain ⟨_, _, rfl⟩ := h'
  rfl

/-- The class of a sum. -/
theorem IsClassOf.add {η θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    {a b : DolbeaultCohomology E X q} (h : IsClassOf η a) (h' : IsClassOf θ b) :
    IsClassOf (η + θ) (a + b) := by
  obtain ⟨hm, hc, rfl⟩ := h
  obtain ⟨hm', hc', rfl⟩ := h'
  refine ⟨add_mem hm hm', ?_, map_add DolbeaultCohomology.mk
    (⟨⟨η, hm⟩, LinearMap.mem_ker.2 hc⟩ : LinearMap.ker (dolbeaultLinear E X q))
    ⟨⟨θ, hm'⟩, LinearMap.mem_ker.2 hc'⟩⟩
  have := map_add (dolbeaultLinear E X q) ⟨η, hm⟩ ⟨θ, hm'⟩
  rwa [hc, hc', add_zero] at this

/-- The class of a multiple. -/
theorem IsClassOf.smul {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    {a : DolbeaultCohomology E X q} (c : ℂ) (h : IsClassOf η a) : IsClassOf (c • η) (c • a) := by
  obtain ⟨hm, hc, rfl⟩ := h
  refine ⟨Submodule.smul_mem _ c hm, ?_, map_smul DolbeaultCohomology.mk c
    (⟨⟨η, hm⟩, LinearMap.mem_ker.2 hc⟩ : LinearMap.ker (dolbeaultLinear E X q))⟩
  have := map_smul (dolbeaultLinear E X q) c ⟨η, hm⟩
  rwa [hc, smul_zero] at this

/-- Two forms have one class exactly when they differ by an exact form. -/
theorem IsClassOf.eq_iff {η θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    {a b : DolbeaultCohomology E X q} (h : IsClassOf η a) (h' : IsClassOf θ b) :
    a = b ↔ η - θ ∈ dolbeaultExactForms E X q := by
  obtain ⟨_, _, rfl⟩ := h
  obtain ⟨_, _, rfl⟩ := h'
  exact Submodule.Quotient.eq _

/-- The class of a form with the degree written differently. -/
theorem IsClassOf.castDegree_eq {η θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : q = r) {a b : DolbeaultCohomology E X r} (ha : IsClassOf (castDegree h η) a)
    (hb : IsClassOf (castDegree h θ) b) (he : η - θ ∈ dolbeaultExactForms E X q) : a = b := by
  subst h
  exact (ha.eq_iff hb).2 he

/-- A product of forms with classes has a class. -/
theorem exists_class_wedgeForms {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} {a : DolbeaultCohomology E X p}
    {b : DolbeaultCohomology E X q} (ha : IsClassOf η a) (hb : IsClassOf θ b) (h : p + q = r) :
    ∃ c : DolbeaultCohomology E X r, IsClassOf (castDegree h (wedgeForms η θ)) c := by
  subst h
  exact exists_class (wedgeForms_mem_antilinearForms ha.mem hb.mem)
    (dolbeault_wedgeForms_eq_zero ha.mem hb.mem ha.closed hb.closed)

/-- The class of a product depends only on the class of the first factor. -/
theorem wedgeForms_class_congr_left
    {η η' : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} {a : DolbeaultCohomology E X p}
    {b : DolbeaultCohomology E X q} (hη : IsClassOf η a) (hη' : IsClassOf η' a)
    (hθ : IsClassOf θ b) (h : p + q = r) {c c' : DolbeaultCohomology E X r}
    (hc : IsClassOf (castDegree h (wedgeForms η θ)) c)
    (hc' : IsClassOf (castDegree h (wedgeForms η' θ)) c') : c = c' := by
  refine hc.castDegree_eq h hc' ?_
  have he := (hη.eq_iff hη').1 rfl
  obtain _ | p := p
  · rw [show η = η' from sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 he), sub_self]
    exact zero_mem _
  obtain ⟨⟨ζ, hζ⟩, hζe⟩ := he
  have e : η = η' + dolbeault ζ := by
    change dolbeault ζ = η - η' at hζe
    rw [hζe]; abel
  rw [e, wedgeForms_add_left, add_sub_cancel_left]
  have key := castDegree_dolbeault_wedgeForms hζ hθ.mem hθ.closed
  have hex : ∀ {n : ℕ} (hn : n = p + q + 1)
      (κ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin n]→L[ℝ] ℂ),
      castDegree hn κ = dolbeault (wedgeForms ζ θ) → κ ∈ dolbeaultExactForms E X n := by
    intro n hn κ hk
    subst hn
    exact ⟨⟨_, wedgeForms_mem_antilinearForms hζ hθ.mem⟩, hk.symm⟩
  exact hex _ _ key

/-- The class of a product depends only on the classes of the factors. -/
theorem wedgeForms_class_congr {η η' : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {θ θ' : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} {a : DolbeaultCohomology E X p}
    {b : DolbeaultCohomology E X q} (hη : IsClassOf η a) (hη' : IsClassOf η' a)
    (hθ : IsClassOf θ b) (hθ' : IsClassOf θ' b) (h : p + q = r)
    {c c' : DolbeaultCohomology E X r}
    (hc : IsClassOf (castDegree h (wedgeForms η θ)) c)
    (hc' : IsClassOf (castDegree h (wedgeForms η' θ')) c') : c = c' := by
  subst h
  obtain ⟨d, hd⟩ := exists_class_wedgeForms hη' hθ rfl
  have hsym : ∀ {θ₀ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
      {e : DolbeaultCohomology E X (p + q)}, IsClassOf (wedgeForms η' θ₀) e →
      IsClassOf (castDegree (Nat.add_comm q p) (wedgeForms θ₀ η')) ((-1 : ℂ) ^ (p * q) • e) :=
    fun {θ₀ e} he => by rw [wedgeForms_comm]; exact he.smul _
  have h2 := wedgeForms_class_congr_left hθ hθ' hη' (Nat.add_comm q p) (hsym hd) (hsym hc')
  exact (wedgeForms_class_congr_left hη hη' hθ rfl hc hd).trans
    (smul_right_injective _ (pow_ne_zero _ (neg_ne_zero.2 (one_ne_zero (α := ℂ)))) h2)

/-- The class of one product of representatives is the product. -/
theorem isWedgeProduct_of_isClassOf {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin p]→L[ℝ] ℂ}
    {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} {a : DolbeaultCohomology E X p}
    {b : DolbeaultCohomology E X q} (ha : IsClassOf η a) (hb : IsClassOf θ b) (h : p + q = r)
    {c : DolbeaultCohomology E X r} (hc : IsClassOf (castDegree h (wedgeForms η θ)) c) :
    IsWedgeProduct a b c :=
  ⟨h, fun η' θ' ha' hb' => by
    obtain ⟨c', hc'⟩ := exists_class_wedgeForms ha' hb' h
    rwa [wedgeForms_class_congr ha ha' hb hb' h hc hc']⟩

/-- Two classes have a product. -/
theorem exists_isWedgeProduct (a : DolbeaultCohomology E X p) (b : DolbeaultCohomology E X q)
    (h : p + q = r) : ∃ c : DolbeaultCohomology E X r, IsWedgeProduct a b c := by
  obtain ⟨η, hη⟩ := exists_isClassOf a
  obtain ⟨θ, hθ⟩ := exists_isClassOf b
  obtain ⟨c, hc⟩ := exists_class_wedgeForms hη hθ h
  exact ⟨c, isWedgeProduct_of_isClassOf hη hθ h hc⟩

/-- Two classes have at most one product. -/
theorem IsWedgeProduct.unique {a : DolbeaultCohomology E X p} {b : DolbeaultCohomology E X q}
    {c c' : DolbeaultCohomology E X r} (hc : IsWedgeProduct a b c) (hc' : IsWedgeProduct a b c') :
    c = c' := by
  obtain ⟨η, hη⟩ := exists_isClassOf a
  obtain ⟨θ, hθ⟩ := exists_isClassOf b
  exact (hc.choose_spec η θ hη hθ).unique (hc'.choose_spec η θ hη hθ)

/-- The product is bilinear. -/
theorem exists_cup (h : p + q = r) :
    ∃ cup : DolbeaultCohomology E X p →ₗ[ℂ] DolbeaultCohomology E X q →ₗ[ℂ]
        DolbeaultCohomology E X r, ∀ a b, IsWedgeProduct a b (cup a b) := by
  choose f hf using fun a b => exists_isWedgeProduct (E := E) (X := X) a b h
  have cast_add : ∀ η η' : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (p + q)]→L[ℝ] ℂ,
      castDegree h (η + η') = castDegree h η + castDegree h η' := by subst h; exact fun _ _ => rfl
  have cast_smul : ∀ (c : ℂ) (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (p + q)]→L[ℝ] ℂ),
      castDegree h (c • η) = c • castDegree h η := by subst h; exact fun _ _ => rfl
  refine ⟨LinearMap.mk₂ ℂ f (fun a a' b => ?_) (fun c a b => ?_) (fun a b b' => ?_)
    (fun c a b => ?_), hf⟩
  all_goals obtain ⟨θ, hθ⟩ := exists_isClassOf b
  all_goals obtain ⟨η, hη⟩ := exists_isClassOf a
  · obtain ⟨η', hη'⟩ := exists_isClassOf a'
    refine (hf _ b).unique (isWedgeProduct_of_isClassOf (hη.add hη') hθ h ?_)
    rw [wedgeForms_add_left, cast_add]
    exact ((hf a b).choose_spec η θ hη hθ).add ((hf a' b).choose_spec η' θ hη' hθ)
  · refine (hf _ b).unique (isWedgeProduct_of_isClassOf (hη.smul c) hθ h ?_)
    rw [wedgeForms_smul_left, cast_smul]
    exact ((hf a b).choose_spec η θ hη hθ).smul c
  · obtain ⟨θ', hθ'⟩ := exists_isClassOf b'
    refine (hf a _).unique (isWedgeProduct_of_isClassOf hη (hθ.add hθ') h ?_)
    rw [wedgeForms_add_right, cast_add]
    exact ((hf a b).choose_spec η θ hη hθ).add ((hf a b').choose_spec η θ' hη hθ')
  · refine (hf a _).unique (isWedgeProduct_of_isClassOf hη (hθ.smul c) h ?_)
    rw [wedgeForms_smul_right, cast_smul]
    exact ((hf a b).choose_spec η θ hη hθ).smul c

/-- The product is graded commutative. -/
theorem IsWedgeProduct.symm {a : DolbeaultCohomology E X p} {b : DolbeaultCohomology E X q}
    {c : DolbeaultCohomology E X r} (hc : IsWedgeProduct a b c) :
    IsWedgeProduct b a ((-1 : ℂ) ^ (p * q) • c) := by
  obtain ⟨h, hc⟩ := hc
  subst h
  refine ⟨Nat.add_comm q p, fun θ η hθ hη => ?_⟩
  rw [wedgeForms_comm]
  exact (hc η θ hη hθ).smul _

/-- The class of the constant `1` is a left unit. -/
theorem isWedgeProduct_one {e : DolbeaultCohomology E X 0}
    (he : IsClassOf (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1) e)
    (a : DolbeaultCohomology E X q) : IsWedgeProduct e a a := by
  obtain ⟨η, hη⟩ := exists_isClassOf a
  refine isWedgeProduct_of_isClassOf he hη (Nat.zero_add q) ?_
  convert hη
  rw [castDegree_eq_iff]
  intro x v
  exact wedgeAt_one_left (E := E) (η x) v

/-- The product is associative. -/
theorem IsWedgeProduct.assoc {a : DolbeaultCohomology E X p} {b : DolbeaultCohomology E X q}
    {c : DolbeaultCohomology E X r} {ab : DolbeaultCohomology E X s}
    {bc : DolbeaultCohomology E X t} {d : DolbeaultCohomology E X u} (hab : IsWedgeProduct a b ab)
    (hbc : IsWedgeProduct b c bc) (hd : IsWedgeProduct ab c d) : IsWedgeProduct a bc d := by
  obtain ⟨h₁, hab⟩ := hab
  obtain ⟨h₂, hbc⟩ := hbc
  obtain ⟨h₃, hd⟩ := hd
  subst h₁ h₂ h₃
  obtain ⟨η, hη⟩ := exists_isClassOf a
  obtain ⟨θ, hθ⟩ := exists_isClassOf b
  obtain ⟨κ, hκ⟩ := exists_isClassOf c
  refine isWedgeProduct_of_isClassOf hη (hbc θ κ hθ hκ) (Nat.add_assoc p q r).symm ?_
  exact (wedgeForms_assoc η θ κ).symm ▸ hd _ κ (hab η θ hη hθ) hκ

/-- Dolbeault cohomology vanishes above the complex dimension. -/
theorem subsingleton_of_finrank_lt [FiniteDimensional ℂ E] (h : Module.finrank ℂ E < q) :
    Subsingleton (DolbeaultCohomology E X q) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨η, hη⟩ := exists_isClassOf a
  obtain ⟨θ, hθ⟩ := exists_isClassOf b
  have e : η = θ := funext fun x =>
    ((hη.mem.2 x).eq_zero_of_finrank_lt h).trans ((hθ.mem.2 x).eq_zero_of_finrank_lt h).symm
  exact hη.unique (e ▸ hθ)

end DolbeaultCohomology

end Manifold

end
