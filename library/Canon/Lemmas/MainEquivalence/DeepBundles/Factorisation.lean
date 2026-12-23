import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration
import Canon.Lemmas.SatakeTheory.Parabolic.Attractor

/-!
# Factorisation of points of a unipotent group on two charts

Let the functions on a unipotent group have a positive grading with generators of the degrees
`α i`, and let `B` be an algebra with a grading, such as the functions on a torsor under a torus.
The points with values in `B` that preserve the degrees are the families of elements `b i` of degree
`α i`.  If each of these elements is uniquely a difference of elements of two graded subalgebras up
to an element of a complement `E i`, then every point is uniquely a product `l * s * r⁻¹`, where `l`
and `r` have values in the subalgebras and the coordinates of `s` lie in the complements.

## Main definitions

* `PositiveGradedBialgebra.gradedPoints`: the points that preserve the degrees.

## Main results

* `PositiveGradedBialgebra.bijective_of_triangular`: triangular maps are bijective.
* `PositiveGradedBialgebra.Generators.existsUnique_factorisation`
-/

noncomputable section

open HopfAlgebra
open scoped TensorProduct

universe u v w u'

namespace PositiveGradedBialgebra

/-- **Triangular maps are bijective**: a component of the value depends only on the components of
lower level and bijectively on the one with the same index. -/
theorem bijective_of_triangular {I : Type*} [Finite I] [DecidableEq I] (ℓ : I → ℕ)
    {A B : I → Type*} [∀ i, Nonempty (A i)] (f : (∀ i, A i) → ∀ i, B i)
    (h₁ : ∀ i x y, (∀ j, ℓ j < ℓ i → x j = y j) → x i = y i → f x i = f y i)
    (h₂ : ∀ i x, Function.Bijective fun a ↦ f (Function.update x i a) i) :
    Function.Bijective f := by
  have key : ∀ x y i, (∀ j, ℓ j < ℓ i → x j = y j) → f y i = f (Function.update x i (y i)) i :=
    fun x y i h ↦ h₁ i _ _ (fun j hj ↦ by
      rw [Function.update_of_ne (by rintro rfl; exact hj.false), h j hj]) (by simp)
  refine ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩
  · have h : ∀ n i, ℓ i = n → x i = y i := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rintro i rfl
        refine (h₂ i x).1 ?_
        change f (Function.update x i (x i)) i = f (Function.update x i (y i)) i
        rw [← key x x i fun _ _ ↦ rfl, ← key x y i fun j hj ↦ ih _ hj j rfl, hxy]
    exact funext fun i ↦ h _ i rfl
  · have h : ∀ n, ∃ x, ∀ i, ℓ i < n → f x i = b i := fun n ↦ by
      induction n with
      | zero => exact ⟨fun i ↦ Classical.arbitrary _, by simp⟩
      | succ n ih =>
        obtain ⟨x, hx⟩ := ih
        choose a ha using fun i ↦ (h₂ i x).2 (b i)
        refine ⟨fun i ↦ if ℓ i = n then a i else x i, fun i hi ↦ ?_⟩
        have hx' : ∀ j, ℓ j < ℓ i → x j = if ℓ j = n then a j else x j := fun j hj ↦ by
          rw [if_neg (by omega)]
        rw [key x _ i hx']
        by_cases hn : ℓ i = n
        · simp only [if_pos hn, ha i]
        · simp only [if_neg hn, Function.update_eq_self, hx i (by omega)]
    obtain ⟨n, hn⟩ := (Set.finite_range ℓ).bddAbove
    obtain ⟨x, hx⟩ := h (n + 1)
    exact ⟨x, funext fun i ↦ hx i (Nat.lt_succ_of_le (hn ⟨i, rfl⟩))⟩

variable {k : Type*} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H}
  {B : Type u'} [CommRing B] [Algebra k B]

/-- The antipode of a positively graded Hopf algebra keeps the degree. -/
theorem IsPositiveGrading.antipode_mem [GradedAlgebra 𝒜] (hA : IsPositiveGrading deg 𝒜) {x : X}
    {a : H} (ha : a ∈ 𝒜 x) : antipode k a ∈ 𝒜 x := by
  induction hn : (deg x).toNat using Nat.strong_induction_on generalizing x a with
  | _ n ih =>
    by_cases hx : x = 0
    · subst hx
      obtain ⟨c, rfl⟩ := Submodule.mem_one.mp (hA.zero_le ha)
      rwa [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one, ← Algebra.algebraMap_eq_smul_one]
    let φ : H ⊗[k] H →ₗ[k] H := LinearMap.mul' k H ∘ₗ (antipode k).lTensor H
    have hφ : φ (Coalgebra.comul a) = 0 :=
      (mul_antipode_lTensor_comul_apply a).trans (by rw [hA.counit_eq_zero hx ha, map_zero])
    have key : ∀ s ∈ reducedTensorSpan 𝒜 x, φ s ∈ 𝒜 x := fun s hs ↦ by
      induction hs using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨y, z, rfl, hy, hz, a, ha, b, hb, rfl⟩ := hs
        by_cases ha0 : a = 0
        · simp [ha0]
        by_cases hb0 : b = 0
        · simp [hb0]
        have := hA.deg_pos hy ha ha0
        have := hA.deg_pos hz hb hb0
        rw [map_add] at hn
        exact SetLike.mul_mem_graded ha (ih _ (by omega) hb rfl)
      | zero => rw [map_zero]; exact zero_mem _
      | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
      | smul c s _ hs => rw [map_smul]; exact Submodule.smul_mem _ c hs
    have h := key _ (hA.comul_sub_mem hx ha)
    rw [map_sub, hφ, zero_sub, neg_mem_iff, map_add] at h
    have h' := sub_mem h ha
    simpa [φ] using h'

variable (𝒰 : X → Submodule k B) [SetLike.GradedMonoid 𝒰]

variable (𝒜) in
/-- The points with values in a graded algebra that preserve the degrees. -/
def gradedPoints [GradedAlgebra 𝒜] (hA : IsPositiveGrading deg 𝒜) : Subgroup (Points k H B) where
  carrier := {g | ∀ x, ∀ a ∈ 𝒜 x, pointHom g a ∈ 𝒰 x}
  one_mem' x a ha := by
    rw [pointHom_one]
    by_cases hx : x = 0
    · subst hx
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (SetLike.one_mem_graded 𝒰)
    · rw [hA.counit_eq_zero hx ha, map_zero]
      exact zero_mem _
  mul_mem' {g g'} hg hg' x a ha := by
    rw [pointHom_mul]
    have h := hA.comul_mem x a ha
    generalize Coalgebra.comul (R := k) a = t at h
    induction h using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨y, z, rfl, b, hb, c, hc, rfl⟩ := ht
      rw [Algebra.TensorProduct.lift_tmul]
      exact SetLike.mul_mem_graded (hg y b hb) (hg' z c hc)
    | zero => rw [map_zero]; exact zero_mem _
    | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
    | smul c s _ hs => rw [map_smul]; exact Submodule.smul_mem _ c hs
  inv_mem' {g} hg x a ha := by
    rw [SatakeTheory.Parabolic.pointHom_inv]
    exact hg x _ (hA.antipode_mem ha)

namespace Generators

variable {I : Type*} (G : Generators (k := k) 𝒜 I)

/-- A point preserves the degrees if its coordinates have the right ones. -/
theorem mem_gradedPoints_iff [GradedAlgebra 𝒜] (hA : IsPositiveGrading deg 𝒜)
    {g : Points k H B} :
    g ∈ gradedPoints 𝒜 𝒰 hA ↔ ∀ i, G.coord g i ∈ 𝒰 (G.degree i) := by
  refine ⟨fun h i ↦ h _ _ (G.elem_mem i), fun h x a ha ↦ ?_⟩
  exact G.induction hA (fun x ↦ (𝒰 x).comap (pointHom g).toLinearMap)
    (by simpa using SetLike.one_mem_graded 𝒰) h (fun y z a ha b hb ↦ by
      simpa using SetLike.mul_mem_graded (A := 𝒰) ha hb) x ha

variable [GradedAlgebra 𝒜]

omit [GradedAlgebra 𝒜] [DecidableEq X] in
/-- The generators have positive degrees. -/
theorem zero_lt_deg_degree (hA : IsPositiveGrading deg 𝒜) (i : I) : 0 < deg (G.degree i) := by
  obtain ⟨φ, -, -, h, -⟩ := G.exists_form i
  exact hA.deg_pos (G.degree_ne_zero i) (G.elem_mem i) fun h0 ↦ by simp [h0] at h

/-- Changes of the factors change a coordinate of the product by the sum, if the coordinates of
lower level stay the same. -/
theorem coord_mul_sub (hA : IsPositiveGrading deg 𝒜) {i : I} {g g' h h' : Points k H B}
    (hg : G.Agree (deg := deg) (deg (G.degree i)) g g')
    (hh : G.Agree (deg := deg) (deg (G.degree i)) h h') :
    G.coord (g * h) i - G.coord (g' * h') i =
      (G.coord g i - G.coord g' i) + (G.coord h i - G.coord h' i) := by
  linear_combination G.exists_coord_mul hA i hg hh

/-- Inverses of points that agree below a level agree there. -/
theorem agree_inv (hA : IsPositiveGrading deg 𝒜) {n : ℤ} {g g' : Points k H B}
    (hg : G.Agree (deg := deg) n g g') : G.Agree (deg := deg) n g⁻¹ g'⁻¹ := by
  have h₁ := G.agree_mul hA (G.agree_mul hA (g := g⁻¹) (g' := g⁻¹) (fun _ _ ↦ rfl) hg.symm)
    (h := g'⁻¹) (h' := g'⁻¹) fun _ _ ↦ rfl
  simpa using h₁

/-- Changes of a point change a coordinate of the inverse by the negative, if the coordinates of
lower level stay the same. -/
theorem coord_inv_sub (hA : IsPositiveGrading deg 𝒜) {i : I} {g g' : Points k H B}
    (hg : G.Agree (deg := deg) (deg (G.degree i)) g g') :
    G.coord g⁻¹ i - G.coord g'⁻¹ i = -(G.coord g i - G.coord g' i) := by
  have h := G.coord_mul_sub hA hg (G.agree_inv hA hg)
  rw [mul_inv_cancel, mul_inv_cancel, sub_self] at h
  linear_combination -h

/-- **Factorisation of points**: if every element of the degree of a generator is uniquely a
difference of elements of two graded subalgebras up to an element of the complement `Y i`, then
every point that preserves the degrees is uniquely `l * s * r⁻¹` with `l` and `r` with values in the
subalgebras and the coordinates of `s` in the complements. -/
theorem existsUnique_factorisation [CharZero k] [Finite I] (hA : IsPositiveGrading deg 𝒜)
    (ℬ 𝒱 : X → Submodule k B) [SetLike.GradedMonoid ℬ] [SetLike.GradedMonoid 𝒱]
    {Y : I → Type*} [∀ i, AddCommGroup (Y i)] (ε : ∀ i, Y i →+ B)
    (h₀ : ∀ i, ∀ b ∈ 𝒰 (G.degree i), b ∈ ℬ (G.degree i))
    (h₁ : ∀ i, ∀ b ∈ 𝒱 (G.degree i), b ∈ ℬ (G.degree i)) (hε : ∀ i y, ε i y ∈ ℬ (G.degree i))
    (h : ∀ i, ∀ b ∈ ℬ (G.degree i),
      ∃! p : 𝒰 (G.degree i) × Y i × 𝒱 (G.degree i), (p.1 + ε i p.2.1 - p.2.2 : B) = b)
    {g : Points k H B} (hg : g ∈ gradedPoints 𝒜 ℬ hA) :
    ∃! p : gradedPoints 𝒜 𝒰 hA × (∀ i, Y i) × gradedPoints 𝒜 𝒱 hA,
      (p.1 : Points k H B) * (G.pointsEquiv hA).symm (fun i ↦ ε i (p.2.1 i)) *
        (p.2.2 : Points k H B)⁻¹ = g := by
  classical
  let A (i : I) : Type _ := 𝒰 (G.degree i) × Y i × 𝒱 (G.degree i)
  let val (i : I) (a : A i) : B := a.1 + ε i a.2.1 - a.2.2
  let L (x : ∀ i, A i) : Points k H B := (G.pointsEquiv hA).symm fun i ↦ (x i).1
  let M (x : ∀ i, A i) : Points k H B := (G.pointsEquiv hA).symm fun i ↦ ε i (x i).2.1
  let R (x : ∀ i, A i) : Points k H B := (G.pointsEquiv hA).symm fun i ↦ (x i).2.2
  have hL (x i) : G.coord (L x) i = (x i).1 := congrFun (G.coord_pointsEquiv_symm hA _) i
  have hM (x i) : G.coord (M x) i = ε i (x i).2.1 := congrFun (G.coord_pointsEquiv_symm hA _) i
  have hR (x i) : G.coord (R x) i = (x i).2.2 := congrFun (G.coord_pointsEquiv_symm hA _) i
  have hval (i) (a : A i) : val i a ∈ ℬ (G.degree i) :=
    sub_mem (add_mem (h₀ i _ a.1.2) (hε i _)) (h₁ i _ a.2.2.2)
  have hmem (x) : L x * M x * (R x)⁻¹ ∈ gradedPoints 𝒜 ℬ hA :=
    mul_mem (mul_mem ((G.mem_gradedPoints_iff ℬ hA).2 fun i ↦ by rw [hL]; exact h₀ i _ (x i).1.2)
      ((G.mem_gradedPoints_iff ℬ hA).2 fun i ↦ by rw [hM]; exact hε i _))
      (inv_mem ((G.mem_gradedPoints_iff ℬ hA).2 fun i ↦ by rw [hR]; exact h₁ i _ (x i).2.2.2))
  let f (x : ∀ i, A i) (i : I) : ℬ (G.degree i) :=
    ⟨G.coord (L x * M x * (R x)⁻¹) i, hmem x _ _ (G.elem_mem i)⟩
  have key (i x y) (hxy : ∀ j, (deg (G.degree j)).toNat < (deg (G.degree i)).toNat → x j = y j) :
      (f x i : B) - f y i = val i (x i) - val i (y i) := by
    have hlt (j) (hj : deg (G.degree j) < deg (G.degree i)) : x j = y j := hxy j (by
      have := G.zero_lt_deg_degree hA j
      omega)
    have eL : G.Agree (deg := deg) (deg (G.degree i)) (L x) (L y) := fun j hj ↦ by
      rw [hL, hL, hlt j hj]
    have eM : G.Agree (deg := deg) (deg (G.degree i)) (M x) (M y) := fun j hj ↦ by
      rw [hM, hM, hlt j hj]
    have eR : G.Agree (deg := deg) (deg (G.degree i)) (R x) (R y) := fun j hj ↦ by
      rw [hR, hR, hlt j hj]
    refine (G.coord_mul_sub hA (G.agree_mul hA eL eM) (G.agree_inv hA eR)).trans ?_
    rw [G.coord_mul_sub hA eL eM, G.coord_inv_sub hA eR, hL, hL, hM, hM, hR, hR]
    simp only [val]
    ring
  have hf : Function.Bijective f := by
    refine bijective_of_triangular (fun i ↦ (deg (G.degree i)).toNat) f (fun i x y hxy hi ↦ ?_)
      fun i x ↦ ?_
    · have := key i x y hxy
      rw [hi, sub_self, sub_eq_zero] at this
      exact Subtype.ext this
    · have hu (a : A i) : (f (Function.update x i a) i : B) = f x i + (val i a - val i (x i)) := by
        have := key i (Function.update x i a) x fun j hj ↦ by
          rw [Function.update_of_ne (by rintro rfl; exact hj.false)]
        rw [Function.update_self] at this
        linear_combination this
      refine ⟨fun a a' haa ↦ ?_, fun b ↦ ?_⟩
      · have e := congrArg Subtype.val haa
        dsimp only at e
        rw [hu, hu, add_right_inj, sub_left_inj] at e
        exact (h i _ (hval i a')).unique e rfl
      · obtain ⟨a, ha, -⟩ := h i (b - f x i + val i (x i))
          (add_mem (sub_mem b.2 (f x i).2) (hval i _))
        refine ⟨a, Subtype.ext ((hu a).trans ?_)⟩
        linear_combination ha
  obtain ⟨x, hx⟩ := hf.2 fun i ↦ ⟨G.coord g i, hg _ _ (G.elem_mem i)⟩
  have hLM (p : gradedPoints 𝒜 𝒰 hA × (∀ i, Y i) × gradedPoints 𝒜 𝒱 hA) :
      ∃ x : ∀ i, A i, L x = p.1 ∧ (fun i ↦ (x i).2.1) = p.2.1 ∧ R x = p.2.2 := by
    refine ⟨fun i ↦ (⟨G.coord p.1.1 i, p.1.2 _ _ (G.elem_mem i)⟩, p.2.1 i,
      ⟨G.coord p.2.2.1 i, p.2.2.2 _ _ (G.elem_mem i)⟩), ?_, rfl, ?_⟩
    · exact (G.pointsEquiv hA).symm_apply_apply _
    · exact (G.pointsEquiv hA).symm_apply_apply _
  refine ⟨⟨⟨L x, ?_⟩, fun i ↦ (x i).2.1, ⟨R x, ?_⟩⟩, ?_, ?_⟩
  · exact (G.mem_gradedPoints_iff 𝒰 hA).2 fun i ↦ by rw [hL]; exact (x i).1.2
  · exact (G.mem_gradedPoints_iff 𝒱 hA).2 fun i ↦ by rw [hR]; exact (x i).2.2.2
  · exact G.ext_coord hA fun i ↦ congrArg Subtype.val (congrFun hx i)
  · intro p hp
    obtain ⟨y, hy₀, hy₁, hy₂⟩ := hLM p
    have hyx : y = x := hf.1 (by
      rw [hx]
      funext i
      refine Subtype.ext (congrArg (G.coord · i) (Eq.trans ?_ hp))
      rw [← hy₀, ← hy₁, ← hy₂])
    subst hyx
    exact Prod.ext (Subtype.ext hy₀.symm) (Prod.ext hy₁.symm (Subtype.ext hy₂.symm))

end Generators

end PositiveGradedBialgebra
