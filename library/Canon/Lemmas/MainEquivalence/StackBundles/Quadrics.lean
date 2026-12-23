import Canon.Lemmas.MainEquivalence.StackBundles.PolynomialElements
import Canon.MainEquivalence.StackBundle

/-!
# Quadrics of vector bundles

The quadric of a vector bundle on a prestack in groupoids with given functions consists of a vector,
a linear form and coefficients of the functions such that the value of the form and the combination
of the functions have sum one.  In terms of vectors and linear forms that are dual to each other it
is given by finitely many equations, whose solutions lift along square-zero extensions.  So it has
smooth elements.

## Main definitions and results

* `LanglandsStatement.StackBundle.quadric`: the quadric.
* `LanglandsStatement.StackBundle.exists_dualBasis`: dual families over all points under a point.
* `LanglandsStatement.StackBundle.hasSmoothElements_quadric`: quadrics have smooth elements.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack MvPolynomial
open scoped Matrix

noncomputable section

/-- Solutions of the equations of a quadric lift along square-zero extensions. -/
theorem exists_quadric_lift {S : Type*} [CommRing S] {n : ℕ} {ι : Type*} [Fintype ι]
    {e : Matrix (Fin n) (Fin n) S} (he : e * e = e) (x : ι → S) {J : Ideal S} (hJ : J ^ 2 = ⊥)
    {p q : Fin n → S} {y : ι → S} (hp : ∀ i, (e *ᵥ p) i - p i ∈ J)
    (hq : ∀ i, (q ᵥ* e) i - q i ∈ J) (h : p ⬝ᵥ q + x ⬝ᵥ y - 1 ∈ J) :
    ∃ (p' q' : Fin n → S) (y' : ι → S), (∀ i, p' i - p i ∈ J) ∧ (∀ i, q' i - q i ∈ J) ∧
      (∀ i, y' i - y i ∈ J) ∧ e *ᵥ p' = p' ∧ q' ᵥ* e = q' ∧ p' ⬝ᵥ q' + x ⬝ᵥ y' = 1 := by
  let u : S := (e *ᵥ p) ⬝ᵥ (q ᵥ* e) + x ⬝ᵥ y - 1
  have hu : u ∈ J := by
    have h' : (e *ᵥ p) ⬝ᵥ (q ᵥ* e) - p ⬝ᵥ q ∈ J := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      refine sum_mem fun i _ => ?_
      have := add_mem (J.mul_mem_right ((q ᵥ* e) i) (hp i)) (J.mul_mem_left (p i) (hq i))
      convert this using 1
      ring
    convert add_mem h' h using 1
    simp only [u]
    ring
  have hu' : u * u = 0 := by
    rw [← Ideal.mem_bot, ← hJ, sq]
    exact Ideal.mul_mem_mul hu hu
  have hm (z w : S) (hz : z - w ∈ J) : (1 - u) * z - w ∈ J := by
    convert sub_mem hz (J.mul_mem_right z hu) using 1
    ring
  refine ⟨e *ᵥ p, (1 - u) • (q ᵥ* e), (1 - u) • y, hp, fun i => hm _ _ (hq i),
    fun i => hm _ _ (by simp), ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, he]
  · rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, he]
  · have h₁ : (e *ᵥ p) ⬝ᵥ (q ᵥ* e) + x ⬝ᵥ y = 1 + u := by
      simp only [u]
      ring
    rw [dotProduct_smul, dotProduct_smul, ← smul_add, smul_eq_mul, h₁]
    linear_combination -hu'

namespace LanglandsStatement.StackBundle

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {r : ℕ} (V : StackBundle X r)

/-- **The quadric of a vector bundle with given functions**: the vectors, linear forms and
coefficients for which the value of the form on the vector and the combination of the functions have
sum one. -/
def quadric {ι : Type} [Fintype ι] (x : ∀ a : X.obj, ι → X.p.obj a)
    (hx : ∀ {a b : X.obj} (φ : a ⟶ b) (i : ι), (X.p.map φ).hom (x a i) = x b i) :
    X.obj ⥤ Type u where
  obj a := { p : V.module a × Module.Dual (X.p.obj a) (V.module a) × (ι → X.p.obj a) //
    p.2.1 p.1 + ∑ i, x a i * p.2.2 i = 1 }
  map φ := TypeCat.ofHom fun p => ⟨(V.map φ p.1.1, V.dualMap φ p.1.2.1,
    fun i => (X.p.map φ).hom (p.1.2.2 i)), by
      rw [V.dualMap_map]
      simpa [hx] using congrArg (X.p.map φ).hom p.2⟩
  map_id a := ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (Prod.ext (V.map_id a p.1.1) (Prod.ext (V.dualMap_id a p.1.2.1) (funext fun i => by
      simp)))
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (Prod.ext (V.map_comp φ ψ p.1.1) (Prod.ext (V.dualMap_comp φ ψ p.1.2.1)
      (funext fun i => by simp)))

/-- **A vector bundle has dual families** of vectors and linear forms over each point. -/
theorem exists_dualBasis (a : X.obj) : ∃ (n : ℕ) (u : Fin n → V.module a)
    (ξ : Fin n → Module.Dual (X.p.obj a) (V.module a)), ∀ {b : X.obj} (φ : a ⟶ b) (w : V.module b),
      ∑ j, V.dualMap φ (ξ j) w • V.map φ (u j) = w := by
  obtain ⟨n, f, g, -, -, h⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective (X.p.obj a) (V.module a)
  refine ⟨n, fun j => f (Pi.single j 1), fun j => (LinearMap.proj j).comp g, fun {b} φ w => ?_⟩
  let l : V.module b →ₗ[X.p.obj b] V.module b :=
    ∑ j, (V.dualMap φ ((LinearMap.proj j).comp g)).smulRight (V.map φ (f (Pi.single j 1)))
  have hl : l = LinearMap.id := V.linearMap_ext φ fun x => by
    have hx : ∑ j, g x j • f (Pi.single j 1) = x := by
      refine Eq.trans ?_ ((congrArg f (pi_eq_sum_univ' (g x))).symm.trans (DFunLike.congr_fun h x))
      simp only [map_sum, map_smul]
    refine Eq.trans ?_ (congrArg (V.map φ) hx)
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smulRight_apply, V.dualMap_map, map_smulₛₗ]
    rfl
  simpa [l] using DFunLike.congr_fun hl w

/-- The equations of a quadric in terms of an idempotent matrix. -/
def quadricEquations {R : Type*} [CommRing R] {n : ℕ} {ι : Type} [Fintype ι]
    (e : Matrix (Fin n) (Fin n) R) (x : ι → R) :
    Fin n ⊕ Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Fin n ⊕ ι) R :=
  Sum.elim (fun i => ∑ j, C (e i j) * .X (.inl j) - .X (.inl i)) (Sum.elim
    (fun j => ∑ i, .X (.inr (.inl i)) * C (e i j) - .X (.inr (.inl j)))
    fun _ => ∑ i, .X (.inl i) * .X (.inr (.inl i)) + ∑ i, C (x i) * .X (.inr (.inr i)) - 1)

/-- The values of the equations of a quadric. -/
theorem eval₂_quadricEquations {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} {ι : Type}
    [Fintype ι] (e : Matrix (Fin n) (Fin n) R) (x : ι → R) (f : R →+* S)
    (s : Fin n ⊕ Fin n ⊕ ι → S) (t : Fin n ⊕ Fin n ⊕ Unit) :
    (quadricEquations e x t).eval₂ f s =
      Sum.elim (e.map f *ᵥ (s ∘ .inl) - s ∘ .inl)
        (Sum.elim ((s ∘ .inr ∘ .inl) ᵥ* e.map f - s ∘ .inr ∘ .inl) fun _ =>
          (s ∘ .inl) ⬝ᵥ (s ∘ .inr ∘ .inl) + (f ∘ x) ⬝ᵥ (s ∘ .inr ∘ .inr) - 1) t := by
  rcases t with i | j | _ <;>
    simp [quadricEquations, eval₂_sum, Matrix.mulVec, Matrix.vecMul, dotProduct]

/-- **Quadrics of a vector bundle have smooth elements.** -/
theorem hasSmoothElements_quadric {ι : Type} [Fintype ι] (x : ∀ a : X.obj, ι → X.p.obj a)
    (hx : ∀ {a b : X.obj} (φ : a ⟶ b) (i : ι), (X.p.map φ).hom (x a i) = x b i) :
    HasSmoothElements (V.quadric x hx) := by
  refine hasSmoothElements_of_zeros fun a => ?_
  obtain ⟨n, u, ξ, hu⟩ := V.exists_dualBasis a
  let e : Matrix (Fin n) (Fin n) (X.p.obj a) := Matrix.of fun i j => ξ i (u j)
  refine ⟨_, _, inferInstance, inferInstance, quadricEquations e (x a), fun φ p => Sum.elim
    (fun i => V.dualMap φ (ξ i) p.1.1) (Sum.elim (fun j => p.1.2.1 (V.map φ (u j))) p.1.2.2),
    fun φ ψ p t => ?_, fun {b} φ => ⟨fun p p' h => ?_, fun s => ?_⟩, fun J hJ s hs => ?_⟩
  · rcases t with i | j | i
    · exact (congrArg (· (V.map ψ p.1.1)) (V.dualMap_comp φ ψ (ξ i))).trans (V.dualMap_map ψ _ _)
    · exact (congrArg (V.dualMap ψ p.1.2.1) (V.map_comp φ ψ (u j))).trans (V.dualMap_map ψ _ _)
    · rfl
  · have h' (t) := congrFun h t
    refine Subtype.ext (Prod.ext ?_ (Prod.ext (LinearMap.ext fun w => ?_)
      (funext fun i => h' (.inr (.inr i)))))
    · rw [← hu φ p.1.1, ← hu φ p'.1.1]
      exact Finset.sum_congr rfl fun i _ => congrArg (· • _) (h' (.inl i))
    · rw [← hu φ w, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul]
      exact congrArg _ (h' (.inr (.inl j)))
  · have hξ (i j) : V.dualMap φ (ξ i) (V.map φ (u j)) = (X.p.map φ).hom (e i j) :=
      V.dualMap_map φ _ _
    have hv (ζ : Module.Dual (X.p.obj b) (V.module b)) (w : V.module b) :
        ∑ i, V.dualMap φ (ξ i) w * ζ (V.map φ (u i)) = ζ w := by
      conv_rhs => rw [← hu φ w, map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_smul ζ _ _).symm
    constructor
    · rintro ⟨p, rfl⟩ t
      rw [eval₂_quadricEquations]
      rcases t with i | j | _
      · refine sub_eq_zero.2 (Eq.trans ?_ (hv (V.dualMap φ (ξ i)) p.1.1))
        change ∑ j, (X.p.map φ).hom (e i j) * V.dualMap φ (ξ j) p.1.1 = _
        exact Finset.sum_congr rfl fun j _ => by rw [hξ, mul_comm]
      · refine sub_eq_zero.2 (Eq.trans ?_ (hv p.1.2.1 (V.map φ (u j))))
        change ∑ i, p.1.2.1 (V.map φ (u i)) * (X.p.map φ).hom (e i j) = _
        exact Finset.sum_congr rfl fun i _ => by rw [hξ, mul_comm]
      · refine sub_eq_zero.2 (Eq.trans (congrArg₂ _ (hv p.1.2.1 p.1.1) ?_) p.2)
        exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (hx φ i)
    · intro hs
      have h₁ (i) : ∑ j, (X.p.map φ).hom (e i j) * s (.inl j) = s (.inl i) :=
        sub_eq_zero.1 ((eval₂_quadricEquations _ _ _ _ (.inl i)).symm.trans (hs _))
      have h₂ (j) : ∑ i, s (.inr (.inl i)) * (X.p.map φ).hom (e i j) = s (.inr (.inl j)) :=
        sub_eq_zero.1 ((eval₂_quadricEquations _ _ _ _ (.inr (.inl j))).symm.trans (hs _))
      have h₃ : ∑ i, s (.inl i) * s (.inr (.inl i)) +
          ∑ i, (X.p.map φ).hom (x a i) * s (.inr (.inr i)) = 1 :=
        sub_eq_zero.1 ((eval₂_quadricEquations _ _ _ _ (.inr (.inr ()))).symm.trans (hs _))
      let w : V.module b := ∑ j, s (.inl j) • V.map φ (u j)
      let ζ : Module.Dual (X.p.obj b) (V.module b) := ∑ i, s (.inr (.inl i)) • V.dualMap φ (ξ i)
      have hw (i) : V.dualMap φ (ξ i) w = s (.inl i) := by
        rw [map_sum, ← h₁ i]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hξ, smul_eq_mul, mul_comm]
      have hζ (j) : ζ (V.map φ (u j)) = s (.inr (.inl j)) := by
        rw [LinearMap.sum_apply, ← h₂ j]
        exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, hξ, smul_eq_mul]
      refine ⟨⟨(w, ζ, fun i => s (.inr (.inr i))), ?_⟩, funext fun t => ?_⟩
      · rw [← h₃, ← hv ζ w]
        simp only [hw, hζ, hx]
      · rcases t with i | j | i
        exacts [hw i, hζ j, rfl]
  · have he : e * e = e := Matrix.ext fun i j => by
      have h := congrArg (ξ i) (hu (𝟙 a) (u j))
      simp only [V.dualMap_id, V.map_id, map_sum, map_smul] at h
      refine Eq.trans ?_ h
      change ∑ l, ξ i (u l) * ξ l (u j) = ∑ l, ξ l (u j) * ξ i (u l)
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hs' (t) :=
      (congrArg (· ∈ J) (eval₂_quadricEquations e (x a) (algebraMap _ _) s t)).mp (hs t)
    obtain ⟨p, q, y, hp, hq, hy, h₁, h₂, h₃⟩ := exists_quadric_lift
      (e := e.map (algebraMap (X.p.obj a) _)) (by rw [← Matrix.map_mul, he]) (algebraMap _ _ ∘ x a)
      hJ (fun i => hs' (.inl i)) (fun j => hs' (.inr (.inl j))) (hs' (.inr (.inr ())))
    refine ⟨Sum.elim p (Sum.elim q y), fun t => ?_, fun t => ?_⟩
    · rcases t with i | j | i
      exacts [hp i, hq j, hy i]
    · refine (eval₂_quadricEquations e (x a) (algebraMap _ _) _ t).trans ?_
      rcases t with i | j | _
      exacts [sub_eq_zero.2 (congrFun h₁ i), sub_eq_zero.2 (congrFun h₂ j), sub_eq_zero.2 h₃]

end LanglandsStatement.StackBundle

end
