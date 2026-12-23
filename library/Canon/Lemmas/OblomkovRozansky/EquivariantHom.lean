import Canon.Lemmas.MatrixFactorization.Acyclic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
# Exactness of complexes of equivariant maps

The equivariant maps out of a free equivariant factorisation with underlying representation `W`
into a module factorisation `N` are linear maps `W → N` fixed by an idempotent, the projection on
the invariant part of given parity, and the differential sends `h` to `D h` plus a term that does
not lower the degree. Where the lowest component of `D` is exact on fixed elements, from some
degree on, a cycle supported there is a boundary (`exists_fixed_preimage`). Over a field maps
lift through exact maps, so exactness of the lowest component of `D` itself suffices
(`exists_homotopy_fixed`).

In the degrees where the cohomology of the lowest component is not zero it is enough that no
equivariant map to it exists, for instance because of the weights of the scaling torus.
-/

namespace OblomkovRozansky

open MatrixFactorization.Perturbation

section Abelian

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- A fixed cycle without components below `k` is the boundary of a fixed element without
components below `k - t`, if in degrees from `k` on every fixed element killed by the lowest
component of `g` is in the image of that of `f`. -/
theorem exists_fixed_preimage (GA : FiniteGrading A) (GB : FiniteGrading B) (GC : FiniteGrading C)
    (f : A →+ B) (g : B →+ C) (hgf : ∀ x, g (f x) = 0) {p : A →+ A} {q : B →+ B}
    (hfp : ∀ x, f (p x) = q (f x)) (hqπ : ∀ i x, q (GB.π i x) = GB.π i (q x)) {s t k : ℤ}
    (hf : ∀ i j, j < i + t → ∀ x, GB.π j (f (GA.π i x)) = 0)
    (hg : ∀ i j, j < i + s → ∀ x, GC.π j (g (GB.π i x)) = 0)
    (hex : ∀ i, k ≤ i → ∀ x, q x = x → GB.π i x = x → GC.π (i + s) (g x) = 0 →
      ∃ y, p y = y ∧ GA.π (i - t) y = y ∧ GB.π i (f y) = x)
    {x : B} (hqx : q x = x) (hgx : g x = 0) (hlow : ∀ i < k, GB.π i x = 0) :
    ∃ y, p y = y ∧ (∀ i < k - t, GA.π i y = 0) ∧ f y = x := by
  induction hm : (GB.hi - k).toNat generalizing k x with
  | zero =>
    refine ⟨0, map_zero _, fun i _ => map_zero _, ?_⟩
    rw [map_zero, GB.eq_zero (x := x) fun i => ?_]
    rcases lt_or_ge i k with hi | hi
    · exact hlow i hi
    · exact GB.π_eq_zero (Or.inr (by omega)) x
  | succ m ih =>
    obtain ⟨y, hy, hyπ, hyx⟩ := hex k le_rfl (GB.π k x) (by rw [hqπ, hqx]) (GB.π_self k x)
      (by rw [← (GB.map_component GC g hg hlow).2, hgx, map_zero])
    obtain ⟨z, hz, hzπ, hzx⟩ := ih (k := k + 1) (fun i hi => hex i (by omega)) (x := x - f y)
      (by rw [map_sub, hqx, ← hfp, hy]) (by rw [map_sub, hgx, hgf, sub_zero])
      (fun i hi => by
        rw [map_sub]
        rcases (show i < k ∨ i = k by omega) with hi | rfl
        · rw [hlow i hi, ← hyπ, hf (k - t) i (by omega), sub_zero]
        · rw [hyx, sub_self])
      (by omega)
    refine ⟨y + z, by rw [map_add, hy, hz], fun i hi => ?_, by rw [map_add, hzx, add_sub_cancel]⟩
    rw [map_add, hzπ i (by omega), ← hyπ, GA.π_of_ne (by omega), add_zero]

end Abelian

section Hom

variable {K : Type*} [Field K] {W N : Type*} [AddCommGroup W] [Module K W] [AddCommGroup N]
  [Module K N]

/-- A grading of `N` by linear projections grades the linear maps to `N`. -/
def homGrading (G : FiniteGrading N) (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x) :
    FiniteGrading (W →ₗ[K] N) where
  lo := G.lo
  hi := G.hi
  π i :=
    { toFun := fun h => { toFun := G.π i, map_add' := (G.π i).map_add, map_smul' := hlin i } ∘ₗ h
      map_zero' := by ext; simp
      map_add' := fun h h' => by ext; simp }
  π_self i h := by ext x; exact G.π_self i _
  π_of_ne hij h := by ext x; exact G.π_of_ne hij _
  π_eq_zero hi h := by ext x; exact G.π_eq_zero hi _
  sum_π h := by ext x; simpa [LinearMap.sum_apply] using G.sum_π (h x)

@[simp]
theorem homGrading_apply (G : FiniteGrading N) (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x)
    (i : ℤ) (h : W →ₗ[K] N) (x : W) : (homGrading G hlin).π i h x = G.π i (h x) :=
  rfl

/-- A fixed cycle without components below `k` in the complex of maps to `N` is the boundary of a
fixed map without components below `k - t`, when the lowest component of the differential `D` of
`N` has negative degree `t` and is exact on the images of fixed maps in degrees from `k` on, and
the other part of the differential of the complex does not lower the degree. Exactness of `D`
itself is not needed: in a degree where its lowest component has cohomology it suffices that no
fixed map reaches that. -/
theorem exists_homotopy_fixed_of_le (G : FiniteGrading N)
    (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x) (D : Module.End K N) {t : ℤ} (ht : t < 0)
    (hD : ∀ i j, j < i + t → ∀ x, G.π j (D (G.π i x)) = 0)
    {δ₁ δ₀ Λ₁ Λ₀ p q : (W →ₗ[K] N) →+ (W →ₗ[K] N)} (hδ₁ : ∀ h, δ₁ h = D ∘ₗ h + Λ₁ h)
    (hδ₀ : ∀ h, δ₀ h = D ∘ₗ h + Λ₀ h) (hδδ : ∀ h, δ₀ (δ₁ h) = 0)
    (hΛ₁ : ∀ i j, j < i → ∀ h, (homGrading G hlin).π j (Λ₁ ((homGrading G hlin).π i h)) = 0)
    (hΛ₀ : ∀ i j, j < i → ∀ h, (homGrading G hlin).π j (Λ₀ ((homGrading G hlin).π i h)) = 0)
    (hδp : ∀ h, δ₁ (p h) = q (δ₁ h)) (hpp : ∀ h, p (p h) = p h)
    (hpπ : ∀ i h, p ((homGrading G hlin).π i h) = (homGrading G hlin).π i (p h))
    (hqπ : ∀ i h, q ((homGrading G hlin).π i h) = (homGrading G hlin).π i (q h))
    {k : ℤ} (hex : ∀ i, k ≤ i → ∀ x : W →ₗ[K] N, q x = x → (∀ w, G.π i (x w) = x w) →
      (∀ w, G.π (i + t) (D (x w)) = 0) → ∀ w, ∃ y, G.π i (D (G.π (i - t) y)) = x w)
    {h : W →ₗ[K] N} (hqh : q h = h) (hh : δ₀ h = 0) (hlow' : ∀ i < k, ∀ w, G.π i (h w) = 0) :
    ∃ y, p y = y ∧ (∀ i < k - t, ∀ w, G.π i (y w) = 0) ∧ δ₁ y = h := by
  set GH := homGrading (W := W) G hlin with hGH
  have hlow : ∀ (δ Λ : (W →ₗ[K] N) →+ (W →ₗ[K] N)), (∀ h, δ h = D ∘ₗ h + Λ h) →
      (∀ i j, j < i → ∀ h, GH.π j (Λ (GH.π i h)) = 0) →
      ∀ i j, j < i + t → ∀ h, GH.π j (δ (GH.π i h)) = 0 := fun δ Λ hδ hΛ i j hij h => by
    rw [hδ, map_add, hΛ i j (by omega), add_zero]
    ext x
    exact hD i j hij _
  refine (exists_fixed_preimage GH GH GH δ₁ δ₀ hδδ hδp hqπ (k := k) (hlow δ₁ Λ₁ hδ₁ hΛ₁)
    (hlow δ₀ Λ₀ hδ₀ hΛ₀) (fun i hi x hqx hx hx' => ?_) hqh hh
    fun i hi => LinearMap.ext (hlow' i hi)).imp fun y hy =>
      ⟨hy.1, fun i hi => LinearMap.congr_fun (hy.2.1 i hi), hy.2.2⟩
  have hxi : ∀ w, G.π i (x w) = x w := fun w => LinearMap.congr_fun hx w
  have hleadi : ∀ w, G.π (i + t) (D (x w)) = 0 := fun w => by
    have h1 := LinearMap.congr_fun hx' w
    have h2 : GH.π (i + t) (Λ₀ x) = 0 := by rw [← hx]; exact hΛ₀ i (i + t) (by omega) x
    rw [hδ₀, map_add, h2, add_zero] at h1
    exact h1
  let L : Module.End K N := { toFun := G.π i, map_add' := (G.π i).map_add, map_smul' := hlin i }
    ∘ₗ D ∘ₗ { toFun := G.π (i - t), map_add' := (G.π (i - t)).map_add, map_smul' := hlin (i - t) }
  have hle : LinearMap.range x ≤ LinearMap.range L := by
    rintro _ ⟨w, rfl⟩
    exact hex i hi x hqx hxi hleadi w
  obtain ⟨y, hy⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let k₀ : W →ₗ[K] N := y ∘ₗ Submodule.inclusion hle ∘ₗ x.rangeRestrict
  have hk₀ : ∀ w, G.π i (D (G.π (i - t) (k₀ w))) = x w := fun w =>
    congrArg Subtype.val (LinearMap.congr_fun hy ⟨x w, hle ⟨w, rfl⟩⟩)
  have hkey : GH.π i (δ₁ (GH.π (i - t) k₀)) = x := by
    rw [hδ₁, map_add, hΛ₁ (i - t) i (by omega), add_zero]
    exact LinearMap.ext hk₀
  refine ⟨p (GH.π (i - t) k₀), hpp _, by rw [← hpπ, GH.π_self], ?_⟩
  rw [hδp, ← hqπ, hkey, hqx]

/-- A fixed cycle in the complex of maps to `N` is the boundary of a fixed map, when the lowest
component of the differential `D` of `N` has negative degree and is exact, and the other part of
the differential of the complex does not lower the degree. -/
theorem exists_homotopy_fixed (G : FiniteGrading N)
    (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x) (D : Module.End K N) {t : ℤ} (ht : t < 0)
    (hD : ∀ i j, j < i + t → ∀ x, G.π j (D (G.π i x)) = 0)
    (hex : ∀ i x, G.π i x = x → G.π (i + t) (D x) = 0 →
      ∃ y, G.π i (D (G.π (i - t) y)) = x)
    {δ₁ δ₀ Λ₁ Λ₀ p q : (W →ₗ[K] N) →+ (W →ₗ[K] N)} (hδ₁ : ∀ h, δ₁ h = D ∘ₗ h + Λ₁ h)
    (hδ₀ : ∀ h, δ₀ h = D ∘ₗ h + Λ₀ h) (hδδ : ∀ h, δ₀ (δ₁ h) = 0)
    (hΛ₁ : ∀ i j, j < i → ∀ h, (homGrading G hlin).π j (Λ₁ ((homGrading G hlin).π i h)) = 0)
    (hΛ₀ : ∀ i j, j < i → ∀ h, (homGrading G hlin).π j (Λ₀ ((homGrading G hlin).π i h)) = 0)
    (hδp : ∀ h, δ₁ (p h) = q (δ₁ h)) (hpp : ∀ h, p (p h) = p h)
    (hpπ : ∀ i h, p ((homGrading G hlin).π i h) = (homGrading G hlin).π i (p h))
    (hqπ : ∀ i h, q ((homGrading G hlin).π i h) = (homGrading G hlin).π i (q h))
    {h : W →ₗ[K] N} (hqh : q h = h) (hh : δ₀ h = 0) : ∃ k, p k = k ∧ δ₁ k = h :=
  (exists_homotopy_fixed_of_le G hlin D ht hD hδ₁ hδ₀ hδδ hΛ₁ hΛ₀ hδp hpp hpπ hqπ (k := G.lo)
    (fun i _ _ _ hx hx' w => hex i _ (hx w) (hx' w)) hqh hh
    fun _ hi _ => G.π_eq_zero (Or.inl hi) _).imp fun _ hy => ⟨hy.1, hy.2.2⟩

end Hom

end OblomkovRozansky
