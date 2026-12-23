import Canon.Soergel.MellitHomology
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.Bridge
import Canon.Lemmas.Soergel.Contraction
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.MellitComplex
import Canon.Lemmas.Soergel.SymmetricBalanced

/-!
# Mellit's triply graded homology and the triply graded homology

On a complex of graded bimodules on which the symmetric polynomials act in the same way on both
sides, such as a complex of Soergel bimodules, the sum of the variables does so, and an element
that commutes with all the variables but one commutes with all of them.  Hence Mellit's triply
graded homology and the triply graded homology agree in Hochschild degree zero.  More precisely,
on such a complex:

* Mellit's homology is the triply graded homology with respect to all the variables but any
  one of them: the Koszul complex of all the variables but one is the complex of the Koszul
  cochains killed by the contraction with the sum of the basis vectors, whichever variable is
  left out;
* the triply graded homology is the sum of two copies of Mellit's homology, the second with
  the Hochschild degree raised by one and the internal degree lowered by two: its Poincaré
  series is that of Mellit's homology times `1 + A Q⁻²`.

The Rouquier complexes have the property.
-/

open TensorProduct

namespace Soergel

section Subquotient

variable {k : Type} [CommRing k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- The subquotient of a product of two modules by products of submodules is the product of the
subquotients. -/
theorem nonempty_linearEquiv_subquotient_prod (p q : Submodule k V) (p' q' : Submodule k W) :
    Nonempty ((↥(p.prod p') ⧸ (q.prod q').submoduleOf (p.prod p')) ≃ₗ[k]
      (↥p ⧸ q.submoduleOf p) × (↥p' ⧸ q'.submoduleOf p')) := by
  let f₁ : ↥(p.prod p') →ₗ[k] ↥p :=
    (LinearMap.fst k V W).restrict (p := p.prod p') (q := p) fun x hx => hx.1
  let f₂ : ↥(p.prod p') →ₗ[k] ↥p' :=
    (LinearMap.snd k V W).restrict (p := p.prod p') (q := p') fun x hx => hx.2
  let F : ↥(p.prod p') →ₗ[k] (↥p ⧸ q.submoduleOf p) × (↥p' ⧸ q'.submoduleOf p') :=
    LinearMap.prod ((Submodule.mkQ _).comp f₁) ((Submodule.mkQ _).comp f₂)
  have hker : LinearMap.ker F = (q.prod q').submoduleOf (p.prod p') := by
    ext x
    rw [LinearMap.mem_ker]
    change ((Submodule.mkQ _ (f₁ x), Submodule.mkQ _ (f₂ x)) :
      (↥p ⧸ q.submoduleOf p) × (↥p' ⧸ q'.submoduleOf p')) = 0 ↔ _
    rw [Prod.mk_eq_zero, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    rfl
  have hsurj : Function.Surjective F := by
    rintro ⟨x, y⟩
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨⟨(v, w), hv, hw⟩, rfl⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective F hsurj)⟩

end Subquotient

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n n' : ℕ}

/-- If the sum of the variables acts in the same way on both sides, then the elements commuting
with all the variables but the last one are the central elements. -/
theorem iInf_ker_castLE_eq_center (M : BimoduleComplex k n) (h : ∑ i, M.xl i = ∑ i, M.xr i)
    (a b : ℤ) :
    M.piece a b ⊓ ⨅ i : Fin (n - 1), LinearMap.ker
        (M.xl (Fin.castLE (Nat.sub_le n 1) i) - M.xr (Fin.castLE (Nat.sub_le n 1) i)) =
      M.center a b := by
  ext m
  simp only [center, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, sub_eq_zero]
  refine and_congr_right fun _ => ⟨fun hm i => ?_, fun hm i => hm _⟩
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hm' : ∀ i : Fin n, M.xl (Fin.castSucc i) m = M.xr (Fin.castSucc i) m := fun i => hm i
    have hs := LinearMap.congr_fun h m
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Finset.sum_congr rfl fun i _ => hm' i] at hs
    exact Fin.lastCases (add_left_cancel hs) (fun i => hm' i) i

/-- If the elements commuting with the variables `x_{f i}` are the central elements, then
restricting the variables along `f` does not change the triply graded homology in Hochschild
degree zero. -/
theorem nonempty_linearEquiv_HHH_restrictVariables_zero {m : ℕ} (M : BimoduleComplex k n)
    (f : Fin m → Fin n)
    (h : ∀ a b, M.piece a b ⊓ ⨅ i : Fin m, LinearMap.ker (M.xl (f i) - M.xr (f i)) =
      M.center a b) (a b : ℤ) :
    Nonempty (HHH (M.restrictVariables f) a 0 b ≃ₗ[k] HHH M a 0 b) := by
  have key : ∀ c c' : ℤ → ℤ → Submodule k M.carrier, c = c' →
      Nonempty ((↥(c a b ⊓ LinearMap.ker M.d) ⧸
          ((c a (b - 1)).map M.d).submoduleOf (c a b ⊓ LinearMap.ker M.d)) ≃ₗ[k]
        (↥(c' a b ⊓ LinearMap.ker M.d) ⧸
          ((c' a (b - 1)).map M.d).submoduleOf (c' a b ⊓ LinearMap.ker M.d))) := by
    rintro c _ rfl
    exact ⟨LinearEquiv.refl _ _⟩
  obtain ⟨e⟩ := key
    (fun a b => M.piece a b ⊓ ⨅ i : Fin m, LinearMap.ker (M.xl (f i) - M.xr (f i)))
    M.center (funext fun a => funext fun b => h a b)
  have e1 : HHH (M.restrictVariables f) a 0 b ≃ₗ[k]
      (↥((M.piece a b ⊓ ⨅ i : Fin m, LinearMap.ker (M.xl (f i) - M.xr (f i))) ⊓
          LinearMap.ker M.d) ⧸
        ((M.piece a (b - 1) ⊓ ⨅ i : Fin m, LinearMap.ker
          (M.xl (f i) - M.xr (f i))).map M.d).submoduleOf
          ((M.piece a b ⊓ ⨅ i : Fin m, LinearMap.ker (M.xl (f i) - M.xr (f i))) ⊓
            LinearMap.ker M.d)) :=
    HHH.zeroEquiv (M.restrictVariables f) a b
  exact ⟨e1.trans (e.trans (HHH.zeroEquiv M a b).symm)⟩

/-- If the symmetric polynomials act in the same way on both sides, then Mellit's triply graded
homology and the triply graded homology agree in Hochschild degree zero. -/
theorem nonempty_linearEquiv_mellitHHH_zero (M : BimoduleComplex k n)
    (hM : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f) (a b : ℤ) :
    Nonempty (mellitHHH M a 0 b ≃ₗ[k] HHH M a 0 b) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_HHH_restrictVariables_zero M _
    (fun a b => iInf_ker_castLE_eq_center M (M.sum_xl_eq_sum_xr hM) a b) a b
  exact ⟨(mellitHHHEquiv M hM a 0 b).trans e⟩

/-- A linear map between the spaces of Koszul cochains of two complexes that commutes with the
differentials of the complexes and induces, in every homological degree, a bijection between the
Hochschild cohomology groups of the first complex in degree `(a, j)` and of the second in degree
`(a', j')`, induces an isomorphism of the triply graded homologies in these degrees. -/
theorem nonempty_linearEquiv_HHH_of_cochainMap (M : BimoduleComplex k n)
    (N : BimoduleComplex k n')
    (T : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → N.carrier)) (a j a' j' : ℤ)
    (hT : ∀ φ, T (LinearMap.compLeft M.d (Finset (Fin n)) φ) =
      LinearMap.compLeft N.d (Finset (Fin n')) (T φ))
    (h1 : ∀ b, ∀ φ ∈ M.hochschildCocycle a j b, T φ ∈ N.hochschildCocycle a' j' b)
    (h2 : ∀ b, ∀ φ ∈ M.hochschildCocycle a j b,
      T φ ∈ N.hochschildCoboundary a' j' b ↔ φ ∈ M.hochschildCoboundary a j b)
    (h3 : ∀ b, ∀ ψ ∈ N.hochschildCocycle a' j' b, ∃ φ ∈ M.hochschildCocycle a j b,
      T φ - ψ ∈ N.hochschildCoboundary a' j' b) (b : ℤ) :
    Nonempty (HHH M a j b ≃ₗ[k] HHH N a' j' b) := by
  let E : ∀ b, M.hochschildCohomology a j b →ₗ[k] N.hochschildCohomology a' j' b := fun b =>
    Submodule.mapQ _ _ (T.restrict (h1 b)) (fun φ hφ => (h2 b φ.1 φ.2).mpr hφ)
  have hE : ∀ b (φ : M.hochschildCocycle a j b),
      E b (M.hochschildClass a j b φ) = N.hochschildClass a' j' b ⟨T φ.1, h1 b φ.1 φ.2⟩ :=
    fun b φ => rfl
  have hbij : ∀ b, Function.Bijective (E b) := by
    intro b
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
      rw [hE, hochschildClass_eq_zero_iff] at hx
      rw [hochschildClass_eq_zero_iff]
      exact (h2 b φ.1 φ.2).mp hx
    · intro y
      obtain ⟨ψ, rfl⟩ := N.hochschildClass_surjective a' j' b y
      obtain ⟨φ, hφ, hφψ⟩ := h3 b ψ.1 ψ.2
      refine ⟨M.hochschildClass a j b ⟨φ, hφ⟩, ?_⟩
      rw [hE, hochschildClass_eq_iff]
      exact hφψ
  let e : ∀ b, M.hochschildCohomology a j b ≃ₗ[k] N.hochschildCohomology a' j' b := fun b =>
    LinearEquiv.ofBijective (E b) (hbij b)
  have hcomm : ∀ (b b' : ℤ) (hb : b + 1 = b') (x : M.hochschildCohomology a j b),
      N.hochschildMap a' j' b b' hb (e b x) = e b' (M.hochschildMap a j b b' hb x) := by
    intro b b' hb x
    obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b x
    change N.hochschildMap a' j' b b' hb (E b (M.hochschildClass a j b φ)) =
      E b' (M.hochschildMap a j b b' hb (M.hochschildClass a j b φ))
    rw [hE, hochschildMap_hochschildClass, hochschildMap_hochschildClass, hE]
    congr 1
    exact Subtype.ext (hT φ.1).symm
  exact ⟨subquotientEquiv (e b) _ _ _ _
    (map_ker_of_comm (e b) (e (b + 1)) _ _ (hcomm b (b + 1) rfl))
    (map_range_of_comm (e (b - 1)) (e b) _ _ (hcomm (b - 1) b (sub_add_cancel b 1)))⟩

/-- Two mutually inverse linear maps between the spaces of Koszul cochains of two complexes that
commute with the differentials of the complexes and with the Koszul differentials and preserve
the tridegrees of the cochains induce isomorphisms of the triply graded homologies. -/
theorem nonempty_linearEquiv_HHH_of_cochainEquiv (M : BimoduleComplex k n)
    (N : BimoduleComplex k n')
    (T : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → N.carrier))
    (T' : (Finset (Fin n') → N.carrier) →ₗ[k] (Finset (Fin n) → M.carrier)) (a : ℤ)
    (hT : ∀ φ, T (LinearMap.compLeft M.d (Finset (Fin n)) φ) =
      LinearMap.compLeft N.d (Finset (Fin n')) (T φ))
    (hinv : ∀ φ, T' (T φ) = φ) (hinv' : ∀ ψ, T (T' ψ) = ψ)
    (hD : ∀ φ, N.koszulD (T φ) = T (M.koszulD φ))
    (hco : ∀ (j b : ℤ), ∀ φ ∈ M.hochschildCochain a j b, T φ ∈ N.hochschildCochain a j b)
    (hco' : ∀ (j b : ℤ), ∀ ψ ∈ N.hochschildCochain a j b, T' ψ ∈ M.hochschildCochain a j b)
    (j b : ℤ) :
    Nonempty (HHH M a j b ≃ₗ[k] HHH N a j b) := by
  have hD' : ∀ ψ, M.koszulD (T' ψ) = T' (N.koszulD ψ) := by
    intro ψ
    rw [← hinv (M.koszulD (T' ψ)), ← hD, hinv']
  refine nonempty_linearEquiv_HHH_of_cochainMap M N T a j a j hT ?_ ?_ ?_ b
  · intro b φ hφ
    have hφ' := Submodule.mem_inf.mp hφ
    refine Submodule.mem_inf.mpr ⟨hco j b φ hφ'.1, ?_⟩
    rw [LinearMap.mem_ker, hD, LinearMap.mem_ker.mp hφ'.2, map_zero]
  · intro b φ hφ
    constructor
    · rintro ⟨χ, hχ, hχφ⟩
      refine ⟨T' χ, hco' (j - 1) b χ hχ, ?_⟩
      rw [hD', hχφ, hinv]
    · rintro ⟨ψ, hψ, rfl⟩
      exact ⟨T ψ, hco (j - 1) b ψ hψ, hD ψ⟩
  · intro b ψ hψ
    have hψ' := Submodule.mem_inf.mp hψ
    refine ⟨T' ψ, Submodule.mem_inf.mpr ⟨hco' j b ψ hψ'.1, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, hD', LinearMap.mem_ker.mp hψ'.2, map_zero]
    · rw [hinv', sub_self]
      exact zero_mem _

/-- Linear maps between the spaces of Koszul cochains of two complexes that commute with the
differentials of the complexes, commute or anticommute with the Koszul differentials, and
decompose the cochains of the first complex of every tridegree `(a, j, b)` into cochains of the
second of the tridegrees `(a, j, b)` and `(a + 2, j - 1, b)`, induce such a decomposition of
the triply graded homology. -/
theorem nonempty_linearEquiv_HHH_prod_of_cochainMap (M : BimoduleComplex k n)
    (N : BimoduleComplex k n')
    (Ψ₁ Ψ₂ : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n') → N.carrier))
    (Φ₁ Φ₂ : (Finset (Fin n') → N.carrier) →ₗ[k] (Finset (Fin n) → M.carrier)) (a : ℤ)
    (hd₁ : ∀ φ, Ψ₁ (LinearMap.compLeft M.d (Finset (Fin n)) φ) =
      LinearMap.compLeft N.d (Finset (Fin n')) (Ψ₁ φ))
    (hd₂ : ∀ φ, Ψ₂ (LinearMap.compLeft M.d (Finset (Fin n)) φ) =
      LinearMap.compLeft N.d (Finset (Fin n')) (Ψ₂ φ))
    (hD₁ : ∀ φ, N.koszulD (Ψ₁ φ) = Ψ₁ (M.koszulD φ))
    (hD₂ : ∀ φ, N.koszulD (Ψ₂ φ) = -Ψ₂ (M.koszulD φ))
    (hΨ₁ : ∀ (j b : ℤ), ∀ φ ∈ M.hochschildCochain a j b, Ψ₁ φ ∈ N.hochschildCochain a j b)
    (hΨ₂ : ∀ (j b : ℤ), ∀ φ ∈ M.hochschildCochain a j b,
      Ψ₂ φ ∈ N.hochschildCochain (a + 2) (j - 1) b)
    (hΦ₁ : ∀ (j b : ℤ), ∀ c ∈ N.hochschildCochain a j b, Φ₁ c ∈ M.hochschildCochain a j b)
    (hΦ₂ : ∀ (j b : ℤ), ∀ c ∈ N.hochschildCochain (a + 2) (j - 1) b,
      Φ₂ c ∈ M.hochschildCochain a j b)
    (h11 : ∀ c, Ψ₁ (Φ₁ c) = c) (h12 : ∀ c, Ψ₁ (Φ₂ c) = 0) (h21 : ∀ c, Ψ₂ (Φ₁ c) = 0)
    (h22 : ∀ c, Ψ₂ (Φ₂ c) = c) (hsum : ∀ φ, Φ₁ (Ψ₁ φ) + Φ₂ (Ψ₂ φ) = φ) (j b : ℤ) :
    Nonempty (HHH M a j b ≃ₗ[k] HHH N a j b × HHH N (a + 2) (j - 1) b) := by
  have hDΦ₁ : ∀ c, M.koszulD (Φ₁ c) = Φ₁ (N.koszulD c) := by
    intro c
    have h := hsum (M.koszulD (Φ₁ c))
    have h2 : Ψ₂ (M.koszulD (Φ₁ c)) = 0 := by
      rw [← neg_neg (Ψ₂ (M.koszulD (Φ₁ c))), ← hD₂, h21, map_zero, neg_zero]
    rw [← hD₁, h11, h2, map_zero, add_zero] at h
    exact h.symm
  have hDΦ₂ : ∀ c, M.koszulD (Φ₂ c) = -Φ₂ (N.koszulD c) := by
    intro c
    have h := hsum (M.koszulD (Φ₂ c))
    have h2 : Ψ₂ (M.koszulD (Φ₂ c)) = -N.koszulD c := by
      rw [← neg_neg (Ψ₂ (M.koszulD (Φ₂ c))), ← hD₂, h22]
    rw [← hD₁, h12, map_zero, map_zero, zero_add, h2, map_neg] at h
    exact h.symm
  -- cocycles and coboundaries
  have cocΨ₁ : ∀ b, ∀ φ ∈ M.hochschildCocycle a j b, Ψ₁ φ ∈ N.hochschildCocycle a j b := by
    intro b φ hφ
    have hφ' := Submodule.mem_inf.mp hφ
    refine Submodule.mem_inf.mpr ⟨hΨ₁ j b φ hφ'.1, ?_⟩
    rw [LinearMap.mem_ker, hD₁, LinearMap.mem_ker.mp hφ'.2, map_zero]
  have cobΨ₁ : ∀ b, ∀ φ ∈ M.hochschildCoboundary a j b,
      Ψ₁ φ ∈ N.hochschildCoboundary a j b := by
    rintro b _ ⟨χ, hχ, rfl⟩
    exact ⟨Ψ₁ χ, hΨ₁ (j - 1) b χ hχ, hD₁ χ⟩
  have cocΨ₂ : ∀ b, ∀ φ ∈ M.hochschildCocycle a j b,
      Ψ₂ φ ∈ N.hochschildCocycle (a + 2) (j - 1) b := by
    intro b φ hφ
    have hφ' := Submodule.mem_inf.mp hφ
    refine Submodule.mem_inf.mpr ⟨hΨ₂ j b φ hφ'.1, ?_⟩
    rw [LinearMap.mem_ker, hD₂, LinearMap.mem_ker.mp hφ'.2, map_zero, neg_zero]
  have cobΨ₂ : ∀ b, ∀ φ ∈ M.hochschildCoboundary a j b,
      Ψ₂ φ ∈ N.hochschildCoboundary (a + 2) (j - 1) b := by
    rintro b _ ⟨χ, hχ, rfl⟩
    refine ⟨-Ψ₂ χ, neg_mem (hΨ₂ (j - 1) b χ hχ), ?_⟩
    rw [map_neg, hD₂, neg_neg]
  have cocΦ₁ : ∀ b, ∀ c ∈ N.hochschildCocycle a j b, Φ₁ c ∈ M.hochschildCocycle a j b := by
    intro b c hc
    have hc' := Submodule.mem_inf.mp hc
    refine Submodule.mem_inf.mpr ⟨hΦ₁ j b c hc'.1, ?_⟩
    rw [LinearMap.mem_ker, hDΦ₁, LinearMap.mem_ker.mp hc'.2, map_zero]
  have cobΦ₁ : ∀ b, ∀ c ∈ N.hochschildCoboundary a j b,
      Φ₁ c ∈ M.hochschildCoboundary a j b := by
    rintro b _ ⟨χ, hχ, rfl⟩
    exact ⟨Φ₁ χ, hΦ₁ (j - 1) b χ hχ, hDΦ₁ χ⟩
  have cocΦ₂ : ∀ b, ∀ c ∈ N.hochschildCocycle (a + 2) (j - 1) b,
      Φ₂ c ∈ M.hochschildCocycle a j b := by
    intro b c hc
    have hc' := Submodule.mem_inf.mp hc
    refine Submodule.mem_inf.mpr ⟨hΦ₂ j b c hc'.1, ?_⟩
    rw [LinearMap.mem_ker, hDΦ₂, LinearMap.mem_ker.mp hc'.2, map_zero, neg_zero]
  have cobΦ₂ : ∀ b, ∀ c ∈ N.hochschildCoboundary (a + 2) (j - 1) b,
      Φ₂ c ∈ M.hochschildCoboundary a j b := by
    rintro b _ ⟨χ, hχ, rfl⟩
    refine ⟨-Φ₂ χ, neg_mem (hΦ₂ (j - 1) b χ hχ), ?_⟩
    rw [map_neg, hDΦ₂, neg_neg]
  -- the maps on Hochschild cohomology
  let P₁ : ∀ b, M.hochschildCohomology a j b →ₗ[k] N.hochschildCohomology a j b := fun b =>
    Submodule.mapQ _ _ (Ψ₁.restrict (cocΨ₁ b)) (fun φ hφ => cobΨ₁ b φ.1 hφ)
  let P₂ : ∀ b, M.hochschildCohomology a j b →ₗ[k]
      N.hochschildCohomology (a + 2) (j - 1) b := fun b =>
    Submodule.mapQ _ _ (Ψ₂.restrict (cocΨ₂ b)) (fun φ hφ => cobΨ₂ b φ.1 hφ)
  let Q₁ : ∀ b, N.hochschildCohomology a j b →ₗ[k] M.hochschildCohomology a j b := fun b =>
    Submodule.mapQ _ _ (Φ₁.restrict (cocΦ₁ b)) (fun c hc => cobΦ₁ b c.1 hc)
  let Q₂ : ∀ b, N.hochschildCohomology (a + 2) (j - 1) b →ₗ[k]
      M.hochschildCohomology a j b := fun b =>
    Submodule.mapQ _ _ (Φ₂.restrict (cocΦ₂ b)) (fun c hc => cobΦ₂ b c.1 hc)
  have hP₁ : ∀ b (φ : M.hochschildCocycle a j b), P₁ b (M.hochschildClass a j b φ) =
      N.hochschildClass a j b ⟨Ψ₁ φ.1, cocΨ₁ b φ.1 φ.2⟩ := fun b φ => rfl
  have hP₂ : ∀ b (φ : M.hochschildCocycle a j b), P₂ b (M.hochschildClass a j b φ) =
      N.hochschildClass (a + 2) (j - 1) b ⟨Ψ₂ φ.1, cocΨ₂ b φ.1 φ.2⟩ := fun b φ => rfl
  have hQ₁ : ∀ b (c : N.hochschildCocycle a j b), Q₁ b (N.hochschildClass a j b c) =
      M.hochschildClass a j b ⟨Φ₁ c.1, cocΦ₁ b c.1 c.2⟩ := fun b c => rfl
  have hQ₂ : ∀ b (c : N.hochschildCocycle (a + 2) (j - 1) b),
      Q₂ b (N.hochschildClass (a + 2) (j - 1) b c) =
        M.hochschildClass a j b ⟨Φ₂ c.1, cocΦ₂ b c.1 c.2⟩ := fun b c => rfl
  have hPQ11 : ∀ b x, P₁ b (Q₁ b x) = x := by
    intro b x
    obtain ⟨c, rfl⟩ := N.hochschildClass_surjective a j b x
    rw [hQ₁, hP₁]
    exact congrArg _ (Subtype.ext (h11 c.1))
  have hPQ12 : ∀ b y, P₁ b (Q₂ b y) = 0 := by
    intro b y
    obtain ⟨c, rfl⟩ := N.hochschildClass_surjective (a + 2) (j - 1) b y
    rw [hQ₂, hP₁, hochschildClass_eq_zero_iff]
    change Ψ₁ (Φ₂ c.1) ∈ _
    rw [h12]
    exact zero_mem _
  have hPQ21 : ∀ b x, P₂ b (Q₁ b x) = 0 := by
    intro b x
    obtain ⟨c, rfl⟩ := N.hochschildClass_surjective a j b x
    rw [hQ₁, hP₂, hochschildClass_eq_zero_iff]
    change Ψ₂ (Φ₁ c.1) ∈ _
    rw [h21]
    exact zero_mem _
  have hPQ22 : ∀ b y, P₂ b (Q₂ b y) = y := by
    intro b y
    obtain ⟨c, rfl⟩ := N.hochschildClass_surjective (a + 2) (j - 1) b y
    rw [hQ₂, hP₂]
    exact congrArg _ (Subtype.ext (h22 c.1))
  have hQP : ∀ b z, Q₁ b (P₁ b z) + Q₂ b (P₂ b z) = z := by
    intro b z
    obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b z
    rw [hP₁, hP₂, hQ₁, hQ₂, ← map_add]
    exact congrArg _ (Subtype.ext (hsum φ.1))
  let e : ∀ b, M.hochschildCohomology a j b ≃ₗ[k]
      N.hochschildCohomology a j b × N.hochschildCohomology (a + 2) (j - 1) b := fun b =>
    { toLinearMap := (P₁ b).prod (P₂ b)
      invFun := fun xy => Q₁ b xy.1 + Q₂ b xy.2
      left_inv := fun z => hQP b z
      right_inv := fun xy => by
        refine Prod.ext ?_ ?_
        · change P₁ b (Q₁ b xy.1 + Q₂ b xy.2) = xy.1
          rw [map_add, hPQ11, hPQ12, add_zero]
        · change P₂ b (Q₁ b xy.1 + Q₂ b xy.2) = xy.2
          rw [map_add, hPQ21, hPQ22, zero_add] }
  have he : ∀ b z, e b z = (P₁ b z, P₂ b z) := fun b z => rfl
  let G : ∀ (b b' : ℤ) (hb : b + 1 = b'),
      N.hochschildCohomology a j b × N.hochschildCohomology (a + 2) (j - 1) b →ₗ[k]
        N.hochschildCohomology a j b' × N.hochschildCohomology (a + 2) (j - 1) b' :=
    fun b b' hb => (N.hochschildMap a j b b' hb).prodMap
      (N.hochschildMap (a + 2) (j - 1) b b' hb)
  have hcomm : ∀ (b b' : ℤ) (hb : b + 1 = b') (z : M.hochschildCohomology a j b),
      G b b' hb (e b z) = e b' (M.hochschildMap a j b b' hb z) := by
    intro b b' hb z
    obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b z
    rw [he, he]
    change (N.hochschildMap a j b b' hb (P₁ b (M.hochschildClass a j b φ)),
      N.hochschildMap (a + 2) (j - 1) b b' hb (P₂ b (M.hochschildClass a j b φ))) = _
    rw [hP₁, hP₂, hochschildMap_hochschildClass, hochschildMap_hochschildClass,
      hochschildMap_hochschildClass, hP₁, hP₂]
    refine Prod.ext ?_ ?_
    · exact congrArg (N.hochschildClass a j b') (Subtype.ext (hd₁ φ.1).symm)
    · exact congrArg (N.hochschildClass (a + 2) (j - 1) b') (Subtype.ext (hd₂ φ.1).symm)
  have s1 := subquotientEquiv (e b) (LinearMap.ker (M.hochschildMap a j b (b + 1) rfl))
    (LinearMap.range (M.hochschildMap a j (b - 1) b (sub_add_cancel b 1)))
    (LinearMap.ker (G b (b + 1) rfl)) (LinearMap.range (G (b - 1) b (sub_add_cancel b 1)))
    (map_ker_of_comm (e b) (e (b + 1)) _ _ (hcomm b (b + 1) rfl))
    (map_range_of_comm (e (b - 1)) (e b) _ _ (hcomm (b - 1) b (sub_add_cancel b 1)))
  have hk : LinearMap.ker (G b (b + 1) rfl) =
      (LinearMap.ker (N.hochschildMap a j b (b + 1) rfl)).prod
        (LinearMap.ker (N.hochschildMap (a + 2) (j - 1) b (b + 1) rfl)) :=
    LinearMap.ker_prodMap _ _
  have hr : LinearMap.range (G (b - 1) b (sub_add_cancel b 1)) =
      (LinearMap.range (N.hochschildMap a j (b - 1) b (sub_add_cancel b 1))).prod
        (LinearMap.range (N.hochschildMap (a + 2) (j - 1) (b - 1) b (sub_add_cancel b 1))) :=
    LinearMap.range_prodMap _ _
  rw [hk, hr] at s1
  obtain ⟨s2⟩ := nonempty_linearEquiv_subquotient_prod
    (LinearMap.ker (N.hochschildMap a j b (b + 1) rfl))
    (LinearMap.range (N.hochschildMap a j (b - 1) b (sub_add_cancel b 1)))
    (LinearMap.ker (N.hochschildMap (a + 2) (j - 1) b (b + 1) rfl))
    (LinearMap.range (N.hochschildMap (a + 2) (j - 1) (b - 1) b (sub_add_cancel b 1)))
  exact ⟨s1.trans s2⟩


/-- If the sum of the variables acts in the same way on both sides, then the triply graded
homology with respect to all the variables but one does not depend, up to isomorphism, on the
variable that is left out, in any tridegree. -/
theorem nonempty_linearEquiv_HHH_restrictVariables_succAbove_succAbove
    (M : BimoduleComplex k (n + 1)) (h : ∑ i, M.xl i = ∑ i, M.xr i) (p q : Fin (n + 1))
    (a j b : ℤ) :
    Nonempty (HHH (M.restrictVariables p.succAbove) a j b ≃ₗ[k]
      HHH (M.restrictVariables q.succAbove) a j b) := by
  have hsum : ∀ m, ∑ i, M.theta i m = 0 := by
    intro m
    have hs := LinearMap.congr_fun h m
    rw [LinearMap.sum_apply, LinearMap.sum_apply] at hs
    simp only [theta_apply, Finset.sum_sub_distrib, hs, sub_self]
  have hinv : ∀ (p q : Fin (n + 1)) (c : Finset (Fin n) → M.carrier),
      restrictFamily k M.carrier p (extendFamily k M.carrier q
        (restrictFamily k M.carrier q (extendFamily k M.carrier p c))) = c := by
    intro p q c
    rw [extendFamily_restrictFamily q (contract_extendFamily p c), restrictFamily_extendFamily]
  refine nonempty_linearEquiv_HHH_of_cochainEquiv (M.restrictVariables p.succAbove)
    (M.restrictVariables q.succAbove)
    (restrictFamily k M.carrier q ∘ₗ extendFamily k M.carrier p)
    (restrictFamily k M.carrier p ∘ₗ extendFamily k M.carrier q) a ?_ (hinv p q) (hinv q p)
    ?_ ?_ ?_ j b
  · intro φ
    exact (congrArg (restrictFamily k M.carrier q) (extendFamily_compLeft p M.d φ)).trans
      (restrictFamily_compLeft q M.d _)
  · intro φ
    exact (restrictFamily_koszulD M q _).symm.trans
      (congrArg (restrictFamily k M.carrier q) (koszulD_extendFamily M hsum p φ))
  · intro j b φ hφ
    exact restrictFamily_mem_hochschildCochain M q a j b _
      (extendFamily_mem_hochschildCochain M p a j b φ hφ)
  · intro j b ψ hψ
    exact restrictFamily_mem_hochschildCochain M p a j b _
      (extendFamily_mem_hochschildCochain M q a j b ψ hψ)

/-- If the symmetric polynomials act in the same way on both sides, then Mellit's triply
graded homology is the triply graded homology with respect to all the variables but any one of
them, in every tridegree. -/
theorem nonempty_linearEquiv_mellitHHH_restrictVariables_succAbove
    (M : BimoduleComplex k (n + 1))
    (hM : ∀ f : MvPolynomial (Fin (n + 1)) k, f.IsSymmetric → lact M f = ract M f)
    (p : Fin (n + 1)) (a j b : ℤ) :
    Nonempty (mellitHHH M a j b ≃ₗ[k] HHH (M.restrictVariables p.succAbove) a j b) := by
  have hlast : (Fin.castLE (Nat.sub_le (n + 1) 1) : Fin (n + 1 - 1) → Fin (n + 1)) =
      (Fin.last n).succAbove := by
    rw [Fin.succAbove_last]
    rfl
  have h1 := nonempty_linearEquiv_HHH_restrictVariables_succAbove_succAbove M
    (M.sum_xl_eq_sum_xr hM) (Fin.last n) p a j b
  rw [← hlast] at h1
  obtain ⟨e⟩ := h1
  exact ⟨(mellitHHHEquiv M hM a j b).trans e⟩

/-- If the sum of the variables acts in the same way on both sides, then the triply graded
homology is the sum of two copies of the triply graded homology with respect to all the
variables but one, the second with the Hochschild degree raised by one and the internal degree
lowered by two. -/
theorem nonempty_linearEquiv_HHH_prod_restrictVariables_succAbove
    (M : BimoduleComplex k (n + 1)) (h : ∑ i, M.xl i = ∑ i, M.xr i) (p : Fin (n + 1))
    (a j b : ℤ) :
    Nonempty (HHH M a j b ≃ₗ[k] HHH (M.restrictVariables p.succAbove) a j b ×
      HHH (M.restrictVariables p.succAbove) (a + 2) (j - 1) b) := by
  have hsum : ∀ m, ∑ i, M.theta i m = 0 := by
    intro m
    have hs := LinearMap.congr_fun h m
    rw [LinearMap.sum_apply, LinearMap.sum_apply] at hs
    simp only [theta_apply, Finset.sum_sub_distrib, hs, sub_self]
  have h22 : ∀ c : Finset (Fin n) → M.carrier,
      restrictFamily k M.carrier p (contract k (n + 1) M.carrier
        (wedge k M.carrier p (extendFamily k M.carrier p c))) = c := by
    intro c
    have h1 : contract k (n + 1) M.carrier
        (wedge k M.carrier p (extendFamily k M.carrier p c)) =
          extendFamily k M.carrier p c := by
      funext I
      have h2 := contract_wedge_add (k := k) p (extendFamily k M.carrier p c) I
      rw [contract_extendFamily, map_zero, Pi.zero_apply, add_zero] at h2
      exact h2
    rw [h1, restrictFamily_extendFamily]
  have hadd : ∀ φ : Finset (Fin (n + 1)) → M.carrier,
      extendFamily k M.carrier p (restrictFamily k M.carrier p φ) +
        wedge k M.carrier p (extendFamily k M.carrier p
          (restrictFamily k M.carrier p (contract k (n + 1) M.carrier φ))) = φ := by
    intro φ
    funext I
    rw [extendFamily_restrictFamily p (contract_contract φ), extendFamily_apply,
      wedge_liftFamily_restrictFamily]
    exact contract_wedge_add p φ I
  refine nonempty_linearEquiv_HHH_prod_of_cochainMap M (M.restrictVariables p.succAbove)
    (restrictFamily k M.carrier p)
    (restrictFamily k M.carrier p ∘ₗ contract k (n + 1) M.carrier)
    (extendFamily k M.carrier p)
    (wedge k M.carrier p ∘ₗ extendFamily k M.carrier p) a ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    h22 hadd j b
  · intro φ
    exact restrictFamily_compLeft p M.d φ
  · intro φ
    exact (congrArg (restrictFamily k M.carrier p) (contract_compLeft M.d φ)).trans
      (restrictFamily_compLeft p M.d _)
  · intro φ
    exact (restrictFamily_koszulD M p φ).symm
  · intro φ
    exact (restrictFamily_koszulD M p (contract k (n + 1) M.carrier φ)).symm.trans
      ((congrArg (restrictFamily k M.carrier p) (koszulD_contract M hsum φ)).trans
        (map_neg _ _))
  · intro j b φ hφ
    exact restrictFamily_mem_hochschildCochain M p a j b φ hφ
  · intro j b φ hφ
    exact restrictFamily_mem_hochschildCochain M p (a + 2) (j - 1) b _
      (contract_mem_hochschildCochain M a j b φ hφ)
  · intro j b c hc
    exact extendFamily_mem_hochschildCochain M p a j b c hc
  · intro j b c hc
    exact wedge_mem_hochschildCochain M p a j b _
      (extendFamily_mem_hochschildCochain M p (a + 2) (j - 1) b c hc)
  · intro c
    exact restrictFamily_extendFamily p c
  · intro c
    exact restrictFamily_wedge p _
  · intro c
    exact (congrArg (restrictFamily k M.carrier p) (contract_extendFamily p c)).trans
      (map_zero _)

/-- If the symmetric polynomials act in the same way on both sides, then the triply graded
homology is the sum of two copies of Mellit's triply graded homology, the second with the
Hochschild degree raised by one and the internal degree lowered by two: its Poincaré series
is that of Mellit's homology times `1 + A Q⁻²`. -/
theorem nonempty_linearEquiv_HHH_prod_mellitHHH (M : BimoduleComplex k (n + 1))
    (hM : ∀ f : MvPolynomial (Fin (n + 1)) k, f.IsSymmetric → lact M f = ract M f) (a j b : ℤ) :
    Nonempty (HHH M a j b ≃ₗ[k] mellitHHH M a j b × mellitHHH M (a + 2) (j - 1) b) := by
  have hlast : (Fin.castLE (Nat.sub_le (n + 1) 1) : Fin (n + 1 - 1) → Fin (n + 1)) =
      (Fin.last n).succAbove := by
    rw [Fin.succAbove_last]
    rfl
  have h1 := nonempty_linearEquiv_HHH_prod_restrictVariables_succAbove M
    (M.sum_xl_eq_sum_xr hM) (Fin.last n) a j b
  rw [← hlast] at h1
  obtain ⟨e⟩ := h1
  exact ⟨e.trans (LinearEquiv.prodCongr (mellitHHHEquiv M hM a j b).symm
    (mellitHHHEquiv M hM (a + 2) (j - 1) b).symm)⟩

/-- On two strands, if the symmetric polynomials act in the same way on both sides, Mellit's
triply graded homology in Hochschild degree one is the triply graded homology in Hochschild
degree two, with the internal degree lowered by two. -/
theorem nonempty_linearEquiv_mellitHHH_one (M : BimoduleComplex k 2)
    (hM : ∀ f : MvPolynomial (Fin 2) k, f.IsSymmetric → lact M f = ract M f) (a b : ℤ) :
    Nonempty (mellitHHH M a 1 b ≃ₗ[k] HHH M (a - 2) 2 b) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_HHH_prod_mellitHHH M hM (a - 2) 2 b
  have h1 : a - 2 + 2 = a := sub_add_cancel a 2
  have h2 : (2 : ℤ) - 1 = 1 := by norm_num
  rw [h1, h2] at e
  have hs : Subsingleton (mellitHHH M (a - 2) 2 b) :=
    mellitHHH_subsingleton_of_gt M (a - 2) (by norm_num) b
  have hu : Unique (mellitHHH M (a - 2) 2 b) := uniqueOfSubsingleton 0
  exact ⟨(e.trans LinearEquiv.uniqueProd).symm⟩

end BimoduleComplex

open BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ)

/-- Mellit's triply graded homology and the triply graded homology of a Rouquier complex
agree in Hochschild degree zero. -/
theorem nonempty_linearEquiv_mellitHHH_zero_rouquierHM (w : List (Fin (n - 1) × Bool))
    (a b : ℤ) :
    Nonempty (mellitHHH (rouquierHM k n w) a 0 b ≃ₗ[k] HHH (rouquierHM k n w) a 0 b) :=
  nonempty_linearEquiv_mellitHHH_zero _ (fun _ => lact_eq_ract_rouquierHM k n w) a b

/-- Mellit's triply graded homology of a Rouquier complex on two strands in Hochschild degree
one is its triply graded homology in Hochschild degree two. -/
theorem nonempty_linearEquiv_mellitHHH_one_rouquierHM (w : List (Fin (2 - 1) × Bool))
    (a b : ℤ) :
    Nonempty (mellitHHH (rouquierHM k 2 w) a 1 b ≃ₗ[k] HHH (rouquierHM k 2 w) (a - 2) 2 b) :=
  nonempty_linearEquiv_mellitHHH_one _ (fun _ => lact_eq_ract_rouquierHM k 2 w) a b

/-- Mellit's triply graded homology of a Rouquier complex is its triply graded homology with
respect to all the variables but any one of them, in every tridegree. -/
theorem nonempty_linearEquiv_mellitHHH_restrictVariables_succAbove_rouquierHM
    (w : List (Fin (n + 1 - 1) × Bool)) (p : Fin (n + 1)) (a j b : ℤ) :
    Nonempty (mellitHHH (rouquierHM k (n + 1) w) a j b ≃ₗ[k]
      HHH ((rouquierHM k (n + 1) w).restrictVariables p.succAbove) a j b) :=
  nonempty_linearEquiv_mellitHHH_restrictVariables_succAbove _
    (fun _ => lact_eq_ract_rouquierHM k (n + 1) w) p a j b

/-- The triply graded homology of a Rouquier complex is the sum of two copies of its Mellit
triply graded homology, the second with the Hochschild degree raised by one and the internal
degree lowered by two. -/
theorem nonempty_linearEquiv_HHH_prod_mellitHHH_rouquierHM
    (w : List (Fin (n + 1 - 1) × Bool)) (a j b : ℤ) :
    Nonempty (HHH (rouquierHM k (n + 1) w) a j b ≃ₗ[k]
      mellitHHH (rouquierHM k (n + 1) w) a j b ×
        mellitHHH (rouquierHM k (n + 1) w) (a + 2) (j - 1) b) :=
  nonempty_linearEquiv_HHH_prod_mellitHHH _ (fun _ => lact_eq_ract_rouquierHM k (n + 1) w) a j b

end Soergel
