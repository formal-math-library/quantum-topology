/-
The representation of the polynomial core of a punctured surface given by a cusp map.
-/
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.CuspProduct
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.TrivialCentre
import Canon.Lemmas.QuantumTeichmuller.Shadow.CentralScalar
import Canon.Lemmas.QuantumTeichmuller.Shadow.CoreSymmetry
import Canon.Lemmas.QuantumTeichmuller.Shadow.CuspMapParameters

/-!
# The representation of the polynomial core of a punctured surface given by a cusp map

Let `z` be an injective map of the cusps of a surface of type `(g, 0, p)` to `ℂ ∪ {∞}`,
equivariant for a homomorphism `r` to `PSL(2, ℂ)` whose values at stabilisers of cusps have
squared trace `4`, and let the product of all its shear-bend parameters along one triangulation be
`1`.  At a root of unity of odd order `N` there is one family of irreducible representations of
the Chekhov–Fock algebras of all triangulations, compatible in pairs, whose shadows are these
parameters and in which the monomials of the punctures and of the weight `1` act trivially, and
any two are isomorphic.  A symmetry of the Farey set that moves `z` by a Möbius transformation
moves such a family to an isomorphic one, by an intertwiner unique up to a scalar
(Bonahon–Liu, Theorem 40).

## Main results

* `FareySet.IdealTriangulation.exists_core_of_cuspMap`: existence.
* `FareySet.IdealTriangulation.exists_core_linearEquiv`: uniqueness.
* `FareySet.IdealTriangulation.exists_symm_intertwiner`: the intertwiner of a symmetry.
* `FareySet.IdealTriangulation.exists_smul_eq_of_intertwiner`: it is unique up to a scalar.
-/

open CentralFractionEval Hyperbolic Skein Skein.QuantumTorus
open Surface (IsOfType)
open scoped Classical MatrixGroups

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {g₀ p₀ : ℕ}
  {κ : ℂˣ} {N : ℕ}
  {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra ℂ κ ≃ₐ[ℂ] T.InnerFractionAlgebra ℂ κ}

/-- **Existence.** -/
theorem exists_core_of_cuspMap (hΘ : IsCoordinateChange κ Θ) (hS : IsOfType S g₀ 0 p₀)
    (hgp : 2 < 2 * g₀ + p₀) (hκ : IsPrimitiveRoot ((κ : ℂ) ^ 2) N) (hκN : (κ : ℂ) ^ N = 1)
    (hN : Odd N) {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {z : C → OnePoint ℂ}
    (hz : ∀ g c, z (g • c) = pslBoundary (r g) (z c)) (hinj : Function.Injective z)
    (hpar : ∀ (c : C) (g : G), g • c = c → ∀ A : SL(2, ℂ),
      QuotientGroup.mk A = r g → (A 0 0 + A 1 1) ^ 2 = 4)
    {X : IdealTriangulation G p cusp ι → ι → ℂ}
    (hX : ∀ (T : IdealTriangulation G p cusp ι) (h : ι) (v₁ v₂ v₃ v₄ : C),
      T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
        X T h = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃))
    (T₀ : IdealTriangulation G p cusp ι) (hprod : ∏ h, X T₀ h = 1) :
    ∃ (d : ℕ) (ρ : ∀ T : IdealTriangulation G p cusp ι,
        T.InnerChekhovFock ℂ κ →ₐ[ℂ] Module.End ℂ (Fin d → ℂ)),
      Nontrivial (Fin d → ℂ) ∧ d = N ^ (3 * g₀ + p₀ - 3) ∧
      (∀ (T : IdealTriangulation G p cusp ι),
        (∀ W : Submodule ℂ (Fin d → ℂ), (∀ a, ∀ v ∈ W, ρ T a v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
        (∀ (h : ι) (hh : T.IsInnerEdge h),
          ρ T (InnerChekhovFock.gen κ T h hh) ^ N = X T h • 1) ∧
        ρ T (e κ T.edgeFormInner 1) = 1 ∧
        ∀ (c : C) (K : ι → ℤ), (∀ (a b : C) (i : ι), T.label s(a, b) = some i →
            K i = (if ∃ g : G, g • c = a then 1 else 0) +
              (if ∃ g : G, g • c = b then 1 else 0)) →
          ρ T (e κ T.edgeFormInner fun j => K j.1) = 1) ∧
      ∀ (T T' : IdealTriangulation G p cusp ι) a,
        TakesValue (K := T.InnerFractionAlgebra ℂ κ) (toFractionField κ T.edgeFormInner) (ρ T)
          (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ T' a) := by
  have hinner : ∀ (T : IdealTriangulation G p cusp ι) (h : ι), T.IsInnerEdge h := fun T h => by
    obtain ⟨n, U, π, hU⟩ := T.exists_isPatternUnder hS
    exact hU.isInnerEdge h
  obtain ⟨X', hX', hX0', hflip', hre'⟩ := exists_squareRatio_family (p := p) (cusp := cusp)
    (ι := ι) (z := z) (shearBendRatio_smul_of_equivariant hz) hinj
  have hXX : X = X' := funext fun T => funext fun h => by
    obtain ⟨s, hs⟩ := T.exists_label_eq h
    induction s using Sym2.ind with
    | _ a c =>
      obtain ⟨d, b, hq⟩ := (hinner T h).exists_isLiftedSquare hs
      rw [hX T h _ _ _ _ hq hs, hX' T h _ _ _ _ hq hs]
  subst hXX
  have hX0 : ∀ T h, X T h ≠ 0 := fun T h => hX0' T h (hinner T h)
  have horb : ∀ (c : C) (K : ι → ℤ), (∀ (a b : C) (i : ι), T₀.label s(a, b) = some i →
      K i = (if ∃ g : G, g • c = a then 1 else 0) + (if ∃ g : G, g • c = b then 1 else 0)) →
      ∏ h, X T₀ h ^ K h = 1 := fun c K hK => by
    obtain ⟨n, U, π, hU⟩ := T₀.exists_isPatternUnder hS
    obtain ⟨vtx, hvtx, -, hvv⟩ := hU.exists_vertexMap
    exact hU.prod_squareRatio_zpow_eq_one hvtx hz hinj hpar (hX T₀) (hX0 T₀) (vtx c)
      (orbit_ends_eq hvv c hK)
  obtain ⟨d, ρ₀, hnt, hd, hirr, hx, hH, hP⟩ :=
    exists_irreducible_trivialCentre T₀ hS hgp hκ hκN hN (X T₀) (hX0 T₀) hprod horb
  obtain ⟨ρ, hρ0, hρ, hcomp, -⟩ :=
    hΘ.exists_compatible_family hκ hκN hN X hX0' hflip' hre' T₀ ρ₀ hirr hx
  refine ⟨d, ρ, hnt, hd, fun T => ⟨(hρ T).1, (hρ T).2, ?_, fun c K hK => ?_⟩, hcomp⟩
  · rw [hΘ.map_one_weight_eq hcomp hinner T₀ T, hρ0, hH]
  · have hv : ∀ (g : G) (a : C), g • a ∈ {a | ∃ h : G, h • c = a} ↔ a ∈ {a | ∃ h : G, h • c = a} :=
      fun g a => ⟨fun ⟨h, hh⟩ => ⟨g⁻¹ * h, by rw [mul_smul, hh, inv_smul_smul]⟩,
        fun ⟨h, hh⟩ => ⟨g * h, by rw [mul_smul, hh]⟩⟩
    obtain ⟨Kf, hKf, -⟩ := exists_ends_weight (p := p) (cusp := cusp) (ι := ι) _ hv
    have hKT : K = Kf T := funext fun i => by
      obtain ⟨s, hs⟩ := T.exists_label_eq i
      induction s using Sym2.ind with
      | _ a b =>
        rw [hK a b i hs, hKf T a b i hs]
        rfl
    rw [hKT, hΘ.map_ends_weight_eq hcomp hinner hKf T₀ T, hρ0]
    exact hP c (Kf T₀) fun a b i hi => by
      rw [hKf T₀ a b i hi]
      rfl

/-- **Uniqueness.** Two compatible families with the same shadow at one triangulation and trivial
puncture scalars there are isomorphic at every triangulation. -/
theorem exists_core_linearEquiv (hS : IsOfType S g₀ 0 p₀)
    (hκ : IsPrimitiveRoot ((κ : ℂ) ^ 2) N) (hκN : (κ : ℂ) ^ N = 1) (hN : Odd N)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {V' : Type*} [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [Nontrivial V']
    {ρ : ∀ T : IdealTriangulation G p cusp ι, T.InnerChekhovFock ℂ κ →ₐ[ℂ] Module.End ℂ V}
    {ρ' : ∀ T : IdealTriangulation G p cusp ι, T.InnerChekhovFock ℂ κ →ₐ[ℂ] Module.End ℂ V'}
    (hρ : ∀ (T T' : IdealTriangulation G p cusp ι) a,
      TakesValue (K := T.InnerFractionAlgebra ℂ κ) (toFractionField κ T.edgeFormInner) (ρ T)
        (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ T' a))
    (hρ' : ∀ (T T' : IdealTriangulation G p cusp ι) a,
      TakesValue (K := T.InnerFractionAlgebra ℂ κ) (toFractionField κ T.edgeFormInner) (ρ' T)
        (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ' T' a))
    (x : ι → ℂ) (T₀ : IdealTriangulation G p cusp ι)
    (hirr : ∀ W : Submodule ℂ V, (∀ a, ∀ v ∈ W, ρ T₀ a v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hirr' : ∀ W : Submodule ℂ V', (∀ a, ∀ v ∈ W, ρ' T₀ a v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hx : ∀ (h : ι) (hh : T₀.IsInnerEdge h),
      ρ T₀ (InnerChekhovFock.gen κ T₀ h hh) ^ N = x h • 1)
    (hx' : ∀ (h : ι) (hh : T₀.IsInnerEdge h),
      ρ' T₀ (InnerChekhovFock.gen κ T₀ h hh) ^ N = x h • 1)
    (hH : ρ T₀ (e κ T₀.edgeFormInner 1) = 1) (hH' : ρ' T₀ (e κ T₀.edgeFormInner 1) = 1)
    (hP : ∀ (c : C) (K : ι → ℤ), (∀ (a b : C) (i : ι), T₀.label s(a, b) = some i →
        K i = (if ∃ g : G, g • c = a then 1 else 0) + (if ∃ g : G, g • c = b then 1 else 0)) →
      ρ T₀ (e κ T₀.edgeFormInner fun j => K j.1) = 1)
    (hP' : ∀ (c : C) (K : ι → ℤ), (∀ (a b : C) (i : ι), T₀.label s(a, b) = some i →
        K i = (if ∃ g : G, g • c = a then 1 else 0) + (if ∃ g : G, g • c = b then 1 else 0)) →
      ρ' T₀ (e κ T₀.edgeFormInner fun j => K j.1) = 1) :
    ∃ L : V ≃ₗ[ℂ] V', ∀ (T : IdealTriangulation G p cusp ι) a,
      ρ' T a = L.conjAlgEquiv ℂ (ρ T a) := by
  obtain ⟨L, hL⟩ := exists_linearEquiv_trivialCentre T₀ hS hκ hκN hN x (ρ T₀) (ρ' T₀) hirr hirr'
    hx hx' hH hH' hP hP'
  have h0 : (L.conjAlgEquiv ℂ).toAlgHom.comp (ρ T₀) = ρ' T₀ := AlgHom.ext fun a => by
    refine LinearMap.ext fun v => ?_
    change L (ρ T₀ a (L.symm v)) = ρ' T₀ a v
    rw [hL, L.apply_symm_apply]
  refine ⟨L, fun T a => ?_⟩
  have h1 := (hρ T₀ T a).algHom_comp (L.conjAlgEquiv ℂ).toAlgHom
  rw [h0] at h1
  exact (hρ' T₀ T a).unique toFractionField_injective h1

/-- **The intertwiner of a symmetry.** If the symmetry `φ` moves the cusp map by a Möbius
transformation, a compatible family with these shadows and trivial puncture scalars is carried
by one intertwiner to the family moved by `φ`, at every triangulation. -/
theorem exists_symm_intertwiner (hΘ : IsCoordinateChange κ Θ) (hS : IsOfType S g₀ 0 p₀)
    (hκ : IsPrimitiveRoot ((κ : ℂ) ^ 2) N) (hκN : (κ : ℂ) ^ N = 1) (hN : Odd N)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {z : C → OnePoint ℂ} {X : IdealTriangulation G p cusp ι → ι → ℂ}
    (hX : ∀ (T : IdealTriangulation G p cusp ι) (h : ι) (v₁ v₂ v₃ v₄ : C),
      T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
        X T h = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃))
    (φ : orderNormalizer G C) {A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hφ : ∀ c, z ((φ : Equiv.Perm C) c) = pslBoundary A (z c))
    {ρ : ∀ T : IdealTriangulation G p cusp ι, T.InnerChekhovFock ℂ κ →ₐ[ℂ] Module.End ℂ V}
    (hρ : ∀ (T T' : IdealTriangulation G p cusp ι) a,
      TakesValue (K := T.InnerFractionAlgebra ℂ κ) (toFractionField κ T.edgeFormInner) (ρ T)
        (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ T' a))
    (hirr : ∀ (T : IdealTriangulation G p cusp ι) (W : Submodule ℂ V),
      (∀ a, ∀ v ∈ W, ρ T a v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hx : ∀ (T : IdealTriangulation G p cusp ι) (h : ι) (hh : T.IsInnerEdge h),
      ρ T (InnerChekhovFock.gen κ T h hh) ^ N = X T h • 1)
    (hH : ∀ T : IdealTriangulation G p cusp ι, ρ T (e κ T.edgeFormInner 1) = 1)
    (hP : ∀ (T : IdealTriangulation G p cusp ι) (c : C) (K : ι → ℤ),
      (∀ (a b : C) (i : ι), T.label s(a, b) = some i →
        K i = (if ∃ g : G, g • c = a then 1 else 0) + (if ∃ g : G, g • c = b then 1 else 0)) →
      ρ T (e κ T.edgeFormInner fun j => K j.1) = 1)
    (T₀ : IdealTriangulation G p cusp ι) :
    ∃ L : V ≃ₗ[ℂ] V, ∀ (T : IdealTriangulation G p cusp ι) a,
      ρ (φ • T) (symmAlgEquiv κ φ T a) = L.conjAlgEquiv ℂ (ρ T a) := by
  let σ := (ρ (φ • T₀)).comp (symmAlgEquiv κ φ T₀).toAlgHom
  have hσirr : ∀ W : Submodule ℂ V, (∀ a, ∀ v ∈ W, σ a v ∈ W) → W = ⊥ ∨ W = ⊤ := fun W hW =>
    hirr _ W fun b v hv => by
      simpa [σ] using hW ((symmAlgEquiv κ φ T₀).symm b) v hv
  have hσx : ∀ (h : ι) (hh : T₀.IsInnerEdge h),
      σ (InnerChekhovFock.gen κ T₀ h hh) ^ N = X T₀ h • 1 := fun h hh => by
    have hh' := (isInnerEdge_smul_iff φ T₀ h).2 hh
    obtain ⟨s, hs⟩ := T₀.exists_label_eq h
    induction s using Sym2.ind with
    | _ a c =>
      obtain ⟨d, b, hq⟩ := hh.exists_isLiftedSquare hs
      have hq' : (φ • T₀).IsLiftedSquare ((φ : Equiv.Perm C) d) ((φ : Equiv.Perm C) a)
          ((φ : Equiv.Perm C) b) ((φ : Equiv.Perm C) c) := by
        obtain ⟨q1, q2, e1, e2, e3, e4, e5⟩ := hq
        exact ⟨(orderNormalizer.sbtw_apply_iff φ).2 q1,
          (orderNormalizer.sbtw_apply_iff φ).2 q2, (isEdge_smul_mk_apply_iff φ T₀ _ _).2 e1,
          (isEdge_smul_mk_apply_iff φ T₀ _ _).2 e2, (isEdge_smul_mk_apply_iff φ T₀ _ _).2 e3,
          (isEdge_smul_mk_apply_iff φ T₀ _ _).2 e4, (isEdge_smul_mk_apply_iff φ T₀ _ _).2 e5⟩
      have hl' : (φ • T₀).label s((φ : Equiv.Perm C) a, (φ : Equiv.Perm C) c) = some h :=
        (smul_label_mk_apply φ T₀ a c).trans hs
      have hXeq : X (φ • T₀) h = X T₀ h := by
        rw [hX _ h _ _ _ _ hq' hl', hX T₀ h _ _ _ _ hq hs, hφ, hφ, hφ, hφ,
          shearBendRatio_pslBoundary]
      rw [← hXeq, ← hx (φ • T₀) h hh']
      change ρ (φ • T₀) (symmAlgEquiv κ φ T₀ (InnerChekhovFock.gen κ T₀ h hh)) ^ N = _
      rw [symmAlgEquiv_gen φ T₀ h hh hh']
  have hσH : σ (e κ T₀.edgeFormInner 1) = 1 := by
    change ρ (φ • T₀) (symmAlgEquiv κ φ T₀ (e κ T₀.edgeFormInner 1)) = 1
    rw [symmAlgEquiv_e]
    exact hH (φ • T₀)
  have hσP : ∀ (c : C) (K : ι → ℤ), (∀ (a b : C) (i : ι), T₀.label s(a, b) = some i →
      K i = (if ∃ g : G, g • c = a then 1 else 0) + (if ∃ g : G, g • c = b then 1 else 0)) →
      σ (e κ T₀.edgeFormInner fun j => K j.1) = 1 := fun c K hK => by
    change ρ (φ • T₀) (symmAlgEquiv κ φ T₀ (e κ T₀.edgeFormInner fun j => K j.1)) = 1
    rw [symmAlgEquiv_e]
    refine hP (φ • T₀) ((φ : Equiv.Perm C) c) K fun a b i hi => ?_
    obtain ⟨a', rfl⟩ := (φ : Equiv.Perm C).surjective a
    obtain ⟨b', rfl⟩ := (φ : Equiv.Perm C).surjective b
    rw [smul_label_mk_apply] at hi
    have horb : ∀ d : C, (∃ g : G, g • (φ : Equiv.Perm C) c = (φ : Equiv.Perm C) d) ↔
        ∃ g : G, g • c = d := fun d => by
      constructor
      · rintro ⟨g', hg'⟩
        obtain ⟨g, hg⟩ := φ.2.2.2 g'
        exact ⟨g, (φ : Equiv.Perm C).injective ((hg c).trans hg')⟩
      · rintro ⟨g, hg⟩
        obtain ⟨g', hg'⟩ := φ.2.2.1 g
        exact ⟨g', by rw [← hg', hg]⟩
    rw [hK a' b' i hi]
    simp only [horb]
  obtain ⟨L, hL⟩ := exists_linearEquiv_trivialCentre T₀ hS hκ hκN hN (X T₀) (ρ T₀) σ (hirr T₀)
    hσirr (hx T₀) hσx (hH T₀) hσH (hP T₀) hσP
  refine ⟨L, fun T a => hΘ.apply_symm_eq_of_eq hρ φ (L.conjAlgEquiv ℂ).toAlgHom T₀ (fun b => ?_)
    T a⟩
  refine LinearMap.ext fun v => ?_
  change σ b v = L (ρ T₀ b (L.symm v))
  rw [hL, L.apply_symm_apply]

omit [DecidableEq ι] in
/-- **The intertwiner is unique up to a scalar.** -/
theorem exists_smul_eq_of_intertwiner {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] {T : IdealTriangulation G p cusp ι}
    {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    (ρ : T.InnerChekhovFock ℂ κ →ₐ[ℂ] Module.End ℂ V)
    (σ : T.InnerChekhovFock ℂ κ →ₐ[ℂ] Module.End ℂ V')
    (hirr : ∀ W : Submodule ℂ V, (∀ a, ∀ v ∈ W, ρ a v ∈ W) → W = ⊥ ∨ W = ⊤)
    (L L' : V ≃ₗ[ℂ] V') (hL : ∀ a, σ a = L.conjAlgEquiv ℂ (ρ a))
    (hL' : ∀ a, σ a = L'.conjAlgEquiv ℂ (ρ a)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v, L' v = c • L v := by
  let F : Module.End ℂ V := L.symm.toLinearMap.comp L'.toLinearMap
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue F
  have hcomm : ∀ a v, F (ρ a v) = ρ a (F v) := fun a v => by
    have h1 := LinearMap.congr_fun ((hL a).symm.trans (hL' a)) (L' v)
    change L (ρ a (L.symm (L' v))) = L' (ρ a (L'.symm (L' v))) at h1
    rw [L'.symm_apply_apply] at h1
    change L.symm (L' (ρ a v)) = ρ a (L.symm (L' v))
    rw [← h1, L.symm_apply_apply]
  have hall : ∀ v, F v = c • v := by
    have hstable : ∀ a, ∀ v ∈ Module.End.eigenspace F c, ρ a v ∈ Module.End.eigenspace F c := by
      intro a v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [hcomm, hv, map_smul]
    rcases hirr _ hstable with h | h
    · exact absurd h hc
    · exact fun v => Module.End.mem_eigenspace_iff.1 (h ▸ Submodule.mem_top)
  refine ⟨c, fun h0 => ?_, fun v => ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine hv ((L'.trans L.symm).injective ?_)
    rw [map_zero]
    exact (hall v).trans (by rw [h0, zero_smul])
  · rw [← L.apply_symm_apply (L' v), show L.symm (L' v) = c • v from hall v, map_smul]

end IdealTriangulation

end FareySet
