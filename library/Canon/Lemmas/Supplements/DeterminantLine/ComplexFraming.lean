/-
The orientation of the determinant line that a complex framing induces.
-/
import Canon.InstantonFloer.Orientation.SobolevSections
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TwoFramings
import Canon.Lemmas.Supplements.DeterminantLine.Transport
import Mathlib.LinearAlgebra.Complex.Module

/-!
# The orientation that a complex framing induces

The kernel and the cokernel of a complex linear map are complex vector spaces, so its determinant
line is oriented by the complex structure.  This is the orientation that every complex framing
induces.

## Main definition

* `Supplements.DeterminantLine.IsComplexOrientation`: the orientation by the complex structure.

## Main results

* `Supplements.DeterminantLine.isInducedBy_split`: the orientation of a framing that splits off
  the kernel and the cokernel.
* `Supplements.DeterminantLine.isInducedBy_iff_isComplexOrientation`: **complex framings induce
  the complex orientation.**
* `SingularInstanton.SobolevData.IsComplexFraming.eventually_isInducedBy_iff`: the same for
  operators on weighted spaces over the cylinder.
-/

open SingularInstanton Module
open FarFloer.Taubes (part divNat_part modNat_part)
open FurtherNotions.OrientationTransport (gen)
open scoped Topology

noncomputable section

namespace Supplements.DeterminantLine

/-- A real vector space of finite dimension with a complex structure `I` has a complex basis, which
gives the real basis `b₁, I b₁, …, bₚ, I bₚ`. -/
theorem exists_complexBasis {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {I : V →ₗ[ℝ] V} (hI : ∀ v, I (I v) = -v) :
    ∃ (p : ℕ) (b : Basis (Fin (p * 2)) ℝ V), ∀ a, I (b (part a 0)) = b (part a 1) := by
  let F : ℂ →ₐ[ℝ] End ℝ V := Complex.lift ⟨I, LinearMap.ext fun v => by simpa using hI v⟩
  let _ : Module ℂ V := Module.compHom V F.toRingHom
  have hs (z : ℂ) (v : V) : z • v = z.re • v + z.im • I v := by
    change F z v = _
    simp [F, Complex.liftAux_apply]
  have : IsScalarTower ℝ ℂ V := ⟨fun r z v => by simp [hs, smul_smul]⟩
  have : Module.Finite ℂ V := Module.Finite.right ℝ ℂ V
  refine ⟨_, (Complex.basisOneI.smulTower (finBasis ℂ V)).reindex
    ((Equiv.prodComm _ _).trans finProdFinEquiv), fun a => ?_⟩
  simp [part, Basis.smulTower_apply, hs]

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {hD : IsLinearMap ℝ fun u : U0 => D u} {T0 : Submodule ℝ T}
  {p q : ℕ}

/-- The generator of two bases is not zero. -/
theorem gen_ne_zero (k : Basis (Fin p) ℝ (kernel hD)) (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0)) :
    gen k c ≠ 0 := one_smul ℝ (gen k c) ▸ smul_gen_ne_zero k c one_ne_zero

/-- A framing that splits off the kernel and the cokernel for the bases `k` and `c` induces the
orientation `k₁ ∧ ⋯ ∧ kₚ ⊗ (c₁ ∧ ⋯ ∧ c_q)^*`. -/
theorem isInducedBy_split {k : Basis (Fin p) ℝ (kernel hD)}
    {c : Basis (Fin q) ℝ (T0 ⧸ image hD T0)} {t : Fin q → T0} {Q : U →ₗ[ℝ] Fin p → ℝ}
    (h : IsSplit k c t Q) :
    IsInducedBy (border t Q : Border U T) (rayOfNeZero ℝ (gen k c) (gen_ne_zero k c)) := by
  have e1 {n : ℕ} {v : Fin n → Fin (n + 0) → ℝ} (hv : ∀ i, v i = Pi.single i 1)
      (w : Fin 0 → Fin (n + 0) → ℝ) : (Matrix.of (Fin.append v w)).det = 1 := by
    have e : Matrix.of (Fin.append v w) = 1 := by
      ext i j
      refine (congrFun ((Fin.append_left v w i).trans (hv i)) j).trans ?_
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e, Matrix.det_one]
  refine ⟨p, q, 0, fun j => t j, Q, 0, k, c, t, fun i => Pi.single i 1, Fin.elim0, Fin.elim0, rfl,
    fun i => ⟨?_, h.mk_eq i⟩, fun i => i.elim0, ?_⟩
  · simp [Pi.single_apply]
  · rw [e1 (fun _ => rfl), e1 h.apply_eq]
    simp [gen_ne_zero]

section Complex

variable {J : U → U} {JT : T → T} {Q0 : Set (U → ℝ)} {f : Border U T} {I : U0 →ₗ[ℝ] U0}
  {K : T0 →ₗ[ℝ] T0} {K' : T →ₗ[ℝ] T}

/-- Coordinates of a complex basis of the kernel extend to complex linear equations. -/
private theorem exists_complexEquations {k : Basis (Fin (p * 2)) ℝ (kernel hD)}
    (hI : ∀ u, I (I u) = -u) (hk : ∀ a, I (k (part a 0)) = k (part a 1))
    {Q₁ : U →ₗ[ℝ] Fin (p * 2) → ℝ} (h₁ : ∀ i, Q₁ (k i : U0) = Pi.single i 1) :
    ∃ Q : U →ₗ[ℝ] Fin (p * 2) → ℝ, (∀ i, Q (k i : U0) = Pi.single i 1) ∧
      ∀ (u : U0) (a : Fin p),
        Q (I u) (part a 0) = -Q u (part a 1) ∧ Q (I u) (part a 1) = Q u (part a 0) := by
  let Q₂ : U0 →ₗ[ℝ] Fin (p * 2) → ℝ := LinearMap.pi fun i => if i.modNat = 0 then
    LinearMap.proj i ∘ₗ Q₁ ∘ₗ U0.subtype else
      -(LinearMap.proj (part i.divNat 0) ∘ₗ Q₁ ∘ₗ U0.subtype ∘ₗ I)
  obtain ⟨Q, hQ⟩ := LinearMap.exists_extend Q₂
  have h0 (u : U0) (a : Fin p) : Q u (part a 0) = Q₁ u (part a 0) := by
    have h2 := congrFun (LinearMap.congr_fun hQ u) (part a 0)
    simpa [Q₂, modNat_part] using h2
  have h1 (u : U0) (a : Fin p) : Q u (part a 1) = -Q₁ (I u) (part a 0) := by
    have h2 := congrFun (LinearMap.congr_fun hQ u) (part a 1)
    simpa [Q₂, modNat_part, divNat_part] using h2
  refine ⟨Q, fun i => funext fun l => ?_, fun u a => ⟨?_, ?_⟩⟩
  · have hp (a b : Fin p) (x y : Fin 2) : part a x = part b y ↔ a = b ∧ x = y :=
      finProdFinEquiv.injective.eq_iff.trans Prod.mk_inj
    have h3 (b : Fin p) : I (k (part b 1)) = -k (part b 0) := by rw [← hk, hI]
    obtain ⟨⟨a, x⟩, rfl⟩ := finProdFinEquiv.surjective l
    obtain ⟨⟨b, y⟩, rfl⟩ := finProdFinEquiv.surjective i
    fin_cases x <;> fin_cases y
    · simp [h0, h₁]
    · simp [h0, h₁]
    · simp [h1, hk, h₁, hp]
    · simp [h1, h3, h₁, Pi.single_apply, hp]
  · rw [h1, h0, neg_neg]
  · rw [h1, h0, hI]
    simp

/-- A complex framing induces the orientation that complex bases of the kernel and of the cokernel
give. -/
private theorem isInducedBy_complexBases (hJ : ∀ u : U0, J u = I u) (hJT : ∀ x : T0, JT x = K x)
    (hI : ∀ u, I (I u) = -u) (hK : ∀ x, K (K x) = -x) (hK' : ∀ x : T0, K' x = K x)
    (hcomm : ∀ u ∈ U0, D (J u) = K' (D u)) (hf : f.IsComplexFraming D J JT U0 T0 Q0)
    {k : Basis (Fin (p * 2)) ℝ (kernel hD)} {c : Basis (Fin (q * 2)) ℝ (T0 ⧸ image hD T0)}
    {t : Fin q → T0} (hk : ∀ a, I (k (part a 0)) = k (part a 1))
    (hc : ∀ a, c (part a 0) = Submodule.Quotient.mk (t a) ∧
      c (part a 1) = Submodule.Quotient.mk (K (t a))) :
    IsInducedBy f (rayOfNeZero ℝ (gen k c) (gen_ne_zero k c)) := by
  obtain ⟨-, Q₁, -, h₁⟩ := exists_isSplit k c
  obtain ⟨Q, h2, h3⟩ := exists_complexEquations hI hk h₁
  let t' (i : Fin (q * 2)) : T0 := if i.modNat = 0 then t i.divNat else K (t i.divNat)
  have hs : IsSplit k c t' Q := ⟨fun i => ?_, h2⟩
  · -- the two framings are complex for the extended structure
    have hf' : f.IsFraming D U0 T0 Set.univ ∧ f.IsComplexFraming D J K' U0 T0 Set.univ := by
      obtain ⟨k, l, ψ, Q, M, rfl, hQ, hf, hψ⟩ :=
        FloerAnalysis.Orientation.exists_eq_ofComplex hf
      have hf' : (Border.ofComplex JT k l ψ Q M).IsFraming D U0 T0 Set.univ :=
        ⟨hf.1, fun _ => trivial, hf.2.2⟩
      refine ⟨hf', k, l, ψ, Q, M, ?_, hQ, hf'⟩
      have e (j : Fin k) : JT (ψ j) = K' (ψ j) :=
        (hJT ⟨ψ j, (hψ j).1⟩).trans (hK' ⟨ψ j, (hψ j).1⟩).symm
      simp only [Border.ofComplex, e]
      rfl
    have hg : (border t' Q : Border U T) = .ofComplex K' q p (fun a => t a)
        (fun u a => ⟨Q u (part a 0), Q u (part a 1)⟩) 0 := by
      have e1 (j : Fin (q * 2)) : (t' j : T) =
          if (j.modNat : ℕ) = 0 then (t j.divNat : T) else K' (t j.divNat) := by
        simp only [t', hK', Fin.ext_iff, Fin.val_zero]
        split_ifs <;> rfl
      have e2 (u : U) (i : Fin (p * 2)) : Q u i =
          if (i.modNat : ℕ) = 0 then Q u (part i.divNat 0) else Q u (part i.divNat 1) := by
        obtain ⟨⟨a, x⟩, rfl⟩ := finProdFinEquiv.surjective i
        fin_cases x <;> simp [modNat_part, divNat_part]
      simp only [border, Border.ofComplex, e1]
      refine congrArg₂ (fun Q M => (⟨q * 2, p * 2, _, Q, M⟩ : Border U T)) (funext₂ e2) ?_
      ext i j
      simp
    have hg' : (border t' Q : Border U T).IsComplexFraming D J K' U0 T0 Set.univ :=
      ⟨_, _, _, _, _, hg, fun u hu a => by
        simp [Complex.ext_iff, hJ ⟨u, hu⟩, h3 ⟨u, hu⟩ a], isFraming_split hs⟩
    rw [← one_smul ℤˣ (rayOfNeZero ℝ _ _), isInducedBy_smul_iff (isFraming_split hs) hf'.1
      (isInducedBy_split hs)]
    exact FarFloer.Taubes.relSign_eq_one_of_isComplexFraming_of_mem hD
      (fun u hu => hJ ⟨u, hu⟩ ▸ (I ⟨u, hu⟩).2)
      hcomm (fun x hx => hK' ⟨x, hx⟩ ▸ (K ⟨x, hx⟩).2)
      (fun x hx => by rw [hK' ⟨x, hx⟩, hK', hK]; rfl) hg' hf'.2
      ((isFraming_split hs).index_eq hD hf'.1)
  · obtain ⟨⟨a, x⟩, rfl⟩ := finProdFinEquiv.surjective i
    fin_cases x
    · simpa [t', modNat_part, divNat_part] using (hc a).1.symm
    · simpa [t', modNat_part, divNat_part] using (hc a).2.symm

variable (I K) in
/-- The orientation `o` of the determinant line of `D` is *the complex one*, for the complex
structures `I` of the unknowns and `K` of the right-hand sides: it is the ray of
`k₁ ∧ I k₁ ∧ ⋯ ∧ kₚ ∧ I kₚ ⊗ (c₁ ∧ K c₁ ∧ ⋯ ∧ c_q ∧ K c_q)^*` for a complex basis `k₁, …, kₚ` of the
kernel and a complex basis `c₁, …, c_q` of the cokernel, represented by the vectors `t`. -/
def IsComplexOrientation (o : Ray ℝ (Line hD T0)) : Prop :=
  ∃ (p q : ℕ) (k : Basis (Fin (p * 2)) ℝ (kernel hD)) (t : Fin q → T0)
    (c : Basis (Fin (q * 2)) ℝ (T0 ⧸ image hD T0)), (∀ a, I (k (part a 0)) = k (part a 1)) ∧
      (∀ a, c (part a 0) = Submodule.Quotient.mk (t a) ∧
        c (part a 1) = Submodule.Quotient.mk (K (t a))) ∧
      o = rayOfNeZero ℝ (gen k c) (gen_ne_zero k c)

/-- **A complex framing induces the complex orientation**, and no other, if `D` is complex linear
for a linear map `K'` that extends the complex structure of `T0`. -/
theorem isInducedBy_iff_isComplexOrientation (hJ : ∀ u : U0, J u = I u)
    (hJT : ∀ x : T0, JT x = K x) (hI : ∀ u, I (I u) = -u) (hK : ∀ x, K (K x) = -x)
    (hK' : ∀ x : T0, K' x = K x) (hcomm : ∀ u ∈ U0, D (J u) = K' (D u))
    (hf : f.IsComplexFraming D J JT U0 T0 Q0) (o : Ray ℝ (Line hD T0)) :
    IsInducedBy f o ↔ IsComplexOrientation I K o := by
  have hf' : f.IsFraming D U0 T0 Q0 := by
    obtain ⟨-, -, -, -, -, -, -, hf⟩ := hf
    exact hf
  constructor
  · intro ho
    have := finite_kernel (hD := hD) hf'
    have := finite_cokernel (hD := hD) hf'
    have h2 (u : U0) : D (I u) = K' (D u) := hJ u ▸ hcomm u u.2
    have h1 (u : U0) (hu : u ∈ kernel hD) : I u ∈ kernel hD := by
      have h3 : D u = (0 : T0) := LinearMap.mem_ker.1 hu
      exact LinearMap.mem_ker.2 ((h2 u).trans (by rw [h3, hK', map_zero]; rfl))
    have h4 : image hD T0 ≤ (image hD T0).comap K := by
      rintro x ⟨u, hu⟩
      have h3 : D u = x := hu
      exact ⟨I u, (h2 u).trans (by rw [h3, hK']; rfl)⟩
    obtain ⟨p, k, hk⟩ := exists_complexBasis (I := I.restrict h1) fun u => Subtype.ext (hI u)
    obtain ⟨q, c, hc⟩ := exists_complexBasis (I := (image hD T0).mapQ _ K h4) fun x => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      simp [hK]
    choose t ht using fun a => Submodule.Quotient.mk_surjective _ (c (part a 0))
    have ht' (a : Fin q) : c (part a 1) = Submodule.Quotient.mk (K (t a)) := by
      rw [← hc, ← ht]
      rfl
    have hk' (a : Fin p) : I (k (part a 0)) = k (part a 1) := congrArg Subtype.val (hk a)
    exact ⟨p, q, k, t, c, hk', fun a => ⟨(ht a).symm, ht' a⟩, ho.unique hf'
      (isInducedBy_complexBases hJ hJT hI hK hK' hcomm hf hk' fun a => ⟨(ht a).symm, ht' a⟩)⟩
  · rintro ⟨p, q, k, t, c, hk, hc, rfl⟩
    exact isInducedBy_complexBases hJ hJT hI hK hK' hcomm hf hk hc

end Complex

end Supplements.DeterminantLine

open Supplements.DeterminantLine

/-- **A complex framing orients the determinant line by the complex structure.**  For each small
weight let `U` be the domain of the closure of `D` and `T` the space of its values.  If the closure
is complex linear for the complex structures `J` and `JT` of these spaces, then the border induces
the complex orientation of its determinant line, and no other. -/
theorem SingularInstanton.SobolevData.IsComplexFraming.eventually_isInducedBy_iff
    {S : SobolevData} {D J JT : PairPath → PairPath} {b : Border PairPath PairPath}
    (hb : S.IsComplexFraming D J JT b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (U T : Submodule ℝ SectionClass) (I : U →ₗ[ℝ] U) (K : T →ₗ[ℝ] T)
      (hD : IsLinearMap ℝ fun u : U => S.extend D ε u) (o : Ray ℝ (Line hD T)),
      (U : Set SectionClass) = S.domain D ε → (T : Set SectionClass) = S.values ε →
      (∀ u : U, mapClass J u = I u) → (∀ w : T, mapClass JT w = K w) → (∀ u, I (I u) = -u) →
      (∀ w, K (K w) = -w) → (∀ u : U, S.extend D ε (I u) = mapClass JT (S.extend D ε u)) →
        (IsInducedBy (classBorder b) o ↔ IsComplexOrientation I K o) := by
  refine hb.2.mono fun ε hb U T I K hD o hU hT hJ hJT hI hK hcomm => ?_
  rw [← hU, ← hT] at hb
  obtain ⟨K', hK'⟩ := LinearMap.exists_extend (T.subtype ∘ₗ K)
  replace hK' (w : T) : K' w = K w := LinearMap.congr_fun hK' w
  refine isInducedBy_iff_isComplexOrientation hJ hJT hI hK hK' (fun u hu => ?_) hb o
  have h1 : S.extend D ε u ∈ T := by
    rw [SobolevData.extend]
    split_ifs with h
    · exact hT.ge h.choose_spec.1.2.1
    · exact T.zero_mem
  rw [hJ ⟨u, hu⟩, hcomm, hK' ⟨_, h1⟩, ← hJT]
