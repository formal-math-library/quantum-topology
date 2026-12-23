/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.Acyclic
import Canon.Lemmas.MatrixFactorization.LocalizedCech
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Independence of the cover for perturbed Čech complexes

The homology of Oblomkov and Rozansky on the free Hilbert scheme is that of the cochains of an
affine cover with values in a factorisation tensored with a finite exterior direction, under the
Čech differential plus `D` plus corrections that raise a finite grading.  The corrections need not
be linear over the coordinate ring.  We show that such a total operator computes the same on two
covers, provided each member of either cover lies in the radical of the ideal of the null-homotopic
scalars and the members of the other cover.

The comparison is the zigzag through the union of the covers.  It is natural for every operator
preserving cycles and boundaries, so it respects the parity and all weights.

## Main definitions

* `OblomkovRozansky.CoverIndependence.Homology`: the homology of an operator cut out by a
  projection.
* `OblomkovRozansky.CoverIndependence.coverEquiv`: the homology of two covers is the same.

## Main results

* `OblomkovRozansky.CoverIndependence.exact_total`: a perturbation of an exact Čech subquotient is
  exact.
* `OblomkovRozansky.CoverIndependence.bijective_restriction`: a subcover computes the same.
* `OblomkovRozansky.CoverIndependence.coverEquiv_map`: naturality of the comparison.
-/

noncomputable section

open Finset LocalizedCech
open MatrixFactorization.Perturbation (FiniteGrading exact_of_leading)

namespace OblomkovRozansky.CoverIndependence

/-! ## The homology cut out by a projection -/

section Abstract

variable {A : Type*} [AddCommGroup A] (T : A →+ A) (p q : A →+ A)

/-- The cycles of the operator cut out by `p`. -/
def cycles : AddSubgroup A where
  carrier := {x | p x = x ∧ p (T x) = 0}
  zero_mem' := by simp
  add_mem' hx hy := ⟨by rw [map_add, hx.1, hy.1], by rw [map_add, map_add, hx.2, hy.2, add_zero]⟩
  neg_mem' hx := ⟨by rw [map_neg, hx.1], by rw [map_neg, map_neg, hx.2, neg_zero]⟩

/-- The boundaries of the operator cut out by `p`, inside its cycles. -/
def boundaries : AddSubgroup (cycles T p) where
  carrier := {x | ∃ y, p y = y ∧ p (T y) = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun {a b} ⟨y, hy, hy'⟩ ⟨z, hz, hz'⟩ =>
    ⟨y + z, by rw [map_add, hy, hz], by rw [map_add, map_add, hy', hz', AddSubgroup.coe_add]⟩
  neg_mem' := fun {a} ⟨y, hy, hy'⟩ =>
    ⟨-y, by rw [map_neg, hy], by rw [map_neg, map_neg, hy', AddSubgroup.coe_neg]⟩

/-- The homology of the operator cut out by `p`. -/
abbrev Homology : Type _ := cycles T p ⧸ boundaries T p

variable {T p q}

/-- The map on homology of an endomorphism carrying cycles to cycles and boundaries to
boundaries. -/
def homologyMap (S : A →+ A) (hS : ∀ x ∈ cycles T p, S x ∈ cycles T q)
    (hS' : ∀ y, p y = y → p (T (p (T y))) = 0 → ∃ z, q z = z ∧ q (T z) = S (p (T y))) :
    Homology T p →+ Homology T q :=
  QuotientAddGroup.map _ _
    ((S.comp (cycles T p).subtype).codRestrict (cycles T q) fun x => hS x x.2)
    fun x ⟨y, hy, hy'⟩ => by
      obtain ⟨z, hz, hz'⟩ := hS' y hy (hy' ▸ x.2.2)
      exact ⟨z, hz, by rw [hz', hy']; rfl⟩

/-- The map on homology on the class of a cycle. -/
@[simp]
theorem homologyMap_mk (S : A →+ A) (hS : ∀ x ∈ cycles T p, S x ∈ cycles T q)
    (hS' : ∀ y, p y = y → p (T (p (T y))) = 0 → ∃ z, q z = z ∧ q (T z) = S (p (T y)))
    (x : cycles T p) :
    homologyMap S hS hS' (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (⟨S x, hS x x.2⟩ : cycles T q) :=
  rfl

variable (T p q) in
/-- The projection `q` cuts out a quotient of the complex cut out by `p`. -/
structure IsQuotientProjection : Prop where
  sq : ∀ y, p y = y → p (T (p (T y))) = 0
  p_p : ∀ x, p (p x) = p x
  q_q : ∀ x, q (q x) = q x
  q_p : ∀ x, q (p x) = q x
  p_q : ∀ x, p (q x) = q x
  ker : ∀ x, p x = x → q x = 0 → q (T x) = 0

namespace IsQuotientProjection

variable (h : IsQuotientProjection T p q)
include h

/-- The differential of the quotient ignores the kernel part. -/
theorem apply_projection {x : A} (hx : p x = x) : q (T (q x)) = q (T x) := by
  have := h.ker (x - q x) (by rw [map_sub, hx, h.p_q]) (by rw [map_sub, h.q_q, sub_self])
  rwa [map_sub, map_sub, sub_eq_zero, eq_comm] at this

/-- The projection carries cycles to cycles. -/
theorem mem_cycles {x : A} (hx : x ∈ cycles T p) : q x ∈ cycles T q :=
  ⟨h.q_q x, by rw [h.apply_projection hx.1, ← h.q_p, hx.2, map_zero]⟩

/-- The projection on homology. -/
def restriction : Homology T p →+ Homology T q :=
  homologyMap q (fun _ hx => h.mem_cycles hx) fun y hy _ =>
    ⟨q y, h.q_q y, by rw [h.apply_projection hy, h.q_p]⟩

/-- The projection is bijective on homology when the kernel part is exact. -/
theorem bijective_restriction
    (hex : ∀ x, p x = x → q x = 0 → p (T x) = 0 → ∃ y, p y = y ∧ q y = 0 ∧ p (T y) = x) :
    Function.Bijective h.restriction := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H x =>
      intro hx
      rw [restriction, homologyMap_mk, QuotientAddGroup.eq_zero_iff] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      simp only at hyx
      have hpy : p y = y := by rw [← hy, h.p_q]
      obtain ⟨w, hw, -, hwx⟩ := hex ((x : A) - p (T y))
        (by rw [map_sub, x.2.1, h.p_p]) (by rw [map_sub, h.q_p, hyx, sub_self])
        (by rw [map_sub, map_sub, x.2.2, h.sq y hpy, sub_zero])
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨y + w, by rw [map_add, hpy, hw], by rw [map_add, map_add, hwx, add_sub_cancel]⟩
  · intro a
    induction a using QuotientAddGroup.induction_on with
    | H v =>
      have hpv : p (v : A) = v := by rw [← v.2.1, h.p_q]
      obtain ⟨w, hw, hw0, hwv⟩ := hex (p (T v)) (h.p_p _) (by rw [h.q_p, v.2.2]) (h.sq v hpv)
      refine ⟨QuotientAddGroup.mk ⟨(v : A) - w, by rw [map_sub, hpv, hw],
        by rw [map_sub, map_sub, hwv, sub_self]⟩, ?_⟩
      rw [restriction, homologyMap_mk]
      exact congrArg _ (Subtype.ext (by simp only; rw [map_sub, v.2.1, hw0, sub_zero]))

/-- The projection commutes on homology with an operator commuting with it. -/
theorem restriction_map (S : A →+ A) (hS : ∀ x, q (S x) = S (q x))
    (h₁ : ∀ x ∈ cycles T p, S x ∈ cycles T p)
    (h₁' : ∀ y, p y = y → p (T (p (T y))) = 0 → ∃ z, p z = z ∧ p (T z) = S (p (T y)))
    (h₂ : ∀ x ∈ cycles T q, S x ∈ cycles T q)
    (h₂' : ∀ y, q y = y → q (T (q (T y))) = 0 → ∃ z, q z = z ∧ q (T z) = S (q (T y)))
    (a : Homology T p) :
    h.restriction (homologyMap S h₁ h₁' a) = homologyMap S h₂ h₂' (h.restriction a) := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    simp only [restriction, homologyMap_mk]
    exact congrArg _ (Subtype.ext (hS x))

end IsQuotientProjection

end Abstract

/-! ## Perturbed Čech complexes -/

section Cech

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} [LinearOrder ι]
  (g : ι → R) {N : Finset ι → Type*} [∀ J, AddCommGroup (N J)] [∀ J, Module R (N J)]
  (φ : ∀ J, M →ₗ[R] N J) [∀ J, IsLocalizedModule (Submonoid.powers (∏ j ∈ J, g j)) (φ J)]

/-- A component of the image depends only on the components at subsets. -/
def IsUpper (T : (∀ J, N J) →+ ∀ J, N J) : Prop :=
  ∀ (x : ∀ J, N J) (J : Finset ι), (∀ I ⊆ J, x I = 0) → T x J = 0

omit [LinearOrder ι] in
/-- Two cochains equal at all subsets have images with the same component. -/
theorem IsUpper.congr {T : (∀ J, N J) →+ ∀ J, N J} (hT : IsUpper T) {x y : ∀ J, N J}
    {J : Finset ι} (h : ∀ I ⊆ J, x I = y I) : T x J = T y J := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  exact hT _ J fun I hI => sub_eq_zero.2 (h I hI)

/-- A finite grading of `M` by scalar-linear projections commuting with `d`. -/
structure ModuleGrading (d : Module.End R M) where
  /-- The least degree. -/
  lo : ℤ
  /-- One more than the greatest degree. -/
  hi : ℤ
  /-- The projection on degree `i`. -/
  π : ℤ → Module.End R M
  π_self : ∀ i, π i * π i = π i
  π_of_ne : ∀ {i j}, i ≠ j → π i * π j = 0
  π_eq_zero : ∀ {i}, i < lo ∨ hi ≤ i → π i = 0
  sum_π : ∑ i ∈ Finset.Ico lo hi, π i = 1
  comm : ∀ i, π i * d = d * π i

namespace ModuleGrading

variable {d : Module.End R M} (G : ModuleGrading d)

/-- The projection of a cochain on degree `i`. -/
def cochainπ (i : ℤ) : Module.End R (∀ J, N J) :=
  LinearMap.pi fun J => localEnd g φ J (G.π i) ∘ₗ LinearMap.proj J

omit [LinearOrder ι] in
/-- A component of the projection. -/
@[simp]
theorem cochainπ_apply (i : ℤ) (x : ∀ J, N J) (J : Finset ι) :
    G.cochainπ g φ i x J = localEnd g φ J (G.π i) (x J) := by
  simp [cochainπ]

omit [LinearOrder ι] in
/-- The projections of cochains are idempotent. -/
theorem cochainπ_self (i : ℤ) (x : ∀ J, N J) :
    G.cochainπ g φ i (G.cochainπ g φ i x) = G.cochainπ g φ i x := funext fun J => by
  simp [← Module.End.mul_apply, ← localEnd_mul, G.π_self i]

omit [LinearOrder ι] in
/-- The projections of cochains are orthogonal. -/
theorem cochainπ_of_ne {i j : ℤ} (h : i ≠ j) (x : ∀ J, N J) :
    G.cochainπ g φ i (G.cochainπ g φ j x) = 0 := funext fun J => by
  simp [← Module.End.mul_apply, ← localEnd_mul, G.π_of_ne h]

/-- The grading of cochains. -/
def cochainGrading : FiniteGrading (∀ J, N J) where
  lo := G.lo
  hi := G.hi
  π i := (G.cochainπ g φ i).toAddMonoidHom
  π_self := G.cochainπ_self g φ
  π_of_ne := fun h x => G.cochainπ_of_ne g φ h x
  π_eq_zero {i} hi x := funext fun J => by simp [G.π_eq_zero hi]
  sum_π x := funext fun J => by
    simp [Finset.sum_apply, ← LinearMap.sum_apply, ← map_sum, G.sum_π, localEnd_one]

/-- The Čech differential commutes with the projections of the grading. -/
theorem differential_cochainπ (i : ℤ) (x : ∀ J, N J) :
    differential g φ d (G.cochainπ g φ i x) = G.cochainπ g φ i (differential g φ d x) := by
  funext J
  simp only [cochainπ_apply, differential_apply, map_add, map_smul, map_sum,
    ← Module.End.mul_apply, ← localEnd_mul, G.comm i]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [localEnd_restrict g φ (J.erase_subset j)]

end ModuleGrading

variable {d : Module.End R M}

/-- The operator `T` is the Čech differential of `d` up to terms raising the grading. -/
structure IsPerturbation (G : ModuleGrading d) (T : (∀ J, N J) →+ ∀ J, N J) : Prop where
  upper : IsUpper T
  square : ∀ x, T (T x) = 0
  leading : ∀ i j, j ≤ i → ∀ x,
    G.cochainπ g φ j (T (G.cochainπ g φ i x)) =
      G.cochainπ g φ j (differential g φ d (G.cochainπ g φ i x))

variable {g φ} {G : ModuleGrading d} {T : (∀ J, N J) →+ ∀ J, N J}

/-- On a convex family the restricted operator squares to zero. -/
theorem IsPerturbation.proj_proj (hT : IsPerturbation g φ G T) {U : Set (Finset ι)}
    (hU : U.OrdConnected) {y : ∀ J, N J} (hy : proj (R := R) U y = y) :
    proj (R := R) U (T (proj (R := R) U (T y))) = 0 := by
  funext J
  by_cases hJ : J ∈ U
  swap
  · exact proj_apply_of_notMem hJ
  rw [proj_apply_of_mem hJ, hT.upper.congr (y := T y), hT.square]
  intro I hI
  by_cases hIU : I ∈ U
  · exact proj_apply_of_mem hIU
  · rw [proj_apply_of_notMem hIU, hT.upper y I fun K hK => ?_]
    by_cases hKU : K ∈ U
    · exact absurd (hU.out hKU hJ ⟨hK, hI⟩) hIU
    · exact proj_eq_self_iff.1 hy K hKU

/-- **A perturbation of an exact Čech subquotient is exact.** -/
theorem exact_total (hT : IsPerturbation g φ G T) {U : Set (Finset ι)} (hU : U.OrdConnected)
    (hex : ExactOn g φ d U) {x : ∀ J, N J} (hx : proj (R := R) U x = x)
    (hcycle : proj (R := R) U (T x) = 0) :
    ∃ y, proj (R := R) U y = y ∧ proj (R := R) U (T y) = x := by
  let P : (∀ J, N J) →+ ∀ J, N J := (proj (R := R) U).toAddMonoidHom
  let A : AddSubgroup (∀ J, N J) := (AddMonoidHom.id _ - P).ker
  have hA : ∀ {z}, z ∈ A ↔ P z = z := by
    intro z
    rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_eq_zero, eq_comm]
  have hPP : ∀ z, P (P z) = P z := fun z =>
    proj_eq_self_iff.2 fun J hJ => proj_apply_of_notMem hJ
  have hπP : ∀ i z, G.cochainπ g φ i (P z) = P (G.cochainπ g φ i z) := fun i z => funext fun J => by
    by_cases hJ : J ∈ U
    · simp [P, proj_apply_of_mem hJ]
    · simp [P, proj_apply_of_notMem hJ]
  let f : A →+ A := ((P.comp T).comp A.subtype).codRestrict A fun z => hA.2 (hPP _)
  let GA : FiniteGrading A :=
    { lo := G.lo
      hi := G.hi
      π := fun i => (((G.cochainπ g φ i).toAddMonoidHom).comp A.subtype).codRestrict A fun z => by
        refine hA.2 ?_
        show P (G.cochainπ g φ i z) = G.cochainπ g φ i z
        rw [← hπP, hA.1 z.2]
      π_self := fun i z => Subtype.ext ((G.cochainGrading g φ).π_self i z)
      π_of_ne := fun hij z => Subtype.ext ((G.cochainGrading g φ).π_of_ne hij z)
      π_eq_zero := fun hi z => Subtype.ext ((G.cochainGrading g φ).π_eq_zero hi z)
      sum_π := fun z => Subtype.ext <| by
        refine (map_sum A.subtype _ _).trans ?_
        exact (G.cochainGrading g φ).sum_π z }
  have hlead : ∀ i j, j ≤ i → ∀ z : A, (GA.π j (f (GA.π i z)) : ∀ J, N J) =
      P (G.cochainπ g φ j (G.cochainπ g φ i (differential g φ d z))) := fun i j hij z => by
    show G.cochainπ g φ j (P (T (G.cochainπ g φ i z))) = _
    rw [hπP, hT.leading i j hij, G.differential_cochainπ g φ]
  have hexact : Function.Exact f f := by
    refine exact_of_leading GA GA GA f f (fun z => Subtype.ext ?_) (s := 0) (t := 0)
      (fun i j hij z => Subtype.ext ?_) (fun i j hij z => Subtype.ext ?_) (fun i z hz hfz => ?_)
    · exact hT.proj_proj hU (hA.1 z.2)
    · rw [hlead i j (by omega) z, G.cochainπ_of_ne g φ (by omega : j ≠ i)]
      exact map_zero P
    · rw [hlead i j (by omega) z, G.cochainπ_of_ne g φ (by omega : j ≠ i)]
      exact map_zero P
    · have hz' : G.cochainπ g φ i (z : ∀ J, N J) = z := congrArg Subtype.val hz
      have hzU := proj_eq_self_iff.1 (hA.1 z.2)
      have h0 : P (differential g φ d z) = 0 := by
        have := hlead i i le_rfl z
        rw [hz, add_zero] at *
        rw [hfz, G.cochainπ_self g φ i, ← G.differential_cochainπ g φ i (z : ∀ J, N J), hz'] at this
        simpa using this.symm
      obtain ⟨y, hy, hyz⟩ := hex z hzU fun J hJ => by
        simpa [P, proj_apply_of_mem hJ] using congrFun h0 J
      refine ⟨GA.π i ⟨y, hA.2 (proj_eq_self_iff.2 hy)⟩, ?_, ?_⟩
      · rw [sub_zero]
        exact GA.π_self i _
      · refine Subtype.ext ?_
        rw [hlead i i le_rfl, G.cochainπ_self g φ i, ← hπP]
        refine Eq.trans ?_ hz'
        congr 1
        funext J
        by_cases hJ : J ∈ U
        · simp [P, proj_apply_of_mem hJ, hyz J hJ]
        · simp [P, proj_apply_of_notMem hJ, hzU J hJ]
  obtain ⟨y, hy⟩ := (hexact ⟨x, hA.2 hx⟩).1 (Subtype.ext hcycle)
  exact ⟨y, hA.1 y.2, congrArg Subtype.val hy⟩

/-- The projection to the cochains of the cover by the members of `I`. -/
abbrev coverProj (R : Type*) [CommRing R] {N : Finset ι → Type*} [∀ J, AddCommGroup (N J)]
    [∀ J, Module R (N J)] (I : Finset ι) : (∀ J, N J) →+ ∀ J, N J :=
  (proj (R := R) (cover I)).toAddMonoidHom

omit [LinearOrder ι] in
/-- The projection to the cochains of a cover is idempotent. -/
theorem coverProj_coverProj {I₀ I₁ : Finset ι} (h : I₀ ⊆ I₁) (x : ∀ J, N J) :
    coverProj R I₀ (coverProj R I₁ x) = coverProj R I₀ x ∧
      coverProj R I₁ (coverProj R I₀ x) = coverProj R I₀ x := by
  constructor <;> funext J
  · by_cases hJ : J ∈ cover I₀
    · simp [coverProj, proj_apply_of_mem hJ,
        proj_apply_of_mem (R := R) (x := x) (show J ∈ cover I₁ from ⟨hJ.1, hJ.2.trans h⟩)]
    · simp [coverProj, proj_apply_of_notMem hJ]
  · by_cases hJ : J ∈ cover I₁
    · simp [coverProj, proj_apply_of_mem hJ]
    · simp [coverProj, proj_apply_of_notMem hJ,
        proj_apply_of_notMem (R := R) (x := x) (show J ∉ cover I₀ from fun h' =>
          hJ ⟨h'.1, h'.2.trans h⟩)]

variable {I₀ I₁ : Finset ι}

/-- A subcover cuts out a quotient of the perturbed complex of a cover. -/
theorem isQuotientProjection (hT : IsPerturbation g φ G T) (hsub : I₀ ⊆ I₁) :
    IsQuotientProjection T (coverProj R I₁) (coverProj R I₀) where
  sq _ hy := hT.proj_proj (ordConnected_cover I₁) hy
  p_p x := (coverProj_coverProj subset_rfl x).1
  q_q x := (coverProj_coverProj subset_rfl x).1
  q_p x := (coverProj_coverProj hsub x).1
  p_q x := (coverProj_coverProj hsub x).2
  ker x hx hx0 := funext fun J => by
    by_cases hJ : J ∈ cover I₀
    swap
    · exact proj_apply_of_notMem hJ
    show proj (R := R) (cover I₀) (T x) J = 0
    rw [proj_apply_of_mem hJ]
    refine hT.upper x J fun I hI => ?_
    by_cases hIne : I.Nonempty
    · have := congrFun hx0 I
      rwa [show coverProj R I₀ x I = x I from proj_apply_of_mem ⟨hIne, hI.trans hJ.2⟩] at this
    · exact proj_eq_self_iff.1 hx I fun h => hIne h.1

variable [Fintype ι] {S : Set R}

/-- **A subcover computes the same**, if the further members lie in the radical of the ideal of
the null-homotopic scalars and the members of the subcover. -/
theorem bijective_restriction (hT : IsPerturbation g φ G T) (hd : d * d = 0)
    (hS : ∀ a ∈ S, ∃ h, d * h + h * d = a • 1) (hsub : I₀ ⊆ I₁)
    (hrad : ∀ j ∈ I₁, g j ∈ (Ideal.span (S ∪ g '' I₀)).radical) :
    Function.Bijective (isQuotientProjection hT hsub).restriction := by
  refine (isQuotientProjection hT hsub).bijective_restriction fun x hx hx0 hcycle => ?_
  set W : Set (Finset ι) := {J | J ⊆ I₁ ∧ ¬J ⊆ I₀}
  have hWmem : ∀ {J}, J ∈ cover I₁ → J ∉ cover I₀ → J ∈ W := fun h h' =>
    ⟨h.2, fun hs => h' ⟨h.1, hs⟩⟩
  have hWcover : ∀ {J}, J ∈ W → J ∈ cover I₁ ∧ J ∉ cover I₀ := fun {J} h =>
    ⟨⟨(Finset.not_subset.1 h.2).imp fun _ ha => ha.1, h.1⟩, fun h' => h.2 h'.2⟩
  have hWconv : W.OrdConnected :=
    ⟨fun _ hA _ hC _ hK => ⟨hK.2.trans hC.1, fun h => hA.2 (hK.1.trans h)⟩⟩
  have hexW : ExactOn g φ d W := by
    have := exactOn_not_subset g φ hd hS (I₀ := I₀) (B := I₁) hrad
    rwa [Finset.union_eq_right.2 hsub] at this
  have hxW : proj (R := R) W x = x := proj_eq_self_iff.2 fun J hJ => by
    by_cases hJ₁ : J ∈ cover I₁
    · have := congrFun hx0 J
      rwa [show coverProj R I₀ x J = x J from
        proj_apply_of_mem (by_contra fun h => hJ (hWmem hJ₁ h))] at this
    · exact proj_eq_self_iff.1 hx J hJ₁
  obtain ⟨y, hy, hyx⟩ := exact_total hT hWconv hexW hxW (funext fun J => by
    by_cases hJ : J ∈ W
    · rw [proj_apply_of_mem hJ]
      have := congrFun hcycle J
      rwa [show coverProj R I₁ (T x) J = T x J from proj_apply_of_mem (hWcover hJ).1] at this
    · exact proj_apply_of_notMem hJ)
  have hy₁ : ∀ J ∉ cover I₁, y J = 0 := fun J hJ =>
    proj_eq_self_iff.1 hy J fun h => hJ (hWcover h).1
  have hy₀ : coverProj R I₀ y = 0 := funext fun J => by
    by_cases hJ : J ∈ cover I₀
    · rw [show coverProj R I₀ y J = y J from proj_apply_of_mem hJ]
      exact proj_eq_self_iff.1 hy J fun h => (hWcover h).2 hJ
    · exact proj_apply_of_notMem hJ
  refine ⟨y, proj_eq_self_iff.2 hy₁, hy₀, funext fun J => ?_⟩
  by_cases hJ₁ : J ∈ cover I₁
  swap
  · rw [show coverProj R I₁ (T y) J = 0 from proj_apply_of_notMem hJ₁,
      proj_eq_self_iff.1 hx J hJ₁]
  rw [show coverProj R I₁ (T y) J = T y J from proj_apply_of_mem hJ₁]
  by_cases hJ : J ∈ W
  · rw [← hyx]
    exact (proj_apply_of_mem hJ).symm
  · rw [proj_eq_self_iff.1 hxW J hJ, hT.upper y J fun I hI => ?_]
    exact proj_eq_self_iff.1 hy I fun hIW => hJ
      (hWmem hJ₁ fun h => (hWcover hIW).2 ⟨(hWcover hIW).1.1, hI.trans h.2⟩)

variable {J₀ : Finset ι}

/-- **Two covers of the same locus compute the same**: the comparison through their union. -/
def coverEquiv (hT : IsPerturbation g φ G T) (hd : d * d = 0)
    (hS : ∀ a ∈ S, ∃ h, d * h + h * d = a • 1)
    (h₁ : ∀ j ∈ J₀, g j ∈ (Ideal.span (S ∪ g '' I₀)).radical)
    (h₂ : ∀ i ∈ I₀, g i ∈ (Ideal.span (S ∪ g '' J₀)).radical) :
    Homology T (coverProj R I₀) ≃+ Homology T (coverProj R J₀) :=
  ((AddEquiv.ofBijective _ (bijective_restriction hT hd hS
    (Finset.subset_union_left (s₁ := I₀) (s₂ := J₀)) fun _ hj =>
      (Finset.mem_union.1 hj).elim
        (fun hj => Ideal.le_radical (Ideal.subset_span (Or.inr ⟨_, hj, rfl⟩))) (h₁ _))).symm).trans
  (AddEquiv.ofBijective _ (bijective_restriction hT hd hS
    (Finset.subset_union_right (s₁ := I₀) (s₂ := J₀)) fun _ hj =>
      (Finset.mem_union.1 hj).elim (h₂ _)
        fun hj => Ideal.le_radical (Ideal.subset_span (Or.inr ⟨_, hj, rfl⟩))))

/-- The comparison commutes with every operator that preserves the cochains of each cover, their
cycles and their boundaries; parity and weight projections are examples. -/
theorem coverEquiv_map (hT : IsPerturbation g φ G T) (hd : d * d = 0)
    (hS : ∀ a ∈ S, ∃ h, d * h + h * d = a • 1)
    (h₁ : ∀ j ∈ J₀, g j ∈ (Ideal.span (S ∪ g '' I₀)).radical)
    (h₂ : ∀ i ∈ I₀, g i ∈ (Ideal.span (S ∪ g '' J₀)).radical)
    (P : (∀ J, N J) →+ ∀ J, N J) (hP : ∀ I x, coverProj R I (P x) = P (coverProj R I x))
    (hc : ∀ I : Finset ι, ∀ x ∈ cycles T (coverProj R I), P x ∈ cycles T (coverProj R I))
    (hb : ∀ (I : Finset ι) y, coverProj R I y = y →
      coverProj R I (T (coverProj R I (T y))) = 0 →
        ∃ z, coverProj R I z = z ∧ coverProj R I (T z) = P (coverProj R I (T y)))
    (a : Homology T (coverProj R I₀)) :
    coverEquiv hT hd hS h₁ h₂ (homologyMap P (hc I₀) (hb I₀) a) =
      homologyMap P (hc J₀) (hb J₀) (coverEquiv hT hd hS h₁ h₂ a) := by
  obtain ⟨b, rfl⟩ := (bijective_restriction hT hd hS
    (Finset.subset_union_left (s₁ := I₀) (s₂ := J₀)) fun _ hj =>
      (Finset.mem_union.1 hj).elim
        (fun hj => Ideal.le_radical (Ideal.subset_span (Or.inr ⟨_, hj, rfl⟩))) (h₁ _)).2 a
  rw [← (isQuotientProjection hT (Finset.subset_union_left (s₁ := I₀) (s₂ := J₀))).restriction_map P
    (hP I₀) (hc _) (hb _) (hc I₀) (hb I₀) b]
  simp only [coverEquiv, AddEquiv.trans_apply]
  rw [show ∀ (e : Homology T (coverProj R (I₀ ∪ J₀)) →+ Homology T (coverProj R I₀))
      (he : Function.Bijective e) c, (AddEquiv.ofBijective e he).symm (e c) = c from
    fun e he c => (AddEquiv.ofBijective e he).symm_apply_apply c,
    show ∀ (e : Homology T (coverProj R (I₀ ∪ J₀)) →+ Homology T (coverProj R I₀))
      (he : Function.Bijective e) c, (AddEquiv.ofBijective e he).symm (e c) = c from
    fun e he c => (AddEquiv.ofBijective e he).symm_apply_apply c]
  exact (isQuotientProjection hT (Finset.subset_union_right (s₁ := I₀) (s₂ := J₀))).restriction_map P
    (hP J₀) (hc _) (hb _) (hc J₀) (hb J₀) b

end Cech

end OblomkovRozansky.CoverIndependence
