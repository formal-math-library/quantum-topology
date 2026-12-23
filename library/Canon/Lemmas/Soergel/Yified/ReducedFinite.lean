import Canon.Lemmas.Soergel.RightFreeTensor
import Canon.Lemmas.Soergel.Yified.TautologicalBasepoint
import Canon.Lemmas.Soergel.Yified.TautologicalQuotient
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Finiteness and grading of reduced homology

The Rouquier complex of a word is finitely generated over the polynomial ring acting from the
right. When the permutation is one cycle all the variables act as zero on the homology at the base
point, so over a Noetherian ring this homology is a finitely generated module of scalars. It is
the direct sum of its parts in the normalisation of Dunfield, Gukov and Rasmussen.

## Main definitions

* `Soergel.BimoduleComplex.IsRightFinite M`: `M` is finitely generated on the right.

## Main results

* `Soergel.moduleFinite_reducedHomology`, `Soergel.isInternal_reducedPiece`.
* `Soergel.isInternal_reducedPiece_pair`, `Soergel.basepointClass_mem_reducedPiece`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace Internal

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ']

/-- Collecting the summands of an internal direct sum along a map of the indices gives an
internal direct sum. -/
theorem isInternal_iSup_fiber (P : κ → Submodule k V) (h : DirectSum.IsInternal P) (g : κ → κ') :
    DirectSum.IsInternal fun y => ⨆ (x : κ) (_ : g x = y), P x := by
  refine isInternal_of_proj _ ?_ (fun y => scale P h fun x => if g x = y then 1 else 0) ?_ ?_
  · rw [eq_top_iff, ← h.submodule_iSup_eq_top]
    exact iSup_le fun x => le_trans (le_iSup₂ (f := fun z (_ : g z = g x) => P z) x rfl)
      (le_iSup (fun y => ⨆ (z : κ) (_ : g z = y), P z) (g x))
  · intro y
    have hle : (⨆ (x : κ) (_ : g x = y), P x) ≤
        LinearMap.eqLocus (scale P h fun x => if g x = y then 1 else 0) LinearMap.id :=
      iSup₂_le fun x hx v hv => by
        change scale P h _ v = v
        rw [scale_of_mem P h _ hv, if_pos hx, one_smul]
    exact fun v hv => hle hv
  · intro y y' hy
    have hle : (⨆ (x : κ) (_ : g x = y'), P x) ≤
        LinearMap.ker (scale P h fun x => if g x = y then 1 else 0) :=
      iSup₂_le fun x hx v hv => by
        rw [LinearMap.mem_ker, scale_of_mem P h _ hv, if_neg (hx.trans_ne hy.symm), zero_smul]
    exact fun v hv => hle hv

end Internal

section Finite

open BimoduleComplex

variable {k : Type} [CommRing k] [IsNoetherianRing k] {n : ℕ}

/-- A module that carries commuting operators and embeds compatibly into one finitely generated
under them has finitely generated image under every map that kills the operators. -/
theorem moduleFinite_of_comp_eq_zero {V Z H : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup Z] [Module k Z] [AddCommGroup H] [Module k H]
    (A : Fin n → Module.End k V) (hA : ∀ i j, A i ∘ₗ A j = A j ∘ₗ A i) {G : Set V}
    (hG : G.Finite)
    (hgen : ∀ P : Submodule k V, G ⊆ P → (∀ i, ∀ v ∈ P, A i v ∈ P) → P = ⊤)
    (B : Fin n → Module.End k Z) (incl : Z →ₗ[k] V) (hincl : Function.Injective incl)
    (hB : ∀ i z, incl (B i z) = A i (incl z)) (ψ : Z →ₗ[k] H) (hψ : Function.Surjective ψ)
    (h0 : ∀ i z, ψ (B i z) = 0) : Module.Finite k H := by
  let : Module (MvPolynomial (Fin n) k) V :=
    Module.compHom V (polyAct A hA).toRingHom
  have hX : ∀ (i : Fin n) (v : V), (MvPolynomial.X i : MvPolynomial (Fin n) k) • v = A i v :=
    fun i v => LinearMap.congr_fun (polyAct_X A hA i) v
  have : IsScalarTower k (MvPolynomial (Fin n) k) V := ⟨fun c p v => by
    change polyAct A hA (c • p) v = c • polyAct A hA p v
    rw [map_smul, LinearMap.smul_apply]⟩
  have : Module.Finite (MvPolynomial (Fin n) k) V := by
    refine ⟨Submodule.fg_def.mpr ⟨G, hG, ?_⟩⟩
    have h := hgen ((Submodule.span (MvPolynomial (Fin n) k) G).restrictScalars k)
      Submodule.subset_span fun i v hv => by
        rw [← hX]
        exact Submodule.smul_mem (Submodule.span (MvPolynomial (Fin n) k) G) _ hv
    exact Submodule.restrictScalars_injective k _ _
      (h.trans (Submodule.restrictScalars_top ..).symm)
  have aux : ∀ (p : MvPolynomial (Fin n) k) (z : Z),
      ∃ w, incl w = p • incl z ∧ ψ w = MvPolynomial.constantCoeff p • ψ z := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro z
      refine ⟨a • z, ?_, by rw [map_smul, MvPolynomial.constantCoeff_C]⟩
      rw [map_smul, ← mul_one (MvPolynomial.C a : MvPolynomial (Fin n) k),
        ← MvPolynomial.smul_eq_C_mul, smul_assoc, one_smul]
    | add p q hp hq =>
      intro z
      obtain ⟨w, hw, hw'⟩ := hp z
      obtain ⟨w', hv, hv'⟩ := hq z
      exact ⟨w + w', by rw [map_add, hw, hv, add_smul],
        by rw [map_add, hw', hv', map_add, add_smul]⟩
    | mul_X p i hp =>
      intro z
      obtain ⟨w, hw, hw'⟩ := hp (B i z)
      refine ⟨w, by rw [hw, mul_smul, hX, hB], ?_⟩
      rw [hw', h0, smul_zero, map_mul, MvPolynomial.constantCoeff_X, mul_zero, zero_smul]
  let Z' : Submodule (MvPolynomial (Fin n) k) V :=
    { carrier := Set.range incl
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := by
        rintro p _ ⟨z, rfl⟩
        exact ⟨_, (aux p z).choose_spec.1⟩ }
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian Z'
  refine ⟨Submodule.fg_def.mpr ⟨ψ '' (incl ⁻¹' s), ((s.finite_toSet.preimage
    hincl.injOn).image ψ), eq_top_iff.mpr fun h _ => ?_⟩⟩
  obtain ⟨z, rfl⟩ := hψ h
  suffices hz : ∀ y ∈ Submodule.span (MvPolynomial (Fin n) k) (s : Set V), ∀ z, incl z = y →
      ψ z ∈ Submodule.span k (ψ '' (incl ⁻¹' s)) from
    hz (incl z) (by rw [hs]; exact ⟨z, rfl⟩) z rfl
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    intro z hz
    exact Submodule.subset_span ⟨z, show incl z ∈ (s : Set V) from hz.symm ▸ hy, rfl⟩
  | zero =>
    intro z hz
    rw [hincl (hz.trans (map_zero incl).symm), map_zero]
    exact zero_mem _
  | add y y' hy hy' ih ih' =>
    intro z hz
    rw [hs] at hy hy'
    obtain ⟨a, ha⟩ := hy
    obtain ⟨b, hb⟩ := hy'
    rw [hincl (hz.trans (by rw [map_add, ha, hb]) : incl z = incl (a + b)), map_add]
    exact add_mem (ih a ha) (ih' b hb)
  | smul p y hy ih =>
    intro z hz
    rw [hs] at hy
    obtain ⟨a, ha⟩ := hy
    obtain ⟨w, hw, hw'⟩ := aux p a
    rw [hincl (hz.trans (by rw [hw, ha]) : incl z = incl w), hw']
    exact Submodule.smul_mem _ _ (ih a ha)

end Finite

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

/-- The complex is finitely generated as a module over the polynomial ring acting from the
right. -/
def IsRightFinite (M : BimoduleComplex k n) : Prop :=
  ∃ G : Set M.carrier, G.Finite ∧
    ∀ P : Submodule k M.carrier, G ⊆ P → (∀ i, ∀ v ∈ P, M.xr i v ∈ P) → P = ⊤

/-- The regular bimodule is generated by `1`. -/
theorem isRightFinite_regular : (regular k n).IsRightFinite := by
  refine ⟨{(1 : MvPolynomial (Fin n) k)}, Set.finite_singleton _, fun P hP hx =>
    eq_top_iff.mpr ?_⟩
  rintro (p : MvPolynomial (Fin n) k) -
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (MvPolynomial.C a : MvPolynomial (Fin n) k), ← MvPolynomial.smul_eq_C_mul]
    exact P.smul_mem a (hP rfl)
  | add p q hp hq => exact P.add_mem hp hq
  | mul_X p i hp =>
    rw [mul_comm]
    exact hx i p hp

/-- A shift of a finitely generated complex is finitely generated. -/
theorem IsRightFinite.shift {M : BimoduleComplex k n} (h : M.IsRightFinite) (a b : ℤ) :
    (M.shift a b).IsRightFinite :=
  h

/-- A cone of two finitely generated complexes is finitely generated. -/
theorem IsRightFinite.cone {A B : BimoduleComplex k n} (hA : A.IsRightFinite)
    (hB : B.IsRightFinite) (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f)
    (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) : (cone A B f hf hd).IsRightFinite := by
  obtain ⟨GA, hGA, hgA⟩ := hA
  obtain ⟨GB, hGB, hgB⟩ := hB
  refine ⟨LinearMap.inl k A.carrier B.carrier '' GA ∪ LinearMap.inr k A.carrier B.carrier '' GB,
    (hGA.image _).union (hGB.image _), fun P hP hx => eq_top_iff.mpr ?_⟩
  have h1 : P.comap (LinearMap.inl k A.carrier B.carrier) = ⊤ :=
    hgA _ (fun g hg => hP (Or.inl ⟨g, hg, rfl⟩)) fun i v hv => by
      have h := hx i _ hv
      change (A.xr i v, B.xr i 0) ∈ P at h
      rwa [map_zero] at h
  have h2 : P.comap (LinearMap.inr k A.carrier B.carrier) = ⊤ :=
    hgB _ (fun g hg => hP (Or.inr ⟨g, hg, rfl⟩)) fun i v hv => by
      have h := hx i _ hv
      change (A.xr i 0, B.xr i v) ∈ P at h
      rwa [map_zero] at h
  rintro ⟨u, v⟩ -
  have hu : LinearMap.inl k A.carrier B.carrier u ∈ P := h1.ge (Submodule.mem_top (x := u))
  have hv : LinearMap.inr k A.carrier B.carrier v ∈ P := h2.ge (Submodule.mem_top (x := v))
  have h := P.add_mem hu hv
  change (u + 0, 0 + v) ∈ P at h
  rwa [add_zero, zero_add] at h

/-- A tensor product of finitely generated complexes is finitely generated. -/
theorem IsRightFinite.tensor {M N : BimoduleComplex k n} (hM : M.IsRightFinite)
    (hN : N.IsRightFinite) : (M.tensor N).IsRightFinite := by
  obtain ⟨GM, hGM, hgM⟩ := hM
  obtain ⟨GN, hGN, hgN⟩ := hN
  refine ⟨Set.image2 (tmul M N) GM GN, hGM.image2 _ hGN, fun P hP hx => eq_top_iff.mpr ?_⟩
  have hy : ∀ g ∈ GM, ∀ y, tmul M N g y ∈ P := fun g hg y => by
    have h : P.comap (tmulₗ M N g) = ⊤ :=
      hgN _ (fun y hy => hP ⟨g, hg, y, hy, rfl⟩) fun i v hv => hx i _ hv
    exact h.ge (Submodule.mem_top (x := y))
  let Q : Submodule k M.carrier := ⨅ y, P.comap ((tmulₗ M N).flip y)
  have hQ : Q = ⊤ := by
    refine hgM Q (fun g hg => Submodule.mem_iInf _ |>.mpr fun y => hy g hg y) fun i v hv => ?_
    refine (Submodule.mem_iInf _).mpr fun y => ?_
    change tmul M N (M.xr i v) y ∈ P
    rw [xr_tmul]
    exact (Submodule.mem_iInf _).mp hv (N.xl i y)
  rintro t -
  refine tensor_induction M N (motive := fun t => t ∈ P) (fun m y => ?_)
    (fun u v hu hv => P.add_mem hu hv) t
  exact (Submodule.mem_iInf _).mp (hQ.ge (Submodule.mem_top (x := m))) y

end BimoduleComplex

open BimoduleComplex

/-- The bimodule `B i` is generated by `1 ⊗ 1` and `x ⊗ 1` for the lower variable `x`. -/
theorem isRightFinite_soergel (i : Fin (n - 1)) : (soergel k n i).IsRightFinite := by
  let R := MvPolynomial (Fin n) k
  let a : R := MvPolynomial.X (lo n i)
  let b : R := MvPolynomial.X (hi n i)
  refine ⟨{(1 : R) ⊗ₜ[invariants k n i] (1 : R), a ⊗ₜ[invariants k n i] (1 : R)},
    (Set.finite_singleton _).insert _, fun P hP hx => eq_top_iff.mpr ?_⟩
  have hr : ∀ h : R, h ⊗ₜ[invariants k n i] (1 : R) ∈ P → ∀ g : R,
      h ⊗ₜ[invariants k n i] g ∈ P := fun h hh g => by
    induction g using MvPolynomial.induction_on with
    | C c =>
      rw [← mul_one (MvPolynomial.C c : R), ← MvPolynomial.smul_eq_C_mul, TensorProduct.tmul_smul]
      exact P.smul_mem c hh
    | add p q hp hq => rw [TensorProduct.tmul_add]; exact P.add_mem hp hq
    | mul_X p j hp =>
      have hj := hx j _ hp
      change ((1 : R) ⊗ₜ[invariants k n i] (MvPolynomial.X j : R)) *
        (h ⊗ₜ[invariants k n i] p) ∈ P at hj
      rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm] at hj
  have hs : ∀ s ∈ invariants k n i, ∀ f g : R,
      (s * f) ⊗ₜ[invariants k n i] g = f ⊗ₜ[invariants k n i] (s * g) := fun s hs f g =>
    TensorProduct.smul_tmul (⟨s, hs⟩ : invariants k n i) f g
  have key : ∀ f : R, (∀ g, f ⊗ₜ[invariants k n i] g ∈ P) ∧
      ∀ g, (a * f) ⊗ₜ[invariants k n i] g ∈ P := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      refine ⟨fun g => ?_, fun g => ?_⟩
      · rw [← mul_one (MvPolynomial.C c : R), ← MvPolynomial.smul_eq_C_mul,
          ← TensorProduct.smul_tmul']
        exact P.smul_mem c (hr 1 (hP (Or.inl rfl)) g)
      · rw [mul_comm, ← MvPolynomial.smul_eq_C_mul, ← TensorProduct.smul_tmul']
        exact P.smul_mem c (hr a (hP (Or.inr rfl)) g)
    | add p q hp hq =>
      exact ⟨fun g => by rw [TensorProduct.add_tmul]; exact P.add_mem (hp.1 g) (hq.1 g),
        fun g => by rw [mul_add, TensorProduct.add_tmul]; exact P.add_mem (hp.2 g) (hq.2 g)⟩
    | mul_X p j hp =>
      have hsum := X_add_X_mem_invariants k n i
      have hprod := X_mul_X_mem_invariants k n i
      have hsq : ∀ g, (a * (a * p)) ⊗ₜ[invariants k n i] g ∈ P := fun g => by
        rw [show a * (a * p) = (a + b) * (a * p) - a * b * p by ring, TensorProduct.sub_tmul,
          hs _ hsum, hs _ hprod]
        exact P.sub_mem (hp.2 _) (hp.1 _)
      by_cases hlo : j = lo n i
      · subst hlo
        exact ⟨fun g => by rw [mul_comm]; exact hp.2 g, fun g => by
          rw [mul_comm p]; exact hsq g⟩
      by_cases hhi : j = hi n i
      · subst hhi
        refine ⟨fun g => ?_, fun g => ?_⟩
        · rw [show p * MvPolynomial.X (hi n i) = (a + b) * p - a * p by ring,
            TensorProduct.sub_tmul, hs _ hsum]
          exact P.sub_mem (hp.1 _) (hp.2 g)
        · rw [show a * (p * MvPolynomial.X (hi n i)) = a * b * p by ring, hs _ hprod]
          exact hp.1 _
      have hj := X_mem_invariants k n i j hlo hhi
      refine ⟨fun g => ?_, fun g => ?_⟩
      · rw [mul_comm, hs _ hj]
        exact hp.1 _
      · rw [show a * (p * MvPolynomial.X j) = MvPolynomial.X j * (a * p) by ring, hs _ hj]
        exact hp.2 _
  intro t _
  change MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k at t
  induction t using TensorProduct.induction_on with
  | zero => exact P.zero_mem
  | tmul f g => exact (key f).1 g
  | add u v hu hv => exact P.add_mem (hu Submodule.mem_top) (hv Submodule.mem_top)

/-- The Rouquier complex of a word is finitely generated on the right. -/
theorem isRightFinite_rouquierEH (w : List (Fin (n - 1) × Bool)) :
    (rouquierEH k n w).IsRightFinite := by
  induction w with
  | nil => exact isRightFinite_regular
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · have h : (negativeEH k n i).IsRightFinite :=
        (isRightFinite_regular.shift 1 (-1)).cone (isRightFinite_soergel i) _ _ _
      exact h.tensor ih
    · have h : (positiveEH k n i).IsRightFinite :=
        (isRightFinite_soergel i).cone (isRightFinite_regular.shift (-1) 1) _ _ _
      exact h.tensor ih

namespace TwistedAction

variable {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- For one cycle the image of a cycle under a variable is a boundary at the base point. -/
theorem mkQ_hochschildX_mem_basepointBoundaries (T : TwistedAction M σ) {S : Finset (Fin n)}
    {r : Fin n} (hS : Finset.univ.erase r ⊆ S) (hσ : ∀ i, σ.SameCycle r i) (i : Fin n)
    {v : M.HochschildTotal S}
    (hv : (LinearMap.range (hochschildX M S r)).mkQ v ∈ LinearMap.ker (basepointD M S r)) :
    (LinearMap.range (hochschildX M S r)).mkQ (hochschildX M S i v) ∈
      M.basepointBoundaries S r := by
  let Q := (LinearMap.range (hochschildX M S r)).mkQ
  have h := T.isTwistedAction_hochschild S hS
  obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp (show
    Submodule.Quotient.mk (M.hochschildDifferential S v) = 0 from LinearMap.mem_ker.mp hv)
  have hstep : ∀ j, Q (hochschildX M S j v) - Q (hochschildX M S (σ j) v) ∈
      M.basepointBoundaries S r := fun j => by
    refine ⟨Q (T.hochschildXi S j v), ?_⟩
    have hj : M.hochschildDifferential S (T.hochschildXi S j v) +
        T.hochschildXi S j (M.hochschildDifferential S v) =
        hochschildX M S j v - hochschildX M S (σ j) v := LinearMap.congr_fun (h.d_ξ j) v
    have hc : T.hochschildXi S j (hochschildX M S r w) =
        hochschildX M S r (T.hochschildXi S j w) := (LinearMap.congr_fun (h.x_ξ r j).eq w).symm
    have h0 : Q (hochschildX M S r (T.hochschildXi S j w)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩
    rw [← map_sub, ← hj, ← hw, hc, map_add, h0, add_zero]
    rfl
  have hr : Q (hochschildX M S r v) ∈ M.basepointBoundaries S r := by
    rw [show Q (hochschildX M S r v) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩]
    exact zero_mem _
  have hiff : ∀ j, Q (hochschildX M S (σ j) v) ∈ M.basepointBoundaries S r ↔
      Q (hochschildX M S j v) ∈ M.basepointBoundaries S r := fun j =>
    ⟨fun hj => by simpa using add_mem (hstep j) hj, fun hj => by simpa using sub_mem hj (hstep j)⟩
  obtain ⟨z, rfl⟩ := hσ i
  induction z with
  | zero => rwa [zpow_zero, Equiv.Perm.one_apply]
  | succ z ih => rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]; exact (hiff _).mpr ih
  | pred z ih =>
    refine (hiff _).mp ?_
    rwa [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]

/-- Over a Noetherian ring the homology at a base point of a finitely generated complex with a
twisted action of one cycle is a finite module. -/
theorem moduleFinite_basepointHomology [IsNoetherianRing k] (T : TwistedAction M σ)
    (hM : M.IsRightFinite) {S : Finset (Fin n)} {r : Fin n} (hS : Finset.univ.erase r ⊆ S)
    (hσ : ∀ i, σ.SameCycle r i) : Module.Finite k (M.BasepointHomology S r) := by
  classical
  obtain ⟨G, hG, hgen⟩ := hM
  let A : Fin n → Module.End k (M.KoszulCochains S) := fun i => M.componentwise S (M.xr i)
  let G' : Set (M.KoszulCochains S) := ⋃ I, (fun g => Pi.single I g) '' G
  have hgen' : ∀ P : Submodule k (M.KoszulCochains S), G' ⊆ P →
      (∀ i, ∀ v ∈ P, A i v ∈ P) → P = ⊤ := fun P hP hx => eq_top_iff.mpr fun φ _ => by
    rw [← Finset.univ_sum_single φ]
    refine sum_mem fun I _ => ?_
    have h : P.comap (LinearMap.single k (fun _ => M.carrier) I) = ⊤ := by
      refine hgen _ (fun g hg => hP (Set.mem_iUnion.mpr ⟨I, g, hg, rfl⟩)) fun i v hv => ?_
      have h := hx i _ hv
      have he : A i (Pi.single I v) = Pi.single I (M.xr i v) := funext fun J =>
        Pi.apply_single (fun _ => M.xr i) (fun _ => map_zero _) I v J
      change A i (Pi.single I v) ∈ P at h
      rw [he] at h
      exact h
    exact h.ge (Submodule.mem_top (x := φ I))
  let c : ↥(LinearMap.ker (M.koszulOn S)) →ₗ[k]
      M.HochschildTotal S ⧸ LinearMap.range (hochschildX M S r) :=
    (LinearMap.range (hochschildX M S r)).mkQ ∘ₗ
      ((M.koszulBoundaries S).submoduleOf (LinearMap.ker (M.koszulOn S))).mkQ
  let C : Submodule k ↥(LinearMap.ker (M.koszulOn S)) :=
    (LinearMap.ker (basepointD M S r)).comap c
  let e : ∀ i, Module.End k ↥(LinearMap.ker (M.koszulOn S)) := fun i =>
    (M.componentwise S (M.xr i)).restrict fun φ hφ => mem_stabilizer_ker
      (M.commute_componentwise_koszulOn S (xr_mem_biCentralizer M i)).eq.symm φ hφ
  have hc : ∀ i φ, c (e i φ) = (LinearMap.range (hochschildX M S r)).mkQ
      (hochschildX M S i (Submodule.Quotient.mk φ)) := fun i φ =>
    congrArg (LinearMap.range (hochschildX M S r)).mkQ
      (LinearMap.congr_fun (hochschildEnd_xr S hS T i) (Submodule.Quotient.mk φ))
  have hC : ∀ i φ, φ ∈ C → e i φ ∈ C := fun i φ hφ => by
    rw [Submodule.mem_comap, hc, LinearMap.mem_ker]
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp (show
      Submodule.Quotient.mk (M.hochschildDifferential S (Submodule.Quotient.mk φ)) = 0 from
        LinearMap.mem_ker.mp hφ)
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨hochschildX M S i w, ?_⟩
    change hochschildX M S r (hochschildX M S i w) =
      M.hochschildDifferential S (hochschildX M S i (Submodule.Quotient.mk φ))
    have h := T.isTwistedAction_hochschild S hS
    refine (LinearMap.congr_fun (h.x_x r i).eq w).trans ?_
    refine (congrArg (hochschildX M S i) hw).trans ?_
    have hd := LinearMap.congr_fun (h.x_d i).eq (Submodule.Quotient.mk φ)
    exact hd
  let ψ : ↥C →ₗ[k] M.BasepointHomology S r :=
    ((M.basepointBoundaries S r).submoduleOf (LinearMap.ker (basepointD M S r))).mkQ ∘ₗ
      c.restrict fun _ hφ => hφ
  refine moduleFinite_of_comp_eq_zero (Z := ↥C) A (fun i j => ?_) (G := G')
    (Set.finite_iUnion fun I => hG.image _) hgen'
    (fun i => (e i).restrict (hC i))
    ((LinearMap.ker (M.koszulOn S)).subtype ∘ₗ C.subtype)
    (Subtype.val_injective.comp Subtype.val_injective) (fun i z => rfl) ψ ?_ ?_
  · change M.componentwise S (M.xr i) * M.componentwise S (M.xr j) = _
    rw [← map_mul, Module.End.mul_eq_comp, M.xr_comm, ← Module.End.mul_eq_comp, map_mul]
    rfl
  · intro z
    obtain ⟨⟨q, hq⟩, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ v
    exact ⟨⟨φ, hq⟩, rfl⟩
  · intro i φ
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    change c (e i φ.1) ∈ M.basepointBoundaries S r
    rw [hc]
    exact T.mkQ_hochschildX_mem_basepointBoundaries hS hσ i φ.2

end TwistedAction

/-- Over a Noetherian ring the reduced homology of a word whose permutation is one cycle is a
finite module. -/
theorem moduleFinite_reducedHomology (k : Type) [CommRing k] [IsNoetherianRing k] (n : ℕ)
    (β : List (Fin (n - 1) × Bool)) (r : Fin n) (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk β)))⁻¹.SameCycle r i) :
    Module.Finite k (ReducedHomology k n β r) :=
  (rouquierAction k n β).moduleFinite_basepointHomology (isRightFinite_rouquierEH β)
    (Finset.Subset.refl _) hσ

/-- The reduced homology is the direct sum of its parts in the normalisation of Dunfield, Gukov
and Rasmussen. -/
theorem isInternal_reducedPiece (k : Type) [CommRing k] (n : ℕ)
    (β : List (Fin (n - 1) × Bool)) (r : Fin n) :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ => reducedPiece k n β r d.1 d.2.1 d.2.2 := by
  let e : ℤ := Multiplicative.toAdd
    (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk β)))
  have h := Internal.isInternal_iSup_fiber _
    ((rouquierEH k n β).isInternal_basepointPiece (Finset.univ.erase r) r)
    (fun d => (2 * d.2.1 - n + e + 1, d.1 + 2 * d.2.1 + n - 1, d.2.1 - d.2.2 + e))
  convert h using 1
  funext d
  refine le_antisymm ?_ ?_
  · refine iSup_le fun a => iSup_le fun j => iSup_le fun b => iSup_le fun h1 =>
      iSup_le fun h2 => iSup_le fun h3 => ?_
    exact le_iSup₂_of_le (a, j, b) (Prod.ext h1 (Prod.ext h2 h3)) le_rfl
  · refine iSup₂_le ?_
    rintro ⟨a, j, b⟩ rfl
    exact le_iSup_of_le a (le_iSup_of_le j (le_iSup_of_le b
      (le_iSup_of_le rfl (le_iSup_of_le rfl (le_iSup_of_le rfl le_rfl)))))

/-- When only even quantum degrees occur, the reduced homology is the direct sum of its parts of
quantum degree `2 (i - j)` and homological degree `2 i` or `2 i - 1`. -/
theorem isInternal_reducedPiece_pair (k : Type) [CommRing k] (n : ℕ)
    (β : List (Fin (n - 1) × Bool)) (r : Fin n)
    (hodd : ∀ a q t : ℤ, Odd q → reducedPiece k n β r a q t = ⊥) :
    DirectSum.IsInternal fun d : ℤ × ℤ × ℤ =>
      reducedPiece k n β r d.1 (2 * (d.2.1 - d.2.2)) (2 * d.2.1) ⊔
        reducedPiece k n β r d.1 (2 * (d.2.1 - d.2.2)) (2 * d.2.1 - 1) := by
  have h := Internal.isInternal_iSup_fiber _ (isInternal_reducedPiece k n β r)
    (fun d => (d.1, (d.2.2 + 1) / 2, (d.2.2 + 1) / 2 - d.2.1 / 2))
  convert h using 1
  funext d
  obtain ⟨a, i, j⟩ := d
  refine le_antisymm (sup_le ?_ ?_) (iSup₂_le ?_)
  · exact le_iSup₂_of_le (a, 2 * (i - j), 2 * i)
      (Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))) le_rfl
  · exact le_iSup₂_of_le (a, 2 * (i - j), 2 * i - 1)
      (Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))) le_rfl
  · rintro ⟨a', q, t⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, hi, hj⟩ := he
    rcases Int.even_or_odd q with ⟨m, rfl⟩ | hq
    · rcases show t = 2 * i ∨ t = 2 * i - 1 by omega with rfl | rfl
      · refine le_sup_of_le_left ?_
        rw [show m + m = 2 * (i - j) by omega]
      · refine le_sup_of_le_right ?_
        rw [show m + m = 2 * (i - j) by omega]
    · rw [hodd _ _ _ hq]
      exact bot_le

/-- The operator `F l` on reduced homology preserves the `a`-degree and raises the quantum
degree by `2 l` and the homological degree by `2`. -/
theorem basepointClass_mem_reducedPiece (k : Type) [CommRing k] (n : ℕ)
    (β : List (Fin (n - 1) × Bool)) (r : Fin n) (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk β)))⁻¹.SameCycle r i) {l : ℕ} (hl : 2 ≤ l) {a q t : ℤ}
    {z : ReducedHomology k n β r} (hz : z ∈ reducedPiece k n β r a q t) :
    (rouquierAction k n β).basepointClass r (Finset.Subset.refl _) hσ l hl z ∈
      reducedPiece k n β r a (q + 2 * l) (t + 2) := by
  suffices h : reducedPiece k n β r a q t ≤ (reducedPiece k n β r a (q + 2 * l) (t + 2)).comap
      ((rouquierAction k n β).basepointClass r (Finset.Subset.refl _) hσ l hl) from h hz
  refine iSup_le fun a' => iSup_le fun j => iSup_le fun b => iSup_le fun h1 =>
    iSup_le fun h2 => iSup_le fun h3 => fun z hz => ?_
  exact Submodule.mem_iSup_of_mem (a' + 2 * l) (Submodule.mem_iSup_of_mem j
    (Submodule.mem_iSup_of_mem (b - 2) (Submodule.mem_iSup_of_mem h1
      (Submodule.mem_iSup_of_mem (by omega) (Submodule.mem_iSup_of_mem (by omega)
        ((rouquierAction k n β).basepointClass_mem_basepointPiece (Finset.Subset.refl _) hσ hl
          hz))))))

end Soergel
