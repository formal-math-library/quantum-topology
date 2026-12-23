import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KoszulExact
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Excluding the rows of a regular subcolumn

Let some rows of a Koszul factorization with square zero have a regular second column, with
ideal `I`. Reducing modulo `I` the coefficients at the sets without these rows is surjective and
its kernel is acyclic; so it induces a bijection on cohomology.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

section Acyclic

variable {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {d : V →ₗ[k] V} {e : W →ₗ[k] W} {Φ : V →ₗ[k] W}

/-- Every cycle in the kernel of `Φ` is the boundary of an element of the kernel. -/
def HasAcyclicKernel (d : V →ₗ[k] V) (Φ : V →ₗ[k] W) : Prop :=
  ∀ v, d v = 0 → Φ v = 0 → ∃ u, Φ u = 0 ∧ d u = v

end Acyclic

universe u

/-- A cycle whose coefficients at the sets without the rows `e` lie in the kernel of `φ`, the
ideal of these rows' second column, is the boundary of such a chain. -/
theorem exists_boundary_of_regular_rows {N : Type*} [AddCommGroup N] [Module ℚ N] :
    ∀ {p : ℕ} {R : Type u} [CommRing R] [Algebra ℚ R] {m : ℕ} {a b : Fin m → R} {e : Fin p → Fin m},
      Function.Injective e → IsRegularColumn (b ∘ e) → ∑ i, a i * b i = 0 →
      ∀ φ : R →ₗ[ℚ] N, (∀ x, φ x = 0 ↔ x ∈ Ideal.span (Set.range (b ∘ e))) →
      ∀ v, koszulDifferential a b v = 0 → (∀ S, (∀ i, e i ∉ S) → φ (v S) = 0) →
        ∃ u, (∀ S, (∀ i, e i ∉ S) → φ (u S) = 0) ∧ koszulDifferential a b u = v := by
  intro p
  induction p with
  | zero =>
    intro R _ _ m a b e _ _ _ φ hφ v _ hv0
    refine ⟨0, fun S _ => by rw [Pi.zero_apply, map_zero], funext fun S => ?_⟩
    have h := (hφ _).1 (hv0 S fun i => i.elim0)
    rw [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot] at h
    rw [map_zero, h, Pi.zero_apply]
  | succ p ih =>
    intro R _ _ m a b e he hreg hab φ hφ v hv hv0
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := (e 0).isLt; omega⟩
    set r := e 0 with hr
    set I : Ideal R := Ideal.span {b r}
    let π : R →ₐ[ℚ] R ⧸ I := Ideal.Quotient.mkₐ ℚ I
    have hπ0 : π (b r) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    obtain ⟨lift, hlift⟩ := π.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (Ideal.Quotient.mk_surjective (I := I)))
    have hlift' : ∀ x, π (lift x) = x := fun x => LinearMap.congr_fun hlift x
    let s : RowSection π (b r) := RowSection.ofDvd lift hπ0
      (fun x y hxy => sub_eq_zero.1 (hreg.mul_zero_imp (show b r * (x - y) = 0 by
        rw [mul_sub]; exact sub_eq_zero.2 hxy)))
      hlift' fun x => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
        (show π (x - lift (π x)) = 0 by rw [map_sub, hlift', sub_self]))
    have he' : ∀ i : Fin p, ∃ i' : Fin m, r.succAbove i' = e i.succ := fun i =>
      Fin.exists_succAbove_eq (he.ne (Fin.succ_ne_zero i))
    choose e' he' using he'
    have hI : I ≤ Ideal.span (Set.range (b ∘ e)) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.subset_span ⟨0, rfl⟩
    have hker : LinearMap.ker π.toLinearMap ≤ LinearMap.ker φ := fun x hx =>
      (hφ x).2 (hI (Ideal.Quotient.eq_zero_iff_mem.1 hx))
    let φ' : R ⧸ I →ₗ[ℚ] N := φ ∘ₗ lift
    have hφπ : ∀ x, φ' (π x) = φ x := fun x => by
      refine eq_of_sub_eq_zero ?_
      rw [show φ' (π x) = φ (lift (π x)) from rfl, ← map_sub]
      exact hker (show π (lift (π x) - x) = 0 by rw [map_sub, hlift', sub_self])
    have hb' : rowRest π r b ∘ e' = fun i => π (b (e i.succ)) := funext fun i => by
      simp only [Function.comp_apply, rowRest, he']
    have hφ' : ∀ y, φ' y = 0 ↔ y ∈ Ideal.span (Set.range (rowRest π r b ∘ e')) := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      change φ' (π x) = 0 ↔ Ideal.Quotient.mk I x ∈ _
      rw [hφπ, hφ, hb']
      have hrange : Set.range (fun i : Fin p => π (b (e i.succ))) =
          Ideal.Quotient.mk I '' Set.range (fun i : Fin p => b (e i.succ)) := by
        rw [← Set.range_comp]; rfl
      rw [hrange, ← Ideal.map_span, ← Ideal.mem_comap,
        Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, show Set.range (b ∘ e) =
          insert (b r) (Set.range fun i : Fin p => b (e i.succ)) from Fin.range_cons (b r)
              _ |>.symm.trans
            (congrArg Set.range (Fin.cons_self_tail (b ∘ e))) |>.symm, Ideal.span_insert, sup_comm]
    have hab' : ∑ i, rowRest π r a i * rowRest π r b i = 0 := by
      have h := congrArg π hab
      rw [Fin.sum_univ_succAbove _ r, map_add, map_mul, hπ0, mul_zero, zero_add, map_zero,
        map_sum] at h
      simpa [rowRest, map_mul] using h
    have hd : ∀ w, koszulDifferential a b (koszulDifferential a b w) = 0 := fun w => by
      rw [koszulDifferential_sq, hab, zero_smul]
    obtain ⟨u', hu', hdu'⟩ := ih (a := rowRest π r a) (b := rowRest π r b) (e := e')
      (fun i j hij => by
        have h := congrArg r.succAbove hij
        rw [he', he'] at h
        exact Fin.succ_inj.1 (he h))
      (hb' ▸ hreg.tail) hab' φ' hφ' (rowProjection π r v)
      (by rw [← rowProjection_koszulDifferential hπ0, hv, map_zero])
      (fun S hS => by
        change φ' (π (v (withRow r S))) = 0
        rw [hφπ]
        refine hv0 _ fun i => ?_
        cases i using Fin.cases with
        | zero => exact notMem_withRow S
        | succ i => rw [← he' i, mem_withRow]; exact hS i)
    set u₁ := s.rowLift u'
    set w := v - koszulDifferential a b u₁ with hw
    have hwπ : rowProjection π r w = 0 := by
      rw [hw, map_sub, rowProjection_koszulDifferential hπ0, s.rowProjection_rowLift, hdu',
        sub_self]
    have hwd : koszulDifferential a b w = 0 := by rw [hw, map_sub, hv, hd, sub_zero]
    have hh := s.id_sub_rowInclusion_rowProjection (a := a) w
    rw [hwπ, map_zero, sub_zero, hwd, map_zero, add_zero] at hh
    refine ⟨u₁ + s.rowHomotopy w, fun S hS => ?_, ?_⟩
    · have hrS : r ∉ S := hS 0
      rw [Pi.add_apply, show u₁ S = s.rowLift u' S from rfl, s.rowLift_apply_of_notMem _ hrS,
          s.rowHomotopy_apply_of_notMem _ hrS,
        add_zero]
      change φ (lift (u' (withoutRow r S))) = 0
      exact hu' _ fun i hi => hS i.succ (by
        rw [← he' i, ← mem_withRow (r := r), withRow_withoutRow hrS] at *
        exact hi)
    · rw [map_add, ← hh, hw, add_sub_cancel]

end Canon.LinkHomology.KhovanovRozansky
