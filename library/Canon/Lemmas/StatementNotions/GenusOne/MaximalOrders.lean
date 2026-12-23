/-
Orders that are maximal outside codimension two.
-/
import Mathlib.Algebra.Module.Lattice
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.AsSubring

/-!
# Maximal orders outside codimension two

Let `D` be a finite algebra over a normal noetherian domain `H` that acts on a vector space `V` over
the field of fractions, and let `D` contain all endomorphisms of the lattice `D v`. If `e` in `D`
fixes `v`, then the ideal `D e D` contains functions without a common zero in codimension one, up to
elements that act as zero
(`StatementNotions.GenusOne.exists_sum_mul_eq_of_height_le_one`).
-/

open Module

namespace StatementNotions.GenusOne

/-- The local rings of a normal noetherian domain at prime ideals of height at most one are
principal ideal domains. -/
private theorem isPrincipalIdealRing_of_height_le_one {H : Type*} [CommRing H] [IsDomain H]
    [IsNoetherianRing H] [IsIntegrallyClosed H] (q : Ideal H) [q.IsPrime] (hq : q.height ≤ 1)
    (A : Type*) [CommRing A] [IsDomain A] [Algebra H A] [IsLocalization.AtPrime A q] :
    IsPrincipalIdealRing A := by
  have := IsLocalization.AtPrime.isLocalRing A q
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing q.primeCompl A inferInstance
  have : IsIntegrallyClosed A :=
    isIntegrallyClosed_of_isLocalization A q.primeCompl q.primeCompl_le_nonZeroDivisors
  have : Ring.KrullDimLE 1 A := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height q A]
    exact_mod_cast hq
  have : Ring.DimensionLEOne A := ⟨fun h0 h => h.isMaximal_of_ne_bot h0⟩
  have : IsDedekindDomain A := { }
  exact .of_finite_maximals ((Set.finite_singleton (IsLocalRing.maximalIdeal A)).subset
    fun I hI => IsLocalRing.eq_maximalIdeal hI)

/-- **A maximal order outside codimension two**: let the order `D` contain all endomorphisms of the
lattice `D v`, and let `e v = v`. Then `D e D` contains functions without a common zero in
codimension one, up to elements that act as zero. -/
theorem exists_sum_mul_eq_of_height_le_one {L H D V : Type*} [Field L] [CommRing H] [IsDomain H]
    [IsNoetherianRing H] [IsIntegrallyClosed H] [Algebra H L] [IsFractionRing H L] [Ring D]
    [Algebra H D] [Module.Finite H D] [AddCommGroup V] [Module L V] [Module H V]
    [IsScalarTower H L V] [Module D V] [IsScalarTower H D V] [SMulCommClass L D V] {e : D} {v : V}
    (hev : e • v = v) (hVv : Submodule.span L (Set.range fun d : D => d • v) = ⊤)
    (hDV : ∀ g : End L V, (∀ d : D, ∃ d' : D, g (d • v) = d' • v) → ∃ d : D, ∀ w, g w = d • w)
    (q : Ideal H) [q.IsPrime] (hq : q.height ≤ 1) :
    ∃ a ∉ q, ∃ (n : ℕ) (x y : Fin n → D), ∀ w : V, a • w = (∑ i, x i * e * y i) • w := by
  let A := Localization.subalgebra.ofField L q.primeCompl q.primeCompl_le_nonZeroDivisors
  have := isPrincipalIdealRing_of_height_le_one q hq A
  obtain ⟨m, d, hd⟩ := Module.Finite.exists_fin (R := H) (M := D)
  -- the lattice `D v` at `q`, and a basis of it
  let M : Submodule A V := Submodule.span A (Set.range fun j => d j • v)
  have hA (h : H) (w : V) : algebraMap H A h • w = h • w := algebraMap_smul L h w
  have hM (c : D) : c • v ∈ M := by
    induction (hd ▸ Submodule.mem_top : c ∈ Submodule.span H (Set.range d)) using
      Submodule.span_induction with
    | mem c hc =>
      obtain ⟨j, rfl⟩ := hc
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero => simp
    | add c c' _ _ h h' => rw [add_smul]; exact add_mem h h'
    | smul h c _ hc => rw [smul_assoc, ← hA]; exact M.smul_mem _ hc
  have : Submodule.IsLattice L M := by
    refine ⟨Submodule.fg_span (Set.finite_range _), top_le_iff.1 (hVv ▸ Submodule.span_mono ?_)⟩
    rintro _ ⟨c, rfl⟩
    exact hM c
  let b := Module.finBasis A M
  let B := b.extendOfIsLattice L
  have hB (w : M) (i) : B.coord i w = b.coord i w := by
    have h1 : (B.coord i).restrictScalars A ∘ₗ M.subtype = Algebra.linearMap A L ∘ₗ b.coord i :=
      b.ext fun k => by
        change B.coord i (b k) = algebraMap A L (b.coord i (b k))
        rw [← b.extendOfIsLattice_apply L k, Basis.coord_apply, Basis.coord_apply, Basis.repr_self,
          Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
        split_ifs <;> simp
    exact LinearMap.congr_fun h1 w
  choose α hα using fun i => (Submodule.mem_span_range_iff_exists_fun A).1 (b i).2
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite q.primeCompl
    fun p : _ × _ => α p.1 p.2
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite q.primeCompl
    fun p : _ × _ => b.coord p.1 ⟨d p.2 • v, hM _⟩
  choose h hh using hs
  choose h' hh' using ht
  have hx (i) : (∑ j, h (i, j) • d j) • v = s.1 • (b i : V) := by
    rw [Finset.sum_smul, ← hα, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_assoc, ← hA, hh, Algebra.smul_def, mul_smul, hA]
  have hy (i) : ∃ y : D, ∀ w, (algebraMap H L t * B.coord i w) • v = y • w := by
    refine hDV ((algebraMap H L t • B.coord i).smulRight v) fun c => ?_
    have h1 : ∃ z, algebraMap H L t * B.coord i (c • v) = algebraMap H L z := by
      induction (hd ▸ Submodule.mem_top : c ∈ Submodule.span H (Set.range d)) using
        Submodule.span_induction with
      | mem c hc =>
        obtain ⟨j, rfl⟩ := hc
        refine ⟨h' (i, j), ?_⟩
        rw [hB ⟨_, hM _⟩]
        exact (congrArg (algebraMap A L) ((hh' (i, j)).trans (Algebra.smul_def _ _))).symm
      | zero => exact ⟨0, by simp⟩
      | add c c' _ _ h1 h2 =>
        obtain ⟨z, hz⟩ := h1
        obtain ⟨z', hz'⟩ := h2
        exact ⟨z + z', by rw [add_smul, map_add, mul_add, hz, hz', map_add]⟩
      | smul a c _ hc =>
        obtain ⟨z, hz⟩ := hc
        exact ⟨a * z, by
          rw [smul_assoc, ← algebraMap_smul L a, map_smul, smul_eq_mul, mul_left_comm, hz, map_mul]⟩
    obtain ⟨z, hz⟩ := h1
    exact ⟨algebraMap H D z, (congrArg (· • v) hz).trans
      ((algebraMap_smul L z v).trans (algebraMap_smul D z v).symm)⟩
  choose y hy using hy
  refine ⟨t * s, q.primeCompl.mul_mem t.2 s.2, _, fun i => ∑ j, h (i, j) • d j, y, fun w => ?_⟩
  have := SMulCommClass.symm L D V
  have h1 (i) : ((∑ j, h (i, j) • d j) * e * y i) • w = (t * s : H) • B.coord i w • B i := by
    rw [mul_smul, mul_smul, ← hy, smul_comm e, hev, smul_comm _ (algebraMap H L t * _), hx,
      b.extendOfIsLattice_apply L i, mul_smul, mul_smul, algebraMap_smul, smul_comm (B.coord i w)]
  rw [Finset.sum_smul, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.smul_sum]
  exact congrArg _ (B.sum_repr w).symm

end StatementNotions.GenusOne
