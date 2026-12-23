/-
Integral expansions: splitting an injective quasi-isomorphism of complexes of free modules over a
principal ideal domain.
-/
import Canon.Lemmas.Torsion.Bridge
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Integral expansions

Let `ι : C → C'` be a chain map of complexes of finitely generated modules over a principal ideal
domain `R` (for instance the cellular chain complexes over `ℤ` of a CW complex and of a
subdivision) which is injective in every degree and induces bijections on homology. If the
quotients `C'_i / ι(C_i)` have no torsion, the quotient complex is an acyclic complex of free
modules, so it splits: there are sequences `s_i` of vectors of `C'_i`, with `s_0` empty, such
that for every `i` the sequence

`ι(c_i) ∂(s_{i+1}) s_i`

is a basis of `C'_i`, whatever the basis `c_i` of `C_i`. Over a field such sequences make `C'` an
expansion of `C` in the sense of `Canon/Lemmas/Torsion/Expansion.lean`.

* `Torsion.relCycles`: the relative cycles of `ι`, the chains of `C'` whose boundary lies in the
  image of `ι`; `Torsion.exists_eq_map_add_d_of_mem_relCycles`: they are the sums of a chain in
  the image of `ι` and a boundary.
* `Torsion.exists_expansion_of_quasiIso`: the splitting, as bases.
* `Torsion.exists_integral_expansion`: the splitting for based complexes of free abelian groups
  that differ in one degree `k`: outside this degree the map carries the basis of `C` into the
  basis of `C'`.
* `Torsion.mem_range_of_smul_mem_range_of_map_basis`: the image of a linear map that carries a
  basis into a basis is pure.
* `Torsion.det_append_castAdd`: a block-triangular determinant.
* `Torsion.repr_addMonoidHom_apply`, `Torsion.det_addMonoidHom_comp`: an additive map that carries
  a basis over `ℤ` to a basis over a commutative ring `K` carries integral coordinates and
  determinants to their images in `K`.
* `Torsion.exists_equiv_castAdd`: a numbering of a finite set that starts with a given list.
-/

open CategoryTheory

namespace Torsion

universe u v

/-!
## Relative cycles
-/

section RelativeCycles

variable {R : Type u} [Ring R] {C C' : ChainComplex (ModuleCat.{v} R) ℕ} (ι : C ⟶ C')

/-- The relative cycles of a chain map `ι : C → C'`: the chains of `C'_i` whose boundary lies in
the image of `ι`; all chains in degree `0`. -/
def relCycles : ∀ i, Submodule R (C'.X i)
  | 0 => ⊤
  | i + 1 => (LinearMap.range (ι.f i).hom).comap (C'.d (i + 1) i).hom

theorem mem_relCycles_succ (i : ℕ) (x : C'.X (i + 1)) :
    x ∈ relCycles ι (i + 1) ↔ (C'.d (i + 1) i).hom x ∈ LinearMap.range (ι.f i).hom :=
  Iff.rfl

/-- The chains in the image of `ι` are relative cycles. -/
theorem map_mem_relCycles (i : ℕ) (u : C.X i) : (ι.f i).hom u ∈ relCycles ι i := by
  cases i with
  | zero => exact Submodule.mem_top
  | succ i =>
    rw [mem_relCycles_succ, d_f_apply]
    exact ⟨_, rfl⟩

/-- Boundaries are relative cycles. -/
theorem d_mem_relCycles (i : ℕ) (w : C'.X (i + 1)) :
    (C'.d (i + 1) i).hom w ∈ relCycles ι i := by
  cases i with
  | zero => exact Submodule.mem_top
  | succ i =>
    rw [mem_relCycles_succ]
    have h := C'.d_comp_d (i + 1 + 1) (i + 1) i
    have h2 : (C'.d (i + 1) i).hom ((C'.d (i + 1 + 1) (i + 1)).hom w) = 0 :=
      congrArg (fun φ => φ.hom w) h
    rw [h2]
    exact Submodule.zero_mem _

/-- If `ι : C → C'` is surjective on homology in degree `j`, every cycle of `C'_j` is the sum of
the image of a cycle of `C_j` and a boundary. -/
theorem exists_cycle_map_add_d (j : ℕ)
    (hsurj : Function.Surjective (HomologicalComplex.homologyMap ι j).hom) (yc : C'.cycles j) :
    ∃ (vc : C.cycles j) (w : C'.X (j + 1)),
      (C'.iCycles j).hom yc = (ι.f j).hom ((C.iCycles j).hom vc) + (C'.d (j + 1) j).hom w := by
  obtain ⟨ξ, hξ⟩ := hsurj ((C'.homologyπ j).hom yc)
  obtain ⟨vc, rfl⟩ := homologyπ_surjective C j ξ
  have h1 : (C'.homologyπ j).hom (yc - (HomologicalComplex.cyclesMap ι j).hom vc) = 0 := by
    rw [map_sub, homologyπ_cyclesMap_apply, hξ, sub_self]
  obtain ⟨w, hw⟩ := (homologyπ_eq_zero_iff C' j _).1 h1
  refine ⟨vc, w, ?_⟩
  rw [hw, map_sub, iCycles_cyclesMap_apply]
  abel

/-- If `ι : C → C'` is injective on homology in degree `j`, a cycle of `C_j` whose image is a
boundary is a boundary. -/
theorem exists_d_eq_of_map_eq_d (j : ℕ)
    (hinj : Function.Injective (HomologicalComplex.homologyMap ι j).hom) (wc : C.cycles j)
    (y : C'.X (j + 1)) (hy : (ι.f j).hom ((C.iCycles j).hom wc) = (C'.d (j + 1) j).hom y) :
    ∃ u : C.X (j + 1), (C.d (j + 1) j).hom u = (C.iCycles j).hom wc := by
  have h0 : (HomologicalComplex.homologyMap ι j).hom ((C.homologyπ j).hom wc) = 0 := by
    rw [← homologyπ_cyclesMap_apply, homologyπ_eq_zero_iff, iCycles_cyclesMap_apply, hy]
    exact ⟨y, rfl⟩
  exact (homologyπ_eq_zero_iff C j wc).1 (hinj (by rw [h0, map_zero]))

/-- **Relative acyclicity.** If `ι : C → C'` is injective in every degree and induces bijections
on homology, every relative cycle is the sum of a chain in the image of `ι` and a boundary. -/
theorem exists_eq_map_add_d_of_mem_relCycles (hinj : ∀ i, Function.Injective (ι.f i).hom)
    (hbij : ∀ i, Function.Bijective (HomologicalComplex.homologyMap ι i).hom) (i : ℕ)
    (y : C'.X i) (hy : y ∈ relCycles ι i) :
    ∃ (u : C.X i) (w : C'.X (i + 1)), y = (ι.f i).hom u + (C'.d (i + 1) i).hom w := by
  cases i with
  | zero =>
    obtain ⟨yc, rfl⟩ := exists_cycle_zero C' y
    obtain ⟨vc, w, h⟩ := exists_cycle_map_add_d ι 0 (hbij 0).2 yc
    exact ⟨_, w, h⟩
  | succ i =>
    obtain ⟨w₀, hw₀⟩ := (mem_relCycles_succ ι i y).1 hy
    -- `w₀` is a cycle of `C`
    have hcyc : ∃ wc : C.cycles i, (C.iCycles i).hom wc = w₀ := by
      cases i with
      | zero => exact exists_cycle_zero C w₀
      | succ i =>
        apply exists_cycle_of_d_eq_zero C i w₀
        apply hinj i
        rw [map_zero, ← d_f_apply, hw₀]
        have h := C'.d_comp_d (i + 1 + 1) (i + 1) i
        exact congrArg (fun φ => φ.hom y) h
    obtain ⟨wc, rfl⟩ := hcyc
    -- its image is a boundary, so it is a boundary
    obtain ⟨u, hu⟩ := exists_d_eq_of_map_eq_d ι i (hbij i).1 wc y hw₀
    -- `y - ι u` is a cycle of `C'`
    have hd : (C'.d (i + 1) i).hom (y - (ι.f (i + 1)).hom u) = 0 := by
      rw [map_sub, d_f_apply, hu, hw₀, sub_self]
    obtain ⟨yc, hyc⟩ := exists_cycle_of_d_eq_zero C' i _ hd
    obtain ⟨vc, w, hvw⟩ := exists_cycle_map_add_d ι (i + 1) (hbij (i + 1)).2 yc
    refine ⟨u + (C.iCycles (i + 1)).hom vc, w, ?_⟩
    rw [map_add, add_assoc, ← hvw, hyc]
    abel

/-- If `ι : C → C'` induces bijections on homology, is injective in the degrees below `k` and in
degree `k + 1`, and surjective in degree `k + 2`, then it is injective in degree `k`. -/
theorem injective_f_of_quasiIso
    (hbij : ∀ i, Function.Bijective (HomologicalComplex.homologyMap ι i).hom) (k : ℕ)
    (hprev : ∀ i, i < k → Function.Injective (ι.f i).hom)
    (hnext : Function.Injective (ι.f (k + 1)).hom)
    (hnext2 : Function.Surjective (ι.f (k + 1 + 1)).hom) : Function.Injective (ι.f k).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- `x` is a cycle
  have hcyc : ∃ xc : C.cycles k, (C.iCycles k).hom xc = x := by
    cases k with
    | zero => exact exists_cycle_zero C x
    | succ k =>
      apply exists_cycle_of_d_eq_zero C k x
      apply hprev k (Nat.lt_succ_self k)
      rw [map_zero, ← d_f_apply, hx, map_zero]
  obtain ⟨xc, rfl⟩ := hcyc
  -- its image is the boundary of `0`, so it is a boundary `∂ y`
  obtain ⟨y, hy⟩ := exists_d_eq_of_map_eq_d ι k (hbij k).1 xc 0 (by rw [hx, map_zero])
  -- `ι y` is a cycle, hence `ι y = ι z + ∂ (ι w)` for a cycle `z`
  have hd : (C'.d (k + 1) k).hom ((ι.f (k + 1)).hom y) = 0 := by
    rw [d_f_apply, hy, hx]
  obtain ⟨yc, hyc⟩ := exists_cycle_of_d_eq_zero C' k _ hd
  obtain ⟨zc, w', hzw⟩ := exists_cycle_map_add_d ι (k + 1) (hbij (k + 1)).2 yc
  obtain ⟨w, rfl⟩ := hnext2 w'
  have hyz : y = (C.iCycles (k + 1)).hom zc + (C.d (k + 1 + 1) (k + 1)).hom w := by
    apply hnext
    rw [map_add, ← d_f_apply, ← hzw, hyc]
  have hdd : (C.d (k + 1) k).hom ((C.d (k + 1 + 1) (k + 1)).hom w) = 0 := by
    have h := C.d_comp_d (k + 1 + 1) (k + 1) k
    exact congrArg (fun φ => φ.hom w) h
  rw [← hy, hyz, map_add, d_iCycles_apply, hdd, add_zero]

end RelativeCycles

/-!
## The splitting
-/

section Splitting

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {C C' : ChainComplex (ModuleCat.{v} R) ℕ} (ι : C ⟶ C')

omit [IsPrincipalIdealRing R] in
/-- The quotient of `C'_i` by the relative cycles is torsion-free when the boundaries with a
non-zero multiple in the image of `ι` lie in the image of `ι`. -/
theorem isTorsionFree_quotient_relCycles
    (htf : ∀ i (a : R) (x : C'.X (i + 1)), a ≠ 0 →
      a • (C'.d (i + 1) i).hom x ∈ LinearMap.range (ι.f i).hom →
      (C'.d (i + 1) i).hom x ∈ LinearMap.range (ι.f i).hom) (i : ℕ) :
    Module.IsTorsionFree R (C'.X i ⧸ relCycles ι i) := by
  refine ⟨fun r hr q₁ q₂ hq => ?_⟩
  induction q₁ using Submodule.Quotient.induction_on with | _ x₁ => ?_
  induction q₂ using Submodule.Quotient.induction_on with | _ x₂ => ?_
  have hmem : r • (x₁ - x₂) ∈ relCycles ι i := by
    rw [smul_sub, ← Submodule.Quotient.eq]
    exact hq
  rw [Submodule.Quotient.eq]
  cases i with
  | zero => exact Submodule.mem_top
  | succ i =>
    rw [mem_relCycles_succ] at hmem ⊢
    rw [map_smul] at hmem
    exact htf i r _ hr.ne_zero hmem

/-- **The integral splitting of an expansion.** Let `ι : C → C'` be a chain map of complexes of
finitely generated modules over a principal ideal domain which is injective in every degree and
induces bijections on homology, and such that the boundaries of `C'` with a non-zero multiple in
the image of `ι` lie in the image of `ι`. Then there are sequences `s_i` of vectors of `C'_i`,
with `s_0` empty, such that for every basis `c_i` of `C_i` the sequence
`ι(c_i) ∂(s_{i+1}) s_i` is a basis of `C'_i`. -/
theorem exists_expansion_of_quasiIso [∀ i, Module.Finite R (C'.X i)]
    (hinj : ∀ i, Function.Injective (ι.f i).hom)
    (hbij : ∀ i, Function.Bijective (HomologicalComplex.homologyMap ι i).hom)
    (htf : ∀ i (a : R) (x : C'.X (i + 1)), a ≠ 0 →
      a • (C'.d (i + 1) i).hom x ∈ LinearMap.range (ι.f i).hom →
      (C'.d (i + 1) i).hom x ∈ LinearMap.range (ι.f i).hom) :
    ∃ (σ : ℕ → ℕ) (s : ∀ i, Fin (σ i) → C'.X i), σ 0 = 0 ∧
      ∀ {n : ℕ → ℕ} (c : ∀ i, Module.Basis (Fin (n i)) R (C.X i)) (i : ℕ),
        LinearIndependent R (Fin.append (fun j => (ι.f i).hom (c i j))
          (Fin.append (fun j => (C'.d (i + 1) i).hom (s (i + 1) j)) (s i))) ∧
        ⊤ ≤ Submodule.span R (Set.range (Fin.append (fun j => (ι.f i).hom (c i j))
          (Fin.append (fun j => (C'.d (i + 1) i).hom (s (i + 1) j)) (s i)))) := by
  have hfree : ∀ i, Module.Free R (C'.X i ⧸ relCycles ι i) := fun i =>
    haveI := isTorsionFree_quotient_relCycles ι htf i
    inferInstance
  let σ : ℕ → ℕ := fun i => Module.finrank R (C'.X i ⧸ relCycles ι i)
  let β : ∀ i, Module.Basis (Fin (σ i)) R (C'.X i ⧸ relCycles ι i) := fun i =>
    Module.finBasis R _
  have hlift : ∀ i j, ∃ x : C'.X i, (relCycles ι i).mkQ x = β i j := fun i j =>
    Submodule.mkQ_surjective _ _
  choose s hs using hlift
  -- a chain is a combination of the `s_i` up to a relative cycle
  have hdecomp : ∀ i (x : C'.X i), ∃ g : Fin (σ i) → R, x - ∑ j, g j • s i j ∈ relCycles ι i := by
    intro i x
    refine ⟨fun j => (β i).repr ((relCycles ι i).mkQ x) j, ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, ← Submodule.mkQ_apply,
      ← Submodule.mkQ_apply, map_sum]
    simp only [map_smul, hs]
    rw [(β i).sum_repr, sub_self]
  refine ⟨σ, s, ?_, fun {n} c i => ⟨?_, ?_⟩⟩
  · have : Subsingleton (C'.X 0 ⧸ relCycles ι 0) :=
      Submodule.Quotient.subsingleton_iff.2 rfl
    exact Module.finrank_zero_of_subsingleton
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_add, Fin.sum_univ_add] at hg
    simp only [Fin.append_left, Fin.append_right] at hg
    have hA : ∑ j, g (Fin.castAdd _ j) • (ι.f i).hom (c i j) =
        (ι.f i).hom (∑ j, g (Fin.castAdd _ j) • c i j) := by
      rw [map_sum]
      simp only [map_smul]
    have hB : ∑ j, g (Fin.natAdd _ (Fin.castAdd _ j)) • (C'.d (i + 1) i).hom (s (i + 1) j) =
        (C'.d (i + 1) i).hom (∑ j, g (Fin.natAdd _ (Fin.castAdd _ j)) • s (i + 1) j) := by
      rw [map_sum]
      simp only [map_smul]
    rw [hA, hB] at hg
    -- the coefficients of `s_i` vanish
    have h1 : ∑ j, g (Fin.natAdd _ (Fin.natAdd _ j)) • β i j = 0 := by
      have h := congrArg (relCycles ι i).mkQ hg
      rw [map_add, map_add, map_zero, Submodule.mkQ_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).2 (map_mem_relCycles ι i _),
        (Submodule.Quotient.mk_eq_zero _).2 (d_mem_relCycles ι i _), zero_add, zero_add,
        map_sum] at h
      simpa only [map_smul, hs] using h
    have hγ := Fintype.linearIndependent_iff.1 (β i).linearIndependent _ h1
    simp only [hγ, zero_smul, Finset.sum_const_zero, add_zero] at hg
    -- the coefficients of `∂(s_{i+1})` vanish
    have h2 : ∑ j, g (Fin.natAdd _ (Fin.castAdd _ j)) • β (i + 1) j = 0 := by
      have hmem : ∑ j, g (Fin.natAdd _ (Fin.castAdd _ j)) • s (i + 1) j ∈ relCycles ι (i + 1) := by
        rw [mem_relCycles_succ, eq_neg_of_add_eq_zero_right hg, ← map_neg]
        exact ⟨_, rfl⟩
      have h := (Submodule.Quotient.mk_eq_zero _).2 hmem
      rw [← Submodule.mkQ_apply, map_sum] at h
      simpa only [map_smul, hs] using h
    have hβ := Fintype.linearIndependent_iff.1 (β (i + 1)).linearIndependent _ h2
    simp only [hβ, zero_smul, Finset.sum_const_zero, map_zero, add_zero] at hg
    -- the coefficients of `ι(c_i)` vanish
    have h3 : ∑ j, g (Fin.castAdd _ j) • c i j = 0 := hinj i (by rw [hg, map_zero])
    have hα := Fintype.linearIndependent_iff.1 (c i).linearIndependent _ h3
    intro j
    induction j using Fin.addCases with
    | left j => exact hα j
    | right j =>
      induction j using Fin.addCases with
      | left j => exact hβ j
      | right j => exact hγ j
  · intro x _
    set S := Submodule.span R (Set.range (Fin.append (fun j => (ι.f i).hom (c i j))
      (Fin.append (fun j => (C'.d (i + 1) i).hom (s (i + 1) j)) (s i)))) with hS
    have hSι : ∀ u : C.X i, (ι.f i).hom u ∈ S := by
      intro u
      have hu : u ∈ Submodule.span R (Set.range (c i)) := by
        rw [(c i).span_eq]
        exact Submodule.mem_top
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨j, rfl⟩ := hu
        exact Submodule.subset_span ⟨Fin.castAdd _ j, by rw [Fin.append_left]⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
      | smul a u _ hu => rw [map_smul]; exact Submodule.smul_mem _ _ hu
    have hSd : ∀ j, (C'.d (i + 1) i).hom (s (i + 1) j) ∈ S := fun j =>
      Submodule.subset_span ⟨Fin.natAdd _ (Fin.castAdd _ j), by
        rw [Fin.append_right, Fin.append_left]⟩
    have hSs : ∀ j, s i j ∈ S := fun j =>
      Submodule.subset_span ⟨Fin.natAdd _ (Fin.natAdd _ j), by
        rw [Fin.append_right, Fin.append_right]⟩
    obtain ⟨g, hg⟩ := hdecomp i x
    obtain ⟨u, w, huw⟩ := exists_eq_map_add_d_of_mem_relCycles ι hinj hbij i _ hg
    obtain ⟨g', hg'⟩ := hdecomp (i + 1) w
    obtain ⟨u', hu'⟩ := (mem_relCycles_succ ι i _).1 hg'
    have hx : x = (ι.f i).hom (u + u') + ∑ j, g' j • (C'.d (i + 1) i).hom (s (i + 1) j) +
        ∑ j, g j • s i j := by
      rw [map_add, hu', map_sub, map_sum]
      simp only [map_smul]
      rw [sub_eq_iff_eq_add] at huw
      exact huw.trans (by abel)
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hSι _)
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hSd j)))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hSs j))

end Splitting

/-!
## Pure submodules and block-triangular determinants
-/

section Pure

variable {R : Type u} [CommRing R] {M : Type*} {M' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

/-- The image of a linear map that carries a basis into a basis is pure: a vector with a non-zero
multiple in the image lies in the image. -/
theorem mem_range_of_smul_mem_range_of_map_basis [IsDomain R] {ι₁ ι₂ : Type*}
    (f : M →ₗ[R] M') (b : Module.Basis ι₁ R M) (b' : Module.Basis ι₂ R M') (φ : ι₁ → ι₂)
    (hf : ∀ j, f (b j) = b' (φ j)) {a : R} (ha : a ≠ 0) {x : M'}
    (hx : a • x ∈ LinearMap.range f) : x ∈ LinearMap.range f := by
  have hrange : LinearMap.range f = Submodule.span R (b' '' Set.range φ) := by
    rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp,
      ← Set.range_comp]
    congr 2
    funext j
    exact hf j
  rw [hrange, Module.Basis.mem_span_image] at hx ⊢
  rwa [map_smul, Finsupp.support_smul_eq ha] at hx

/-- A linear map that carries a basis injectively into a basis is injective. -/
theorem injective_of_map_basis {ι₁ ι₂ : Type*} (f : M →ₗ[R] M') (b : Module.Basis ι₁ R M)
    (b' : Module.Basis ι₂ R M') (φ : ι₁ → ι₂) (hφ : Function.Injective φ)
    (hf : ∀ j, f (b j) = b' (φ j)) : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hli : LinearIndependent R (f ∘ b) := by
    have : f ∘ b = b' ∘ φ := funext hf
    rw [this]
    exact b'.linearIndependent.comp φ hφ
  rw [← b.linearCombination_repr x, Finsupp.apply_linearCombination] at hx
  have h0 := linearIndependent_iff.1 hli _ hx
  exact b.repr.map_eq_zero_iff.1 h0

/-- A linear map that carries a basis onto a basis is surjective. -/
theorem surjective_of_map_basis {ι₁ ι₂ : Type*} (f : M →ₗ[R] M') (b : Module.Basis ι₁ R M)
    (b' : Module.Basis ι₂ R M') (φ : ι₁ → ι₂) (hφ : Function.Surjective φ)
    (hf : ∀ j, f (b j) = b' (φ j)) : Function.Surjective f := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← b'.span_eq, Submodule.span_le]
  rintro _ ⟨j', rfl⟩
  obtain ⟨j, rfl⟩ := hφ j'
  exact ⟨b j, hf j⟩

/-- **A block-triangular determinant.** For a basis `c` of `a + q` vectors and a sequence `w` of
`q` vectors, the determinant of the first `a` vectors of `c` followed by `w` is the determinant of
the coordinates of `w` along the last `q` vectors of `c`. -/
theorem det_append_castAdd {a q : ℕ} (c : Module.Basis (Fin (a + q)) R M) (w : Fin q → M) :
    c.det (Fin.append (fun j => c (Fin.castAdd q j)) w) =
      Matrix.det (Matrix.of fun i j => c.repr (w j) (Fin.natAdd a i)) := by
  have hM : c.toMatrix (Fin.append (fun j => c (Fin.castAdd q j)) w) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1
        (Matrix.of fun i j => c.repr (w j) (Fin.castAdd q i)) 0
        (Matrix.of fun i j => c.repr (w j) (Fin.natAdd a i))) := by
    ext i j
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp [Module.Basis.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
      | right j => simp [Module.Basis.toMatrix_apply]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        have hne : Fin.castAdd q j ≠ Fin.natAdd a i := fun h => by
          have := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        simp [Module.Basis.toMatrix_apply, hne]
      | right j => simp [Module.Basis.toMatrix_apply]
  rw [Module.Basis.det_apply, hM, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul]

end Pure

/-!
## Based complexes that differ in one degree
-/

section Integral

universe w

/-- **The integral splitting of a quasi-isomorphism of based complexes.** Let `κ : D → D'` be a
chain map of based complexes of free abelian groups which induces bijections on homology and
which, in every degree except `k`, carries the basis of `D` injectively into the basis of `D'`,
bijectively in the degrees above `k`. Then there are sequences `s_i` of vectors of `D'_i`, empty
for `i = 0` and for `i > k`, such that every sequence `κ(d_i) ∂(s_{i+1}) s_i` is a basis of
`D'_i`. -/
theorem exists_integral_expansion {D D' : ChainComplex (ModuleCat.{w} ℤ) ℕ} (κ : D ⟶ D')
    {N : ℕ → ℕ} (d : ∀ i, Module.Basis (Fin (N i)) ℤ (D.X i))
    {ι' : ℕ → Type*} [∀ i, Finite (ι' i)] (d' : ∀ i, Module.Basis (ι' i) ℤ (D'.X i))
    (hqi : ∀ i, Function.Bijective (HomologicalComplex.homologyMap κ i).hom)
    (k : ℕ) (u : ∀ i, i ≠ k → Fin (N i) → ι' i) (hu : ∀ i hi, Function.Injective (u i hi))
    (hκ : ∀ i hi j, (κ.f i).hom (d i j) = d' i (u i hi j))
    (hsurj : ∀ i (hi : i ≠ k), k < i → Function.Surjective (u i hi)) :
    ∃ (σ : ℕ → ℕ) (s : ∀ i, Fin (σ i) → D'.X i), σ 0 = 0 ∧ (∀ i, k < i → σ i = 0) ∧
      ∀ i, ∃ B : Module.Basis (Fin (N i + (σ (i + 1) + σ i))) ℤ (D'.X i),
        ⇑B = Fin.append (fun j => (κ.f i).hom (d i j))
          (Fin.append (fun j => (D'.d (i + 1) i).hom (s (i + 1) j)) (s i)) := by
  have hinj' : ∀ i, i ≠ k → Function.Injective (κ.f i).hom := fun i hi =>
    injective_of_map_basis (κ.f i).hom (d i) (d' i) (u i hi) (hu i hi) (hκ i hi)
  have hsurj' : ∀ i, k < i → Function.Surjective (κ.f i).hom := fun i hi =>
    surjective_of_map_basis (κ.f i).hom (d i) (d' i) (u i (ne_of_gt hi)) (hsurj i _ hi) (hκ i _)
  have hinj : ∀ i, Function.Injective (κ.f i).hom := by
    intro i
    by_cases hi : i = k
    · subst hi
      exact injective_f_of_quasiIso κ hqi i (fun j hj => hinj' j (ne_of_lt hj))
        (hinj' (i + 1) (by omega)) (hsurj' (i + 1 + 1) (by omega))
    · exact hinj' i hi
  have : ∀ i, Module.Finite ℤ (D'.X i) := fun i => Module.Finite.of_basis (d' i)
  obtain ⟨σ, s, hσ, hbasis⟩ := exists_expansion_of_quasiIso κ hinj hqi (by
    intro i a x ha hx
    by_cases hi : i = k
    · subst hi
      obtain ⟨x', rfl⟩ := hsurj' (i + 1) (Nat.lt_succ_self i) x
      rw [d_f_apply]
      exact ⟨_, rfl⟩
    · exact mem_range_of_smul_mem_range_of_map_basis (κ.f i).hom (d i) (d' i) (u i hi)
        (hκ i hi) ha hx)
  have hB : ∀ i, ∃ B : Module.Basis (Fin (N i + (σ (i + 1) + σ i))) ℤ (D'.X i),
      ⇑B = Fin.append (fun j => (κ.f i).hom (d i j))
        (Fin.append (fun j => (D'.d (i + 1) i).hom (s (i + 1) j)) (s i)) := fun i => by
    obtain ⟨hli, hsp⟩ := hbasis d i
    exact ⟨Module.Basis.mk hli hsp, Module.Basis.coe_mk hli hsp⟩
  refine ⟨σ, s, hσ, fun i hi => ?_, hB⟩
  obtain ⟨B, -⟩ := hB i
  let e : Fin (N i) ≃ ι' i := Equiv.ofBijective (u i (ne_of_gt hi)) ⟨hu i _, hsurj i _ hi⟩
  have h1 := Module.finrank_eq_card_basis B
  have h2 := Module.finrank_eq_card_basis ((d' i).reindex e.symm)
  rw [Fintype.card_fin] at h1 h2
  omega

end Integral

/-!
## Integral coordinates and numberings
-/

section Cast

/-- An additive map that carries a basis over `ℤ` to a basis over `K` carries the integral
coordinates to their images in `K`. -/
theorem repr_addMonoidHom_apply {ι M V K : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module ℤ M] [CommRing K] [AddCommGroup V] [Module K V] (b : Module.Basis ι ℤ M)
    (c : Module.Basis ι K V) (A : M →+ V) (hA : ∀ l, A (b l) = c l) (y : M) (l : ι) :
    c.repr (A y) l = ((b.repr y l : ℤ) : K) := by
  have hy : A y = ∑ l, ((b.repr y l : ℤ) : K) • c l := by
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := map_intCast_smul A ℤ K (b.repr y l) (b l)
    rw [Int.cast_id] at h
    rw [h, hA]
  rw [hy, c.repr_sum_self]

/-- An additive map that carries a basis over `ℤ` to a basis over `K` carries the integral
determinants to their images in `K`. -/
theorem det_addMonoidHom_comp {ι M V K : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
    [Module ℤ M] [CommRing K] [AddCommGroup V] [Module K V] (b : Module.Basis ι ℤ M)
    (c : Module.Basis ι K V) (A : M →+ V) (hA : ∀ l, A (b l) = c l) (v : ι → M) :
    c.det (fun j => A (v j)) = ((b.det v : ℤ) : K) := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply]
  have hM : c.toMatrix (fun j => A (v j)) = (Int.castRingHom K).mapMatrix (b.toMatrix v) := by
    ext i j
    simp [Module.Basis.toMatrix_apply, repr_addMonoidHom_apply b c A hA]
  rw [hM, ← RingHom.map_det]
  rfl

/-- A numbering of a finite set that starts with a given list without repetitions. -/
theorem exists_equiv_castAdd {α : Type*} {a q : ℕ} (g : Fin a → α) (hg : Function.Injective g)
    (e₀ : Fin (a + q) ≃ α) : ∃ e : Fin (a + q) ≃ α, ∀ j : Fin a, e (Fin.castAdd q j) = g j := by
  classical
  have : Finite α := Finite.of_equiv _ e₀
  have hg₀ : Function.Injective (fun j : Fin a => e₀ (Fin.castAdd q j)) :=
    e₀.injective.comp (Fin.castAdd_injective a q)
  let ε : {x // x ∈ Set.range (fun j : Fin a => e₀ (Fin.castAdd q j))} ≃
      {x // x ∈ Set.range g} := (Equiv.ofInjective _ hg₀).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e₀.trans ε.extendSubtype, fun j => ?_⟩
  have hmem : e₀ (Fin.castAdd q j) ∈ Set.range (fun j : Fin a => e₀ (Fin.castAdd q j)) :=
    ⟨j, rfl⟩
  rw [Equiv.trans_apply, Equiv.extendSubtype_apply_of_mem ε _ hmem]
  have h1 : (Equiv.ofInjective _ hg₀).symm ⟨e₀ (Fin.castAdd q j), hmem⟩ = j :=
    (Equiv.ofInjective _ hg₀).symm_apply_eq.2 rfl
  simp [ε, h1]

end Cast

end Torsion
