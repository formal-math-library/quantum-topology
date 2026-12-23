import Canon.Lemmas.Soergel.Rasmussen.Components
import Canon.Lemmas.Homology.PageComputation
import Canon.Lemmas.Homology.PageShift
import Canon.Lemmas.Soergel.Hochschild

/-!
# The second page of the deformed Koszul complex is the triply graded homology

For a balanced complex `M` of graded bimodules, the filtered complex
`(HomologyPlus, differentialN, filtrationN)` is filtered by twice the Hochschild degree, its
differential is the sum of a part that preserves the Hochschild degree, induced by the
differential of `M`, and of a part that raises it by one. So the term `E_2` of its spectral
sequence at the filtration degree `2 c` is the homology of the Hochschild homology of degree `c`
of the terms of `M` for the maps induced by the differential of `M`: the triply graded homology.
The terms at the odd filtration degrees vanish.

* `FilteredComplex.exists_sub_mem_boundaries_two_of_split`,
  `FilteredComplex.mem_boundaries_two_iff_of_split`: the term `E_2` of a filtered module whose
  filtration is split at one step.
* `Soergel.BimoduleComplex.nonempty_tripleHomology_equiv_page_two`: the term `E_2` at an even
  filtration degree.
* `Soergel.BimoduleComplex.subsingleton_page_of_odd`: the terms at the odd degrees vanish.
* `Soergel.BimoduleComplex.nonempty_directSum_page_two_equiv_HHH`: the sum over the filtration
  degrees of the terms `E_2` is the sum over the Hochschild degrees of the triply graded
  homology, for any shift of the index of the filtration.
-/

namespace FilteredComplex

variable {R : Type*} [Ring R] {X : Type*} [AddCommGroup X] [Module R X]

/-- Let the step `q` of the filtration of the middle term be the sum of a submodule `SB` and of
the next step, let the differential be a sum `D₀ + D₁` with `D₀` mapping `SB` into a submodule
`SC` that meets the step `q + 2` of the last term in zero, and let `D₁` and the differential on
the next step land in that step. Then every element of `Z_2^q` is, modulo the denominator of
`E_2^q`, an element of `SB` killed by `D₀`. -/
theorem exists_sub_mem_boundaries_two_of_split (D D₀ D₁ : X →ₗ[R] X) (hD : D = D₀ + D₁)
    (FA FB FC : ℤ → Submodule R X) (q : ℤ) (SB SC : Submodule R X)
    (hB : FB q ≤ SB ⊔ FB (q + 1)) (hC : Disjoint SC (FC (q + 2)))
    (hDB : FB (q + 1) ≤ (FC (q + 2)).comap D) (h₀B : SB ≤ SC.comap D₀)
    (h₁B : SB ≤ (FC (q + 2)).comap D₁) {z : X} (hz : z ∈ cycles D FB FC 2 q) :
    ∃ s ∈ SB, D₀ s = 0 ∧ z - s ∈ boundaries D D FA FB FC 2 q := by
  obtain ⟨hz1, hz2⟩ := mem_cycles.mp hz
  obtain ⟨s, hs, g, hg, rfl⟩ := Submodule.mem_sup.mp (hB hz1)
  have h1 : D₀ s ∈ FC (q + 2) := by
    have e : D₀ s = D (s + g) - D₁ s - D g := by
      rw [map_add, hD, LinearMap.add_apply]
      abel
    rw [e]
    exact sub_mem (sub_mem hz2 (h₁B hs)) (hDB hg)
  have h2 : D₀ s = 0 := (Submodule.disjoint_def.mp hC) _ (h₀B hs) h1
  refine ⟨s, hs, h2, ?_⟩
  rw [add_sub_cancel_left]
  exact mem_boundaries.mpr ⟨g, 0, hg, hDB hg, zero_mem _, by rw [map_zero]; exact zero_mem _,
    by rw [map_zero, add_zero]⟩

/-- An element of `SB` killed by `D₀` lies in `Z_2^q`. -/
theorem mem_cycles_two_of_split (D D₀ D₁ : X →ₗ[R] X) (hD : D = D₀ + D₁)
    (FB FC : ℤ → Submodule R X) (q : ℤ) (SB : Submodule R X) (hSB : SB ≤ FB q)
    (h₁B : SB ≤ (FC (q + 2)).comap D₁) {s : X} (hs : s ∈ SB) (h0 : D₀ s = 0) :
    s ∈ cycles D FB FC 2 q := by
  refine mem_cycles.mpr ⟨hSB hs, ?_⟩
  rw [hD, LinearMap.add_apply, h0, zero_add]
  exact h₁B hs

/-- In the situation of `exists_sub_mem_boundaries_two_of_split`, let moreover the step `q - 1`
of the first term be the sum of a submodule `SA`, which `D₀` maps into `SB`, and of a submodule
`GA`, and let `D₁` on `SA` and the differential on `GA` land in the step `q + 1` of the middle
term, which meets `SB` in zero. Then an element of `SB` lies in the denominator of `E_2^q`
exactly when it is the image under `D₀` of an element of `SA`. -/
theorem mem_boundaries_two_iff_of_split (D D₀ D₁ : X →ₗ[R] X) (hD : D = D₀ + D₁)
    (FA FB FC : ℤ → Submodule R X) (q : ℤ) (SA SB GA : Submodule R X)
    (hA : FA (q - 1) ≤ SA ⊔ GA) (hSA : SA ≤ FA (q - 1)) (hBdisj : Disjoint SB (FB (q + 1)))
    (hB' : FB (q + 1) ≤ FB q) (hSB : SB ≤ FB q) (hDB : FB (q + 1) ≤ (FC (q + 2)).comap D)
    (hDA : GA ≤ (FB (q + 1)).comap D) (h₀A : SA ≤ SB.comap D₀)
    (h₁A : SA ≤ (FB (q + 1)).comap D₁) {s : X} (hs : s ∈ SB) :
    s ∈ boundaries D D FA FB FC 2 q ↔ s ∈ SA.map D₀ := by
  constructor
  · intro h
    obtain ⟨a, b, ha1, -, hb1, -, rfl⟩ := mem_boundaries.mp h
    rw [show q - 2 + 1 = q - 1 by ring] at hb1
    obtain ⟨s', hs', g', hg', rfl⟩ := Submodule.mem_sup.mp (hA hb1)
    have h1 : a + D (s' + g') - D₀ s' ∈ FB (q + 1) := by
      have e : a + D (s' + g') - D₀ s' = a + D₁ s' + D g' := by
        rw [map_add, hD, LinearMap.add_apply]
        abel
      rw [e]
      exact add_mem (add_mem ha1 (h₁A hs')) (hDA hg')
    have h2 : a + D (s' + g') - D₀ s' = 0 :=
      (Submodule.disjoint_def.mp hBdisj) _ (sub_mem hs (h₀A hs')) h1
    exact ⟨s', hs', (sub_eq_zero.mp h2).symm⟩
  · rintro ⟨s', hs', rfl⟩
    refine mem_boundaries.mpr ⟨-D₁ s', s', neg_mem (h₁A hs'), hDB (neg_mem (h₁A hs')), ?_, ?_, ?_⟩
    · rw [show q - 2 + 1 = q - 1 by ring]
      exact hSA hs'
    · rw [hD, LinearMap.add_apply]
      exact add_mem (hSB (h₀A hs')) (hB' (h₁A hs'))
    · rw [hD, LinearMap.add_apply]
      abel

end FilteredComplex

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (N : ℕ)

/-- The terms `E_r` of the spectral sequence of the deformed Koszul complex vanish at the odd
filtration degrees. -/
theorem subsingleton_page_of_odd (hM : M.IsBalanced N) (tA tB tC u r c : ℤ) :
    Subsingleton (FilteredComplex.page (M.differentialN N hM) (M.differentialN N hM)
      (M.filtrationN N tA u) (M.filtrationN N tB u) (M.filtrationN N tC u) r (2 * c + 1)) :=
  FilteredComplex.subsingleton_page_of_eq_succ _ _ _ _ _ r (2 * c + 1) (by
    rw [M.filtrationN_odd N tB u c, show 2 * c + 1 + 1 = 2 * c + 2 by ring])

/-- A multiple by a sign vanishes only if the element does. -/
theorem eq_zero_of_neg_one_pow_smul_eq_zero {V : Type*} [AddCommGroup V] (m : ℕ) {v : V}
    (h : ((-1 : ℤ) ^ m) • v = 0) : v = 0 := by
  rcases Nat.even_or_odd m with hm | hm
  · rwa [hm.neg_one_pow, one_smul] at h
  · rwa [hm.neg_one_pow, neg_smul, one_smul, neg_eq_zero] at h

/-- **The second page is the triply graded homology.** For a balanced complex of graded
bimodules, the term `E_2` of the spectral sequence of the deformed Koszul complex at the
filtration degree `2 c`, the total degree `b + c` and the weight `u` is the triply graded
homology of Hochschild degree `c`, polynomial degree `u + 2 N c` and homological degree `b`. -/
theorem nonempty_tripleHomology_equiv_page_two (hM : M.IsBalanced N) {c p b u tA tB tC q : ℤ}
    (hp : p = u + 2 * (N : ℤ) * c) (hA : b - 1 + c = tA) (hB : b + c = tB) (hC : b + 1 + c = tC)
    (hq : q = 2 * c) :
    Nonempty (tripleHomology M c p b ≃ₗ[k]
      FilteredComplex.page (M.differentialN N hM) (M.differentialN N hM)
        (M.filtrationN N tA u) (M.filtrationN N tB u) (M.filtrationN N tC u) 2 q) := by
  subst hq
  have hAB : tA + 1 = tB := by omega
  have hBC : tB + 1 = tC := by omega
  set D := M.differentialN N hM with hDdef
  set D₀ := M.differentialVert with hD₀def
  set D₁ := M.differentialMinus N hM with hD₁def
  have hD : D = D₀ + D₁ := M.differentialN_eq N hM
  set FA := M.filtrationN N tA u with hFA
  set FB := M.filtrationN N tB u with hFB
  set FC := M.filtrationN N tC u with hFC
  set ιA := HomologyPlus.ofHomogeneous M c p (b - 1) with hιA
  set ιB := HomologyPlus.ofHomogeneous M c p b with hιB
  set ιC := HomologyPlus.ofHomogeneous M c p (b + 1) with hιC
  -- the structure of the filtrations at the step `2 c`
  have hBsup : FB (2 * c) ≤ LinearMap.range ιB ⊔ FB (2 * c + 1) :=
    M.filtrationN_le_sup N hp hB (by omega) (by omega)
  have hCdisj : Disjoint (LinearMap.range ιC) (FC (2 * c + 2)) :=
    M.disjoint_range_ofHomogeneous_filtrationN N hp hC (by omega)
  have hDB : FB (2 * c + 1) ≤ (FC (2 * c + 2)).comap D := by
    have h := M.differentialN_filtrationN_le N hM tB u (2 * c + 1)
    rwa [hBC, M.filtrationN_odd N tC u c] at h
  have h₀B : LinearMap.range ιB ≤ (LinearMap.range ιC).comap D₀ := by
    rintro _ ⟨x, rfl⟩
    change D₀ (ιB x) ∈ LinearMap.range ιC
    rw [hD₀def, hιB, M.differentialVert_ofHomogeneous c p b (b + 1) rfl x]
    exact Submodule.smul_of_tower_mem _ _ ⟨_, rfl⟩
  have h₁B : LinearMap.range ιB ≤ (FC (2 * c + 2)).comap D₁ := by
    rintro _ ⟨x, rfl⟩
    exact M.differentialMinus_ofHomogeneous_mem N hM hp hB hBC le_rfl x
  have hSB : LinearMap.range ιB ≤ FB (2 * c) :=
    M.range_ofHomogeneous_le_filtrationN N hp hB le_rfl
  have hAsup : FA (2 * c - 1) ≤ LinearMap.range ιA ⊔ FA (2 * c + 1) :=
    M.filtrationN_le_sup N hp hA le_rfl (by omega)
  have hSA : LinearMap.range ιA ≤ FA (2 * c - 1) :=
    M.range_ofHomogeneous_le_filtrationN N hp hA (by omega)
  have hBdisj : Disjoint (LinearMap.range ιB) (FB (2 * c + 1)) :=
    M.disjoint_range_ofHomogeneous_filtrationN N hp hB (by omega)
  have hB' : FB (2 * c + 1) ≤ FB (2 * c) := M.filtrationN_le N tB u (by omega)
  have hDA : FA (2 * c + 1) ≤ (FB (2 * c + 1)).comap D := by
    have h := M.differentialN_filtrationN_le N hM tA u (2 * c + 1)
    rwa [hAB] at h
  have h₀A : LinearMap.range ιA ≤ (LinearMap.range ιB).comap D₀ := by
    rintro _ ⟨x, rfl⟩
    change D₀ (ιA x) ∈ LinearMap.range ιB
    rw [hD₀def, hιA, M.differentialVert_ofHomogeneous c p (b - 1) b (sub_add_cancel b 1) x]
    exact Submodule.smul_of_tower_mem _ _ ⟨_, rfl⟩
  have h₁A : LinearMap.range ιA ≤ (FB (2 * c + 1)).comap D₁ := by
    rintro _ ⟨x, rfl⟩
    exact M.differentialMinus_ofHomogeneous_mem N hM hp hA hAB (by omega) x
  -- the two maps on Hochschild homology
  set vOut := hochschildHomologyMap M c p b (b + 1) rfl with hvOut
  set vIn := hochschildHomologyMap M c p (b - 1) b (sub_add_cancel b 1) with hvIn
  have hιB_inj : Function.Injective ιB := HomologyPlus.ofHomogeneous_injective M c p b
  have hιC_inj : Function.Injective ιC := HomologyPlus.ofHomogeneous_injective M c p (b + 1)
  have hD₀B : ∀ x, D₀ (ιB x) = ((-1 : ℤ) ^ c.natAbs) • ιC (vOut x) := fun x =>
    M.differentialVert_ofHomogeneous c p b (b + 1) rfl x
  have hD₀A : ∀ y, D₀ (ιA y) = ((-1 : ℤ) ^ c.natAbs) • ιB (vIn y) := fun y =>
    M.differentialVert_ofHomogeneous c p (b - 1) b (sub_add_cancel b 1) y
  have hker : ∀ x, D₀ (ιB x) = 0 ↔ vOut x = 0 := by
    intro x
    rw [hD₀B]
    constructor
    · intro h
      have h1 := eq_zero_of_neg_one_pow_smul_eq_zero _ h
      exact hιC_inj (by rw [h1, map_zero])
    · intro h
      rw [h, map_zero, smul_zero]
  -- the map from the cycles of the triply graded homology to the page
  have hcyc : ∀ x : ↥(LinearMap.ker vOut), ιB (x : hochschildHomology M c p b) ∈
      FilteredComplex.cycles D FB FC 2 (2 * c) := fun x =>
    FilteredComplex.mem_cycles_two_of_split D D₀ D₁ hD FB FC (2 * c) _ hSB h₁B ⟨_, rfl⟩
      ((hker _).mpr (LinearMap.mem_ker.mp x.2))
  let Ψ₀ : ↥(LinearMap.ker vOut) →ₗ[k] ↥(FilteredComplex.cycles D FB FC 2 (2 * c)) :=
    LinearMap.codRestrict _ (ιB ∘ₗ (LinearMap.ker vOut).subtype) hcyc
  let Ψ : ↥(LinearMap.ker vOut) →ₗ[k] FilteredComplex.page D D FA FB FC 2 (2 * c) :=
    Submodule.mkQ _ ∘ₗ Ψ₀
  have hΨsurj : Function.Surjective Ψ := by
    intro y
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨s, ⟨x, rfl⟩, hs0, hsub⟩ :=
      FilteredComplex.exists_sub_mem_boundaries_two_of_split D D₀ D₁ hD FA FB FC (2 * c) _ _
        hBsup hCdisj hDB h₀B h₁B hz
    refine ⟨⟨x, LinearMap.mem_ker.mpr ((hker x).mp hs0)⟩, ?_⟩
    refine (Submodule.Quotient.eq _).mpr ?_
    change ιB x - z ∈ FilteredComplex.boundaries D D FA FB FC 2 (2 * c)
    have := neg_mem hsub
    rwa [neg_sub] at this
  have hΨker : LinearMap.ker Ψ = (LinearMap.range vIn).submoduleOf (LinearMap.ker vOut) := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (Ψ₀ ⟨x, hx⟩) = 0 ↔ x ∈ LinearMap.range vIn
    rw [Submodule.Quotient.mk_eq_zero]
    change ιB x ∈ FilteredComplex.boundaries D D FA FB FC 2 (2 * c) ↔ _
    rw [FilteredComplex.mem_boundaries_two_iff_of_split D D₀ D₁ hD FA FB FC (2 * c) _ _ _ hAsup
      hSA hBdisj hB' hSB hDB hDA h₀A h₁A ⟨x, rfl⟩]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, hy⟩
      rw [hD₀A, ← map_zsmul, ← map_zsmul] at hy
      exact ⟨_, hιB_inj hy⟩
    · rintro ⟨y, rfl⟩
      refine ⟨ιA (((-1 : ℤ) ^ c.natAbs) • y), ⟨_, rfl⟩, ?_⟩
      rw [hD₀A, map_zsmul, map_zsmul, smul_smul, ← mul_pow]
      simp
  exact ⟨(Submodule.quotEquivOfEq _ _ hΨker.symm).trans (Ψ.quotKerEquivOfSurjective hΨsurj)⟩

/-- The term `E_2` at an even filtration degree as triply graded homology in the form defined
from Hochschild cohomology: the class of internal degree `a`, Hochschild degree `h` and
homological degree `b` sits at the filtration degree `2 (n - h)`, the total degree `b + n - h`
and the weight `a + 2 h - 2 N (n - h)`. -/
theorem nonempty_HHH_equiv_page_two (hM : M.IsBalanced N) {a h b u tA tB tC q : ℤ}
    (ha : a + 2 * h = u + 2 * (N : ℤ) * ((n : ℤ) - h)) (hA : tA + 1 = tB) (hC : tB + 1 = tC)
    (hb : b + ((n : ℤ) - h) = tB) (hq : q = 2 * ((n : ℤ) - h)) :
    Nonempty (HHH M a h b ≃ₗ[k]
      FilteredComplex.page (M.differentialN N hM) (M.differentialN N hM)
        (M.filtrationN N tA u) (M.filtrationN N tB u) (M.filtrationN N tC u) 2 q) := by
  obtain ⟨e⟩ := M.nonempty_tripleHomology_equiv_page_two N hM (c := (n : ℤ) - h)
    (p := a + 2 * h) (b := b) (u := u) (tA := tA) (tB := tB) (tC := tC) (q := q) ha (by omega)
    hb (by omega) hq
  exact ⟨(HHH.equivTripleHomology M a h b).trans e⟩

/-- The term `E_r^p` of the deformed Koszul complex for the filtrations reindexed by a shift
`s`. -/
abbrev shiftedPage (hM : M.IsBalanced N) (tA tB tC u s r p : ℤ) : Type :=
  FilteredComplex.page (M.differentialN N hM) (M.differentialN N hM)
    (fun q => M.filtrationN N tA u (q + s)) (fun q => M.filtrationN N tB u (q + s))
    (fun q => M.filtrationN N tC u (q + s)) r p

/-- **The second page is the triply graded homology.** For a balanced complex of graded
bimodules over the polynomial ring in `n` variables, the direct sum over the filtration degrees
of the terms `E_2` of the spectral sequence of the deformed Koszul complex, at the total degree
`tB` and the weight `u`, is the direct sum over the Hochschild degrees `h` of the triply graded
homology groups of internal degree `a h` and homological degree `b h`, where
`a h + 2 h = u + 2 N (n - h)` and `b h + n - h = tB`. The index of the filtration may be
shifted by any integer `s`. -/
theorem nonempty_directSum_page_two_equiv_HHH (hM : M.IsBalanced N) (tA tB tC u s : ℤ)
    (hA : tA + 1 = tB) (hC : tB + 1 = tC) (a b : ℤ → ℤ)
    (ha : ∀ h, a h + 2 * h = u + 2 * (N : ℤ) * ((n : ℤ) - h))
    (hb : ∀ h, b h + ((n : ℤ) - h) = tB) :
    Nonempty ((DirectSum ℤ fun p => M.shiftedPage N hM tA tB tC u s 2 p) ≃ₗ[k]
      DirectSum ℤ fun h => HHH M (a h) h (b h)) := by
  classical
  let φ : ℤ → ℤ := fun h => 2 * ((n : ℤ) - h) - s
  have hφ : Function.Injective φ := fun h h' hh => by
    simp only [φ] at hh
    omega
  have hsub : ∀ p, p ∉ Set.range φ → Subsingleton (M.shiftedPage N hM tA tB tC u s 2 p) := by
    intro p hp
    obtain ⟨e⟩ := FilteredComplex.nonempty_page_shift_equiv (M.differentialN N hM)
      (M.differentialN N hM) (M.filtrationN N tA u) (M.filtrationN N tB u)
      (M.filtrationN N tC u) s 2 p
    have hodd : ∃ c, p + s = 2 * c + 1 := by
      rcases Int.even_or_odd' (p + s) with ⟨c, hc | hc⟩
      · exact absurd ⟨(n : ℤ) - c, by simp only [φ]; omega⟩ hp
      · exact ⟨c, hc⟩
    obtain ⟨c, hc⟩ := hodd
    have h1 := M.subsingleton_page_of_odd N hM tA tB tC u 2 c
    rw [← hc] at h1
    exact e.toEquiv.subsingleton
  obtain ⟨L⟩ := DirectSum.nonempty_linearEquiv_comap (R := k)
    (fun p => M.shiftedPage N hM tA tB tC u s 2 p) φ hφ hsub
  have hterm : ∀ h : ℤ, Nonempty (M.shiftedPage N hM tA tB tC u s 2 (φ h) ≃ₗ[k]
      HHH M (a h) h (b h)) := by
    intro h
    obtain ⟨e1⟩ := FilteredComplex.nonempty_page_shift_equiv (M.differentialN N hM)
      (M.differentialN N hM) (M.filtrationN N tA u) (M.filtrationN N tB u)
      (M.filtrationN N tC u) s 2 (φ h)
    obtain ⟨e2⟩ := M.nonempty_HHH_equiv_page_two N hM (ha h) hA hC (hb h) (q := φ h + s)
      (by simp only [φ]; ring)
    exact ⟨e1.trans e2.symm⟩
  exact ⟨L.trans (DFinsupp.mapRange.linearEquiv fun h => (hterm h).some)⟩

end BimoduleComplex

end Soergel
