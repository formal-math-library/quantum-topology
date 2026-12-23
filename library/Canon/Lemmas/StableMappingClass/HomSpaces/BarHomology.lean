import Canon.Lemmas.StableMappingClass.Classifying.Nerve
import Canon.Lemmas.StableMappingClass.HomSpaces.LabelledParts
import Canon.Lemmas.StableMappingClass.Stability.Step
import Mathlib.RingTheory.Localization.Integer

/-!
# Homology of classifying spaces of groups

The chains of the simplicial classifying space of a group are its inhomogeneous chains.  So a
homomorphism that is bijective on integral group homology in some degree gives an isomorphism in
integral homology of classifying spaces in that degree, and hence one in rational homology.

## Main results

* `StableMappingClass.HomSpaces.isHomologyIsoIn_rat`
* `StableMappingClass.HomSpaces.isHomologyIsoIn_barMap`
-/

open CategoryTheory Simplicial Opposite groupHomology StableMappingClass.Classifying
open groupCohomology.TrivialCup (face)

noncomputable section

namespace StableMappingClass.HomSpaces

variable {K P : SSet.{0}}

/-- The extension of scalars of chains from the integers to the rationals. -/
def ratChains (n : ℕ) : Chains ℤ K n →+ Chains ℚ K n :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ : ℤ →+ ℚ)

/-- Extension of scalars is injective. -/
theorem ratChains_injective (n : ℕ) : Function.Injective (ratChains (K := K) n) :=
  Finsupp.mapRange_injective (Int.castAddHom ℚ) (map_zero _) Int.cast_injective

/-- Extension of scalars commutes with maps. -/
theorem ratChains_chainMap (f : P ⟶ K) (n : ℕ) (c : Chains ℤ P n) :
    ratChains n (chainMap f n c) = chainMap f n (ratChains n c) :=
  (Finsupp.mapDomain_mapRange _ c _ Int.cast_zero (fun a b => Int.cast_add a b)).symm

/-- Extension of scalars commutes with boundaries. -/
theorem ratChains_chainBoundary (n : ℕ) (c : Chains ℤ K (n + 1)) :
    ratChains n (chainBoundary n c) = chainBoundary n (ratChains (n + 1) c) := by
  simp only [chainBoundary, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (Finsupp.mapDomain_mapRange _ c _ Int.cast_zero (fun a b => Int.cast_add a b)).symm

/-- A rational chain is an integral one divided by a positive integer. -/
theorem exists_ratChains_eq {n : ℕ} (c : Chains ℚ K n) :
    ∃ (N : ℕ) (c' : Chains ℤ K n), N ≠ 0 ∧ ratChains n c' = (N : ℚ) • c := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
  | single x r =>
    refine ⟨r.den, Finsupp.single x r.num, r.den_ne_zero, ?_⟩
    rw [Finsupp.smul_single, smul_eq_mul, mul_comm, Rat.mul_den_eq_num]
    exact Finsupp.mapRange_single (hf := map_zero _)
  | add a b ha hb =>
    obtain ⟨N, a', hN, ha⟩ := ha
    obtain ⟨N', b', hN', hb⟩ := hb
    refine ⟨N * N', (N' : ℤ) • a' + (N : ℤ) • b', mul_ne_zero hN hN', ?_⟩
    rw [map_add, map_zsmul, map_zsmul, ha, hb, smul_add, Nat.cast_mul, mul_smul, mul_smul,
      ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, Int.cast_natCast,
      smul_comm (N' : ℚ) (N : ℚ) a]

/-- An integral cycle extends to a rational one, and conversely. -/
theorem isCycle_ratChains_iff {n : ℕ} {c : Chains ℤ K n} :
    IsCycle (ratChains n c) ↔ IsCycle c := by
  cases n with
  | zero => exact iff_of_true trivial trivial
  | succ n =>
    rw [isCycle_succ_iff, isCycle_succ_iff, ← ratChains_chainBoundary,
      map_eq_zero_iff _ (ratChains_injective n)]

/-- An isomorphism in integral homology of a degree is one in rational homology. -/
theorem isHomologyIsoIn_rat {n : ℕ} {f : P ⟶ K} (hf : IsHomologyIsoIn ℤ n f) :
    IsHomologyIsoIn ℚ n f := by
  refine ⟨fun c hc => ?_, fun z hz e he => ?_⟩
  · obtain ⟨N, c', hN, hc'⟩ := exists_ratChains_eq c
    have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have hcyc : IsCycle c' := isCycle_ratChains_iff.1 (by
      rw [hc']
      cases n with
      | zero => trivial
      | succ n => rw [isCycle_succ_iff, map_smul, isCycle_succ_iff.1 hc, smul_zero])
    obtain ⟨z, hz, e, he⟩ := hf.1 c' hcyc
    refine ⟨(N : ℚ)⁻¹ • ratChains n z, ?_, (N : ℚ)⁻¹ • ratChains _ e, ?_⟩
    · cases n with
      | zero => trivial
      | succ n =>
        rw [isCycle_succ_iff, map_smul, ← ratChains_chainBoundary, isCycle_succ_iff.1 hz, map_zero,
          smul_zero]
    · rw [map_smul, map_smul, ← ratChains_chainBoundary, ← he, map_sub, hc', smul_sub,
        inv_smul_smul₀ hN', ratChains_chainMap]
  · obtain ⟨N, z', hN, hz'⟩ := exists_ratChains_eq z
    obtain ⟨N', e', hN', he'⟩ := exists_ratChains_eq ((N : ℚ) • e)
    have hN₀ : ((N' : ℚ) * (N : ℚ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 hN') (Nat.cast_ne_zero.2 hN)
    have hw : ratChains n ((N' : ℤ) • z') = ((N' : ℚ) * N) • z := by
      rw [map_zsmul, hz', ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, mul_smul]
    have hcyc : IsCycle ((N' : ℤ) • z') := isCycle_ratChains_iff.1 (by
      rw [hw]
      cases n with
      | zero => trivial
      | succ n => rw [isCycle_succ_iff, map_smul, isCycle_succ_iff.1 hz, smul_zero])
    obtain ⟨g, hg⟩ := hf.2 _ hcyc e' (ratChains_injective n (by
      rw [ratChains_chainMap, hw, map_smul, he, ratChains_chainBoundary, he', map_smul, map_smul,
        smul_smul]))
    refine ⟨((N' : ℚ) * N)⁻¹ • ratChains _ g, ?_⟩
    rw [map_smul, ← ratChains_chainBoundary, ← hg, hw, inv_smul_smul₀ hN₀]

/-- Bijectivity on homology gives, on elements, that cycles come from cycles up to boundaries and
that only boundaries map to boundaries. -/
theorem exists_of_bijective_homologyMap {R : Type} [CommRing R]
    {C D : ChainComplex (ModuleCat R) ℕ} (φ : C ⟶ D) (n : ℕ)
    (h : Function.Bijective (HomologicalComplex.homologyMap φ n)) :
    (∀ z : D.X n, D.d n ((ComplexShape.down ℕ).next n) z = 0 →
      ∃ w : C.X n, C.d n ((ComplexShape.down ℕ).next n) w = 0 ∧
        ∃ e, z - φ.f n w = D.d (n + 1) n e) ∧
    ∀ w : C.X n, C.d n ((ComplexShape.down ℕ).next n) w = 0 →
      ∀ e, φ.f n w = D.d (n + 1) n e → ∃ e', w = C.d (n + 1) n e' := by
  have hprev : (ComplexShape.down ℕ).prev n = n + 1 := ChainComplex.prev ℕ n
  have exact : ∀ (A : ChainComplex (ModuleCat R) ℕ) (x : A.cycles n),
      A.homologyπ n x = 0 ↔ ∃ e, A.toCycles (n + 1) n e = x := by
    intro A x
    have he : (ShortComplex.mk (A.toCycles (n + 1) n) (A.homologyπ n)
        (A.toCycles_comp_homologyπ _ _)).Exact :=
      ShortComplex.exact_of_g_is_cokernel _ (A.homologyIsCokernel _ _ hprev)
    exact ⟨fun hz => (ShortComplex.moduleCat_exact_iff _).1 he x hz, fun ⟨y, hy⟩ => by
      rw [← hy]
      exact ConcreteCategory.congr_hom (A.toCycles_comp_homologyπ _ _) y⟩
  have hinj : ∀ (A : ChainComplex (ModuleCat R) ℕ), Function.Injective (A.iCycles n) := fun A =>
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hi : ∀ (A : ChainComplex (ModuleCat R) ℕ) (e : A.X (n + 1)),
      A.iCycles n (A.toCycles (n + 1) n e) = A.d (n + 1) n e := fun A e =>
    ConcreteCategory.congr_hom (A.toCycles_i (n + 1) n) e
  have hmap : ∀ x : C.cycles n,
      D.iCycles n (HomologicalComplex.cyclesMap φ n x) = φ.f n (C.iCycles n x) := fun x =>
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ n) x
  have hπ : ∀ x : C.cycles n, HomologicalComplex.homologyMap φ n (C.homologyπ n x) =
      D.homologyπ n (HomologicalComplex.cyclesMap φ n x) := fun x =>
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ n) x
  refine ⟨fun z hz => ?_, fun w hw e he => ?_⟩
  · let x := D.cyclesMk z _ rfl hz
    obtain ⟨c, hc⟩ := h.2 (D.homologyπ n x)
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ n)).1 inferInstance c
    obtain ⟨e, he⟩ := (exact D (x - HomologicalComplex.cyclesMap φ n y)).1 (by
      rw [map_sub, ← hπ, hc, sub_self])
    refine ⟨C.iCycles n y, ConcreteCategory.congr_hom (C.iCycles_d n _) y, e, ?_⟩
    have hx : D.iCycles n x = z := D.i_cyclesMk z _ rfl hz
    rw [← hi, he, map_sub, hmap, hx]
  · let y := C.cyclesMk w _ rfl hw
    have hy : C.iCycles n y = w := C.i_cyclesMk w _ rfl hw
    have h0 : D.homologyπ n (HomologicalComplex.cyclesMap φ n y) = 0 :=
      (exact D _).2 ⟨e, hinj D (by rw [hi, hmap, hy, he])⟩
    obtain ⟨e', he'⟩ := (exact C y).1 (h.1 (by rw [hπ, h0, map_zero]))
    exact ⟨e', by rw [← hi, he', hy]⟩

variable {G H : Type} [Group G] [Group H]

/-- The chains of the classifying space as inhomogeneous chains. -/
def barChains (n : ℕ) : Chains ℤ (barSSet G) n ≃ₗ[ℤ] ((Fin n → G) →₀ ℤ) :=
  Finsupp.domLCongr (edgesEquiv n)

/-- On a simplex the inhomogeneous chain is its tuple of edges. -/
theorem barChains_single {n : ℕ} (g : (barSSet G) _⦋n⦌) (r : ℤ) :
    barChains n (Finsupp.single g r) = Finsupp.single (edges g) r :=
  Finsupp.domLCongr_single _ _ _

/-- The boundary of the classifying space is the differential of inhomogeneous chains. -/
theorem barChains_chainBoundary (n : ℕ) (c : Chains ℤ (barSSet G) (n + 1)) :
    barChains n (chainBoundary n c) =
      inhomogeneousChains.d (Rep.trivial ℤ G ℤ) n (barChains (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g r =>
    rw [barChains_single]
    erw [inhomogeneousChains.d_single]
    simp only [chainBoundary, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, barChains_single]
    rw [Fin.sum_univ_succ]
    congr 1
    · rw [edges_δ, Fin.val_zero, pow_zero, one_smul]
      simp [face]
      rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [edges_δ, Fin.val_succ]
      simp [face]

/-- The map of classifying spaces is the map of inhomogeneous chains. -/
theorem barChains_chainMap (φ : G →* H) (n : ℕ) (c : Chains ℤ (barSSet G) n) :
    barChains n (chainMap (barMap φ) n c) =
      (chainsMap φ (GroupStability.trivialHom φ)).f n (barChains n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g r =>
    rw [barChains_single]
    erw [chainsMap_f_single]
    rw [chainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, barChains_single,
      edges_barMap]
    rfl

/-- A chain of the classifying space is a cycle exactly when the inhomogeneous chain is one. -/
theorem isCycle_iff_barChains {n : ℕ} (c : Chains ℤ (barSSet G) n) :
    IsCycle c ↔ (inhomogeneousChains (Rep.trivial ℤ G ℤ)).d n ((ComplexShape.down ℕ).next n)
      (barChains n c) = 0 := by
  cases n with
  | zero =>
    refine iff_of_true trivial ?_
    rw [(inhomogeneousChains (Rep.trivial ℤ G ℤ)).shape]
    · rfl
    · simp
  | succ n =>
    rw [isCycle_succ_iff, ← (barChains (G := G) n).map_eq_zero_iff, barChains_chainBoundary,
      ChainComplex.next_nat_succ, inhomogeneousChains.d_def]

/-- **A homomorphism that is bijective on integral homology of some degree gives an isomorphism
in homology of classifying spaces in that degree.** -/
theorem isHomologyIsoIn_barMap (φ : G →* H) (n : ℕ)
    (h : Function.Bijective (GroupStability.trivialMap φ n)) :
    IsHomologyIsoIn ℤ n (barMap φ) := by
  obtain ⟨hs, hi⟩ := exists_of_bijective_homologyMap
    (chainsMap φ (GroupStability.trivialHom φ)) n h
  refine ⟨fun c hc => ?_, fun z hz e he => ?_⟩
  · obtain ⟨w, hw, e, he⟩ := hs _ ((isCycle_iff_barChains c).1 hc)
    obtain ⟨z, rfl⟩ := (barChains (G := G) n).surjective w
    obtain ⟨e', rfl⟩ := (barChains (G := H) (n + 1)).surjective e
    refine ⟨z, (isCycle_iff_barChains z).2 hw, e', (barChains (G := H) n).injective ?_⟩
    rw [map_sub, barChains_chainMap, he, barChains_chainBoundary, inhomogeneousChains.d_def]
  · obtain ⟨e', he'⟩ := hi _ ((isCycle_iff_barChains z).1 hz) (barChains (n + 1) e) (by
      rw [← barChains_chainMap, he, barChains_chainBoundary, inhomogeneousChains.d_def])
    obtain ⟨g, rfl⟩ := (barChains (G := G) (n + 1)).surjective e'
    refine ⟨g, (barChains (G := G) n).injective ?_⟩
    rw [he', barChains_chainBoundary, inhomogeneousChains.d_def]

end StableMappingClass.HomSpaces
