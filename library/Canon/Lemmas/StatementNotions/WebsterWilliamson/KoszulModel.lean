import Canon.Lemmas.Soergel.KoszulChain
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WordModel

/-!
# Triply graded homology from a model

A complex of graded spaces with two families of operators has a Koszul complex in every position.
If the complex is a model of a complex of bimodules, the homology of the Koszul complexes in all
positions, with the maps induced by the differential, computes the triply graded homology of the
complex of bimodules.  The homology of the Koszul complexes may be given in any form.
-/

universe u v w

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Soergel Soergel.BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

namespace OuterComplex

section Koszul

variable (M : OuterComplex.{u} k n)

/-- The differential of the Koszul complex of the differences of the operators of the two
families, on the families of elements indexed by the sets with `j` elements. -/
def koszul {i j : ℕ} (hj : i + 1 = j) {s s' : ℤ} (h : s + 2 = s') (c : ℤ) :
    ({I : Finset (Fin n) // I.card = j} → M.X s c) →ₗ[k]
      ({I : Finset (Fin n) // I.card = i} → M.X s' c) where
  toFun f J := ∑ a : {a // a ∉ J.1}, ((-1 : ℤ) ^ ((insert a.1 J.1).filter (· < a.1)).card) •
    (M.xl a c h - M.xr a c h)
      (f ⟨insert a.1 J.1, by rw [Finset.card_insert_of_notMem a.2, J.2, hj]⟩)
  map_add' f g := by
    funext J
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext J
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum, smul_comm r]

end Koszul

namespace Model

variable {M : OuterComplex.{u} k n} {B : BimoduleComplex k n} {p : ℤ} (E : Model M B p)

/-- The Koszul chains of a model as Koszul chains of the complex of bimodules. -/
def chain (j : ℕ) (s c : ℤ) :
    ({I : Finset (Fin n) // I.card = j} → M.X s c) →ₗ[k] (Finset (Fin n) → B.carrier) where
  toFun f I := if h : I.card = j then E.emb s c (f ⟨I, h⟩) else 0
  map_add' f g := by
    funext I
    by_cases h : I.card = j <;> simp [h]
  map_smul' r f := by
    funext I
    by_cases h : I.card = j <;> simp [h]

theorem chain_apply (j : ℕ) (s c : ℤ) (f : {I : Finset (Fin n) // I.card = j} → M.X s c)
    (I : {I : Finset (Fin n) // I.card = j}) : E.chain j s c f I = E.emb s c (f I) :=
  dif_pos I.2

theorem chain_apply_of_ne (j : ℕ) (s c : ℤ) (f : {I : Finset (Fin n) // I.card = j} → M.X s c)
    {I : Finset (Fin n)} (h : I.card ≠ j) : E.chain j s c f I = 0 :=
  dif_neg h

theorem chain_injective (j : ℕ) (s c : ℤ) : Function.Injective (E.chain j s c) := fun f g h => by
  funext I
  exact E.injective s c (by rw [← chain_apply, ← chain_apply, h])

theorem range_chain (j : ℕ) (s c : ℤ) :
    LinearMap.range (E.chain j s c) = B.koszulChains j (s + p) c := by
  ext F
  rw [mem_koszulChains, LinearMap.mem_range]
  constructor
  · rintro ⟨f, rfl⟩ I
    refine ⟨fun h => ?_, fun h => E.chain_apply_of_ne _ _ _ _ (by exact_mod_cast h)⟩
    have h' : I.card = j := by exact_mod_cast h
    rw [E.chain_apply j s c f ⟨I, h'⟩]
    exact E.mem _ _ _
  · intro hF
    have h : ∀ I : {I : Finset (Fin n) // I.card = j}, ∃ m, E.emb s c m = F I := fun I => by
      have := ((hF I).1 (by rw [I.2]))
      rwa [← E.range_eq] at this
    choose f hf using h
    refine ⟨f, funext fun I => ?_⟩
    by_cases hI : I.card = j
    · rw [E.chain_apply j s c f ⟨I, hI⟩, hf]
    · rw [E.chain_apply_of_ne _ _ _ _ hI, (hF I).2 (by exact_mod_cast hI)]

theorem hochschildDiff_chain {i j : ℕ} (hj : i + 1 = j) {s s' : ℤ} (h : s + 2 = s') (c : ℤ)
    (f : {I : Finset (Fin n) // I.card = j} → M.X s c) :
    B.hochschildDiff (E.chain j s c f) = E.chain i s' c (M.koszul hj h c f) := by
  funext J
  simp only [hochschildDiff, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hJ : J.card = i
  · rw [E.chain_apply i s' c _ ⟨J, hJ⟩]
    simp only [koszul, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul]
    rw [← Finset.sum_coe_sort]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun a => Finset.mem_compl) _ _ fun a => ?_
    have hcard : (insert a.1 J).card = j := by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 a.2), hJ, hj]
    rw [E.chain_apply j s c f ⟨insert a.1 J, hcard⟩]
    simp only [LinearMap.sub_apply, map_sub, E.xl, E.xr]
    rfl
  · rw [E.chain_apply_of_ne _ _ _ _ hJ]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [E.chain_apply_of_ne, map_zero, smul_zero]
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 ha)]
    omega

theorem hochschildDiff_chain_zero {s : ℤ} (c : ℤ)
    (f : {I : Finset (Fin n) // I.card = 0} → M.X s c) :
    B.hochschildDiff (E.chain 0 s c f) = 0 := by
  funext J
  simp only [hochschildDiff, koszulDiff, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [E.chain_apply_of_ne, map_zero, smul_zero]
  rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 ha)]
  omega

theorem d_compLeft_chain (j : ℕ) (s : ℤ) {c c' : ℤ} (h : c + 1 = c')
    (f : {I : Finset (Fin n) // I.card = j} → M.X s c) :
    B.d.compLeft (Finset (Fin n)) (E.chain j s c f) = E.chain j s c' fun I => M.d s h (f I) := by
  funext I
  by_cases hI : I.card = j
  · rw [LinearMap.compLeft_apply, Function.comp_apply, E.chain_apply j s c f ⟨I, hI⟩,
      E.chain_apply j s c' _ ⟨I, hI⟩, E.d]
  · rw [LinearMap.compLeft_apply, Function.comp_apply, E.chain_apply_of_ne _ _ _ _ hI,
      E.chain_apply_of_ne _ _ _ _ hI, map_zero]

section Homology

variable (j : ℕ) (s : ℤ) {G : ℤ → Type v} [∀ c, AddCommGroup (G c)] [∀ c, Module k (G c)]
  (D : ∀ {c c' : ℤ}, c + 1 = c' → G c →ₗ[k] G c') {P : ℤ → Type w} [∀ c, AddCommGroup (P c)]
  [∀ c, Module k (P c)] (DP : ∀ {c c' : ℤ}, c + 1 = c' → P c →ₗ[k] P c')
  (f : ∀ c, P c →ₗ[k] G c) (g : ∀ c, P c →ₗ[k] ({I : Finset (Fin n) // I.card = j} → M.X s c))

theorem chain_mem_hochschildCycles_iff (c : ℤ) (z : {I : Finset (Fin n) // I.card = j} → M.X s c) :
    E.chain j s c z ∈ B.hochschildCycles j (s + p) c ↔
      ∀ i (hi : i + 1 = j), M.koszul hi rfl c z = 0 := by
  have h₁ : E.chain j s c z ∈ B.koszulChains j (s + p) c := by
    rw [← E.range_chain]
    exact LinearMap.mem_range_self _ _
  rw [hochschildCycles, Submodule.mem_inf, and_iff_right h₁, LinearMap.mem_ker]
  constructor
  · rintro h i hi
    rw [E.hochschildDiff_chain hi rfl] at h
    exact E.chain_injective _ _ _ (h.trans (map_zero _).symm)
  · intro h
    cases j with
    | zero => exact E.hochschildDiff_chain_zero c z
    | succ i => rw [E.hochschildDiff_chain rfl rfl, h i rfl, map_zero]

theorem chain_mem_hochschildBoundaries_iff (c : ℤ)
    (z : {I : Finset (Fin n) // I.card = j} → M.X s c) :
    E.chain j s c z ∈ B.hochschildBoundaries j (s + p) c ↔
      ∃ y, M.koszul (j := j + 1) rfl (sub_add_cancel s 2) c y = z := by
  have h : B.koszulChains ((j : ℤ) + 1) (s + p - 2) c =
      LinearMap.range (E.chain (j + 1) (s - 2) c) := by
    rw [E.range_chain, show s - 2 + p = s + p - 2 by ring]
    push_cast
    rfl
  rw [hochschildBoundaries, h]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, hy⟩
    rw [E.hochschildDiff_chain rfl (sub_add_cancel s 2)] at hy
    exact ⟨y, E.chain_injective _ _ _ hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, E.hochschildDiff_chain rfl (sub_add_cancel s 2) c y⟩

include E in
/-- **Triply graded homology from a model.**  If the spaces `G c` with the maps `D` are, for the
families indexed by the sets with `j` elements, the homology of the Koszul complexes of a model
of `B`, the cohomology of `D` is the triply graded homology of `B`. -/
theorem nonempty_tripleHomology_equiv (hf : ∀ c, Function.Surjective (f c))
    (hfD : ∀ {c c' : ℤ} (h : c + 1 = c') x, D h (f c x) = f c' (DP h x))
    (hgD : ∀ {c c' : ℤ} (h : c + 1 = c') x, g c' (DP h x) = fun I => M.d s h (g c x I))
    (hg : ∀ c z, (∃ x, g c x = z) ↔ ∀ i (hi : i + 1 = j), M.koszul hi rfl c z = 0)
    (hfg : ∀ c x, f c x = 0 ↔
      ∃ y, M.koszul (j := j + 1) rfl (sub_add_cancel s 2) c y = g c x) (c : ℤ) :
    Nonempty ((LinearMap.ker (D (c := c) rfl) ⧸
      (LinearMap.range (D (sub_add_cancel c 1))).submoduleOf (LinearMap.ker (D (c := c) rfl)))
        ≃ₗ[k] tripleHomology B j (s + p) c) := by
  have hmem : ∀ c x, E.chain j s c (g c x) ∈ B.hochschildCycles j (s + p) c := fun c x =>
    (E.chain_mem_hochschildCycles_iff j s c _).2 ((hg c _).1 ⟨x, rfl⟩)
  let Φ : ∀ c, P c →ₗ[k] hochschildHomology B j (s + p) c := fun c =>
    hochschildHomology.mk B j (s + p) c ∘ₗ (E.chain j s c ∘ₗ g c).codRestrict _ (hmem c)
  have hΦ : ∀ c x, Φ c x = hochschildHomology.mk B j (s + p) c ⟨_, hmem c x⟩ := fun c x => rfl
  have hΦs : ∀ c, Function.Surjective (Φ c) := fun c y => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := hochschildHomology.mk_surjective B j (s + p) c y
    obtain ⟨z, rfl⟩ : ∃ z', E.chain j s c z' = z := by
      have h := hz.1
      rwa [← E.range_chain] at h
    obtain ⟨x, rfl⟩ := (hg c z).2 ((E.chain_mem_hochschildCycles_iff j s c z).1 hz)
    exact ⟨x, rfl⟩
  have hker : ∀ c, LinearMap.ker (f c) = LinearMap.ker (Φ c) := fun c => by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hΦ, hochschildHomology.mk_eq_zero_iff, hfg,
      E.chain_mem_hochschildBoundaries_iff]
  let θ : ∀ c, G c ≃ₗ[k] hochschildHomology B j (s + p) c := fun c =>
    ((f c).quotKerEquivOfSurjective (hf c)).symm.trans
      ((Submodule.quotEquivOfEq _ _ (hker c)).trans ((Φ c).quotKerEquivOfSurjective (hΦs c)))
  have hθ : ∀ c x, θ c (f c x) = Φ c x := fun c x => by
    have h : ((f c).quotKerEquivOfSurjective (hf c)).symm (f c x) = Submodule.Quotient.mk x :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    simp only [θ, LinearEquiv.trans_apply, h]
    rfl
  have hθD : ∀ {c c' : ℤ} (h : c + 1 = c') y,
      θ c' (D h y) = hochschildHomologyMap B j (s + p) c c' h (θ c y) := fun {c c'} h y => by
    obtain ⟨x, rfl⟩ := hf c y
    rw [hfD, hθ, hθ, hΦ, hΦ, hochschildHomologyMap_mk]
    congr 1
    exact Subtype.ext ((congrArg _ (hgD h x)).trans (E.d_compLeft_chain j s h _).symm)
  have h₁ : (LinearMap.ker (D (c := c) rfl)).map (θ c : G c →ₗ[k] _) =
      LinearMap.ker (hochschildHomologyMap B j (s + p) c (c + 1) rfl) := by
    ext y
    obtain ⟨x, rfl⟩ := (θ c).surjective y
    rw [LinearMap.mem_ker, ← hθD, LinearEquiv.map_eq_zero_iff]
    exact ⟨fun ⟨x', hx', h⟩ => (θ c).injective h ▸ hx', fun h => ⟨x, h, rfl⟩⟩
  refine ⟨Submodule.Quotient.equiv _ _ ((θ c).ofSubmodules _ _ h₁) ?_⟩
  ext ⟨y, hy⟩
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨z, hz⟩, h⟩
    refine ⟨θ (c - 1) z, ?_⟩
    rw [← hθD, hz]
    exact congrArg Subtype.val h
  · rintro ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := (θ (c - 1)).surjective z
    rw [← hθD] at hz
    obtain ⟨x, hx, hxy⟩ : y ∈ (LinearMap.ker (D (c := c) rfl)).map (θ c : G c →ₗ[k] _) := h₁ ▸ hy
    refine ⟨⟨x, hx⟩, ⟨z, (θ c).injective (hz.trans hxy.symm)⟩, Subtype.ext hxy⟩

end Homology

end Model

end OuterComplex

end StatementNotions.WebsterWilliamson
