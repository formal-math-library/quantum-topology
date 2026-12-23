/-
Quantum invariants of a Cartan datum with its index set relabelled.
-/
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevel
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.RootSystem.Relabel
import Canon.QuantumInvariant.WRT

/-!
# Relabelling the index set in the quantum invariants

A bijection of the index sets that carries one Cartan datum to another carries modules, braidings
and state sums along, so the invariant of Witten, Reshetikhin and Turaev of a simple Lie algebra
does not depend on the names of the simple roots.

## Main statements

* `WRT.Lie.IsValue.relabel`
* `WRT.Lie.isValueAt_iff_of_isRelabelled`
-/

noncomputable section

open scoped Manifold ContDiff
open QuantumInvariant.IsLinkValue

namespace QuantumGroup

variable {I J : Type*}

/-- Conjugation by braid elements with renamed indices. -/
theorem braidConj_comp {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] (e : J ≃ I)
    (v : I → kˣ) (a b : I → ℕ → A) (P : (I → ℤ) → A) (u : List J) (x : A) :
    braidConj (v ∘ e) (a ∘ e) (b ∘ e) (fun μ => P (μ ∘ e.symm)) u x =
      braidConj v a b P (u.map e) x := by
  let E : (J → ℤ) ≃ (I → ℤ) := Equiv.arrowCongr e (Equiv.refl ℤ)
  have hp : ∀ (i : J) (n : ℤ),
      coordProj (fun μ => P (μ ∘ e.symm)) i n = coordProj P (e i) n := fun i n => by
    refine finsum_eq_of_bijective E E.bijective fun μ => ?_
    have hE : E μ = μ ∘ e.symm := rfl
    simp [hE, finsum_eq_if]
  induction u with
  | nil => rfl
  | cons i u ih =>
    simp only [braidConj, List.map_cons, List.foldr_cons, Function.comp_apply] at ih ⊢
    rw [ih]
    simp only [funext (hp i), hp]

/-- The product formula with renamed indices. -/
theorem rMatrixFormula_comp {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (e : J ≃ I) (χ : (I → ℤ) → (I → ℤ) → k) (v : I → kˣ) (ee ff : I → ℕ → A)
    (P : (I → ℤ) → A) (ee' ff' : I → ℕ → B) (P' : (I → ℤ) → B) (w : List J) :
    rMatrixFormula (fun μ ν => χ (μ ∘ e.symm) (ν ∘ e.symm)) (v ∘ e) (ee ∘ e) (ff ∘ e)
        (fun μ => P (μ ∘ e.symm)) (ee' ∘ e) (ff' ∘ e) (fun μ => P' (μ ∘ e.symm)) w =
      rMatrixFormula χ v ee ff P ee' ff' P' (w.map e) := by
  let E : (J → ℤ) ≃ (I → ℤ) := Equiv.arrowCongr e (Equiv.refl ℤ)
  unfold rMatrixFormula
  congr 1
  · exact finsum_eq_of_bijective (Equiv.prodCongr E E) (Equiv.prodCongr E E).bijective fun _ => rfl
  · refine congrArg List.prod (List.ext_getElem (by simp) fun r h1 h2 => ?_)
    simp [List.map_take, braidConj_comp]

namespace CartanDatum

variable {K : Type*} [Field K] {C : CartanDatum I} {C' : CartanDatum J} {e : J ≃ I}

/-- The pairing of the root lattice at a renamed index. -/
theorem IsRelabelled.pairing_domCongr (h : IsRelabelled C C' e) (i : J) (μ : J →₀ ℤ) :
    (RootDatum.rootLattice C).pairing (e i) (Finsupp.domCongr e μ) =
      (RootDatum.rootLattice C').pairing i μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single a b => simp [RootDatum.rootLattice, Finsupp.domCongr_apply, h.cartan, h.d_eq]

/-- The quantum group of the renamed datum maps to that of the datum. -/
def IsRelabelled.uqHom (h : IsRelabelled C C' e) {q q' : Kˣ} (hq : q' = q) :
    Uq K q' (RootDatum.rootLattice C') →ₐ[K] Uq K q (RootDatum.rootLattice C) :=
  Uq.lift (fun i => Uq.E K q _ (e i)) (fun i => Uq.F K q _ (e i))
    (fun μ => Uq.K K q _ (Finsupp.domCongr e μ))
    (by rw [map_zero]; exact Uq.K_zero)
    (fun μ ν => by rw [map_add]; exact Uq.K_mul_K _ _)
    (fun μ i => by rw [hq, ← h.pairing_domCongr]; exact Uq.K_mul_E _ _)
    (fun μ i => by rw [hq, ← h.pairing_domCongr]; exact Uq.K_mul_F _ _)
    (fun i => by
      rw [hq, h.d_eq, map_neg,
        show Finsupp.domCongr e ((RootDatum.rootLattice C').root i) =
          (RootDatum.rootLattice C).root (e i) by
            simp [RootDatum.rootLattice, Finsupp.domCongr_apply]]
      exact Uq.E_mul_F_sub _)
    (fun i j hij => Uq.E_mul_F_comm (e.injective.ne hij))
    (fun i j hij => by
      rw [hq, h.d_eq, show C'.serreExp i j = C.serreExp (e i) (e j) by simp [serreExp, h.cartan]]
      exact Uq.qSerre_E (e.injective.ne hij))
    (fun i j hij => by
      rw [hq, h.d_eq, show C'.serreExp i j = C.serreExp (e i) (e j) by simp [serreExp, h.cartan]]
      exact Uq.qSerre_F (e.injective.ne hij))

/-- The map of quantum groups is onto. -/
theorem IsRelabelled.uqHom_surjective (h : IsRelabelled C C' e) {q q' : Kˣ} (hq : q' = q) :
    Function.Surjective (h.uqHom hq) := by
  intro x
  induction x using Uq.induction_on with
  | algebraMap r => exact ⟨algebraMap K _ r, AlgHom.commutes _ _⟩
  | E i => exact ⟨Uq.E K q' _ (e.symm i), by simp [uqHom]⟩
  | F i => exact ⟨Uq.F K q' _ (e.symm i), by simp [uqHom]⟩
  | K μ =>
    refine ⟨Uq.K K q' _ ((Finsupp.domCongr (M := ℤ) e).symm μ), ?_⟩
    rw [uqHom, Uq.lift_K, AddEquiv.apply_symm_apply]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | mul x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩

section Module

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {s : Kˣ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- A module with the indices renamed. -/
def IsRelabelled.relabelModule (h : IsRelabelled C C' e)
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) :
    Uq K (s ^ C'.index) (RootDatum.rootLattice C') →ₐ[K] Matrix ι ι K :=
  ρ.comp (h.uqHom (congrArg (s ^ ·) h.index_eq))

variable (h : IsRelabelled C C' e)
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The weight vectors correspond. -/
theorem IsRelabelled.isWeightVector_iff (μ : I → ℤ) (x : ι → K) :
    IsWeightVector C' s (h.relabelModule ρ) (μ ∘ e) x ↔ IsWeightVector C s ρ μ x := by
  unfold IsWeightVector
  refine Iff.trans (forall_congr' fun i => ?_) e.forall_congr_right
  simp [relabelModule, uqHom, Finsupp.domCongr_apply, h.index_eq, h.d_eq]

/-- The singular vectors correspond. -/
theorem IsRelabelled.isSingular_iff (x : ι → K) :
    IsSingular C' s (h.relabelModule ρ) x ↔ IsSingular C s ρ x := by
  unfold IsSingular
  refine Iff.trans (forall_congr' fun i => ?_) e.forall_congr_right
  simp [relabelModule, uqHom]

/-- The weight projections correspond. -/
theorem IsRelabelled.weightProj_eq (μ : J → ℤ) :
    weightProj C' s (h.relabelModule ρ) μ = weightProj C s ρ (μ ∘ e.symm) := by
  have hW : ∀ ν : J → ℤ,
      weightVectors C' s (h.relabelModule ρ) ν = weightVectors C s ρ (ν ∘ e.symm) := by
    intro ν
    refine SetLike.ext fun x => ?_
    have := h.isWeightVector_iff ρ (ν ∘ e.symm) x
    rwa [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at this
  have hE : ∀ {ν : J → ℤ}, ν ≠ μ ↔ ν ∘ e.symm ≠ μ ∘ e.symm := fun {ν} =>
    (e.symm.surjective.injective_comp_right.ne_iff).symm
  have hsup : (⨆ ν : {ν : J → ℤ // ν ≠ μ}, weightVectors C' s (h.relabelModule ρ) ν) =
      ⨆ ν : {ν : I → ℤ // ν ≠ μ ∘ e.symm}, weightVectors C s ρ ν := by
    simp only [hW]
    let φ : {ν : J → ℤ // ν ≠ μ} → {ν : I → ℤ // ν ≠ μ ∘ e.symm} :=
      fun ν => ⟨(ν : J → ℤ) ∘ e.symm, hE.1 ν.2⟩
    have hφ : Function.Surjective φ := by
      rintro ⟨ν, hν⟩
      refine ⟨⟨ν ∘ e, fun hc => hν (by rw [← hc]; funext i; simp)⟩, Subtype.ext (funext fun i => ?_)⟩
      simp [φ]
    exact hφ.iSup_comp fun ν => weightVectors C s ρ ν
  unfold weightProj
  rw [hW μ, hsup]

/-- The braidings correspond. -/
theorem IsRelabelled.braiding_eq {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K) (w : List J) :
    braiding C' s (h.relabelModule ρ) (h.relabelModule ρ') w = braiding C s ρ ρ' (w.map e) := by
  unfold braiding
  by_cases hw : C'.IsLongestWord w
  · rw [if_pos hw, if_pos ((h.isLongestWord_iff w).1 hw), ← rMatrixFormula_comp e]
    congr 3
    · funext μ ν
      rw [← h.scaledWeightForm_comp, Function.comp_assoc, Function.comp_assoc,
        Equiv.symm_comp_self, Function.comp_id, Function.comp_id]
    all_goals first
      | exact funext (h.weightProj_eq ρ)
      | exact funext (h.weightProj_eq ρ')
      | (funext i; simp [h.d_eq, h.index_eq, relabelModule, uqHom, dividedPowerB])
  · rw [if_neg hw, if_neg (mt (h.isLongestWord_iff w).2 hw)]

/-- `K_{-2ρ}` corresponds. -/
theorem IsRelabelled.relabelModule_K_twoRho :
    h.relabelModule ρ (Uq.K K (s ^ C'.index) (RootDatum.rootLattice C') (-C'.twoRho)) =
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) := by
  rw [relabelModule, AlgHom.comp_apply, uqHom, Uq.lift_K, map_neg, h.domCongr_twoRho]

/-- The state sums correspond. -/
theorem IsRelabelled.braidValue_eq {n : ℕ} (col : ι → I → ℤ) (c : Matrix (ι × ι) (ι × ι) K)
    (w : List (Fin (n - 1) × Bool)) (κ : ReshetikhinTuraev.Component w → (J → ℤ) → K) :
    braidValue C' s (h.relabelModule ρ) (fun a => col a ∘ e) c w κ =
      braidValue C s ρ col c w fun k μ => κ k (μ ∘ e) := by
  simp only [braidValue, h.relabelModule_K_twoRho]

/-- The sums of highest weight modules correspond. -/
theorem IsRelabelled.isHighestWeightSum {col : ι → I → ℤ}
    (hρ : IsHighestWeightSum C s ρ col) :
    IsHighestWeightSum C' s (h.relabelModule ρ) fun a => col a ∘ e := by
  have hinj : Function.Injective fun μ : I → ℤ => μ ∘ e := e.surjective.injective_comp_right
  refine ⟨fun u a b hab => hρ.1 _ a b fun hc => hab (congrArg (· ∘ e) hc), fun a => ⟨?_, ?_⟩⟩
  · obtain ⟨z, hz0, hz, hw, hsing⟩ := (hρ.2 a).1
    exact ⟨z, hz0, fun b hb => hz b fun hc => hb (congrArg (· ∘ e) hc),
      (h.isWeightVector_iff ρ _ z).2 hw, (h.isSingular_iff ρ z).2 hsing⟩
  · intro y hy0 hy t ht
    obtain ⟨u, hu⟩ := (hρ.2 a).2 y hy0 (fun b hb => hy b fun hc => hb (hinj hc))
      t fun b hb => ht b fun hc => hb (hinj hc)
    obtain ⟨u', rfl⟩ := h.uqHom_surjective (congrArg (s ^ ·) h.index_eq) u
    exact ⟨u', hu⟩

end Module

end CartanDatum

end QuantumGroup

namespace WRT.Lie

open QuantumGroup

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {C : CartanDatum I}
  {C' : CartanDatum J} {e : J ≃ I} (h : CartanDatum.IsRelabelled C C' e) {ζ : ℂ} {N : ℕ}
  (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ))
  (col : Fin N → I → ℤ)

include h

/-- The boxes correspond. -/
theorem comp_mem_box_iff (μ : I → ℤ) :
    μ ∘ e ∈ IsStrongKirbyLevel.box C' ζ ↔ μ ∈ IsStrongKirbyLevel.box C ζ := by
  simp only [IsStrongKirbyLevel.box, Set.mem_ofPred_eq, h.index_eq, Function.comp_apply]
  exact e.forall_congr_right
    (q := fun i => 0 ≤ μ i ∧ μ i < 2 * (orderOf (ζ ^ (2 * C.index)) : ℤ) * C.index)

/-- The colour modules correspond. -/
theorem isColourModule_relabelModule {w₀ : List I} (hρ : IsColourModule C ζ ρ col w₀) :
    IsColourModule C' ζ (h.relabelModule ρ) (fun a => col a ∘ e) (w₀.map e.symm) := by
  refine ⟨h.isHighestWeightSum ρ hρ.1, (h.isLongestWord_iff _).2 (by simpa using hρ.2.1),
    fun μ hμ => ?_⟩
  have hb : (μ ∘ e.symm) ∘ e = μ := by funext i; simp
  obtain ⟨a, ha⟩ := hρ.2.2 ((comp_mem_box_iff h _).1 (hb.symm ▸ hμ))
  exact ⟨a, by simp [ha, hb]⟩

/-- The Kirby colours correspond. -/
theorem kirbyColor_comp (μ : I → ℤ) :
    IsStrongKirbyLevel.kirbyColor C' ζ (h.relabelModule ρ) (fun a => col a ∘ e) (μ ∘ e) =
      IsStrongKirbyLevel.kirbyColor C ζ ρ col μ := by
  unfold IsStrongKirbyLevel.kirbyColor
  by_cases hμ : μ ∈ IsStrongKirbyLevel.box C ζ
  · rw [if_pos ((comp_mem_box_iff h μ).2 hμ), if_pos hμ, IsStrongKirbyLevel.quantumDim,
      IsStrongKirbyLevel.quantumDim, h.relabelModule_K_twoRho]
    exact Finset.sum_congr rfl fun a _ =>
      if_congr e.surjective.injective_comp_right.eq_iff rfl rfl
  · rw [if_neg (mt (comp_mem_box_iff h μ).1 hμ), if_neg hμ]

/-- The invariants coloured by the Kirby colour agree. -/
theorem kirbyValue_relabelModule {n : ℕ} (w₀ : List I) (w : List (Fin (n - 1) × Bool)) :
    IsStrongKirbyLevel.kirbyValue C' ζ (h.relabelModule ρ) (fun a => col a ∘ e)
        (braiding C' ratParam (h.relabelModule ρ) (h.relabelModule ρ) (w₀.map e.symm)) w =
      IsStrongKirbyLevel.kirbyValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w := by
  simp only [IsStrongKirbyLevel.kirbyValue, IsStrongKirbyColor.value, h.braiding_eq, List.map_map, Equiv.self_comp_symm,
    List.map_id, h.braidValue_eq, kirbyColor_comp h]

/-- The coloured invariants agree. -/
theorem colouredValue_relabelModule {n m : ℕ} (w₀ : List I) (w : List (Fin (n - 1) × Bool))
    (f : Fin m → ReshetikhinTuraev.Component w) (κ : Fin m → (J → ℤ) → RatFunc ℂ) :
    colouredValue C' ζ (h.relabelModule ρ) (fun a => col a ∘ e) (w₀.map e.symm) w f κ =
      colouredValue C ζ ρ col w₀ w f fun a μ => κ a (μ ∘ e) := by
  simp only [colouredValue, h.braiding_eq, List.map_map, Equiv.self_comp_symm, List.map_id,
    h.braidValue_eq]

/-- A strong Kirby level is one whatever the names of the simple roots. -/
theorem IsStrongKirbyLevel.relabel (hζ : IsStrongKirbyLevel C ζ) : IsStrongKirbyLevel C' ζ := by
  rw [isStrongKirbyLevel_iff] at hζ ⊢
  refine ⟨h.isSimple hζ.1, hζ.2.1, ?_, fun N ρ' col' w₀ hρ' => ?_⟩
  · obtain ⟨N, ρ, col, w₀, hρ⟩ := hζ.2.2.1
    exact ⟨N, _, _, _, isColourModule_relabelModule h ρ col hρ⟩
  have hρ := isColourModule_relabelModule h.symm ρ' col' hρ'
  obtain ⟨hpos, hneg, hlev⟩ := hζ.2.2.2 _ _ _ _ hρ
  simp only [kirbyValue_relabelModule h.symm] at hpos hneg hlev
  refine ⟨hpos, hneg, fun n n' m m' w w' L L' f f' hf hf' =>
    ⟨(hlev n n' m m' w w' L L' f f' hf hf').1, (hlev n n' m m' w w' L L' f f' hf hf').2.1,
      fun g i j β hat hco hβ => ?_⟩⟩
  have hw : ∀ a, C.toWeight (β a ∘ e.symm) = C'.toWeight (β a) ∘ e.symm := fun a =>
    h.symm.toWeight_comp (β a)
  have key := (hlev n n' m m' w w' L L' f f' hf hf').2.2 g i j (fun a => β a ∘ e.symm) hat hco
    fun a ha => by
      obtain ⟨b, hb⟩ := hβ a ha
      exact ⟨b, by simp [hw, hb]⟩
  have hκ : ∀ (a : Fin m) (μ : J → ℤ),
      (if a = j then IsStrongKirbyLevel.kirbyColor C ζ (h.symm.relabelModule ρ')
          (fun b => col' b ∘ e.symm) else Pi.single (C.toWeight (β a ∘ e.symm)) 1) (μ ∘ e.symm) =
        (if a = j then IsStrongKirbyLevel.kirbyColor C' ζ ρ' col'
          else Pi.single (C'.toWeight (β a)) 1) μ := by
    intro a μ
    split_ifs
    · exact kirbyColor_comp h.symm ρ' col' μ
    · simp only [hw, Pi.single_apply]
      exact if_congr (e.symm.surjective.injective_comp_right.eq_iff) rfl rfl
  rw [colouredValue_relabelModule h.symm, colouredValue_relabelModule h.symm] at key
  simp only [hκ] at key
  exact key

/-- The invariant does not depend on the names of the simple roots. -/
theorem IsValue.relabel {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {z : ℂ} (hz : IsValue C ζ M o z) :
    IsValue C' ζ M o z := by
  obtain ⟨hζ, N, ρ, col, w₀, n, w, hρ, hw, rfl⟩ := hz
  refine ⟨hζ.relabel h, N, _, _, _, n, w, isColourModule_relabelModule h ρ col hρ, hw, ?_⟩
  simp only [IsValue.surgeryValue, kirbyValue_relabelModule h]

/-- The values at a root of unity do not depend on the names of the simple roots. -/
theorem isValueAt_iff_of_isRelabelled {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (ξ z : ℂ) :
    IsValueAt C' ξ M o z ↔ IsValueAt C ξ M o z := by
  simp only [IsValueAt, IsValueAt.levelRoot, h.index_eq]
  exact exists_congr fun ζ => and_congr_right fun _ => ⟨IsValue.relabel h.symm, IsValue.relabel h⟩

end WRT.Lie

end
