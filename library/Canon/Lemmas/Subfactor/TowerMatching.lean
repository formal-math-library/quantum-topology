import Canon.Subfactor.JonesTower
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.Extremal
import Canon.LambdaLattice.Basic
import Canon.LambdaLattice.CommutingSquares
import Canon.Lemmas.LambdaLattice.ToCommutingSquares
import Canon.Lemmas.Subfactor.JonesTower
import Canon.Lemmas.Subfactor.JonesTowerBasis
import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Lemmas.Subfactor.JonesTowerRestart
import Canon.Lemmas.Subfactor.TowerExpectation
import Canon.Lemmas.Subfactor.TowerExtremal
import Canon.Lemmas.Subfactor.TowerLeftExpectation
import Canon.Lemmas.Subfactor.TowerVertical
import Canon.Lemmas.Subfactor.TowerWords

/-!
# Matching a tracial λ-lattice with the relative commutants of a Jones tower

A tracial λ-lattice `G` is matched with the lattice of higher relative commutants of a Jones
tower `T` of `N ⊆ M` when a star-isomorphism `φ` of its union onto the union of the relative
commutants `(T 0)' ∩ T j` carries its algebras, its Jones projections and its trace to those of
the tower. This file shows that a matching carries every expectation of `G` to the
corresponding expectation of the tower, and conversely:

* a matching carries the trace-preserving expectations of `G` to the horizontal expectations
  of the tower, which preserve its trace, and to its vertical expectations
  `x ↦ τ • ∑ k, a k * x * b k`; for the vertical expectations of the first row this uses that an
  inclusion with a matching is extremal (`Subfactor.Tower.isExtremal_of_matching`);
* conversely, the trace of `G` is the composite of its horizontal expectations, so an
  isomorphism that carries the algebras and the horizontal expectations of `G` to those of the
  tower carries the trace of `G` to the trace of the tower.
-/

universe u w v

namespace Subfactor

open Tower

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-! ### Extremality in a tower -/

section Extremal

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- Extremality in a tower. Let `u` be a basis of `T 1` over `T 0` for the trace-preserving
expectation `F`, let the centre of `T 1` be trivial, and let the first Jones projection be
independent of `(T 1)' ∩ T 2` for the trace. Then `∑ i, u i * y * star (u i)` is the scalar
`tr y • ∑ i, u i * star (u i)` for every `y` in `T 1` that commutes with `T 0`. -/
theorem Tower.sum_mul_mul_star_eq (h : IsAlgebraicJonesTower T e tr) {ι : Type*} [Fintype ι]
    {u : ι → B} {F : B → B} (hu : ∀ i, u i ∈ T 1) (hF : ∀ x ∈ T 1, F x ∈ T 0)
    (hFtr : ∀ x ∈ T 1, ∀ z ∈ T 0, tr (F x * z) = tr (x * z))
    (hbasis : ∀ x ∈ T 1, ∑ i, u i * F (star (u i) * x) = x)
    (hcentral : ∀ c ∈ T 1, (∀ a ∈ T 1, a * c = c * a) → ∃ μ : ℂ, c = μ • (1 : B))
    (hext : ∀ z ∈ relativeCommutant (T 1) (T 2), tr (e 1 * z) = tr (e 1) * tr z)
    {y : B} (hy : y ∈ T 1) (hyc : ∀ s ∈ T 0, s * y = y * s) :
    ∑ i, u i * y * star (u i) = tr y • ∑ i, u i * star (u i) := by
  have h12 : T 1 ≤ T 2 := h.mono 1
  have he : e 1 ∈ T 2 := h.e_mem 0
  have hτ := h.tau_ne_zero
  -- the element `z = ∑ u i * y * e * star (u i)` of `T 2`
  have hzi : ∀ i, u i * y * e 1 * star (u i) ∈ T 2 := fun i =>
    mul_mem (mul_mem (mul_mem (h12 (hu i)) (h12 hy)) he) (star_mem (h12 (hu i)))
  have hz2 : ∑ i, u i * y * e 1 * star (u i) ∈ T 2 := sum_mem fun i _ => hzi i
  -- it acts on `x * e * w` by inserting `y`
  have hact : ∀ x ∈ T 1, ∀ w : B,
      (∑ i, u i * y * e 1 * star (u i)) * (x * e 1 * w) = x * y * e 1 * w := by
    intro x hx w
    rw [Finset.sum_mul]
    have h1 : ∀ i, u i * y * e 1 * star (u i) * (x * e 1 * w) =
        u i * F (star (u i) * x) * (y * e 1 * w) := by
      intro i
      have hux : star (u i) * x ∈ T 1 := mul_mem (star_mem (hu i)) hx
      have h2 := h.e_mul_mul_e_eq 0 hux (hF _ hux) (hFtr _ hux)
      have h3 := hyc _ (hF _ hux)
      calc u i * y * e 1 * star (u i) * (x * e 1 * w)
          = u i * y * (e 1 * (star (u i) * x) * e 1) * w := by simp only [mul_assoc]
        _ = u i * (y * F (star (u i) * x)) * (e 1 * w) := by
            rw [h2]
            simp only [mul_assoc]
        _ = u i * F (star (u i) * x) * (y * e 1 * w) := by
            rw [← h3]
            simp only [mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, hbasis x hx]
    simp only [mul_assoc]
  -- so it commutes with `T 1`
  have hcomm : ∀ a ∈ T 1, a * (∑ i, u i * y * e 1 * star (u i)) =
      (∑ i, u i * y * e 1 * star (u i)) * a := by
    intro a ha
    have key : ∀ t ∈ Submodule.span ℂ {z : B | ∃ x ∈ T 1, ∃ w ∈ T 1, z = x * e 1 * w},
        a * (∑ i, u i * y * e 1 * star (u i)) * t =
          (∑ i, u i * y * e 1 * star (u i)) * a * t := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨x, hx, w, -, rfl⟩ := ht
        have h1 : (∑ i, u i * y * e 1 * star (u i)) * a * (x * e 1 * w) =
            (∑ i, u i * y * e 1 * star (u i)) * ((a * x) * e 1 * w) := by
          simp only [mul_assoc]
        rw [mul_assoc, hact x hx w, h1, hact (a * x) (mul_mem ha hx) w]
        simp only [mul_assoc]
      | zero => rw [mul_zero, mul_zero]
      | add t t' _ _ ht ht' => rw [mul_add, mul_add, ht, ht']
      | smul c t _ ht => rw [mul_smul_comm, mul_smul_comm, ht]
    have h1 : (1 : B) ∈ Submodule.span ℂ {z : B | ∃ x ∈ T 1, ∃ w ∈ T 1, z = x * e 1 * w} := by
      rw [h.span_eq 0]
      exact one_mem (T 2)
    have := key 1 h1
    rwa [mul_one, mul_one] at this
  have hzrc : ∑ i, u i * y * e 1 * star (u i) ∈ relativeCommutant (T 1) (T 2) :=
    mem_relativeCommutant_iff.2 ⟨hz2, hcomm⟩
  -- traces of products `p * e * q`
  have hK : ∀ p ∈ T 1, ∀ q ∈ T 1, tr (p * e 1 * q) = tr (e 1) * tr (p * q) := by
    intro p hp q hq
    rw [h.tr_mul_comm 2 _ (mul_mem (h12 hp) he) _ (h12 hq), ← mul_assoc,
      h.markov 0 _ (mul_mem hq hp), h.tr_mul_comm 1 _ hq _ hp]
  have hci : ∀ i, u i * y * star (u i) ∈ T 1 := fun i =>
    mul_mem (mul_mem (hu i) hy) (star_mem (hu i))
  have hc1 : ∑ i, u i * y * star (u i) ∈ T 1 := sum_mem fun i _ => hci i
  have hzc : ∀ p ∈ T 1, tr ((∑ i, u i * y * e 1 * star (u i)) * p) =
      tr (e 1) * tr ((∑ i, u i * y * star (u i)) * p) := by
    intro p hp
    rw [Finset.sum_mul, Finset.sum_mul, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hK (u i * y) (mul_mem (hu i) hy) (star (u i) * p) (mul_mem (star_mem (hu i)) hp)
    simp only [mul_assoc] at this ⊢
    exact this
  -- the sum `c = ∑ u i * y * star (u i)` is central in `T 1`
  have hcc : ∀ a ∈ T 1, a * (∑ i, u i * y * star (u i)) = (∑ i, u i * y * star (u i)) * a := by
    intro a ha
    refine h.eq_of_tr_mul_eq (mul_mem ha hc1) (mul_mem hc1 ha) fun w hw => ?_
    have h1 : tr (e 1) * tr (a * (∑ i, u i * y * star (u i)) * w) =
        tr (e 1) * tr ((∑ i, u i * y * star (u i)) * a * w) := by
      calc tr (e 1) * tr (a * (∑ i, u i * y * star (u i)) * w)
          = tr (e 1) * tr ((∑ i, u i * y * star (u i)) * (w * a)) := by
            rw [mul_assoc a, h.tr_mul_comm 1 _ ha _ (mul_mem hc1 hw), mul_assoc]
        _ = tr ((∑ i, u i * y * e 1 * star (u i)) * (w * a)) := (hzc _ (mul_mem hw ha)).symm
        _ = tr (a * ((∑ i, u i * y * e 1 * star (u i)) * w)) := by
            rw [← mul_assoc, h.tr_mul_comm 2 _ (mul_mem hz2 (h12 hw)) _ (h12 ha)]
        _ = tr ((∑ i, u i * y * e 1 * star (u i)) * (a * w)) := by
            rw [← mul_assoc, hcomm a ha, mul_assoc]
        _ = tr (e 1) * tr ((∑ i, u i * y * star (u i)) * (a * w)) := hzc _ (mul_mem ha hw)
        _ = tr (e 1) * tr ((∑ i, u i * y * star (u i)) * a * w) := by rw [mul_assoc]
    exact mul_left_cancel₀ hτ h1
  obtain ⟨μ, hμ⟩ := hcentral _ hc1 hcc
  -- the two traces
  have ht1 : tr (e 1 * ∑ i, u i * y * e 1 * star (u i)) = tr (e 1) * tr y := by
    rw [h.tr_mul_comm 2 _ he _ hz2, Finset.sum_mul, map_sum]
    have h1 : ∀ i, tr (u i * y * e 1 * star (u i) * e 1) =
        tr (e 1) * tr (u i * F (star (u i)) * y) := by
      intro i
      have hus : star (u i) ∈ T 1 := star_mem (hu i)
      have h2 := h.e_mul_mul_e_eq 0 hus (hF _ hus) (hFtr _ hus)
      have h3 := hyc _ (hF _ hus)
      calc tr (u i * y * e 1 * star (u i) * e 1)
          = tr (u i * y * (e 1 * star (u i) * e 1)) := by simp only [mul_assoc]
        _ = tr (u i * (y * F (star (u i))) * e 1) := by
            rw [h2]
            simp only [mul_assoc]
        _ = tr (u i * F (star (u i)) * y * e 1) := by
            rw [← h3]
            simp only [mul_assoc]
        _ = tr (e 1) * tr (u i * F (star (u i)) * y) :=
            h.markov 0 _ (mul_mem (mul_mem (hu i) (h.mono 0 (hF _ hus))) hy)
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul]
    have h4 := hbasis 1 (one_mem _)
    simp only [mul_one] at h4
    rw [h4, one_mul]
  have ht2 : tr (∑ i, u i * y * e 1 * star (u i)) =
      tr (e 1) * tr (∑ i, u i * y * star (u i)) := by
    have := hzc 1 (one_mem _)
    rwa [mul_one, mul_one] at this
  have ht3 : tr y = tr (e 1) * μ := by
    have h1 := hext _ hzrc
    rw [ht1, ht2, hμ, map_smul, h.tr_one, smul_eq_mul, mul_one] at h1
    exact mul_left_cancel₀ hτ h1
  -- conclusion
  have hS := h.smul_sum_mul_star_eq_one 0 hu hF hFtr hbasis
  calc ∑ i, u i * y * star (u i) = μ • (1 : B) := hμ
    _ = μ • (tr (e 1) • ∑ i, u i * star (u i)) := by rw [hS]
    _ = tr y • ∑ i, u i * star (u i) := by rw [smul_smul, ht3, mul_comm]

end Extremal

/-! ### A matching of a tracial λ-lattice with a Jones tower -/

section Matching

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {N M : VonNeumannAlgebra H}
  {G : LambdaLattice 𝔄}

/-- The relative commutants of a tower lie in the union of those of its bottom level. -/
theorem Tower.mem_iSup_relativeCommutant (h : IsAlgebraicJonesTower T e tr) {i j : ℕ} {y : B}
    (hy : y ∈ relativeCommutant (T i) (T j)) :
    y ∈ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) :=
  le_iSup (fun j => relativeCommutant (T 0) (T j)) j
    (mem_relativeCommutant_of_le (h.mono_le (Nat.zero_le i)) le_rfl hy)

/-- Under a matching, the first Jones projection of the tower is independent of
`(T 1)' ∩ T 2` for the trace: the law `cond_e'` of the λ-lattice, read in the tower. -/
theorem Tower.tr_e_one_mul_eq_of_matching (hT : IsJonesTower N M T e tr)
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφ : ∀ i j x, x ∈ G.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j))
    (hφe : ∀ j, (φ (G.e j) : B) = e j) (hφtr : ∀ x, G.tr x = tr (φ x)) {y : B}
    (hy : y ∈ relativeCommutant (T 1) (T 2)) : tr (e 1 * y) = tr (e 1) * tr y := by
  have hV := Tower.mem_iSup_relativeCommutant hT.isAlgebraic hy
  have ha : φ.symm ⟨y, hV⟩ ∈ G.alg 1 2 := by
    rw [hφ 1 2, φ.apply_symm_apply]
    exact hy
  have h1 : G.tr (G.e 1 * φ.symm ⟨y, hV⟩) = G.tr (G.e 1) * G.tr (φ.symm ⟨y, hV⟩) := by
    have h2 := G.tr_cond_mul 1 2 (G.e 1) _ ha
    rw [G.cond_e' 1 2 le_rfl le_rfl, smul_mul_assoc, one_mul, map_smul, smul_eq_mul] at h2
    rw [← h2, G.tr_e le_rfl]
  rw [hφtr, hφtr, hφtr, map_mul, φ.apply_symm_apply] at h1
  rw [← hφe 1]
  exact h1

/-- **Extremality from the first Jones projection.** If in a Jones tower of `N ⊆ M` the first
Jones projection is independent of `(T 1)' ∩ T 2` for the trace, then the trace of the commutant
of `N` and the trace of `M` agree on `N' ∩ M`: the inclusion is extremal. -/
theorem Tower.isExtremal_of_tr_e_one_mul_eq (hJ : IsJonesTower N M T e tr)
    (hind : ∀ z ∈ relativeCommutant (T 1) (T 2), tr (e 1 * z) = tr (e 1) * tr z) :
    IsExtremal N M := by
  obtain ⟨ι, hι, hιtr⟩ := hJ.exists_equiv
  refine ⟨hJ.isIIOneFactor_fst, hJ.isIIOneFactor_snd, hJ.le, hJ.index_ne_top,
    fun τ E n b hτ hE hb x hxM hxN => ?_⟩
  obtain ⟨-, ⟨hNM, hEN, -, -, -, hEbim, -⟩, hEτ⟩ := hE
  obtain ⟨hbM, hbx⟩ := hb
  have hEM : ∀ m : M.toStarSubalgebra, E m ∈ M := fun m => hNM (hEN _ m.2)
  have hsurj : ∀ z ∈ T 1, ∃ m : M.toStarSubalgebra, (ι m : B) = z := fun z hz => by
    obtain ⟨m, hm⟩ := ι.surjective ⟨z, hz⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  -- the expectation, carried to the tower
  classical
  let F : B → B := fun z =>
    if hz : z ∈ T 1 then (ι ⟨E (ι.symm ⟨z, hz⟩ : M.toStarSubalgebra), hEM _⟩ : B) else 0
  have hFι : ∀ m : M.toStarSubalgebra, F (ι m : B) = (ι ⟨E m, hEM m⟩ : B) := by
    intro m
    simp only [F, dif_pos (ι m).2, Subtype.coe_eta, StarAlgEquiv.symm_apply_apply]
  have hF : ∀ z ∈ T 1, F z ∈ T 0 := by
    intro z hz
    obtain ⟨m, rfl⟩ := hsurj z hz
    rw [hFι]
    exact (hι ⟨E m, hEM m⟩).2 (hEN _ m.2)
  have hFtr : ∀ z ∈ T 1, ∀ s ∈ T 0, tr (F z * s) = tr (z * s) := by
    intro z hz s hs
    obtain ⟨m, rfl⟩ := hsurj z hz
    obtain ⟨n', rfl⟩ := hsurj s (hJ.isAlgebraic.mono 0 hs)
    have hn : (n' : H →L[ℂ] H) ∈ N := (hι n').1 hs
    rw [hFι]
    have h1 : tr ((ι ⟨E m, hEM m⟩ : B) * (ι n' : B)) = τ (E m * n') := by
      have h0 := hιtr τ hτ (⟨E m, hEM m⟩ * n')
      rw [map_mul] at h0
      exact h0
    have h2 : tr ((ι m : B) * (ι n' : B)) = τ ((m : H →L[ℂ] H) * n') := by
      have h0 := hιtr τ hτ (m * n')
      rw [map_mul] at h0
      exact h0
    have h3 := hEbim 1 (one_mem N) m m.2 n' hn
    rw [one_mul, one_mul] at h3
    rw [h1, h2, ← h3, hEτ _ (mul_mem m.2 n'.2)]
  have hbasis : ∀ z ∈ T 1, ∑ i, (ι ⟨b i, hbM i⟩ : B) * F (star (ι ⟨b i, hbM i⟩ : B) * z) = z := by
    intro z hz
    obtain ⟨m, rfl⟩ := hsurj z hz
    have h1 : ∀ i, (ι ⟨b i, hbM i⟩ : B) * F (star (ι ⟨b i, hbM i⟩ : B) * (ι m : B)) =
        (ι (⟨b i, hbM i⟩ * ⟨E ((star ⟨b i, hbM i⟩ * m : M.toStarSubalgebra) : H →L[ℂ] H),
          hEM _⟩) : B) := by
      intro i
      have h2 : star (ι ⟨b i, hbM i⟩ : B) * (ι m : B) = (ι (star ⟨b i, hbM i⟩ * m) : B) := by
        rw [map_mul, map_star]
        rfl
      rw [h2, hFι, map_mul]
      rfl
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    have h3 : ∑ i, (⟨b i, hbM i⟩ : M.toStarSubalgebra) *
        ⟨E ((star ⟨b i, hbM i⟩ * m : M.toStarSubalgebra) : H →L[ℂ] H), hEM _⟩ = m := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [MulMemClass.coe_mul, StarMemClass.coe_star]
      exact hbx m m.2
    rw [← AddSubmonoidClass.coe_finsetSum, ← map_sum, h3]
  have hcentral : ∀ c ∈ T 1, (∀ a ∈ T 1, a * c = c * a) → ∃ μ : ℂ, c = μ • (1 : B) := by
    intro c hc hca
    obtain ⟨m, rfl⟩ := hsurj c hc
    have h3 : (m : H →L[ℂ] H) ∈ M.commutant := by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro g hg
      have h4 := hca _ (ι ⟨g, hg⟩).2
      have h5 : ι (⟨g, hg⟩ * m) = ι (m * ⟨g, hg⟩) := by
        apply Subtype.ext
        rw [map_mul, map_mul]
        exact h4
      exact congrArg Subtype.val (ι.injective h5)
    obtain ⟨μ, hμ⟩ := hJ.isIIOneFactor_snd.1 m m.2 h3
    have h6 : m = μ • (1 : M.toStarSubalgebra) := Subtype.ext hμ
    refine ⟨μ, ?_⟩
    rw [h6, map_smul, map_one]
    rfl
  have hyc : ∀ s ∈ T 0, s * (ι ⟨x, hxM⟩ : B) = (ι ⟨x, hxM⟩ : B) * s := by
    intro s hs
    obtain ⟨n', rfl⟩ := hsurj s (hJ.isAlgebraic.mono 0 hs)
    have hn : (n' : H →L[ℂ] H) ∈ N := (hι n').1 hs
    have h1 : n' * (⟨x, hxM⟩ : M.toStarSubalgebra) = ⟨x, hxM⟩ * n' :=
      Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.1 hxN _ hn)
    have h2 := congrArg (fun z => (ι z : B)) h1
    simp only [map_mul] at h2
    exact h2
  have hA := Tower.sum_mul_mul_star_eq hJ.isAlgebraic (fun i => (ι ⟨b i, hbM i⟩).2) hF hFtr
    hbasis hcentral hind
    (ι ⟨x, hxM⟩).2 hyc
  rw [hιtr τ hτ ⟨x, hxM⟩] at hA
  -- back to `M`
  have hB : ι (∑ i, (⟨b i, hbM i⟩ : M.toStarSubalgebra) * ⟨x, hxM⟩ * star ⟨b i, hbM i⟩) =
      ι (τ x • ∑ i, (⟨b i, hbM i⟩ : M.toStarSubalgebra) * star ⟨b i, hbM i⟩) := by
    apply Subtype.ext
    simp only [map_sum, map_mul, map_star, map_smul, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul, StarMemClass.coe_star, SetLike.val_smul]
    exact hA
  have hC := congrArg (fun z : M.toStarSubalgebra => (z : H →L[ℂ] H)) (ι.injective hB)
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, StarMemClass.coe_star,
    SetLike.val_smul] at hC
  exact hC

/-- **An inclusion matched with a tracial λ-lattice is extremal.** The law `cond_e'` of a
λ-lattice, read in the Jones tower, says that the trace of the commutant of `N` and the trace
of `M` agree on `N' ∩ M`. -/
theorem Tower.isExtremal_of_matching (hJ : IsJonesTower N M T e tr)
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφ : ∀ i j x, x ∈ G.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j))
    (hφe : ∀ j, (φ (G.e j) : B) = e j) (hφtr : ∀ x, G.tr x = tr (φ x)) : IsExtremal N M := by
  exact Tower.isExtremal_of_tr_e_one_mul_eq hJ fun z hz =>
    Tower.tr_e_one_mul_eq_of_matching hJ φ hφ hφe hφtr hz

/-- Under a matching, the trace-preserving expectation of the λ-lattice onto `A i j` goes, on
`A i (j + 1)`, to the conditional expectation of `T (j + 1)` onto `T j`. -/
theorem Tower.apply_cond_eq_cexp_of_matching (hT : IsJonesTower N M T e tr)
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφ : ∀ i j x, x ∈ G.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j))
    (hφtr : ∀ x, G.tr x = tr (φ x)) {i j : ℕ} (hij : i ≤ j) {x : 𝔄}
    (hx : x ∈ G.alg i (j + 1)) : (φ (G.cond i j x) : B) = cexp T tr j (φ x) := by
  have h := hT.isAlgebraic
  have hx' := (hφ i (j + 1) x).1 hx
  have hy : cexp T tr j (φ x) ∈ relativeCommutant (T i) (T j) :=
    cexp_mem_relativeCommutant h hij hx'
  have hV := Tower.mem_iSup_relativeCommutant h hy
  have hmem : φ.symm ⟨_, hV⟩ ∈ G.alg i j := by
    rw [hφ i j, φ.apply_symm_apply]
    exact hy
  have key : G.cond i j x = φ.symm ⟨_, hV⟩ := by
    refine G.cond_eq_of_tr_mul_eq hmem fun z hz => ?_
    rw [hφtr, hφtr, map_mul, map_mul, φ.apply_symm_apply]
    exact tr_cexp_mul h (mem_of_mem_relativeCommutant hx')
      (mem_of_mem_relativeCommutant ((hφ i j z).1 hz))
  rw [key, φ.apply_symm_apply]

/-- Under a matching, the trace-preserving expectation of the λ-lattice onto `A (m + 2) j`
goes, on `A (m + 1) j`, to the vertical expectation of the tower at the level `m + 1`: both are
implemented by the Jones projection `e (m + 1)`. -/
theorem Tower.apply_cond_eq_lexp_of_matching (hT : IsJonesTower N M T e tr)
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφ : ∀ i j x, x ∈ G.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j))
    (hφe : ∀ j, (φ (G.e j) : B) = e j) {m j : ℕ} {x : 𝔄} (hx : x ∈ G.alg (m + 1) j) :
    (φ (G.cond (m + 2) j x) : B) = lexp T e tr (m + 1) (φ x) := by
  have h := hT.isAlgebraic
  have hx' := (hφ (m + 1) j x).1 hx
  have hc := (mem_relativeCommutant_iff.1 hx').2
  rcases Nat.lt_or_ge (m + 1) j with hj | hj
  · have h1 := e_mul_mul_e_eq_lexp h hc
    have h2 := G.e_mul_mul_e' (m + 1) j (by omega) hj x hx
    have h3 : e (m + 1) * (φ x : B) * e (m + 1) = (φ (G.cond (m + 2) j x) : B) * e (m + 1) := by
      have h4 := congrArg (fun y => (φ y : B)) h2
      simp only [map_mul] at h4
      rw [← hφe (m + 1)]
      exact h4
    have hl : lexp T e tr (m + 1) (φ x) ∈ relativeCommutant (T (m + 2)) (T j) :=
      lexp_mem_relativeCommutant h hj hx'
    have hg : (φ (G.cond (m + 2) j x) : B) ∈ relativeCommutant (T (m + 2)) (T j) :=
      (hφ (m + 2) j _).1 (G.cond_mem (m + 2) j x)
    have hd : ∀ s ∈ T (m + 1),
        ((φ (G.cond (m + 2) j x) : B) - lexp T e tr (m + 1) (φ x)) * s =
          s * ((φ (G.cond (m + 2) j x) : B) - lexp T e tr (m + 1) (φ x)) := fun s hs => by
      have hs2 : s ∈ T (m + 2) := h.mono (m + 1) hs
      rw [sub_mul, mul_sub, (mem_relativeCommutant_iff.1 hg).2 s hs2,
        (mem_relativeCommutant_iff.1 hl).2 s hs2]
    have h0 : ((φ (G.cond (m + 2) j x) : B) - lexp T e tr (m + 1) (φ x)) *
        (if (1 : ℕ) = 0 then (0 : B) else e (m + 1)) = 0 := by
      rw [if_neg Nat.one_ne_zero, sub_mul, ← h3, h1, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_mul_e_one (h.restart m) hd h0)
  · have hx2 : x ∈ G.alg (m + 2) j := by
      rw [G.alg_eq_bot (m + 1) j hj] at hx
      exact (bot_le : (⊥ : StarSubalgebra ℂ 𝔄) ≤ _) hx
    rw [G.cond_of_mem hx2]
    exact (lexp_of_comm h (mem_relativeCommutant_iff.1 ((hφ (m + 2) j x).1 hx2)).2).symm

/-- Under a matching, the trace-preserving expectation of the λ-lattice onto `A 1 j` goes, on
`A 0 j`, to the map `x ↦ τ • ∑ k, a k * x * b k`, for dual bases of `T 1` over `T 0` at which
the tower is extremal. -/
theorem Tower.apply_cond_one_eq_of_matching (hT : IsJonesTower N M T e tr)
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφ : ∀ i j x, x ∈ G.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j))
    (hφtr : ∀ x, G.tr x = tr (φ x)) {n : ℕ} {a b : Fin n → B} (hab : IsBasisPair T e a b)
    (hext : ∀ y ∈ relativeCommutant (T 0) (T 1),
      ∑ k, a k * y * b k = ((tr (e 1))⁻¹ * tr y) • (1 : B)) {j : ℕ} {x : 𝔄}
    (hx : x ∈ G.alg 0 j) :
    (φ (G.cond 1 j x) : B) = tr (e 1) • ∑ k, a k * (φ x : B) * b k := by
  have h := hT.isAlgebraic
  have hE := isTraceExpectation_sum_mul_mul h hab hext
    (exists_eq_smul_one_of_mem_relativeCommutant_zero hT) j
  have hx' := (hφ 0 j x).1 hx
  have hmem : tr (e 1) • ∑ k, a k * (φ x : B) * b k ∈ relativeCommutant (T 1) (T j) :=
    (hE.apply_mem _ hx').1
  have htr : ∀ z ∈ relativeCommutant (T 1) (T j),
      tr (z * tr (e 1) • ∑ k, a k * (φ x : B) * b k) = tr (z * (φ x : B)) :=
    (hE.apply_mem _ hx').2
  have hV := Tower.mem_iSup_relativeCommutant h hmem
  have hm : φ.symm ⟨_, hV⟩ ∈ G.alg 1 j := by
    rw [hφ 1 j, φ.apply_symm_apply]
    exact hmem
  have key : G.cond 1 j x = φ.symm ⟨_, hV⟩ := by
    refine G.cond_eq_of_tr_mul_eq hm fun z hz => ?_
    rw [hφtr, hφtr, map_mul, map_mul, φ.apply_symm_apply]
    have hz' := (hφ 1 j z).1 hz
    have h1 : tr ((tr (e 1) • ∑ k, a k * (φ x : B) * b k) * (φ z : B)) =
        tr ((φ x : B) * (φ z : B)) := by
      rw [hE.tr_mul_comm _ (hE.le hmem) _ (hE.le hz'), htr _ hz',
        hE.tr_mul_comm _ (hE.le hz') _ hx']
    exact h1
  rw [key, φ.apply_symm_apply]

/-- **A matching is a realisation of the underlying λ-lattice of commuting squares.** If `φ`
matches the tracial λ-lattice `G` with the relative commutants of a Jones tower of `N ⊆ M`
(algebras, Jones projections and trace), then `φ` carries the horizontal expectations of `G`
to expectations that preserve the trace of the tower against each `T j`, and its vertical
expectations to the maps `x ↦ τ • ∑ k, a k * x * b k` for dual bases `a`, `b` of `T (i + 1)`
over `T i`. -/
theorem Tower.realises_toCommutingSquareLattice_of_matching (hT : IsJonesTower N M T e tr)
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφ : ∀ i j x, x ∈ G.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j))
    (hφe : ∀ j, (φ (G.e j) : B) = e j) (hφtr : ∀ x, G.tr x = tr (φ x)) :
    (∀ i j (x : G.toCommutingSquareLattice.alg i (j + 1)), ∀ z ∈ T j,
        tr (φ (G.toCommutingSquareLattice.condR i j x) * z) = tr (φ x * z)) ∧
      ∀ i, ∃ (n : ℕ) (a b : Fin n → B), (∀ k, a k ∈ T (i + 1)) ∧ (∀ k, b k ∈ T (i + 1)) ∧
        ∑ k, a k * e (i + 1) * b k = 1 ∧
        ∀ j (x : G.toCommutingSquareLattice.alg i j),
          (φ (G.toCommutingSquareLattice.condL i j x) : B) = tr (e 1) • ∑ k, a k * φ x * b k := by
  have hA := hT.isAlgebraic
  have hext := Tower.isExtremal_of_matching hT φ hφ hφe hφtr
  refine ⟨fun i j x z hz => ?_, fun i => ?_⟩
  · show tr ((φ (G.cond i j x) : B) * z) = tr ((φ x : B) * z)
    rcases Nat.lt_or_ge j i with hji | hij
    · have hx0 : (x : 𝔄) ∈ G.alg i j := by
        have h2 : (x : 𝔄) ∈ G.alg i (j + 1) := x.2
        rw [G.alg_eq_bot i (j + 1) hji] at h2
        exact (bot_le : (⊥ : StarSubalgebra ℂ 𝔄) ≤ _) h2
      rw [G.cond_of_mem hx0]
    · rw [Tower.apply_cond_eq_cexp_of_matching hT φ hφ hφtr hij x.2]
      exact tr_cexp_mul hA (mem_of_mem_relativeCommutant ((hφ i (j + 1) x).1 x.2)) hz
  · rcases i with _ | m
    · obtain ⟨n, a, b, hab, hab'⟩ := exists_isBasisPair_of_isExtremal hT hext
      exact ⟨n, a, b, hab.1, hab.2.1, hab.2.2, fun j x =>
        Tower.apply_cond_one_eq_of_matching hT φ hφ hφtr hab hab' x.2⟩
    · obtain ⟨n, a, b, hab⟩ := exists_isBasisPairAt hA (m + 1)
      refine ⟨n, a, b, hab.1, hab.2.1, hab.2.2, fun j x => ?_⟩
      show (φ (G.cond (m + 2) j x) : B) = _
      rw [Tower.apply_cond_eq_lexp_of_matching hT φ hφ hφe x.2]
      exact lexp_apply hA hab (mem_relativeCommutant_iff.1 ((hφ (m + 1) j x).1 x.2)).2

/-- **A realisation of the underlying λ-lattice of commuting squares matches the traces.** If
`φ` carries the horizontal expectations of the tracial λ-lattice `G` to expectations that
preserve the trace of a Jones tower, then it carries the trace of `G` to the trace of the
tower: the trace of `G` is the composite of its horizontal expectations. -/
theorem Tower.tr_eq_of_realises_toCommutingSquareLattice (hT : IsJonesTower N M T e tr)
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφr : ∀ i j (x : G.toCommutingSquareLattice.alg i (j + 1)), ∀ z ∈ T j,
      tr (φ (G.toCommutingSquareLattice.condR i j x) * z) = tr (φ x * z)) (x : 𝔄) :
    G.tr x = tr (φ x) := by
  have key : ∀ n x, x ∈ G.alg 0 n → G.tr x = tr (φ x) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [G.alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at hx
      obtain ⟨c, rfl⟩ := hx
      rw [G.tr_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      show c = tr (c • (1 : B))
      rw [map_smul, hT.isAlgebraic.tr_one, smul_eq_mul, mul_one]
    | succ n ih =>
      intro x hx
      have h1 := hφr 0 n ⟨x, hx⟩ 1 (one_mem _)
      rw [mul_one, mul_one] at h1
      rw [← G.tr_cond 0 n x, ih _ (G.cond_mem 0 n x)]
      exact h1
  obtain ⟨n, hn⟩ := G.exists_mem_alg x
  exact key n x hn

end Matching

end Subfactor
