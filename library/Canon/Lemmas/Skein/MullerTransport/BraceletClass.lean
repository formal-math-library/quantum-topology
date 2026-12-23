/-
The class of Muller of a bracelet is carried along an isomorphism of marked surfaces.
-/
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Lemmas.Skein.MullerInclusion
import Canon.Skein.Muller.QuantumBracelet
import Canon.Skein.MullerFunctoriality

/-!
# Classes of bracelets under isomorphisms of marked surfaces

Let `Φ` be a homeomorphism of marked surfaces which is, with its inverse, an inclusion of marked
surfaces, and which keeps the clockwise order of germs.  The induced homomorphism of the skein
algebras is bijective and carries the class of Muller of the bracelet of a lamination `μ` to that
of the image of `μ`.

## Main results

* `Skein.MullerSkein.map_leftInverse`: the induced homomorphisms are inverse to each other.
* `Skein.MullerSkein.IsQuantumBracelet.IsProduct.image`: products of bracelet factors.
* `Skein.MullerSkein.isBraceletClass_image_iff`: classes of bracelets.
-/

open Set
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {M : Set S}

/-- A homeomorphism carries integer laminations to integer laminations of the image of the
marked points. -/
theorem IsIntegerLamination.image {μ : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ) (f : S ≃ₜ S') :
    IsIntegerLamination (f '' M) (Finsupp.equivMapDomain (Equiv.Set.congr f.toEquiv) μ) := by
  have hmem : ∀ D ∈ (Finsupp.equivMapDomain (Equiv.Set.congr f.toEquiv) μ).support,
      ∃ C ∈ μ.support, f '' C = D := fun D hD => by
    rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply, ← Finsupp.mem_support_iff] at hD
    exact ⟨_, hD, (Equiv.Set.congr f.toEquiv).apply_symm_apply D⟩
  refine ⟨fun D hD => ?_, fun D hD D' hD' hne => ?_⟩
  · obtain ⟨C, hC, rfl⟩ := hmem D hD
    refine ⟨(hμ.1 C hC).1.image f, ?_⟩
    rw [← Set.image_sdiff f.injective]
    exact (hμ.1 C hC).2.image f f.continuous.continuousOn
  · obtain ⟨C, hC, rfl⟩ := hmem D hD
    obtain ⟨C', hC', rfl⟩ := hmem D' hD'
    obtain ⟨h1, h2⟩ := hμ.2 C hC C' hC' fun e => hne (by rw [e])
    refine ⟨?_, fun h => h2 ?_⟩
    · rw [← Set.image_inter f.injective]
      exact Set.image_mono h1
    · simpa [Set.image_image] using h.image f.symm

end MarkedSurface

namespace Skein

namespace MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {P : Set S} {P' : Set S'}
  {R : Type*} [CommRing R]

/-- The homomorphism induced by an inclusion of marked surfaces on the class of a tangle. -/
theorem map_apply_mk {j : S → S'} (h : IsMarkedInclusion o o' P P' j) (q : Rˣ)
    (T : MarkedTangle I P) : map h R q (mk o P R q T) = mk o' P' R q (T.image h) :=
  Classical.choose_spec (exists_algHom_image h R q) T

/-- The homomorphism induced by an inverse inclusion is the inverse of the homomorphism. -/
theorem map_leftInverse {j : S → S'} {k : S' → S} (hj : IsMarkedInclusion o o' P P' j)
    (hk : IsMarkedInclusion o' o P' P k) (hkj : ∀ x, k (j x) = x) (q : Rˣ)
    (x : MullerSkein o P R q) : map hk R q (map hj R q x) = x := by
  induction x using induction_on with
  | hmk T =>
    rw [map_apply_mk, map_apply_mk]
    refine congrArg _ (StatedTangle.ext_of_fst_eq ?_)
    show Prod.map k (id : ℝ → ℝ) '' (Prod.map j (id : ℝ → ℝ) '' T.1.1) = T.1.1
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id T.1.1]
    exact Set.image_congr fun p _ => Prod.ext (hkj p.1) rfl
  | hzero => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

variable (Φ : S ≃ₜ S') (hj : IsMarkedInclusion o o' P P' Φ)
  (hinv : IsMarkedInclusion o' o P' P Φ.symm)

include hj hinv in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The marked points correspond. -/
theorem mem_iff_of_isMarkedInclusion (x : S) : Φ x ∈ P' ↔ x ∈ P :=
  ⟨fun h => by simpa using hinv.mapsTo _ h, hj.mapsTo x⟩

include hj hinv in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The image of the marked points is the set of marked points. -/
theorem image_eq_of_isMarkedInclusion : Φ '' P = P' :=
  Subset.antisymm (image_subset_iff.2 hj.mapsTo) fun y hy =>
    ⟨Φ.symm y, hinv.mapsTo y hy, Φ.apply_symm_apply y⟩

/-- The image of a band over a curve is the band over the image of the curve. -/
theorem IsQuantumBracelet.IsBandOver.image {j : S → S'} (h : IsMarkedInclusion o o' P P' j)
    {T : MarkedTangle I P} {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}
    (hT : IsQuantumBracelet.IsBandOver T γ η r) :
    IsQuantumBracelet.IsBandOver (T.image h) (j ∘ γ) η r := by
  obtain ⟨hr, hinj, himg, hpar⟩ := hT
  have hband : verticalBand (j ∘ γ) η r = Prod.map j (id : ℝ → ℝ) ∘ verticalBand γ η r := rfl
  refine ⟨hr, fun t ht t' ht' e => hinj t ht t' ht' (h.injective e), ?_, ?_⟩
  · show Prod.map j (id : ℝ → ℝ) '' T.1.1 = _
    rw [himg, hband, image_comp]
  · rw [hband]
    refine hpar.imp (fun hp => ?_) fun hp => ?_ <;>
    · have := hp.comp_prodMap h.contMDiff h.injective h.preserves h.mapsTo h.boundary h.component
      convert this using 2 with i

variable (hclock : ∀ (p : S) (c c' : ℝ → S),
    IsQuantumBracelet.IsClockwiseAt o' (Φ p) (Φ ∘ c) (Φ ∘ c') ↔
      IsQuantumBracelet.IsClockwiseAt o p c c')

include hclock in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The exponent of a pair of ends is kept. -/
theorem endPairExponent_image (p : S) (c c' : ℝ → S) :
    IsQuantumBracelet.endPairExponent o' (Φ p) (Φ ∘ c) (Φ ∘ c') =
      IsQuantumBracelet.endPairExponent o p c c' := by
  classical
  unfold IsQuantumBracelet.endPairExponent
  exact if_congr (hclock _ _ _) rfl (if_congr (hclock _ _ _) rfl rfl)

include hj hinv hclock in
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The exponent of Muller is kept. -/
theorem exponent_image {k : ℕ} (a : Fin k → ℤ) (γ : Fin k → ℝ → S) (η : Fin k → ℝ → ℝ) :
    IsQuantumBracelet.exponent o' P' a (fun i => Φ ∘ γ i) η =
      IsQuantumBracelet.exponent o P a γ η := by
  classical
  have hiff : ∀ x y : S, Φ x ∈ P' ∧ Φ y = Φ x ↔ x ∈ P ∧ y = x := fun x y => by
    rw [mem_iff_of_isMarkedInclusion Φ hj hinv, Φ.injective.eq_iff]
  have hiff' : ∀ x y : S, Φ x ∈ P' ∧ Φ x = Φ y ↔ x ∈ P ∧ x = y := fun x y => by
    rw [mem_iff_of_isMarkedInclusion Φ hj hinv, Φ.injective.eq_iff]
  have hg : ∀ (γ : ℝ → S) (b : Bool),
      IsQuantumBracelet.endGerm (Φ ∘ γ) b = Φ ∘ IsQuantumBracelet.endGerm γ b := fun _ _ => rfl
  have hself : ∀ (γ : ℝ → S) (η : ℝ → ℝ), IsQuantumBracelet.selfExponent o' P' (Φ ∘ γ) η =
      IsQuantumBracelet.selfExponent o P γ η := by
    intro γ η
    simp only [IsQuantumBracelet.selfExponent, hg, endPairExponent_image Φ hclock,
      Function.comp_apply]
    exact if_congr (hiff _ _) rfl rfl
  have hcross : ∀ γ γ' : ℝ → S, IsQuantumBracelet.crossExponent o' P' (Φ ∘ γ) (Φ ∘ γ') =
      IsQuantumBracelet.crossExponent o P γ γ' := by
    intro γ γ'
    simp only [IsQuantumBracelet.crossExponent, hg, endPairExponent_image Φ hclock,
      Function.comp_apply]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ =>
      if_congr (hiff' _ _) rfl rfl
  simp only [IsQuantumBracelet.exponent, hself, hcross]

include hinv hclock in
/-- A product of bracelet factors goes to a product of bracelet factors of the image. -/
theorem IsQuantumBracelet.IsProduct.image {q : Rˣ} {μ : Set S →₀ ℕ} {n : ℤ}
    {y : MullerSkein o P R q} (h : IsQuantumBracelet.IsProduct o P R q μ n y) :
    IsQuantumBracelet.IsProduct o' P' R q (Finsupp.equivMapDomain (Equiv.Set.congr Φ.toEquiv) μ) n
      (map hj R q y) := by
  classical
  obtain ⟨k, C, γ, η, r, T, hperm, hband, hn, hy⟩ := h
  set μ' := Finsupp.equivMapDomain (Equiv.Set.congr Φ.toEquiv) μ
  have hμ' : ∀ i, μ' (Φ '' C i) = μ (C i) := fun i => by
    show μ' ((Equiv.Set.congr Φ.toEquiv) (C i)) = _
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  have hemp : ∀ i, Φ '' C i ∩ P' = ∅ ↔ C i ∩ P = ∅ := fun i => by
    rw [← image_eq_of_isMarkedInclusion Φ hj hinv, ← image_inter Φ.injective, image_eq_empty]
  refine ⟨k, fun i => Φ '' C i, fun i => Φ ∘ γ i, η, r, fun i => (T i).image hj, ?_,
    fun i => ⟨by rw [image_comp, (hband i).1], (hband i).2.image hj⟩, ?_, ?_⟩
  · have h1 : List.ofFn (fun i => Φ '' C i) =
        (List.ofFn C).map (Equiv.Set.congr Φ.toEquiv) := by rw [List.map_ofFn]; rfl
    have hnd : (List.ofFn C).Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
    rw [h1, List.perm_ext_iff_of_nodup (hnd.map (Equiv.injective _)) (Finset.nodup_toList _)]
    intro D
    rw [List.mem_map, Finset.mem_toList, Finsupp.mem_support_iff,
      Finsupp.equivMapDomain_apply]
    constructor
    · rintro ⟨C₀, hC₀, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact Finsupp.mem_support_iff.1 (Finset.mem_toList.1 (hperm.mem_iff.1 hC₀))
    · intro hD
      exact ⟨_, hperm.mem_iff.2 (Finset.mem_toList.2 (Finsupp.mem_support_iff.2 hD)),
        Equiv.apply_symm_apply _ _⟩
  · simp only [hμ', hn, exponent_image Φ hj hinv hclock]
  · rw [hy, map_list_prod, List.map_ofFn]
    refine congrArg _ (congrArg List.ofFn (funext fun i => ?_))
    simp only [Function.comp_apply, hemp, hμ', apply_ite (map hj R q), map_pow, map_apply_mk,
      ← Polynomial.aeval_algHom_apply]

include hj hinv hclock in
/-- A class of Muller of a bracelet goes to the class of the bracelet of the image. -/
theorem IsBraceletClass.image {v : Rˣ} {μ : Set S →₀ ℕ} {x : MullerSkein o P R (v ^ 2)}
    (hE : Module.finrank ℝ E' = 2) (hb : P' ⊆ I'.boundary S') (h : IsBraceletClass o P R v μ x) :
    IsBraceletClass o' P' R v (Finsupp.equivMapDomain (Equiv.Set.congr Φ.toEquiv) μ)
      (map hj R (v ^ 2) x) := by
  obtain ⟨⟨-, hfin, -⟩, hμ, ⟨n, y, hy⟩, hall⟩ := h
  have himg := image_eq_of_isMarkedInclusion Φ hj hinv
  refine ⟨⟨hE, himg ▸ hfin.image Φ, hb⟩, himg ▸ hμ.image Φ,
    ⟨n, _, hy.image Φ hj hinv hclock⟩, fun m z hz => ?_⟩
  have hz' := hz.image Φ.symm hinv hj (fun p c c' => by
    rw [← hclock, Φ.apply_symm_apply]
    simp [Function.comp_def])
  have hback : Finsupp.equivMapDomain (Equiv.Set.congr Φ.symm.toEquiv)
      (Finsupp.equivMapDomain (Equiv.Set.congr Φ.toEquiv) μ) = μ := by
    ext C
    simp [Finsupp.equivMapDomain_apply, Set.image_image]
  rw [hback] at hz'
  rw [hall m _ hz', map_smul, map_leftInverse hinv hj Φ.apply_symm_apply]

include hj hinv hclock in
/-- An element is the class of Muller of a bracelet exactly when its image is. -/
theorem isBraceletClass_image_iff {v : Rˣ} {μ : Set S →₀ ℕ} {x : MullerSkein o P R (v ^ 2)}
    (hE : Module.finrank ℝ E = 2) (hE' : Module.finrank ℝ E' = 2) (hb : P ⊆ I.boundary S)
    (hb' : P' ⊆ I'.boundary S') :
    IsBraceletClass o' P' R v (Finsupp.equivMapDomain (Equiv.Set.congr Φ.toEquiv) μ)
      (map hj R (v ^ 2) x) ↔ IsBraceletClass o P R v μ x := by
  refine ⟨fun h => ?_, fun h => h.image Φ hj hinv hclock hE' hb'⟩
  have h' := h.image Φ.symm hinv hj (fun p c c' => by
    rw [← hclock, Φ.apply_symm_apply]
    simp [Function.comp_def]) hE hb
  rw [map_leftInverse hj hinv Φ.symm_apply_apply] at h'
  convert h' using 1
  ext C
  simp [Finsupp.equivMapDomain_apply, Set.image_image]

end MullerSkein

end Skein
