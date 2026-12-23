/-
The first page of a filtered complex of degree type.
-/
import Canon.Lemmas.Homology.FirstPage
import Canon.Lemmas.Khovanov.BatsonSeedComplex
import Canon.Lemmas.Khovanov.TotalHomology

/-!
# Pages of the deformed complex

For a perturbation of Khovanov's differential that raises the quantum steps, the graded pieces of
the filtration are the chains of one quantum degree, and the first page is Khovanov homology with
classes of one element corresponding.

## Main results

* `StandardForms.BatsonSeed.exists_gradedPiece_equiv`: the graded pieces.
* `StandardForms.BatsonSeed.exists_pageOne_equiv`: the first page, pinned on classes.
-/

open scoped DirectSum

namespace StandardForms

namespace BatsonSeed

open Diagram KhovanovB FilteredComplex DegreeTotal

variable {R : Type*} [CommRing R] {D : PD} {o : D.Orientation} {j : ℤ} {p : ℤ}
  {G : ℤ → Submodule R (EnhancedState D → R)}
  {d₁ : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R)}

/-- The part in the quantum degree `j` commutes with Khovanov's differential. -/
theorem restr_quantum_differential (hD : D.IsPlanar) (f : EnhancedState D → R) :
    restr R (fun x => x.quantumDegree o) j (differential R D f) =
      differential R D (restr R (fun x => x.quantumDegree o) j f) :=
  restr_map (e := Equiv.refl ℤ) (fun _ _ => mem_quantumGrading_iff_forall o)
    (fun k f hf => (differential_mem_gradings hD o).2 k f hf) j f

variable (hD : D.IsPlanar)
  (hG : ∀ p f, f ∈ G p ↔
    ∀ x, f x ≠ 0 → x.quantumDegree o - (Fintype.card D.Component : ℤ) ≤ -2 * p)
  (hj : j = (Fintype.card D.Component : ℤ) - 2 * p)
  (hd₁ : ∀ q, ∀ f ∈ G q, d₁ f ∈ G (q + 1))

include hG hj in
/-- The chains of the quantum degree of a step lie in the step. -/
theorem quantumGrading_le_step : quantumGrading R D o j ≤ G p := fun f hf =>
  (hG p f).2 fun x hx => by
    have := (mem_quantumGrading_iff_forall o).1 hf x hx
    omega

include hG hj in
/-- The next step has no part in the quantum degree of a step. -/
theorem restr_quantum_eq_zero {f : EnhancedState D → R} (hf : f ∈ G (p + 1)) :
    restr R (fun x => x.quantumDegree o) j f = 0 := by
  funext x
  rw [restr_apply]
  split_ifs with hx
  · by_contra hne
    have := (hG _ f).1 hf x hne
    omega
  · rfl

include hD hG hj in
/-- A step is its quantum degree plus the next step. -/
theorem sub_restr_quantum_mem {f : EnhancedState D → R} (hf : f ∈ G p) :
    f - restr R (fun x => x.quantumDegree o) j f ∈ G (p + 1) :=
  (hG _ _).2 fun x hx => by
    rw [Pi.sub_apply, restr_apply] at hx
    split_ifs at hx with hxq
    · simp at hx
    · rw [sub_zero] at hx
      have := (hG p f).1 hf x hx
      obtain ⟨k, hk⟩ := even_quantumDegree_sub_card hD o x
      omega

include hD hG hj hd₁ in
/-- **The graded pieces** of the filtration are the chains of one quantum degree with Khovanov's
differential. -/
theorem exists_gradedPiece_equiv :
    ∃ φ : (↥(G p) ⧸ (G (p + 1)).submoduleOf (G p)) ≃ₗ[R] ↥(quantumGrading R D o j),
      (∀ (x : ↥(G p)) (y : ↥(quantumGrading R D o j)),
        (x : EnhancedState D → R) = y → φ (Submodule.Quotient.mk x) = y) ∧
      ∀ x y : ↥(G p), (y : EnhancedState D → R) = (differential R D + d₁) x →
        (φ (Submodule.Quotient.mk y) : EnhancedState D → R) =
          differential R D (φ (Submodule.Quotient.mk x) : EnhancedState D → R) := by
  let ψ : ↥(G p) →ₗ[R] ↥(quantumGrading R D o j) :=
    LinearMap.codRestrict _ (restr R (fun x => x.quantumDegree o) j ∘ₗ (G p).subtype) fun z =>
      restr_mem (fun k _ => mem_quantumGrading_iff_forall o) j _
  have hker : LinearMap.ker ψ = (G (p + 1)).submoduleOf (G p) := by
    ext z
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    show restr R (fun x => x.quantumDegree o) j (z : EnhancedState D → R) = 0 ↔ _
    refine ⟨fun h => ?_, fun h => restr_quantum_eq_zero hG hj h⟩
    have h' := sub_restr_quantum_mem hD hG hj z.2
    rwa [h, sub_zero] at h'
  have hsurj : Function.Surjective ψ := fun y =>
    ⟨⟨y, quantumGrading_le_step hG hj y.2⟩,
      Subtype.ext (restr_of_mem (fun k _ => mem_quantumGrading_iff_forall o) y.2)⟩
  refine ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (ψ.quotKerEquivOfSurjective hsurj),
    fun x y hxy => Subtype.ext ?_, fun x y hxy => ?_⟩
  · show restr R (fun x => x.quantumDegree o) j (x : EnhancedState D → R) = _
    rw [hxy]
    exact restr_of_mem (fun k _ => mem_quantumGrading_iff_forall o) y.2
  · show restr R (fun x => x.quantumDegree o) j (y : EnhancedState D → R) =
      differential R D (restr R (fun x => x.quantumDegree o) j (x : EnhancedState D → R))
    rw [hxy, LinearMap.add_apply, map_add, restr_quantum_eq_zero hG hj (hd₁ p _ x.2), add_zero]
    exact restr_quantum_differential hD _

/-- The shifted piece of the bracket is the chains of one bidegree. -/
theorem mem_shiftedPiece_iff {i k : ℤ} {f : EnhancedState D → R} :
    f ∈ bracketPiece R D
        (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
        (k - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) ↔
      ∀ x, f x ≠ 0 → x.homologicalDegree o = i ∧ x.quantumDegree o = k := by
  rw [← bigradedCochains_eq_shiftedBracketPiece (R := R) o i k]
  exact mem_bigradedCochains_iff o

include hG hj hd₁ in
/-- The Khovanov cycles of the quantum degree of a step are cycles of the first page. -/
theorem shiftedPiece_inf_ker_le_cycles (i : ℤ) :
    LinearMap.ker (differential R D) ⊓ bracketPiece R D
        (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
        (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) ≤
      cycles (differential R D + d₁) G G 1 p := by
  rintro z ⟨hz, hz'⟩
  have hzG : z ∈ G p := quantumGrading_le_step hG hj
    ((mem_quantumGrading_iff_forall o).2 fun x hx => (mem_shiftedPiece_iff.1 hz' x hx).2)
  exact mem_cycles.2 ⟨hzG, by
    rw [LinearMap.add_apply, LinearMap.mem_ker.1 hz, zero_add]
    exact hd₁ p z hzG⟩

include hD hG hj hd₁ in
/-- **The first page is Khovanov homology**, the class of a cycle of one bidegree going to its
class. -/
theorem exists_pageOne_equiv :
    ∃ φ : page (differential R D + d₁) (differential R D + d₁) G G G 1 p ≃ₗ[R]
        ⨁ i : ℤ, KhovanovB.homology R D o i j,
      ∀ (i : ℤ) (x : ↥(cycles (differential R D + d₁) G G 1 p))
        (y : ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D
          (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
          (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
            2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card))),
        (x : EnhancedState D → R) = y →
          φ (Submodule.Quotient.mk x) =
            DirectSum.lof R ℤ (fun i => KhovanovB.homology R D o i j) i
              (Submodule.Quotient.mk y) := by
  classical
  have hA : ∀ (i : ℤ) (f : EnhancedState D → R), f ∈ homologicalGrading R D o i ↔
      ∀ x, f x ≠ 0 → x.homologicalDegree o = i := fun _ _ => mem_homologicalGrading_iff_forall o
  have hB : ∀ (k : ℤ) (f : EnhancedState D → R), f ∈ quantumGrading R D o k ↔
      ∀ x, f x ≠ 0 → x.quantumDegree o = k := fun _ _ => mem_quantumGrading_iff_forall o
  set d₀ := differential R D
  -- the part in one bidegree
  let part : ℤ → (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) := fun i =>
    restr R (fun x => x.homologicalDegree o) i ∘ₗ restr R (fun x => x.quantumDegree o) j
  have hpart : ∀ i f, part i f ∈ bracketPiece R D
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) := fun i f =>
    mem_shiftedPiece_iff.2 fun x hx => by
      simp only [part, LinearMap.comp_apply, restr_apply] at hx
      split_ifs at hx with h1 h2
      · exact ⟨h1, h2⟩
      all_goals exact absurd rfl hx
  have hcomm : ∀ i f, part (i + 1) (d₀ f) = d₀ (part i f) := fun i f => by
    simp only [part, LinearMap.comp_apply]
    rw [restr_quantum_differential hD]
    exact restr_map (e := Equiv.addRight (1 : ℤ)) hA (differential_mem_gradings hD o).1 i _
  have hnext : ∀ i f, f ∈ G (p + 1) → part i f = 0 := fun i f hf => by
    rw [LinearMap.comp_apply, restr_quantum_eq_zero hG hj hf, map_zero]
  -- the class of a cycle
  let incl : ∀ i, KhovanovB.homology R D o i j →ₗ[R]
      page (d₀ + d₁) (d₀ + d₁) G G G 1 p := fun i =>
    Submodule.mapQ _ _ (Submodule.inclusion (shiftedPiece_inf_ker_le_cycles hG hj hd₁ i)) (by
      rintro z ⟨w, hw, hwz⟩
      change (z : EnhancedState D → R) ∈ boundaries (d₀ + d₁) (d₀ + d₁) G G G 1 p
      rw [add_sub_right_comm] at hw
      have hwG : w ∈ G p := quantumGrading_le_step hG hj
        ((hB j w).2 fun x hx => (mem_shiftedPiece_iff.1 hw x hx).2)
      have hdw : d₁ w ∈ G (p + 1) := hd₁ p w hwG
      refine mem_boundaries.2 ⟨-d₁ w, w, neg_mem hdw, ?_, ?_, ?_, ?_⟩
      · rw [map_neg, LinearMap.add_apply]
        refine neg_mem (add_mem ?_ ?_)
        · refine (hG _ _).2 fun x hx => ?_
          obtain ⟨y, hy, -, hq⟩ := exists_of_differential_ne_zero hD o hx
          have := (hG _ _).1 hdw y hy
          omega
        · refine (hG _ _).2 fun x hx => ?_
          have := (hG _ _).1 (hd₁ _ _ hdw) x hx
          omega
      · rw [sub_add_cancel]
        exact hwG
      · rw [LinearMap.add_apply]
        refine add_mem ?_ ?_
        · rw [hwz]
          exact (mem_cycles.1 (shiftedPiece_inf_ker_le_cycles hG hj hd₁ i z.2)).1
        · refine (hG _ _).2 fun x hx => ?_
          have := (hG _ _).1 hdw x hx
          omega
      · rw [LinearMap.add_apply, hwz]
        simp only [Submodule.subtype_apply]
        abel)
  let Ψ := DirectSum.toModule R ℤ _ incl
  -- the class of the part of a cycle in one bidegree
  let partCycle : ∀ i, ↥(cycles (d₀ + d₁) G G 1 p) →ₗ[R]
      ↥(LinearMap.ker d₀ ⊓ bracketPiece R D
        (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
        (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)) := fun i =>
    LinearMap.codRestrict _ (part i ∘ₗ (cycles (d₀ + d₁) G G 1 p).subtype) fun z => by
      refine ⟨LinearMap.mem_ker.2 ?_, hpart i _⟩
      obtain ⟨hz, hdz⟩ := mem_cycles.1 z.2
      rw [LinearMap.add_apply] at hdz
      have h0 : d₀ (z : EnhancedState D → R) ∈ G (p + 1) := by
        have := sub_mem hdz (hd₁ p _ hz)
        rwa [add_sub_cancel_right] at this
      rw [LinearMap.comp_apply, ← hcomm i, Submodule.subtype_apply, hnext _ _ h0]
  let back : ∀ i, page (d₀ + d₁) (d₀ + d₁) G G G 1 p →ₗ[R]
      KhovanovB.homology R D o i j := fun i =>
    Submodule.mapQ _ _ (partCycle i) (by
      intro z hz
      change (z : EnhancedState D → R) ∈ boundaries (d₀ + d₁) (d₀ + d₁) G G G 1 p at hz
      obtain ⟨a, b, ha, -, hb, -, hzab⟩ := mem_boundaries.1 hz
      rw [sub_add_cancel] at hb
      refine ⟨part (i - 1) b, ?_, ?_⟩
      · rw [add_sub_right_comm]
        exact hpart _ b
      · show d₀ (part (i - 1) b) = part i (z : EnhancedState D → R)
        rw [← hcomm, sub_add_cancel, hzab, LinearMap.add_apply, map_add, map_add,
          hnext i a ha, hnext i _ (hd₁ p b hb), zero_add, add_zero])
  have hleft : ∀ k, back k ∘ₗ Ψ = DirectSum.component R ℤ _ k := fun k => by
    refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun u => ?_
    simp only [Ψ, LinearMap.comp_apply, DirectSum.toModule_lof]
    suffices h : back k (incl i u) = if hik : i = k then hik ▸ u else 0 by
      rw [h, DirectSum.component.of]
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
    have hzq : restr R (fun x => x.quantumDegree o) j (z : EnhancedState D → R) = z :=
      restr_of_mem hB ((hB j _).2 fun x hx => (mem_shiftedPiece_iff.1 z.2.2 x hx).2)
    have hzh : (z : EnhancedState D → R) ∈ homologicalGrading R D o i :=
      (hA i _).2 fun x hx => (mem_shiftedPiece_iff.1 z.2.2 x hx).1
    rcases eq_or_ne k i with rfl | hki
    · rw [dif_pos rfl]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      show part k (z : EnhancedState D → R) = z
      rw [LinearMap.comp_apply, hzq]
      exact restr_of_mem hA hzh
    · rw [dif_neg (Ne.symm hki)]
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      have h0 : part k (z : EnhancedState D → R) = 0 := by
        rw [LinearMap.comp_apply, hzq]
        exact restr_of_mem_ne hA hzh hki
      exact ⟨0, zero_mem _, (map_zero d₀).trans h0.symm⟩
  have hbij : Function.Bijective Ψ := by
    refine ⟨fun u v huv => DirectSum.ext_component R fun k => ?_, fun u => ?_⟩
    · rw [← hleft k, LinearMap.comp_apply, LinearMap.comp_apply, huv]
    · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ u
      obtain ⟨hz, hdz⟩ := mem_cycles.1 z.2
      refine ⟨∑ i ∈ Finset.univ.image (fun x : EnhancedState D => x.homologicalDegree o),
        DirectSum.lof R ℤ (fun i => KhovanovB.homology R D o i j) i
          (Submodule.Quotient.mk (partCycle i z)), ?_⟩
      have h1 : ∀ i, Ψ (DirectSum.lof R ℤ (fun i => KhovanovB.homology R D o i j) i
          (Submodule.Quotient.mk (partCycle i z))) =
          Submodule.mkQ _ (Submodule.inclusion (shiftedPiece_inf_ker_le_cycles hG hj hd₁ i)
            (partCycle i z)) := fun i =>
        (DirectSum.toModule_lof R (φ := incl) i (Submodule.Quotient.mk (partCycle i z))).trans rfl
      rw [map_sum, Finset.sum_congr rfl fun i _ => h1 i, ← map_sum]
      refine (Submodule.Quotient.eq _).2 ?_
      change ((∑ i ∈ _, Submodule.inclusion (shiftedPiece_inf_ker_le_cycles hG hj hd₁ i)
        (partCycle i z) : ↥(cycles (d₀ + d₁) G G 1 p)) : EnhancedState D → R) -
        (z : EnhancedState D → R) ∈ boundaries (d₀ + d₁) (d₀ + d₁) G G G 1 p
      rw [Submodule.coe_sum]
      have h2 : ∑ i ∈ Finset.univ.image (fun x : EnhancedState D => x.homologicalDegree o),
          part i (z : EnhancedState D → R) =
          restr R (fun x => x.quantumDegree o) j (z : EnhancedState D → R) :=
        sum_restr _ _ (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
      have h3 : ∑ i ∈ Finset.univ.image (fun x : EnhancedState D => x.homologicalDegree o),
          ((Submodule.inclusion (shiftedPiece_inf_ker_le_cycles hG hj hd₁ i) (partCycle i z) :
            ↥(cycles (d₀ + d₁) G G 1 p)) : EnhancedState D → R) =
          restr R (fun x => x.quantumDegree o) j (z : EnhancedState D → R) := h2
      rw [h3]
      have ha : restr R (fun x => x.quantumDegree o) j (z : EnhancedState D → R) -
          (z : EnhancedState D → R) ∈ G (p + 1) := by
        rw [← neg_sub]
        exact neg_mem (sub_restr_quantum_mem hD hG hj hz)
      refine mem_boundaries.2 ⟨_, 0, ha, ?_, zero_mem _, by simp, by simp⟩
      rw [LinearMap.add_apply]
      refine add_mem ((hG _ _).2 fun x hx => ?_) ((hG _ _).2 fun x hx => ?_)
      · obtain ⟨y, hy, -, hq⟩ := exists_of_differential_ne_zero hD o hx
        have := (hG _ _).1 ha y hy
        omega
      · have := (hG _ _).1 (hd₁ _ _ ha) x hx
        omega
  refine ⟨(LinearEquiv.ofBijective Ψ hbij).symm, fun i x y hxy => ?_⟩
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
  refine Eq.trans ?_ (DirectSum.toModule_lof R (φ := incl) i (Submodule.Quotient.mk y)).symm
  show Submodule.Quotient.mk x = Submodule.Quotient.mk
    (Submodule.inclusion (shiftedPiece_inf_ker_le_cycles hG hj hd₁ i) y)
  exact congrArg _ (Subtype.ext hxy)

end BatsonSeed

end StandardForms
