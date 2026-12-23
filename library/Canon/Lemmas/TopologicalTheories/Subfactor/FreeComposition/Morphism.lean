/-
The homomorphisms onto the projections of an intermediate sequence commute with all tangles.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.FreeComposition.Expectation
import Canon.Lemmas.Subfactor.Intermediate.BlockHom
import Canon.Lemmas.Subfactor.Intermediate.BlockSpanning
import Canon.Lemmas.TemperleyLieb.FussCatalan.TangleLoops
import Canon.TemperleyLieb.FussCatalan.PlanarMorphism

/-!
# The morphism of planar algebras of an intermediate sequence

Let `π` take the normalised block generators to the projections of an intermediate sequence in a
tower with a planar algebra. The two closings become multiples of the two expectations, so `π`
commutes with every tangle; its kernel consists of the negligible elements. These are the
statements of `Canon.Lemmas.Subfactor.Intermediate.PlanarMorphism` and of the first theorem of
`Canon.Lemmas.Subfactor.Intermediate.MorphismImage`, over the expectation lemmas that can be
imported together with the witnesses of standard invariants.

* `FarTopology.Subfactor.FreeComposition.isPlanarMorphism_of_hom`: the morphism;
* `FarTopology.Subfactor.FreeComposition.hom_eq_zero_iff`: the kernel.
-/

open TemperleyLiebB PlanarAlgebraB

namespace FarTopology.Subfactor.FreeComposition

open _root_.Subfactor _root_.Subfactor.Tower _root_.Subfactor.Intermediate

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {Q : ℕ → StarSubalgebra ℂ B}
  {f : ℕ → B} {a b : ℝ}
  {π : ∀ n, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n →ₐ[ℂ] B}

/-- Closing the last string becomes the expectation onto the level below. -/
theorem hom_closeRight (hR : BlockRelations a b)
    (ha : 0 < a) (hb : 0 < b) (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f
        (blockRho a b))
    (hτ : tr (e 1) = ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ))
    (hπ : ∀ n, ∀ j < n - 1, π n (normE a b n j) = e (j + 1) ∧ π n (normF a b n j) = f (j + 1))
    {E : ℕ → B → B} (hE : ∀ k, IsTraceExpectation tr (T k) (T (k + 1)) (E k)) (n : ℕ)
    (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] (n + 1)) :
    π n (FussCatalan.tangleMap ![(b : ℂ), (a : ℂ)] (TangleB.box x).closeRight) =
      ((a * b : ℝ) : ℂ) • E n (π (n + 1) x) := by
  obtain ⟨F, hF⟩ := FussCatalan.exists_linearMap_closeRight ![(b : ℂ), (a : ℂ)] n
  have hmem : ∀ (m : ℕ) (y : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] m), π m y ∈ T m := fun m y =>
    mem_of_mem_relativeCommutant (hom_mem_relativeCommutant hR h hs hπ m y)
  have hδ : ((a * b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  rw [hF x]
  induction x using induction_last hR n with
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, (hE n).apply_add (hmem _ x) (hmem _ y), smul_add]
  | smul c x hx =>
    rw [map_smul, map_smul, hx, map_smul, (hE n).apply_smul c (hmem _ x), smul_comm]
  | one =>
    rw [← hF 1, FussCatalan.tangleMap_closeRight_congr ![(b : ℂ), (a : ℂ)] (T' := 1)
      (by rw [FussCatalan.tangleMap_box, FussCatalan.tangleMap_one]),
      FussCatalan.tangleMap_closeRight_one, prod_loop, map_smul, map_one, map_one,
      apply_one (hE n)]
  | last m hm =>
    subst hm
    obtain ⟨hEe, hEf⟩ := rightExpectation_gen h hs (hE (m + 1))
    obtain ⟨hg2, hg1⟩ := blockGen_eq_smul_norm ha hb (n := m + 2) (j := m) (by omega)
    have hc : ((if Odd (m + 1) then a else b : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by split_ifs <;> positivity)
    refine ⟨smul_right_injective B hδ ?_, smul_right_injective B hc ?_⟩
    · beta_reduce
      rw [← map_smul, ← map_smul F, ← hg2, ← hF,
        FussCatalan.tangleMap_closeRight_blockGen ![(b : ℂ), (a : ℂ)] m.succ_pos le_rfl, (hπ _ m
            (by omega)).1, hEe,
        hτ]
      simp only [FussCatalan.ColourModel.inside_self, if_true, Finset.prod_const_one, one_smul,
        map_one, smul_smul]
      refine (one_smul ℂ (1 : B)).symm.trans (congrArg (· • (1 : B)) ?_)
      push_cast
      field_simp
    · beta_reduce
      rw [← map_smul, ← map_smul F, ← hg1, ← hF,
        FussCatalan.tangleMap_closeRight_blockGen ![(b : ℂ), (a : ℂ)] m.succ_pos one_le_two,
        FussCatalan.prod_inside_one, map_smul, map_one, (hπ _ m (by omega)).2, hEf, smul_smul,
        smul_smul]
      refine congrArg (· • (1 : B)) ?_
      rw [blockRho_eq]
      by_cases hm' : Even m <;> simp [hm', parity_simps] <;> field_simp
  | mul y z x hx =>
    have key : F (FussCatalan.incl ![(b : ℂ), (a : ℂ)] n y * x * FussCatalan.incl ![(b : ℂ),
        (a : ℂ)] n z) = y * F x * z := by
      rw [← hF, ← hF, FussCatalan.tangleMap_closeRight_congr ![(b : ℂ), (a : ℂ)]
          (T' := (TangleB.box y).addStrand * TangleB.box x * (TangleB.box z).addStrand)
          (by simp only [FussCatalan.tangleMap_mul, FussCatalan.tangleMap_addStrand,
            FussCatalan.tangleMap_box]),
        TangleB.closeRight_addStrand_mul_mul_addStrand, FussCatalan.tangleMap_mul,
        FussCatalan.tangleMap_mul, FussCatalan.tangleMap_box, FussCatalan.tangleMap_box]
    rw [key, map_mul, map_mul, hx, map_mul, map_mul, hom_incl hR hπ, hom_incl hR hπ,
      apply_mul_right (hE n) (hmem n z)
        (mul_mem (h.mono n (hmem n y)) (hmem _ x)),
      apply_mul_left (hE n) (hmem n y) (hmem _ x), mul_smul_comm, smul_mul_assoc]

/-- Closing the first string behind a new one becomes the expectation onto the commutant of
`T 1`. -/
theorem hom_capLeft (hR : BlockRelations a b) (ha : 0 < a) (hb : 0 < b)
    (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f (blockRho a b))
    (hτ : tr (e 1) = ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ))
    (hπ : ∀ n, ∀ j < n - 1, π n (normE a b n j) = e (j + 1) ∧ π n (normF a b n j) = f (j + 1))
    {E' : ℕ → B → B}
    (hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (E' k))
    (hgen : ∀ n, E' (n + 2) (e 1) = tr (e 1) • (1 : B) ∧
      E' (n + 2) (f 1) = blockRho a b 0 • (1 : B)) (n : ℕ)
    (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] (n + 1)) :
    π (n + 1) (FussCatalan.tangleMap ![(b : ℂ), (a : ℂ)] (TangleB.box x).capLeft) =
      ((a * b : ℝ) : ℂ) • E' (n + 1) (π (n + 1) x) := by
  obtain ⟨F, hF⟩ := FussCatalan.exists_linearMap_capLeft ![(b : ℂ), (a : ℂ)] n
  have hmem : ∀ y : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] (n + 1),
      π (n + 1) y ∈ relativeCommutant (T 0) (T (n + 1)) :=
    hom_mem_relativeCommutant hR h hs hπ (n + 1)
  have hδ : ((a * b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  rw [hF x]
  induction x using induction_first hR ha hb n with
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, (hE' _).apply_add (hmem x) (hmem y), smul_add]
  | smul c x hx =>
    rw [map_smul, map_smul, hx, map_smul, (hE' _).apply_smul c (hmem x), smul_comm]
  | one =>
    rw [← hF 1, FussCatalan.tangleMap_capLeft_congr ![(b : ℂ), (a : ℂ)] (T' := 1)
      (by rw [FussCatalan.tangleMap_box, FussCatalan.tangleMap_one]),
      FussCatalan.tangleMap_capLeft_one, prod_loop, map_smul, map_one, apply_one (hE' _)]
  | first hn =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨hEe, hEf⟩ := hgen m
    obtain ⟨hg2, hg1⟩ := blockGen_eq_smul_norm ha hb (n := m + 2) (j := 0) (by omega)
    have hc : ((if Odd (0 + 1) then a else b : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by split_ifs <;> positivity)
    refine ⟨smul_right_injective B hδ ?_, smul_right_injective B hc ?_⟩
    · beta_reduce
      rw [← map_smul, ← map_smul F, ← hg2, ← hF,
        FussCatalan.tangleMap_capLeft_blockGen ![(b : ℂ), (a : ℂ)] m.succ_pos le_rfl, (hπ _ 0
            (by omega)).1, hEe,
        hτ]
      simp only [FussCatalan.ColourModel.inside_self, if_true, Finset.prod_const_one, one_smul,
        map_one, smul_smul]
      refine (one_smul ℂ (1 : B)).symm.trans (congrArg (· • (1 : B)) ?_)
      push_cast
      field_simp
    · beta_reduce
      rw [← map_smul, ← map_smul F, ← hg1, ← hF,
        FussCatalan.tangleMap_capLeft_blockGen ![(b : ℂ), (a : ℂ)] m.succ_pos one_le_two,
        FussCatalan.prod_inside_one, map_smul, map_one, (hπ _ 0 (by omega)).2, hEf, smul_smul,
        smul_smul]
      refine congrArg (· • (1 : B)) ?_
      rw [blockRho_eq]
      simp
      field_simp
  | mul j hj hjn g hg x hx =>
    obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
    obtain ⟨c, r, hr₁, hr, hgc, hπg⟩ : ∃ (c : ℂ) (r : ℕ) (_ : 1 ≤ r) (hr : r ≤ 2),
        g = c • FussCatalan.blockGen ![(b : ℂ), (a : ℂ)] (n + 1) (p + 2) r (Nat.succ_pos _)
            (by omega) hr ∧
        π (n + 1) g ∈ relativeCommutant (T 1) (T (n + 1)) := by
      obtain ⟨hg2, hg1⟩ := blockGen_eq_smul_norm ha hb (n := n + 1) (j := p + 1) (by omega)
      have hd : ∀ y, y ∈ T (n + 1) → (∀ s ∈ T 1, s * y = y * s) →
          y ∈ relativeCommutant (T 1) (T (n + 1)) := fun y hy hc =>
        mem_relativeCommutant_iff.2 ⟨hy, hc⟩
      rcases hg with rfl | rfl
      · refine ⟨_, 2, one_le_two, le_rfl, (inv_smul_smul₀ hδ _).symm.trans (congrArg _ hg2.symm),
          ?_⟩
        rw [(hπ _ (p + 1) (by omega)).1]
        exact hd _ (h.e_mem_of_le (by omega)) fun s hs' =>
          (h.e_commute (p + 1) (h.mono_le (by omega) hs')).symm
      · refine ⟨_, 1, le_rfl, one_le_two, (inv_smul_smul₀
          (show ((if Odd (p + 1 + 1) then a else b : ℝ) : ℂ) ≠ 0 from
            Complex.ofReal_ne_zero.2 (by split_ifs <;> positivity)) _).symm.trans
                (congrArg _ hg1.symm), ?_⟩
        rw [(hπ _ (p + 1) (by omega)).2]
        obtain ⟨m, u, v, hbasis, -⟩ := (hs.intermediate (p + 1)).exists_basis
        exact hd _ (hs.f_mem h (by omega)) fun s hs' =>
          ((hs.projection (p + 1)).commute h hbasis
            (hbasis.le_left (h.mono_le (by omega) hs'))).symm
    obtain ⟨X, hX⟩ := FussCatalan.exists_addStrandLeft_blockGen ![(b : ℂ), (a : ℂ)] (n := n)
        (j := p + 2)
      (by omega) (by omega) hr₁ hr
    set U : TangleB (fun j => FussCatalan ℂ ![(b : ℂ), (a : ℂ)] j) false (n + 1)
        (n + 1) := X.addStrandLeft
    set G := FussCatalan.blockGen ![(b : ℂ), (a : ℂ)] (n + 1) (p + 2) r (Nat.succ_pos _)
        (by omega) hr
    have h1 : F (G * x) = G * F x := by
      have h2 := TangleB.capLeft_addStrandLeft_mul_mul_addStrandLeft X 1
        (TangleB.box x : TangleB (fun j => FussCatalan ℂ ![(b : ℂ), (a : ℂ)] j) false (n + 1)
            (n + 1)) U 1 rfl rfl
      rw [mul_one, mul_one] at h2
      rw [← hF, ← hF, FussCatalan.tangleMap_capLeft_congr ![(b : ℂ), (a : ℂ)]
          (T' := U * TangleB.box x)
        (by rw [FussCatalan.tangleMap_mul, FussCatalan.tangleMap_box, FussCatalan.tangleMap_box,
          hX]),
        h2, FussCatalan.tangleMap_mul, hX]
    have h3 : F (x * G) = F x * G := by
      have h2 := TangleB.capLeft_addStrandLeft_mul_mul_addStrandLeft 1 X
        (TangleB.box x : TangleB (fun j => FussCatalan ℂ ![(b : ℂ), (a : ℂ)] j) false (n + 1)
            (n + 1)) 1 U rfl rfl
      rw [one_mul, one_mul] at h2
      rw [← hF, ← hF, FussCatalan.tangleMap_capLeft_congr ![(b : ℂ), (a : ℂ)]
          (T' := TangleB.box x * U)
        (by rw [FussCatalan.tangleMap_mul, FussCatalan.tangleMap_box, FussCatalan.tangleMap_box,
          hX]),
        h2, FussCatalan.tangleMap_mul, hX]
    have hl : F (g * x) = g * F x := by
      rw [hgc, smul_mul_assoc, map_smul, h1, smul_mul_assoc]
    have hr' : F (x * g) = F x * g := by
      rw [hgc, mul_smul_comm, map_smul, h3, mul_smul_comm]
    constructor
    · rw [hl, map_mul, hx, map_mul, apply_mul_left (hE' _) hπg (hmem x), mul_smul_comm]
    · rw [hr', map_mul, hx, map_mul, apply_mul_right (hE' _) hπg (hmem x), smul_mul_assoc]

/-- **The morphism.** Homomorphisms that take the generators to the projections give, read in
the relative commutants, a morphism of planar algebras. -/
theorem isPlanarMorphism_of_hom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hR : BlockRelations a b) (ha : 0 < a)
        (hb : 0 < b)
    (h : IsAlgebraicJonesTower T e tr) (hs : IsSequence T e tr Q f (blockRho a b))
    (hτ : tr (e 1) = ((((a * b) ^ 2)⁻¹ : ℝ) : ℂ))
    (hπ : ∀ n, ∀ j < n - 1, π n (normE a b n j) = e (j + 1) ∧ π n (normF a b n j) = f (j + 1))
    {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
    {Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl}
    (hΦ : IsTowerPlanarAlgebra N M (a * b) T e tr Φ)
    (Ψ : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] relativeCommutant (T 0) (T k))
    (hΨ : ∀ k x, (Ψ k x : B) = π k x) :
    FussCatalan.IsPlanarMorphism ![(b : ℂ), (a : ℂ)] Φ Ψ := by
  obtain ⟨-, -, hv, hjones, E', E, hE', hE, hclose⟩ := hΦ
  have hbox := fun k x => (hv k x).1
  have hincl := fun k x => (hv k x).2.1
  have hδ : ((a * b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hτ' : tr (e 1) = (((a * b : ℝ) : ℂ) ^ 2)⁻¹ := by rw [hτ]; push_cast; rfl
  have hgen := leftExpectation_gen Φ h hs hbox hincl hδ hτ' hjones hE'
    fun k x => (hclose k x).1
  have hone : ∀ k, Ψ k 1 = 1 := fun k => Subtype.ext (by rw [hΨ, map_one]; rfl)
  have hmul : ∀ k x y, Ψ k (x * y) = Ψ k x * Ψ k y := fun k x y => Subtype.ext (by
    show (Ψ k (x * y) : B) = (Ψ k x : B) * (Ψ k y : B)
    rw [hΨ, hΨ, hΨ, map_mul])
  suffices key : ∀ (k : ℕ) (S : TangleB (fun j => FussCatalan ℂ ![(b : ℂ), (a : ℂ)] j) false k k),
      Ψ k (FussCatalan.tangleMap ![(b : ℂ), (a : ℂ)] S) =
        Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.relabel (fun j => Ψ j) S)) by
    refine ⟨hone 0, fun n w hw => ?_⟩
    rw [← key n (TangleB.ofWord w hw), FussCatalan.tangleMap_ofWord]
  refine TangleB.IsClosedFamily.mem (C := fun k S => Ψ k (FussCatalan.tangleMap ![(b : ℂ),
      (a : ℂ)] S) =
    Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.relabel (fun j => Ψ j) S))) ⟨fun k => ?_,
      fun k S S' hS hS' => ?_, fun k x => ?_, fun k i hi hik => ?_, fun k S hS => ?_,
      fun k S hS => ?_, fun k S hS => ?_, fun k S hS => ?_⟩
  · rw [FussCatalan.tangleMap_one, hone, TangleB.relabel_one, Φ.toFun_of_one]
  · rw [FussCatalan.tangleMap_mul, hmul, hS, hS', TangleB.relabel_mul, Φ.toFun_of_mul]
  · rw [FussCatalan.tangleMap_box, TangleB.relabel_box, hbox]
  · refine Subtype.ext ?_
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
    rw [FussCatalan.tangleMap_jonesE ![(b : ℂ), (a : ℂ)] hi (by omega), TangleB.relabel_jonesE,
      hjones k _ hi hik, hΨ, (blockGen_eq_smul_norm ha hb (by omega)).1, map_smul,
      (hπ k p (by omega)).1]
  · refine Subtype.ext ?_
    rw [FussCatalan.tangleMap_addStrand, TangleB.relabel_addStrand, Φ.map_addStrand, hincl, ← hS,
      hΨ, hΨ, hom_incl hR hπ]
  · refine Subtype.ext ?_
    rw [FussCatalan.tangleMap_closeRight_congr ![(b : ℂ), (a : ℂ)]
        (T' := TangleB.box (FussCatalan.tangleMap ![(b : ℂ), (a : ℂ)] S))
        (FussCatalan.tangleMap_box ![(b : ℂ), (a : ℂ)] _).symm, TangleB.relabel_closeRight,
      IsAlgebraicJonesTower.toFun_closeRight Φ hbox (fun k x => (hclose k x).2), ← hS, hΨ, hΨ,
      hom_closeRight hR ha hb h hs hτ hπ hE]
  · refine Subtype.ext ?_
    rw [FussCatalan.tangleMap_capLeft_congr ![(b : ℂ), (a : ℂ)]
        (T' := TangleB.box (FussCatalan.tangleMap ![(b : ℂ), (a : ℂ)] S))
        (FussCatalan.tangleMap_box ![(b : ℂ), (a : ℂ)] _).symm, TangleB.relabel_capLeft,
      IsAlgebraicJonesTower.toFun_capLeft Φ hbox (fun k x => (hclose k x).1), ← hS, hΨ, hΨ,
      hom_capLeft hR ha hb h hs hτ hπ hE' hgen]
  · have hloop : Φ.toFun k (MonoidAlgebra.of ℂ _
        (1 : TangleB (fun j => relativeCommutant (T 0) (T j)) false (k + 1) (k + 1)).closeRight) =
        ((a * b : ℝ) : ℂ) • 1 := by
      refine Subtype.ext ?_
      rw [IsAlgebraicJonesTower.toFun_closeRight Φ hbox (fun k x => (hclose k x).2),
        Φ.toFun_of_one]
      show ((a * b : ℝ) : ℂ) • E k 1 = ((a * b : ℝ) : ℂ) • (1 : B)
      rw [apply_one (hE k)]
    rw [FussCatalan.tangleMap_mul, FussCatalan.tangleMap_closeRight_one, prod_loop, smul_mul_assoc,
      one_mul, map_smul, TangleB.relabel_mul, TangleB.relabel_closeRight, TangleB.relabel_one,
      Φ.toFun_of_mul, hloop, smul_mul_assoc, one_mul] at hS
    exact smul_right_injective _ hδ hS

omit [StarModule ℂ B] [StarRing B] in
/-- **The kernel.** An element goes to zero exactly when it is negligible. -/
theorem hom_eq_zero_iff (hR : BlockRelations a b) (h1 : tr (1 : B) = 1)
    (hker : ∀ n, 1 ≤ n → ∀ x, π n x = 0 ↔
      ∀ y, FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n (x * y) = 0)
    (n : ℕ) (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n) :
    π n x = 0 ↔ ∀ y, FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n
      (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n y * x) = 0 := by
  have hsurj : (∀ y, FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n (x * y) = 0) ↔
      ∀ y, FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n
        (FussCatalan.adjoint ![(b : ℂ), (a : ℂ)] n y * x) = 0 :=
    ⟨fun hx y => by rw [FussCatalan.markovTrace_mul_comm]; exact hx _, fun hx y => by
      rw [FussCatalan.markovTrace_mul_comm, ← hR.adjoint_adjoint n y]
      exact hx _⟩
  rcases n with _ | m
  · have hx : x ∈ FussCatalanWords.wordAlg ℂ (normE a b 0) (normF a b 0) 0 := by
      rw [hR.generate 0]
      exact Algebra.mem_top
    rw [FussCatalanWords.wordAlg, show FussCatalanWords.gens (normE a b 0) (normF a b 0) 0 = ∅ from
      Set.eq_empty_of_forall_notMem fun _ ⟨j, hj, _⟩ => j.not_lt_zero hj, Algebra.adjoin_empty,
      Algebra.mem_bot] at hx
    obtain ⟨r, rfl⟩ := hx
    have hne : (1 : B) ≠ 0 := fun h0 => by simp [h0] at h1
    have hr : (∀ y, FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] 0 (algebraMap ℂ _ r * y) = 0) ↔
        r = 0 := by
      refine ⟨fun h0 => ?_, fun h0 y => by simp [h0]⟩
      have := h0 1
      rwa [mul_one, Algebra.algebraMap_eq_smul_one, map_smul, hR.trace_one, pow_zero, smul_eq_mul,
        mul_one] at this
    rw [← hsurj, hr, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact smul_eq_zero.trans (or_iff_left hne)
  · exact (hker (m + 1) m.succ_pos x).trans hsurj

end FarTopology.Subfactor.FreeComposition
