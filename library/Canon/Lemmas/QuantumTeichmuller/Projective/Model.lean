import Canon.Lemmas.FareySet.FlipGons
import Canon.Lemmas.FareySet.HolonomyEquivariance
import Canon.Lemmas.QuantumTeichmuller.ModularGroupoid
import Canon.Lemmas.QuantumTeichmuller.Projective.CentralCharacter
import Canon.Lemmas.QuantumTeichmuller.Projective.Intertwiners
import Canon.Lemmas.QuantumTeichmuller.Projective.Phases
import Mathlib.CategoryTheory.SingleObj

/-!
# The projective holonomy of the mutation operators

Given irreducible systems of all ideal triangulations with compatible characters, the mutation
operators of the diagonal exchanges and the intertwiners of the re-indexings extend to a family of
unitaries modulo phases between any two triangulations, compatible with composition and with the
symmetries that preserve the characters.

## Main results

* `FareySet.IdealTriangulation.exists_projectiveHolonomy`.
-/

open CategoryTheory QuantumTeichmuller Cluster WeylSystem
open LinearIsometryEquiv (phases mk_eq_mk_iff)
open FareySet FareySet.IdealTriangulation

noncomputable section

namespace QuantumTeichmuller

variable {I : Type*} [Fintype I] [DecidableEq I] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {ħ : ℝ}

omit [CompleteSpace H] in
/-- Systems of finitely many matrices along a sequence of mutations extend to all of them. -/
theorem exists_weylSystem_cycle {ε : Matrix I I ℤ} (hskew : ∀ i j, ε i j = -ε j i) (a b : I)
    {n : ℕ} (V : ℕ → (I → ℝ) → H →L[ℂ] H)
    (hV : ∀ m ≤ n, WeylSystem (xForm ħ (cycleMatrix ε a b m) fun _ => 1) (V m)) :
    ∃ V' : ℕ → (I → ℝ) → H →L[ℂ] H,
      (∀ m, WeylSystem (xForm ħ (cycleMatrix ε a b m) fun _ => 1) (V' m)) ∧
        ∀ m ≤ n, V' m = V m := by
  have hsk : ∀ m i j, cycleMatrix ε a b m i j = -cycleMatrix ε a b m j i := fun m => by
    induction m with
    | zero => exact hskew
    | succ m ih => exact matrixMutation_skew ih
  have h : ∀ m, ∃ V₁, WeylSystem (xForm ħ (cycleMatrix ε a b m) fun _ => 1) V₁ ∧
      (m ≤ n → V₁ = V m) := by
    intro m
    induction m with
    | zero => exact ⟨V 0, hV 0 (Nat.zero_le _), fun _ => rfl⟩
    | succ m ih =>
      by_cases hm : m + 1 ≤ n
      · exact ⟨_, hV _ hm, fun _ => rfl⟩
      obtain ⟨V₁, h₁, -⟩ := ih
      set M := monomialMap (cycleMatrix ε a b m) (cycleLabel a b m) with hM
      have hf : ∀ u v, xForm ħ (cycleMatrix ε a b m) (fun _ => 1) (M u) (M v) =
          xForm ħ (cycleMatrix ε a b (m + 1)) (fun _ => 1) u v :=
        fun u v => xForm_monomialMap (hsk m) ħ u v
      exact ⟨fun v => V₁ (M v),
        { alt := fun v => by rw [← hf]; exact h₁.alt _
          map_zero := by rw [_root_.map_zero, h₁.map_zero]
          map_mul := fun u v => by rw [h₁.map_mul, hf, _root_.map_add]
          norm_map := fun u x => h₁.norm_map _ x
          continuous := fun u x => by simpa only [_root_.map_smul] using h₁.continuous (M u) x },
        fun h => absurd h hm⟩
  choose V' h₁ h₂ using h
  exact ⟨V', h₁, h₂⟩

end QuantumTeichmuller

namespace CategoryTheory

/-- A group element as an automorphism of the one object. -/
def SingleObj.isoOfElement {M : Type*} [Group M] (g : M) : SingleObj.star M ≅ SingleObj.star M where
  hom := g
  inv := g⁻¹
  hom_inv_id := inv_mul_cancel g
  inv_hom_id := mul_inv_cancel g

end CategoryTheory

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [IsFareyAction G C] [Fintype ι] [DecidableEq ι]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ħ : ℝ}
  {θ : IdealTriangulation G p cusp ι → (ι → ℝ) →ₗ[ℝ] ℝ}
  {W : IdealTriangulation G p cusp ι → (ι → ℝ) → H →L[ℂ] H}

omit [IsFareyAction G C] in
/-- The product of mutation operators along alternating exchanges. -/
theorem prod_mutationUnitary_eq
    (hW : ∀ T, IsCharacterSystem ħ T.signedAdjacency (θ T) (W T)) {a b : ι} {n : ℕ}
    {U : ℕ → IdealTriangulation G p cusp ι}
    (hflip : ∀ m < n, (U m).IsFlip (U (m + 1)) (cycleLabel a b m)) (R : H ≃ₗᵢ[ℂ] H)
    (key : ∀ (W' : ℕ → (ι → ℝ) → H →L[ℂ] H)
      (hW' : ∀ m, WeylSystem (xForm ħ (cycleMatrix (U 0).signedAdjacency a b m) fun _ => 1)
        (W' m)) (T : ℕ → H →L[ℂ] H),
      W' 0 = W (U 0) → W' n = W (U n) →
      (∀ m < n, IsXMutationOperator ħ (fun _ => 1) (cycleMatrix (U 0).signedAdjacency a b m)
        (cycleLabel a b m) (hW' m) (W' (m + 1)) (T m)) →
      (∀ m < n, ∀ x, ‖T m x‖ = ‖x‖) →
      ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, composite (H := fun _ => H) T n x = z • R x)
    (A : ℕ → H ≃ₗᵢ[ℂ] H)
    (hA : ∀ m < n, IsXMutationOperator ħ (fun _ => 1) (U m).signedAdjacency (cycleLabel a b m)
      (by exact (hW (U m)).weyl) (W (U (m + 1))) ((A m).toContinuousLinearEquiv : H →L[ℂ] H)) :
    ((List.range n).map fun m => (QuotientGroup.mk (A m) : (H ≃ₗᵢ[ℂ] H) ⧸ phases H)).prod =
      QuotientGroup.mk R := by
  set ε := (U 0).signedAdjacency with hε
  have hc : ∀ m ≤ n, cycleMatrix ε a b m = (U m).signedAdjacency := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      rw [(hflip m (by omega)).signedAdjacency_eq, cycleMatrix, ih (by omega)]
  obtain ⟨W', hW', e'⟩ := exists_weylSystem_cycle (ħ := ħ) (U 0).signedAdjacency_apply_eq_neg a b
    (n := n) (fun m => W (U m)) fun m hm => by rw [hc m hm]; exact (hW (U m)).weyl
  have cast : ∀ {δ δ' : Matrix ι ι ℤ} {k : ι} {V V₁ V' V₁' : (ι → ℝ) → H →L[ℂ] H}
      (h : WeylSystem (xForm ħ δ fun _ => 1) V) (h₁ : WeylSystem (xForm ħ δ' fun _ => 1) V₁)
      {T : H →L[ℂ] H}, δ = δ' → V = V₁ → V' = V₁' →
      IsXMutationOperator ħ (fun _ => 1) δ' k h₁ V₁' T →
      IsXMutationOperator ħ (fun _ => 1) δ k h V' T := by
    rintro δ δ' k V V₁ V' V₁' h h₁ T rfl rfl rfl hT
    exact hT
  obtain ⟨z, hz, hz'⟩ := key W' hW' (fun m => ((A m).toContinuousLinearEquiv : H →L[ℂ] H))
    (e' 0 (Nat.zero_le _)) (e' n le_rfl)
    (fun m hm => cast _ _ (hc m hm.le) (e' m hm.le) (e' (m + 1) hm) (hA m hm))
    fun m _ x => (A m).norm_map x
  have hcomp : ∀ k, ∃ V : H ≃ₗᵢ[ℂ] H,
      ((List.range k).map fun m => (QuotientGroup.mk (A m) : (H ≃ₗᵢ[ℂ] H) ⧸ phases H)).prod =
        QuotientGroup.mk V ∧
      ∀ x, composite (H := fun _ => H)
        (fun m => ((A m).toContinuousLinearEquiv : H →L[ℂ] H)) k x = V x := by
    intro k
    induction k with
    | zero => exact ⟨1, rfl, fun x => rfl⟩
    | succ k ih =>
      obtain ⟨V, hV, hV'⟩ := ih
      refine ⟨V * A k, ?_, fun x => hV' (A k x)⟩
      rw [List.range_succ, List.map_append, List.prod_append, hV]
      simp
  obtain ⟨V, hV, hV'⟩ := hcomp n
  rw [hV, mk_eq_mk_iff]
  exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, fun x => (hV' x).symm.trans (hz' x)⟩

omit [IsFareyAction G C] in
/-- The intertwiners of a re-indexing. -/
theorem exists_reindexUnitary (hħ : 0 < ħ)
    (hW : ∀ T, IsCharacterSystem ħ T.signedAdjacency (θ T) (W T))
    (hθ' : ∀ T (α : Equiv.Perm ι), ∀ r ∈ formRadical T.signedAdjacency,
      θ (T.reindex α) (r ∘ α) = θ T r)
    {T T' : IdealTriangulation G p cusp ι} {α : Equiv.Perm ι} (h : T' = T.reindex α) :
    ∃ R : H ≃ₗᵢ[ℂ] H, ∀ v x, R (W T v x) = W T' (v ∘ α) (R x) := by
  have hformre : ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (u v : ι → ℝ),
      xForm ħ (T.reindex α).signedAdjacency (fun _ => 1) (LinearMap.funLeft ℝ ℝ α u)
        (LinearMap.funLeft ℝ ℝ α v) = xForm ħ T.signedAdjacency (fun _ => 1) u v := by
    intro T α u v
    simp only [xForm_one_apply, signedAdjacency_reindex, LinearMap.funLeft_apply,
      Matrix.submatrix_apply]
    congr 1
    exact Fintype.sum_equiv α _ _ fun a => Fintype.sum_equiv α _ _ fun b => rfl
  have hsurj : ∀ α : Equiv.Perm ι, Function.Surjective (LinearMap.funLeft ℝ ℝ α) :=
    fun α v => ⟨v ∘ α.symm, funext fun i => by simp⟩
  have hre : ∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι),
      T' = T.reindex α → ∃ R : H ≃ₗᵢ[ℂ] H, ∀ v x, R (W T v x) = W T' (v ∘ α) (R x) := by
    rintro T T' α rfl
    exact (hW _).exists_intertwines hħ.ne' (hW T) (hsurj α) (hformre T α)
      fun r hr => hθ' T α r hr
  exact hre T T' α h

omit [IsFareyAction G C] in
/-- The intertwiners of a re-indexing differ by phases. -/
theorem mk_reindexUnitary_eq (hW : ∀ T, IsCharacterSystem ħ T.signedAdjacency (θ T) (W T))
    {T T' : IdealTriangulation G p cusp ι} {α : Equiv.Perm ι} {R₁ R₂ : H ≃ₗᵢ[ℂ] H}
    (h₁ : ∀ v x, R₁ (W T v x) = W T' (v ∘ α) (R₁ x))
    (h₂ : ∀ v x, R₂ (W T v x) = W T' (v ∘ α) (R₂ x)) :
    (QuotientGroup.mk R₁ : (H ≃ₗᵢ[ℂ] H) ⧸ phases H) = QuotientGroup.mk R₂ :=
  mk_eq_mk_iff.2 (IsCharacterSystem.exists_phase (L := LinearMap.funLeft ℝ ℝ α) (hW T) h₂ h₁)

omit [IsFareyAction G C] in
/-- A diagonal exchange has a mutation operator. -/
theorem exists_flipUnitary (hħ : 0 < ħ)
    (hW : ∀ T, IsCharacterSystem ħ T.signedAdjacency (θ T) (W T))
    (hθ : ∀ T T' i, T.IsFlip T' i → ∀ r ∈ formRadical T'.signedAdjacency,
      θ T' r = θ T (monomialMap T.signedAdjacency i r))
    {T T' : IdealTriangulation G p cusp ι} {i : ι} (h : T.IsFlip T' i) :
    ∃ A : H ≃ₗᵢ[ℂ] H, IsXMutationOperator ħ (fun _ => 1) T.signedAdjacency i
      (by exact (hW T).weyl) (W T') (A.toContinuousLinearEquiv : H →L[ℂ] H) := by
  obtain ⟨K, hK⟩ := (hW T).exists_intertwines hħ.ne' (hW T')
    (monomialMap_surjective T.signedAdjacency i)
    (fun u v => by
      rw [h.signedAdjacency_eq]; exact xForm_monomialMap T.signedAdjacency_apply_eq_neg ħ u v)
    fun r hr => (hθ T T' i h r hr).symm
  exact (hW T).exists_mutationUnitary hħ K hK

omit [IsFareyAction G C] in
/-- The unitaries of exchanges and re-indexings satisfy the relations modulo phases. -/
theorem flipRelations_projective (hħ : 0 < ħ)
    (hW : ∀ T, IsCharacterSystem ħ T.signedAdjacency (θ T) (W T))
    {R : ∀ (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι), T' = T.reindex α →
      (H ≃ₗᵢ[ℂ] H)}
    (hR : ∀ T T' α h v x, R T T' α h (W T v x) = W T' (v ∘ α) (R T T' α h x))
    {A : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i → (H ≃ₗᵢ[ℂ] H)}
    (hA : ∀ T T' i h, IsXMutationOperator ħ (fun _ => 1) T.signedAdjacency i
      (by exact (hW T).weyl) (W T')
      ((A T T' i h).toContinuousLinearEquiv : H →L[ℂ] H)) :
    FlipRelations (fun _ : IdealTriangulation G p cusp ι =>
        SingleObj.star ((H ≃ₗᵢ[ℂ] H) ⧸ phases H))
      (fun T T' i h => SingleObj.isoOfElement (QuotientGroup.mk (A T T' i h))⁻¹)
      (fun T T' α h => SingleObj.isoOfElement (QuotientGroup.mk (R T T' α h))) := by
  refine flipRelations_of_gons ?_ ?_ ?_ ?_ ?_
  · intro T T' T'' α β h h' h''
    refine Iso.ext ?_
    change @Eq ((H ≃ₗᵢ[ℂ] H) ⧸ phases H)
      (QuotientGroup.mk (R T' T'' β h') * QuotientGroup.mk (R T T' α h))
      (QuotientGroup.mk (R T T'' (α * β) h''))
    rw [← QuotientGroup.mk_mul]
    refine mk_reindexUnitary_eq hW (fun v x => ?_) (hR T T'' (α * β) h'')
    simp [hR, Function.comp_assoc]
  · intro T T' i h h'
    refine Iso.ext ?_
    change @Eq ((H ≃ₗᵢ[ℂ] H) ⧸ phases H)
      ((QuotientGroup.mk (A T' T i h'))⁻¹ * (QuotientGroup.mk (A T T' i h))⁻¹) 1
    rw [← mul_inv_rev, inv_eq_one]
    have := prod_mutationUnitary_eq hW (a := i) (b := i) (n := 2)
      (U := fun m => if m = 1 then T' else T)
      (by intro m hm; interval_cases m <;> simpa [cycleLabel])
      1 (fun W' hW' T₁ e0 e2 hT₁ hn => ?_)
      (fun m => if m = 0 then A T T' i h else A T' T i h')
      (by
        intro m hm
        interval_cases m
        · simpa [cycleLabel] using hA T T' i h
        · simpa [cycleLabel] using hA T' T i h')
    · simpa [List.range_succ] using this
    · refine xInvolution (d := fun _ => 1) hħ (fun _ => one_pos) ?_ i hW' ?_ hn _ (fun v x => ?_)
        ?_
      · simpa using fun a b => congrArg (fun z : ℤ => (z : ℝ))
          (T.signedAdjacency_apply_eq_neg a b)
      · simpa [cycleLabel] using hT₁
      · simp at e0 e2
        simp [e0, e2]
      · simp at e0
        rw [e0]
        exact (hW T).schur
  · intro T T' U U' i α h hU hU' h'
    refine Iso.ext ?_
    change @Eq ((H ≃ₗᵢ[ℂ] H) ⧸ phases H)
      ((QuotientGroup.mk (A U U' (α.symm i) h'))⁻¹ * QuotientGroup.mk (R T U α hU))
      (QuotientGroup.mk (R T' U' α hU') * (QuotientGroup.mk (A T T' i h))⁻¹)
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm,
      ← eq_mul_inv_iff_mul_eq]
    have hrel := (hA T T' i h).relabel (σ := α.symm) (d₁ := fun _ => 1)
      (ε₁ := U.signedAdjacency) (fun a b => by subst hU; simp [signedAdjacency_reindex]) rfl
      (hW T).weyl (hW U).weyl (R T U α hU) (R T' U' α hU')
      (fun v x => hR T U α hU v x) (fun v x => hR T' U' α hU' v x)
    exact (mk_eq_mk_iff.2 ((hW U).exists_phase_mutation (hW U') hħ (hA U U' _ h')
      (B := ((R T' U' α hU').symm.trans (A T T' i h)).trans (R T U α hU)) hrel))
  · intro T U₁ U₂ U₃ a b h₁ h₂ h₃ h₄ hab e e'
    refine Iso.ext ?_
    change @Eq ((H ≃ₗᵢ[ℂ] H) ⧸ phases H)
      (((QuotientGroup.mk (A U₃ T b h₄))⁻¹ * (QuotientGroup.mk (A U₂ U₃ a h₃))⁻¹) *
        (QuotientGroup.mk (A U₁ U₂ b h₂))⁻¹ * (QuotientGroup.mk (A T U₁ a h₁))⁻¹) 1
    simp only [← mul_inv_rev, inv_eq_one]
    have := prod_mutationUnitary_eq hW (a := a) (b := b) (n := gonLength 0)
      (U := fun m => match m with | 1 => U₁ | 2 => U₂ | 3 => U₃ | _ => T)
      (by intro m hm; simp [gonLength] at hm; interval_cases m <;> simpa [cycleLabel])
      1 (fun W' hW' T₁ e0 e4 hT₁ hn => ?_)
      (fun m => match m with
        | 0 => A T U₁ a h₁ | 1 => A U₁ U₂ b h₂ | 2 => A U₂ U₃ a h₃ | _ => A U₃ T b h₄)
      (by
        intro m hm
        simp [gonLength] at hm
        interval_cases m
        · simpa [cycleLabel] using hA T U₁ a h₁
        · simpa [cycleLabel] using hA U₁ U₂ b h₂
        · simpa [cycleLabel] using hA U₂ U₃ a h₃
        · simpa [cycleLabel] using hA U₃ T b h₄)
    · simpa [gonLength, List.range_succ, mul_assoc] using this
    · simp [gonLength] at e0 e4
      refine xGon (d := fun _ => 1) (s := 1) hħ (fun _ => one_pos) ?_
        ⟨hab, by norm_num, Or.inl rfl, by simp [e], by simp [e']⟩ hW' hT₁ hn _ (fun v x => ?_) ?_
      · simpa using fun a b => congrArg (fun z : ℤ => (z : ℝ))
          (T.signedAdjacency_apply_eq_neg a b)
      · simp [gonLength, gonPerm, e0, e4]
      · rw [e0]
        exact (hW T).schur
  · intro T U₁ U₂ U₃ U₄ U₅ a b h₁ h₂ h₃ h₄ h₅ hU hab e
    refine Iso.ext ?_
    change @Eq ((H ≃ₗᵢ[ℂ] H) ⧸ phases H)
      ((((QuotientGroup.mk (A U₄ U₅ a h₅))⁻¹ * (QuotientGroup.mk (A U₃ U₄ b h₄))⁻¹) *
        (QuotientGroup.mk (A U₂ U₃ a h₃))⁻¹) *
        (QuotientGroup.mk (A U₁ U₂ b h₂))⁻¹ * (QuotientGroup.mk (A T U₁ a h₁))⁻¹)
      (QuotientGroup.mk (R T U₅ _ hU))
    simp only [← mul_inv_rev]
    rw [inv_eq_iff_eq_inv, ← QuotientGroup.mk_inv]
    obtain ⟨s, hs⟩ : ∃ s : ℤ, IsGonPair T.signedAdjacency a b 1 s := by
      rcases e with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact ⟨1, hab, by norm_num, Or.inl rfl, by simp [e], by simp [e']⟩
      · exact ⟨-1, hab, by norm_num, Or.inr rfl, by simp [e], by simp [e']⟩
    have := prod_mutationUnitary_eq hW (a := a) (b := b) (n := gonLength 1)
      (U := fun m => match m with | 0 => T | 1 => U₁ | 2 => U₂ | 3 => U₃ | 4 => U₄ | _ => U₅)
      (by intro m hm; simp [gonLength] at hm; interval_cases m <;> simpa [cycleLabel])
      (R T U₅ _ hU)⁻¹ (fun W' hW' T₁ e0 e5 hT₁ hn => ?_)
      (fun m => match m with
        | 0 => A T U₁ a h₁ | 1 => A U₁ U₂ b h₂ | 2 => A U₂ U₃ a h₃ | 3 => A U₃ U₄ b h₄
        | _ => A U₄ U₅ a h₅)
      (by
        intro m hm
        simp [gonLength] at hm
        interval_cases m
        · simpa [cycleLabel] using hA T U₁ a h₁
        · simpa [cycleLabel] using hA U₁ U₂ b h₂
        · simpa [cycleLabel] using hA U₂ U₃ a h₃
        · simpa [cycleLabel] using hA U₃ U₄ b h₄
        · simpa [cycleLabel] using hA U₄ U₅ a h₅)
    · simpa [gonLength, List.range_succ, mul_assoc] using this
    · refine xGon (d := fun _ => 1) hħ (fun _ => one_pos) ?_ hs hW' hT₁ hn _ (fun v x => ?_) ?_
      · simpa using fun a b => congrArg (fun z : ℤ => (z : ℝ))
          (T.signedAdjacency_apply_eq_neg a b)
      · simp [gonLength, gonPerm] at e0 e5 ⊢
        rw [e0, e5]
        refine (R T U₅ _ hU).injective ?_
        rw [hR]
        simp [Function.comp_def]
      · simp at e0
        rw [e0]
        exact (hW T).schur

/-- **The projective holonomy** of mutation operators and re-indexings. -/
theorem exists_projectiveHolonomy (hħ : 0 < ħ)
    (hW : ∀ T, IsCharacterSystem ħ T.signedAdjacency (θ T) (W T))
    (hθ : ∀ T T' i, T.IsFlip T' i → ∀ r ∈ formRadical T'.signedAdjacency,
      θ T' r = θ T (monomialMap T.signedAdjacency i r))
    (hθ' : ∀ T (α : Equiv.Perm ι), ∀ r ∈ formRadical T.signedAdjacency,
      θ (T.reindex α) (r ∘ α) = θ T r) :
    ∃ Ψ : IdealTriangulation G p cusp ι → IdealTriangulation G p cusp ι →
        (H ≃ₗᵢ[ℂ] H) ⧸ phases H,
      (∀ T T' T'', Ψ T' T'' * Ψ T T' = Ψ T T'') ∧
      (∀ T T' i, T.IsFlip T' i → ∀ A : H ≃ₗᵢ[ℂ] H,
        IsXMutationOperator ħ (fun _ => 1) T.signedAdjacency i (by exact (hW T).weyl) (W T')
          (A.toContinuousLinearEquiv : H →L[ℂ] H) → Ψ T' T = QuotientGroup.mk A) ∧
      (∀ T (α : Equiv.Perm ι) (R : H ≃ₗᵢ[ℂ] H),
        (∀ v x, R (W T v x) = W (T.reindex α) (v ∘ α) (R x)) →
          Ψ T (T.reindex α) = QuotientGroup.mk R) ∧
      ∀ (φ : orderNormalizer G C) (e : IdealTriangulation G p cusp ι → H ≃ₗᵢ[ℂ] H),
        (∀ T v x, e T (W T v x) = W (φ • T) v (e T x)) →
          ∀ T T', Ψ (φ • T) (φ • T') * QuotientGroup.mk (e T) =
            QuotientGroup.mk (e T') * Ψ T T' := by
  choose R hR using fun (T T' : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    (h : T' = T.reindex α) => exists_reindexUnitary hħ hW hθ' h
  choose A hA using fun (T T' : IdealTriangulation G p cusp ι) (i : ι) (h : T.IsFlip T' i) =>
    exists_flipUnitary hħ hW hθ h
  have hrel := flipRelations_projective hħ hW hR hA
  obtain ⟨Φ, ⟨hΦ, hΦflip, hΦre⟩, -⟩ := existsUnique_holonomy hrel
  let Ψ : IdealTriangulation G p cusp ι → IdealTriangulation G p cusp ι →
      (H ≃ₗᵢ[ℂ] H) ⧸ phases H := fun T T' => (Φ T T').hom
  have hΨ : ∀ T T' T'', Ψ T' T'' * Ψ T T' = Ψ T T'' :=
    fun T T' T'' => congrArg Iso.hom (hΦ T T' T'')
  refine ⟨Ψ, hΨ, fun T T' i h B hB => ?_, fun T α R₁ hR₁ => ?_, fun φ e he T T' => ?_⟩
  · have h1 : Ψ T T = 1 := mul_eq_left.1 (hΨ T T T)
    rw [eq_inv_of_mul_eq_one_left ((hΨ T T' T).trans h1)]
    have h2 : Ψ T T' = (QuotientGroup.mk (A T T' i h))⁻¹ :=
      congrArg Iso.hom (hΦflip T T' i h)
    rw [h2]
    exact (inv_inv _).trans
      (mk_eq_mk_iff.2 ((hW T).exists_phase_mutation (hW T') hħ (hA T T' i h) hB))
  · change (Φ T (T.reindex α)).hom = _
    rw [hΦre T _ α rfl]
    exact mk_reindexUnitary_eq hW (hR T _ α rfl) hR₁
  · refine (congrArg Iso.hom (holonomy_natural hΦ (F := fun T => φ • T)
      (fun T => SingleObj.isoOfElement (QuotientGroup.mk (e T))) (fun T T' i h => ?_)
      (fun T α => ?_) T T')).symm
    · rw [hΦflip T T' i h, hΦflip _ _ i (h.smul φ)]
      refine Iso.ext ?_
      change @Eq ((H ≃ₗᵢ[ℂ] H) ⧸ phases H)
        (QuotientGroup.mk (e T') * (QuotientGroup.mk (A T T' i h))⁻¹)
        ((QuotientGroup.mk (A (φ • T) (φ • T') i (h.smul φ)))⁻¹ * QuotientGroup.mk (e T))
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq]
      have hrel := (hA T T' i h).relabel (σ := 1) (d₁ := fun _ => 1)
        (ε₁ := (φ • T).signedAdjacency) (fun a b => by simp [signedAdjacency_smul]) rfl
        (hW T).weyl (hW (φ • T)).weyl (e T) (e T') (fun v x => he T v x) (fun v x => he T' v x)
      exact mk_eq_mk_iff.2 ((hW _).exists_phase_mutation (hW _) hħ (hA _ _ i (h.smul φ))
        (B := ((e T').symm.trans (A T T' i h)).trans (e T)) hrel)
    · rw [hΦre T _ α rfl, hΦre (φ • T) _ α (smul_reindex φ T α)]
      refine Iso.ext ?_
      change @Eq ((H ≃ₗᵢ[ℂ] H) ⧸ phases H)
        (QuotientGroup.mk (e (T.reindex α)) * QuotientGroup.mk (R T _ α rfl))
        (QuotientGroup.mk (R (φ • T) _ α (smul_reindex φ T α)) * QuotientGroup.mk (e T))
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      exact mk_reindexUnitary_eq hW (T := T) (T' := φ • T.reindex α) (α := α)
        (fun v x => by simp [hR, he]) (fun v x => by simp [hR, he])

end IdealTriangulation

end FareySet
