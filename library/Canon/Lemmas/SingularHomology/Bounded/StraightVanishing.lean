/-
Straightened bounded cocycles kill relative cycles for covers with amenable images.
-/
import Canon.Lemmas.SingularHomology.Bounded.CoverSheets
import Canon.Lemmas.SingularHomology.Bounded.DoublingVanishing
import Canon.Lemmas.SingularHomology.Bounded.TupleMean
import Canon.Lemmas.SingularHomology.Bounded.TupleVanishing

/-!
# Straightened cocycles and covers with amenable images

Let `p : P → X` be a universal covering and `A` a subset with amenable images in the fundamental
group and a self-map that doubles its two-cycles.  A bounded cocycle vanishing on `A` that is a
function of the vertices of lifts plus a bounded coboundary kills the relative cycles, if `X` has
a finite open cover with amenable images, no four members meeting and no three meeting in `A`.

Route: Gromov's vanishing theorem.  Each component of the preimage of `A` is one label, so the
averaged alternating cocycle on labels vanishes on tuples in one component; the descent along the
sheets kills it, and the remaining coboundary is a bounded cocycle on the doubled cycle in `A`.

## Main results

* `SingularSubdivision.linearCombination_eq_zero_of_straight`: the vanishing.
-/

noncomputable section

open groupCohomology MulAction Set Topology
open scoped Pointwise

namespace SingularSubdivision

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {p : P → X}
  {Γ : Type*} [Group Γ] [MulAction Γ P]

/-- The relation of being one point or joined in the preimage of `A`. -/
def labelSetoid (p : P → X) (A : Set X) : Setoid P where
  r x y := x = y ∨ JoinedIn (p ⁻¹' A) x y
  iseqv := by
    refine ⟨fun x => Or.inl rfl, fun h => h.imp Eq.symm JoinedIn.symm, ?_⟩
    rintro x y z (rfl | h) (rfl | h')
    exacts [Or.inl rfl, Or.inr h', Or.inr h, Or.inr (h.trans h')]

/-- A group with at most one element has an invariant mean. -/
theorem hasInvariantMean_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    HasInvariantMean G :=
  ⟨fun x => x 1, fun _ _ hC => hC 1, fun _ => rfl, fun _ _ _ _ => rfl,
    fun g x _ => congrArg x (Subsingleton.elim (g * 1) 1)⟩

/-- **The vanishing theorem**: a straightened bounded cocycle kills the relative cycles for a
cover with amenable images of small multiplicity. -/
theorem linearCombination_eq_zero_of_straight [SimplyConnectedSpace P]
    [LocallyPathConnectedSpace P] (hp : IsQuotientCoveringMap p Γ) {A : Set X}
    (hAmean : ∀ u : ↥A, HasInvariantMean
      ↥(FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X)) u).range)
    (h : C(↥A, ↥A))
    (hdouble : ∀ z : SChain ↥A 2, sbdry ↥A 1 z = 0 →
      ∃ u, sbdry ↥A 2 u = push h 2 z - (2 : ℤ) • z)
    {ι : Type*} [LinearOrder ι] [Fintype ι] (U : ι → Set X) (hU : ∀ a, IsOpen (U a))
    (hcover : ⋃ a, U a = univ)
    (hUmean : ∀ a (u : ↥(U a)), HasInvariantMean
      ↥(FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U a), X)) u).range)
    (h₄ : ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅)
    (hA : ∀ a b c, b < a → c < b → U a ∩ U b ∩ U c ∩ A = ∅)
    {f : C(Splx 3, X) → ℝ} (hf : IsBoundedRel A f)
    {φ : (Fin 4 → P) → ℝ} (hφb : IsBoundedFun φ) (hφinv : ∀ (g : Γ) x, φ (g • x) = φ x)
    (hφcyc : ∀ x, tupleCoboundary φ x = 0)
    {b : C(Splx 2, X) → ℝ} (hb : ∃ B, ∀ τ, |b τ| ≤ B)
    (hfφ : ∀ (σ : C(Splx 3, X)) (ρ : C(Splx 3, P)), (∀ t, p (ρ t) = σ t) →
      f σ = φ (vertexTuple ρ) + cobdry X 2 b σ)
    (c : SChain X 3) (hc : ∀ τ ∈ (sbdry X 2 c).support, range τ ⊆ A) :
    Finsupp.linearCombination ℤ f c = 0 := by
  classical
  have := hp.toContinuousConstSMul
  -- the labels
  let S := Quotient (labelSetoid p A)
  have hsmul : ∀ (g : Γ) (x y : P), (labelSetoid p A).r x y →
      (labelSetoid p A).r (g • x) (g • y) := by
    rintro g x y (rfl | ⟨γ, hγ⟩)
    · exact Or.inl rfl
    refine Or.inr ⟨γ.map (continuous_const_smul g), fun t => ?_⟩
    rw [Path.map_coe, Function.comp_apply, mem_preimage, hp.map_smul]
    exact hγ t
  let _ : MulAction Γ S :=
    { smul := fun g => Quotient.map (g • ·) (hsmul g)
      one_smul := fun s => Quotient.inductionOn s fun x => congrArg (Quotient.mk _) (one_smul Γ x)
      mul_smul := fun g g' s => Quotient.inductionOn s fun x =>
        congrArg (Quotient.mk _) (mul_smul g g' x) }
  have hstab : ∀ s : S, HasInvariantMean ↥(stabilizer Γ s) := fun s => by
    induction s using Quotient.inductionOn with
    | h y =>
      have hfix : ∀ g : ↥(stabilizer Γ (Quotient.mk (labelSetoid p A) y : S)),
          (g : Γ) • y = y ∨ JoinedIn (p ⁻¹' A) ((g : Γ) • y) y :=
        fun g => Quotient.exact (mem_stabilizer_iff.1 g.2)
      by_cases hy : p y ∈ A
      · have hS := isAmenableSheets_coverSheets hp hAmean
        set K := pathComponentIn (p ⁻¹' A) y
        have hK : K ∈ coverSheets p A := mem_image_of_mem _ hy
        have hle : stabilizer Γ (Quotient.mk (labelSetoid p A) y : S) ≤ stabilizer Γ K := by
          intro g hg
          have hmem : g • y ∈ K := (hfix ⟨g, hg⟩).elim
            (fun e => by rw [e]; exact mem_pathComponentIn_self hy) JoinedIn.symm
          exact hS.eq_of_mem _ (hS.smul_mem g K hK) K hK (g • y)
            (smul_mem_smul_set (mem_pathComponentIn_self hy)) hmem
        exact (hS.hasInvariantMean K hK ⟨y, mem_pathComponentIn_self hy⟩).of_injective _
          (Subgroup.inclusion_injective hle)
      · have : Subsingleton ↥(stabilizer Γ (Quotient.mk (labelSetoid p A) y : S)) := by
          refine ⟨fun g g' => Subtype.ext ?_⟩
          have hone : ∀ g : ↥(stabilizer Γ (Quotient.mk (labelSetoid p A) y : S)),
              (g : Γ) • y = y := fun g => (hfix g).elim id fun hj => absurd hj.target_mem hy
          exact hp.isCancelSMul.right_cancel' _ _ y ((hone g).trans (hone g').symm)
        exact hasInvariantMean_of_subsingleton _
  obtain ⟨m, hm⟩ := TupleCochain.exists_isMeanFamily (V := P) hstab
  let lab : P → S := Quotient.mk (labelSetoid p A)
  obtain ⟨C, hC⟩ := hφb
  obtain ⟨Φ, hΦC, hΦcyc, hΦinv, hΦdeg, b₁, hb₁, hb₁inv, hφΦ⟩ :=
    TupleCochain.exists_label_cochain hm lab (fun g x => rfl) (f := φ) (funext hφcyc) hC hφinv
  -- the cocycle on labels at the vertices of lifts
  have hF : IsBoundedInvariant Γ (fun x y => lab x = lab y) fun v => Φ (lab ∘ v) :=
    ⟨⟨C, fun v => hΦC _⟩, fun g v => hΦinv g (lab ∘ v),
      fun v ⟨i, j, hij, hv⟩ => hΦdeg _ i j hij hv⟩
  have hFcyc : ∀ v, tupleCoboundary (fun v => Φ (lab ∘ v)) v = 0 := fun v =>
    (TupleCochain.coboundary_comp lab Φ v).symm.trans (congrFun hΦcyc _)
  have hex : ∀ {n : ℕ} (σ : C(Splx n, X)), ∃ ρ : C(Splx n, P), ∀ t, p (ρ t) = σ t := fun σ =>
    hp.isCoveringMap.exists_stdSimplex_lift hp.surjective σ
  choose lift₃ hlift₃ using fun σ : C(Splx 3, X) => hex σ
  choose lift₂ hlift₂ using fun σ : C(Splx 2, X) => hex σ
  have hzero := linearCombination_vertices_eq_zero_of_sheets hp
    (R := fun x y => lab x = lab y) (A := A)
    (fun x y hxy => Quotient.sound (Or.inr hxy)) U hU hcover (fun a => coverSheets p (U a))
    (fun a => isAmenableSheets_coverSheets hp (hUmean a))
    (fun a s hs => isOpen_of_mem_coverSheets hp.isCoveringMap.continuous (hU a) hs)
    (fun a => sUnion_coverSheets p (U a)) h₄ hA _ hF hFcyc lift₃ hlift₃ c hc
  -- what is left is the coboundary of a bounded cochain
  set b' : C(Splx 2, X) → ℝ := fun τ => b τ + b₁ (vertexTuple (lift₂ τ)) with hb'def
  have hsplit : ∀ σ, f σ = Φ (lab ∘ vertexTuple (lift₃ σ)) + cobdry X 2 b' σ := fun σ => by
    have e : φ (vertexTuple (lift₃ σ)) - Φ (lab ∘ vertexTuple (lift₃ σ)) =
        tupleCoboundary b₁ (vertexTuple (lift₃ σ)) := hφΦ _
    rw [hfφ σ _ (hlift₃ σ), hb'def, cobdry_add, cobdry_vertexTuple hp hb₁inv hlift₂ σ _ (hlift₃ σ)]
    linarith
  have hcocyc : ∀ σ : C(Splx 3, X), range σ ⊆ A → cobdry X 2 b' σ = 0 := fun σ hσ => by
    have h1 := hsplit σ
    have h2 : lab (vertexTuple (lift₃ σ) 0) = lab (vertexTuple (lift₃ σ) 1) := by
      refine Quotient.sound (Or.inr ?_)
      have : PathConnectedSpace (Splx 3) := isPathConnected_iff_pathConnectedSpace.1
        ((convex_stdSimplex ℝ (Fin (3 + 1))).isPathConnected
          ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (3 + 1))).2⟩)
      refine JoinedIn.mono ((isPathConnected_range (lift₃ σ).continuous).joinedIn _
        ⟨_, rfl⟩ _ ⟨_, rfl⟩) ?_
      rintro _ ⟨t, rfl⟩
      exact hσ ⟨t, (hlift₃ σ t).symm⟩
    rw [hf.eq_zero σ hσ, hΦdeg (lab ∘ vertexTuple (lift₃ σ)) 0 1 (by decide) h2, zero_add] at h1
    exact h1.symm
  obtain ⟨B, hB⟩ := hb
  obtain ⟨B₁, hB₁⟩ := hb₁
  have hbd : Finsupp.linearCombination ℤ b' (sbdry X 2 c) = 0 :=
    linearCombination_eq_zero_of_doubling_subset h hdouble
      ⟨B + B₁, fun τ => (abs_add_le _ _).trans (add_le_add (hB _) (hB₁ _))⟩
      hcocyc hc (sbdry_sbdry c)
  have hadd : Finsupp.linearCombination ℤ f c =
      Finsupp.linearCombination ℤ (fun σ => Φ (lab ∘ vertexTuple (lift₃ σ))) c +
        Finsupp.linearCombination ℤ (cobdry X 2 b') c := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_add_distrib, ← smul_add,
      ← hsplit]
  rw [hadd, hzero, linearCombination_cobdry, hbd, add_zero]

end SingularSubdivision
