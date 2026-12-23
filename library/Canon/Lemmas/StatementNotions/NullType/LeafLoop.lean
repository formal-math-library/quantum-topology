/-
The leaves of a null clasper in the fundamental group of the complement of the knot.
-/
import Canon.Clasper.NullMove
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.Clasper.GraphAtlas
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.FundamentalGroup.KillsLoop
import Canon.Lemmas.Knot.BorromeanSplitUnion

/-!
# The leaves of a null clasper

The circle round the hole of a leaf of a null clasper lies in the commutator subgroup of the
fundamental group of the complement of the knot.

## Main results

* `StatementNotions.NullType.exists_link_leafCircle`: a knot and this circle form a link.
* `StatementNotions.NullType.mem_commutator_of_isNullClasper`: the circle is a product of commutators.
-/

noncomputable section

namespace StatementNotions.NullType

open Clasper FundamentalGroup
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The point at the angle `t` of the circle of radius `3 / 4` round the hole of a leaf. -/
def leafCircle (t : ℝ) : ℝ × ℂ := (0, (3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I))

/-- The circle lies in the domain of the chart of a leaf. -/
theorem leafCircle_mem_leafDomain (t : ℝ) : leafCircle t ∈ leafDomain := by
  have hn : ‖(3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = 3 / 4 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  exact ⟨Or.inl ⟨by simp [leafCircle], hn.trans_lt (by norm_num)⟩,
    (by norm_num : (2 / 5 : ℝ) < 3 / 4).trans_eq hn.symm⟩

/-- The circle is smooth. -/
theorem contDiff_leafCircle : ContDiff ℝ ∞ leafCircle :=
  contDiff_const.prodMk (contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp))

/-- The velocity of the circle vanishes nowhere. -/
theorem fderiv_leafCircle_ne_zero (t : ℝ) : fderiv ℝ leafCircle t ≠ 0 := by
  intro h0
  have hd : HasDerivAt (fun τ : ℝ => (3 / 4 : ℂ) * Complex.exp ((τ : ℂ) * Complex.I))
      ((3 / 4 : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)) t :=
    (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp.const_mul _).congr_deriv (by simp)
  have hd' : HasDerivAt leafCircle _ t := (hasDerivAt_const t (0 : ℝ)).prodMk hd
  have h1 := hd'.deriv
  rw [← fderiv_apply_one_eq_deriv, h0] at h1
  have h2 := congrArg Prod.snd h1
  simp [Complex.exp_ne_zero] at h2

/-- **A knot and the circle round the hole of a leaf form a link.** -/
theorem exists_link_leafCircle {K : Knot.Link (𝓡 3) M 1}
    (h : IsAtlas o K.carrier leaf diskLeaf node edge ends twist χ) (l : Fin nl) :
    ∃ L : Knot.Link (𝓡 3) M 2, (∀ t, L 0 t = K 0 t) ∧
      ∀ t : ℝ, L 1 t = χ (Sum.inl l) (0, (3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  obtain ⟨hsm, hpr, -, -, -, -, hinj, hγl, -⟩ := h
  have hc := contDiff_leafCircle
  have := K.t2Space
  let C : Knot.Link (𝓡 3) M 1 :=
    { toFun := fun _ t => χ (Sum.inl l) (leafCircle t)
      contMDiff' := fun _ => (hsm (Sum.inl l)).comp_contMDiff hc.contMDiff leafCircle_mem_leafDomain
      periodic' := fun _ t => by
        show χ (Sum.inl l) (leafCircle (t + 2 * Real.pi)) = χ (Sum.inl l) (leafCircle t)
        congr 1
        simp only [leafCircle]
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      mfderiv_ne_zero' := fun _ t => by
        refine mfderiv_comp_ne_zero_of_preservesAt (g := leafCircle)
          (hpr (Sum.inl l) _ (leafCircle_mem_leafDomain t)).2
          (((hsm (Sum.inl l)).contMDiffAt ((isOpen_chartDomain _).mem_nhds
            (leafCircle_mem_leafDomain t))).mdifferentiableAt (by simp))
          ((hc.differentiable (by simp)) t).mdifferentiableAt ?_
        rw [mfderiv_eq_fderiv]
        exact fderiv_leafCircle_ne_zero t
      injective' := fun i j s t hst => by
        refine ⟨Subsingleton.elim i j, ?_⟩
        rcases (hinj _ _ _ _ (leafCircle_mem_leafDomain s) (leafCircle_mem_leafDomain t)).1 hst with
          ⟨-, e⟩ | ⟨x, y, hxy, -, hx, hy, -⟩
        · refine exists_int_of_exp_mul_I_eq ?_
          simpa [leafCircle] using congrArg Prod.snd e
        · exact absurd ((endConstituent_eq_inl_iff.1 hx).trans
            (endConstituent_eq_inl_iff.1 hy).symm) hxy }
  exact ⟨K.union C fun i _ s t e => hγl l _ (leafCircle_mem_leafDomain t)
    (Set.mem_iUnion.2 ⟨i, s, e⟩), fun t => Knot.Link.union_castAdd K C _ 0 t,
    fun t => Knot.Link.union_natAdd K C _ 0 t⟩

/-- A loop whose class is trivial in the abelianised fundamental group lies, as an element of the
fundamental group at any point, in the commutator subgroup. -/
theorem mem_commutator_of_representsLoop {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : C(X, Y)) {a : X} {p : Path a a}
    (hp : Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p)) = 1) {ℓ : C(Circle, Y)}
    (hℓ : ∀ s : unitInterval, ℓ (Circle.exp (2 * Real.pi * s)) = e (p s)) {b : Y}
    {g : FundamentalGroup Y b} (hg : RepresentsLoop g ℓ) :
    g ∈ commutator (FundamentalGroup Y b) := by
  have h0 : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk (p.map e.continuous))) ℓ :=
    representsLoop_fromPath _ _ hℓ
  obtain ⟨q⟩ : Joined b (e a) := hg.joined.trans h0.joined.symm
  have hc := ((representsLoop_mulEquivOfPath_iff q).2 hg).isConj h0
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  let ψ := (Abelianization.of (G := FundamentalGroup Y b)).comp
    (fundamentalGroupMulEquivOfPath q).symm.toMonoidHom
  have h1 : ψ (fundamentalGroupMulEquivOfPath q g) = Abelianization.of g :=
    congrArg _ ((fundamentalGroupMulEquivOfPath q).symm_apply_apply g)
  rw [← h1, isConj_iff_eq.1 (ψ.map_isConj hc)]
  have h2 := congrArg (Abelianization.lift (ψ.comp (FundamentalGroup.map e a))) hp
  rw [Abelianization.lift_apply_of, map_one] at h2
  exact h2

/-- **The leaves of a null clasper are null-homologous**: the image, under any continuous map of the
complement of the knot, of a loop that runs round the hole of a leaf lies in the commutator
subgroup. -/
theorem mem_commutator_of_isNullClasper [T2Space M] {K : Knot.Link (𝓡 3) M 1}
    {G : GraphClasper o K.carrier} (hG : G.IsNullClasper K)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o K.carrier G.leaf G.diskLeaf G.node G.edge ends twist χ) (l : Fin G.numLeaves)
    {Y : Type*} [TopologicalSpace Y] (e : C(K.complement, Y)) {ℓ : C(Circle, Y)}
    (hℓ : ∀ (t : ℝ) (x : K.complement), (x : M) = χ (Sum.inl l) (leafCircle t) →
      ℓ (Circle.exp t) = e x) {b : Y}
    {g : FundamentalGroup Y b} (hg : RepresentsLoop g ℓ) :
    g ∈ commutator (FundamentalGroup Y b) := by
  obtain ⟨L, hL0, hL1⟩ := exists_link_leafCircle h l
  have hr : ∀ x : ↥(Set.range (L 0))ᶜ, (x : M) ∈ K.complement := by
    rintro ⟨x, hx⟩
    refine (Knot.Link.mem_complement K x).2 fun i t e => hx ⟨t, ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (hL0 t).trans e
  let i : C(↥(Set.range (L 0))ᶜ, K.complement) :=
    ⟨fun x => ⟨x, hr x⟩, continuous_subtype_val.subtype_mk _⟩
  exact mem_commutator_of_representsLoop (e.comp i) (hG.2.2 ends twist χ h l L hL0 hL1)
    (fun s => hℓ _ _ (hL1 _)) hg

end StatementNotions.NullType

end
