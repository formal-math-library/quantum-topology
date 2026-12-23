/-
The skein algebra of a punctured surface with the small loops around the punctures set equal to
a scalar.
-/
import Canon.Lemmas.Skein.Peripheral.Leading

/-!
# The skein algebra with scalar loops around the punctures

Let `ι` present the oriented surface `F` as a closed surface with finitely many points removed
and let `P v` be the central classes of the small loops around the punctures.  For a scalar `δ`
the submodule `J` spanned by the `(P v - δ) y` is the kernel of a projection of the skein
algebra: the projection removes the curves around punctures from a monomial, each for a factor
`δ`.  So `J` is closed under division by regular scalars, which is what the quantum lower bound
for the algebra of arcs and links of Roger and Yang uses.

## Main results

* `Skein.ThreadedDiagram.exists_peripheralProjection`: the projection;
  `Skein.ThreadedDiagram.exists_peripheralProjection_monomial`: its values on monomials.
* `Skein.ThreadedDiagram.mem_iSup_range_of_smul_mem`: no torsion modulo `J`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

open Surface

namespace ThreadedDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} {ι : F → Sbar}
  (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ)
  (hS : IsPuncturedSurface ι g s)
  (hgs : (Set.range ι)ᶜ.Nonempty → ¬ (g = 0 ∧ s ≤ 2)) [Fintype ↥(Set.range ι)ᶜ]
  (P : ↥(Set.range ι)ᶜ → Subalgebra.center R (SkeinModule (thickenedOrientation o) R A))
  (hP : ∀ v : ↥(Set.range ι)ᶜ, ∃ C : Set F, IsSmoothSimpleClosedCurve C ∧
    IsPeripheralLoopAround (Set.range ι)ᶜ (v : Sbar) (ι '' C) ∧
    (P v : SkeinModule (thickenedOrientation o) R A) = curveClass o R A C)
  (δ : R)

include hS hgs hP

open Classical in
/-- **Setting the loops around the punctures equal to `δ`, on monomials.**  There is a linear map
`r` of the skein algebra which takes the factor `δ` out of every multiplication by a loop around a
puncture and changes no element modulo the span of the `(P v - δ) y`; it takes a monomial to the
monomial of its curves that are no loops around punctures, times a power of `δ`. -/
theorem exists_peripheralProjection_monomial :
    ∃ r : SkeinModule (thickenedOrientation o) R A →ₗ[R] SkeinModule (thickenedOrientation o) R A,
      (∀ v y, r ((P v : SkeinModule (thickenedOrientation o) R A) * y) = δ • r y) ∧
      (∀ x, x - r x ∈ ⨆ v, LinearMap.range
        (LinearMap.mulLeft R (P v : SkeinModule (thickenedOrientation o) R A) -
          δ • LinearMap.id)) ∧
      ∀ w : ThreadedDiagram F, (∀ i, 1 ≤ w.colour i) → r (w.monomial o R A) =
        δ ^ (∑ i, if ∃ v, (P v : SkeinModule (thickenedOrientation o) R A) =
            w.componentClass o R A i then w.colour i else 0) •
          w.monomialOf o R A fun i => if ∃ v, (P v : SkeinModule (thickenedOrientation o) R A) =
            w.componentClass o R A i then 0 else w.colour i := by
  set J := ⨆ v, LinearMap.range
    (LinearMap.mulLeft R (P v : SkeinModule (thickenedOrientation o) R A) - δ • LinearMap.id)
    with hJ
  let keep : SkeinModule (thickenedOrientation o) R A → ℕ → ℕ := fun x k =>
    if ∃ v, (P v : SkeinModule (thickenedOrientation o) R A) = x then 0 else k
  let drop : SkeinModule (thickenedOrientation o) R A → ℕ → ℕ := fun x k =>
    if ∃ v, (P v : SkeinModule (thickenedOrientation o) R A) = x then k else 0
  have hkeep0 : ∀ x, keep x 0 = 0 := fun x => ite_self 0
  have hdrop0 : ∀ x, drop x 0 = 0 := fun x => ite_self 0
  let val : ThreadedDiagram F → SkeinModule (thickenedOrientation o) R A := fun w =>
    δ ^ (∑ i, drop (w.componentClass o R A i) (w.colour i)) •
      w.monomialOf o R A fun i => keep (w.componentClass o R A i) (w.colour i)
  obtain ⟨b, hb⟩ := exists_basis_monomial o R A
  let r := b.constr R (Quot.lift (fun w => val w.1) fun w w' h => by
    simp only [val, h.sum_eq o R A drop, h.monomialOf_eq o R A keep])
  have hr : ∀ w : {w : ThreadedDiagram F // ∀ i, 1 ≤ w.colour i},
      r (w.1.monomial o R A) = val w.1 := fun w => by
    rw [← hb w]
    exact b.constr_basis R _ _
  refine ⟨r, fun v y => ?_, fun x => ?_, fun w hw => hr ⟨w, hw⟩⟩
  · suffices h : r ∘ₗ LinearMap.mulLeft R (P v : SkeinModule (thickenedOrientation o) R A) =
        δ • r from LinearMap.congr_fun h y
    refine b.ext fun q => Quot.inductionOn q fun w => ?_
    rw [hb, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, hr]
    -- the product is the monomial of a diagram that contains the curves of `w` and the loop
    obtain ⟨ŵ, emb, hemb, hidx⟩ := exists_embedding_of_peripheral o R A hS hgs
      (fun v => (P v : SkeinModule (thickenedOrientation o) R A)) hP w.1
    obtain ⟨l, hl⟩ := hidx v
    let j := Function.extend emb w.1.colour 0
    have hj : ∀ i, j (emb i) = w.1.colour i := fun i => emb.injective.extend_apply _ _ i
    have hj0 : ∀ k, k ∉ Set.range emb → j k = 0 := fun k hk =>
      Function.extend_apply' (f := emb) w.1.colour (0 : Fin ŵ.n → ℕ) k hk
    let J' : Fin ŵ.n → ℕ := Pi.single l 1 + j
    obtain ⟨W, emb', hpos, hemb', hcol, hoff⟩ := exists_pos_embedding ŵ J'
    have hW : (P v : SkeinModule (thickenedOrientation o) R A) * w.1.monomial o R A =
        W.monomial o R A := by
      rw [monomial_eq_monomialOf, monomial_eq_monomialOf,
        monomialOf_eq_of_pos_embedding o R A emb' hemb' _ hcol hoff (fun _ k => k) fun _ => rfl,
        monomialOf_add, monomialOf_single, hl, pow_one,
        monomialOf_eq_of_embedding o R A emb hemb j hj0]
      simp only [hj]
    rw [hW, hr ⟨W, hpos⟩]
    have hcl : ∀ i, ŵ.componentClass o R A (emb i) = w.1.componentClass o R A i := fun i =>
      congrArg (curveClass o R A) (hemb i)
    have hP' : ∃ u, (P u : SkeinModule (thickenedOrientation o) R A) =
        ŵ.componentClass o R A l := ⟨v, hl.symm⟩
    have hd : ∀ k, drop (ŵ.componentClass o R A k) (J' k) =
        (Pi.single l 1 : Fin ŵ.n → ℕ) k + drop (ŵ.componentClass o R A k) (j k) := fun k => by
      rcases eq_or_ne k l with rfl | hk
      · simp only [drop, J', if_pos hP', Pi.add_apply, Pi.single_eq_same]
      · simp [J', hk]
    have hk : ∀ k, keep (ŵ.componentClass o R A k) (J' k) =
        keep (ŵ.componentClass o R A k) (j k) := fun k => by
      rcases eq_or_ne k l with rfl | hk
      · simp only [keep, J', if_pos hP']
      · simp [J', hk]
    simp only [val]
    rw [sum_eq_of_pos_embedding o R A emb' hemb' _ hcol hoff drop hdrop0,
      monomialOf_eq_of_pos_embedding o R A emb' hemb' _ hcol hoff keep hkeep0]
    simp only [hd, hk]
    rw [Finset.sum_add_distrib, Finset.sum_pi_single', if_pos (Finset.mem_univ _), pow_add,
      pow_one, mul_smul,
      monomialOf_eq_of_embedding o R A emb hemb _ fun k hk => by rw [hj0 k hk, hkeep0],
      ← Fintype.sum_of_injective emb emb.injective
        (fun i => drop (w.1.componentClass o R A i) (w.1.colour i))
        (fun k => drop (ŵ.componentClass o R A k) (j k))
        (fun k hk => by rw [hj0 k hk, hdrop0]) fun i => by rw [hcl, hj]]
    simp only [hj, hcl]
  · suffices h : ∀ q, b q - r (b q) ∈ J by
      have hs : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
      induction hs using Submodule.span_induction with
      | mem y hy => obtain ⟨q, rfl⟩ := hy; exact h q
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, add_sub_add_comm]; exact J.add_mem hy hz
      | smul c y _ hy => rw [map_smul, ← smul_sub]; exact J.smul_mem c hy
    refine fun q => Quot.inductionOn q fun w => ?_
    rw [hb, hr]
    -- a product of loops around punctures is a power of `δ` modulo `J`
    have hgen : ∀ u y, (P u : SkeinModule (thickenedOrientation o) R A) * y - δ • y ∈ J :=
      fun u y => Submodule.mem_iSup_of_mem u ⟨y, rfl⟩
    have hpow : ∀ (u : ↥(Set.range ι)ᶜ) (k : ℕ) y,
        (P u : SkeinModule (thickenedOrientation o) R A) ^ k * y - δ ^ k • y ∈ J := fun u k => by
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        convert J.add_mem (hgen u ((P u : SkeinModule (thickenedOrientation o) R A) ^ k * y))
          (J.smul_mem δ (ih y)) using 1
        rw [pow_succ', pow_succ', mul_assoc, mul_smul, smul_sub]
        abel
    have hlist : ∀ (n : ℕ) (f : Fin n → SkeinModule (thickenedOrientation o) R A) (k : Fin n → ℕ),
        (∀ i, k i ≠ 0 → ∃ u, (P u : SkeinModule (thickenedOrientation o) R A) = f i) →
        ∀ y, (List.ofFn fun i => f i ^ k i).prod * y - δ ^ (∑ i, k i) • y ∈ J := by
      intro n
      induction n with
      | zero => intro f k _ y; simp
      | succ n ih =>
        intro f k hk y
        have h1 := ih (fun i => f i.succ) (fun i => k i.succ) (fun i => hk i.succ) y
        rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, pow_add, mul_assoc, mul_smul]
        rcases eq_or_ne (k 0) 0 with h0 | h0
        · simpa [h0] using h1
        · obtain ⟨u, hu⟩ := hk 0 h0
          rw [← hu]
          convert J.add_mem (hpow u (k 0) ((List.ofFn fun i => f i.succ ^ k i.succ).prod * y))
            (J.smul_mem (δ ^ k 0) h1) using 1
          rw [smul_sub]
          abel
    have hsplit : w.1.colour = (fun i => drop (w.1.componentClass o R A i) (w.1.colour i)) +
        fun i => keep (w.1.componentClass o R A i) (w.1.colour i) := funext fun i => by
      simp only [Pi.add_apply, drop, keep]
      split_ifs <;> simp
    have he : w.1.monomial o R A =
        w.1.monomialOf o R A (fun i => drop (w.1.componentClass o R A i) (w.1.colour i)) *
          w.1.monomialOf o R A fun i => keep (w.1.componentClass o R A i) (w.1.colour i) := by
      rw [monomial_eq_monomialOf, ← monomialOf_add, ← hsplit]
    rw [he]
    refine hlist _ _ _ (fun i hi => ?_) _
    simp only [drop] at hi
    split_ifs at hi with h
    · exact h
    · exact absurd rfl hi

/-- **Setting the loops around the punctures equal to `δ`.**  There is a linear map `r` of the
skein algebra which takes the factor `δ` out of every multiplication by a loop around a puncture
and changes no element modulo the span of the `(P v - δ) y`. -/
theorem exists_peripheralProjection :
    ∃ r : SkeinModule (thickenedOrientation o) R A →ₗ[R] SkeinModule (thickenedOrientation o) R A,
      (∀ v y, r ((P v : SkeinModule (thickenedOrientation o) R A) * y) = δ • r y) ∧
      ∀ x, x - r x ∈ ⨆ v, LinearMap.range
        (LinearMap.mulLeft R (P v : SkeinModule (thickenedOrientation o) R A) -
          δ • LinearMap.id) :=
  let ⟨r, h, h', _⟩ := exists_peripheralProjection_monomial o R A hS hgs P hP δ
  ⟨r, h, h'⟩

/-- **No torsion with scalar loops around the punctures.**  A regular scalar can be cancelled
modulo the span of the `(P v - δ) y`. -/
theorem mem_iSup_range_of_smul_mem {t : R} (ht : IsSMulRegular R t)
    {x : SkeinModule (thickenedOrientation o) R A}
    (h : t • x ∈ ⨆ v, LinearMap.range
      (LinearMap.mulLeft R (P v : SkeinModule (thickenedOrientation o) R A) - δ • LinearMap.id)) :
    x ∈ ⨆ v, LinearMap.range
      (LinearMap.mulLeft R (P v : SkeinModule (thickenedOrientation o) R A) -
        δ • LinearMap.id) := by
  obtain ⟨r, hrP, hrJ⟩ := exists_peripheralProjection o R A hS hgs P hP δ
  have hker : (⨆ v, LinearMap.range
      (LinearMap.mulLeft R (P v : SkeinModule (thickenedOrientation o) R A) - δ • LinearMap.id)) ≤
      LinearMap.ker r := by
    refine iSup_le fun v => ?_
    rintro _ ⟨y, rfl⟩
    simp [hrP]
  obtain ⟨b, -⟩ := exists_basis_monomial o R A
  have h0 : r x = 0 := by
    have h1 : t • r x = 0 := by rw [← map_smul]; exact hker h
    refine b.repr.injective (Finsupp.ext fun q => ht ?_)
    simpa using congrArg (fun z => b.repr z q) h1
  simpa [h0] using hrJ x

end ThreadedDiagram

end Skein
