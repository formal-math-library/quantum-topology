import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscSheet

/-!
# Smallest sets of discs that carry a class

Every disc of a frame that reaches no core is the sheet of a map, once no suture is to be filled.
If a map to the circle without a lift on the piece has one off some of these discs, then off a
smallest such set it still has one, and the classes of these discs satisfy no relation.

## Main results

* `Canon.Sutured.HasLiftOn.of_zpow`
* `Canon.Sutured.Frame.exists_discSheets`
* `Canon.Sutured.Frame.exists_independent_discs`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace Canon.Sutured

/-- A map to the circle has a lift as soon as one of its powers other than the zeroth has. -/
theorem HasLiftOn.of_zpow {N : Type*} [TopologicalSpace N] {g : N → Circle} {S : Set N} {n : ℤ}
    (hn : n ≠ 0) (hg : ContinuousOn g S) (h : HasLiftOn (fun x => g x ^ n) S) : HasLiftOn g S := by
  obtain ⟨θ, hθ, hθg⟩ := h
  let w : N → Circle := fun x => g x * Circle.exp (-(θ x / n))
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hw : ContinuousOn w S :=
    hg.mul (Circle.exp.continuous.comp_continuousOn (hθ.div_const _).neg)
  have hwn : ∀ x ∈ S, w x ^ n = 1 := fun x hx => by
    show (g x * Circle.exp (-(θ x / n))) ^ n = 1
    rw [mul_zpow, ← Circle.exp_zsmul, show g x ^ n = Circle.exp (θ x) from (hθg x hx).symm,
      ← Circle.exp_add, zsmul_eq_mul, mul_neg, mul_div_cancel₀ _ hn', add_neg_cancel,
      Circle.exp_zero]
  have hfin : {z : Circle | z ^ n = 1}.Finite := by
    have hk : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
    refine ((Polynomial.nthRootsFinset n.natAbs (1 : ℂ)).finite_toSet.preimage
      Circle.coe_injective.injOn).subset ?_
    intro (z : Circle) (hz : z ^ n = 1)
    refine (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hk) 1).2 ?_
    have hz' : z ^ n.natAbs = 1 := by
      rcases Int.natAbs_eq n with h | h <;> rw [h] at hz
      · rwa [zpow_natCast] at hz
      · rwa [zpow_neg, zpow_natCast, inv_eq_one] at hz
    rw [← Circle.coe_pow, hz', Circle.coe_one]
  have : Finite {z : Circle | z ^ n = 1} := hfin.to_subtype
  let w' : S → {z : Circle | z ^ n = 1} := fun x => ⟨w x, hwn x x.2⟩
  have hw' : Continuous w' := (continuousOn_iff_continuous_domRestrict.1 hw).subtype_mk _
  have harg : ContinuousOn (fun x => Complex.arg (w x : ℂ)) S :=
    continuousOn_iff_continuous_domRestrict.2
      ((continuous_of_discreteTopology (f := fun z : {z : Circle | z ^ n = 1} =>
        Complex.arg ((z : Circle) : ℂ))).comp hw')
  refine ⟨fun x => Complex.arg (w x : ℂ) + θ x / n, harg.add (hθ.div_const _), fun x hx => ?_⟩
  rw [Circle.exp_add, Circle.exp_arg]
  show g x * Circle.exp (-(θ x / n)) * Circle.exp (θ x / n) = g x
  rw [mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, mul_one]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {O : Set N} {P : Piece N}

/-- The discs other than one of them form a closed set. -/
theorem Frame.isClosed_discSet_diff (F : Frame O P) {D : Set N} (hD : D ∈ F.discs) :
    IsClosed (discSet P F.core F.disc \ D) := by
  have he : discSet P F.core F.disc \ D = ⋃₀ (F.discs \ {D}) := by
    refine Subset.antisymm (fun y hy => ⟨_, ⟨mem_image_of_mem _ hy.1, fun h =>
      hy.2 (h ▸ mem_connectedComponentIn hy.1)⟩, mem_connectedComponentIn hy.1⟩) ?_
    rintro y ⟨E, ⟨hE, hne⟩, hyE⟩
    exact ⟨F.subset_discSet hE hyE, fun hyD =>
      hne ((F.eq_of_mem_discs hE hyE).symm.trans (F.eq_of_mem_discs hD hyD))⟩
  rw [he, sUnion_eq_biUnion]
  exact (F.finite_discs.subset sdiff_subset).isClosed_biUnion fun E hE =>
    (F.isCompact_of_mem_discs hE.1).isClosed

/-- Once no suture is to be filled, each disc that reaches no core is the sheet of a map. -/
theorem Frame.exists_discSheets [SigmaCompactSpace N] (F : Frame O P) :
    ∃ ψ : Set N → N → ℂ, ∀ D ∈ F.freeDiscs, ∃ Q : Piece N, Q.height = P.height ∧
      Q.sign = P.sign ∧ Q.IsSheet (ψ D) ∧ Q.sheet (ψ D) = D := by
  classical
  let Q : Piece N := { P with
    filled := ∅
    filled_subset := empty_subset _
    filled_components := fun x hx => absurd hx (notMem_empty x) }
  have key : ∀ D ∈ F.freeDiscs, ∃ φ : N → ℂ, Q.IsSheet φ ∧ Q.sheet φ = D := by
    intro D hD
    obtain ⟨φ, h1, h2, -⟩ := F.exists_discSheet Q rfl rfl (F.subset_discSet hD.1)
      (F.isCompact_of_mem_discs hD.1) (F.isClosed_discSet_diff hD.1)
      (fun x hx i h => hD.2 ⟨hD.1, i, x, hx, h⟩) (disjoint_empty D) isOpen_univ (subset_univ D)
    exact ⟨φ, h1, h2⟩
  choose! ψ hψ using key
  exact ⟨ψ, fun D hD => ⟨Q, rfl, rfl, hψ D hD⟩⟩

/-- A map without a lift on the piece that has one off some discs which reach no core has one off
a smallest set of them, and their classes satisfy no relation. -/
theorem Frame.exists_independent_discs (F : Frame O P) {Z : Set (Set N)} (hZ : Z ⊆ F.freeDiscs)
    (ψ : Set N → N → ℂ)
    (hψ : ∀ D ∈ F.freeDiscs, ∃ Q : Piece N, Q.height = P.height ∧ Q.sign = P.sign ∧
      Q.IsSheet (ψ D) ∧ Q.sheet (ψ D) = D)
    {g : N → Circle} (hg : ContinuousOn g P.side) (hne : ¬ HasLiftOn g P.side)
    (hl : HasLiftOn g (P.side \ ⋃₀ Z)) :
    ∃ B : Finset (Set N), ↑B ⊆ Z ∧ B.Nonempty ∧
      (∃ m : Set N → ℤ,
        HasLiftOn (fun x => g x * ∏ D ∈ B, sheetClass (ψ D) x ^ m D) P.side) ∧
      ∀ m : Set N → ℤ, HasLiftOn (fun x => ∏ D ∈ B, sheetClass (ψ D) x ^ m D) P.side →
        ∀ D ∈ B, m D = 0 := by
  classical
  have hZfin : Z.Finite := F.finite_discs.subset (hZ.trans sdiff_subset)
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image
    (hZfin.toFinset.powerset.filter fun B : Finset (Set N) =>
      HasLiftOn g (P.side \ ⋃₀ (B : Set (Set N)))) Finset.card
    ⟨hZfin.toFinset, by simpa using hl⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hB
  obtain ⟨hBZ, hBl⟩ := hB
  have hBZ' : (B : Set (Set N)) ⊆ Z := fun D hD => hZfin.mem_toFinset.1 (hBZ hD)
  have hsub : (B : Set (Set N)) ⊆ F.freeDiscs := hBZ'.trans hZ
  have hoff : ∀ D ∈ B, HasLiftOn (sheetClass (ψ D)) (P.side \ D) := fun D hD => by
    obtain ⟨Q, hh, -, hs, he⟩ := hψ D (hsub hD)
    have h := hs.hasLiftOn_sheetClass
    rw [he, show Q.side = P.side by simp only [Piece.side, hh]] at h
    exact h
  obtain ⟨m₀, hm₀⟩ := F.exists_hasLiftOn_mul_prod B hsub ψ (fun D hD =>
    let ⟨Q, hh, _, hs, he⟩ := hψ D (hsub hD)
    ⟨Q, hh, hs, he⟩) hg hBl
  refine ⟨B, hBZ', Finset.nonempty_iff_ne_empty.2 fun h0 => hne ?_, ⟨m₀, hm₀⟩,
    fun m hm D₀ hD₀ => ?_⟩
  · simpa [h0] using hBl
  by_contra hm0
  have hE : HasLiftOn g (P.side \ ⋃₀ ((B.erase D₀ : Finset (Set N)) : Set (Set N))) := by
    refine HasLiftOn.of_zpow hm0 (hg.mono sdiff_subset) ?_
    set T := P.side \ ⋃₀ ((B.erase D₀ : Finset (Set N)) : Set (Set N))
    -- the product with the exponents `e` has the exponent zero at `D₀`
    let e : Set N → ℤ := fun D => m₀ D₀ * m D - m₀ D * m D₀
    have he : HasLiftOn (fun x => ∏ D ∈ B, sheetClass (ψ D) x ^ e D) T := by
      rw [← Finset.insert_erase hD₀]
      simp_rw [Finset.prod_insert (Finset.notMem_erase D₀ B),
        show e D₀ = 0 by simp [e], zpow_zero, one_mul]
      have hone : HasLiftOn (fun _ => (1 : Circle)) T :=
        ⟨fun _ => 0, continuousOn_const, fun _ _ => Circle.exp_zero⟩
      have : ∀ s : Finset (Set N), s ⊆ B.erase D₀ →
          HasLiftOn (fun x => ∏ D ∈ s, sheetClass (ψ D) x ^ e D) T := by
        intro s hs
        induction s using Finset.induction with
        | empty => simpa using hone
        | insert D s hD ih =>
          rw [Finset.insert_subset_iff] at hs
          simp_rw [Finset.prod_insert hD]
          exact (((hoff D (Finset.mem_of_mem_erase hs.1)).mono fun x hx =>
            ⟨hx.1, fun h => hx.2 ⟨D, hs.1, h⟩⟩).zpow _).mul (ih hs.2)
      exact this _ subset_rfl
    have h1 := ((hm₀.zpow (m D₀)).mul ((hm.zpow (-m₀ D₀)).mono subset_rfl)).mono
      (sdiff_subset : T ⊆ P.side)
    refine (HasLiftOn.mul h1 he).congr fun x hx => ?_
    simp only [mul_zpow, ← Finset.prod_zpow, ← zpow_mul, mul_assoc, ← Finset.prod_mul_distrib,
      ← zpow_add]
    rw [Finset.prod_eq_one fun D _ => ?_, mul_one]
    rw [show m₀ D * m D₀ + m D * -m₀ D₀ + e D = 0 by simp only [e]; ring, zpow_zero]
  have hcard := hmin (B.erase D₀) (Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hBZ), hE⟩)
  exact absurd (Finset.card_erase_lt_of_mem hD₀) hcard.not_gt

end Canon.Sutured

end
