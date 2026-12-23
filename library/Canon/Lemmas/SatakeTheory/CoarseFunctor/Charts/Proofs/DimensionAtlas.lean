import Canon.ClassicalLanglands.BunDeformation.Proofs
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bun
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Dimension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.TargetCharts

/-!
# Charts of the gerbe of square roots, with their dimensions

The gerbe of square roots of a line on the stack of bundles has charts with coordinates that reach
every point.  If the stack has dimension `δ`, the coproduct of a chart with `n` coordinates and a
smooth point of dimension at most `r` has dimension at most `r + n - δ`.

## Main result

* `SatakeTheory.CoarseFunctor.Vanishing.exists_dimensionAtlas`
-/

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsStatement
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.CoarseFunctor.Vanishing

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))

include hG

/-- **Charts with coordinates and their relative dimension.** -/
theorem exists_dimensionAtlas {δ : ℤ} (hδ : (Bun.toBase (C := X)
      (G := (Spec (.of H)).asOver (Spec (.of k)))).IsSmoothOfDimension δ) :
    ∃ (Λ : Type (u + 1)) (t : Λ → (squareRootGerbe L).obj) (n : Λ → ℕ),
      (∀ l, (squareRootGerbe L).HasInfinitesimalLifting (t l) ∧
        Algebra.Smooth k ((squareRootGerbe L).p.obj (t l)) ∧
        Nonempty (CoordinateSystem k ((squareRootGerbe L).p.obj (t l)) (Fin (n l))) ∧
        ∀ (z c : (squareRootGerbe L).obj) (m : z ⟶ c) (m' : t l ⟶ c) (r : ℕ),
          (∀ {y : (squareRootGerbe L).obj} (f : z ⟶ y) (g : t l ⟶ y), ∃! s : c ⟶ y,
            m ≫ s = f ∧ m' ≫ s = g) →
          Algebra.Smooth k ((squareRootGerbe L).p.obj z) →
          (∀ p, Module.rankAtStalk (R := (squareRootGerbe L).p.obj z)
            Ω[(squareRootGerbe L).p.obj z⁄k] p ≤ r) →
          ∀ p, (Module.rankAtStalk (R := (squareRootGerbe L).p.obj c)
            Ω[(squareRootGerbe L).p.obj c⁄k] p : ℤ) + δ ≤ r + n l) ∧
      ∀ x, (squareRootGerbe L).IsLocallyReached RingHom.Smooth t x := by
  let _ : HasDerivedCategory.{u + 1} X.left.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory.{u + 1} (ModuleCat.{u} (CommRingCat.of k)) :=
    HasDerivedCategory.standard _
  obtain ⟨-, -, hΔ, -, -⟩ := bunG_isSmooth_algebraicStack_proved X H hG
  obtain ⟨ι, a, ha, hdim⟩ := BunPoint.exists_hasDimension hΔ hδ
  have h2 : IsUnit (2 : k) := isUnit_iff_ne_zero.2 two_ne_zero
  obtain ⟨J, b, hb, hblift, hbase⟩ := exists_isLocallyReached_squareRootGerbe L h2
    (P := RingHom.Smooth) RingHom.Smooth.stableUnderComposition (fun f hf ↦ by
      let := f.toAlgebra
      have : Algebra.Etale _ _ := hf
      exact RingHom.smooth_algebraMap.2 inferInstance) a
  have hbdim (j) : (squareRootGerbe L).HasInfinitesimalLifting (b j) ∧
      ∃ r n : ℕ, (b j : SquareRootPoint L).point.HasDimension r n ∧ (n : ℤ) - r = δ := by
    obtain ⟨i, g, m, e, hm⟩ := hbase j
    obtain ⟨hi, r, n, hrn, hd⟩ := hdim i
    exact ⟨hblift j (hi.away m g e hm), r, n, hrn.away m g e hm, hd⟩
  have hsm (j) : Algebra.Smooth k ((squareRootGerbe L).p.obj (b j)) := by
    obtain ⟨-, r, n, hrn, -⟩ := hbdim j
    exact .of_locally hrn.locally
  obtain ⟨Λ, t, ht, hΛ⟩ := exists_coordinateCharts (X := squareRootGerbe L) b hsm
  choose n ct using fun l ↦ (hΛ l).1
  refine ⟨ULift.{u + 1} Λ, fun l ↦ t l.down, fun l ↦ n l.down, fun ⟨l⟩ ↦ ?_, fun x p ↦ ?_⟩
  · obtain ⟨-, j, f, g, e, hf⟩ := hΛ l
    obtain ⟨hj, r₀, n₀, hrn, hd⟩ := hbdim j
    have hlift := hj.away f g e hf
    have htl : (t l : SquareRootPoint L).point.HasDimension r₀ n₀ := hrn.away _ g e hf
    have hst : Algebra.Smooth k ((squareRootGerbe L).p.obj (t l)) := .of_locally htl.locally
    refine ⟨hlift, hst, ct l, fun z c m m' r hc hz hr p ↦ ?_⟩
    -- the coproduct is smooth
    obtain ⟨c', m₁, m₂, hc', -, hsc'⟩ :=
      exists_smooth_coproduct_squareRootGerbe_bunStack L hlift z
    obtain ⟨s, ⟨h₁, h₁'⟩, -⟩ := hc m₂ m₁
    obtain ⟨s', ⟨h₂, h₂'⟩, -⟩ := hc' m' m
    let E : c ≅ c' :=
      { hom := s
        inv := s'
        hom_inv_id := (hc m m').unique ⟨by rw [← Category.assoc, h₁, h₂'],
          by rw [← Category.assoc, h₁', h₂]⟩ ⟨Category.comp_id _, Category.comp_id _⟩
        inv_hom_id := (hc' m₁ m₂).unique ⟨by rw [← Category.assoc, h₂, h₁'],
          by rw [← Category.assoc, h₂', h₁]⟩ ⟨Category.comp_id _, Category.comp_id _⟩ }
    have hsc : Algebra.Smooth k ((squareRootGerbe L).p.obj c) :=
      .of_equiv (CommAlgCat.algEquivOfIso ((squareRootGerbe L).p.mapIso E.symm))
    -- the number of coordinates is the dimension
    have hn : n l = n₀ := by
      let q : PrimeSpectrum ((squareRootGerbe L).p.obj (t l)) :=
        p.comap ((squareRootGerbe L).p.map m').hom.toRingHom
      have := q.nontrivial
      let B := (ct l).some.basis
      have := Module.Free.of_basis B
      have h : Module.rankAtStalk Ω[(squareRootGerbe L).p.obj (t l)⁄k] q = n₀ :=
        Algebra.rankAtStalk_kaehlerDifferential htl.locally q
      rw [← h, Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_card_basis B]
      simp
    have hz' : Algebra.Smooth k (z : SquareRootPoint L).point.algebra := hz
    have hc'' : Algebra.Smooth k (c : SquareRootPoint L).point.algebra := hsc
    have h : Module.rankAtStalk Ω[(squareRootGerbe L).p.obj c⁄k] p ≤ r + r₀ :=
      (htl.rankAtStalk_le h2 hΔ hc p).trans (Nat.add_le_add_right (hr _) r₀)
    change _ ≤ (r : ℤ) + n l
    omega
  · obtain ⟨c, m, hm, hp, l, hl⟩ := ht x (hb x (ha _)) p
    exact ⟨c, m, hm, hp, ⟨l⟩, hl⟩

end SatakeTheory.CoarseFunctor.Vanishing
