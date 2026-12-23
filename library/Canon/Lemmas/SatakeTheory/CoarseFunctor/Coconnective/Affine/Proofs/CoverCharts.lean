import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SliceCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts

/-!
# Charts with a further property

Let a property of points of the gerbe of square roots over the stack of bundles hold after smooth
coverings and be kept by maps of points.  Then the smooth points that have it and lift along
square-zero thickenings are charts: they reach every point and have smooth coproducts.

## Main results

* `SatakeTheory.CoarseFunctor.hasInfinitesimalLifting_of_smooth`: points smooth over a chart;
* `SatakeTheory.CoarseFunctor.exists_charts_of_cover`: the charts.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Lifting

variable {k : Type u} [CommRing k] {V : ClassicalPrestack k} {a b : V.obj}

/-- Points smooth over a point that lifts along thickenings lift along thickenings. -/
theorem hasInfinitesimalLifting_of_smooth (ha : V.HasInfinitesimalLifting a) (m : a ⟶ b)
    (hm : (V.p.map m).hom.toRingHom.Smooth) : V.HasInfinitesimalLifting b := by
  intro t t₀ p hp hsq f
  obtain ⟨g, hg⟩ := ha p hp hsq (m ≫ f)
  let _ : Algebra (V.p.obj a) (V.p.obj b) := (V.p.map m).hom.toRingHom.toAlgebra
  let _ : Algebra (V.p.obj a) (V.p.obj t) := (V.p.map g).hom.toRingHom.toAlgebra
  let _ : Algebra (V.p.obj a) (V.p.obj t₀) := (V.p.map (g ≫ p)).hom.toRingHom.toAlgebra
  have : IsScalarTower k (V.p.obj a) (V.p.obj b) :=
    .of_algebraMap_eq fun r => ((V.p.map m).hom.commutes r).symm
  have : IsScalarTower k (V.p.obj a) (V.p.obj t) :=
    .of_algebraMap_eq fun r => ((V.p.map g).hom.commutes r).symm
  have : Algebra.Smooth (V.p.obj a) (V.p.obj b) := RingHom.smooth_algebraMap.1 hm
  let f' : V.p.obj b →ₐ[V.p.obj a] V.p.obj t₀ :=
    { (V.p.map f).hom.toRingHom with
      commutes' := fun r => by
        change (V.p.map m ≫ V.p.map f).hom r = (V.p.map (g ≫ p)).hom r
        rw [← V.p.map_comp, hg] }
  let p' : V.p.obj t →ₐ[V.p.obj a] V.p.obj t₀ :=
    { (V.p.map p).hom.toRingHom with
      commutes' := fun r => (congrArg (fun h => h.hom r) (V.p.map_comp g p)).symm }
  have hker : IsNilpotent (RingHom.ker (p' : V.p.obj t →+* V.p.obj t₀)) :=
    ⟨2, by
      rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      exact fun x hx y hy => hsq x y hx hy⟩
  let h := Algebra.FormallySmooth.liftOfSurjective f' p' hp hker
  obtain ⟨χ, hχ, hχ'⟩ := V.exists_factor m g (CommAlgCat.ofHom (h.restrictScalars k))
    (CommAlgCat.hom_ext (AlgHom.ext fun r => (h.commutes r).symm))
  refine ⟨χ, V.hom_ext_of_factor m ?_ (by rw [reassoc_of% hχ', hg])⟩
  rw [V.p.map_comp, hχ]
  exact CommAlgCat.hom_ext (AlgHom.ext fun r =>
    Algebra.FormallySmooth.liftOfSurjective_apply f' p' hp hker r)

/-- Points smooth over a smooth point are smooth. -/
theorem smooth_of_hom [Algebra.Smooth k (V.p.obj a)] (m : a ⟶ b)
    (hm : (V.p.map m).hom.toRingHom.Smooth) : Algebra.Smooth k (V.p.obj b) := by
  let _ : Algebra (V.p.obj a) (V.p.obj b) := (V.p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (V.p.obj a) (V.p.obj b) :=
    .of_algebraMap_eq fun r => ((V.p.map m).hom.commutes r).symm
  have : Algebra.Smooth (V.p.obj a) (V.p.obj b) := RingHom.smooth_algebraMap.1 hm
  exact .comp k (V.p.obj a) _

end Lifting

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- **Charts with a further property** that holds after smooth coverings and is kept by maps of
points. -/
theorem exists_charts_of_cover (hG : HopfAlgebra.IsReductive k H)
    (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
    {D : ObjectProperty (squareRootGerbe L).obj}
    (hD : ∀ {s s' : (squareRootGerbe L).obj}, (s ⟶ s') → D s → D s')
    (hcov : ∀ s : (squareRootGerbe L).obj, ∃ (s' : (squareRootGerbe L).obj) (m : s ⟶ s'),
      ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
        Function.Surjective (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom) ∧
          D s') :
    ∃ (Λ : Type (u + 1)) (a : Λ → (squareRootGerbe L).obj)
      (P : ObjectProperty (squareRootGerbe L).obj), (∀ i, P (a i)) ∧ P ≤ D ∧
      (∀ (x : (squareRootGerbe L).obj) (p : PrimeSpectrum ((squareRootGerbe L).p.obj x)),
        ∃ (i : Λ) (b : (squareRootGerbe L).obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
          ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom)) ∧
      (∀ i b, P b → ∃ (c : (squareRootGerbe L).obj) (m : a i ⟶ c) (n : b ⟶ c), P c ∧
        ∀ {y : (squareRootGerbe L).obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y,
          m ≫ t = f ∧ n ≫ t = g) ∧
      ∀ b, P b → ∀ x : (squareRootGerbe L).obj, ∃ (c : (squareRootGerbe L).obj) (m : x ⟶ c)
        (n : b ⟶ c), ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
          ∀ {y : (squareRootGerbe L).obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y,
            m ≫ t = f ∧ n ≫ t = g := by
  let P : ObjectProperty (squareRootGerbe L).obj := fun s =>
    Algebra.Smooth k ((squareRootGerbe L).p.obj s) ∧ (squareRootGerbe L).HasInfinitesimalLifting s ∧
      D s
  have hs (b) (hb : P b) (x : (squareRootGerbe L).obj) :=
    have := hb.1
    exists_smooth_coproduct_of_lifting hG L hb.2.1 x
  refine ⟨Subtype P, Subtype.val, P, fun i => i.2, fun s hs => hs.2.2, fun x p => ?_,
    fun i b hb => ?_, hs⟩
  · obtain ⟨I, a, h₁, h₂, h₃⟩ := exists_smooth_gerbeCharts hG C L
    obtain ⟨i, b, m, ⟨n⟩, hm, q₀, rfl⟩ := h₃ x p
    obtain ⟨s', m', hm', hsurj, hs'⟩ := hcov (a i)
    obtain ⟨B, j, l, hjl, hj, q, rfl⟩ := exists_smooth_square ((squareRootGerbe L).p.map n)
      ((squareRootGerbe L).p.map m') hm' (p := q₀) (hsurj _)
    obtain ⟨b', n', e, hn'⟩ := (squareRootGerbe L).exists_lift_iso b j
    obtain ⟨χ, -, -⟩ := (squareRootGerbe L).exists_factor m' (n ≫ n') (l ≫ e.hom) (by
      rw [Functor.map_comp, hn', reassoc_of% hjl])
    have := h₁ i
    refine ⟨⟨s', smooth_of_hom m' hm', hasInfinitesimalLifting_of_smooth (h₂ i) m' hm', hs'⟩, b',
      m ≫ n', ⟨χ⟩, ?_, PrimeSpectrum.comap e.inv.hom.toRingHom q, ?_⟩
    · rw [Functor.map_comp, hn']
      exact hm.comp (hj.comp (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso e).bijective))
    · have h : PrimeSpectrum.comap (e.hom ≫ e.inv).hom.toRingHom q = q := by
        rw [e.hom_inv_id]
        rfl
      rw [Functor.map_comp, hn']
      exact congrArg (fun q => PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom
        (PrimeSpectrum.comap j.hom.toRingHom q)) h
  · obtain ⟨c, m, n, hm, hu⟩ := hs b hb i.1
    have := i.2.1
    exact ⟨c, m, n, ⟨smooth_of_hom m hm, hasInfinitesimalLifting_of_smooth i.2.2.1 m hm,
      hD n hb.2.2⟩, hu⟩

end SatakeTheory.CoarseFunctor

end
