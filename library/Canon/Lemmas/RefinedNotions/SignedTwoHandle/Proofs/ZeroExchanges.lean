/-
Exchanges of circles without triangles are zero.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.ZeroMorphisms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.TurnExchanges

/-!
# Exchanges without triangles

An exchange of the upper circles counts triangles.  So it is zero when there are none between the
generators of the two pairs, and two exchanges in a row are zero when no two triangles follow each
other.

## Main results

* `RefinedNotions.SignedNaturality.circleTurnHom_eq_zero`: one exchange.
* `RefinedNotions.SignedNaturality.circleTurnHom_comp_eq_zero`: two exchanges in a row.
-/

open CategoryTheory Limits Set Finsupp HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Maps that vanish** have the morphism zero. -/
theorem ClassComplex.hom_eq_zero {C C' : ClassComplex} {f : (C.basis →₀ ℤ) →ₗ[ℤ] (C'.basis →₀ ℤ)}
    {hf : C.IsMap C' f} (h : ∀ x v, f (single x 1) v = 0) : hom f hf = 0 := by
  obtain rfl : f = 0 := Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext (h x))
  refine SignedGroup.homMk_eq_iff.2 ⟨1, Submonoid.one_mem _, fun x => ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_cycleClass x
  rfl

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {i j l o : Fin N}

namespace SignRule.IsUpperHom

variable {D : MultiDiagram N} {σ : SignRule D.Surface D.d} {m : Fin D.k} {Δ : MultiAnalyticData D}
  {P R V : D.PathOn} {hjl : j ≠ l} {hlo : l ≠ o} {S₁ : Set (D.Generator i j)}
  {S₂ : Set (D.Generator i l)} {S₃ : Set (D.Generator i o)} (hij : i ≠ j) (hil : i ≠ l)
  {φ : (σ.pathComplex m P S₁).group ⟶ (σ.pathComplex m R S₂).group}
  (hφ : σ.IsUpperHom Δ m hjl P R φ)
include hij hil hφ

/-- The morphism of a hat top is zero when there are no triangles. -/
theorem eq_zero (h : ∀ x ∈ S₁, ∀ y ∈ torsionGenerators D m j l, ∀ v ∈ S₂,
    IsEmpty (D.TriClass x y v)) : φ = 0 := by
  obtain ⟨Q, K, θ, hf, -, -, -, rfl⟩ := hφ
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  refine ClassComplex.hom_eq_zero fun (x : S₁) (v : S₂) => by_contra fun hv => ?_
  obtain ⟨y, ⟨ψ⟩⟩ := exists_triClass_of_upperMap_ne_zero hv
  exact (h x x.2 y y.2 v v.2).elim ψ

/-- The morphisms of two hat tops compose to zero when no two triangles follow each other. -/
theorem comp_eq_zero (hio : i ≠ o) (h : ∀ x ∈ S₁, ∀ y ∈ torsionGenerators D m j l, ∀ p ∈ S₂,
      ∀ z ∈ torsionGenerators D m l o, ∀ v ∈ S₃, D.TriClass x y p → IsEmpty (D.TriClass p z v))
    {ψ : (σ.pathComplex m R S₂).group ⟶ (σ.pathComplex m V S₃).group}
    (hψ : σ.IsUpperHom Δ m hlo R V ψ) : φ ≫ ψ = 0 := by
  obtain ⟨Q, K, θ, hf, -, -, -, rfl⟩ := hφ
  obtain ⟨Q', K', θ', hg, -, -, -, rfl⟩ := hψ
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have : Finite (D.Generator l o) := (D.pair l o hlo).finite_generator
  have : Finite (D.Generator i o) := (D.pair i o hio).finite_generator
  have key (x : S₁) (v : S₃) :
      σ.upperMap m K' S₂ S₃ θ' (σ.upperMap m K S₁ S₂ θ (single x 1)) v = 0 := by_contra fun hv => by
    rw [← sum_single (σ.upperMap m K S₁ S₂ θ (single x 1)), map_finsuppSum,
      Finsupp.sum_apply] at hv
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    obtain ⟨y, ⟨τ⟩⟩ := exists_triClass_of_upperMap_ne_zero (mem_support_iff.1 hp)
    obtain ⟨_, z, hp', -, ⟨τ'⟩⟩ := exists_triClass_of_product_ne_zero hne
    obtain rfl := eq_of_single_apply_ne_zero hp'
    exact (h x x.2 y y.2 p p.2 z z.2 v v.2 τ).elim τ'
  exact (ClassComplex.hom_comp hf hg).trans (ClassComplex.hom_eq_zero key)

end SignRule.IsUpperHom

section Surface

variable {M : MultiDiagram N} {m : Fin M.k} {Δ : MultiAnalyticData M} {W : C(M.Surface, Circle)}
  {T : Set (Fin N)} {X : MarkedSurface M.Surface} {hij : i ≠ j} {hil : i ≠ l} {hio : i ≠ o}
  {hjl : j ≠ l} {hlo : l ≠ o} {S₁ : Set (M.Generator i j)} {S₂ : Set (M.Generator i l)}
  {S₃ : Set (M.Generator i o)} {P R V : MarkedPath (M := M) X}
  {φ : (surfaceComplex (M.pair i j hij) W m S₁ P).group ⟶
    (surfaceComplex (M.pair i l hil) W m S₂ R).group}
  (hφ : IsSurfaceUpperHom W T m hij hjl hil S₁ S₂ Δ P R φ)
include hφ

/-- Over a marked surface the morphism of a hat top is zero when there are no triangles. -/
theorem IsSurfaceUpperHom.eq_zero (h : ∀ x ∈ S₁, ∀ y ∈ torsionGenerators M m j l, ∀ v ∈ S₂,
    IsEmpty (M.TriClass x y v)) : φ = 0 := by
  obtain ⟨φ₀, _, k, hφ, e⟩ := hφ
  have := k.mono_hom
  have h₀ : φ₀ = 0 := hφ.eq_zero hij hil ?_
  · exact (cancel_mono (ClassComplex.hom _ k.isMap)).1 (by rw [e, h₀, comp_zero, zero_comp])
  rintro _ ⟨x, hx, rfl⟩ y hy _ ⟨v, hv, rfl⟩
  rw [← image_markedPoint_torsionGenerators (M := M) m hjl X] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  exact ⟨fun ψ => (h x hx y hy v hv).elim (nonempty_triangleClass_of_marked X ψ).some⟩

/-- Over a marked surface the morphisms of two hat tops compose to zero when no two triangles follow
each other. -/
theorem IsSurfaceUpperHom.comp_eq_zero (h : ∀ x ∈ S₁, ∀ y ∈ torsionGenerators M m j l, ∀ p ∈ S₂,
      ∀ z ∈ torsionGenerators M m l o, ∀ v ∈ S₃, M.TriClass x y p → IsEmpty (M.TriClass p z v))
    {ψ : (surfaceComplex (M.pair i l hil) W m S₂ R).group ⟶
      (surfaceComplex (M.pair i o hio) W m S₃ V).group}
    (hψ : IsSurfaceUpperHom W T m hil hlo hio S₂ S₃ Δ R V ψ) : φ ≫ ψ = 0 := by
  obtain ⟨φ₀, _, k, hφ, e⟩ := hφ
  obtain ⟨ψ₀, k', k'', hψ, e'⟩ := hψ
  have := k''.mono_hom
  have h₀ : φ₀ ≫ ψ₀ = 0 := hφ.comp_eq_zero hij hil hio ?_ hψ
  · refine (cancel_mono (ClassComplex.hom _ k''.isMap)).1 ((CommSq.horiz_comp ⟨e⟩ ⟨e'⟩).w.trans ?_)
    rw [h₀, comp_zero, zero_comp]
  rintro _ ⟨x, hx, rfl⟩ y hy _ ⟨p, hp, rfl⟩ z hz _ ⟨v, hv, rfl⟩ τ
  rw [← image_markedPoint_torsionGenerators (M := M) m hjl X] at hy
  rw [← image_markedPoint_torsionGenerators (M := M) m hlo X] at hz
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨z, hz, rfl⟩ := hz
  exact ⟨fun ψ => (h x hx y hy p hp z hz v hv (nonempty_triangleClass_of_marked X τ).some).elim
    (nonempty_triangleClass_of_marked X ψ).some⟩

end Surface

variable {E : PointedDiagram} {W : C(E.Surface, Circle)} {m : Fin E.k} {S S' S'' : TupleSystem E}
  {a b b' b'' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hb' : IsDiagramFamily E b'} {hb'' : IsDiagramFamily E b''} {hx : CurveFamily.Crosses a b}
  {hx' : CurveFamily.Crosses a b'} {hx'' : CurveFamily.Crosses a b''} {Z : MarkedSurface E.Surface}

/-- **An exchange of the upper circles** is zero when there are no triangles. -/
theorem circleTurnHom_eq_zero (hc : AreFamilies E ![a, b, b'])
    (h₀ : ∀ x ∈ hc.gens S 0 1, ∀ y ∈ torsionGenerators hc.multi m 1 2, ∀ v ∈ hc.gens S' 0 2,
      IsEmpty (hc.multi.TriClass x y v)) (h : AreTurned W m S S' ![a, b, b'] ![0, 1, 2])
    (r : CirclePath S ha hb hx Z) (q : CirclePath S' ha hb' hx' Z) :
    circleTurnHom W m h r q = 0 := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := hc.multi)
  obtain ⟨r', hr⟩ := exists_circlePath hc Δ (i := 0) (j := 1) (by decide) S Z
  obtain ⟨q', hq⟩ := exists_circlePath hc Δ (i := 0) (j := 2) (by decide) S' Z
  have s := (h.isUpperCorner (i := 0) (j := 1) (l := 2) rfl rfl rfl).product
  have e := (h.isSurfaceUpperHom_multi hc (i := 0) (j := 1) (l := 2) (hjl := by decide)
    ((h.isSignedExchange Z).corner 0 rfl 1 rfl 2 rfl).product hr hq).eq_zero (M := hc.multi) h₀
  have e' : circleTurnHom W m h r' q = 0 :=
    (circleTurnHom_comp_circlePathIso W m h (hk := s.one) (hS := s.top) r' q' q).symm.trans
      ((eq_whisker e _).trans zero_comp)
  exact (circlePathIso_comp_circleTurnHom W m h (hk := s.one) (hS := s.fst) r r' q).symm.trans
    ((whisker_eq _ e').trans comp_zero)

/-- **Two exchanges of the upper circles** are zero when no two triangles follow each other. -/
theorem circleTurnHom_comp_eq_zero {c : Fin N → CircleFamily E} (hc : AreFamilies E c)
    (hD : hc.multi.IsAdmissible) (hij : i ≠ j) (hil : i ≠ l) (hio : i ≠ o) (hjl : j ≠ l)
    (hlo : l ≠ o) (h₀ : ∀ x ∈ hc.gens S i j, ∀ y ∈ torsionGenerators hc.multi m j l,
      ∀ p ∈ hc.gens S' i l, ∀ z ∈ torsionGenerators hc.multi m l o, ∀ v ∈ hc.gens S'' i o,
        hc.multi.TriClass x y p → IsEmpty (hc.multi.TriClass p z v))
    (h₁ : AreTurned W m S S' ![c i, c j, c l] ![0, 1, 2])
    (h₂ : AreTurned W m S' S'' ![c i, c l, c o] ![0, 1, 2])
    (r : CirclePath S (hc.isDiagramFamily i) (hc.isDiagramFamily j) (hc.crosses i j hij) Z)
    (q : CirclePath S' (hc.isDiagramFamily i) (hc.isDiagramFamily l) (hc.crosses i l hil) Z)
    (t : CirclePath S'' (hc.isDiagramFamily i) (hc.isDiagramFamily o) (hc.crosses i o hio) Z) :
    circleTurnHom W m h₁ r q ≫ circleTurnHom W m h₂ q t = 0 := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (D := hc.multi)
  obtain ⟨r', hr⟩ := exists_circlePath hc Δ hij S Z
  obtain ⟨q', hq⟩ := exists_circlePath hc Δ hil S' Z
  obtain ⟨t', ht⟩ := exists_circlePath hc Δ hio S'' Z
  have s := (h₁.isUpperCorner (i := 0) (j := 1) (l := 2) rfl rfl rfl).product
  have s' := (h₂.isUpperCorner (i := 0) (j := 1) (l := 2) rfl rfl rfl).product
  have hZ := isAdmissible_marked hD Z
  have tors {i j : Fin N} := isClassClosed_torsionGenerators (D := markedMulti hc.multi Z) m
    (a := i) (b := j)
  have k₁ := isClassClosed_markedPoint (M := hc.multi) (hij := hij) Z s.fst.closed
  have k₂ := isClassClosed_markedPoint (M := hc.multi) (hij := hil) Z s.top.closed
  have k₃ := isClassClosed_markedPoint (M := hc.multi) (hij := hio) Z s'.top.closed
  have e : circleTurnHom W m h₁ r' q' ≫ circleTurnHom W m h₂ q' t' = 0 :=
    (h₁.isSurfaceUpperHom_multi hc (hjl := hjl) (isProductSetting_hat
      (D := markedMulti hc.multi Z) s.one hZ k₁ (tors hjl) k₂) hr hq).comp_eq_zero (M := hc.multi)
        h₀ (h₂.isSurfaceUpperHom_multi hc (hjl := hlo) (isProductSetting_hat
          (D := markedMulti hc.multi Z) s.one hZ k₂ (tors hlo) k₃) hq ht)
  exact comp_eq_of_changed e
    (circlePathIso_comp_circleTurnHom W m h₁ (hk := s.one) (hS := s.fst) r r' q)
    (circleTurnHom_comp_circlePathIso W m h₁ (hk := s.one) (hS := s.top) r' q q')
    (circlePathIso_comp_circleTurnHom W m h₂ q q' t)
    (circleTurnHom_comp_circlePathIso W m h₂ (hk := s.one) (hS := s'.top) q' t' t) zero_comp
    comp_zero

end RefinedNotions.SignedNaturality
