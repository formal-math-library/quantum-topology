import Canon.Lemmas.LanglandsStatement.Whittaker.CoproductPushout
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.FrameAlgebra
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.GerbeChart

/-!
# The local form of the chart of the gerbe

Let `p` be the chart of framed bundles at a twist in the gerbe of square roots of a line on the
stack of bundles, and `b` a point of the gerbe whose bundle has a frame at this twist and no first
cohomology one twist below, with a generator of its root. Maps of `p` and `b` to one point are given
by an invertible matrix, a unit and coordinates: the ratios of the frames and of the generators, and
the coordinates of the chart. So the coproduct of `p` and `b` is explicit.

## Main definitions

* `SatakeTheory.CoarseFunctor.Presentation.IsFrameChange`: the ratios of the frames and generators.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.IsGerbeChart.exists_coproduct`: the coproduct, over the
  vectors that pair to a unit with functions on the invertible matrices and units over `b`.
* `SatakeTheory.CoarseFunctor.Presentation.IsGerbeChart.exists_isPushout`: the base change to `b` of
  the coproduct with any point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsSpectral (FrameScheme)

namespace SatakeTheory.CoarseFunctor.Presentation

section Families

open ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R R₂ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R₂] [Algebra k R₂] {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ}
  {a : ℕ} (Q : FrameScheme C c m a) {T : TwoChartTorsor H C R}

/-- The changes of a frame by an invertible matrix over an algebra have one point of the scheme of
framed families. -/
theorem exists_point_of_frame (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c (m - 1))) {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hv : T.IsFrame c m v) (ι : R →ₐ[k] R₂) (U : (Matrix (Fin a) (Fin a) R₂)ˣ) :
    ∃ x : Q.A →ₐ[k] R₂, Ideal.span (Set.range (x ∘ partFunctions Q)) = ⊤ ∧
      ∀ {S : Type u} [CommRing S] [Algebra k S] (φ : R₂ →ₐ[k] S) {χ : R →ₐ[k] S},
        φ.comp ι = χ → ∀ {T' : TwoChartTorsor H C S} (g : Hom χ T T'),
          Q.IsPoint (φ.comp x) T'
            (T'.twistFrame c ((U : Matrix (Fin a) (Fin a) R₂).map φ) (g.mapPair ∘ v)) := by
  obtain ⟨T₂, ⟨h₂⟩⟩ := T.exists_hom ι
  have hT₂ := h₂.surjective_cech hc hT
  have hv₂ := FrameScheme.isFrame_twistFrame
    (h₂.isFrame hc (surjective_cech_mono hT (by omega)) hv) U
  obtain ⟨x, hx, -⟩ := Q.existsUnique_point hT₂ hv₂
  refine ⟨x, ?_, fun {S} _ _ φ χ hχ T' g ↦ ?_⟩
  · rw [range_comp_partFunctions]
    exact Q.span_eq_top hT₂ hv₂ hx
  · obtain ⟨κ, hκ⟩ := h₂.exists_agrees_factor hχ g
    have h := Q.map κ hx
    rwa [κ.mapPair_twistFrame,
      show κ.mapPair ∘ h₂.mapPair ∘ v = g.mapPair ∘ v from funext fun i ↦
        (Hom.mapPair_comp h₂ κ (v i)).symm.trans (hκ.mapPair_eq (v i))] at h

/-- The matrix between two frames is unique, also after a map of algebras. -/
theorem map_eq_map_of_isFrame {S : Type u} [CommRing S] [Algebra k S] {T' : TwoChartTorsor H C S}
    {v : Fin a → T'.P₀.rows c × T'.P₁.rows c} (hv : T'.IsFrame c m v)
    {U : (Matrix (Fin a) (Fin a) R)ˣ} {φ φ' : R →ₐ[k] S}
    (h : T'.twistFrame c ((U : Matrix (Fin a) (Fin a) R).map φ) v =
      T'.twistFrame c ((U : Matrix (Fin a) (Fin a) R).map φ') v) :
    (U : Matrix (Fin a) (Fin a) R).map φ = (U : Matrix (Fin a) (Fin a) R).map φ' :=
  congrArg Units.val ((hv.existsUnique_changeFrame (hv.changeFrame
    (Units.map φ'.mapMatrix.toMonoidHom U))).unique
      (y₁ := Units.map φ.mapMatrix.toMonoidHom U) (congr_fun h) fun _ ↦ rfl)

end Families

/-- Generators of a line differ by a unit. -/
theorem exists_units_smul_eq {S N : Type u} [CommRing S] [AddCommGroup N] [Module S N]
    [Module.Invertible S N] {e e' : N} (he : Submodule.span S {e} = ⊤)
    (he' : Submodule.span S {e'} = ⊤) : ∃ t : Sˣ, (t : S) • e = e' := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top (x := e'))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (he' ▸ Submodule.mem_top (x := e))
  have h : r * s = 1 := smul_left_injective_of_span_eq_top he' (by
    rw [mul_smul, hs, hr, one_smul])
  exact ⟨⟨r, s, h, mul_comm r s ▸ h⟩, hr⟩

/-- A map of algebras out of that of a point of the gerbe is one of a map of points. -/
theorem exists_lift_algEquiv {k : Type u} [CommRing k] {X : DerivedGeometry.ClassicalPrestack k}
    {L : StackLine X} (b : SquareRootPoint L) {R : Type u} [CommRing R] [Algebra k R]
    (χ : X.p.obj b.point →ₐ[k] R) : ∃ (d : SquareRootPoint L) (j : b ⟶ d)
      (e : R ≃ₐ[k] X.p.obj d.point), e.toAlgHom.comp χ = (X.p.map j.point).hom := by
  obtain ⟨d, j, ε, hj⟩ := SquareRootPoint.exists_lift_iso b (S := .of k R) (CommAlgCat.ofHom χ)
  exact ⟨d, j, CommAlgCat.algEquivOfIso ε, (congrArg CommAlgCat.Hom.hom hj).symm⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {Q : FrameScheme C.toTwoChartCurve c m a} {p : SquareRootPoint L} {P : Restriction C p.point}
  {v : Fin a → P.family.P₀.rows c × P.family.P₁.rows c} {y : Fin (Nat.card Q.ι) → p.point.algebra}
  {δ : p.root} {b : SquareRootPoint L} {B : Restriction C b.point}
  {v₀ : Fin a → B.family.P₀.rows c × B.family.P₁.rows c} {δ₀ : b.root} {d : SquareRootPoint L}
  {D : Restriction C d.point} {i : p ⟶ d} {j : b ⟶ d}

variable (P v δ B v₀ δ₀ D i j) in
/-- The frame and the generator of the root that `i` carries over are the matrix `U` times the frame
and the element `r` times the generator that `j` carries over. -/
structure IsFrameChange (U : Matrix (Fin a) (Fin a) d.point.algebra)
    (r : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj d.point) : Prop where
  /-- The frames. -/
  mapPair_comp : (P.hom D i.point).mapPair ∘ v =
    D.family.twistFrame c U ((B.hom D j.point).mapPair ∘ v₀)
  /-- The generators of the roots. -/
  root_eq : i.root δ = r • j.root δ₀

/-- Changes of frames after a map. -/
theorem IsFrameChange.comp {U : Matrix (Fin a) (Fin a) d.point.algebra}
    {r : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj d.point}
    (h : IsFrameChange P v δ B v₀ δ₀ D i j U r) {z : SquareRootPoint L} (Z : Restriction C z.point)
    (s : d ⟶ z) : IsFrameChange P v δ B v₀ δ₀ Z (i ≫ s) (j ≫ s) (U.map s.point.map.hom)
      (((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.map s.point).hom r) where
  mapPair_comp := by
    refine (P.mapPair_hom_comp D Z i.point s.point v).trans
      ((congrArg ((D.hom Z s.point).mapPair ∘ ·) h.mapPair_comp).trans ?_)
    exact ((D.hom Z s.point).mapPair_twistFrame U _).trans (congrArg (Z.family.twistFrame c
      (U.map s.point.map.hom)) (B.mapPair_hom_comp D Z j.point s.point v₀).symm)
  root_eq := (congrArg s.root h.root_eq).trans (s.root_smul r _)

/-- The changes of frames are the maps out of the algebra of invertible matrices and units. -/
theorem IsGerbeChart.exists_isFrameChange (hc : FDComod.IsComatrix (k := k) c)
    (h : IsGerbeChart Q P v y δ) (hB : Function.Surjective (B.family.cech c (m - 1)))
    (hv₀ : B.family.IsFrame c m v₀)
    (hδ₀ : Submodule.span ((bunStack X _).p.obj b.point) {δ₀} = ⊤)
    (D : Restriction C d.point) (i : p ⟶ d) (j : b ⟶ d) :
    ∃ φ : FrameAlgebra b.point.algebra a →ₐ[k] d.point.algebra,
      φ.comp (IsScalarTower.toAlgHom k b.point.algebra _) = j.point.map.hom ∧
      IsFrameChange P v δ B v₀ δ₀ D i j
        ((FrameAlgebra.matrix b.point.algebra a : Matrix (Fin a) (Fin a) _).map φ)
        (φ (FrameAlgebra.unit b.point.algebra a)) := by
  have hv₂ := (B.hom D j.point).isFrame hc (TwoChartTorsor.surjective_cech_mono hB (by omega)) hv₀
  have hv₁ := (P.hom D i.point).isFrame hc
    (TwoChartTorsor.surjective_cech_mono h.surjective_cech (by omega)) h.isFrame
  have hU := hv₂.existsUnique_changeFrame hv₁
  obtain ⟨U, hU, -⟩ := hU
  have ht := exists_units_smul_eq (span_root_eq_top j hδ₀) (span_root_eq_top i h.span_eq_top)
  obtain ⟨t, ht⟩ := ht
  have hφ := FrameAlgebra.existsUnique_algHom (B := d.point.algebra) j.point.map.hom U t
  obtain ⟨φ, ⟨hφι, hφU, hφt⟩, -⟩ := hφ
  refine ⟨φ, hφι, ?_, ?_⟩
  · exact (funext hU).symm.trans (congrArg (fun V ↦ D.family.twistFrame c V _) hφU).symm
  · exact ht.symm.trans (congrArg (fun r : (bunStack X _).p.obj d.point ↦ r • j.root δ₀) hφt).symm

/-- The map of algebras for a change of frames is unique. -/
theorem IsFrameChange.algHom_ext (hc : FDComod.IsComatrix (k := k) c)
    (hB : Function.Surjective (B.family.cech c (m - 1))) (hv₀ : B.family.IsFrame c m v₀)
    (hδ₀ : Submodule.span ((bunStack X _).p.obj b.point) {δ₀} = ⊤)
    {φ φ' : FrameAlgebra b.point.algebra a →ₐ[k] d.point.algebra}
    (h : IsFrameChange P v δ B v₀ δ₀ D i j
      ((FrameAlgebra.matrix b.point.algebra a : Matrix (Fin a) (Fin a) _).map φ)
      (φ (FrameAlgebra.unit b.point.algebra a)))
    (h' : IsFrameChange P v δ B v₀ δ₀ D i j
      ((FrameAlgebra.matrix b.point.algebra a : Matrix (Fin a) (Fin a) _).map φ')
      (φ' (FrameAlgebra.unit b.point.algebra a)))
    (hφ : φ.comp (IsScalarTower.toAlgHom k b.point.algebra _) =
      φ'.comp (IsScalarTower.toAlgHom k b.point.algebra _)) : φ = φ' :=
  FrameAlgebra.algHom_ext hφ
    (map_eq_map_of_isFrame ((B.hom D j.point).isFrame hc
      (TwoChartTorsor.surjective_cech_mono hB (by omega)) hv₀)
      (h.mapPair_comp.symm.trans h'.mapPair_comp))
    (smul_left_injective_of_span_eq_top (span_root_eq_top j hδ₀) (h.root_eq.symm.trans h'.root_eq))

variable {N : ℕ} {f : Fin N → FrameAlgebra b.point.algebra a}
  {φ : FrameAlgebra b.point.algebra a →ₐ[k] d.point.algebra}
  {e : PairingAlgebra f ≃ₐ[k] d.point.algebra} {y₁ : Fin N → p.point.algebra}

/-- The maps out of the local form of the chart are determined by their composites. -/
theorem IsFrameChange.hom_ext (hc : FDComod.IsComatrix (k := k) c)
    (hB : Function.Surjective (B.family.cech c (m - 1))) (hv₀ : B.family.IsFrame c m v₀)
    (hδ₀ : Submodule.span ((bunStack X _).p.obj b.point) {δ₀} = ⊤)
    (h : IsFrameChange P v δ B v₀ δ₀ D i j
      ((FrameAlgebra.matrix b.point.algebra a : Matrix (Fin a) (Fin a) _).map φ)
      (φ (FrameAlgebra.unit b.point.algebra a)))
    (hj : φ.comp (IsScalarTower.toAlgHom k b.point.algebra _) = j.point.map.hom)
    (he : e.toAlgHom.comp (IsScalarTower.toAlgHom k _ _) = φ)
    (hy : ∀ l, i.point.map.hom (y₁ l) = e (PairingAlgebra.coord _ l))
    {z : SquareRootPoint L} {s s' : d ⟶ z} (hi : i ≫ s = i ≫ s') (hj' : j ≫ s = j ≫ s') :
    s = s' := by
  obtain ⟨Z⟩ : Nonempty (Restriction C z.point) := ⟨restriction C z.point⟩
  have h₁ := h.comp Z s
  have h₂ := h.comp Z s'
  rw [← hi, ← hj'] at h₂
  have hφ : s.point.map.hom.comp φ = s'.point.map.hom.comp φ := by
    refine IsFrameChange.algHom_ext hc hB hv₀ hδ₀ h₁ h₂ (AlgHom.ext fun x ↦ ?_)
    exact ((congrArg s.point.map.hom (DFunLike.congr_fun hj x)).trans
      (congrArg (fun g : b ⟶ z ↦ g.point.map.hom x) hj')).trans
        (congrArg s'.point.map.hom (DFunLike.congr_fun hj x)).symm
  have hψ : s.point.map.hom.comp e.toAlgHom = s'.point.map.hom.comp e.toAlgHom := by
    refine PairingAlgebra.algHom_ext ?_ fun l ↦ ?_
    · subst he
      exact hφ
    · exact ((congrArg s.point.map.hom (hy l)).symm.trans
        (congrArg (fun g : p ⟶ z ↦ g.point.map.hom (y₁ l)) hi)).trans
          (congrArg s'.point.map.hom (hy l))
  refine (squareRootGerbe L).hom_ext_of_factor j (CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_)) hj'
  exact (congrArg s.point.map.hom (e.apply_symm_apply x)).symm.trans
    ((DFunLike.congr_fun hψ (e.symm x)).trans (congrArg s'.point.map.hom (e.apply_symm_apply x)))

omit f e in
/-- Maps out of the chart and out of a point with a frame and a generator of the root come from a
map out of the local form. -/
theorem IsGerbeChart.exists_comp_eq (hc : FDComod.IsComatrix (k := k) c)
    (h : IsGerbeChart Q P v y δ) (hB : Function.Surjective (B.family.cech c (m - 1)))
    (hv₀ : B.family.IsFrame c m v₀)
    (hδ₀ : Submodule.span ((bunStack X _).p.obj b.point) {δ₀} = ⊤)
    {x : Q.A →ₐ[k] FrameAlgebra b.point.algebra a}
    (hx : ∀ {S : Type u} [CommRing S] [Algebra k S] (φ : FrameAlgebra b.point.algebra a →ₐ[k] S)
      {χ : b.point.algebra →ₐ[k] S}, φ.comp (IsScalarTower.toAlgHom k _ _) = χ →
        ∀ {T : TwoChartTorsor H C.toTwoChartCurve S} (g : TwoChartTorsor.Hom χ B.family T),
          Q.IsPoint (φ.comp x) T (T.twistFrame c ((FrameAlgebra.matrix b.point.algebra a :
            Matrix (Fin a) (Fin a) _).map φ) (g.mapPair ∘ v₀)))
    {e : PairingAlgebra (x ∘ partFunctions Q) ≃ₐ[k] d.point.algebra}
    (hi : IsFrameChange P v δ B v₀ δ₀ D i j
      ((FrameAlgebra.matrix b.point.algebra a : Matrix (Fin a) (Fin a) _).map φ)
      (φ (FrameAlgebra.unit b.point.algebra a)))
    (hj : φ.comp (IsScalarTower.toAlgHom k b.point.algebra _) = j.point.map.hom)
    (he : e.toAlgHom.comp (IsScalarTower.toAlgHom k _ _) = φ)
    (hy : ∀ l, i.point.map.hom (y l) = e (PairingAlgebra.coord _ l))
    {z : SquareRootPoint L} (f₁ : p ⟶ z) (f₂ : b ⟶ z) : ∃ s : d ⟶ z, i ≫ s = f₁ ∧ j ≫ s = f₂ := by
  obtain ⟨Z⟩ : Nonempty (Restriction C z.point) := ⟨restriction C z.point⟩
  have h₁ := h.exists_isFrameChange hc hB hv₀ hδ₀ Z f₁ f₂
  obtain ⟨φ₁, hφ₁, h₁⟩ := h₁
  have hp₁ : Q.IsPoint (φ₁.comp x) Z.family ((P.hom Z f₁.point).mapPair ∘ v) :=
    h₁.mapPair_comp ▸ hx φ₁ hφ₁ (B.hom Z f₂.point)
  have hψ := PairingAlgebra.existsUnique_algHom (f := x ∘ partFunctions Q) φ₁
    (fun l ↦ f₁.point.map.hom (y l)) (h.isUnit_map hc Z f₁ hp₁)
  obtain ⟨ψ, ⟨hψ₁, hψ₂⟩, -⟩ := hψ
  have hs := (squareRootGerbe L).exists_factor j f₂ (CommAlgCat.ofHom (ψ.comp e.symm.toAlgHom)) (by
    refine CommAlgCat.hom_ext (AlgHom.ext fun r ↦ ?_)
    have h₁ : e.symm (j.point.map.hom r) = algebraMap _ (PairingAlgebra (x ∘ partFunctions Q))
        (algebraMap b.point.algebra (FrameAlgebra b.point.algebra a) r) := by
      subst he
      exact (congrArg e.symm (DFunLike.congr_fun hj r)).symm.trans (e.symm_apply_apply _)
    exact (DFunLike.congr_fun hφ₁ r).symm.trans
      ((DFunLike.congr_fun hψ₁ _).symm.trans (congrArg ψ h₁).symm))
  obtain ⟨(s : d ⟶ z), hs, hjs⟩ := hs
  replace hjs : j ≫ s = f₂ := hjs
  have hse : ∀ x, s.point.map.hom (e x) = ψ x := fun x ↦
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hs) (e x)).trans
      (congrArg ψ (e.symm_apply_apply x))
  have hsφ : s.point.map.hom.comp φ = φ₁ := by
    subst he
    exact AlgHom.ext fun x ↦ (hse _).trans (DFunLike.congr_fun hψ₁ x)
  have h₂ := hi.comp Z s
  rw [hjs] at h₂
  have e₁ : ((FrameAlgebra.matrix b.point.algebra a : Matrix (Fin a) (Fin a) _).map φ).map
      s.point.map.hom = (FrameAlgebra.matrix b.point.algebra a : Matrix (Fin a) (Fin a) _).map φ₁ :=
    hsφ ▸ rfl
  refine ⟨s, h.hom_ext hc Z ?_ (fun l ↦ ?_) ?_, hjs⟩
  · exact (h₂.mapPair_comp.trans (congrArg (fun V ↦ Z.family.twistFrame c V _) e₁)).trans
      h₁.mapPair_comp.symm
  · exact (congrArg s.point.map.hom (hy l)).trans ((hse _).trans (hψ₂ l))
  · exact (h₂.root_eq.trans (congrArg (fun r : (bunStack X _).p.obj z.point ↦ r • f₂.root δ₀)
      (DFunLike.congr_fun hsφ _))).trans h₁.root_eq.symm

/-- **The local form of the chart of the gerbe**: over a point with a frame and a generator of the
root its coproducts are given by the invertible matrices, the units and the vectors that pair with
functions without common zeros to a unit. -/
theorem IsGerbeChart.exists_coproduct (hc : FDComod.IsComatrix (k := k) c)
    (h : IsGerbeChart Q P v y δ) (hB : Function.Surjective (B.family.cech c (m - 1)))
    (hv₀ : B.family.IsFrame c m v₀)
    (hδ₀ : Submodule.span ((bunStack X _).p.obj b.point) {δ₀} = ⊤) :
    ∃ f : Fin (Nat.card Q.ι) → FrameAlgebra b.point.algebra a, Ideal.span (Set.range f) = ⊤ ∧
      ∃ (d : SquareRootPoint L) (D : Restriction C d.point) (i : p ⟶ d) (j : b ⟶ d)
        (e : PairingAlgebra f ≃ₐ[k] d.point.algebra)
        (φ : FrameAlgebra b.point.algebra a →ₐ[k] d.point.algebra),
        (∀ {z : SquareRootPoint L} (f₁ : p ⟶ z) (f₂ : b ⟶ z),
          ∃! s : d ⟶ z, i ≫ s = f₁ ∧ j ≫ s = f₂) ∧
        e.toAlgHom.comp (IsScalarTower.toAlgHom k _ _) = φ ∧
        φ.comp (IsScalarTower.toAlgHom k b.point.algebra _) = j.point.map.hom ∧
        (∀ {x : Q.A →ₐ[k] p.point.algebra}, Q.IsPoint x P.family v →
          ∀ l, i.point.map.hom (x (partFunctions Q l)) = φ (f l)) ∧
        (∀ l, i.point.map.hom (y l) = e (PairingAlgebra.coord _ l)) ∧
        IsFrameChange P v δ B v₀ δ₀ D i j
          ((FrameAlgebra.matrix b.point.algebra a : Matrix (Fin a) (Fin a) _).map φ)
          (φ (FrameAlgebra.unit b.point.algebra a)) := by
  have hx := exists_point_of_frame Q hc hB hv₀
    (IsScalarTower.toAlgHom k b.point.algebra (FrameAlgebra b.point.algebra a))
    (FrameAlgebra.matrix b.point.algebra a)
  obtain ⟨x, hspan, hx⟩ := hx
  refine ⟨x ∘ partFunctions Q, hspan, ?_⟩
  have hlift := exists_lift_algEquiv b (IsScalarTower.toAlgHom k b.point.algebra
    (PairingAlgebra (x ∘ partFunctions Q)))
  obtain ⟨d, j, (e : _ ≃ₐ[k] d.point.algebra), hj⟩ := hlift
  obtain ⟨D⟩ : Nonempty (Restriction C d.point) := ⟨restriction C d.point⟩
  let φ : FrameAlgebra b.point.algebra a →ₐ[k] d.point.algebra :=
    e.toAlgHom.comp (IsScalarTower.toAlgHom k _ _)
  have hφ : φ.comp (IsScalarTower.toAlgHom k b.point.algebra _) = j.point.map.hom :=
    (AlgHom.ext fun r ↦ congrArg e (IsScalarTower.algebraMap_apply b.point.algebra
      (FrameAlgebra b.point.algebra a) _ r).symm).trans hj
  have hvU := FrameScheme.isFrame_twistFrame ((B.hom D j.point).isFrame hc
    (TwoChartTorsor.surjective_cech_mono hB (by omega)) hv₀)
    (Units.map φ.toRingHom.mapMatrix.toMonoidHom (FrameAlgebra.matrix b.point.algebra a))
  have hu := (PairingAlgebra.isUnit_sum (x ∘ partFunctions Q)).map e
  rw [map_sum] at hu
  simp only [map_mul] at hu
  have hr : IsUnit (M := (bunStack X _).p.obj d.point) (φ (FrameAlgebra.unit b.point.algebra a)) :=
    (FrameAlgebra.unit b.point.algebra a).isUnit.map φ
  have hi := h.existsUnique_hom D ((B.hom D j.point).surjective_cech hc hB) hvU
    (hx φ hφ (B.hom D j.point)) _ hu
    ((Submodule.span_singleton_smul_eq hr _).trans (span_root_eq_top j hδ₀))
  obtain ⟨i, ⟨hi₁, hi₂, hi₃⟩, -⟩ := hi
  have hi : IsFrameChange P v δ B v₀ δ₀ D i j
      ((FrameAlgebra.matrix b.point.algebra a : Matrix (Fin a) (Fin a) _).map φ)
      (φ (FrameAlgebra.unit b.point.algebra a)) := ⟨hi₁, hi₃⟩
  refine ⟨d, D, i, j, e, φ, fun {z} f₁ f₂ ↦ ?_, rfl, hφ, fun {x'} hx' l ↦ ?_, hi₂, hi⟩
  swap
  · have h₁ := (Q.existsUnique_point ((B.hom D j.point).surjective_cech hc hB) hvU).unique
      (hi₁ ▸ Q.map (P.hom D i.point) hx') (hx φ hφ (B.hom D j.point))
    exact DFunLike.congr_fun h₁ (partFunctions Q l)
  have hs := h.exists_comp_eq hc hB hv₀ hδ₀ hx hi hφ rfl hi₂ f₁ f₂
  obtain ⟨s, hs⟩ := hs
  exact ⟨s, hs, fun s' h' ↦ hi.hom_ext hc hB hv₀ hδ₀ hφ rfl hi₂ (h'.1.trans hs.1.symm)
    (h'.2.trans hs.2.symm)⟩

/-- The base change of a coproduct of the chart to a point with a frame and a generator of the
root. -/
theorem IsGerbeChart.exists_isPushout (hc : FDComod.IsComatrix (k := k) c)
    (h : IsGerbeChart Q P v y δ) {b₁ d₁ : SquareRootPoint L} {i₁ : p ⟶ d₁} {j₁ : b₁ ⟶ d₁}
    (hd₁ : ∀ {z : SquareRootPoint L} (f₁ : p ⟶ z) (f₂ : b₁ ⟶ z),
      ∃! s : d₁ ⟶ z, i₁ ≫ s = f₁ ∧ j₁ ≫ s = f₂) (t : b₁ ⟶ b)
    (hB : Function.Surjective (B.family.cech c (m - 1))) (hv₀ : B.family.IsFrame c m v₀)
    (hδ₀ : Submodule.span ((bunStack X _).p.obj b.point) {δ₀} = ⊤) :
    ∃ f : Fin (Nat.card Q.ι) → FrameAlgebra b.point.algebra a, Ideal.span (Set.range f) = ⊤ ∧
      ∃ (d : SquareRootPoint L) (D : Restriction C d.point) (s : d₁ ⟶ d) (j : b ⟶ d)
        (e : PairingAlgebra f ≃ₐ[k] d.point.algebra)
        (φ : FrameAlgebra b.point.algebra a →ₐ[k] d.point.algebra), j₁ ≫ s = t ≫ j ∧
        IsPushout t.point.map j₁.point.map j.point.map s.point.map ∧
        e.toAlgHom.comp (IsScalarTower.toAlgHom k _ _) = φ ∧
        φ.comp (IsScalarTower.toAlgHom k b.point.algebra _) = j.point.map.hom ∧
        (∀ {x : Q.A →ₐ[k] p.point.algebra}, Q.IsPoint x P.family v →
          ∀ l, (i₁ ≫ s).point.map.hom (x (partFunctions Q l)) = φ (f l)) ∧
        (∀ l, (i₁ ≫ s).point.map.hom (y l) = e (PairingAlgebra.coord _ l)) ∧
        IsFrameChange P v δ B v₀ δ₀ D (i₁ ≫ s) j
          ((FrameAlgebra.matrix b.point.algebra a : Matrix (Fin a) (Fin a) _).map φ)
          (φ (FrameAlgebra.unit b.point.algebra a)) := by
  have hf := h.exists_coproduct hc hB hv₀ hδ₀
  obtain ⟨f, hf, d, D, i, j, e, φ, hd, he, hj, hx, hy, hi⟩ := hf
  obtain ⟨s, ⟨rfl, hs⟩, -⟩ := hd₁ i (t ≫ j)
  exact ⟨f, hf, d, D, s, j, e, φ, hs,
    (squareRootGerbe L).isPushout_map_of_coproduct hd₁ hd t s rfl hs, he, hj, hx, hy, hi⟩

end SatakeTheory.CoarseFunctor.Presentation

end
