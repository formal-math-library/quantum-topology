import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.GerbeReduction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.NilpotentResidues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Reductions
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SmoothFrames
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Basic
import Mathlib.RingTheory.DualNumber

/-!
# Covectors that vanish on a reduction

A covector of the gerbe of square roots, at a point over an algebraically closed field, may vanish
on the deformations of a reduction of the bundle to a subgroup.  The reduction has a frame on every
disc, and each loop of the subgroup glues a deformation of it.  So the residue form of the covector
vanishes on the tangent vectors of the subgroup.

## Main results

* `SatakeTheory.CoarseFunctor.exists_reduction`
* `SatakeTheory.CoarseFunctor.exists_pointForm_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open ClassicalLanglands.CurveBridge DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsSpectral (TorsorMapAlong)
open SatakeTheory.MainEquivalence SatakeTheory.Tori LanglandsTheory.BunPicard
open scoped PowerSeries LaurentSeries TensorProduct

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

namespace LanglandsStatement.SquareRootPoint

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- An invertible module over a local ring has a generator. -/
theorem exists_span_eq_top {R M : Type u} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module.Invertible R M] : ∃ e : M, Submodule.span R {e} = ⊤ := by
  obtain ⟨x, φ, h⟩ := exists_dual_apply_notMem (M := M) (IsLocalRing.closedPoint R)
  exact ⟨x, span_singleton_eq_top (σ := RingHom.id R) (AddMonoidHom.id M) (fun _ _ => rfl)
    (by simp) x φ (by simpa [IsLocalRing.closedPoint] using h)⟩

/-- Generators of a line map to generators. -/
theorem span_map_eq_top {w x : X.obj} (m : w ⟶ x) {e : L.module w}
    (he : Submodule.span (X.p.obj w) {e} = ⊤) : Submodule.span (X.p.obj x) {L.map m e} = ⊤ := by
  refine top_unique (L.span_range_map m ▸ Submodule.span_le.2 ?_)
  rintro _ ⟨y, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (he ▸ Submodule.mem_top (x := y))
  rw [L.map_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The square of a generator of a root generates the line. -/
theorem span_square_eq_top {y : SquareRootPoint L} {δ : y.root}
    (hδ : Submodule.span (X.p.obj y.point) {δ} = ⊤) :
    Submodule.span (X.p.obj y.point) {y.square δ δ} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  obtain ⟨t, rfl⟩ := y.square_surjective z
  induction t with
  | zero => simp
  | add t t' h h' => simpa using add_mem h h'
  | tmul a b =>
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := a))
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := b))
    rw [TensorProduct.lift.tmul, map_smul, LinearMap.map_smul₂]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- **Square roots over local rings** map to a given one over an algebraically closed field. -/
theorem exists_hom_of_isAlgClosed {y : SquareRootPoint L} (hy : IsField (X.p.obj y.point))
    (hy' : letI := hy.toField; IsAlgClosed (X.p.obj y.point)) {w : X.obj} [IsLocalRing (X.p.obj w)]
    (m : w ⟶ y.point) :
    ∃ (e : L.module w) (he : Submodule.span (X.p.obj w) {e} = ⊤) (μ : ofGenerator w e he ⟶ y),
      μ.point = m := by
  let _ := hy.toField
  obtain ⟨e, he⟩ := exists_span_eq_top (R := X.p.obj w) (M := L.module w)
  obtain ⟨δ, hδ⟩ := exists_span_eq_top (R := X.p.obj y.point) (M := y.root)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (span_square_eq_top hδ ▸ Submodule.mem_top (x := L.map m e))
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have hr : r ≠ 0 := by
    rintro rfl
    refine one_ne_zero (α := X.p.obj y.point)
      (smul_left_injective_of_span_eq_top (span_map_eq_top m he) ?_)
    rw [← hc]
    simp
  obtain ⟨μ, hμ, -⟩ := exists_hom_ofGenerator (he := he) y m (r • δ)
    (by rw [Submodule.span_singleton_smul_eq hr.isUnit, hδ])
    (by rw [map_smul, LinearMap.map_smul₂, smul_smul, ← hc, pow_two])
  exact ⟨e, he, μ, hμ⟩

end LanglandsStatement.SquareRootPoint

namespace SatakeTheory.CoarseFunctor

section Loop

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} [QuasiCompact X.hom]
  {R Q : CommAlgCat.{u} k} {C : DiscCover (X ⊗ testScheme R)}

open DiscCover MonObj in
/-- **The deformation of a bundle glued by a loop** `1 + ε v`, with its frame on the disc. -/
theorem DiscCover.exists_deformation_loop (r : R ⟶ Q) {u : C.punctured ⟶ testScheme Q}
    (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R))
    {Z : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
    {ρ : C.disc ⟶ Z.tot} (hρ : ρ ≫ Z.proj = C.discι) (v : tangentSpace k H Q) :
    ∃ (W : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual R)))
      (m : MapOver (X ◁ testHom (dualπ R)) Z W)
      (α : MapOver C.thick.offι ((Z.pullback C.offι).pullback C.thickFst.off) W)
      (ρ' : C.thick.disc ⟶ W.tot), (constantMap (Z.pullback C.offι)).hom ≫ α.hom =
          ((MapOver.ofPullback Z C.offι).comp m).hom ∧ ρ' ≫ W.proj = C.thick.discι ∧
        C.closed.disc ≫ ρ' = ρ ≫ m.hom ∧
          (lift (constantFrame (C.puncturedFrame_proj Z hρ)) (loop r u hu v) ≫
            SchemeTorsor.act _) ≫ α.hom = C.thick.toDisc ≫ ρ' := by
  let P := Z.pullback C.offι
  have hτ := C.puncturedFrame_proj Z hρ
  obtain ⟨T⟩ := nonempty_glued (C := C.thick) (P := P.pullback C.thickFst.off)
    (τ := lift (constantFrame hτ) (loop r u hu v) ≫ (P.pullback C.thickFst.off).act)
    (by rw [act_lift_proj, constantFrame_proj])
  obtain ⟨m, hm, hm'⟩ := T.exists_map C.closed (.ofFrame C Z hρ) (constantMap P) 1 (by
    rw [MonObj.comp_one, (P.pullback C.thickFst.off).action.act_one_point, comp_lift_assoc,
      closed_loop, (P.pullback C.thickFst.off).action.act_one_point, closed_constantFrame hτ]) hτ
  exact ⟨T.torsor, m, T.off, T.frame, hm.symm, T.frame_proj,
    (hm'.trans (T.torsor.action.act_one_point _)).symm, T.comp_off⟩

end Loop

/-- A map to an induced torsor along an isomorphism. -/
theorem comp_inducedMapOver {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] (q : G ⟶ G')
    [IsMonHom q] [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
    {Y Y₁ Y₂ : Over B} {Z : SchemeTorsor G Y} {P : SchemeTorsor G Y₁} {W : SchemeTorsor G Y₂}
    {f : Y ⟶ Y₁} {f' : Y₁ ⟶ Y} {g : Y ⟶ Y₂} {e : MapOver f Z P} {e' : MapOver f' P Z}
    (he : e.hom ≫ e'.hom = 𝟙 _) (m : MapOver g Z W) {T : Over B} (a : Z.tot ⟶ T)
    (b : T ⟶ (inducedAlong q P).tot) (hab : a ≫ b = e.hom ≫ toInducedAlong q P) :
    a ≫ (b ≫ (inducedMapOver q e').hom) ≫ (inducedMapOver q m).hom =
      m.hom ≫ toInducedAlong q W := by
  rw [Category.assoc, reassoc_of% hab, toInducedAlong_inducedMapOver_assoc, reassoc_of% he,
    toInducedAlong_inducedMapOver]

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} {H' : Type u} [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

/-- The maps of total spaces under composites of maps of bundles. -/
theorem comp_torsor_hom {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {a b c : (bunStack X G).obj}
    (f : a ⟶ b) (g : b ⟶ c) : (BunPoint.Hom.torsor (f ≫ g)).hom =
      (BunPoint.Hom.torsor g).hom ≫ (BunPoint.Hom.torsor f).hom :=
  rfl

/-- A map of bundles over a given map of parameters. -/
theorem exists_bunHom {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A : CommAlgCat.{u} k}
    {E : SchemeTorsor G (X ⊗ testScheme A)} {y : (bunStack X G).obj} (ν : bunPoint A E ⟶ y)
    (φ : A ⟶ BunPoint.algebra y) (h : BunPoint.Hom.map ν = φ) :
    ∃ n : MapOver (X ◁ testHom φ) (BunPoint.torsor y) E,
      ν = bunHom φ n ∧ (BunPoint.Hom.torsor ν).hom = n.hom := by
  obtain ⟨f, T⟩ := ν
  obtain rfl : f = φ := h
  exact ⟨T, rfl, rfl⟩

/-- A covector of the gerbe of square roots that vanishes on the deformations of a reduction. -/
theorem exists_reduction {L : StackLine (bunStack X (hopfGroup k H))}
    {y : (squareRootGerbe L).obj} (hy : IsField (BunPoint.algebra y.point))
    (hy' : letI := hy.toField; IsAlgClosed (BunPoint.algebra y.point)) {ξ : Covector y}
    {η : Covector (X := bunStack X (hopfGroup k H))
      (bunPoint (BunPoint.algebra y.point) (BunPoint.torsor y.point))}
    (hη : ∀ ⦃w : (squareRootGerbe L).obj⦄ (g : w ⟶ y)
      (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map g.point).hom),
        η.toFun g.point D = ξ.toFun g D)
    (h : VanishesOnReduction ξ π) :
    ∃ (Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
        (X ⊗ testScheme (BunPoint.algebra y.point)))
      (z : TorsorMapAlong π Z (BunPoint.torsor y.point)),
      ∀ {W : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
          (X ⊗ testScheme (dual (BunPoint.algebra y.point)))}
        (m : MapOver (X ◁ testHom (dualπ _)) Z W),
        ∃ (N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (dual (BunPoint.algebra y.point))))
          (w : TorsorMapAlong π W N)
          (n : MapOver (X ◁ testHom (dualπ _)) (BunPoint.torsor y.point) N),
          z.hom ≫ n.hom = m.hom ≫ w.hom ∧ deformationValue η n = 0 := by
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := BorelTorus.isMonHom_algHomEquivSpec π
  let q : hopfGroup k H' ⟶ hopfGroup k H := algHomEquivSpec (π : H →ₐ[k] H')
  let A := BunPoint.algebra y.point
  let F := bunHopfMap X π
  obtain ⟨(z : FiberProductPoint F (squareRootGerbeProj L)), (m : z.snd ⟶ y), hm, hz⟩ := h
  have hm' : IsIso m.point :=
    @Functor.map_isIso _ _ _ _ _ _ (squareRootGerbeProj L).toFunctor m hm
  let u : F.obj z.fst ⟶ y.point := z.iso.hom ≫ m.point
  have hu : IsIso u := IsIso.comp_isIso' inferInstance hm'
  let f : BunPoint.algebra z.fst ⟶ A := BunPoint.Hom.map u
  have hf : IsIso f := Functor.map_isIso (bunStack X (hopfGroup k H)).p u
  let P := BunPoint.torsor z.fst
  let Z := P.pullback (X ◁ testHom f)
  let e₁ : MapOver (X ◁ testHom f) Z P := .ofPullback _ _
  obtain ⟨v, hv⟩ := exists_torsorMapAlong (π := π) (Category.comp_id (X ◁ testHom f))
    (α := toInducedAlong q P) ((toInducedAlong_proj q P).trans (Category.comp_id _).symm)
    (act_toInducedAlong q P) e₁ (BunPoint.Hom.torsor u)
  let s : z.fst ⟶ bunPoint A Z := bunHom f e₁
  have hs : IsIso s := by
    have := (bunStack X (hopfGroup k H')).isStronglyCocartesian s
    have : IsIso ((bunStack X (hopfGroup k H')).p.map s) := hf
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (bunStack X (hopfGroup k H')).p
      ((bunStack X (hopfGroup k H')).p.map s) s
  refine ⟨Z, v, fun {W} m₁ => ?_⟩
  let W₀ : (bunStack X (hopfGroup k H')).obj := bunPoint (dual A) W
  let t : W₀ ⟶ bunPoint A Z := bunHom (dualπ A) m₁
  let r : bunPoint A Z ⟶ z.fst := inv s
  let ν : F.obj W₀ ⟶ y.point := F.map t ≫ F.map r ≫ u
  let r' : BunPoint.Hom (bunPoint A Z) z.fst := r
  have hν : BunPoint.Hom.map ν = dualπ A := by
    have h2 : r'.map ≫ f = 𝟙 A := congrArg BunPoint.Hom.map (IsIso.inv_hom_id s)
    exact (congrArg (dualπ A ≫ ·) h2).trans (Category.comp_id _)
  obtain ⟨n, hn, h2⟩ := exists_bunHom (E := inducedAlong q W) ν (dualπ A) hν
  refine ⟨inducedAlong q W, ⟨toInducedAlong q W, toInducedAlong_proj q W, act_toInducedAlong q W⟩,
    n, ?_, ?_⟩
  · have h0 : r ≫ s = 𝟙 (bunPoint A Z) := IsIso.inv_hom_id s
    have h1 : e₁.hom ≫ r'.torsor.hom = 𝟙 Z.tot := (comp_torsor_hom r s).symm.trans
      (congrArg (fun m : bunPoint A Z ⟶ bunPoint A Z => (BunPoint.Hom.torsor m).hom) h0)
    exact (congrArg (v.hom ≫ ·) h2.symm).trans
      (comp_inducedMapOver q h1 m₁ v.hom (BunPoint.Hom.torsor u).hom hv)
  · have hloc : IsLocalRing ((bunStack X (hopfGroup k H)).p.obj (F.obj W₀)) := by
      let _ := hy.toField
      exact (inferInstance : IsLocalRing (DualNumber (A : Type u)))
    obtain ⟨e, he, μ, hμ⟩ := SquareRootPoint.exists_hom_of_isAlgClosed (y := y) (w := F.obj W₀)
      hy hy' (bunHom (dualπ A) n)
    let Q : (squareRootGerbe L).obj := SquareRootPoint.ofGenerator (F.obj W₀) e he
    let μ' : Q ⟶ y := μ
    have hμ' : (squareRootGerbeProj L).map μ' = ν := hμ.trans hn.symm
    let m' : y ⟶ z.snd := @inv _ _ _ _ m hm
    have h3 : (μ' ≫ m') ≫ m = μ' := by
      rw [Category.assoc, @IsIso.inv_hom_id _ _ _ _ m hm, Category.comp_id]
    have hmono : Mono ((squareRootGerbeProj L).map m) :=
      @IsIso.mono_of_iso _ _ _ _ ((squareRootGerbeProj L).map m) hm'
    have h4 : F.map (t ≫ r) ≫ z.iso.hom = (squareRootGerbeProj L).map (μ' ≫ m') :=
      hmono.right_cancellation _ _ ((Category.assoc _ _ _).trans (((congrArg (· ≫ u)
        (F.map_comp t r)).trans (Category.assoc _ _ _)).trans
          (((squareRootGerbeProj L).map_comp (μ' ≫ m') m).symm.trans
            ((congrArg (squareRootGerbeProj L).map h3).trans hμ')).symm))
    let pt : FiberProductPoint F (squareRootGerbeProj L) :=
      ⟨W₀, Q, Iso.refl _, IsHomLift.map (bunStack X (hopfGroup k H)).p (𝟙 (F.obj W₀))⟩
    let g : FiberProductPoint.Hom pt z := ⟨t ≫ r, μ' ≫ m', h4.trans (Category.id_comp _).symm⟩
    have h5 : μ'.point = bunHom (dualπ A) n := hμ
    let D : tangentVectors ((bunStack X (hopfGroup k H)).p.map μ'.point).hom :=
      ⟨(dualTangent (𝟙 (dual A)) (Category.id_comp _)).1, by rw [h5]; exact Subtype.property _⟩
    have h6 : D.1 ∈ tangentVectors ((squareRootGerbe L).p.map ((μ' ≫ m') ≫ m)).hom := by
      rw [h3]
      exact D.2
    exact ((η.toFun_congr h5.symm rfl).trans ((hη μ' D).trans ((ξ.toFun_congr h3.symm rfl).trans
      (hz (w := pt) g ⟨D.1, h6⟩))))


variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FinitePresentation k H]

/-- **A covector that vanishes on the deformations of a reduction** has a residue form that vanishes
on the tangent vectors of the subgroup, in some frame on the disc. -/
theorem exists_pointForm_eq_zero {L : StackLine (bunStack X (hopfGroup k H))}
    {y : (squareRootGerbe L).obj} (hy : IsField (BunPoint.algebra y.point))
    (hy' : letI := hy.toField; IsAlgClosed (BunPoint.algebra y.point)) {ξ : Covector y}
    {η : Covector (X := bunStack X (hopfGroup k H))
      (bunPoint (BunPoint.algebra y.point) (BunPoint.torsor y.point))}
    (hη : ∀ ⦃w : (squareRootGerbe L).obj⦄ (g : w ⟶ y)
      (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map g.point).hom),
        η.toFun g.point D = ξ.toFun g D)
    {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.Smooth k H'] {π : H →ₐc[k] H'}
    (h : VanishesOnReduction ξ π) {V : X.left.Opens} (hV : IsAffineOpen V) {s : Γ(X.left, V)}
    (hs : IsCoordinate X.hom s) {x : testScheme (BunPoint.algebra y.point) ⟶ X}
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) :
    ∃ (σ : discOver k (BunPoint.algebra y.point) ⟶ (BunPoint.torsor y.point).tot)
      (hσ : σ ≫ (BunPoint.torsor y.point).proj = (pointCover hx hV hs).discι),
        ∀ (t : tangentSpace k H (BunPoint.algebra y.point : Type u)⸨X⸩)
          (v : tangentSpace k H' (BunPoint.algebra y.point : Type u)⸨X⸩),
          (∀ a, t.1 a = v.1 (π a)) → pointForm hV hs hx hσ η t = 0 := by
  obtain ⟨Z, z, hZ⟩ := exists_reduction hy hy' hη h
  obtain ⟨ρ, hρ⟩ := HeckeSlices.exists_frame hy hy' (pointCover hx hV hs).discι Z
  have hσ : (ρ ≫ z.hom) ≫ (BunPoint.torsor y.point).proj = (pointCover hx hV hs).discι := by
    rw [Category.assoc, z.hom_proj, hρ]
  refine ⟨ρ ≫ z.hom, hσ, fun t v ht => ?_⟩
  obtain ⟨W, m, α, ρ', hα, hρ', hρm, hv⟩ := DiscCover.exists_deformation_loop
    (C := pointCover hx hV hs) (laurentConst _) (pointCover_puncι_snd hV hs hx) hρ v
  obtain ⟨N, w, n, hn, h0⟩ := hZ m
  exact (DiscCover.deformationValue_eq_residueForm_of_loop (C := pointCover hx hV hs)
    (laurentConst _) (pointCover_puncι_snd hV hs hx) η z w m n hn hρ hσ rfl α hα hρ' hρm hv
    ht).symm.trans h0

end SatakeTheory.CoarseFunctor

end
