import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.GluedReductions

/-!
# Reductions of reglued torsors and their deformations

Let two torsors on a scheme agree off a disc.  A reduction of one of them to a subgroup gives a
reduction of the other one, if their frames on the punctured disc differ by a point of the subgroup,
up to points of the group on the disc.  A deformation of the second torsor with its reduction gives
one of the first torsor with its reduction.

## Main results

* `SatakeTheory.CoarseFunctor.DiscCover.Glued.exists_moved`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsSpectral (TorsorMapAlong)
open scoped MonObj

namespace SatakeTheory.CoarseFunctor.DiscCover

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {Y Y' : Over (Spec (CommRingCat.of k))}
  [Algebra.FinitePresentation k H] {C : DiscCover Y} {O : SchemeTorsor (hopfGroup k H) C.off}
  {τ τ' : C.punctured ⟶ O.tot}

omit [Algebra.FinitePresentation k H] in
/-- A reduction of a glued torsor, on the open. -/
theorem Glued.exists_restriction (N : C.Glued O τ) (hτ : τ ≫ O.proj = C.toOff)
    {Z : SchemeTorsor (hopfGroup k H') Y} (z : TorsorMapAlong π Z N.torsor)
    {ρ : C.disc ⟶ Z.tot} (hρ : ρ ≫ Z.proj = C.discι) {a : C.disc ⟶ hopfGroup k H}
    (ha : ρ ≫ z.hom = lift N.frame a ≫ N.torsor.act) :
    ∃ m : TorsorMapAlong π (Z.pullback C.offι) O,
      m.hom ≫ N.off.hom = Z.pullbackFst C.offι ≫ z.hom ∧
        C.puncturedFrame Z hρ ≫ m.hom = lift τ (C.toDisc ≫ a) ≫ O.act := by
  obtain ⟨m, hm⟩ := exists_torsorMapAlong_comp z (MapOver.ofPullback Z C.offι) N.off
  refine ⟨m, hm, N.off.isPullback.hom_ext ?_ ?_⟩
  · have h1 : C.puncturedFrame Z hρ ≫ Z.pullbackFst C.offι = C.toDisc ≫ ρ :=
      IsPullback.lift_fst _ _ _ _
    rw [act_lift_mapOver, N.comp_off, Category.assoc, hm]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z.hom) h1)).trans ?_
    rw [Category.assoc, ha, comp_lift_assoc]
  · rw [Category.assoc, m.hom_proj, act_lift_proj, hτ]
    exact C.puncturedFrame_proj Z hρ

/-- **A reduction of a torsor gives one of a reglued torsor.** -/
theorem Glued.exists_reduction [CompactSpace Y.left] [Algebra.FinitePresentation k H']
    (E : C.Glued O τ') {Z : SchemeTorsor (hopfGroup k H') Y} {ρ : C.disc ⟶ Z.tot}
    (hρ : ρ ≫ Z.proj = C.discι) (m : TorsorMapAlong π (Z.pullback C.offι) O)
    {r : C.punctured ⟶ hopfGroup k H'} {c : C.disc ⟶ hopfGroup k H}
    (h : lift (C.puncturedFrame Z hρ ≫ m.hom) (r ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ O.act =
      lift τ' (C.toDisc ≫ c) ≫ O.act) :
    ∃ (Z' : C.Glued (Z.pullback C.offι)
        (lift (C.puncturedFrame Z hρ) r ≫ (Z.pullback C.offι).act))
      (z' : TorsorMapAlong π Z'.torsor E.torsor), Z'.off.hom ≫ z'.hom = m.hom ≫ E.off.hom ∧
        Z'.frame ≫ z'.hom = lift E.frame c ≫ E.torsor.act := by
  have hr : (lift (C.puncturedFrame Z hρ) r ≫ (Z.pullback C.offι).act) ≫
      (Z.pullback C.offι).proj = C.toOff := by
    rw [act_lift_proj, puncturedFrame_proj]
  obtain ⟨Z'⟩ := nonempty_glued (C := C) hr
  obtain ⟨z', h1, h2⟩ := Z'.exists_torsorMapAlong hr E m c ((act_lift_along m _ _).trans h)
  exact ⟨Z', z', h1, h2⟩

/-- **Deformations of a reduction of a reglued torsor** give deformations of that of the torsor. -/
theorem Glued.exists_deformation [CompactSpace Y'.left] [Algebra.FinitePresentation k H']
    {C' : DiscCover Y'} {f : Y ⟶ Y'} (φ : Hom f C C') {O' : SchemeTorsor (hopfGroup k H) C'.off}
    {σ σ' : C'.punctured ⟶ O'.tot} (o : MapOver φ.off O O') {N : C.Glued O τ} {E : C.Glued O τ'}
    {N' : C'.Glued O' σ} {E' : C'.Glued O' σ'} (hσ' : σ' ≫ O'.proj = C'.toOff)
    (n : MapOver f N.torsor N'.torsor) (hn : N.off.hom ≫ n.hom = o.hom ≫ N'.off.hom)
    (e : MapOver f E.torsor E'.torsor) (he : E.off.hom ≫ e.hom = o.hom ≫ E'.off.hom)
    {Z : SchemeTorsor (hopfGroup k H') Y} (z : TorsorMapAlong π Z N.torsor) {ρ : C.disc ⟶ Z.tot}
    (hρ : ρ ≫ Z.proj = C.discι) {m : TorsorMapAlong π (Z.pullback C.offι) O}
    (hm : m.hom ≫ N.off.hom = Z.pullbackFst C.offι ≫ z.hom) {r : C.punctured ⟶ hopfGroup k H'}
    (Z' : C.Glued (Z.pullback C.offι) (lift (C.puncturedFrame Z hρ) r ≫ (Z.pullback C.offι).act))
    (z' : TorsorMapAlong π Z'.torsor E.torsor) (hz' : Z'.off.hom ≫ z'.hom = m.hom ≫ E.off.hom)
    {W' : SchemeTorsor (hopfGroup k H') Y'} (w' : TorsorMapAlong π W' E'.torsor)
    (v' : MapOver f Z'.torsor W') (hv' : z'.hom ≫ e.hom = v'.hom ≫ w'.hom)
    {ρ' : C'.disc ⟶ W'.tot} (hρ' : ρ' ≫ W'.proj = C'.discι)
    (hZ' : Z'.frame ≫ v'.hom = φ.disc ≫ ρ') {c a : C'.disc ⟶ hopfGroup k H}
    (hc : ρ' ≫ w'.hom = lift E'.frame c ≫ E'.torsor.act) {r' : C'.punctured ⟶ hopfGroup k H'}
    (hr : φ.punctured ≫ r' = r)
    (h : lift (lift σ' (C'.toDisc ≫ c) ≫ O'.act)
        (r'⁻¹ ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ O'.act = lift σ (C'.toDisc ≫ a) ≫ O'.act) :
    ∃ (W : SchemeTorsor (hopfGroup k H') Y') (w : TorsorMapAlong π W N'.torsor) (v : MapOver f Z W),
      z.hom ≫ n.hom = v.hom ≫ w.hom := by
  obtain ⟨m', hm', hρm'⟩ := E'.exists_restriction hσ' w' hρ' hc
  obtain ⟨W, w, hW, -⟩ := N'.exists_reduction (π := π) hρ' m' (r := r'⁻¹) (c := a)
    (by rw [hρm', h])
  -- the map of the reductions on the open
  let p := (MapOver.ofPullback W' C'.offι).lift (Z'.off.compOver v' rfl) φ.off φ.off_comp
  have hp : p.hom ≫ W'.pullbackFst C'.offι = Z'.off.hom ≫ v'.hom := MapOver.lift_hom_fst _ _ _ _
  have hpm : p.hom ≫ m'.hom = m.hom ≫ o.hom := by
    refine E'.off.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hm', Category.assoc, ← he, ← Category.assoc m.hom, ← hz', Category.assoc,
        hv', ← Category.assoc, hp, Category.assoc]
    · rw [Category.assoc, m'.hom_proj, p.isPullback.w, Category.assoc, o.isPullback.w,
        ← Category.assoc, m.hom_proj]
  have hZ : C.puncturedFrame Z hρ ≫ (Z.pullback C.offι).proj = C.toOff :=
    C.puncturedFrame_proj Z hρ
  have hρp : lift (C.puncturedFrame Z hρ ≫ p.hom) r ≫ (W'.pullback C'.offι).act =
      φ.punctured ≫ C'.puncturedFrame W' hρ' := by
    refine (W'.isPullback_pullbackFst C'.offι).hom_ext ?_ ?_
    · have h1 : C'.puncturedFrame W' hρ' ≫ W'.pullbackFst C'.offι = C'.toDisc ≫ ρ' :=
        IsPullback.lift_fst _ _ _ _
      rw [← act_lift_mapOver, Category.assoc, hp, ← Category.assoc _ Z'.off.hom, Z'.comp_off,
        Category.assoc, hZ', Category.assoc, h1, ← Category.assoc, ← φ.punctured_comp_toDisc,
        Category.assoc]
    · rw [act_lift_proj, Category.assoc, p.isPullback.w, ← Category.assoc, hZ, Category.assoc,
        puncturedFrame_proj, φ.punctured_comp_toOff]
  obtain ⟨v, hv, -⟩ : ∃ v : MapOver f Z W.torsor, Z.pullbackFst C.offι ≫ v.hom =
      p.hom ≫ W.off.hom ∧ ρ ≫ v.hom = lift (φ.disc ≫ W.frame) 1 ≫ W.torsor.act :=
    W.exists_map φ (.ofFrame C Z hρ) p 1 (by
      rw [MonObj.comp_one, GrpObj.RightAction.act_one_point, comp_lift_assoc, ← hρp,
        GrpObj.comp_inv, hr, ← GrpObj.RightAction.act_mul, mul_inv_cancel,
        GrpObj.RightAction.act_one_point]) hZ
  refine ⟨W.torsor, w, v, (Glued.ofFrame C Z hρ).along_comp_ext z n v w ?_⟩
  change Z.pullbackFst C.offι ≫ z.hom ≫ n.hom = Z.pullbackFst C.offι ≫ v.hom ≫ w.hom
  rw [reassoc_of% hv, hW, reassoc_of% hpm, ← reassoc_of% hm, hn]

/-- **A reduction of a torsor moves to a torsor that agrees with it off a disc**, and deformations
of the new reduction give deformations of the old one. -/
theorem Glued.exists_moved [CompactSpace Y.left] [Algebra.FinitePresentation k H']
    {θ : C.punctured ⟶ O.tot} (hθ : θ ≫ O.proj = C.toOff) {c : C.punctured ⟶ hopfGroup k H}
    (S : C.Glued O (lift θ c ≫ O.act)) (T : C.Glued O θ) {Z : SchemeTorsor (hopfGroup k H') Y}
    (z : TorsorMapAlong π Z S.torsor) {ρ : C.disc ⟶ Z.tot} (hρ : ρ ≫ Z.proj = C.discι)
    (hz : ρ ≫ z.hom = S.frame) {b : C.punctured ⟶ hopfGroup k H'} {a : C.disc ⟶ hopfGroup k H}
    (hb : c * (b ≫ algHomEquivSpec (π : H →ₐ[k] H')) = C.toDisc ≫ a) :
    ∃ (Z' : SchemeTorsor (hopfGroup k H') Y) (z' : TorsorMapAlong π Z' T.torsor)
      (ρ' : C.disc ⟶ Z'.tot), ρ' ≫ Z'.proj = C.discι ∧
        ρ' ≫ z'.hom = lift T.frame a ≫ T.torsor.act ∧
        ∀ ⦃Y' : Over (Spec (CommRingCat.of k))⦄ [CompactSpace Y'.left] ⦃C' : DiscCover Y'⦄
          ⦃f : Y ⟶ Y'⦄ (φ : Hom f C C') ⦃O' : SchemeTorsor (hopfGroup k H) C'.off⦄
          (o : MapOver φ.off O O') ⦃θ' : C'.punctured ⟶ O'.tot⦄ (_ : θ' ≫ O'.proj = C'.toOff)
          ⦃c' : C'.punctured ⟶ hopfGroup k H⦄ (S' : C'.Glued O' (lift θ' c' ≫ O'.act))
          (T' : C'.Glued O' θ') (n : MapOver f S.torsor S'.torsor)
          (_ : S.off.hom ≫ n.hom = o.hom ≫ S'.off.hom) (e : MapOver f T.torsor T'.torsor)
          (_ : T.off.hom ≫ e.hom = o.hom ≫ T'.off.hom) ⦃W' : SchemeTorsor (hopfGroup k H') Y'⦄
          (w' : TorsorMapAlong π W' T'.torsor) (v' : MapOver f Z' W')
          (_ : z'.hom ≫ e.hom = v'.hom ≫ w'.hom) ⦃τ : C'.disc ⟶ W'.tot⦄
          (_ : τ ≫ W'.proj = C'.discι) (_ : ρ' ≫ v'.hom = φ.disc ≫ τ)
          ⦃a' : C'.disc ⟶ hopfGroup k H⦄ (_ : τ ≫ w'.hom = lift T'.frame a' ≫ T'.torsor.act)
          ⦃b' : C'.punctured ⟶ hopfGroup k H'⦄ (_ : φ.punctured ≫ b' = b)
          ⦃u : C'.disc ⟶ hopfGroup k H⦄ (_ : C'.toDisc ≫ a' =
            c' * (C'.toDisc ≫ u) * (b' ≫ algHomEquivSpec (π : H →ₐ[k] H'))),
          ∃ (W : SchemeTorsor (hopfGroup k H') Y') (w : TorsorMapAlong π W S'.torsor)
            (v : MapOver f Z W), z.hom ≫ n.hom = v.hom ≫ w.hom := by
  obtain ⟨m, hm, hρm⟩ := S.exists_restriction (by rw [act_lift_proj, hθ]) z hρ (a := 1)
    (by rw [GrpObj.RightAction.act_one_point, hz])
  obtain ⟨Z', z', hz', hZ'⟩ := T.exists_reduction hρ m (r := b) (c := a) (by
    rw [hρm, MonObj.comp_one, GrpObj.RightAction.act_one_point, ← GrpObj.RightAction.act_mul, hb])
  refine ⟨Z'.torsor, z', Z'.frame, Z'.frame_proj, hZ', ?_⟩
  intro Y' _ C' f φ O' o θ' hθ' c' S' T' n hn e he W' w' v' hv' τ hτ hτ' a' ha' b' hb' u hu
  have := BorelTorus.isMonHom_algHomEquivSpec π
  refine exists_deformation φ o hθ' n hn e he z hρ hm Z' z' hz' w' v' hv' hτ hτ' ha' hb' (a := u) ?_
  rw [hu, ← GrpObj.RightAction.act_mul, ← GrpObj.RightAction.act_mul, GrpObj.inv_comp,
    mul_inv_cancel_right]

end SatakeTheory.CoarseFunctor.DiscCover

end
