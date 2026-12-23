/-
The data of reversed generators.
-/
import Canon.Bordism.OpenClosed.WordGenerators
import Canon.Lemmas.OpenClosedTFT.Marked.DatumReverse
import Canon.Lemmas.OpenClosedTFT.Relations.Generators

/-!
# The data of reversed generators

A cobordism between the one-manifolds of two words, read backwards, has the datum of the
cobordism read backwards, the incoming and outgoing pieces exchanged.  So the cap, the copants,
the half disc read backwards, the splitting strip and the cozipper are planar when the disc, the
pants, the half disc, the merging strip and the zipper are.

## Main results

* `OpenClosedWord.HasData.backwards`: a reversed cobordism.
* `OpenClosedWord.IsPlanar.cap`, `copants`, `halfDiscCap`, `split`, `cozipper`.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT.MarkedSurface

/-- A reversed cobordism has the datum read backwards, the two ends exchanged. -/
theorem HasDatum.ofBordism_reverse {X Y : CompactOrientedCurve} {γ α γ' α' : Type} [Finite α]
    [Finite α'] {W : OpenClosedBordism X Y} {P : CurvePieces X.orientation γ α}
    {Q : CurvePieces Y.orientation γ' α'} {d : SurfaceDatum.{0, 0, 0} (γ ⊕ γ') (α ⊕ α')}
    (h : (ofBordism W P Q.reverse).HasDatum d) :
    (ofBordism W.reverse Q P.reverse).HasDatum
      (d.backwards.relabel (Equiv.sumComm _ _) (Equiv.sumComm _ _)) := by
  have hflip : ∀ s, BordismB.intervalFlip (BordismB.intervalFlip s) = s := fun s =>
    Subtype.ext (by simp [BordismB.coe_intervalFlip])
  refine h.map_backwards (M' := ofBordism W.reverse Q P.reverse) (Homeomorph.refl W.carrier) _ _
    (fun _ => Iff.rfl) (fun c => (Set.image_id _).trans ?_) fun a s => ?_
  · rcases c with c | c
    · exact ((congrArg Set.range (funext fun z => circleEnd_ofBordism_inl W P Q.reverse c z)).trans
        (circleFlip.surjective.range_comp fun z => W.inEnd (P.circle c z)).symm).trans
        (congrArg Set.range (funext fun z =>
          circleEnd_ofBordism_inr W.reverse Q P.reverse c z)).symm
    · exact ((congrArg Set.range (funext fun z => circleEnd_ofBordism_inr W P Q.reverse c z)).trans
        (circleFlip.surjective.range_comp fun z => W.outEnd (Q.circle c z))).trans
        (congrArg Set.range (funext fun z =>
          circleEnd_ofBordism_inl W.reverse Q P.reverse c z)).symm
  · rcases a with a | a
    · exact ((intervalEnd_ofBordism_inl W P Q.reverse a s).trans
        (congrArg (fun t => W.inEnd (P.interval a t)) (hflip s).symm)).trans
        (intervalEnd_ofBordism_inr W.reverse Q P.reverse a (BordismB.intervalFlip s)).symm
    · exact (intervalEnd_ofBordism_inr W P Q.reverse a s).trans
        (intervalEnd_ofBordism_inl W.reverse Q P.reverse a (BordismB.intervalFlip s)).symm

end OpenClosedTFT.MarkedSurface

namespace OpenClosedBordism

variable {X X' Y Y' : CompactOrientedCurve}

/-- A relabelled cobordism read backwards is the relabelled reversed cobordism. -/
theorem reverse_relabel_equiv (W : OpenClosedBordism X Y)
    (f : X'.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier) (hf : X'.orientation.Preserves X.orientation f)
    (g : Y.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y'.carrier) (hg : Y.orientation.Preserves Y'.orientation g)
    (hf' : X.orientation.Preserves X'.orientation f.symm)
    (hg' : Y'.orientation.Preserves Y.orientation g.symm) :
    ((W.reverse.relabelOut f.symm hf').relabelIn g.symm hg').Equiv
      (((W.relabelOut g hg).relabelIn f hf).reverse) :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => rfl,
    fun _ => rfl⟩

/-- A morphism and the reversed one, through isomorphisms given by diffeomorphisms, have
representatives which are the reverse of each other. -/
theorem exists_rep_reverse (W : OpenClosedBordism X Y) {eX : X' ≅ X} {eY : Y' ≅ Y}
    (hX : ∃ f hf, eX = CompactOrientedCurve.isoOfDiffeo f hf)
    (hY : ∃ g hg, eY = CompactOrientedCurve.isoOfDiffeo g hg) :
    ∃ V : OpenClosedBordism X' Y', eX.hom ≫ Hom.mk W ≫ eY.inv = Hom.mk V ∧
      eY.hom ≫ Hom.mk W.reverse ≫ eX.inv = Hom.mk V.reverse := by
  obtain ⟨f, hf, rfl⟩ := hX
  obtain ⟨g, hg, rfl⟩ := hY
  refine ⟨(W.relabelOut g.symm hg.diffeomorph_symm).relabelIn f hf, ?_, ?_⟩
  · show (Hom.ofDiffeo f hf).comp ((Hom.mk W).comp (Hom.ofDiffeo g.symm _)) = _
    rw [Hom.mk_comp_ofDiffeo, Hom.ofDiffeo_comp_mk]
  · show (Hom.ofDiffeo g hg).comp ((Hom.mk W.reverse).comp (Hom.ofDiffeo f.symm _)) = _
    rw [Hom.mk_comp_ofDiffeo, Hom.ofDiffeo_comp_mk]
    exact Hom.mk_eq_mk_iff.2
      (reverse_relabel_equiv W f hf g.symm hg.diffeomorph_symm hf.diffeomorph_symm hg)

end OpenClosedBordism

namespace OpenClosedWord

variable {v w : OpenClosedWord}

/-- **The datum of a reversed cobordism.** -/
theorem HasData.backwards {f : v ⟶ w} {f' : w ⟶ v}
    {W : OpenClosedBordism v.toCurve w.toCurve} (hf : forget.map f = OpenClosedBordism.Hom.mk W)
    (hf' : forget.map f' = OpenClosedBordism.Hom.mk W.reverse)
    {d : SurfaceDatum.{0, 0, 0} (HomCircles v w) (HomIntervals v w)} (h : HasData f d) :
    HasData f' (d.backwards.relabel (Equiv.sumComm _ _) (Equiv.sumComm _ _)) := by
  obtain ⟨W', hW', hd⟩ := h
  exact ⟨W'.reverse, hf'.trans (OpenClosedBordism.Hom.mk_eq_mk_iff.2
    (OpenClosedBordism.Hom.mk_eq_mk_iff.1 (hf.symm.trans hW')).reverse), hd.ofBordism_reverse⟩

/-- A reversed planar cobordism is planar, its successor inverted. -/
theorem IsPlanar.backwards {f : v ⟶ w} {f' : w ⟶ v}
    {W : OpenClosedBordism v.toCurve w.toCurve} (hf : forget.map f = OpenClosedBordism.Hom.mk W)
    (hf' : forget.map f' = OpenClosedBordism.Hom.mk W.reverse)
    {σ : Equiv.Perm (HomIntervals v w)} {τ : Equiv.Perm (HomIntervals w v)}
    (hτ : ∀ a, τ (Equiv.sumComm _ _ a) = Equiv.sumComm _ _ (σ.symm a))
    (h : IsPlanar f σ) : IsPlanar f' τ :=
  (HasData.backwards hf hf' h).iso
    { compEquiv := Equiv.refl Unit
      circ_eq := fun _ => rfl
      intv_eq := fun _ => rfl
      succ_eq := Equiv.ext fun a => by
        obtain ⟨a, rfl⟩ := (Equiv.sumComm _ _).surjective a
        refine Eq.trans ?_ (hτ a).symm
        simp [SurfaceDatum.relabel]
      windows_eq := fun _ => rfl
      genus_eq := fun _ => rfl }

/-- The one-manifold of `(0)` is the circle through a diffeomorphism. -/
theorem exists_circleIso_eq : ∃ f hf, circleIso = CompactOrientedCurve.isoOfDiffeo f hf :=
  ⟨_, CompactOrientedCurve.preserves_sumEmpty _, rfl⟩

/-- The one-manifold of `(1)` is the interval through a diffeomorphism. -/
theorem exists_intervalIso_eq : ∃ f hf, intervalIso = CompactOrientedCurve.isoOfDiffeo f hf :=
  ⟨_, CompactOrientedCurve.preserves_sumEmpty _, rfl⟩

/-- The one-manifold of the empty word is empty through a diffeomorphism. -/
theorem exists_refl_eq (X : CompactOrientedCurve) :
    ∃ f hf, Iso.refl X = CompactOrientedCurve.isoOfDiffeo f hf :=
  ⟨Diffeomorph.refl (𝓡∂ 1) X.carrier ∞,
    Manifold.Orientation.preserves_diffeomorph_refl X.orientation,
    Iso.ext (OpenClosedBordism.Hom.ofDiffeo_refl X).symm⟩

/-- The one-manifold of a two-letter word is a disjoint union through a diffeomorphism. -/
theorem exists_tensorIso_trans_eq {X : CompactOrientedCurve} {e : v.toCurve ≅ X}
    (he : ∃ f hf, e = CompactOrientedCurve.isoOfDiffeo f hf) :
    ∃ f hf, (tensorIso v v).symm ≪≫ (e ⊗ᵢ e) = CompactOrientedCurve.isoOfDiffeo f hf := by
  obtain ⟨φ, hφ, hi, -⟩ := exists_tensorIso_eq v v
  obtain ⟨f, hf, rfl⟩ := he
  refine ⟨φ.symm.trans (CompactOrientedCurve.sumCongr f f),
    hφ.diffeomorph_symm.diffeomorph_trans (OpenClosedBordism.preserves_sumCongr hf hf),
    Iso.ext ?_⟩
  rw [hi]
  show (OpenClosedBordism.Hom.ofDiffeo φ.symm _).comp
    ((OpenClosedBordism.Hom.ofDiffeo f hf).tensor (OpenClosedBordism.Hom.ofDiffeo f hf)) = _
  rw [OpenClosedBordism.Hom.ofDiffeo_tensor_ofDiffeo, OpenClosedBordism.Hom.ofDiffeo_comp_ofDiffeo]
  rfl

/-- The cap is planar if the disc is. -/
theorem IsPlanar.cap (h : IsPlanar discHom 1) : IsPlanar capHom 1 := by
  obtain ⟨V, hV, hV'⟩ := OpenClosedBordism.exists_rep_reverse OpenClosedBordism.disc
    (exists_refl_eq CompactOrientedCurve.empty) exists_circleIso_eq
  refine IsPlanar.backwards (v := 𝟙_ OpenClosedWord) (w := circle) (W := V) ((fullyFaithfulForget.map_preimage _).trans ?_)
    ((fullyFaithfulForget.map_preimage _).trans ?_) (fun _ => rfl) h
  · exact (Category.id_comp _).symm.trans hV
  · exact (congrArg (circleIso.hom ≫ ·) (Category.comp_id _).symm).trans hV'

/-- The copants are planar if the pants are. -/
theorem IsPlanar.copants (h : IsPlanar pantsHom 1) : IsPlanar copantsHom 1 := by
  obtain ⟨V, hV, hV'⟩ := OpenClosedBordism.exists_rep_reverse OpenClosedBordism.pants
    (exists_tensorIso_trans_eq (v := circle) exists_circleIso_eq) exists_circleIso_eq
  exact IsPlanar.backwards (v := circle ⊗ circle) (w := circle) (W := V)
    ((fullyFaithfulForget.map_preimage _).trans ((Category.assoc _ _ _).symm.trans hV))
    ((fullyFaithfulForget.map_preimage _).trans hV') (fun _ => rfl) h

/-- The half disc read backwards is planar if the half disc is. -/
theorem IsPlanar.halfDiscCap (h : IsPlanar halfDiscHom 1) : IsPlanar halfDiscCapHom 1 := by
  obtain ⟨V, hV, hV'⟩ := OpenClosedBordism.exists_rep_reverse OpenClosedBordism.halfDisc
    (exists_refl_eq CompactOrientedCurve.empty) exists_intervalIso_eq
  exact IsPlanar.backwards (v := 𝟙_ OpenClosedWord) (w := interval) (W := V)
    ((fullyFaithfulForget.map_preimage _).trans ((Category.id_comp _).symm.trans hV))
    ((fullyFaithfulForget.map_preimage _).trans
      ((congrArg (intervalIso.hom ≫ ·) (Category.comp_id _).symm).trans hV')) (fun _ => rfl) h

attribute [local instance] Circles.listFintype Intervals.listFintype Intervals.decEq in
/-- The splitting strip is planar with the successor of a comultiplication if the merging strip
is planar with that of a multiplication. -/
theorem IsPlanar.split (h : IsPlanar mergeHom mulSucc) : IsPlanar splitHom comulSucc := by
  obtain ⟨V, hV, hV'⟩ := OpenClosedBordism.exists_rep_reverse OpenClosedBordism.merge
    (exists_tensorIso_trans_eq (v := interval) exists_intervalIso_eq) exists_intervalIso_eq
  exact IsPlanar.backwards (v := interval ⊗ interval) (w := interval) (W := V)
    ((fullyFaithfulForget.map_preimage _).trans ((Category.assoc _ _ _).symm.trans hV))
    ((fullyFaithfulForget.map_preimage _).trans hV') (by decide) h

/-- The cozipper is planar if the zipper is. -/
theorem IsPlanar.cozipper (h : IsPlanar zipperHom 1) : IsPlanar cozipperHom 1 := by
  obtain ⟨V, hV, hV'⟩ := OpenClosedBordism.exists_rep_reverse OpenClosedBordism.zipper
    exists_circleIso_eq exists_intervalIso_eq
  exact IsPlanar.backwards (v := circle) (w := interval) (W := V)
    ((fullyFaithfulForget.map_preimage _).trans hV)
    ((fullyFaithfulForget.map_preimage _).trans hV') (fun _ => rfl) h

end OpenClosedWord
