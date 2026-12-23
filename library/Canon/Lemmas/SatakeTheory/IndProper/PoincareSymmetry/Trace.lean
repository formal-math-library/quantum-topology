import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ChowLines
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.LineComparison
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Components
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Geometry
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.LineTrace
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Semipurity
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.SupportedAdjunction
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.TraceGraph

/-!
# The trace of a proper smooth variety

By Chow's lemma an integral proper variety has a graph in its product with a product of
projective lines, which is a section over a dense open. The part of the graph outside that open
has smaller dimension, so by semipurity the class of the section extends and carries the trace of
the product of lines to a trace of the variety.

## Main results

* `SatakeTheory.TraceOperations.hasTrace_of_isProper_of_isIntegral`
* `SatakeTheory.TraceOperations.hasTrace_of_isProper`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory.TraceOperations

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : SmoothVariety k → Type v}
  [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : TraceOperations H)

/-- The maps to the point which are the structure maps of varieties of pure dimension with a
trace. -/
def IsTraceable ⦃Q : Scheme.{u}⦄ (t : Q ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (V : SmoothVariety k) (n : ℕ), V.obj = Over.mk t ∧ SmoothOfRelativeDimension n V.obj.hom ∧
    O.HasTrace V

omit [CharZero k] [IsAlgClosed k] in
theorem isTraceable_line : O.IsTraceable (projectiveLine k).hom :=
  ⟨lineVariety, 1, rfl, inferInstanceAs (SmoothOfRelativeDimension 1 (projectiveLine k).hom),
    O.hasTrace_line⟩

omit [CharZero k] [IsAlgClosed k] in
theorem isTraceable_prod ⦃Q R : Scheme.{u}⦄ (q : Q ⟶ Spec (CommRingCat.of k))
    (r : R ⟶ Spec (CommRingCat.of k)) (hq : O.IsTraceable q) (hr : O.IsTraceable r) :
    O.IsTraceable (pullback.fst q r ≫ q) := by
  obtain ⟨⟨_, pV⟩, n, rfl, hn, hV⟩ := hq
  obtain ⟨⟨_, pW⟩, m, rfl, hm, hW⟩ := hr
  let V : SmoothVariety k := ⟨Over.mk q, pV⟩
  let W : SmoothVariety k := ⟨Over.mk r, pW⟩
  have : SmoothOfRelativeDimension n (toSchemeHom (toPoint V)) := hn
  have : SmoothOfRelativeDimension m (toSchemeHom (toPoint W)) := hm
  have : SmoothOfRelativeDimension n (toSchemeHom (pullbackSnd (toPoint V) (toPoint W))) :=
    have := smoothOfRelativeDimension_isStableUnderBaseChange n
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n)
      (isPullback_pullbackVariety (toPoint V) (toPoint W)) ‹_›
  refine ⟨pullbackVariety (toPoint V) (toPoint W), n + m,
    congrArg Over.mk (pullback.condition (f := q) (g := r)).symm, ?_, O.hasTrace_prod hV hW n m⟩
  exact inferInstanceAs (SmoothOfRelativeDimension (n + m)
    (toSchemeHom (pullbackSnd (toPoint V) (toPoint W)) ≫ W.obj.hom))

/-- **The trace of an integral proper variety.** -/
theorem hasTrace_of_isProper_of_isIntegral (X : SmoothVariety k) [IsProper X.obj.hom]
    [IsIntegral X.obj.left] (d : ℕ) [hd : SmoothOfRelativeDimension d X.obj.hom] :
    O.HasTrace X := by
  obtain ⟨Qs, t, Z, π₀, h, U, ⟨⟨_, pQ⟩, N, rfl, hN, hQ⟩, -, hZ, -, -, hU, hiso, hh, hhm, hfst⟩ :=
    exists_chow_lineProduct (𝟙 (Spec (CommRingCat.of k))) X.obj.hom O.IsTraceable
      O.isTraceable_line O.isTraceable_prod (𝟙 X.obj.left)
  let Q : SmoothVariety k := ⟨Over.mk t, pQ⟩
  have : SmoothOfRelativeDimension d (toSchemeHom (toPoint X)) := hd
  have : SmoothOfRelativeDimension N (toSchemeHom (toPoint Q)) := hN
  let P := pullbackVariety (toPoint X) (toPoint Q)
  let π := pullbackFst (toPoint X) (toPoint Q)
  let m := pullbackSnd (toPoint X) (toPoint Q)
  have hπ : SmoothOfRelativeDimension N (toSchemeHom π) :=
    have := smoothOfRelativeDimension_isStableUnderBaseChange N
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension N)
      (isPullback_pullbackVariety (toPoint X) (toPoint Q)).flip ‹_›
  have hm : SmoothOfRelativeDimension d (toSchemeHom m) :=
    have := smoothOfRelativeDimension_isStableUnderBaseChange d
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
      (isPullback_pullbackVariety (toPoint X) (toPoint Q)) hd
  have hP : SmoothOfRelativeDimension (d + N) P.obj.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (d + N) (toSchemeHom m ≫ Q.obj.hom))
  -- the graph in the product
  let e := pullback.congrHom (f₁ := X.obj.hom ≫ 𝟙 _) (f₂ := X.obj.hom) (g₁ := t) (g₂ := t)
    (Category.comp_id _) rfl
  let i : Z ⟶ P.obj.left := h ≫ e.hom
  have hi : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (h ≫ e.hom))
  have he₁ : e.hom ≫ pullback.fst X.obj.hom t = pullback.fst (X.obj.hom ≫ 𝟙 _) t :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have he₂ : e.hom ≫ pullback.snd X.obj.hom t = pullback.snd (X.obj.hom ≫ 𝟙 _) t :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hiπ : i ≫ toSchemeHom π = π₀ :=
    (Category.assoc h _ _).trans ((congrArg (h ≫ ·) he₁).trans (hfst.trans (Category.comp_id _)))
  have him : IsClosedImmersion (i ≫ toSchemeHom m) := by
    have : i ≫ toSchemeHom m = (h ≫ pullback.map (X.obj.hom ≫ 𝟙 _) t (𝟙 _) t X.obj.hom (𝟙 _)
        (𝟙 _) (by simp) (by simp)) ≫ pullback.snd (𝟙 _) t :=
      (Category.assoc h _ _).trans ((congrArg (h ≫ ·)
        (he₂.trans ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm)).trans
        (Category.assoc h _ _).symm)
    rw [this]
    infer_instance
  -- the section over `U`
  let W := toSchemeHom π ⁻¹ᵁ U
  let γ₀ : U.toScheme ⟶ P.obj.left := inv (π₀ ∣_ U) ≫ (π₀ ⁻¹ᵁ U).ι ≫ i
  have hγ₀ : γ₀ ≫ toSchemeHom π = U.ι := by
    simp only [γ₀, Category.assoc]
    rw [hiπ, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have hsub : Set.range γ₀ ⊆ Set.range W.ι := by
    rintro _ ⟨u, rfl⟩
    refine W.range_ι.ge ?_
    show toSchemeHom π (γ₀ u) ∈ U
    rw [← Scheme.Hom.comp_apply, hγ₀]
    exact u.2
  let γl : U.toScheme ⟶ W.toScheme := IsOpenImmersion.lift W.ι γ₀ hsub
  have hγl : γl ≫ W.ι = γ₀ := IsOpenImmersion.lift_fac _ _ _
  let γ : restrictOpen X U ⟶ restrictOpen P W := ObjectProperty.homMk (Over.homMk γl (by
    change γl ≫ W.ι ≫ P.obj.hom = U.ι ≫ X.obj.hom
    rw [reassoc_of% hγl, ← hγ₀, Category.assoc]
    exact congrArg (γ₀ ≫ ·) (Over.w π.hom).symm))
  have hγ : γ ≫ restrictHom π U W le_rfl = 𝟙 _ := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    change γl ≫ (toSchemeHom π).resLE U W le_rfl = 𝟙 _
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, reassoc_of% hγl, hγ₀,
      Category.id_comp]
  have hrange : ∀ w, w ∈ Set.range (toSchemeHom γ) ↔ W.ι w ∈ Set.range i := fun w => by
    refine ⟨?_, fun ⟨z, hz⟩ => ?_⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(π₀ ⁻¹ᵁ U).ι (inv (π₀ ∣_ U) u),
        (congrArg (fun g : U.toScheme ⟶ P.obj.left => g u) hγl).symm⟩
    · have hzU : z ∈ π₀ ⁻¹ᵁ U := by
        show π₀ z ∈ U
        rw [← hiπ, Scheme.Hom.comp_apply, hz]
        exact w.2
      refine ⟨(π₀ ∣_ U) ⟨z, hzU⟩, W.ι.isOpenEmbedding.injective ?_⟩
      rw [← hz]
      have := congrArg (fun g : (π₀ ⁻¹ᵁ U).toScheme ⟶ P.obj.left => g ⟨z, hzU⟩)
        (show π₀ ∣_ U ≫ γl ≫ W.ι = (π₀ ⁻¹ᵁ U).ι ≫ i by rw [hγl]; simp [γ₀])
      exact this
  obtain ⟨x, hx⟩ := exists_point_mem U (Set.nonempty_coe_sort.1 hU)
  obtain ⟨η, hη⟩ := O.exists_diagonalUnit m d
  refine O.hasTrace_of_graph (d := d) (N := N) π m hQ i U γ hγ hrange (fun K κ hK hκ => ?_) η
    (fun K hK B => (O.bijective_diagonalUnit_comp m d η hη i (compl_compl _) K hK B).2) x hx
  -- the part of the graph outside `U` has dimension less than that of `X`
  let C : Closeds P.obj.left := ⟨Set.range i ∩ (W : Set P.obj.left)ᶜ,
    i.isClosedEmbedding.isClosed_range.inter W.isOpen.isClosed_compl⟩
  have hCpre : i ⁻¹' (C : Set P.obj.left) = (π₀ ⁻¹ᵁ U : Set Z)ᶜ := by
    ext z
    change (i z ∈ Set.range i ∧ ¬toSchemeHom π (i z) ∈ U) ↔ ¬π₀ z ∈ U
    rw [← Scheme.Hom.comp_apply, hiπ]
    exact and_iff_right ⟨z, rfl⟩
  have hne : (π₀ ⁻¹ᵁ U : Set Z).Nonempty := by
    obtain ⟨u⟩ := hU
    exact ⟨(π₀ ⁻¹ᵁ U).ι (inv (π₀ ∣_ U) u), (inv (π₀ ∣_ U) u).2⟩
  have : SmoothOfRelativeDimension d ((π₀ ⁻¹ᵁ U).ι ≫ i ≫ P.obj.hom) := by
    have : (π₀ ⁻¹ᵁ U).ι ≫ i ≫ P.obj.hom = (π₀ ∣_ U) ≫ U.ι ≫ X.obj.hom := by
      rw [morphismRestrict_ι_assoc]
      exact congrArg ((π₀ ⁻¹ᵁ U).ι ≫ ·) ((congrArg (i ≫ ·) (Over.w π.hom).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.obj.hom) hiπ)))
    rw [this]
    exact (show 0 + (0 + d) = d by omega) ▸ inferInstanceAs
      (SmoothOfRelativeDimension (0 + (0 + d)) ((π₀ ∣_ U) ≫ U.ι ≫ X.obj.hom))
  have hdim : topologicalKrullDim (C : Set P.obj.left) < (d : WithBot ℕ∞) := by
    let he : (i ⁻¹' (C : Set P.obj.left) : Set Z) ≃ₜ (C : Set P.obj.left) :=
      (i.isClosedEmbedding.isEmbedding.homeomorphImage _).trans
        (Homeomorph.setCongr (Set.image_preimage_eq_of_subset fun _ hp => hp.1))
    rw [← IsHomeomorph.topologicalKrullDim_eq _ he.isHomeomorph, hCpre]
    exact topologicalKrullDim_lt_of_isOpen (i ≫ P.obj.hom) (π₀ ⁻¹ᵁ U) hne d
      (π₀ ⁻¹ᵁ U).isOpen.isClosed_compl
      fun h => hne.ne_empty (Set.compl_univ_iff.1 h)
  have hpts : ∀ p : point ⟶ P, pointImage p ∈ C.compl → IsZero ((O.pull p).obj K) := fun p hp =>
    hK p <| by
      by_cases hpi : pointImage p ∈ Set.range i
      · exact .inl (not_not.1 fun h => hp ⟨hpi, h⟩)
      · exact .inr hpi
  obtain rfl | hd0 := Nat.eq_zero_or_pos d
  · have hC : ∀ p : point ⟶ P, pointImage p ∈ C.compl := fun p hp =>
      have : Nonempty (IrreducibleCloseds (C : Set P.obj.left)) :=
        ⟨⟨closure {⟨_, hp⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      not_lt_of_ge (Order.krullDim_nonneg (α := IrreducibleCloseds (C : Set P.obj.left)))
        (by simpa [topologicalKrullDim] using hdim)
    have hK0 : IsZero (K⟦(1 : ℤ)⟧) :=
      (shiftFunctor (H P) (1 : ℤ)).map_isZero (O.isZero_of_point K fun p => hpts p (hC p))
    exact ⟨fun a b => hK0.eq_of_tgt a b⟩
  obtain ⟨e', rfl⟩ : ∃ e', d = e' + 1 := ⟨d - 1, by omega⟩
  have hle : topologicalKrullDim (C : Set P.obj.left) ≤ (e' : WithBot ℕ∞) := by
    revert hdim
    generalize topologicalKrullDim (C : Set P.obj.left) = a
    induction a using WithBot.recBotCoe with
    | bot => simp
    | coe a =>
      intro h
      exact WithBot.coe_le_coe.2 (ENat.lt_natCast_add_one_iff.1 (by exact_mod_cast h))
  have := O.subsingleton_hom_shift_of_vanishesOn (e' + 1 + N) C hle
    (b := 1 - 2 * (e' + 1 : ℕ)) (by push_cast; omega) κ
    (O.vanishesOn_of_points hpts) (fun p hp => hκ p hp.2 hp.1)
  let q : ℤ := 2 * (e' + 1 : ℕ)
  exact ((Iso.homCongr
      ((shiftFunctorAdd' (H P) (-(2 * (e' + 1 + N : ℕ) : ℤ)) q (-(2 * N : ℤ))
        (by simp only [q]; push_cast; ring)).app (O.constant P))
      ((shiftFunctorAdd' (H P) (1 - q) q 1 (sub_add_cancel _ _)).app K)).trans
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (H P) q)).homEquiv.symm
    ).injective.subsingleton

/-- **The trace of a proper smooth variety** of pure dimension. -/
theorem hasTrace_of_isProper (X : SmoothVariety k) [IsProper X.obj.hom] (d : ℕ)
    [hd : SmoothOfRelativeDimension d X.obj.hom] : O.HasTrace X := by
  have : SmoothOfRelativeDimension d (toSchemeHom (toPoint X)) := hd
  refine O.hasTrace_of_forall_component d fun U hU _ => ?_
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (U.range_ι.symm ▸ hU)
  have : IsProper (restrictOpen X U).obj.hom := inferInstanceAs (IsProper (U.ι ≫ X.obj.hom))
  have : SmoothOfRelativeDimension d (restrictOpen X U).obj.hom :=
    (zero_add d) ▸ inferInstanceAs (SmoothOfRelativeDimension (0 + d) (U.ι ≫ X.obj.hom))
  exact O.hasTrace_of_isProper_of_isIntegral (restrictOpen X U) d

end SatakeTheory.TraceOperations
