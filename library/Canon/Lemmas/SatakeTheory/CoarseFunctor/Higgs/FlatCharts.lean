import Canon.Lemmas.ClassicalLanglands.Picard.Functor.ProjectivePicard
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Regluing

/-!
# Covers by an open and a disc pull back along flat maps

Completions along regular functions are compatible with flat base change.  So gluing charts, and
covers of a scheme by an open and a disc, pull back along flat maps.

## Main definitions

* `SatakeTheory.CoarseFunctor.DiscCover.pullback`: the pullback of a cover.

## Main results

* `BeilinsonDrinfeldGrassmannian.HasGlueCharts.of_flat`: gluing charts pull back.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TensorProduct
open ClassicalLanglands

namespace BeilinsonDrinfeldGrassmannian

section Completion

variable {S T S' : Type*} [CommRing S] [CommRing T] [CommRing S'] [Algebra S T] [Algebra S S']
  {f : S}

/-- Completions along a regular function are compatible with base change. -/
theorem IsPowerCompletion.tensor (hT : IsPowerCompletion f T) (hf : IsSMulRegular S' f) :
    IsPowerCompletion (algebraMap S S' f) (S' ⊗[S] T) := by
  let σ := Algebra.TensorProduct.comm S S' T
  have hσ (e : ℕ) (z : S' ⊗[S] T) : σ (algebraMap S' (S' ⊗[S] T) (algebraMap S S' f) ^ e * z) =
      f ^ e • σ z := by
    have h : algebraMap S' (S' ⊗[S] T) (algebraMap S S' f) = algebraMap S (S' ⊗[S] T) f :=
      (IsScalarTower.algebraMap_apply S S' _ f).symm
    rw [h, ← map_pow, ← Algebra.smul_def, map_smul]
  have hσ' (s : S') : σ (algebraMap S' (S' ⊗[S] T) s) = 1 ⊗ₜ s := rfl
  refine ⟨fun t ht => ?_, fun e t => ?_, fun e s hs => ?_⟩
  · refine σ.injective ((hT.isSMulRegular_tensor hf).right_eq_zero_of_smul ?_ |>.trans
      (map_zero σ).symm)
    have h := hσ 1 t
    rw [pow_one, pow_one, ht, map_zero] at h
    exact h.symm
  · obtain ⟨m, y, h⟩ := hT.exists_eq_tmul_add e (σ t)
    refine ⟨m, Ideal.mem_span_singleton'.2 ⟨σ.symm y, σ.injective ?_⟩⟩
    rw [mul_comm, hσ, map_sub, h, hσ', add_sub_cancel_left, AlgEquiv.apply_symm_apply]
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hs
    obtain ⟨m, hm⟩ := hT.exists_smul_eq_of_tensor (e := e) (m := s) (z := σ c) (by
      rw [← hσ, mul_comm, hc, hσ'])
    exact Ideal.mem_span_singleton'.2 ⟨m, by
      rw [mul_comm, ← map_pow, ← Algebra.smul_def, hm]⟩

end Completion

variable {k : Type u} [Field k]

/-- The spectrum of a tensor product is the fibre product. -/
theorem isPullback_specInclusion_tensor (S S' T : Type u) [CommRing S] [CommRing S'] [CommRing T]
    [Algebra k S] [Algebra k S'] [Algebra k T] [Algebra S S'] [Algebra S T] [IsScalarTower k S S']
    [IsScalarTower k S T] :
    IsPullback (algHomEquivSpec (k := k) ((Algebra.TensorProduct.includeRight :
        T →ₐ[S] S' ⊗[S] T).restrictScalars k)) (specInclusion k S' (S' ⊗[S] T))
      (specInclusion k S T) (specInclusion k S S') :=
  IsPullback.of_map_of_faithful (Over.forget _)
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct S S' T)).flip

variable {Y U D Y' U' D' : Over (Spec (CommRingCat.of k))} {jU : U ⟶ Y} {i : D ⟶ Y}

/-- **Gluing charts pull back along flat maps**. -/
theorem HasGlueCharts.of_flat (h : HasGlueCharts jU i) {f : Y' ⟶ Y} [Flat f.left] {pU : U' ⟶ U}
    {jU' : U' ⟶ Y'} {pD : D' ⟶ D} {i' : D' ⟶ Y'} (hU : IsPullback pU jU' jU f)
    (hD : IsPullback pD i' i f) : HasGlueCharts jU' i' := by
  refine ⟨MorphismProperty.of_isPullback (hU.map (Over.forget _)) h.1, fun O y hy => ?_⟩
  obtain ⟨S, T, iS, iT, iA, iB, iC, iD, s, c, v, e, hc, -, hy', hs, hT, hv, he⟩ :=
    h.2 ⊤ (f.left y) trivial
  obtain ⟨V, hV, hyV, hVO⟩ := exists_isAffineOpen_mem_and_subset (x := y)
    (U := O ⊓ f.left ⁻¹ᵁ c.left.opensRange) ⟨hy, hy'⟩
  let S' := Γ(Y'.left, V)
  let _ : Algebra k S' := baseAlgebra Y'.hom V
  let c' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ Y' := Picard.affineOpenPoint Y' hV
  have : IsOpenImmersion c'.left := inferInstanceAs (IsOpenImmersion hV.fromSpec)
  have hc' : Set.range c'.left = V := hV.range_fromSpec
  have hr : Set.range (c' ≫ f).left ⊆ Set.range c.left := by
    rintro _ ⟨p, rfl⟩
    exact (hVO (hc'.subset ⟨p, rfl⟩)).2
  let g : (Spec (.of S')).asOver (Spec (.of k)) ⟶ (Spec (.of S)).asOver (Spec (.of k)) :=
    Over.homMk (IsOpenImmersion.lift c.left (c' ≫ f).left hr)
      (by rw [← Over.w c, IsOpenImmersion.lift_fac_assoc, Over.w])
  have hg : g ≫ c = c' ≫ f := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr)
  let γ : S →ₐ[k] S' := algHomEquivSpec.symm g
  let _ : Algebra S S' := γ.toRingHom.toAlgebra
  have : IsScalarTower k S S' := .of_algebraMap_eq fun a => (γ.commutes a).symm
  have hγ : specInclusion k S S' ≫ c = c' ≫ f :=
    (congrArg (· ≫ c) (algHomEquivSpec.apply_symm_apply g)).trans hg
  have : Module.Flat S S' := by
    have h1 : Flat (g.left ≫ c.left) := by
      rw [show g.left ≫ c.left = c'.left ≫ f.left from congrArg CommaMorphism.left hg]
      infer_instance
    have h2 : Flat g.left :=
      ((MorphismProperty.hasOfPostcompProperty_iff_le_diagonal (P := @Flat)
        (Q := @IsOpenImmersion)).2 fun A B j (_ : IsOpenImmersion j) =>
          inferInstanceAs (Flat (pullback.diagonal j))).of_postcomp _ _ hc h1
    rw [show g.left = Spec.map (CommRingCat.ofHom γ.toRingHom) from
      congrArg CommaMorphism.left (algHomEquivSpec.apply_symm_apply g).symm] at h2
    exact RingHom.flat_algebraMap_iff.1 ((HasRingHomProperty.Spec_iff (P := @Flat)).1 h2)
  have hs' : IsSMulRegular S' (algebraMap S S' s) := IsSMulRegular.of_flat hs
  let _ := awayAlgebra s S'
  have := isScalarTower_awayAlgebra s S'
  have : IsScalarTower k (Localization.Away s) (Localization.Away (algebraMap S S' s)) :=
    .of_algebraMap_eq fun a => by
      rw [IsScalarTower.algebraMap_apply k S (Localization.Away s),
        ← IsScalarTower.algebraMap_apply S (Localization.Away s),
        ← IsScalarTower.algebraMap_apply k S]
  have h1 := (isPullback_specInclusion_away (k := k) (T := S') s).paste_horiz hv
  have h2 := (isPullback_specInclusion_tensor (k := k) S S' T).paste_horiz he
  rw [hγ] at h1 h2
  refine ⟨S', S' ⊗[S] T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, algebraMap S S' s, c', hU.lift _ _ (h1.w.trans (Category.assoc _ _ _).symm),
    hD.lift _ _ (h2.w.trans (Category.assoc _ _ _).symm), inferInstance, ?_, ?_, hs', hT.tensor ?_,
    IsPullback.of_right (by rw [hU.lift_fst]; exact h1) (hU.lift_snd _ _ _) hU,
    IsPullback.of_right (by rw [hD.lift_fst]; exact h2) (hD.lift_snd _ _ _) hD⟩
  · rw [hc']
    exact fun p hp => (hVO hp).1
  · rw [hc']
    exact hyV
  · exact fun a b hab => hs' (by simpa [Algebra.smul_def] using hab)

end BeilinsonDrinfeldGrassmannian

namespace SatakeTheory.CoarseFunctor.DiscCover

variable {k : Type u} [Field k] {Y Y' Y'' : Over (Spec (CommRingCat.of k))}

/-- Maps of covers are determined by the maps of opens, discs and punctured discs. -/
theorem Hom.ext {f : Y' ⟶ Y} {C' : DiscCover Y'} {C : DiscCover Y} {φ φ' : Hom f C' C}
    (ho : φ.off = φ'.off) (hd : φ.disc = φ'.disc) (hp : φ.punctured = φ'.punctured) : φ = φ' := by
  cases φ
  cases φ'
  cases ho
  cases hd
  cases hp
  rfl

/-- The identity of a cover. -/
def Hom.id (C : DiscCover Y) : Hom (𝟙 Y) C C where
  off := 𝟙 _
  disc := 𝟙 _
  punctured := 𝟙 _
  off_comp := by simp
  disc_comp := by simp
  punctured_comp_toOff := by simp
  punctured_comp_toDisc := by simp

/-- The composite of maps of covers. -/
def Hom.comp {f : Y' ⟶ Y} {f' : Y'' ⟶ Y'} {f'' : Y'' ⟶ Y} {C'' : DiscCover Y''} {C' : DiscCover Y'}
    {C : DiscCover Y} (φ' : Hom f' C'' C') (φ : Hom f C' C) (h : f' ≫ f = f'') : Hom f'' C'' C where
  off := φ'.off ≫ φ.off
  disc := φ'.disc ≫ φ.disc
  punctured := φ'.punctured ≫ φ.punctured
  off_comp := by rw [Category.assoc, φ.off_comp, ← Category.assoc, φ'.off_comp, Category.assoc, h]
  disc_comp := by
    rw [Category.assoc, φ.disc_comp, ← Category.assoc, φ'.disc_comp, Category.assoc, h]
  punctured_comp_toOff := by
    rw [Category.assoc, φ.punctured_comp_toOff, ← Category.assoc, φ'.punctured_comp_toOff,
      Category.assoc]
  punctured_comp_toDisc := by
    rw [Category.assoc, φ.punctured_comp_toDisc, ← Category.assoc, φ'.punctured_comp_toDisc,
      Category.assoc]

variable (C : DiscCover Y) (f : Y' ⟶ Y) [Flat f.left]

/-- **The pullback of a cover** along a flat map. -/
def pullback : DiscCover Y' where
  off := Limits.pullback C.offι f
  disc := Limits.pullback C.discι f
  punctured := Limits.pullback (C.toOff ≫ C.offι) f
  offι := pullback.snd _ _
  discι := pullback.snd _ _
  toOff := pullback.lift (pullback.fst _ _ ≫ C.toOff) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])
  toDisc := pullback.lift (pullback.fst _ _ ≫ C.toDisc) (pullback.snd _ _)
    (by rw [Category.assoc, ← C.isPullback.w, pullback.condition])
  isPullback := by
    have h := IsPullback.of_bot (v₁₁ := pullback.lift (f := C.offι) (g := f)
      (pullback.fst (C.toOff ≫ C.offι) f ≫ C.toOff) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition]))
      (by rw [pullback.lift_snd]; exact IsPullback.of_hasPullback (C.toOff ≫ C.offι) f)
      (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback C.offι f)
    refine (IsPullback.of_right (h₂₁ := pullback.snd C.offι f) ?_
      (by rw [pullback.lift_snd, pullback.lift_snd]) (IsPullback.of_hasPullback C.discι f)).flip
    rw [pullback.lift_fst, ← pullback.condition (f := C.offι)]
    exact h.paste_horiz C.isPullback.flip
  hasGlueCharts := C.hasGlueCharts.of_flat (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _)

/-- The map of the pullback to the cover. -/
def pullbackFst : Hom f (C.pullback f) C where
  off := pullback.fst _ _
  disc := pullback.fst _ _
  punctured := pullback.fst _ _
  off_comp := pullback.condition
  disc_comp := pullback.condition
  punctured_comp_toOff := (pullback.lift_fst _ _ _).symm
  punctured_comp_toDisc := (pullback.lift_fst _ _ _).symm

variable {C f} {C' : DiscCover Y''} {f' : Y'' ⟶ Y} (φ : Hom f' C' C) (g : Y'' ⟶ Y')
  (h : g ≫ f = f')

/-- Maps to the pullback. -/
def Hom.lift : Hom g C' (C.pullback f) where
  off := pullback.lift φ.off (C'.offι ≫ g) (by rw [φ.off_comp, Category.assoc, h])
  disc := pullback.lift φ.disc (C'.discι ≫ g) (by rw [φ.disc_comp, Category.assoc, h])
  punctured := pullback.lift φ.punctured (C'.toOff ≫ C'.offι ≫ g) (by
    rw [reassoc_of% φ.punctured_comp_toOff, φ.off_comp, Category.assoc, Category.assoc, h])
  off_comp := pullback.lift_snd _ _ _
  disc_comp := pullback.lift_snd _ _ _
  punctured_comp_toOff := by
    refine pullback.hom_ext ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _))
      ((Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ C.toOff)
        (pullback.lift_fst _ _ _)) (φ.punctured_comp_toOff.trans ((Category.assoc _ _ _).trans
          (congrArg (C'.toOff ≫ ·) (pullback.lift_fst _ _ _))).symm)))))
      ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))
        ((pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (C'.toOff ≫ ·) (pullback.lift_snd _ _ _))).symm)))
  punctured_comp_toDisc := by
    refine pullback.hom_ext ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·)
      (pullback.lift_fst _ _ _))
      ((Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ C.toDisc)
        (pullback.lift_fst _ _ _)) (φ.punctured_comp_toDisc.trans ((Category.assoc _ _ _).trans
          (congrArg (C'.toDisc ≫ ·) (pullback.lift_fst _ _ _))).symm)))))
      ((Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))
        ((pullback.lift_snd _ _ _).trans (Eq.trans (by rw [reassoc_of% C'.isPullback.w])
          ((Category.assoc _ _ _).trans (congrArg (C'.toDisc ≫ ·)
          (pullback.lift_snd _ _ _))).symm))))

/-- The map to the pullback is the only one. -/
theorem Hom.lift_unique {ψ ψ' : Hom g C' (C.pullback f)}
    (ho : ψ.off ≫ (C.pullbackFst f).off = ψ'.off ≫ (C.pullbackFst f).off)
    (hd : ψ.disc ≫ (C.pullbackFst f).disc = ψ'.disc ≫ (C.pullbackFst f).disc)
    (hp : ψ.punctured ≫ (C.pullbackFst f).punctured = ψ'.punctured ≫ (C.pullbackFst f).punctured) :
    ψ = ψ' :=
  Hom.ext (pullback.hom_ext ho (ψ.off_comp.trans ψ'.off_comp.symm))
    (pullback.hom_ext hd (ψ.disc_comp.trans ψ'.disc_comp.symm))
    (pullback.hom_ext hp (by
      have key (ψ : Hom g C' (C.pullback f)) : ψ.punctured ≫ pullback.snd _ _ =
          C'.toOff ≫ C'.offι ≫ g := by
        rw [← ψ.off_comp, ← Category.assoc, ← ψ.punctured_comp_toOff, Category.assoc]
        exact congrArg (ψ.punctured ≫ ·) (pullback.lift_snd _ _ _).symm
      exact (key ψ).trans (key ψ').symm))

end SatakeTheory.CoarseFunctor.DiscCover

end
