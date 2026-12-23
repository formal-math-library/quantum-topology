import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.BeauvilleLaszlo
import Canon.Lemmas.LanglandsSpectral.HK.DiscGraphs
import Canon.Lemmas.LanglandsSpectral.HK.Torsor.DiscDescent
import Canon.Lemmas.LanglandsStatement.Hecke.DiscBand
import Canon.Lemmas.LanglandsStatement.Hecke.DiscFunctionsMap
import Canon.Lemmas.SatakeTheory.PointFibre.Completion

/-!
# The disc around a constant rational point

Let `x` be a rational point of a smooth projective curve with a uniformiser `t`, and take the tuple
of one point that is `x` over every parameter in `R`.  The functions on its disc are `R⟦T⟧`: the
map of `Spec R⟦T⟧` to the product by the expansion in `t` is the inclusion of the disc.  A map out
of these functions into a separated algebra is determined by its composite with the inclusion.

## Main results

* `SatakeTheory.PointFibre.exists_discEquiv`: the identification with `R⟦T⟧`.
* `SatakeTheory.PointFibre.discHom_ext`: maps out of the functions on the disc.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.BeilinsonDrinfeld (chartMap)
open BeilinsonDrinfeldGrassmannian (IsPowerCompletion)
open ClassicalLanglands
open scoped TensorProduct PowerSeries

namespace SatakeTheory.PointFibre

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The rational point over all parameters. -/
def constantPoint (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (R : Type u) [CommRing R]
    [Algebra k R] : (Spec (.of R)).asOver (Spec (.of k)) ⟶ X :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap k R)) ≫ x.left)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w x)).trans (Category.comp_id _)))

/-- The constant term, as a map of algebras: the centre of the disc. -/
def centre (R : Type u) [CommRing R] [Algebra k R] : R⟦X⟧ →ₐ[k] R :=
  AlgHom.mk (PowerSeries.constantCoeff (R := R)) fun c => by simp [PowerSeries.algebraMap_apply]

/-- The closed immersion that is the spectrum of a surjection in an open chart is cut out there
by the kernel. -/
theorem ideal_comap_ker_of_eq {Y : Scheme.{u}} {S R : CommRingCat.{u}} (c : Spec S ⟶ Y)
    [IsOpenImmersion c] (ε : S ⟶ R) (g : Spec R ⟶ Y) [IsClosedImmersion g]
    (hg : g = Spec.map ε ≫ c) :
    (g.ker.comap c).ideal ⟨⊤, isAffineOpen_top (Spec S)⟩ =
      (RingHom.ker ε.hom).map (Scheme.ΓSpecIso S).inv.hom := by
  have hpb : IsPullback (Spec.map ε) (𝟙 _) c g :=
    IsPullback.of_vert_isIso_mono ⟨by rw [hg]; simp⟩
  have hker : g.ker.comap c = (Spec.map ε).ker :=
    (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion _ _).symm.trans
      ((congrArg Scheme.Hom.ker hpb.isoPullback_inv_fst).symm.trans
        (Scheme.Hom.ker_comp_of_isIso _ _))
  rw [hker, Scheme.ker_of_isAffine]
  refine (Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _).trans (Ideal.ext fun a => ?_)
  have hnat : (Scheme.ΓSpecIso R).hom ((Spec.map ε).appTop a) =
      ε ((Scheme.ΓSpecIso S).hom a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality ε)) a
  have hinv : (Scheme.ΓSpecIso S).inv ((Scheme.ΓSpecIso S).hom a) = a :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso S).hom_inv_id) a
  refine ⟨fun ha => hinv ▸ Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 ?_), fun ha => ?_⟩
  · rw [← hnat, RingHom.mem_ker.1 ha, map_zero]
  · obtain ⟨b, hb, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2).1 ha
    refine RingHom.mem_ker.2 ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1 ?_)
    rw [map_zero]
    refine hnat.trans ((congrArg ε ?_).trans (RingHom.mem_ker.1 hb))
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso S).inv_hom_id) b

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  (R : Type u) [CommRing R] [Algebra k R]

/-- The centre of the disc at a rational point over `R` is the graph of the constant point. -/
theorem algHomEquivSpec_constantCoeff_comp_discMapOver :
    algHomEquivSpec (centre (k := k) R) ≫
      discMapOver ht R = lift (constantPoint x R) (𝟙 _) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · have hexp : CommRingCat.ofHom ht.expansion ≫
        CommRingCat.ofHom (PowerSeries.map (algebraMap k R)) ≫
          CommRingCat.ofHom (PowerSeries.constantCoeff (R := R)) =
        Scheme.stalkClosedPointTo x.left ≫ CommRingCat.ofHom (algebraMap k R) := by
      ext g : 2
      show PowerSeries.constantCoeff (R := R) (PowerSeries.map (algebraMap k R) (ht.expansion g)) =
        algebraMap k R ((Scheme.stalkClosedPointTo x.left).hom g)
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
      refine congrArg (algebraMap k R) ?_
      let _ := (constantsToStalk X (ratPointImage x)).hom.toAlgebra
      change PowerSeries.coeff 0 (PowerSeries.mk fun n =>
        AlgHom.expansionCoeff _ t _ n g) = _
      rw [PowerSeries.coeff_mk]
      rfl
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
      (Eq.trans ?_ (lift_fst _ _).symm))
    refine Over.OverMorphism.ext ?_
    show Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := R))) ≫
        Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap k R))) ≫
          Spec.map (CommRingCat.ofHom ht.expansion) ≫ X.left.fromSpecStalk (ratPointImage x) =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) ≫ x.left
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    refine (congrArg (fun φ => Spec.map φ ≫ X.left.fromSpecStalk (ratPointImage x)) hexp).trans ?_
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
      (Eq.trans ?_ (lift_snd _ _).symm))
    refine Over.OverMorphism.ext ?_
    show Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := R))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R⟦X⟧)) = 𝟙 (Spec (CommRingCat.of R))
    rw [← Spec.map_comp, ← Spec.map_id]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => ?_))
    simp

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {R} {I : Type u} [Fintype I] [Unique I]
  {p : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} (hp : p default = constantPoint x R)

include ht hp

/-- A chart that carries both the functions on the disc and the power series, as completions along
one equation. -/
theorem exists_discChart :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (f : S)
      (c : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k)))
      (σ : S →ₐ[k] discRing p) (φ : S →ₐ[k] R⟦X⟧),
      IsOpenImmersion c.left ∧ φ f = PowerSeries.X ∧
        algHomEquivSpec φ ≫ c = discMapOver ht R ∧ algHomEquivSpec σ ≫ c = discι p ∧
        discKer p 0 = Ideal.span {σ f} ∧
        (letI := σ.toRingHom.toAlgebra; IsPowerCompletion f (discRing p)) ∧
        (letI := φ.toRingHom.toAlgebra; IsPowerCompletion f R⟦X⟧) := by
  obtain ⟨A, _, _, w, e, t₀, hw, hpar, he, hdisc, hxw, hzero⟩ := ht.exists_parameterChart
  have := ClassicalLanglands.isSeparated_pullback (X := X)
    (S := (Spec (.of R)).asOver (Spec (.of k)))
  let f : R ⊗[k] A := (1 : R) ⊗ₜ[k] t₀
  let φ := IsUniformizerAt.expansionWith e R
  let c : (Spec (.of (R ⊗[k] A))).asOver (Spec (.of k)) ⟶
      X ⊗ (Spec (.of R)).asOver (Spec (.of k)) :=
    chartMap R w (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)
  have hc : IsOpenImmersion c.left := isOpenImmersion_chartMap_includeRight w R
  let cl : Spec (.of (R ⊗[k] A)) ⟶ pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom :=
    c.left
  have : IsOpenImmersion cl := hc
  have hφ : φ f = PowerSeries.X := IsUniformizerAt.expansionWith_one_tmul R he
  have hφc : algHomEquivSpec φ ≫ c = discMapOver ht R :=
    IsUniformizerAt.algHomEquivSpec_expansionWith_comp ht hdisc R
  -- the graph is the zero locus of the equation
  let ev : R ⊗[k] A →ₐ[k] R := (centre R).comp φ
  have hev : algHomEquivSpec ev ≫ c = lift (constantPoint x R) (𝟙 _) := by
    rw [algHomEquivSpec_comp, Category.assoc, hφc]
    exact algHomEquivSpec_constantCoeff_comp_discMapOver ht R
  have hker : RingHom.ker ev.toRingHom = Ideal.span {f} := by
    refine le_antisymm (fun s hs => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    · obtain ⟨q, hq⟩ := (hpar.one_tmul R).exists_eq_constant_add s
      have h0 : ev (algebraMap R _ ((hpar.one_tmul R).constant s) + f * q) = 0 := by
        rw [← hq]; exact hs
      have h1 : (hpar.one_tmul R).constant s = 0 := by
        rw [map_add, map_mul, show ev f = 0 by
          show PowerSeries.constantCoeff (R := R) (φ f) = 0
          rw [hφ, PowerSeries.constantCoeff_X], zero_mul, add_zero] at h0
        have h2 : PowerSeries.constantCoeff (R := R)
            (φ (algebraMap R _ ((hpar.one_tmul R).constant s))) = 0 := h0
        simpa [φ, IsUniformizerAt.expansionWith_algebraMap, PowerSeries.algebraMap_apply,
          -Algebra.TensorProduct.algebraMap_apply] using h2
      rw [hq, h1, map_zero, zero_add]
      exact Ideal.mul_mem_right q _ (Ideal.mem_span_singleton_self f)
    · rw [RingHom.mem_ker]
      show PowerSeries.constantCoeff (R := R) (φ f) = 0
      rw [hφ, PowerSeries.constantCoeff_X]
  let g : Spec (.of R) ⟶ pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom :=
    pullback.lift (p default).left (𝟙 _) ((Over.w (p default)).trans (Category.id_comp _).symm)
  have : IsClosedImmersion g := isClosedImmersion_graph (p default)
  have hgc : g = Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ cl := by
    refine Eq.trans ?_ (congrArg CommaMorphism.left hev).symm
    show g = pullback.lift (constantPoint x R).left (𝟙 _)
      ((Over.w (constantPoint x R)).trans (Category.id_comp _).symm)
    simp only [g, hp]
    rfl
  have hgraphs : graphsIdeal p = g.ker := Fintype.prod_unique _
  have hideal : ((graphsIdeal p).comap cl).ideal ⟨⊤, isAffineOpen_top (Spec (.of (R ⊗[k] A)))⟩ =
      (Ideal.span {f}).map (Scheme.ΓSpecIso (.of (R ⊗[k] A))).inv.hom := by
    rw [hgraphs, ← hker]
    exact ideal_comap_ker_of_eq cl (CommRingCat.ofHom ev.toRingHom) g hgc
  -- the disc lies in the chart
  have hi := isDiscInclusion_discInclusion p
  have hsupp : ((graphsIdeal p).support : Set ↑(pullback X.hom
      ((Spec (.of R)).asOver (Spec (.of k))).hom)) ⊆ cl.opensRange := by
    rw [hgraphs, Scheme.Hom.support_ker, g.isClosedEmbedding.isClosed_range.closure_eq, hgc]
    rintro _ ⟨q, rfl⟩
    exact ⟨_, rfl⟩
  have htop := hi.top_le_preimage cl.opensRange hsupp
  obtain ⟨φW, hφW, hφI⟩ := Scheme.IdealSheafData.exists_ringEquiv_opensRange cl
  let W : (pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom).affineOpens :=
    ⟨cl.opensRange, isAffineOpen_opensRange cl⟩
  let i := discInclusion p
  have : IsAffineHom i :=
    MorphismProperty.of_postcomp (W' := @IsSeparated) _ i (terminal.from _) inferInstance
      inferInstance
  have hV : IsAffineOpen (i ⁻¹ᵁ W.1) := W.2.preimage i
  let l : (Spec (.of (discRing p))).asOver (Spec (.of k)) ⟶
      (Spec (.of (R ⊗[k] A))).asOver (Spec (.of k)) :=
    Over.homMk (IsOpenImmersion.lift cl i
      (fun _ ⟨q, hq⟩ => hq ▸ htop (show q ∈ ⊤ from trivial)))
      (by
        rw [← Over.w c]
        exact (IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w (discι p)))
  let σ := algHomEquivSpec.symm l
  have hσ : algHomEquivSpec σ ≫ c = discι p := by
    rw [Equiv.apply_symm_apply]
    exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have hσi : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ cl = i :=
    congrArg CommaMorphism.left hσ
  have hρ : Function.Bijective (algebraMap (discRing p) Γ(Spec (discRing p), i ⁻¹ᵁ W.1)) := by
    rw [IsAffineOpen.algebraMap_Spec_obj]
    have : IsIso ((Spec (discRing p)).presheaf.map
        (homOfLE (le_top : i ⁻¹ᵁ W.1 ≤ ⊤)).op) := by
      have : IsIso (homOfLE (le_top : i ⁻¹ᵁ W.1 ≤ ⊤)) :=
        ⟨homOfLE htop, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      infer_instance
    exact ConcreteCategory.bijective_of_isIso _
  have hsq : CommRingCat.ofHom σ.toRingHom ≫
      CommRingCat.ofHom (algebraMap (discRing p) Γ(Spec (discRing p), i ⁻¹ᵁ W.1)) =
      CommRingCat.ofHom φW.toRingHom ≫ i.app W.1 := by
    apply Spec.map_injective
    rw [← cancel_mono cl, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hσi,
      hφW, Scheme.Hom.app_eq_appLE, ← hV.fromSpec_eq_SpecMap_algebraMap]
    exact (W.2.SpecMap_appLE_fromSpec i hV le_rfl).symm
  refine ⟨R ⊗[k] A, inferInstance, inferInstance, f, c, σ, φ, hc, hφ, hφc, hσ, ?_, ?_, ?_⟩
  · rw [← hi.map_ideal_comap, show discInclusion p = _ from hσi.symm, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.ideal_comap_top_of_isAffine, hideal, Ideal.map_map, Ideal.map_map,
      ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    rw [show (Scheme.ΓSpecIso (.of (R ⊗[k] A))).inv ≫
        (Spec.map (CommRingCat.ofHom σ.toRingHom)).appTop ≫ (Scheme.ΓSpecIso (discRing p)).hom =
        CommRingCat.ofHom σ.toRingHom by simp]
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  · let _ := σ.toRingHom.toAlgebra
    let _ := (i.app W.1).hom.toAlgebra
    let _ := ((i.app W.1).hom.comp φW.toRingHom).toAlgebra
    have h1 : IsPowerCompletion f Γ(Spec (discRing p), i ⁻¹ᵁ W.1) :=
      (hi.isPowerCompletion_app W hV (hφI _ _ hideal)
        (ClassicalLanglands.exists_regular_equation p)).of_ringEquiv φW fun _ => rfl
    let ρ : discRing p →ₐ[R ⊗[k] A] Γ(Spec (discRing p), i ⁻¹ᵁ W.1) :=
      { algebraMap (discRing p) Γ(Spec (discRing p), i ⁻¹ᵁ W.1) with
        commutes' := fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hsq) a }
    exact LanglandsSpectral.isPowerCompletion_of_bijective h1
      (AlgEquiv.ofBijective ρ hρ).symm.toAlgHom (AlgEquiv.bijective _)
  · let _ := φ.toRingHom.toAlgebra
    have : IsScalarTower R (R ⊗[k] A) R⟦X⟧ :=
      .of_algebraMap_eq fun r => (IsUniformizerAt.expansionWith_algebraMap R e r).symm
    refine isPowerCompletion_of_isParameter (hpar.one_tmul R) ?_
    rw [show algebraMap (R ⊗[k] A) R⟦X⟧ f = PowerSeries.X from hφ]
    exact PowerSeries.isParameter_X

/-- **Maps out of the functions on the disc.** Two maps into an algebra that is separated for the
image of the graph agree once they agree after the inclusion of the disc. -/
theorem discHom_ext {T : Type u} [CommRing T] [Algebra k T] {φ ψ : discRing p →ₐ[k] T}
    [IsHausdorff ((discKer p 0).map φ) T]
    (h : algHomEquivSpec φ ≫ discι p = algHomEquivSpec ψ ≫ discι p) : φ = ψ := by
  obtain ⟨S, _, _, f, c, σ, -, hc, -, -, hσ, hI, hT, -⟩ := exists_discChart ht hp
  have hcσ : φ.comp σ = ψ.comp σ := by
    refine algHomEquivSpec.injective (Over.OverMorphism.ext ((cancel_mono c.left).1 ?_))
    rw [← hσ, ← Category.assoc, ← Category.assoc, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
      at h
    exact congrArg CommaMorphism.left h
  let _ := σ.toRingHom.toAlgebra
  let _ := (φ.comp σ).toRingHom.toAlgebra
  have : IsHausdorff (Ideal.span {algebraMap S T f}) T := by
    have hφ : (discKer p 0).map φ = Ideal.span {φ (σ f)} := by
      rw [hI, Ideal.map_span, Set.image_singleton]
    exact hφ ▸ ‹IsHausdorff ((discKer p 0).map φ) T›
  let φ' : discRing p →ₐ[S] T := { φ.toRingHom with commutes' := fun _ => rfl }
  let ψ' : discRing p →ₐ[S] T :=
    { ψ.toRingHom with commutes' := fun a => (DFunLike.congr_fun hcσ a).symm }
  exact AlgHom.ext fun r => DFunLike.congr_fun (algHom_ext hT φ' ψ') r

/-- **The functions on the disc around a constant rational point are the power series**, over the
parameters, with the inclusion given by the expansion in the uniformiser. -/
theorem exists_discEquiv :
    ∃ e : discRing p ≃ₐ[k] R⟦X⟧, (∀ r, e (algebraMap R _ r) = algebraMap R R⟦X⟧ r) ∧
      algHomEquivSpec e.toAlgHom ≫ discι p = discMapOver ht R ∧
      (discKer p 0).map e.toAlgHom = Ideal.span {PowerSeries.X} := by
  obtain ⟨S, _, _, f, c, σ, φ, hc, hφ, hφc, hσ, hI, hT, hT'⟩ := exists_discChart ht hp
  let _ := σ.toRingHom.toAlgebra
  let _ := φ.toRingHom.toAlgebra
  have : IsAdicComplete (Ideal.span {algebraMap S R⟦X⟧ f}) R⟦X⟧ := by
    rw [show algebraMap S R⟦X⟧ f = PowerSeries.X from hφ]
    infer_instance
  have : IsAdicComplete (Ideal.span {algebraMap S (discRing p) f}) (discRing p) :=
    hI ▸ LanglandsSpectral.isAdicComplete_discKer p
  obtain ⟨η⟩ := nonempty_algHom (T' := R⟦X⟧) hT
  have hbij := bijective_algHom hT hT' η
  let η' : discRing p →ₐ[k] R⟦X⟧ :=
    { η.toRingHom with
      commutes' := fun a => by
        have h := η.commutes (algebraMap k S a)
        rwa [show algebraMap S (discRing p) (algebraMap k S a) = algebraMap k _ a from σ.commutes a,
          show algebraMap S R⟦X⟧ (algebraMap k S a) = algebraMap k _ a from φ.commutes a] at h }
  have hη : η'.comp σ = φ := AlgHom.ext η.commutes
  have hspec : algHomEquivSpec η' ≫ discι p = discMapOver ht R := by
    rw [← hσ, ← Category.assoc, ← algHomEquivSpec_comp, hη, hφc]
  refine ⟨AlgEquiv.ofBijective η' hbij, fun r => ?_, hspec, ?_⟩
  · have h1 : CommRingCat.ofHom (algebraMap R (discRing p)) ≫ CommRingCat.ofHom η'.toRingHom =
        CommRingCat.ofHom (algebraMap R R⟦X⟧) := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      refine (congrArg (_ ≫ ·) (SpecMap_discParamMap (discInclusion p))).trans ?_
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.snd X.hom _) (congrArg CommaMorphism.left hspec)).trans ?_)
      exact congrArg (fun q : discOver k R ⟶ Over.mk (Spec.map (CommRingCat.ofHom
          (algebraMap k R))) => q.left)
        (lift_snd (C := Over (Spec (CommRingCat.of k))) _ _)
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1) r
  · rw [hI, Ideal.map_span, Set.image_singleton, ← hφ, ← hη]
    rfl

end SatakeTheory.PointFibre

end
