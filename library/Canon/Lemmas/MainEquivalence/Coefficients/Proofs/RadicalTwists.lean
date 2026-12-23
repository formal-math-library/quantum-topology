import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SupportedTwists
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.UnitValue

/-!
# Twists by functions that vanish on any support

A complex of modules over the operators of a smooth affine scheme is the restriction to the graph of
a function of one on the product with the line.  If the function vanishes on the support, the latter
lives on the zero section, so the twist by the exponential of the coordinate does not change it.

## Main results

* `SatakeTheory.MainEquivalence.supportedOn_graph`: supports on the graph and on the zero section.
* `SatakeTheory.MainEquivalence.nonempty_exponentialTwist_iso_of_mem_radical`: the twists.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry Limits Polynomial
open SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A]
  [Algebra.Smooth k A] {I : Ideal A}

/-- A crystal on the graph of a function lies on the zero section if its restriction to the graph
lies where the function vanishes. -/
theorem supportedOn_graph {ψ : A} (hψ : ψ ∈ I.radical) {g g₀ : A[X] →ₐ[k] A}
    (hg : ∀ a, g (C a) = a) (hX : g X = ψ) (hg₀ : ∀ a, g₀ (C a) = a) (hX₀ : g₀ X = 0)
    {M : AffineCrystals k A[X]} (hM : supportedOn (RingHom.ker g) M)
    (hM' : supportedOn I ((algHomPullback (deRhamSpec k) g).obj M)) :
    supportedOn (RingHom.ker g₀) M := by
  have : Algebra.Smooth A A[X] := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k A[X] := .comp k A _
  refine supportedOn_of_smooth fun B φ hφ hI => ?_
  have : Algebra.Smooth k B := by
    rw [← RingHom.smooth_algebraMap, ← AlgHom.comp_algebraMap φ]
    exact (RingHom.smooth_algebraMap.2 inferInstance).comp hφ
  -- the part of the graph in `B` maps to the graph
  let J := (RingHom.ker g).map φ
  let z := Ideal.Quotient.mkₐ k J
  let h : A →ₐ[k] B ⧸ J := (z.comp φ).comp (IsScalarTower.toAlgHom k A A[X])
  have e : h.comp g = z.comp φ := AlgHom.ext fun p => Ideal.Quotient.eq.2 (by
    rw [← map_sub]
    exact Ideal.mem_map_of_mem φ (by rw [RingHom.mem_ker, map_sub, sub_eq_zero]; exact hg _))
  have hu : IsUnit (φ X) := by
    refine Ideal.span_singleton_eq_top.1 (top_le_iff.1 (hI.ge.trans (Ideal.map_le_iff_le_comap.2
      fun p hp => Ideal.mem_span_singleton.2 (map_dvd φ (X_dvd_iff.2 ?_)))))
    have h₁ := congrArg g₀ (divX_mul_X_add p)
    rwa [map_add, map_mul, hX₀, mul_zero, zero_add, hg₀, hp] at h₁
  have hh : I.map h = ⊤ := by
    obtain ⟨n, hn⟩ := hψ
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem h hn) ?_
    rw [map_pow, show h ψ = z (φ X) from hX ▸ DFunLike.congr_fun e X]
    exact (hu.map z).pow n
  have h₁ : IsZero ((algHomPullback (deRhamSpec k) z).obj
      ((algHomPullback (deRhamSpec k) φ).obj M)) := by
    have h₂ := (congrArg IsZero (Functor.congr_obj (algHomPullback_comp (deRhamSpec k) g h) M)).mpr
      (isZero_of_supportedOn_top (hh ▸ supportedOn_algHomPullback hM' h))
    rw [e] at h₂
    exact (congrArg IsZero (Functor.congr_obj (algHomPullback_comp (deRhamSpec k) φ z) M)).mp h₂
  exact (IsZero.iff_id_eq_zero (C := AffineCrystals k B) _).2
    ((bijective_algHomPullback_map_of_supportedOn Ideal.Quotient.mk_surjective
      (congrArg _ (Ideal.Quotient.mkₐ_ker k J)) (supportedOn_algHomPullback hM φ) _).1
        (h₁.eq_of_src _ _))

/-- **Twists by functions that vanish on the support** do not change complexes, for any support. -/
theorem nonempty_exponentialTwist_iso_of_mem_radical [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {ψ : A} (hψ : ψ ∈ I.radical) :
    Nonempty ((supportedComplexes (k := k) I).ι ⋙ exponentialTwist ψ ≅
      (supportedComplexes I).ι) := by
  have : Algebra.Smooth A A[X] := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k A[X] := .comp k A _
  let g : A[X] →ₐ[k] A := (aeval ψ).restrictScalars k
  let g₀ : A[X] →ₐ[k] A := (aeval (R := A) 0).restrictScalars k
  have hg (a : A) : g (C a) = a := aeval_C ψ a
  have hg₀ (a : A) : g₀ (C a) = a := aeval_C 0 a
  have hX : g X = ψ := aeval_X ψ
  have hX₀ : g₀ X = 0 := aeval_X 0
  let S := supportedComplexes (k := k) I
  let R := supportedComplexes (k := k) (RingHom.ker g)
  let R₀ := supportedComplexes (k := k) (RingHom.ker g₀)
  -- complexes are those on the graph
  let P : R.FullSubcategory ⥤ _ := R.ι ⋙ derivedPullback g
  have h (K N : R.FullSubcategory) : Function.Bijective (P.map : (K ⟶ N) → _) :=
    (bijective_derivedPullback_map (fun a => ⟨C a, hg a⟩) K.2 N.1).comp
      R.fullyFaithfulι.homEquiv.bijective
  have : P.Full := ⟨fun f => (h _ _).2 f⟩
  have : P.Faithful := ⟨fun hf => (h _ _).1 hf⟩
  have : P.EssSurj := ⟨fun K => by
    obtain ⟨M, hM, ⟨i⟩⟩ := exists_supportedOn_iso (z := g) (fun a => ⟨C a, hg a⟩) rfl
      ((complexCrystal k A).obj K)
    let M' := (complexCrystal k A[X]).inv.obj M
    have j : (complexCrystal k A[X]).obj M' ≅ M :=
      (complexCrystal k A[X]).asEquivalence.counitIso.app M
    exact ⟨⟨M', supportedOn_complexCrystal_iff.1 (ZeroOver.of_iso hM j.symm)⟩,
      ⟨(complexCrystal k A).preimageIso ((derivedPullbackCompModuleCrystal g).app M' ≪≫
        (algHomPullback (deRhamSpec k) g).mapIso j ≪≫ i)⟩⟩⟩
  have : P.IsEquivalence := {}
  let c := P.asEquivalence.counitIso
  let T : S.FullSubcategory ⥤ R₀.FullSubcategory :=
    R₀.lift (S.ι ⋙ P.inv ⋙ R.ι) fun K => supportedOn_complexCrystal_iff.1
      (supportedOn_graph hψ hg hX hg₀ hX₀ (supportedOn_complexCrystal_iff.2 (P.inv.obj K.1).2)
        (ZeroOver.of_iso (supportedOn_complexCrystal_iff.2 K.2)
          ((complexCrystal k A).mapIso (c.app K.1).symm ≪≫
            (derivedPullbackCompModuleCrystal g).app _)))
  obtain ⟨e⟩ := nonempty_exponentialTwist_iso_of_support (i := g₀) (fun a => ⟨C a, hg₀ a⟩) hX₀
  obtain ⟨e'⟩ := nonempty_exponentialTwist_comp_derivedPullback g X
  rw [hX] at e'
  let l : (S.ι ⋙ P.inv ⋙ R.ι) ⋙ derivedPullback g ≅ S.ι := Functor.isoWhiskerLeft S.ι c
  exact ⟨Functor.isoWhiskerRight l.symm (exponentialTwist ψ) ≪≫
    Functor.isoWhiskerLeft (S.ι ⋙ P.inv ⋙ R.ι) e'.symm ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft T e) (derivedPullback g) ≪≫ l⟩

end SatakeTheory.MainEquivalence
