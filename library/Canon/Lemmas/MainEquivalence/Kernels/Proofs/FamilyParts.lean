import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Families
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ReachedProducts
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.CoveredSupport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SupportedProducts

/-!
# Parts of the parameters of a family

The pairing of a crystal with a family of crystals is zero over the parameters where the family is.
So it is zero if the family vanishes off a locally closed part of the parameters and the pairing is
zero there.

## Main results

* `SatakeTheory.MainEquivalence.isZero_colourPullback_iff`: pullbacks that are zero.
* `SatakeTheory.MainEquivalence.HasKernel.zeroColours_family`: where a family is zero.
* `SatakeTheory.MainEquivalence.HasKernel.isZero_family`: locally closed parts.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry LanglandsSpectral InfinityCat.Operators
open DerivedGeometry.ClassicalPrestack (deRhamMap prodLift restrictPoints restrictPointsι
  restrictPointsLift)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open SatakeTheory.OneLabel (ZeroOver zeroColours Crystals crystalPullback)
open LanglandsTheory.Kashiwara (CutOut locusPoints locusPoints_of_hom)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Z : ClassicalPrestack k}

section Colours

variable {O O' : Set X.obj} {M : sheafColours X.deRham}

/-- Whether a sheaf is zero over a set is seen on crystals. -/
theorem zeroColours_iff {N : Crystals X} (e : (toSheafColours X.deRham).obj N ≅ M) :
    zeroColours O M ↔ ZeroOver O N := by
  have : (toSheafColours X.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor X.deRham)
  exact ⟨fun ⟨N', hN', ⟨e'⟩⟩ y hy n => (forall_homologyVanishes_iff_of_hoObj_iso
    ((toSheafColours X.deRham).preimageIso (e' ≪≫ e.symm)) y n).1 (hN' y hy n),
    fun h => ⟨N, h, ⟨e⟩⟩⟩

/-- Sheaves that are zero over a set are so over each set with no other points over reduced
algebras. -/
theorem zeroColours_of_isReduced (h : ∀ a ∈ O', IsReduced (X.p.obj a) → a ∈ O)
    (hM : zeroColours O M) : zeroColours O' M := by
  obtain ⟨N, hN, e⟩ := hM
  exact ⟨N, fun y hy => hN y (h _ hy (LanglandsTheory.Kashiwara.isReduced_obj_classicalPointAt y)), e⟩

/-- Whether the pullback of a sheaf is zero is seen on crystals. -/
theorem isZero_colourPullback_iff_of_iso {N : Crystals X} (e : (toSheafColours X.deRham).obj N ≅ M)
    (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory) :
    IsZero ((colourPullback (deRhamMap G)).obj M) ↔ IsZero ((crystalPullback G).obj N) := by
  have : (toSheafColours Z.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor Z.deRham)
  let i := (colourPullback (deRhamMap G)).mapIso e.symm ≪≫
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap G))).app N
  exact ⟨fun h =>
      IsZero.of_full_of_faithful_of_isZero (toSheafColours Z.deRham) _ (h.of_iso i.symm),
    fun h => (isZero_obj_of_isEquivalence (toSheafColours Z.deRham) h).of_iso i⟩

/-- **The pullback of a sheaf is zero** exactly when the sheaf is zero over the image. -/
theorem isZero_colourPullback_iff (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory) :
    IsZero ((colourPullback (deRhamMap G)).obj M) ↔ zeroColours (Set.range G.obj) M := by
  have : (toSheafColours X.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor X.deRham)
  have e := (toSheafColours X.deRham).objObjPreimageIso M
  have h := zeroOver_pullback_iff (G := G) (N := (toSheafColours X.deRham).objPreimage M)
    (O := Set.univ)
  rw [Set.univ_inter] at h
  rw [zeroColours_iff e, isZero_colourPullback_iff_of_iso e]
  exact isZero_iff_zeroOver_univ.trans h

/-- **Sheaves that vanish over two closed parts and off them** are zero. -/
theorem isZero_of_zeroColours {S S' : Set X.obj} (h : CutOut X S O) (h' : CutOut X S' O')
    (hO : zeroColours O M) (hS' : zeroColours S' M) (hM : zeroColours (S ∩ O') M) : IsZero M := by
  have : (toSheafColours X.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor X.deRham)
  have e := (toSheafColours X.deRham).objObjPreimageIso M
  rw [zeroColours_iff e] at hO hS' hM
  refine (isZero_obj_of_isEquivalence (toSheafColours X.deRham) ?_).of_iso e.symm
  refine isZero_of_zeroOver h ((isZero_locus_iff h.mem_of_hom).1 (isZero_of_zeroOver
    (cutOut_restrictPoints h' _ locusPoints_of_hom) ((zeroOver_locus_iff h.mem_of_hom).2
      fun y hy => hS' y hy.1) ((zeroOver_locus_iff h.mem_of_hom).2 fun y hy => hM y hy.symm))) hO

/-- **Sheaves are zero over a part of the points as soon as their pullbacks to a cover are.** -/
theorem zeroColours_of_coversLocus {S : Set X.obj}
    (hS : ∀ {a b : X.obj}, (a ⟶ b) → IsReduced (X.p.obj a) → IsReduced (X.p.obj b) → a ∈ S → b ∈ S)
    {Φ : Z.toBasedCategory ⥤ᵇ X.toBasedCategory} (h : CoversLocus Φ S)
    (hM : IsZero ((colourPullback (deRhamMap Φ)).obj M)) : zeroColours S M := by
  have hΦ (z : Z.obj) : locusPoints S (Φ.obj z) := fun c ψ hc => by
    obtain ⟨z', -, θ, hθ, -⟩ := CutOut.exists_hom_map_lift Φ ψ
    have hb : X.p.obj (Φ.obj z') = X.p.obj c := IsHomLift.domain_eq X.p (𝟙 (X.p.obj c)) θ
    exact hS θ (hb.symm ▸ hc) hc (h.mem z' ((Φ.w_obj z').symm.trans hb |>.symm ▸ hc))
  let q := restrictPointsι X (locusPoints S) locusPoints_of_hom
  let Φ' := restrictPointsLift (hP := locusPoints_of_hom) Φ hΦ
  have hq : IsZero ((colourPullback (deRhamMap q)).obj M) := by
    have : (toSheafColours X.deRham).IsEquivalence :=
      isEquivalence_underlyingToColours (sheafTensor X.deRham)
    have e := (toSheafColours X.deRham).objObjPreimageIso M
    rw [isZero_colourPullback_iff_of_iso e] at hM ⊢
    refine SatakeTheory.Tori.isZero_of_isZero_obj_sheafPullback (q := Φ')
      (ClassicalPrestack.isConservative_dmodPullback_of_reached Φ' fun x hx p => ?_)
      (hM.of_iso (eqToIso (Functor.congr_obj (OneLabel.crystalPullback_comp Φ' q).symm _)))
    obtain ⟨b, m, hm⟩ := h.exists_smooth x.obj (x.property _ (𝟙 _) hx) hx p
    exact ⟨b, ⟨Φ.obj b, hΦ b⟩, ObjectProperty.homMk m, ⟨𝟙 _⟩, hm⟩
  refine zeroColours_of_isReduced (fun a ha hred => ?_) ((isZero_colourPullback_iff q).1 hq)
  exact ⟨⟨a, fun _ φ hc => hS φ hred hc ha⟩, rfl⟩

end Colours

omit [CharZero k] in
/-- Covers of a part of the points, with parameters. -/
theorem coversLocus_timesMap {A T : ClassicalPrestack k}
    {v : A.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {S : Set T.obj} (h : CoversLocus v S) (Z : ClassicalPrestack k) :
    CoversLocus (timesMap v Z) ((prodFst T Z).obj ⁻¹' S) where
  mem b hb := h.mem b.fst ((v.w_obj b.fst).symm ▸ hb)
  exists_smooth a ha hred p := by
    obtain ⟨b, m, hm⟩ := h.exists_smooth a.fst ha hred p
    obtain ⟨z, ψ, hψ⟩ := Z.exists_lift a.snd (eqToHom a.base_eq ≫ T.p.map m)
    rw [IsHomLift.lift_eqToHom_comp_iff] at hψ
    have hz : Z.p.obj z = T.p.obj (v.obj b) := IsHomLift.codomain_eq Z.p (T.p.map m) ψ
    obtain ⟨c, rfl, rfl⟩ := LanglandsTheory.BunPicard.exists_prod_point b z (hz.trans (v.w_obj b))
    obtain ⟨n, rfl, -⟩ := exists_prod_hom_of_isHomLift (P := a) (Q := (timesMap v Z).obj c)
      (T.p.map m) m ψ (IsHomLift.map T.p m) hψ
    exact ⟨c, n, hm⟩

section Zero

attribute [local instance] additiveColours monoidalPreadditive_colours additive_colourPullback

variable {X Y H : Prestack k} {a : H ⟶ X} {b : H ⟶ Y} {K : sheafColours H}
  {Φ : sheafColours X ⥤ sheafColours Y} (h : HasKernel a b K Φ) {A : sheafColours X}

include h

/-- The direct image of zero is zero. -/
theorem HasKernel.isZero_obj (hA : IsZero ((colourPullback a).obj A ⊗ K)) : IsZero (Φ.obj A) := by
  obtain ⟨η, hη⟩ := h
  exact (IsZero.iff_id_eq_zero _).2 ((hη A _).1 (hA.eq_of_src _ _))

/-- The functor with kernel zero is zero. -/
theorem HasKernel.isZero_of_kernel (hK : IsZero K) : IsZero (Φ.obj A) :=
  h.isZero_obj ((tensorLeft _).map_isZero hK)

/-- Functors with kernels keep zero. -/
theorem HasKernel.map_isZero (hA : IsZero A) : IsZero (Φ.obj A) :=
  h.isZero_obj ((tensorRight _).map_isZero ((colourPullback a).map_isZero hA))

end Zero

variable {T B : ClassicalPrestack k} {K : sheafColours (T.prod B).deRham}
  {Φ : sheafColours (B.prod Z).deRham ⥤ sheafColours (T.prod Z).deRham}
  (hΦ : HasKernel (deRhamMap (timesMap (prodSnd T B) Z)) (deRhamMap (timesMap (prodFst T B) Z))
    ((colourPullback (deRhamMap (prodFst (T.prod B) Z))).obj K) Φ)
  (hB : ∀ Y : ClassicalPrestack k, IsUniversallyLeftAdjointable (deRhamMap (prodSnd B Y)))

include hΦ hB

/-- **The pairing with a family is zero over the parameters where the family is.** -/
theorem HasKernel.zeroColours_family {O : Set T.obj}
    (hO : ∀ {a b : T.obj}, (a ⟶ b) → IsReduced (T.p.obj a) → IsReduced (T.p.obj b) → a ∈ O → b ∈ O)
    (hK : zeroColours ((prodFst T B).obj ⁻¹' O) K) (G : sheafColours (B.prod Z).deRham) :
    zeroColours ((prodFst T Z).obj ⁻¹' O) (Φ.obj G) := by
  let Y := (restrictPoints T (locusPoints O) locusPoints_of_hom).prod Z
  let t := (prodFst _ Z).comp (restrictPointsι T (locusPoints O) locusPoints_of_hom)
  let z : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory := prodSnd _ Z
  obtain ⟨Ψ, hΨ⟩ := exists_hasKernel (𝟙 (B.prod Y).deRham) (hB Y) ((colourPullback
    (deRhamMap (prodLift ((prodSnd B Y).comp t) (prodFst B Y)))).obj K)
  obtain ⟨i⟩ := hΦ.nonempty_iso_family hB t z hΨ
  have h : IsZero ((colourPullback (deRhamMap (prodLift t z))).obj (Φ.obj G)) :=
    (hΨ.isZero_of_kernel ((isZero_colourPullback_iff _).2
      (zeroColours_of_isReduced ?_ hK))).of_iso (i.app G)
  · refine zeroColours_of_isReduced (fun Q hQ hred => ?_) ((isZero_colourPullback_iff _).1 h)
    exact ⟨ClassicalPrestack.FiberProductPoint.mk (F := (restrictPoints T _ _).toFinal)
      ⟨Q.fst, fun _ φ hc => hO φ hred hc hQ⟩ Q.snd Q.iso Q.isHomLift,
      LanglandsTheory.prodPoint_ext rfl rfl⟩
  · rintro _ ⟨P, rfl⟩ hred
    exact P.snd.fst.property _ (𝟙 _) hred

/-- **The pairing with a family that vanishes off a locally closed part** is zero as soon as it is
zero over this part. -/
theorem HasKernel.isZero_family {S O S' O' : Set T.obj} (h : CutOut T S O) (h' : CutOut T S' O')
    (hO : zeroColours ((prodFst T B).obj ⁻¹' O) K) (hS' : zeroColours ((prodFst T B).obj ⁻¹' S') K)
    {A : ClassicalPrestack k} {v : A.toBasedCategory ⥤ᵇ T.toBasedCategory}
    (hv : CoversLocus v (S ∩ O')) {G : sheafColours (B.prod Z).deRham}
    (hG : IsZero ((colourPullback (deRhamMap (timesMap v Z))).obj (Φ.obj G))) :
    IsZero (Φ.obj G) := by
  have hcut {S O : Set T.obj} (h : CutOut T S O) :
      CutOut (T.prod Z) ((prodFst T Z).obj ⁻¹' S) ((prodFst T Z).obj ⁻¹' O) :=
    fun a ha => (h a.fst ha).imp fun _ ht b φ hb => ht b.fst φ.fst hb
  exact isZero_of_zeroColours (hcut h) (hcut h')
    (hΦ.zeroColours_family hB h.mem_open_of_hom hO G) (hΦ.zeroColours_family hB h'.mem_of_hom hS' G)
    (zeroColours_of_coversLocus (fun φ ha hb h₁ => ⟨(hcut h).mem_of_hom φ ha hb h₁.1,
      (hcut h').mem_open_of_hom φ ha hb h₁.2⟩) (coversLocus_timesMap hv Z) hG)

end SatakeTheory.MainEquivalence

end
