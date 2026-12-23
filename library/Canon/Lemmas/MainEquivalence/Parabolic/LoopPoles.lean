import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.MainEquivalence.Hecke.DiscRingSeries
import Canon.Lemmas.MainEquivalence.Hecke.LoopClasses
import Canon.Lemmas.MainEquivalence.Hecke.SeveralPoints
import Canon.Lemmas.MainEquivalence.Parabolic.FramePositions
import Canon.Lemmas.MainEquivalence.Parabolic.PoleOrder
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscBand

/-!
# The poles of a modification with the classes of loops

Let a bundle on a curve have frames on the discs at moving points whose graphs do not meet.  A
modification of it at these points has a class in the affine Grassmannian at each of them.  If these
are the classes of loops, then the poles of the modification in a representation are those of the
matrix of the representation at the loops.

## Main results

* `SatakeTheory.MainEquivalence.FramedPoint.HasClass.exists_frames`: the frames, in terms of
  functions.
* `SatakeTheory.MainEquivalence.hasPolesLE_of_hasClass`: the poles.
* `SatakeTheory.MainEquivalence.PointSection.hasPolesLE_of_class`: the case of a single point.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  PositiveGradedBialgebra ClassicalLanglands LanglandsStatement LanglandsSpectral
  AlgebraicGeometry.SchemeTorsor SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (puncture)
open MainEquivalence (HasPolesLE exists_algHom_of_bijective_pi mem_prod_pow_iff
  smul_rowsImage_le_of_frames)
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.MainEquivalence

/-- Series with a bounded pole, times a power of the coordinate. -/
theorem ofPowerSeries_mul_single {R : Type u} [CommRing R] {a : ℤ} {m l : ℕ} (h : (m : ℤ) = a + l)
    (b w : R⟦X⟧) : HahnSeries.ofPowerSeries ℤ R (PowerSeries.X ^ m * b) *
      (HahnSeries.single (-a) 1 * HahnSeries.ofPowerSeries ℤ R w) =
        HahnSeries.ofPowerSeries ℤ R (PowerSeries.X ^ l * (b * w)) := by
  have h₁ : HahnSeries.single (l : ℤ) (1 : R) =
      HahnSeries.single (m : ℤ) 1 * HahnSeries.single (-a) 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
    exact congrArg (HahnSeries.single · 1) (by omega)
  rw [map_mul, map_mul, map_mul, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_X_pow, h₁]
  ring

section Frames

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {P : BunPoint X (hopfGroup k H)} {I : Type u} [Fintype I] {A : CommAlgCat.{u} k}
  {y : I → (testScheme P.algebra ⟶ X)} (F : FramedPoint P) {φ : P.algebra →ₐ[k] A}
  {e : discRing (paramTuple y φ) →ₐ[k] (A : Type u)⟦X⟧}
  {e' : puncturedRing (paramTuple y φ) →ₐ[k] (A : Type u)⸨X⸩}
  (he : ∀ r, e' (algebraMap (discRing (paramTuple y φ)) _ r) =
    LaurentSeries.ofPowerSeriesAlgHom k A (e r))
  (hι : algHomEquivSpec e ≫ discι (paramTuple y φ) =
    seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn φ) ≫ pointDiscι (movedPoint F.point φ))

include he hι in
/-- **The frame of a bundle on the disc** at a moving point, in terms of functions. -/
theorem FramedPoint.exists_frame
    {q : puncturedDiscOver k A ⟶ (P.torsor.pullback (offToBase y φ)).tot}
    (hq : q ≫ P.torsor.pullbackFst (offToBase y φ) =
      seriesOff F.isAffineOpen F.isCoordinate (F.isDiscIn φ) ≫ F.band φ)
    (hq' : q ≫ (P.torsor.pullback (offToBase y φ)).proj ≫ graphsComplementι _ =
      puncturedDiscInclusion k A ≫ seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn φ) ≫
        pointDiscι (movedPoint F.point φ)) :
    ∃ (s : (discTorsor y P.torsor φ).A →ₐ[k] (A : Type u)⟦X⟧)
      (t : (puncturedTorsor y P.torsor φ).A →ₐ[k] (A : Type u)⸨X⸩),
      (∀ b, s (algebraMap _ _ b) = e b) ∧ (∀ b, t (algebraMap _ _ b) = e' b) ∧
      t.comp (discToPunctured y P.torsor φ).toAlgHom =
        (LaurentSeries.ofPowerSeriesAlgHom k A).comp s ∧
      algHomEquivSpec t ≫ complementPoint y P.torsor φ = q := by
  let on := seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn φ)
  let off := seriesOff F.isAffineOpen F.isCoordinate (F.isDiscIn φ)
  let j := functionsTestHom X (puncture (pointDisc (movedPoint F.point φ)))
  let w := functionsTestHom X (PointSection.discMap (CommAlgCat.ofHom φ) rfl) ≫ F.frame.hom
  have hw : w ≫ P.torsor.proj = pointDiscι (movedPoint F.point φ) ≫ X ◁ algHomEquivSpec φ :=
    (Category.assoc _ _ _).trans (PointSection.discMap_comp (CommAlgCat.ofHom φ) rfl
      F.frame.isDiscToCurve (isDiscToCurve_pointDiscι (movedPoint F.point φ)))
  have hj : off ≫ j = puncturedDiscInclusion k A ≫ on := seriesOff_comp _ _ _
  obtain ⟨s, hs, hs₁⟩ := (discRestriction y P.torsor φ).exists_algHom (on ≫ w) e (by
    rw [Category.assoc, hw, discToBase, ← Category.assoc (algHomEquivSpec e), hι, Category.assoc])
  obtain ⟨t, ⟨ht, ht₁⟩, -⟩ := (discToPunctured y P.torsor φ).existsUnique_algHom
    ((LaurentSeries.ofPowerSeriesAlgHom k A).comp s) e'
    fun b ↦ (congrArg _ (DFunLike.congr_fun hs₁ b)).trans (he b).symm
  refine ⟨s, t, DFunLike.congr_fun hs₁, DFunLike.congr_fun ht₁, ht, (P.torsor.isPullback_pullbackFst
    (offToBase y φ)).hom_ext ?_ (graphsComplement.hom_ext ?_)⟩
  · have h₂ : q ≫ P.torsor.pullbackFst (offToBase y φ) = puncturedDiscInclusion k A ≫ on ≫ w :=
      hq.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) hj).trans
        (Category.assoc _ _ _)))
    refine Eq.trans ?_ h₂.symm
    rw [Category.assoc, complementPoint_fst, ← discToPunctured_point, ← Category.assoc,
      ← algHomEquivSpec_comp, ht, algHomEquivSpec_comp, Category.assoc, hs]
    rfl
  · have h₂ : algHomEquivSpec e' ≫ puncturedι (paramTuple y φ) =
        puncturedDiscInclusion k A ≫ algHomEquivSpec e :=
      (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec (AlgHom.ext he)).trans
        (algHomEquivSpec_comp _ _))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans hq').symm
    rw [← hι, ← Category.assoc (puncturedDiscInclusion k A), ← h₂,
      Category.assoc (algHomEquivSpec e'), ← puncturedToComplement_ι, Category.assoc,
      Category.assoc, ← Category.assoc (complementPoint y P.torsor φ), complementPoint_proj,
      Category.assoc, ← Category.assoc (algHomEquivSpec t), ← algHomEquivSpec_comp, ht₁]

variable [Algebra.FinitePresentation k H] {F} {M : Modification A y P.torsor}

/-- **The frames of a modification with the class of a loop** at a moving point: the loop moves the
frame of the bundle to one of the modification. -/
theorem FramedPoint.HasClass.exists_frames {g : LoopGroup k H A}
    (h : F.HasClass M (loopTorsorClass k H A g))
    {v : AffineRestriction M.source (discι (paramTuple y M.map))} {ψ : _}
    (hψ : IsAffineModel M.off v ψ) {e : discRing (paramTuple y M.map) →ₐ[k] (A : Type u)⟦X⟧}
    {e' : puncturedRing (paramTuple y M.map) →ₐ[k] (A : Type u)⸨X⸩}
    (he : ∀ r, e' (algebraMap (discRing (paramTuple y M.map)) _ r) =
      LaurentSeries.ofPowerSeriesAlgHom k A (e r))
    (hι : algHomEquivSpec e ≫ discι (paramTuple y M.map) = seriesOn F.isAffineOpen F.isCoordinate
      (F.isDiscIn M.map) ≫ pointDiscι (movedPoint F.point M.map)) :
    ∃ (s : (discTorsor y P.torsor M.map).A →ₐ[k] (A : Type u)⟦X⟧)
      (t : (puncturedTorsor y P.torsor M.map).A →ₐ[k] (A : Type u)⸨X⸩)
      (s' : v.torsor.A →ₐ[k] (A : Type u)⟦X⟧),
      (∀ b, t (algebraMap _ _ b) = e' b) ∧ (∀ b, s' (algebraMap _ _ b) = e b) ∧
      t.comp (discToPunctured y P.torsor M.map).toAlgHom =
        (LaurentSeries.ofPowerSeriesAlgHom k A).comp s ∧
      ((puncturedTorsor y P.torsor M.map).act t g).comp ψ.toAlgHom =
        (LaurentSeries.ofPowerSeriesAlgHom k A).comp s' := by
  obtain ⟨q, τ, hq, hτ, hg⟩ := FramedPoint.hasClass_loopTorsorClass_iff.1 h
  have hq' : q ≫ (P.torsor.pullback (offToBase y M.map)).proj ≫ graphsComplementι _ =
      puncturedDiscInclusion k A ≫ seriesOn F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) ≫
        pointDiscι (movedPoint F.point M.map) := by
    rw [← hτ, ← Category.assoc (puncturedDiscInclusion k A), ← hg, Category.assoc,
      M.source.act_proj, lift_fst_assoc, Category.assoc, M.off.isPullback.w]
  obtain ⟨s, t, hs, ht, hst, hts⟩ := F.exists_frame he hι hq hq'
  obtain ⟨s', hs', hs'₁⟩ := v.exists_algHom τ e (hτ.trans hι.symm)
  refine ⟨s, t, s', ht, DFunLike.congr_fun hs'₁, hst,
    hψ.act_comp he (DFunLike.congr_fun hs'₁) ht ?_⟩
  rw [hts, hs']
  exact hg

end Frames

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {P : BunPoint X (hopfGroup k H)} {I : Type u} [Fintype I]
  {A : CommAlgCat.{u} k} {y : I → (testScheme P.algebra ⟶ X)} {M : Modification A y P.torsor}
  {J : Type u} [Fintype J] [DecidableEq J] {F : J → FramedPoint P} {l : I → J}
  {g : J → LoopGroup k H A} {n : ℕ} {d : Fin n → Fin n → H} {a : I → ℤ}

/-- **The poles of a modification** with the classes of loops at points apart are those of the
loops. -/
theorem hasPolesLE_of_hasClass (hF : AreApart fun c ↦ movedPoint (F c).point M.map)
    (hl : Function.Surjective l)
    (hy : ∀ i, paramTuple y M.map i = movedPoint (F (l i)).point M.map)
    (h : ∀ c, (F c).HasClass M (loopTorsorClass k H A (g c)))
    (hd : FDComod.IsComatrix (k := k) d) (hg : ∀ c p q, ∀ m < -∑ i with l i = c, a i,
      (pointHom (g c) (d p q) : (A : Type u)⸨X⸩).coeff m = 0) : HasPolesLE a d M.off := by
  obtain ⟨e, e', hb, hb', he, h₁, h₁', hι⟩ := exists_discRing_series hF hy hl
    (fun c ↦ (F c).isAffineOpen) (fun c ↦ (F c).isCoordinate) fun c ↦ (F c).isDiscIn M.map
  obtain ⟨v⟩ := exists_affineRestriction M.source (discι (paramTuple y M.map))
  obtain ⟨ψ, hψ⟩ := exists_isAffineModel M.off v
  choose s t s' ht hs' hst hts using fun c ↦ (h c).exists_frames hψ (he c) (hι c)
  obtain ⟨σ, hσ⟩ := exists_algHom_of_bijective_pi hb s
  obtain ⟨τ, hτ⟩ := exists_algHom_of_bijective_pi hb' t
  obtain ⟨σ', hσ'⟩ := exists_algHom_of_bijective_pi hb s'
  obtain ⟨γ, hγ⟩ := exists_algHom_of_bijective_pi hb' fun c ↦ (g c).val.ofConv
  refine ⟨v, ψ, hψ, fun m m' hm ↦ smul_rowsImage_le_of_frames hd (s := σ) (s' := σ') (t := τ)
    (g := Points.ofAlgHom k H γ) ?_ ?_ ?_ ?_ fun b hb₀ p q ↦ ?_⟩
  · exact fun b ↦ hb.1 (funext fun c ↦ (DFunLike.congr_fun (hσ' c) _).trans (hs' c b))
  · exact fun b ↦ hb'.1 (funext fun c ↦ (DFunLike.congr_fun (hτ c) _).trans (ht c b))
  · refine AlgHom.ext fun b ↦ hb'.1 (funext fun c ↦ (DFunLike.congr_fun (hτ c) _).trans ?_)
    refine (DFunLike.congr_fun (hst c) b).trans (Eq.trans ?_ (he c (σ b)).symm)
    exact congrArg (LaurentSeries.ofPowerSeriesAlgHom k A) (DFunLike.congr_fun (hσ c) b).symm
  · have hG (c : J) : pointsMap k H (e' c) (Points.ofAlgHom k H γ) = g c :=
      Units.ext (WithConv.ext (hγ c))
    refine AlgHom.ext fun b ↦ hb'.1 (funext fun c ↦ ?_)
    refine (DFunLike.congr_fun ((puncturedTorsor y P.torsor M.map).comp_act (e' c) τ
      (Points.ofAlgHom k H γ)) (ψ.toAlgHom b)).trans ?_
    rw [hτ, hG]
    refine (DFunLike.congr_fun (hts c) b).trans (Eq.trans ?_ (he c (σ' b)).symm)
    exact congrArg (LaurentSeries.ofPowerSeriesAlgHom k A) (DFunLike.congr_fun (hσ' c) b).symm
  · have hI (m : I → ℕ) {r} : r ∈ ∏ i, pointDiscIdeal (paramTuple y M.map) i ^ m i ↔
        ∀ c, PowerSeries.X ^ ∑ i with l i = c, m i ∣ e c r :=
      mem_prod_pow_iff hb (x := fun _ ↦ PowerSeries.X) h₁ h₁' m
    choose u hu using (hI m).1 hb₀
    choose w hw using fun c ↦ OneLabel.exists_ofPowerSeries (hg c p q)
    obtain ⟨r, hr⟩ := hb.2 fun c ↦ PowerSeries.X ^ (∑ i with l i = c, m' i) * (u c * w c)
    refine ⟨r, (hI m').2 fun c ↦ Dvd.intro _ (congrFun hr c).symm, hb'.1 (funext fun c ↦ ?_)⟩
    have hm' : ((∑ i with l i = c, m i : ℕ) : ℤ) =
        ∑ i with l i = c, a i + (∑ i with l i = c, m' i : ℕ) := by
      push_cast
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hm i
    refine (he c r).trans (Eq.trans ?_ (map_mul (e' c) _ _).symm)
    have h₂ : e' c (pointHom (Points.ofAlgHom k H γ) (d p q)) = pointHom (g c) (d p q) :=
      DFunLike.congr_fun (hγ c) (d p q)
    rw [he, h₂, hu, hw]
    exact (congrArg _ (congrFun hr c)).trans (ofPowerSeries_mul_single hm' (u c) (w c)).symm

/-- The case of a single point. -/
theorem PointSection.hasPolesLE_of_class [Nonempty I] {x : testScheme P.algebra ⟶ X}
    (σ : PointSection P x) (hy : ∀ i, y i = x) {V : X.left.Opens} {c : Γ(X.left, V)}
    (hV : IsAffineOpen V) (hc : IsCoordinate X.hom c) (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
    {g : LoopGroup k H A} (h : σ.modificationClass hy hV hc hx M = loopTorsorClass k H A g)
    (hd : FDComod.IsComatrix (k := k) d)
    (hg : ∀ p q, ∀ i < -∑ j, a j, (pointHom g (d p q) : (A : Type u)⸨X⸩).coeff i = 0) :
    HasPolesLE a d M.off := by
  let F : FramedPoint P := ⟨x, σ, V, hV, c, hc, hx⟩
  exact hasPolesLE_of_hasClass (F := fun _ : PUnit.{u + 1} ↦ F) (l := fun _ ↦ PUnit.unit)
    (g := fun _ ↦ g) (fun _ _ h ↦ (h rfl).elim) (fun _ ↦ ⟨Classical.arbitrary I, rfl⟩)
    (paramTuple_eq_movedPoint hy M.map) (fun _ ↦ (F.hasClass_iff hy M _).2 h) hd
    fun _ p q i hi ↦ hg p q i (by simpa using hi)

end SatakeTheory.MainEquivalence
